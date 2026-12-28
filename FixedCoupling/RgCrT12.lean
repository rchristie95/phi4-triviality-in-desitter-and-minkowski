import FixedCoupling.RgCrT11
/-!
# Continuity of one step, part 3: polynomial functionals
-/
open Finset Filter MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
section
variable {L N : ℕ} [NeZero L]
/-- Convergence with all derivatives, locally uniformly. -/
def crT_LI (F : ℕ → st_Fn L N) (F₀ : st_Fn L N) : Prop := ∀ m, crT_L m F F₀
/-- Entrywise convergence of covariances and of potentials. -/
def crT_MC (C : ℕ → st_Cov L N) (C₀ : st_Cov L N) : Prop := ∀ x y, Tendsto (fun n => C n x y) atTop (𝓝 (C₀ x y))
def crT_PC (V : ℕ → st_Pot L N) (V₀ : st_Pot L N) : Prop := ∀ x S, Tendsto (fun n => V n x S) atTop (𝓝 (V₀ x S))
variable {C : ℕ → st_Cov L N} {C₀ : st_Cov L N} {F G : ℕ → st_Fn L N} {F₀ G₀ : st_Fn L N} {V V' : ℕ → st_Pot L N} {V₀ V₀' : st_Pot L N}

theorem crT_Dl_eq (C : st_Cov L N) {F : st_Fn L N} (hF : ContDiff ℝ ∞ F) :
    mom_Dl C F = ∑ x, ∑ y, (C x y : ℂ) • fun φ => fderiv ℝ (fun φ => fderiv ℝ F φ (Pi.single y 1)) φ (Pi.single x 1) := by
  funext φ
  simp only [mom_Dl, Finset.sum_apply, Pi.smul_apply]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have h : DifferentiableAt ℝ (fderiv ℝ F) φ := (crT_fd hF).differentiable (by simp) φ
  have e : fderiv ℝ (fun φ => fderiv ℝ F φ (Pi.single y 1)) φ (Pi.single x 1) = fderiv ℝ (fderiv ℝ F) φ (Pi.single x 1) (Pi.single y 1) := by
    rw [fderiv_clm_apply h (differentiableAt_const _)]; simp
  rw [iteratedFDeriv_two_apply, e, Complex.real_smul]; simp
theorem crT_ofReal {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) : Tendsto (fun n => (f n : ℂ)) atTop (𝓝 (a : ℂ)) :=
  (Complex.continuous_ofReal.tendsto _).comp h
theorem crT_LI.Dl (hC : crT_MC C C₀) (h : crT_LI F F₀) : crT_LI (fun n => mom_Dl (C n) (F n)) (mom_Dl C₀ F₀) := fun m =>
  crT_L.congr (crT_L.sum univ (F := fun x n => ∑ y, (C n x y : ℂ) • fun φ => fderiv ℝ (fun φ => fderiv ℝ (F n) φ (Pi.single y 1)) φ (Pi.single x 1))
    fun x _ => crT_L.sum univ fun y _ => (((h (m + 1 + 1)).dir _).dir _).smul (crT_ofReal (hC x y))) (fun n => crT_Dl_eq (C n) ((h 0).s n)) (crT_Dl_eq C₀ (h 0).s0)
theorem crT_LI.heat (hC : crT_MC C C₀) (h : crT_LI F F₀) (c : ℝ) : crT_LI (fun n => st_heat c (C n) (F n)) (st_heat c C₀ F₀) := by
  have k : ∀ m, crT_LI (fun n => (mom_Dl (C n))^[m] (F n)) ((mom_Dl C₀)^[m] F₀) := fun m => by
    induction m with
    | zero => exact h
    | succ m ih => simp only [Function.iterate_succ_apply']; exact ih.Dl hC
  have e : ∀ (C : st_Cov L N) (F : st_Fn L N), st_heat c C F = ∑ m ∈ range 10, ((c ^ m / m.factorial : ℝ) : ℂ) • (mom_Dl C)^[m] F := fun C F => by
    funext φ
    simp only [st_heat, mom_eDl, Finset.sum_apply, Pi.smul_apply]
    exact sum_congr rfl fun m _ => by rw [Complex.real_smul]; simp
  exact fun m => crT_L.congr (crT_L.sum _ fun i _ => (k i m).smul tendsto_const_nhds) (fun n => e _ _) (e _ _)
theorem crT_LI.E (hC : crT_MC C C₀) (p : ∀ n, (C n).PosSemidef) (p0 : C₀.PosSemidef) (h : crT_LI F F₀) (hF : ∀ n, mom_pol 10 (F n)) (hF0 : mom_pol 10 F₀) :
    crT_LI (fun n => st_E (C n) (F n)) (st_E C₀ F₀) := fun m =>
  (h.heat hC (1 / 2) m).congr (fun n => st_E_heat (p n) (stA_pol_mono (by norm_num) (hF n))) (st_E_heat p0 (stA_pol_mono (by norm_num) hF0))
theorem crT_LI.FC (hC : crT_MC C C₀) (h : crT_LI F F₀) (h' : crT_LI G G₀) : crT_LI (fun n => st_FC (C n) (F n) (G n)) (st_FC C₀ F₀ G₀) := fun m =>
  (crT_LI.heat hC (fun m => (h.heat hC _ m).mul (h'.heat hC _ m)) _ m).sub ((h m).mul (h' m))
theorem crT_mon_smooth (S : sY_Idx 4) (x : norm_Site 4 (L ^ N)) : ContDiff ℝ ∞ fun φ : st_Fld L N => (st_mon S φ x : ℂ) := by
  have e : (fun φ : st_Fld L N => (st_mon S φ x : ℂ)) = st_Vx (fun _ T => if T = S then 1 else 0) x := by funext φ; simp [st_Vx]
  rw [e]; exact (stA_Vx_pol _ x).1
theorem crT_LI.Vx (h : crT_PC V V₀) (x : norm_Site 4 (L ^ N)) : crT_LI (fun n => st_Vx (V n) x) (st_Vx V₀ x) := fun m => by
  have e : ∀ V : st_Pot L N, st_Vx V x = ∑ S, V x S • fun φ => (st_mon S φ x : ℂ) := fun V => by
    funext φ; simp [st_Vx]
  exact crT_L.congr (crT_L.sum univ fun S _ => (crT_L.const (crT_mon_smooth S x)).smul (h x S)) (fun n => e _) (e _)
theorem crT_LI.VX (h : crT_PC V V₀) (s : Finset (norm_Site 4 (L ^ N))) : crT_LI (fun n => st_VX (V n) s) (st_VX V₀ s) := fun m =>
  crT_L.sum s fun x _ => crT_LI.Vx h x m
theorem crT_LI.Cv (hC : crT_MC C C₀) (p : ∀ n, (C n).PosSemidef) (p0 : C₀.PosSemidef) (h : crT_LI F F₀) (h' : crT_LI G G₀) (hF : ∀ n, mom_pol 5 (F n))
    (hF0 : mom_pol 5 F₀) (hG : ∀ n, mom_pol 5 (G n)) (hG0 : mom_pol 5 G₀) : crT_LI (fun n => st_Cv (C n) (F n) (G n)) (st_Cv C₀ F₀ G₀) := fun m =>
  have q : ∀ {F G : st_Fn L N}, mom_pol 5 F → mom_pol 5 G → mom_pol 10 (F * G) := fun h h' => stA_pol_mono (by norm_num) (stA_mul (a := 4) (b := 4) (k := 9) (by norm_num) h h')
  have q1 : ∀ {F : st_Fn L N}, mom_pol 5 F → mom_pol 10 F := fun h => stA_pol_mono (by norm_num) h
  (crT_LI.E hC p p0 (fun m => (h m).mul (h' m)) (fun n => q (hF n) (hG n)) (q hF0 hG0) m).sub
    ((crT_LI.E hC p p0 h (fun n => q1 (hF n)) (q1 hF0) m).mul (crT_LI.E hC p p0 h' (fun n => q1 (hG n)) (q1 hG0) m))

/-- Convergence of the values and of the derivatives up to order 4 at zero field. -/
def crT_Z (F : ℕ → st_Fn L N) (F₀ : st_Fn L N) : Prop :=
  Tendsto (fun n => F n 0) atTop (𝓝 (F₀ 0)) ∧ ∀ (k : ℕ) (v : Fin k → st_Fld L N), Tendsto (fun n => iteratedFDeriv ℝ k (F n) 0 v) atTop (𝓝 (iteratedFDeriv ℝ k F₀ 0 v))
theorem crT_LI.z (h : crT_LI F F₀) : crT_Z F F₀ :=
  ⟨((h 0).cc 0).comp (tendsto_id.prodMk tendsto_const_nhds), fun k v => (h k).der le_rfl 0 v⟩
theorem crT_Z.pr (h : crT_Z F F₀) (n : ℕ) (f : (Fin n → norm_Site 4 (L ^ N)) → ℝ) : Tendsto (fun m => st_pr n (F m) f) atTop (𝓝 (st_pr n F₀ f)) :=
  (tendsto_finsetSum _ fun _ _ => (h.2 n _).const_mul _).const_mul _
theorem crT_Z.loc (h : crT_Z F F₀) (z : norm_Site 4 (L ^ N)) (X : Finset (norm_Site 4 (L ^ N))) (S : sY_Idx 4) :
    Tendsto (fun n => st_loc z X (F n) S) atTop (𝓝 (st_loc z X F₀ S)) := by
  cases S with
  | one => exact h.1.div_const _
  | two => exact (h.pr _ _).div_const _
  | four => exact (h.pr _ _).div_const _
  | d1 μ => exact (h.pr _ _).div_const _
  | dd p => exact (((h.pr _ _).div_const _).sub ((((h.pr _ _).div_const _).const_mul _).mul_const _)).const_mul _
  | gg p => exact (((h.pr _ _).div_const _).sub ((((h.pr _ _).div_const _).const_mul _).mul_const _)).const_mul _
theorem crT_LI.Wb {w : ℕ → st_Cov L N} {w₀ : st_Cov L N} (hw : crT_MC w w₀) (h : crT_PC V V₀) (h' : crT_PC V' V₀') (x : norm_Site 4 (L ^ N)) :
    crT_LI (fun n => st_Wb (w n) (V n) (V' n) x) (st_Wb w₀ V₀ V₀' x) := fun m => by
  have a := crT_LI.FC hw (crT_LI.Vx h x) (crT_LI.VX h' univ)
  exact ((a m).sub (crT_LI.Vx (fun _ S => a.z.loc x {x} S) x m)).smul tendsto_const_nhds
theorem crT_LI.WB {w : ℕ → st_Cov L N} {w₀ : st_Cov L N} (hw : crT_MC w w₀) (h : crT_PC V V₀) {j : ℕ} (b : st_Blk L N j) :
    crT_LI (fun n => st_WB (w n) (V n) b) (st_WB w₀ V₀ b) := fun m => crT_L.sum _ fun x _ => crT_LI.Wb hw h h x m
theorem crT_LI.I {w : ℕ → st_Cov L N} {w₀ : st_Cov L N} (hw : crT_MC w w₀) (h : crT_PC V V₀) {j : ℕ} (b : st_Blk L N j) :
    crT_LI (fun n => st_I (w n) (V n) b) (st_I w₀ V₀ b) := fun m =>
  (crT_L.cexp (crT_LI.VX h (st_bl b) m).neg).mul ((crT_L.const contDiff_const).add (crT_LI.WB hw h b m))
theorem crT_PC.EV (hC : crT_MC C C₀) (p : ∀ n, (C n).PosSemidef) (p0 : C₀.PosSemidef) (h : crT_PC V V₀) : crT_PC (fun n => st_EV (C n) (V n)) (st_EV C₀ V₀) :=
  fun x S => (crT_LI.E hC p p0 (crT_LI.Vx h x) (fun n => stA_pol_mono (by norm_num) (stA_Vx_pol _ _)) (stA_pol_mono (by norm_num) (stA_Vx_pol _ _))).z.loc x {x} S
theorem crT_PC.PP {w : ℕ → st_Cov L N} {w₀ : st_Cov L N} (hw : crT_MC w w₀) (hC : crT_MC C C₀) (p : ∀ n, (C n).PosSemidef) (p0 : C₀.PosSemidef)
    (h : crT_PC V V₀) : crT_PC (fun n => st_PP (w n) (C n) (V n)) (st_PP w₀ C₀ V₀) := fun x S => by
  have a := crT_LI.E hC p p0 (crT_LI.Wb hw h h x) (fun n => stA_pol_mono (by norm_num) (stA_Wb_pol _ _ _ _)) (stA_pol_mono (by norm_num) (stA_Wb_pol _ _ _ _))
  have b := crT_LI.Cv hC p p0 (crT_LI.Vx h x) (crT_LI.VX h univ) (fun n => stA_Vx_pol _ _) (stA_Vx_pol _ _) (fun n => stA_VX_pol _ _) (stA_VX_pol _ _)
  exact crT_Z.loc (crT_LI.z fun m => (a m).add ((b m).smul tendsto_const_nhds)) x {x} S
theorem crT_PC.sub (h : crT_PC V V₀) (h' : crT_PC V' V₀') : crT_PC (fun n => V n - V' n) (V₀ - V₀') := fun x S => (h x S).sub (h' x S)
theorem crT_PC.add (h : crT_PC V V₀) (h' : crT_PC V' V₀') : crT_PC (fun n => V n + V' n) (V₀ + V₀') := fun x S => (h x S).add (h' x S)
theorem crT_PC.sum {ι : Type*} (s : Finset ι) {V : ι → ℕ → st_Pot L N} {V₀ : ι → st_Pot L N} (h : ∀ i ∈ s, crT_PC (V i) (V₀ i)) :
    crT_PC (fun n => ∑ i ∈ s, V i n) (∑ i ∈ s, V₀ i) := fun x S => by
  simp only [Finset.sum_apply]; exact tendsto_finsetSum _ fun i hi => h i hi x S
end
end Rg
