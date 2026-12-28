import FixedCoupling.RgCrT15
/-!
# Continuity of one step, part 8: Maps 3 to 6, for terms of Map 3 that are bounded in `L²`
-/
open Finset Filter MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
section
variable {L N j : ℕ} [NeZero L] {w Γ : ℕ → st_Cov L N} {w₀ Γ₀ : st_Cov L N} {V : ℕ → st_Pot L N} {V₀ : st_Pot L N} {K : ℕ → st_Act L N j} {K₀ : st_Act L N j}
/-- A term of Map 3, before integration. -/
noncomputable def crT_tm (w Γ : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) (Y W : Finset (st_Blk L N j)) (φ ζ : st_Fld L N) : ℂ :=
  (∏ b ∈ Y \ W, (st_I w (st_Vh w V K) b (φ + ζ) - st_It w Γ V K b φ)) * ext (st_G L N j) (st_K2 w V K) W (φ + ζ)
/-- All data of the step converge, and the terms of Map 3 are integrable and bounded in `L²`. -/
structure crT_Sr (w Γ : ℕ → st_Cov L N) (w₀ Γ₀ : st_Cov L N) (V : ℕ → st_Pot L N) (V₀ : st_Pot L N) (K : ℕ → st_Act L N j) (K₀ : st_Act L N j) : Prop where
  H : crT_Sq w w₀ V V₀ K K₀
  hΓ : crT_MC Γ Γ₀
  p : ∀ n, (Γ n).PosSemidef
  p0 : Γ₀.PosSemidef
  s : ∀ n X, Conn (st_G L N j) X → Continuous (st_K2 (w n) (V n) (K n) X)
  s0 : ∀ X, Conn (st_G L N j) X → Continuous (st_K2 w₀ V₀ K₀ X)
  i : ∀ n Y W, W ⊆ Y → ∀ φ, Integrable (fun ζ => crT_tm (w n) (Γ n) (V n) (K n) Y W φ (WithLp.ofLp ζ)) (st_P (Γ n))
  i0 : ∀ Y W, W ⊆ Y → ∀ φ, Integrable (fun ζ => crT_tm w₀ Γ₀ V₀ K₀ Y W φ (WithLp.ofLp ζ)) (st_P Γ₀)
  b : ∀ Y W, W ⊆ Y → ∀ φ, ∃ M : ℝ≥0, ∀ n, ∫⁻ ζ, ‖crT_tm (w n) (Γ n) (V n) (K n) Y W φ (WithLp.ofLp ζ)‖ₑ ^ 2 ∂(st_P (Γ n)) ≤ M
theorem crT_tm_cont {w Γ : st_Cov L N} {V : st_Pot L N} {K : st_Act L N j} (h : ∀ X, Conn (st_G L N j) X → Continuous (st_K2 w V K X)) (Y W φ) :
    Continuous (crT_tm w Γ V K Y W φ) := by
  unfold crT_tm
  have sh : Continuous fun ζ : st_Fld L N => φ + ζ := continuous_const.add continuous_id
  refine Continuous.mul (continuous_finsetProd _ fun b _ => ((crT_LI.I (V := fun _ => st_Vh w V K) (w := fun _ => w) (fun _ _ => tendsto_const_nhds) (fun _ _ => tendsto_const_nhds) b 0).s0.continuous.comp sh).sub continuous_const) ?_
  simp only [← st_ext_eval]
  exact continuous_finsetProd _ fun Z hZ => (h Z ((alg_mem_comps.1 hZ).2.1)).comp sh
theorem crT_c.sh {F : ℕ → st_Fn L N} {F₀ : st_Fn L N} (h : crT_c F F₀) (φ : st_Fld L N) : crT_c (fun n ζ => F n (φ + ζ)) fun ζ => F₀ (φ + ζ) := fun x =>
  (h (φ + x)).comp (tendsto_fst.prodMk ((((continuous_const (y := φ)).add continuous_id).tendsto x).comp tendsto_snd))
theorem crT_Sr.It (S : crT_Sr w Γ w₀ Γ₀ V V₀ K K₀) (b : st_Blk L N j) : crT_LI (fun n => st_It (w n) (Γ n) (V n) (K n) b) (st_It w₀ Γ₀ V₀ K₀ b) :=
  crT_LI.I (fun x y => (S.H.hw x y).add (S.hΓ x y)) (S.H.U S.hΓ S.p S.p0) b
theorem crT_Sr.tm (S : crT_Sr w Γ w₀ Γ₀ V V₀ K K₀) (Y W : Finset (st_Blk L N j)) (φ) :
    crT_c (fun n => crT_tm (w n) (Γ n) (V n) (K n) Y W φ) (crT_tm w₀ Γ₀ V₀ K₀ Y W φ) := fun x => by
  unfold crT_tm
  simp only [← st_ext_eval]
  refine Tendsto.mul (tendsto_finsetProd _ fun b _ => (((crT_LI.I S.H.hw S.H.Vh b).c.sh φ) x).sub (((S.It b).c.pt φ).comp tendsto_fst)) ?_
  exact tendsto_finsetProd _ fun Z _ => ((S.H.K2 Z).sh φ) x
theorem crT_M3_eq {w Γ : st_Cov L N} {V : st_Pot L N} {K : st_Act L N j}
    (i : ∀ Y W, W ⊆ Y → ∀ φ, Integrable (fun ζ => crT_tm w Γ V K Y W φ (WithLp.ofLp ζ)) (st_P Γ)) (X : Finset (st_Blk L N (j + 1))) (φ : st_Fld L N) :
    st_K3 w Γ V K X φ = ∑ Y ∈ univ.filter (fun Y : Finset (st_Blk L N j) => Y.image st_up = X), (∏ b ∈ st_pre X \ Y, st_It w Γ V K b φ) *
      ∑ W ∈ Y.powerset, ∫ ζ, crT_tm w Γ V K Y W φ (WithLp.ofLp ζ) ∂(st_P Γ) := by
  unfold st_K3 st_M3
  refine sum_congr rfl fun Y _ => ?_
  rw [← integral_finsetSum _ fun W hW => i Y W (mem_powerset.1 hW) φ]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [circ, st_ext_eval]; rfl
theorem crT_Sr.K3 (S : crT_Sr w Γ w₀ Γ₀ V V₀ K K₀) (X : Finset (st_Blk L N (j + 1))) (φ) :
    Tendsto (fun n => st_K3 (w n) (Γ n) (V n) (K n) X φ) atTop (𝓝 (st_K3 w₀ Γ₀ V₀ K₀ X φ)) := by
  rw [crT_M3_eq S.i0]; simp only [crT_M3_eq (S.i _)]
  refine tendsto_finsetSum _ fun Y _ => Tendsto.mul (tendsto_finsetProd _ fun b _ => (S.It b).c.pt φ) (tendsto_finsetSum _ fun W hW => ?_)
  obtain ⟨M, hM⟩ := S.b Y W (mem_powerset.1 hW) φ
  exact crT_int_lim S.hΓ S.p S.p0 (S.tm Y W φ) (fun n => crT_tm_cont (S.s n) _ _ _) (crT_tm_cont S.s0 _ _ _) hM (S.i0 Y W (mem_powerset.1 hW) φ)
theorem crT_Sr.ItB (S : crT_Sr w Γ w₀ Γ₀ V V₀ K K₀) (B : st_Blk L N (j + 1)) (φ) :
    Tendsto (fun n => st_ItB (w n) (Γ n) (V n) (K n) B φ) atTop (𝓝 (st_ItB w₀ Γ₀ V₀ K₀ B φ)) := by
  simp only [st_ItB, Finset.prod_apply]; exact tendsto_finsetProd _ fun b _ => (S.It b).c.pt φ
theorem crT_Sr.vpi (S : crT_Sr w Γ w₀ Γ₀ V V₀ K K₀) (B : st_Blk L N (j + 1)) (X) (φ) :
    Tendsto (fun n => st_vpi (Γ n) (st_Vh (w n) (V n) (K n)) B X φ) atTop (𝓝 (st_vpi Γ₀ (st_Vh w₀ V₀ K₀) B X φ)) := by
  have h : ∀ s s', crT_LI (fun n => st_Cv (Γ n) (st_VX (st_Vh (w n) (V n) (K n)) s) (st_VX (st_Vh (w n) (V n) (K n)) s'))
      (st_Cv Γ₀ (st_VX (st_Vh w₀ V₀ K₀) s) (st_VX (st_Vh w₀ V₀ K₀) s')) := fun s s' =>
    crT_LI.Cv S.hΓ S.p S.p0 (crT_LI.VX S.H.Vh s) (crT_LI.VX S.H.Vh s') (fun n => stA_VX_pol _ _) (stA_VX_pol _ _) (fun n => stA_VX_pol _ _) (stA_VX_pol _ _)
  unfold st_vpi
  split_ifs
  · exact (((h _ _).c.pt φ).const_smul (1 / 2 : ℂ)).neg
  · exact ((h _ _).c.pt φ).const_smul (1 / 2 : ℂ)
  · exact tendsto_const_nhds
theorem crT_Sr.K4 (S : crT_Sr w Γ w₀ Γ₀ V V₀ K K₀) (X : Finset (st_Blk L N (j + 1))) (φ) :
    Tendsto (fun n => st_K4 (w n) (Γ n) (V n) (K n) X φ) atTop (𝓝 (st_K4 w₀ Γ₀ V₀ K₀ X φ)) := by
  simp only [st_K4, crT_Rp_eval]
  exact crT_lim_Rp (fun B => S.ItB B φ) (fun W _ => S.K3 W φ) (fun W _ B _ => S.vpi B W φ) X
theorem crT_Sr.K5 (S : crT_Sr w Γ w₀ Γ₀ V V₀ K K₀) (X : Finset (st_Blk L N (j + 1))) (φ) :
    Tendsto (fun n => st_K5 (w n) (Γ n) (V n) (K n) X φ) atTop (𝓝 (st_K5 w₀ Γ₀ V₀ K₀ X φ)) := by
  simp only [st_K5, ← st_circ_eval, Pi.sub_apply]
  exact crT_lim_circ (fun B => (S.ItB B φ).sub ((crT_LI.I (fun x y => (S.H.hw x y).add (S.hΓ x y)) (S.H.U S.hΓ S.p S.p0) B).c.pt φ)) (fun W _ => S.K4 W φ) X
theorem crT_PC.cst {U : ℕ → st_Pot L N} {U₀ : st_Pot L N} (h : crT_PC U U₀) : crT_PC (fun n => st_cst (U n)) (st_cst U₀) := fun x S => by
  simp only [st_cst]; split_ifs
  · exact h x one
  · exact tendsto_const_nhds
theorem crT_PC.gN {γ : ℕ → ℂ} {γ₀ : ℂ} (h : Tendsto γ atTop (𝓝 γ₀)) : crT_PC (L := L) (N := N) (fun n => st_gN (γ n)) (st_gN γ₀) := fun x S => by
  cases S <;> simp only [st_gN] <;> (try split_ifs) <;> first | exact h | exact tendsto_const_nhds
theorem crT_Sr.Vp (S : crT_Sr w Γ w₀ Γ₀ V V₀ K K₀) {γ : ℕ → ℂ} {γ₀ : ℂ} (h : Tendsto γ atTop (𝓝 γ₀)) :
    crT_PC (fun n => st_Vp (w n) (Γ n) (γ n) (V n) (K n)) (st_Vp w₀ Γ₀ γ₀ V₀ K₀) :=
  have U := S.H.U S.hΓ S.p S.p0
  (U.sub U.cst).sub (crT_PC.gN h)
theorem crT_Sr.Kp (S : crT_Sr w Γ w₀ Γ₀ V V₀ K K₀) {γ : ℕ → ℂ} {γ₀ : ℂ} (h : Tendsto γ atTop (𝓝 γ₀)) (X : Finset (st_Blk L N (j + 1))) (φ) :
    Tendsto (fun n => st_Kp (w n) (Γ n) (γ n) (V n) (K n) X φ) atTop (𝓝 (st_Kp w₀ Γ₀ γ₀ V₀ K₀ X φ)) := by
  have U := S.H.U S.hΓ S.p S.p0
  have hw : crT_MC (fun n => w n + Γ n) (w₀ + Γ₀) := fun x y => (S.H.hw x y).add (S.hΓ x y)
  have ex : Continuous Complex.exp := Complex.continuous_exp
  simp only [st_Kp, ← st_circ_eval]
  refine crT_lim_circ (fun B => ?_) (fun W _ => ?_) X
  · exact ((ex.tendsto _).comp ((crT_LI.VX (S.Vp h) _).c.pt φ).neg).mul (((crT_LI.WB hw U B).c.pt φ).sub ((crT_LI.WB hw (S.Vp h) B).c.pt φ))
  · exact ((ex.tendsto _).comp ((crT_LI.VX (U.cst.add (crT_PC.gN h)) _).c.pt φ)).mul (S.K5 W φ)
end
end Rg
