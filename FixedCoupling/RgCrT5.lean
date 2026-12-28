import FixedCoupling.RgCrT4
/-!
# Transport between two tori, part 5: the covariances of the step; `W`, `E`, `P`; blocks and their sites
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section cov
variable {L N N' : ℕ} [NeZero L]
theorem crT_CC.mono {m m' : ℕ} {C : st_Cov L N} {C' : st_Cov L N'} (h : crT_CC m C C') (hm : m ≤ m') : crT_CC m' C C' where
  psd := h.psd
  psd' := h.psd'
  rng x y hy := h.rng x y fun h' => hy (bnd_box_mono hm _ h')
  rng' x y hy := h.rng' x y fun h' => hy (bnd_box_mono hm _ h')
  agr x y h1 h2 := h.agr x y (fun i => by have := h1 i; omega) fun i => by have := h2 i; omega
theorem crT_rng {P Nc N j : ℕ} {σ aD a T : ℝ} (h : mom_Scale P L N j j σ aD a T 1) (x y : norm_Site 4 (L ^ N)) (hy : y ∉ bnd_box (L ^ (j + 1)) x) :
    st_Gam Nc L N j σ aD a T x y = 0 := by
  refine st_cov_zero (mom_Tj_nonneg (Nat.cast_nonneg L) h.σ0.le j) x y ?_
  have : ∃ i, ((L ^ (j + 1) : ℕ) : ℤ) < |((y - x) i).valMinAbs| := by
    by_contra hc; push Not at hc
    exact hy (bnd_mem_box.2 ⟨fun i => ((y - x) i).valMinAbs, hc, fun i => by rw [ZMod.coe_valMinAbs]; simp⟩)
  obtain ⟨i, hi⟩ := this
  have h1 : L ^ (j + 1) ≤ cov_len (y - x) := by
    refine le_trans ?_ (single_le_sum (f := fun i => ((y - x) i).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i))
    zify; exact hi.le
  have h2 : (L : ℝ) ^ (j + 1) ≤ cov_len (y - x) := by exact_mod_cast h1
  have := h.hT
  have : (0 : ℝ) ≤ (L : ℝ) ^ (j + 1) := by positivity
  linarith
theorem crT_CC_Gam {P Nc j : ℕ} (hNc : 2 ≤ Nc) {σ aD a T : ℝ} (h : mom_Scale P L N j j σ aD a T 1) (h' : mom_Scale P L N' j j σ aD a T 1) :
    crT_CC (L ^ (j + 1)) (st_Gam Nc L N j σ aD a T) (st_Gam Nc L N' j σ aD a T) where
  psd := h.psd (cov_cut_f0 hNc) hNc (cov_f0_zero _)
  psd' := h'.psd (cov_cut_f0 hNc) hNc (cov_f0_zero _)
  rng := crT_rng h
  rng' := crT_rng h'
  agr x y hx hx' := by
    have hT := h.hT
    have h0 : (0 : ℝ) < (L : ℝ) ^ (j + 1) := pow_pos (by exact_mod_cast NeZero.pos L) _
    have key : ∀ n : ℕ, (∀ i, |y i - x i| + (L ^ (j + 1) : ℕ) ≤ (n : ℤ)) → ∀ i, (((y - x) i).natAbs : ℝ) + T < n := fun n hn i => by
      have h1 : (((y - x) i).natAbs : ℝ) + (L : ℝ) ^ (j + 1) ≤ n := by
        have := hn i; rw [← Pi.sub_apply, Int.abs_eq_natAbs] at this; exact_mod_cast this
      linarith
    have e : ∀ n : ℕ, crT_p n y - crT_p n x = cov_pr n (y - x) := fun n => (crT_p_sub n y x).symm
    have h1 := mom_Tj_nonneg (L := (L : ℝ)) (Nat.cast_nonneg L) h.σ0.le j
    simp only [st_Gam, mom_cov, e]
    rw [cov_Gam_torus' _ aD a h1 _ (key _ hx), cov_Gam_torus' _ aD a h1 _ (key _ hx')]
theorem crT_CC_w {P Nc j : ℕ} (hNc : 2 ≤ Nc) {σ aD a T : ℝ} (h : mom_Scale P L N j j σ aD a T 1) (h' : mom_Scale P L N' j j σ aD a T 1) :
    crT_CC (L ^ (j + 1)) (st_wj Nc L N j σ aD a) (st_wj Nc L N' j σ aD a) := by
  have key : ∀ k ≤ j, crT_CC (L ^ (j + 1)) (st_wj Nc L N k σ aD a) (st_wj Nc L N' k σ aD a) := fun k => by
    induction k with
    | zero =>
      intro _
      simp only [st_wj, range_zero, sum_empty]
      exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    | succ k ih =>
      intro hk
      rw [st_wj_succ, st_wj_succ]
      exact (ih (by omega)).add ((crT_CC_Gam hNc (stB_sc h (by omega : k ≤ j)) (stB_sc h' (by omega : k ≤ j))).mono
        (Nat.pow_le_pow_right (NeZero.pos L) (by omega)))
  exact key j le_rfl
end cov

section pot
variable {L N N' m : ℕ} [NeZero L] {C : st_Cov L N} {C' : st_Cov L N'}
/-- The potentials agree at the projections of all sites of `ℤ⁴`. -/
def crT_P (V : st_Pot L N) (V' : st_Pot L N') : Prop := ∀ x, V (crT_p _ x) = V' (crT_p _ x)
/-- The tori are large. -/
structure crT_Big (L N N' m : ℕ) : Prop where
  m3 : 81 ≤ m
  n : 81 * m ≤ L ^ N
  n' : 81 * m ≤ L ^ N'
theorem crT_Big.Wd (h : crT_Big L N N' m) {k : ℕ} (hk : k ≤ 8 * m) (x) : crT_Wd L N N' m (bnd_box k x) :=
  ⟨⟨2 * k, crT_Sp_box k x, by have := h.n; push_cast at *; zify at *; omega, by have := h.n'; push_cast at *; zify at *; omega⟩, by have := h.m3; omega⟩
theorem crT_FC_R (hB : crT_Big L N N' m) (hC : crT_CC m C C') {A B : st_Pot L N} {A' B' : st_Pot L N'} (hA : crT_P A A') (hB' : crT_P B B') (x) :
    crT_R (bnd_box (2 * m) x) (st_FC C (st_Vx A (crT_p _ x)) (st_VX B univ)) (st_FC C' (st_Vx A' (crT_p _ x)) (st_VX B' univ)) := by
  have h3 := hB.m3; have h1 := hB.n; have h2 := hB.n'
  have W := hB.Wd (show 2 * m ≤ 8 * m by omega) x
  rw [crT_FC_sum hC.psd (stA_Vx_pol A _), crT_FC_sum hC.psd' (stA_Vx_pol A' _),
    crT_sum_far (k := m + 2) (x := x) (by omega) _ fun z hz => crT_FC_far hC.psd hC.rng A B hz,
    crT_sum_far (k := m + 2) (x := x) (by omega) _ fun z hz => crT_FC_far hC.psd' hC.rng' A' B' hz]
  refine crT_R.sum _ fun v hv => ?_
  exact crT_FC W.i W.i' (hC.cg W) hC.psd hC.psd' (crT_Vx (hA x) (bnd_box_mono (by omega) x)) (crT_Vx (hB' v) ((crT_box_sub hv).trans (bnd_box_mono (by omega) x)))
    (stA_Vx_pol _ _) (stA_Vx_pol _ _) (stA_Vx_pol _ _) (stA_Vx_pol _ _)
theorem crT_Cv_R (hB : crT_Big L N N' m) (hC : crT_CC m C C') {A B : st_Pot L N} {A' B' : st_Pot L N'} (hA : crT_P A A') (hB' : crT_P B B') (x) :
    crT_R (bnd_box (2 * m) x) (st_Cv C (st_Vx A (crT_p _ x)) (st_VX B univ)) (st_Cv C' (st_Vx A' (crT_p _ x)) (st_VX B' univ)) := by
  have h3 := hB.m3; have h1 := hB.n; have h2 := hB.n'
  have W := hB.Wd (show 2 * m ≤ 8 * m by omega) x
  have c : ∀ {N : ℕ} (A : st_Pot L N) (x), Continuous (st_Vx A x) := fun A x => (stA_Vx_pol A x).1.continuous
  rw [st_VX, st_VX, stF_Cv_sum_right C _ (stA_Vx_pol A _) _ fun y => stA_Vx_pol B y, stF_Cv_sum_right C' _ (stA_Vx_pol A' _) _ fun y => stA_Vx_pol B' y,
    crT_sum_far (k := m + 2) (x := x) (by omega) _ fun z hz => stF_Cv_zero hC.psd (c _ _) (c _ _) (crT_Vx_dep A _) (crT_Vx_dep B z) (crT_far hC.rng hz),
    crT_sum_far (k := m + 2) (x := x) (by omega) _ fun z hz => stF_Cv_zero hC.psd' (c _ _) (c _ _) (crT_Vx_dep A' _) (crT_Vx_dep B' z) (crT_far hC.rng' hz)]
  refine crT_R.sum _ fun v hv => ?_
  exact crT_Cv W.i W.i' (hC.cg W) hC.psd hC.psd' (crT_Vx (hA x) (bnd_box_mono (by omega) x)) (crT_Vx (hB' v) ((crT_box_sub hv).trans (bnd_box_mono (by omega) x)))
    (c _ _) (c _ _)
theorem crT_locx_R (hB : crT_Big L N N' m) {x : Fin 4 → ℤ} {F : st_Fn L N} {F' : st_Fn L N'} (h : crT_R (bnd_box (2 * m) x) F F')
    (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F') : st_locx (crT_p _ x) F = st_locx (crT_p _ x) F' := by
  have h3 := hB.m3; have h1 := hB.n; have h2 := hB.n'
  exact crT_locx (crT_Sp_box (2 * m) x) (by push_cast; zify at *; omega) (by push_cast; zify at *; omega) (crT_self_box _ x) h hF.contDiffAt hF'.contDiffAt
theorem crT_Wb_R (hB : crT_Big L N N' m) (hC : crT_CC m C C') {A B : st_Pot L N} {A' B' : st_Pot L N'} (hA : crT_P A A') (hB' : crT_P B B') (x) :
    crT_R (bnd_box (2 * m) x) (st_Wb C A B (crT_p _ x)) (st_Wb C' A' B' (crT_p _ x)) := by
  have h := crT_FC_R hB hC hA hB' x
  have h3 := hB.m3
  refine (h.sub (crT_Vx ?_ (bnd_box_mono (by omega) x))).smul _
  exact crT_locx_R hB h (stA_FC_pol _ (stA_Vx_pol _ _) (stA_VX_pol _ _)).1 (stA_FC_pol _ (stA_Vx_pol _ _) (stA_VX_pol _ _)).1
theorem crT_EV (hB : crT_Big L N N' m) (hC : crT_CC m C C') {A : st_Pot L N} {A' : st_Pot L N'} (hA : crT_P A A') : crT_P (st_EV C A) (st_EV C' A') := fun x => by
  have h3 := hB.m3
  have W := hB.Wd (show 2 * m ≤ 8 * m by omega) x
  have k := stA_Vx_pol A (crT_p _ x); have k' := stA_Vx_pol A' (crT_p _ x)
  exact crT_locx_R hB (crT_E W.i W.i' (hC.cg W) hC.psd hC.psd' (crT_Vx (hA x) (bnd_box_mono (by omega) x)) k.1.continuous)
    (stA_E_pol hC.psd (by omega) k).1 (stA_E_pol hC.psd' (by omega) k').1
theorem crT_PP {w : st_Cov L N} {w' : st_Cov L N'} (hB : crT_Big L N N' m) (hw : crT_CC m w w') (hC : crT_CC m C C') {A : st_Pot L N} {A' : st_Pot L N'}
    (hA : crT_P A A') : crT_P (st_PP w C A) (st_PP w' C' A') := fun x => by
  have h3 := hB.m3
  have W := hB.Wd (show 2 * m ≤ 8 * m by omega) x
  have p : ∀ {N : ℕ} {C : st_Cov L N} (hC : C.PosSemidef) (w : st_Cov L N) (A : st_Pot L N) x,
      ContDiff ℝ ∞ (st_E C (st_Wb w A A x) + (1 / 2 : ℂ) • st_Cv C (st_Vx A x) (st_VX A univ)) := fun hC w A x =>
    (stA_E_pol hC (k := 9) (by omega) (stA_Wb_pol _ w A A)).1.add (stA_pol_smul (stA_Cv_pol _ hC A A univ) (1 / 2)).1
  exact crT_locx_R hB ((crT_E W.i W.i' (hC.cg W) hC.psd hC.psd' (crT_Wb_R hB hw hA hA x) (stA_Wb_pol _ _ _ _).1.continuous).add ((crT_Cv_R hB hC hA hA x).smul _))
    (p hC.psd w A _) (p hC.psd' w' A' _)
end pot

/-! ### Blocks -/
section blk
variable {L N j : ℕ} [NeZero L]
/-- The sites of a block of `ℤ⁴`. -/
noncomputable def crT_cu (L j : ℕ) (c : Fin 4 → ℤ) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun i => Ico ((L : ℤ) ^ j * c i) ((L : ℤ) ^ j * (c i + 1))
theorem crT_mem_cu {c x : Fin 4 → ℤ} : x ∈ crT_cu L j c ↔ ∀ i, x i / (L : ℤ) ^ j = c i := by
  have h : (0 : ℤ) < (L : ℤ) ^ j := pow_pos (by exact_mod_cast NeZero.pos L) _
  simp only [crT_cu, Fintype.mem_piFinset, mem_Ico]
  refine forall_congr' fun i => ?_
  rw [Int.ediv_eq_iff_of_pos h]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
theorem crT_cu_box (c : Fin 4 → ℤ) : crT_cu L j c ⊆ bnd_box (L ^ j) (fun i => (L : ℤ) ^ j * c i) := fun x hx => crT_box.2 fun i => by
  simp only [crT_cu, Fintype.mem_piFinset, mem_Ico] at hx
  have := hx i
  rw [mul_add] at this
  push_cast; exact abs_le.2 ⟨by omega, by omega⟩
theorem crT_bk (hj : j ≤ N) (x : Fin 4 → ℤ) : (st_bk j (crT_p (L ^ N) x) : st_Blk L N j) = crT_p (L ^ (N - j)) fun i => x i / (L : ℤ) ^ j := by
  funext i
  have h : (0 : ℤ) < (L : ℤ) ^ j := pow_pos (by exact_mod_cast NeZero.pos L) _
  have e : (((crT_p (L ^ N) x i).val : ℕ) : ℤ) = x i % (L : ℤ) ^ N := by simp only [crT_p]; rw [ZMod.val_intCast]; push_cast; rfl
  have e2 : (((crT_p (L ^ N) x i).val / L ^ j : ℕ) : ℤ) = x i / (L : ℤ) ^ j - (L : ℤ) ^ (N - j) * (x i / (L : ℤ) ^ N) := by
    push_cast
    rw [e, Int.emod_def, show (L : ℤ) ^ N = (L : ℤ) ^ j * (L : ℤ) ^ (N - j) by rw [← pow_add]; congr 1; omega, mul_assoc, Int.sub_mul_ediv_left _ _ h.ne']
  have : (((crT_p (L ^ N) x i).val / L ^ j : ℕ) : ZMod (L ^ (N - j))) = ((x i / (L : ℤ) ^ j : ℤ) : ZMod (L ^ (N - j))) := by
    rw [← Int.cast_natCast, e2]; push_cast
    have : ((L : ZMod (L ^ (N - j))) ^ (N - j)) = 0 := by exact_mod_cast ZMod.natCast_self (L ^ (N - j))
    rw [this]; ring
  exact this
theorem crT_bl (hj : j ≤ N) (c : Fin 4 → ℤ) : (st_bl (crT_p (L ^ (N - j)) c : st_Blk L N j) : Finset _) = (crT_cu L j c).image (crT_p (L ^ N)) := by
  ext y
  rw [st_mem_bl hj, mem_image]
  constructor
  · intro h
    have hy : y = crT_p (L ^ N) fun i => ((y i).val : ℤ) := by funext i; simp [crT_p]
    rw [hy, crT_bk hj] at h
    have h2 : ∀ i, ∃ t : ℤ, ((y i).val : ℤ) / (L : ℤ) ^ j - c i = (L ^ (N - j) : ℕ) * t := fun i => by
      have := congrFun h i
      simp only [crT_p] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by rw [Int.cast_sub, this, sub_self])
    choose t ht using h2
    refine ⟨fun i => (y i).val - (L : ℤ) ^ N * t i, crT_mem_cu.2 fun i => ?_, ?_⟩
    · have h0 : (0 : ℤ) < (L : ℤ) ^ j := pow_pos (by exact_mod_cast NeZero.pos L) _
      rw [show (L : ℤ) ^ N = (L : ℤ) ^ j * (L : ℤ) ^ (N - j) by rw [← pow_add]; congr 1; omega, mul_assoc, Int.sub_mul_ediv_left _ _ h0.ne']
      have := ht i; push_cast at this; linarith
    · funext i
      have : ((L : ZMod (L ^ N)) ^ N) = 0 := by exact_mod_cast ZMod.natCast_self (L ^ N)
      simp only [crT_p]; push_cast; rw [this, ZMod.natCast_zmod_val]; ring
  · rintro ⟨x, hx, rfl⟩
    rw [crT_bk hj]; exact congrArg _ (funext (crT_mem_cu.1 hx))
end blk
end Rg
