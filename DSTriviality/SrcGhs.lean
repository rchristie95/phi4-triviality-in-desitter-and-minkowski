module

public import DSTriviality.SrcWalk
public import DSTriviality.LyLaw
public import DSTriviality.Homog

/-!
# The GHS inequality for site-dependent parameters

Another unit of the field at each site makes all single-site laws equal.  So the GHS inequality holds for all finite `φ⁴` models with couplings that are non-negative between different sites.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Src (lin lin_meas lin_cont four_phi4 st)
open Spin (phi4 phi4_law)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ} {K : Matrix ι ι ℝ} {h : ι → ℝ}

lemma avH_ratio (hl : ∀ i, 0 < lam i) (p : (ι → ℝ) → ℝ) : avH lam b K h p = avg lam b K (fun φ => p φ * exp (lin h φ)) / avg lam b K fun φ => exp (lin h φ) := by
  unfold avH avg Zs
  simp only [one_mul]
  rw [div_div_div_cancel_right₀ (part_pos hl K).ne']

/-- The unit of the field. -/
noncomputable def cU (lam : ι → ℝ) (x : ι) : ℝ := (√√(lam x))⁻¹

/-- The couplings in these units. -/
noncomputable def KU (lam b : ι → ℝ) (K : Matrix ι ι ℝ) : Matrix ι ι ℝ := KK K (cU lam) + Matrix.diagonal fun x => 0 - b x * cU lam x ^ 2

lemma cU_pos (hl : ∀ i, 0 < lam i) (x : ι) : 0 < cU lam x := inv_pos.2 (sqrt_pos.2 (sqrt_pos.2 (hl x)))

lemma avH_st (hl : ∀ i, 0 < lam i) (p : (ι → ℝ) → ℝ) : avH lam b K h p = ∫ φ, p (fun x => cU lam x * φ x) ∂st (phi4 (1 / 4) 0) (KU lam b K) fun x => cU lam x * h x := by
  have L := phi4_law (l := 1 / 4) (by norm_num) 0
  have e : ∀ f : (ι → ℝ) → ℝ, avg lam b K f = Spin.ev (phi4 (1 / 4) 0) (KU lam b K) fun φ => f fun x => cU lam x * φ x := fun f => by
    rw [avg_rs lam b K (cU_pos hl), avg_sh _ _ _ 0, ← Src.st_ev, Src.st_avg (by norm_num)]
    congr 1
    ext x
    have := hl x
    have h2 : √√(lam x) ^ 4 = lam x := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt this.le]
    unfold cU; rw [inv_pow, h2]; field_simp
  rw [avH_ratio hl, e, e, Src.st_evl L]
  have l : ∀ φ : ι → ℝ, lin h (fun x => cU lam x * φ x) = lin (fun x => cU lam x * h x) φ := fun φ => Finset.sum_congr rfl fun x _ => by ring
  simp only [l]

section
variable (hl : ∀ i, 0 < lam i) (hK : ∀ x y, x ≠ y → 0 ≤ K x y) (h0 : ∀ x, 0 ≤ h x)
include hl hK h0

lemma KU_nn (x y : ι) (n : x ≠ y) : 0 ≤ KU lam b K x y := by
  unfold KU
  rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ n, add_zero]
  unfold KK
  exact mul_nonneg (hK x y n) (mul_nonneg (cU_pos hl x).le (cU_pos hl y).le)

lemma mH_nn (x : ι) : 0 ≤ mH lam b K h x := by
  have L := phi4_law (l := 1 / 4) (by norm_num) 0
  unfold mH
  rw [avH_st hl, integral_const_mul]
  exact mul_nonneg (cU_pos hl x).le (Src.mn_nonneg L (KU_nn hl hK h0) (fun x => mul_nonneg (cU_pos hl x).le (h0 x)) x)

/-- The covariances are at most the ones without source. -/
lemma cov_le (x y : ι) : avH lam b K h (fun φ => φ x * φ y) - mH lam b K h x * mH lam b K h y ≤ S2 lam b K x y := by
  have L := phi4_law (l := 1 / 4) (by norm_num) 0
  have g := Src.ghs_cov L (four_phi4 (by norm_num) 0) (KU_nn (b := b) hl hK h0) (h := 0) (h' := fun x => cU lam x * h x) (fun _ => le_rfl) (fun x => mul_nonneg (cU_pos hl x).le (h0 x)) x y
  have c := mul_nonneg (cU_pos hl x).le (cU_pos hl y).le
  have e2 : ∀ h : ι → ℝ, avH lam b K h (fun φ => φ x * φ y) = cU lam x * cU lam y * ∫ φ, φ x * φ y ∂st (phi4 (1 / 4) 0) (KU lam b K) fun x => cU lam x * h x := fun h => by
    rw [avH_st hl, ← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun φ => by ring)
  have e1 : ∀ (h : ι → ℝ) (x : ι), mH lam b K h x = cU lam x * ∫ φ, φ x ∂st (phi4 (1 / 4) 0) (KU lam b K) fun x => cU lam x * h x := fun h x => by
    unfold mH; rw [avH_st hl, integral_const_mul]
  have z : (fun x => cU lam x * (0 : ι → ℝ) x) = 0 := by ext x; simp
  have o : mH lam b K 0 x = 0 := by unfold mH; rw [avH_zero hl]; exact avg_odd lam b K fun _ => rfl
  have s : S2 lam b K x y = avH lam b K 0 fun φ => φ x * φ y := (avH_zero hl _).symm
  have i0 : ∫ φ, φ x ∂st (phi4 (1 / 4) 0) (KU lam b K) 0 = 0 := by
    rw [e1, z] at o; exact (mul_eq_zero.1 o).resolve_left (cU_pos hl x).ne'
  rw [s, e2, e2, e1, e1, z]
  unfold Src.cv at g
  rw [i0, zero_mul, sub_zero] at g
  have := mul_le_mul_of_nonneg_left g c
  linarith

/-- `m ≤ G h`. -/
lemma mH_le (x : ι) : mH lam b K h x ≤ ∑ z, S2 lam b K x z * h z := by
  have L := phi4_law (l := 1 / 4) (by norm_num) 0
  set k : ι → ℝ := fun x => cU lam x * h x with hk
  set ν := fun s : ℝ => st (phi4 (1 / 4) 0) (KU lam b K) (0 + s • k) with hν
  have k0 : ∀ x, 0 ≤ k x := fun x => mul_nonneg (cU_pos hl x).le (h0 x)
  have d := fun s => Src.mn_deriv L (KU lam b K) 0 k x s
  have z0 : Src.mn (ν 0) x = 0 := by
    have o : mH lam b K 0 x = 0 := by unfold mH; rw [avH_zero hl]; exact avg_odd lam b K fun _ => rfl
    unfold mH at o
    rw [avH_st hl, integral_const_mul] at o
    have := (mul_eq_zero.1 o).resolve_left (cU_pos hl x).ne'
    have e : (0 : ι → ℝ) + (0 : ℝ) • k = fun x => cU lam x * (0 : ι → ℝ) x := by ext; simp
    simp only [hν, e]; exact this
  have c0 : ∀ z, Src.cv (st (phi4 (1 / 4) 0) (KU lam b K) 0) x z * (cU lam x * cU lam z) = S2 lam b K x z := fun z => by
    have s : S2 lam b K x z = avH lam b K 0 fun φ => φ x * φ z := (avH_zero hl _).symm
    rw [s, avH_st hl]
    have e : (fun x => cU lam x * (0 : ι → ℝ) x) = 0 := by ext; simp
    have z0' : ∫ φ, φ x ∂st (phi4 (1 / 4) 0) (KU lam b K) 0 = 0 := by simp only [hν, zero_smul, add_zero] at z0; exact z0
    rw [e]
    unfold Src.cv
    rw [z0', zero_mul, sub_zero, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun φ => by ring)
  have m := image_le_of_deriv_right_le_deriv_boundary (f := fun s => Src.mn (ν s) x) (a := 0) (b := 1) (B := fun s => s * ∑ z, k z * Src.cv (st (phi4 (1 / 4) 0) (KU lam b K) 0) x z)
    (B' := fun _ => ∑ z, k z * Src.cv (st (phi4 (1 / 4) 0) (KU lam b K) 0) x z)
    (fun s _ => (d s).continuousAt.continuousWithinAt) (fun s _ => (d s).hasDerivWithinAt) (by simp only [z0, zero_mul]; exact le_rfl) (by fun_prop)
    (fun s _ => by simpa using ((hasDerivAt_id s).mul_const _).hasDerivWithinAt) (fun s hs => Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (Src.ghs_cov L (four_phi4 (by norm_num) 0) (KU_nn (b := b) hl hK h0) (h := 0) (fun _ => le_rfl) (fun x => by simpa using mul_nonneg hs.1 (k0 x)) x z) (k0 z)) (Set.right_mem_Icc.2 zero_le_one)
  have e : mH lam b K h x = cU lam x * Src.mn (ν 1) x := by
    unfold mH; rw [avH_st hl, integral_const_mul]
    simp only [hν, zero_add, one_smul]; rfl
  rw [e]
  refine (mul_le_mul_of_nonneg_left m (cU_pos hl x).le).trans (le_of_eq ?_)
  rw [one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← c0 z]; simp only [hk]; ring
end

/-- The partition function in a source. -/
noncomputable def ZH (lam b : ι → ℝ) (K : Matrix ι ι ℝ) (h : ι → ℝ) : ℝ := ∫ φ, exp (lin h φ) * weight lam b K φ

lemma ZH_pos (hl : ∀ i, 0 < lam i) (h : ι → ℝ) : 0 < ZH lam b K h := by
  have := Zs_pos (b := b) (K := K) (h := h) hl 1
  unfold Zs at this
  simp only [one_mul] at this
  exact this

/-- **The derivative of the free energy along a source.** -/
lemma log_ZH (hl : ∀ i, 0 < lam i) (h g : ι → ℝ) (s : ℝ) : HasDerivAt (fun s : ℝ => log (ZH lam b K (h + s • g))) (∑ z, g z * mH lam b K (h + s • g) z) s := by
  have t : Tame fun φ => exp (lin h φ) := by simpa using tame_exps h 1
  have d := Zs_deriv (b := b) (K := K) (h := g) hl t s
  have e : ∀ s : ℝ, Zs lam b K g (fun φ => exp (lin h φ)) s = ZH lam b K (h + s • g) := fun s => by
    unfold Zs ZH; simp only [Src.lin_add, Src.lin_smul, exp_add]
  have d' : HasDerivAt (fun s : ℝ => ZH lam b K (h + s • g)) (Zs lam b K g (fun φ => exp (lin h φ) * lin g φ) s) s := by
    refine d.congr_of_eventuallyEq (Eventually.of_forall fun s => (e s).symm)
  refine (d'.log (ZH_pos hl _).ne').congr_deriv ?_
  have m : ∀ z, mH lam b K (h + s • g) z = (∫ φ, φ z * exp (lin (h + s • g) φ) * weight lam b K φ) / ZH lam b K (h + s • g) := fun z => by
    unfold mH avH Zs ZH; simp only [one_mul]
  simp only [m, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun z _ => ?_]
  · unfold Zs
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only [Src.lin_add, Src.lin_smul, exp_add]
    unfold lin
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  · have := Zs_int (b := b) (K := K) (h := h + s • g) hl (Tame.coord z) 1
    simp only [one_mul] at this
    exact this.const_mul _

end DSTriviality.PhiFour
