import FixedCoupling.RgCov7

/-!
notes/t3_covariance.md, Section 2, Lemma 1 (a). `cov_Gam` is the kernel of `(7c(1+a_Δ))⁻¹ ∫_{T₁}^{T₂} t φ*_t dt`.
Continuity in `a`, zero at distance `≥ T₂`, symmetry, independence of the volume, positivity on the torus and on `ℤ⁴`,
for `0 ≤ T₁`, any `T₂`, and `0 ≤ a ≤ 1`. The text has `T₁ = T_j`, `T₂ ≤ T_{j+1} ≤ L^{j+1}/2` and `n = L^N`.
Difference: more general cuts; isometries as in `RgCov7`. The distance is the graph distance, which is at least the
sup distance of the text.
-/

open MeasureTheory Filter Topology Polynomial Matrix
open scoped Real

namespace Rg

variable {N : ℕ} {h f : ℝ → ℝ}

lemma cov_CC.pow {p : ℝ → ℝ[X]} (hp : cov_CC p) (n : ℕ) : cov_CC fun v => p v ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact cov_CC_const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hp

lemma cov_CC_shift (p : ℝ[X]) : cov_CC fun c => p.comp (X + C c) := by
  have h1 : cov_CC fun c : ℝ => (X + C c : ℝ[X]) := fun n => by
    simp only [coeff_add, coeff_C]
    split_ifs <;> fun_prop
  intro n
  simp only [comp_eq_sum_left, Polynomial.sum, finsetSum_coeff]
  exact continuous_finsetSum _ fun i _ => (cov_CC_const (C (p.coeff i))).mul (h1.pow i) n

section ker
variable {G : Type*} [AddCommGroup G] {ι : Type*} [Fintype ι]

/-- The kernel is continuous in the mass. -/
lemma cov_ker_cont (e : ι → G) (k : ℝ) (p : ℝ[X]) (x : G) :
    Continuous fun m2 => cov_ker e k m2 p x := by
  have h1 : ∀ m2, cov_al e k m2 = aeval (cov_al e k 0) (X + C (k * m2) : ℝ[X]) := fun m2 => by
    rw [map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, cov_al, cov_al, zero_smul,
      add_zero, smul_add, smul_smul]
  have h2 : ∀ m2, cov_ker e k m2 p x = ∑ n ∈ Finset.range (p.natDegree + 1),
      (p.comp (X + C (k * m2))).coeff n * ((cov_al e k 0) ^ n).coeff x := fun m2 => by
    rw [cov_ker, h1, ← aeval_comp, aeval_eq_sum_range' (n := p.natDegree + 1),
      AddMonoidAlgebra.coeff_sum, sum_apply]
    · exact Finset.sum_congr rfl fun n _ => by
        rw [AddMonoidAlgebra.coeff_smul, _root_.smul_apply, smul_eq_mul]
    · rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact Nat.lt_succ_self _
  simp only [h2]
  exact continuous_finsetSum _ fun n _ =>
    ((cov_CC_shift p n).comp (continuous_const.mul continuous_id)).mul_const _

/-- `t P_t` has the coefficients `H(k/t)`. -/
lemma cov_ker_P (H : cov_Cut N h f) (e : ι → G) (k m2 : ℝ) {t : ℝ} (ht : 0 < t) {n : ℕ}
    (hn : t ≤ n) (x : G) :
    t * cov_ker e k m2 (cov_P h t) x =
      ∑ i ∈ cov_S n, cov_conv h h (i / t) * cov_ker e k m2 (cov_T i) x := by
  have hsub : cov_S t ⊆ cov_S n := fun i hi => by
    rw [cov_mem_S] at hi ⊢
    exact hi.trans (Nat.sub_le_sub_right (Nat.ceil_mono hn) 1)
  rw [← Finset.sum_subset hsub, cov_ker, cov_P, map_sum, AddMonoidAlgebra.coeff_sum, sum_apply,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_eq_C_mul, map_smul, AddMonoidAlgebra.coeff_smul, _root_.smul_apply, smul_eq_mul, cov_ker]
    field_simp
  · intro i _ hi
    rw [H.conv_supp, zero_mul]
    rw [abs_div, abs_of_pos ht, le_div_iff₀ ht, one_mul]
    exact cov_notMem_S ht hi

lemma cov_conv_int (H : cov_Cut N h f) (i : ℤ) {T1 T2 : ℝ} :
    IntegrableOn (fun t : ℝ => cov_conv h h (i / t)) (Set.Ioc T1 T2) := by
  have hc := H.conv_cont
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hB' : ∀ s, ‖cov_conv h h s‖ ≤ max B 0 := fun s => by
    by_cases hs : |s| ≤ 1
    · exact (hB s (abs_le.1 hs)).trans (le_max_left _ _)
    · rw [H.conv_supp s (not_le.1 hs).le, norm_zero]; exact le_max_right _ _
  refine Integrable.mono' (g := fun _ => max B 0) (integrableOn_const (by simp)) ?_
    (ae_of_all _ fun t => hB' _)
  exact (hc.measurable.comp (measurable_const.div measurable_id)).aestronglyMeasurable

/-- The kernel of the piece `(c·7(1+a_Δ))⁻¹ ∫_{T₁}^{T₂} t φ*_t dt` of the covariance, `a_Δ`, `a` as in
the text. On `ℤ⁴`, on a torus, or on any other abelian group. -/
noncomputable def cov_Gam (h f : ℝ → ℝ) (e : ι → G) (aD a T1 T2 : ℝ) (x : G) : ℝ :=
  (7 * cov_c f * (1 + aD))⁻¹ * ∫ t in Set.Ioc T1 T2, t * cov_ker e (1/7) (a / (1 + aD)) (cov_P h t) x

/-- The integral over `t` is a finite sum. -/
lemma cov_Gam_sum (H : cov_Cut N h f) (e : ι → G) (aD a : ℝ) {T1 T2 : ℝ} (hT : 0 ≤ T1) (x : G) :
    cov_Gam h f e aD a T1 T2 x = (7 * cov_c f * (1 + aD))⁻¹ * ∑ i ∈ cov_S ⌈T2⌉₊,
      (∫ t in Set.Ioc T1 T2, cov_conv h h (i / t)) * cov_ker e (1/7) (a / (1 + aD)) (cov_T i) x := by
  rw [cov_Gam]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioc fun t ht =>
    cov_ker_P H e (1/7) (a / (1 + aD)) (lt_of_le_of_lt hT ht.1) (ht.2.trans (Nat.le_ceil T2)) x,
    integral_finsetSum _ fun i _ => (cov_conv_int H i).mul_const _]
  exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _

lemma cov_Gam_int (H : cov_Cut N h f) (e : ι → G) (k m2 : ℝ) {T1 T2 : ℝ} (hT : 0 ≤ T1) (x : G) :
    IntegrableOn (fun t => t * cov_ker e k m2 (cov_P h t) x) (Set.Ioc T1 T2) := by
  refine IntegrableOn.congr_fun ?_ (fun t ht =>
    (cov_ker_P H e k m2 (lt_of_le_of_lt hT ht.1) (ht.2.trans (Nat.le_ceil T2)) x).symm) measurableSet_Ioc
  exact integrable_finsetSum _ fun i _ => (cov_conv_int H i).mul_const _

/-- **Lemma 1 (a), continuity in `a`.** -/
theorem cov_Gam_cont (H : cov_Cut N h f) (e : ι → G) (aD : ℝ) {T1 T2 : ℝ} (hT : 0 ≤ T1) (x : G) :
    Continuous fun a => cov_Gam h f e aD a T1 T2 x := by
  simp only [cov_Gam_sum H e aD _ hT x]
  have h1 : ∀ i : ℤ, Continuous fun a : ℝ => cov_ker e (1/7) (a / (1 + aD)) (cov_T i) x := fun i =>
    (cov_ker_cont e (1/7) (cov_T i) x).comp (continuous_id.div_const (1 + aD))
  fun_prop

/-- **Lemma 1 (a), range**: the piece vanishes at distance `T₂` and more. -/
theorem cov_Gam_range {e : ι → G} {l : G → ℕ} (L : cov_Len e l) (aD a : ℝ) {T1 T2 : ℝ} (hT : 0 ≤ T1)
    (x : G) (hx : T2 ≤ l x) : cov_Gam h f e aD a T1 T2 x = 0 := by
  rw [cov_Gam, setIntegral_congr_fun (g := fun _ => (0:ℝ)) measurableSet_Ioc]
  · simp
  · intro t ht
    simp only
    rw [cov_ker_rng L, mul_zero]
    have h1 := cov_P_degree h (lt_of_le_of_lt hT ht.1)
    exact_mod_cast h1.trans_le (ht.2.trans hx)

/-- **Lemma 1 (a), symmetry** under the automorphisms that permute the `± eᵢ`. -/
theorem cov_Gam_iso (σ : G ≃+ G) (e : ι → G) (q : Equiv.Perm ι)
    (hσ : ∀ i, σ (e i) = e (q i) ∨ σ (e i) = -e (q i)) (aD a T1 T2 : ℝ) (x : G) :
    cov_Gam h f e aD a T1 T2 (σ x) = cov_Gam h f e aD a T1 T2 x := by
  simp only [cov_Gam, cov_ker_iso σ e q hσ]

/-- In particular `Γ(x,y) = Γ(y,x)`. -/
theorem cov_Gam_neg (e : ι → G) (aD a T1 T2 : ℝ) (x : G) :
    cov_Gam h f e aD a T1 T2 (-x) = cov_Gam h f e aD a T1 T2 x :=
  cov_Gam_iso (AddEquiv.neg G) e 1 (fun i => Or.inr rfl) aD a T1 T2 x

end ker

/-- **Lemma 1 (a), independence of the volume.** For `T₂ ≤ n/2` the piece on the torus `(ℤ/n)⁴` is
the piece on `ℤ⁴`, at all points with coordinates below `n/2`. (At the other points of the torus both
are zero, by `cov_Gam_range`.) -/
theorem cov_Gam_torus (n : ℕ) (aD a : ℝ) {T1 T2 : ℝ} (hT : 0 ≤ T1) (hn : 2 * T2 ≤ n) (x : Fin 4 → ℤ)
    (hx : ∀ i, 2 * (x i).natAbs < n) :
    cov_Gam h f (cov_unit n) aD a T1 T2 (cov_pr n x) = cov_Gam h f cov_unitZ aD a T1 T2 x := by
  rw [cov_Gam, cov_Gam]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [cov_ker_torus n _ _ _ _ x hx]
  have h1 := cov_P_degree h (lt_of_le_of_lt hT ht.1)
  have : (2 * (cov_P h t).natDegree : ℝ) < n := by linarith [ht.2]
  exact_mod_cast this

section psd
variable {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] {ι : Type*} [Fintype ι]

/-- `P_t(λ)` is positive semidefinite, also for mass zero. -/
lemma cov_P_quad (H : cov_Cut N h f) (hN : 1 ≤ N) (e : ι → V) {k m2 : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m2)
    (h4 : 4 * k * Fintype.card ι + k * m2 ≤ 4) {t : ℝ} (ht : 0 < t) (w : V → ℝ) :
    0 ≤ ∑ x, ∑ y, w x * w y * (aeval (cov_lam e k m2) (cov_P h t)) x y := by
  have hc : ∀ x y, Continuous fun v => w x * w y *
      ∑ i, ∑ u, cov_fac h (cov_lam e k m2) (cov_Dd e k m2) (cov_Fd e k m2) t v i x u *
        cov_fac h (cov_lam e k m2) (cov_Dd e k m2) (cov_Fd e k m2) t v i y u := fun x y =>
    continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun u _ =>
      (cov_fac_cont H t i x u).mul (cov_fac_cont H t i y u))
  have h1 : ∀ x y, w x * w y * (aeval (cov_lam e k m2) (cov_P h t)) x y =
      ∫ v in (-(1/2):ℝ)..(1/2), w x * w y *
      ∑ i, ∑ u, cov_fac h (cov_lam e k m2) (cov_Dd e k m2) (cov_Fd e k m2) t v i x u *
        cov_fac h (cov_lam e k m2) (cov_Dd e k m2) (cov_Fd e k m2) t v i y u := fun x y => by
    rw [intervalIntegral.integral_const_mul, cov_mat_split H hN ht]
    congr 1
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [cov_fac_sum (cov_lam_sq e hk hm) (cov_lam_sq' e hk h4), Matrix.sum_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
  simp only [h1]
  simp only [← intervalIntegral.integral_finsetSum fun y _ => (hc _ y).intervalIntegrable _ _]
  rw [← intervalIntegral.integral_finsetSum fun x _ =>
    (continuous_finsetSum _ fun y _ => hc x y).intervalIntegrable _ _]
  refine intervalIntegral.integral_nonneg (by norm_num) fun v _ => ?_
  have h2 : ∑ x, ∑ y, w x * w y *
      ∑ i, ∑ u, cov_fac h (cov_lam e k m2) (cov_Dd e k m2) (cov_Fd e k m2) t v i x u *
        cov_fac h (cov_lam e k m2) (cov_Dd e k m2) (cov_Fd e k m2) t v i y u =
      ∑ i, ∑ u, (∑ x, w x * cov_fac h (cov_lam e k m2) (cov_Dd e k m2) (cov_Fd e k m2) t v i x u) ^ 2 := by
    simp only [pow_two, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    symm
    calc _ = ∑ i, ∑ x, ∑ u, ∑ y, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ x, ∑ y, ∑ u, _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_comm
      _ = ∑ x, ∑ i, ∑ y, ∑ u, _ := Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ i, ∑ u, _ := Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => by ring
  rw [h2]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end psd

lemma cov_param {aD a : ℝ} (hD : |aD| ≤ 1/2) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    0 < 1 + aD ∧ 0 ≤ a / (1 + aD) ∧
      4 * (1/7 : ℝ) * Fintype.card (Fin 4) + 1/7 * (a / (1 + aD)) ≤ 4 := by
  have hD' := abs_le.1 hD
  have h2 : a / (1 + aD) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨by linarith, div_nonneg ha (by linarith), ?_⟩
  simp; linarith

/-- **Lemma 1 (a), positivity on the torus**, for `0 ≤ a ≤ 1`. -/
theorem cov_Gam_psd (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) (n : ℕ) [NeZero n] {aD a : ℝ}
    (hD : |aD| ≤ 1/2) (ha : 0 ≤ a) (ha1 : a ≤ 1) {T1 T2 : ℝ} (hT : 0 ≤ T1)
    (w : (Fin 4 → ZMod n) → ℝ) :
    0 ≤ ∑ x, ∑ y, w x * w y * cov_Gam h f (cov_unit n) aD a T1 T2 (y - x) := by
  obtain ⟨hD1, hm, h4⟩ := cov_param hD ha ha1
  have hc := H.c_pos hN h0
  have hi := fun x : Fin 4 → ZMod n =>
    cov_Gam_int (T2 := T2) H (cov_unit n) (1/7) (a / (1 + aD)) hT x
  have e : ∑ x, ∑ y, w x * w y * cov_Gam h f (cov_unit n) aD a T1 T2 (y - x) =
      (7 * cov_c f * (1 + aD))⁻¹ * ∫ t in Set.Ioc T1 T2, t * ∑ x, ∑ y, w x * w y *
        (aeval (cov_lam (cov_unit n) (1/7) (a / (1 + aD))) (cov_P h t)) x y := by
    have e1 : ∀ t : ℝ, t * ∑ x, ∑ y, w x * w y *
        (aeval (cov_lam (cov_unit n) (1/7) (a / (1 + aD))) (cov_P h t)) x y = ∑ x, ∑ y, w x * w y *
        (t * cov_ker (cov_unit n) (1/7) (a / (1 + aD)) (cov_P h t) (y - x)) := fun t => by
      simp only [Finset.mul_sum, cov_aeval_ker]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    simp only [e1]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hi (y - x)).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => (hi (y - x)).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_const_mul, cov_Gam]; ring
  rw [e]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun t ht => ?_)
  have ht0 : 0 < t := lt_of_le_of_lt hT ht.1
  exact mul_nonneg ht0.le (cov_P_quad H (by omega) _ (by norm_num) hm h4 ht0 w)

/-- **Lemma 1 (a), positivity on `ℤ⁴`**, for finitely many points. -/
theorem cov_Gam_psdZ (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) {aD a : ℝ}
    (hD : |aD| ≤ 1/2) (ha : 0 ≤ a) (ha1 : a ≤ 1) {T1 T2 : ℝ} (hT : 0 ≤ T1)
    (Y : Finset (Fin 4 → ℤ)) (w : (Fin 4 → ℤ) → ℝ) :
    0 ≤ ∑ x ∈ Y, ∑ y ∈ Y, w x * w y * cov_Gam h f cov_unitZ aD a T1 T2 (y - x) := by
  classical
  -- a torus so large that nothing overlaps
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ x ∈ Y, ∀ i, (x i).natAbs ≤ B := by
    refine ⟨∑ x ∈ Y, ∑ i, (x i).natAbs, fun x hx i => ?_⟩
    exact (Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun x : Fin 4 → ℤ => ∑ i, (x i).natAbs)
        (fun _ _ => Nat.zero_le _) hx)
  set n : ℕ := 4 * B + 2 * ⌈T2⌉₊ + 1 with hn
  have : NeZero n := ⟨by omega⟩
  have hnT : 2 * T2 ≤ n := by
    have := Nat.le_ceil T2
    rw [hn]; push_cast; have : (0:ℝ) ≤ B := Nat.cast_nonneg _; linarith
  have hdiff : ∀ x ∈ Y, ∀ y ∈ Y, ∀ i, 2 * ((y - x) i).natAbs < n := fun x hx y hy i => by
    have h1 := hB x hx i
    have h2 := hB y hy i
    have h3 : ((y - x) i).natAbs ≤ (y i).natAbs + (x i).natAbs := Int.natAbs_sub_le _ _
    omega
  have hinj : Set.InjOn (cov_pr n) (Y : Set (Fin 4 → ℤ)) := by
    intro x hx y hy hxy
    ext i
    have h1 : ((x i : ℤ) : ZMod n) = (y i : ZMod n) := congrFun hxy i
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    obtain ⟨c, hc⟩ := h1
    have h2 := hdiff x hx y hy i
    rw [Pi.sub_apply] at h2
    have hc0 : c = 0 := by
      by_contra h0
      have h2 : n ≤ (y i - x i).natAbs := by
        rw [hc, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 h0)
      omega
    subst hc0; omega
  set W : (Fin 4 → ZMod n) → ℝ := fun z => ∑ x ∈ Y, if cov_pr n x = z then w x else 0 with hW
  have key := cov_Gam_psd H hN h0 n hD ha ha1 (T2 := T2) hT W
  have e : ∑ z, ∑ z', W z * W z' * cov_Gam h f (cov_unit n) aD a T1 T2 (z' - z) =
      ∑ x ∈ Y, ∑ y ∈ Y, w x * w y * cov_Gam h f (cov_unit n) aD a T1 T2 (cov_pr n y - cov_pr n x) := by
    have e1 : ∀ F : (Fin 4 → ZMod n) → ℝ, ∑ z, W z * F z = ∑ x ∈ Y, w x * F (cov_pr n x) := by
      intro F
      simp only [hW, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by simp
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [e1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [e1 fun z' => cov_Gam h f (cov_unit n) aD a T1 T2 (z' - cov_pr n x)]
  rw [e] at key
  refine key.trans_eq (Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_)
  rw [← map_sub, cov_Gam_torus n aD a hT hnT _ (hdiff x hx y hy)]

end Rg
