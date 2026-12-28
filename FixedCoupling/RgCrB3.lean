import FixedCoupling.RgCrB0
/-!
# Package C8, part 3: the covariance that remains after the scales below `T`

`crB_G m² T z = (7c)⁻¹ ∫_T^∞ t φ*_t(z) dt` on the torus of side `M`: the matrix `crB_G (y-x)` is `(-Δ+m²)⁻¹` minus the pieces up to `T`.
* `crB_G_eq`, `crB_G_psd`;
* `crB_G_diff`: `k ≥ 1` differences are at most `C T^{-(k+2)}`, uniformly in the torus and in `m²`;
* `crB_G_val`: the value itself is at most `(m² M⁴)⁻¹ + 4 M C T⁻³` (the first term is the zero mode).
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix Polynomial
open scoped NNReal
namespace Rg
section
variable {Nh : ℕ} {h f : ℝ → ℝ} {M : ℕ} [NeZero M]

noncomputable def crB_G (h f : ℝ → ℝ) (M : ℕ) (m2 T : ℝ) (z : Fin 4 → ZMod M) : ℝ :=
  (7 * cov_c f)⁻¹ * ∫ t in Set.Ioi T, t * cov_ker (cov_unit M) (1/7) m2 (cov_P h t) z

/-- The inverse as an integral. -/
lemma crB_inv (H : cov_Cut Nh h f) (hN : 2 ≤ Nh) (h0 : f 0 ≠ 0) {m2 : ℝ} (hm : 0 < m2) (hm1 : m2 ≤ 1) (x y : Fin 4 → ZMod M) :
    IntegrableOn (fun t => t * cov_ker (cov_unit M) (1/7) m2 (cov_P h t) (y - x)) (Set.Ioi 0) ∧
      (cov_lam (cov_unit M) 1 m2)⁻¹ x y = crB_G h f M m2 0 (y - x) := by
  have h4 : 4 * (1/7 : ℝ) * Fintype.card (Fin 4) + 1/7 * m2 ≤ 4 := by simp; linarith
  have p := cov_lam_pos (cov_unit M) (by norm_num : (0:ℝ) < 1/7) hm
  have q : ((4 : Matrix (Fin 4 → ZMod M) (Fin 4 → ZMod M) ℝ) - cov_lam (cov_unit M) (1/7) m2).PosSemidef := by
    rw [cov_lam_sq' (cov_unit M) (by norm_num) h4]
    refine Matrix.posSemidef_sum _ fun i _ => ?_
    have := Matrix.posSemidef_conjTranspose_mul_self (cov_Fd (cov_unit M) (1/7) m2 i)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨a, b⟩ := cov_mat_int H hN h0 p q x y
  simp only [cov_aeval_ker] at a b
  refine ⟨a, ?_⟩
  have c := cov_C_eq (cov_unit M) (aD := 0) (by norm_num) hm
  have e : cov_lam (cov_unit M) 1 m2 = (1 + 0 : ℝ) • cov_lap (cov_unit M) + m2 • (1 : Matrix (Fin 4 → ZMod M) (Fin 4 → ZMod M) ℝ) := by
    rw [cov_lam, one_smul, add_zero, one_smul]
  rw [e, c, crB_G, b, Matrix.smul_apply, smul_eq_mul]
  have cp := H.c_pos hN h0
  simp only [add_zero, div_one, mul_one]
  field_simp

lemma crB_int (H : cov_Cut Nh h f) (hN : 2 ≤ Nh) (h0 : f 0 ≠ 0) {m2 T : ℝ} (hm : 0 < m2) (hm1 : m2 ≤ 1) (hT : 0 ≤ T) (z : Fin 4 → ZMod M) :
    IntegrableOn (fun t => t * cov_ker (cov_unit M) (1/7) m2 (cov_P h t) z) (Set.Ioi T) := by
  have := (crB_inv H hN h0 hm hm1 0 z).1
  rw [sub_zero] at this
  exact this.mono_set (Set.Ioi_subset_Ioi hT)

theorem crB_G_eq (H : cov_Cut Nh h f) (hN : 2 ≤ Nh) (h0 : f 0 ≠ 0) {m2 T : ℝ} (hm : 0 < m2) (hm1 : m2 ≤ 1) (hT : 0 ≤ T) (x y : Fin 4 → ZMod M) :
    (cov_lam (cov_unit M) 1 m2)⁻¹ x y = cov_Gam h f (cov_unit M) 0 m2 0 T (y - x) + crB_G h f M m2 T (y - x) := by
  have dj : Disjoint (Set.Ioc 0 T) (Set.Ioi T) := Set.disjoint_left.2 fun t a b => not_lt.2 a.2 b
  rw [(crB_inv H hN h0 hm hm1 x y).2, crB_G, crB_G, cov_Gam, ← Set.Ioc_union_Ioi_eq_Ioi hT,
    setIntegral_union dj measurableSet_Ioi
      ((crB_inv H hN h0 hm hm1 x y).1.mono_set Set.Ioc_subset_Ioi_self) (crB_int H hN h0 hm hm1 hT _), mul_add]
  simp only [add_zero, div_one, mul_one]

omit [NeZero M] in
lemma crB_G_neg (m2 T : ℝ) (z : Fin 4 → ZMod M) : crB_G h f M m2 T (-z) = crB_G h f M m2 T z := by
  unfold crB_G
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [show cov_ker (cov_unit M) (1/7) m2 (cov_P h t) (-z) = _ from cov_ker_iso (AddEquiv.neg _) (cov_unit M) 1 (fun i => Or.inr rfl) (1/7) m2 (cov_P h t) z]

theorem crB_G_psd (H : cov_Cut Nh h f) (hN : 2 ≤ Nh) (h0 : f 0 ≠ 0) {m2 T : ℝ} (hm : 0 < m2) (hm1 : m2 ≤ 1) (hT : 0 ≤ T) :
    (Matrix.of fun x y : Fin 4 → ZMod M => crB_G h f M m2 T (y - x)).PosSemidef := by
  have h4 : 4 * (1/7 : ℝ) * Fintype.card (Fin 4) + 1/7 * m2 ≤ 4 := by simp; linarith
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
  · ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [← crB_G_neg, neg_sub]
  have hc := H.c_pos hN h0
  have e : star w ⬝ᵥ (Matrix.of fun x y : Fin 4 → ZMod M => crB_G h f M m2 T (y - x)) *ᵥ w =
      (7 * cov_c f)⁻¹ * ∫ t in Set.Ioi T, t * ∑ x, ∑ y, w x * w y * (aeval (cov_lam (cov_unit M) (1/7) m2) (cov_P h t)) x y := by
    have e1 : ∀ t : ℝ, t * ∑ x, ∑ y, w x * w y * (aeval (cov_lam (cov_unit M) (1/7) m2) (cov_P h t)) x y = ∑ x, ∑ y, w x * w y *
        (t * cov_ker (cov_unit M) (1/7) m2 (cov_P h t) (y - x)) := fun t => by
      simp only [Finset.mul_sum, cov_aeval_ker]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hi := fun z => crB_int H hN h0 hm hm1 hT (M := M) z
    simp only [e1]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hi (y - x)).const_mul _, Finset.mul_sum]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => (hi (y - x)).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_const_mul, crB_G]; ring
  rw [e]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  have ht0 : 0 < t := lt_of_le_of_lt hT ht
  exact mul_nonneg ht0.le (cov_P_quad H (by omega) _ (by norm_num) hm.le h4 ht0 w)

/-- **Differences of order `k ≥ 1`.** -/
theorem crB_G_diff (H : cov_Cut Nh h f) (hN : 2 ≤ Nh) (h0 : f 0 ≠ 0) {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 8 ≤ 2 * Nh) : ∃ C, 0 ≤ C ∧
    ∀ (M : ℕ) [NeZero M] (m2 T : ℝ), 0 < m2 → m2 ≤ 1 → 1/2 ≤ T → T ≤ M → ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length = k → ∀ z,
      |cov_diffs (as.map (mom_pr M)) (crB_G h f M m2 T) z| ≤ C * (T ^ (k + 2))⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := crB_ker H hk1 hk
  have hc := H.c_pos hN h0
  refine ⟨(7 * cov_c f)⁻¹ * C, by positivity, fun M _ m2 T hm hm1 hT hTM as has hl z => ?_⟩
  have T0 : 0 < T := by linarith
  have h1 := cov_diffs_integral (fun z => crB_int H hN h0 hm hm1 T0.le (M := M) z) (as.map (mom_pr M)) z
  simp only [cov_diffs_mul] at h1
  have e : cov_diffs (as.map (mom_pr M)) (crB_G h f M m2 T) z = (7 * cov_c f)⁻¹ * ∫ t in Set.Ioi T, t * cov_diffs (as.map (mom_pr M)) (cov_ker (cov_unit M) (1/7) m2 (cov_P h t)) z := by
    rw [← h1.2, ← cov_diffs_mul]; rfl
  rw [e, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hr : (-((k:ℝ) + 1)) < -1 := by linarith
  have i2 := (integrableOn_Ioi_rpow_of_lt hr T0).const_mul (C * (T ^ 2)⁻¹)
  have v2 : ∫ t in Set.Ioi T, C * (T ^ 2)⁻¹ * t ^ (-((k:ℝ) + 1)) ≤ C * (T ^ (k + 2))⁻¹ := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hr T0]
    have e3 : T ^ (-((k:ℝ) + 1) + 1) = (T ^ k)⁻¹ := by
      rw [show -((k:ℝ) + 1) + 1 = -(k : ℝ) by ring, Real.rpow_neg T0.le, Real.rpow_natCast]
    rw [e3, neg_div, ← div_neg, show -(-((k:ℝ) + 1) + 1) = k by ring]
    calc _ ≤ C * (T ^ 2)⁻¹ * (T ^ k)⁻¹ := by gcongr; exact div_le_self (by positivity) k1
      _ = _ := by rw [pow_add, mul_inv]; ring
  refine le_trans ?_ v2
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le i2 ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
  have t0 : 0 < t := T0.trans ht
  have := hC M 0 m2 T t (by norm_num) hm.le hm1 hT hTM (le_of_lt ht) as has hl z
  simp only [add_zero, div_one] at this
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos t0]
  calc _ ≤ t * (C * ((t ^ (k + 2))⁻¹ * (T ^ 2)⁻¹)) := by gcongr
    _ = C * (T ^ 2)⁻¹ * t ^ (-((k:ℝ) + 1)) := by
      rw [show -((k:ℝ) + 1) = -((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg t0.le, Real.rpow_natCast]
      field_simp; ring

/-- A function with small steps on the torus is nearly constant. -/
lemma crB_path {G : (Fin 4 → ZMod M) → ℝ} {ε : ℝ} (hG : ∀ z i, |G (z + cov_unit M i) - G z| ≤ ε) (y : Fin 4 → ZMod M) : |G y - G 0| ≤ 4 * M * ε := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (hG 0 0)
  have a : ∀ i (n : ℕ) z, |G (z + n • cov_unit M i) - G z| ≤ n * ε := fun i n z => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hG (z + n • cov_unit M i) i
      rw [add_assoc, ← succ_nsmul] at this
      push_cast
      calc _ = |(G (z + (n + 1) • cov_unit M i) - G (z + n • cov_unit M i)) + (G (z + n • cov_unit M i) - G z)| := by ring_nf
        _ ≤ ε + n * ε := (abs_add_le _ _).trans (add_le_add this ih)
        _ = _ := by ring
  have b : ∀ i z, |G (z + (y i).val • cov_unit M i) - G z| ≤ M * ε := fun i z => (a i _ z).trans (by
    have : ((y i).val : ℝ) ≤ M := by exact_mod_cast (ZMod.val_lt (y i)).le
    gcongr)
  have ey : y = 0 + (y 0).val • cov_unit M 0 + (y 1).val • cov_unit M 1 + (y 2).val • cov_unit M 2 + (y 3).val • cov_unit M 3 := by
    funext j
    fin_cases j <;> simp [cov_unit, -ZMod.natCast_val] <;> exact (ZMod.natCast_zmod_val _).symm
  have b0 := b 0 0
  have b1 := b 1 (0 + (y 0).val • cov_unit M 0)
  have b2 := b 2 (0 + (y 0).val • cov_unit M 0 + (y 1).val • cov_unit M 1)
  have b3 := b 3 (0 + (y 0).val • cov_unit M 0 + (y 1).val • cov_unit M 1 + (y 2).val • cov_unit M 2)
  rw [← ey] at b3
  rw [abs_le] at *
  constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

lemma crB_sum_inv {m2 : ℝ} (hm : 0 < m2) : ∑ y, (cov_lam (cov_unit M) 1 m2)⁻¹ 0 y = m2⁻¹ := by
  have p := cov_lam_pos (cov_unit M) one_pos hm
  have u : IsUnit (cov_lam (cov_unit M) 1 m2).det := p.det_pos.ne'.isUnit
  have h1 : cov_lam (cov_unit M) 1 m2 *ᵥ (fun _ => (1:ℝ)) = m2 • fun _ => (1:ℝ) := by
    funext x
    rw [cov_lam, one_smul, add_mulVec, Pi.add_apply, cov_lap_mulVec, smul_mulVec, one_mulVec]
    norm_num
  have h2 := congrArg (fun v => (cov_lam (cov_unit M) 1 m2)⁻¹ *ᵥ v) h1
  simp only [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, mulVec_smul] at h2
  have h3 := congrFun h2 0
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_one] at h3
  field_simp; linarith

/-- **The value.** The first term is the zero mode. -/
theorem crB_G_val (H : cov_Cut Nh h f) (hN : 2 ≤ Nh) (h0 : f 0 ≠ 0) {m2 T ε : ℝ} (hm : 0 < m2) (hm1 : m2 ≤ 1) (hT : 0 ≤ T)
    (hε : ∀ z i, |crB_G h f M m2 T (z + cov_unit M i) - crB_G h f M m2 T z| ≤ ε) (z : Fin 4 → ZMod M) :
    |crB_G h f M m2 T z| ≤ (m2 * (M:ℝ) ^ 4)⁻¹ + 4 * M * ε := by
  have M0 : (0 : ℝ) < (M : ℝ) ^ 4 := by have : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M); positivity
  have card : (Fintype.card (Fin 4 → ZMod M) : ℝ) = (M:ℝ) ^ 4 := by simp [ZMod.card]
  have s1 : ∑ y, crB_G h f M m2 T y ≤ m2⁻¹ := by
    have g0 : 0 ≤ ∑ y, cov_Gam h f (cov_unit M) 0 m2 0 T y := by
      have h1 := cov_Gam_psd H hN h0 M (aD := 0) (by norm_num) hm.le hm1 le_rfl (T2 := T) fun _ => 1
      have h2 : ∀ x : Fin 4 → ZMod M, ∑ y, cov_Gam h f (cov_unit M) 0 m2 0 T (y - x) = ∑ y, cov_Gam h f (cov_unit M) 0 m2 0 T y := fun x =>
        (Equiv.subRight x).sum_comp fun y => cov_Gam h f (cov_unit M) 0 m2 0 T y
      simp only [one_mul, h2, sum_const, card_univ, nsmul_eq_mul, card] at h1
      exact nonneg_of_mul_nonneg_right h1 M0
    have h1 := crB_sum_inv (M := M) hm
    simp only [crB_G_eq H hN h0 hm hm1 hT, sub_zero, sum_add_distrib] at h1
    linarith
  have s2 : crB_G h f M m2 T 0 ≤ (m2 * (M:ℝ) ^ 4)⁻¹ + 4 * M * ε := by
    have h1 : ∀ y, crB_G h f M m2 T 0 - 4 * M * ε ≤ crB_G h f M m2 T y := fun y => by linarith [(abs_le.1 (crB_path hε y)).1]
    have h2 := sum_le_sum fun y (_ : y ∈ (univ : Finset (Fin 4 → ZMod M))) => h1 y
    rw [sum_const, card_univ, nsmul_eq_mul, card] at h2
    have h3 : crB_G h f M m2 T 0 - 4 * M * ε ≤ m2⁻¹ / (M:ℝ) ^ 4 := by rw [le_div_iff₀ M0]; linarith
    rw [mul_inv, ← div_eq_mul_inv]; linarith
  refine le_trans ?_ s2
  have p := crB_G_psd (M := M) H hN h0 hm hm1 hT
  have q : ∀ s : ℝ, 0 ≤ crB_G h f M m2 T 0 * (1 + s ^ 2) + 2 * s * crB_G h f M m2 T z := fun s => by
    have := p.dotProduct_mulVec_nonneg ((Pi.single 0 1 : (Fin 4 → ZMod M) → ℝ) + s • Pi.single z 1)
    simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, single_one_dotProduct, mulVec_single_one,
      Matrix.col_apply, Matrix.of_apply, sub_self, sub_zero, zero_sub, crB_G_neg, smul_eq_mul] at this
    linarith
  rw [abs_le]; constructor <;> linarith [q 1, q (-1)]
end
end Rg
