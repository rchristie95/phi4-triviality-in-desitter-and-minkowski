import FixedCoupling.RgCrA1
/-!
# Package COEF, part 2: bounds of the polynomial `crA_Q` on `[0,4]`

`crA_Q_bds`: with `Q` the polynomial of `0 < t ≤ T`, `T ≥ 1/2`: `Q ≤ C T²`, `Q ≤ 1/(7s)`, `1/(7s) - Q ≤ C/(T² s²)`.
`crA_Q_low`: `Q(s) ≥ c (T2² - T1²)` for `T2 √s ≤ 1/2`.
-/
open MeasureTheory Filter Topology Polynomial
open scoped Real
namespace Rg
variable {N : ℕ} {h f : ℝ → ℝ}

lemma crA_Q_nonneg (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) {T1 T2 s : ℝ} (hT : 0 ≤ T1) (hs : 0 ≤ s) (h4 : s ≤ 4) :
    0 ≤ (crA_Q h f T1 T2).eval s := by
  have hc := H.c_pos hN h0
  rw [crA_Q_eval H hT]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun t ht => ?_)
  have ht0 : 0 < t := lt_of_le_of_lt hT ht.1
  exact mul_nonneg ht0.le (cov_P_nonneg H (by omega) ht0 hs h4)

lemma crA_tP_one (H : cov_Cut N h f) {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) (s : ℝ) :
    t * (cov_P h t).eval s = cov_conv h h 0 := by
  have hS : cov_S ((1:ℕ):ℝ) = {0} := by simp [cov_S, cov_K]
  have h3 : cov_T 0 = 1 := by simp [cov_T]
  rw [crA_tP H ht (by simpa using h1 : t ≤ ((1:ℕ):ℝ)), hS, Finset.sum_singleton, h3]; simp

theorem crA_Q_bds (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) : ∃ C, 0 ≤ C ∧ ∀ T s : ℝ, 1/2 ≤ T → 0 ≤ s → s ≤ 4 →
    (crA_Q h f 0 T).eval s ≤ C * T ^ 2 ∧
    (0 < s → (crA_Q h f 0 T).eval s ≤ 1 / (7 * s) ∧ 1 / (7 * s) - (crA_Q h f 0 T).eval s ≤ C / (T ^ 2 * s ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := cov_P_decay H (by omega : 1 ≤ N)
  have hc := H.c_pos hN h0
  set B := |cov_conv h h 0| with hB
  have hB0 : 0 ≤ B := abs_nonneg _
  have hq : 0 < (7 * cov_c f)⁻¹ := by positivity
  refine ⟨(7 * cov_c f)⁻¹ * (2 * B + C), by positivity, fun T s hT hs h4 => ?_⟩
  have hT0 : 0 < T := by linarith
  have hsq : 0 ≤ √s := Real.sqrt_nonneg s
  rw [crA_Q_eval H le_rfl]
  constructor
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hq.le
    have h1 : ∀ t ∈ Set.Ioc 0 T, t * (cov_P h t).eval s ≤ B + C * T := fun t ht => by
      by_cases ht1 : t ≤ 1
      · rw [crA_tP_one H ht.1 ht1]; have := le_abs_self (cov_conv h h 0); have : 0 ≤ C * T := by positivity
        linarith
      · push Not at ht1
        have h2 := hC t s (by linarith) hs h4
        have h3 : 1 ≤ (1 + t * √s) ^ (2 * N) := one_le_pow₀ (by have := ht.1; nlinarith [mul_nonneg this.le hsq])
        have h5 := cov_P_nonneg H (by omega) ht.1 hs h4
        have h6 : (cov_P h t).eval s ≤ C := by nlinarith
        have h7 : t * (cov_P h t).eval s ≤ T * C := mul_le_mul ht.2 h6 h5 hT0.le
        linarith
    refine (setIntegral_mono_on (crA_tP_int H le_rfl s) (integrableOn_const (by simp)) measurableSet_Ioc h1).trans ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT0.le, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg hB0 hT0.le) (by linarith : 0 ≤ 2 * T - 1)]
  · intro hs0
    obtain ⟨hi, he⟩ := cov_int_P H hN h0 hs0 h4
    have hU : Set.Ioi (0:ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT0.le).symm
    have hi2 := hi.mono_set (Set.Ioi_subset_Ioi hT0.le)
    have h1 : cov_c f / s = (∫ t in Set.Ioc 0 T, t * (cov_P h t).eval s) + ∫ t in Set.Ioi T, t * (cov_P h t).eval s := by
      rw [← he, hU, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (crA_tP_int H le_rfl s) hi2]
    have h2 : 1 / (7 * s) = (7 * cov_c f)⁻¹ * (cov_c f / s) := by field_simp
    rw [h2, h1, mul_add]
    have h3 : 0 ≤ ∫ t in Set.Ioi T, t * (cov_P h t).eval s := setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (hT0.le.trans (Set.mem_Ioi.1 ht).le) (cov_P_nonneg H (by omega) (hT0.trans ht) hs h4)
    refine ⟨by nlinarith [mul_nonneg hq.le h3], ?_⟩
    rw [add_sub_cancel_left, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hq.le
    obtain ⟨hr1, hr2⟩ := cov_rpow_int hT0 0
    have h5 : ∀ t ∈ Set.Ioi T, t * (cov_P h t).eval s ≤ C / s ^ 2 * (t ^ (0 + 3))⁻¹ := fun t ht => by
      have ht0 : 0 < t := hT0.trans ht
      have ht : T < t := ht
      have h6 := hC t s (by linarith) hs h4
      have h7 := cov_P_nonneg H (by omega : 1 ≤ N) ht0 hs h4
      have h8 : t ^ 4 * s ^ 2 ≤ (1 + t * √s) ^ (2 * N) := by
        have e : t ^ 4 * s ^ 2 = (t * √s) ^ 4 := by
          rw [mul_pow, show √s ^ 4 = (√s ^ 2) ^ 2 by ring, Real.sq_sqrt hs]
        rw [e]
        have h9 : 0 ≤ t * √s := by positivity
        exact (pow_le_pow_left₀ h9 (by linarith) 4).trans (pow_le_pow_right₀ (by linarith) (by omega))
      have h9 : (cov_P h t).eval s * (t ^ 4 * s ^ 2) ≤ C := (mul_le_mul_of_nonneg_left h8 h7).trans h6
      rw [zero_add, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
      calc _ = (cov_P h t).eval s * (t ^ 4 * s ^ 2) := by ring
        _ ≤ C := h9
    refine (setIntegral_mono_on hi2 (hr1.const_mul _) measurableSet_Ioi h5).trans ?_
    rw [integral_const_mul]
    have h6 : C / s ^ 2 * ∫ t in Set.Ioi T, (t ^ (0 + 3))⁻¹ ≤ C / s ^ 2 * (T ^ (0 + 2))⁻¹ :=
      mul_le_mul_of_nonneg_left hr2 (by positivity)
    refine h6.trans ?_
    rw [zero_add, ← div_eq_mul_inv, div_div, mul_comm (s ^ 2)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-! ### Lower bound -/
/-- One term of the periodic sum. -/
lemma crA_phi_ge (H : cov_Cut N h f) (hN : 1 ≤ N) {t θ : ℝ} (ht : 0 < t) (h1 : 0 ≤ θ) (h2 : θ ≤ π) :
    f (t * θ) ^ 2 ≤ cov_phi f t θ := by
  obtain ⟨C0, hC0, hC⟩ := H.sq_decay
  have hpi := Real.pi_pos
  have hs : Summable fun n : ℤ => f (t * (θ + 2 * π * n)) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
      (((hasSum_ite_eq (0:ℤ) C0).summable).add
        ((Real.summable_one_div_int_pow.2 (by norm_num : 1 < 2)).mul_left (C0 / (t * π) ^ 2)))
    have h3 := hC (t * (θ + 2 * π * n))
    have h8 : 1 ≤ (1 + |t * (θ + 2 * π * n)|) := by linarith [abs_nonneg (t * (θ + 2 * π * n))]
    by_cases hn : n = 0
    · subst hn
      have h4 := one_le_pow₀ (n := 2 * N) h8
      simp only [ite_true]; simp only [Int.cast_zero] at h3 h4 ⊢
      norm_num at h3 h4 ⊢
      nlinarith [sq_nonneg (f (t * θ))]
    · simp only [hn, ite_false, zero_add]
      have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      have hn1 : (1:ℝ) ≤ |(n:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
      have h5 : π * |(n:ℝ)| ≤ |θ + 2 * π * n| := by
        have h3 := abs_sub_abs_le_abs_sub (2 * π * n) (-θ)
        rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_nonneg h1, add_comm] at h3
        nlinarith
      have h6 : t * π * |(n:ℝ)| ≤ 1 + |t * (θ + 2 * π * n)| := by
        rw [abs_mul, abs_of_pos ht]; nlinarith
      have h7 : (t * π) ^ 2 * (n:ℝ) ^ 2 ≤ (1 + |t * (θ + 2 * π * n)|) ^ (2 * N) := by
        rw [← sq_abs (n:ℝ), ← mul_pow]
        exact (pow_le_pow_left₀ (by positivity) h6 2).trans (pow_le_pow_right₀ h8 (by omega))
      rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left h7 (sq_nonneg _)).trans h3
  have := hs.le_tsum 0 fun n _ => sq_nonneg _
  simpa [cov_phi] using this

lemma crA_f0_ge {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (1/2) ^ N ≤ cov_f0 N x := by
  rw [cov_f0]
  refine pow_le_pow_left₀ (by norm_num) ?_ N
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h2 : 0 ≤ x / (2 * N) := by positivity
  have h3 : x / (2 * N) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rcases h2.eq_or_lt with h4 | h4
  · rw [← h4, Real.sinc_zero]; norm_num
  · rw [Real.sinc_of_ne_zero h4.ne', le_div_iff₀ h4]
    refine le_trans ?_ (Real.mul_le_sin h2 (by linarith [Real.pi_gt_three]))
    refine mul_le_mul_of_nonneg_right ?_ h2
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]

theorem crA_Q_low {N : ℕ} (hN : 2 ≤ N) : ∃ c, 0 < c ∧ ∀ T1 T2 s : ℝ, 0 ≤ T1 → T1 ≤ T2 → 0 ≤ s → s ≤ 4 → T2 * √s ≤ 1/2 →
    c * (T2 ^ 2 - T1 ^ 2) ≤ (crA_Q (cov_spl (1 / (2 * N)) (N - 1)) (cov_f0 N) T1 T2).eval s := by
  have H := cov_cut_f0 hN
  have hc := H.c_pos hN (cov_f0_zero N)
  have hpi := Real.pi_pos
  refine ⟨(7 * cov_c (cov_f0 N))⁻¹ * (((1/2) ^ N) ^ 2 / 2), by positivity, fun T1 T2 s h1 h12 hs h4 hT => ?_⟩
  rw [crA_Q_eval H h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcos : Real.cos (Real.arccos (1 - s / 2)) = 1 - s / 2 := by
    rw [Real.cos_arccos] <;> linarith
  set θ := Real.arccos (1 - s / 2) with hθ
  have e : s = 2 - 2 * Real.cos θ := by rw [hcos]; ring
  have t0 : 0 ≤ θ := Real.arccos_nonneg _
  have t1 : θ ≤ π := Real.arccos_le_pi _
  have t2 : θ ≤ 2 * √s := by
    have a1 : s = (2 * Real.sin (θ / 2)) ^ 2 := by
      have := Real.cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      rw [mul_pow, Real.sin_sq, this, hcos]; ring
    have a2 := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith)
    have a3 : 0 ≤ 2 / π * (θ / 2) := by positivity
    rw [a1, Real.sqrt_sq (by linarith)]
    have a4 : (1/2 : ℝ) * (θ / 2) ≤ 2 / π * (θ / 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      rw [div_le_div_iff₀ (by norm_num) hpi]; linarith [Real.pi_le_four]
    linarith
  have h3 : ∀ t ∈ Set.Ioc T1 T2, ((1/2:ℝ) ^ N) ^ 2 * t ≤ t * (cov_P (cov_spl (1 / (2 * N)) (N - 1)) t).eval s := fun t ht => by
    have ht0 : 0 < t := lt_of_le_of_lt h1 ht.1
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ ht0.le
    have := cov_phi_eq_P H (by omega) ht0 θ
    rw [← e] at this
    rw [← this]
    refine le_trans ?_ (crA_phi_ge H (by omega) ht0 t0 t1)
    refine pow_le_pow_left₀ (by positivity) (crA_f0_ge (by omega) (by positivity) ?_) 2
    have : t * √s ≤ T2 * √s := mul_le_mul_of_nonneg_right ht.2 (Real.sqrt_nonneg _)
    nlinarith
  refine le_trans (le_of_eq ?_) (setIntegral_mono_on ?_ (crA_tP_int H h1 s) measurableSet_Ioc h3)
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le h12, integral_id]; ring
  · exact ((continuous_id.const_mul _).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

end Rg
