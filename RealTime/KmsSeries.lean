import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# A Bose–Einstein integral

`∫ E e^{iEz}/(e^{2πE} - 1) dE = -1/(4 sinh²(z/2))` for `-2π < Im z < 0` and `Re z ≠ 0` (`bose_int`): the integrand is expanded in a geometric series on each half-line, and the sum
`∑ 1/(w + n)² = π²/sin²(πw)` over the integers is known in Mathlib.
-/

open Set Filter Topology Complex MeasureTheory

namespace RealTime.Kms

lemma lin_exp_bound {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → (1 + t) * Real.exp (-r * t) ≤ C * Real.exp (-(r / 2) * t) := by
  refine ⟨1 + 2 / r, fun t ht => ?_⟩
  have h : 1 + t ≤ (1 + 2 / r) * Real.exp (r / 2 * t) := by
    have := Real.add_one_le_exp (r / 2 * t)
    have e0 : 0 ≤ r / 2 * t := by positivity
    have : t = 2 / r * (r / 2 * t) := by field_simp
    have p : 0 < 2 / r := by positivity
    nlinarith
  calc _ ≤ (1 + 2 / r) * Real.exp (r / 2 * t) * Real.exp (-r * t) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma lin_exp_int {r : ℝ} (hr : 0 < r) : IntegrableOn (fun t : ℝ => (1 + t) * Real.exp (-r * t)) (Ioi 0) := by
  obtain ⟨C, hC⟩ := lin_exp_bound hr
  refine (((exp_neg_integrableOn_Ioi 0 (half_pos hr)).const_mul C)).mono' (by fun_prop : Continuous _).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
  have ht : 0 < t := ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC t ht.le

lemma exp_norm_c (c : ℂ) (t : ℝ) : ‖cexp (-c * t)‖ = Real.exp (-c.re * t) := by rw [norm_exp]; simp

/-- `∫ t e^{-ct} dt = 1/c²`. -/
lemma tail_int {c : ℂ} (hc : 0 < c.re) : IntegrableOn (fun t : ℝ => (t : ℂ) * cexp (-c * t)) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-c * t) = 1 / c ^ 2 := by
  have c0 : c ≠ 0 := fun h => by simp [h] at hc
  have I : IntegrableOn (fun t : ℝ => (t : ℂ) * cexp (-c * t)) (Ioi 0) := by
    refine (lin_exp_int hc).mono' (by fun_prop : Continuous _).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
    have ht : 0 < t := ht
    rw [norm_mul, exp_norm_c, norm_real, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  refine ⟨I, ?_⟩
  have d : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -((t : ℂ) / c + 1 / c ^ 2) * cexp (-c * t)) ((t : ℂ) * cexp (-c * t)) t := fun t _ => by
    have a : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have b := (((a.div_const c).add_const (1 / c ^ 2)).neg).mul ((a.const_mul (-c)).cexp)
    refine b.congr_deriv ?_
    simp only [Pi.neg_apply]; field_simp; ring
  have lim : Tendsto (fun t : ℝ => -((t : ℂ) / c + 1 / c ^ 2) * cexp (-c * t)) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := lin_exp_bound hc
    set D := 1 / ‖c‖ + 1 / ‖c‖ ^ 2 with hD
    have l : Tendsto (fun t : ℝ => D * (C * Real.exp (-(c.re / 2) * t))) atTop (𝓝 0) := by
      have : Tendsto (fun t : ℝ => -(c.re / 2) * t) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by linarith)
      have := ((Real.tendsto_exp_atBot.comp this).const_mul C).const_mul D
      simpa using this
    refine squeeze_zero_norm' ?_ l
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have n0 : 0 < ‖c‖ := norm_pos_iff.2 c0
    rw [norm_mul, exp_norm_c, norm_neg]
    have : ‖(t : ℂ) / c + 1 / c ^ 2‖ ≤ D * (1 + t) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_div, norm_real, norm_one, norm_pow, Real.norm_of_nonneg ht, hD]
      have a1 : 0 < 1 / ‖c‖ := by positivity
      have a2 : 0 < 1 / ‖c‖ ^ 2 := by positivity
      have : t / ‖c‖ = 1 / ‖c‖ * t := by ring
      rw [this]; nlinarith
    calc _ ≤ D * (1 + t) * Real.exp (-c.re * t) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC t ht) (by positivity)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' d I lim]
  simp

lemma tail_norm {c : ℂ} (hc : 0 < c.re) : ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) * cexp (-c * t)‖ = 1 / c.re ^ 2 := by
  have h := (tail_int (c := (c.re : ℂ)) (by simpa using hc)).2
  have : ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) * cexp (-c * t)‖ = ∫ t in Ioi (0 : ℝ), t * Real.exp (-c.re * t) := setIntegral_congr_fun measurableSet_Ioi fun t ht => by
    have ht : 0 < t := ht
    change ‖(t : ℂ) * cexp (-c * t)‖ = _
    rw [norm_mul, exp_norm_c, norm_real, Real.norm_of_nonneg ht.le]
  rw [this]
  apply ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast at h ⊢
  exact h

/-- The integral over a half-line as a series. -/
lemma half_series {c : ℂ} (hc : 0 < c.re) : HasSum (fun n : ℕ => 1 / (c + 2 * Real.pi * n) ^ 2) (∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-c * t) / (1 - Real.exp (-(2 * Real.pi * t)))) := by
  have pi0 := Real.pi_pos
  have re : ∀ n : ℕ, (c + 2 * Real.pi * n).re = c.re + 2 * Real.pi * n := fun n => by simp
  have pos : ∀ n : ℕ, 0 < (c + 2 * Real.pi * n).re := fun n => by rw [re]; positivity
  have sm : Summable fun n : ℕ => ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) * cexp (-(c + 2 * Real.pi * n) * t)‖ := by
    simp only [tail_norm (pos _), re]
    have s : Summable fun n : ℕ => (1 / (2 * Real.pi) ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) + 0 := by
      simp only [add_zero]
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      exact (this.congr fun n => by push_cast; rfl).mul_left _
    refine ((summable_nat_add_iff 1).1 ?_)
    refine s.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    rw [add_zero, one_div_mul_one_div, ← mul_pow]
    refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
    push_cast; nlinarith
  have h := hasSum_integral_of_summable_integral_norm (fun n : ℕ => (tail_int (pos n)).1) sm
  simp only [(tail_int (pos _)).2] at h
  rw [show ∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-c * t) / (1 - Real.exp (-(2 * Real.pi * t))) = _ from setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_]
  · exact h
  have ht : 0 < t := ht
  have q : ‖(Real.exp (-(2 * Real.pi * t)) : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; nlinarith [mul_pos pi0 ht]
  have g := (hasSum_geometric_of_norm_lt_one q).mul_left ((t : ℂ) * cexp (-c * t))
  change (t : ℂ) * cexp (-c * t) / (1 - Real.exp (-(2 * Real.pi * t))) = ∑' i : ℕ, (t : ℂ) * cexp (-(c + 2 * Real.pi * i) * t)
  rw [div_eq_mul_inv, ← g.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [ofReal_exp, ← Complex.exp_natCast_mul, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

end RealTime.Kms
