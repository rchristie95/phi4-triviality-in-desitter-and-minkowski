import RealTime.KmsStatement
import RealTime.KmsSeries
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.DSlope

/-!
# The Planck spectrum of the two-point function along a geodesic

`wGeo z = -1/(16π² sinh²(z/2))` is the two-point function of the field along the world line of a static observer.  Its Fourier transform is the Planck spectrum
`planck E = E/(2π(e^{2πE} - 1))` at the temperature `1/(2π)` (`planck_transform`), and `planck (-E) = e^{2πE} planck E` (`planck_balance`).
-/

open Set Filter Topology Complex MeasureTheory
open scoped FourierTransform

namespace RealTime.Kms

lemma planck_den {E : ℝ} (h : E ≠ 0) : Real.exp (2 * Real.pi * E) - 1 ≠ 0 := fun k => by
  have := (Real.exp_eq_one_iff _).1 (sub_eq_zero.1 k)
  exact h ((mul_eq_zero.1 this).resolve_left (by positivity))

/-- **Detailed balance**: absorption and emission are in the ratio `e^{-2πE}`. -/
theorem planck_balance (E : ℝ) : planck (-E) = Real.exp (2 * Real.pi * E) * planck E := by
  unfold planck
  by_cases h : E = 0
  · simp [h]
  have h1 := planck_den h
  have e : Real.exp (2 * Real.pi * -E) = (Real.exp (2 * Real.pi * E))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  have pi0 := Real.pi_pos.ne'
  have p := (Real.exp_pos (2 * Real.pi * E)).ne'
  rw [ite_eq_right h, ite_eq_right (neg_ne_zero.2 h), e]
  generalize Real.exp (2 * Real.pi * E) = x at *
  rw [show x⁻¹ - 1 = -(x - 1) / x by field_simp; ring]
  generalize x - 1 = y at *
  field_simp

lemma planck_pos (E : ℝ) : 0 < planck E := by
  have pi0 := Real.pi_pos
  unfold planck
  by_cases h : E = 0
  · rw [ite_eq_left h]; positivity
  rw [ite_eq_right h]
  rcases lt_or_gt_of_ne h with k | k
  · refine div_pos_of_neg_of_neg k (mul_neg_of_pos_of_neg (by positivity) ?_)
    have : Real.exp (2 * Real.pi * E) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  · refine div_pos k (mul_pos (by positivity) ?_)
    have : 1 < Real.exp (2 * Real.pi * E) := Real.one_lt_exp_iff.2 (by positivity)
    linarith

lemma planck_cont : Continuous planck := by
  have pi0 := Real.pi_pos
  have d : ∀ x, HasDerivAt (fun E : ℝ => Real.exp (2 * Real.pi * E)) (Real.exp (2 * Real.pi * x) * (2 * Real.pi)) x := fun x => by
    have := ((hasDerivAt_id x).const_mul (2 * Real.pi)).exp
    simpa using this
  have e : planck = fun E => (2 * Real.pi * dslope (fun E : ℝ => Real.exp (2 * Real.pi * E)) 0 E)⁻¹ := by
    funext E
    unfold planck
    by_cases h : E = 0
    · rw [ite_eq_left h, h, dslope_same, (d 0).deriv]; simp; ring
    · rw [ite_eq_right h, dslope_of_ne _ h, slope_def_field]
      have := planck_den h
      simp only [mul_zero, Real.exp_zero, sub_zero]
      field_simp
  have n : ∀ E, 2 * Real.pi * dslope (fun E : ℝ => Real.exp (2 * Real.pi * E)) 0 E ≠ 0 := fun E k => by
    have := planck_pos E
    rw [e] at this; simp only [k, inv_zero, lt_irrefl] at this
  rw [e]
  refine (continuous_const.mul ?_).inv₀ n
  refine continuous_iff_continuousAt.2 fun E => ?_
  by_cases h : E = 0
  · rw [h]; exact continuousAt_dslope_same.2 (d 0).differentiableAt
  · exact (continuousAt_dslope_of_ne h).2 (d E).continuousAt

/-! ### The sum over the integers -/

lemma int_sum_pos {z : ℂ} (hz : 0 < z.re) : ∑' n : ℤ, 1 / (I * z / (2 * Real.pi) + n) ^ 2 = -(Real.pi : ℂ) ^ 2 / Complex.sinh (z / 2) ^ 2 := by
  have pi0 := Real.pi_pos
  have pic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast pi0.ne'
  have im : 0 < (I * z / (2 * Real.pi)).im := by
    have : I * z / (2 * Real.pi) = I * z * ((2 * Real.pi : ℝ)⁻¹ : ℝ) := by push_cast; rw [div_eq_mul_inv]
    rw [this, im_mul_ofReal]; simp; positivity
  have h := EisensteinSeries.qExpansion_identity (k := 1) le_rfl ⟨_, im⟩
  simp only [one_add_one_eq_two, Nat.factorial_one, Nat.cast_one, div_one, pow_one] at h
  have q : 2 * Real.pi * I * (I * z / (2 * Real.pi)) = -z := by field_simp; rw [I_sq]; ring
  have q1 : ‖cexp (-z)‖ < 1 := by rw [norm_exp, Real.exp_lt_one_iff]; simpa using hz
  rw [q, tsum_coe_mul_geometric_of_norm_lt_one q1] at h
  refine h.trans ?_
  have e1 : cexp (-z) = cexp (-(z / 2)) * cexp (-(z / 2)) := by rw [← Complex.exp_add]; ring_nf
  have e2 : cexp (z / 2) * cexp (-(z / 2)) = 1 := by rw [← Complex.exp_add]; simp
  have ne := Complex.exp_ne_zero (-(z / 2))
  have n1 : 1 - cexp (-z) ≠ 0 := fun k => by rw [← sub_eq_zero.1 k] at q1; simp at q1
  have s : 1 - cexp (-z) = 2 * Complex.sinh (z / 2) * cexp (-(z / 2)) := by rw [e1, Complex.sinh]; linear_combination -e2
  have n2 : Complex.sinh (z / 2) ≠ 0 := fun k => n1 (by rw [s, k]; ring)
  rw [s, e1]
  field_simp
  linear_combination I_sq

lemma int_sum {z : ℂ} (hz : z.re ≠ 0) : ∑' n : ℤ, 1 / (I * z / (2 * Real.pi) + n) ^ 2 = -(Real.pi : ℂ) ^ 2 / Complex.sinh (z / 2) ^ 2 := by
  rcases lt_or_gt_of_ne hz with h | h
  · have k := int_sum_pos (z := -z) (by simpa using h)
    rw [show -z / 2 = -(z / 2) by ring, Complex.sinh_neg, neg_sq] at k
    rw [← k, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n => ?_
    simp only [Equiv.neg_apply, Int.cast_neg]
    congr 1; ring
  · exact int_sum_pos h

end RealTime.Kms
