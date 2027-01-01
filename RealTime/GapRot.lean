import RealTime.GapStrip
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Two families of mirrors give rotation invariance

`rot_core`: a bounded continuous function on the plane with the symmetries of the square that is a Stieltjes function of the square of one coordinate in the frame of the axes
and in the frame of the diagonals is a function of the radius.  The averages over the logarithm of the radius are functions of the angle that extend to all complex angles, have the
period `π/2` and grow at most like `e^{2|Im θ|}`; so they are constant.
-/

open MeasureTheory Filter Topology Metric

namespace RealTime.Gap

lemma ident {U : Set ℂ} (hU : IsOpen U) (cv : Convex ℝ U) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {a b : ℝ} (ab : a < b)
    (sub : ∀ t : ℝ, a < t → t < b → (t : ℂ) ∈ U) (e : ∀ t : ℝ, a < t → t < b → f t = g t) : Set.EqOn f g U := by
  have m1 : a < (a + b) / 2 := by linarith
  have m2 : (a + b) / 2 < b := by linarith
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU) cv.isPreconnected (sub _ m1 m2) ?_
  have t : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] ((a + b) / 2)) (𝓝[≠] (((a + b) / 2 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => (ne_of_gt hx) (Complex.ofReal_injective h)
  refine t.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT m2] with x hx using e x (m1.trans hx.1) hx.2

/-- The function `e^{-4inζ}`. -/
noncomputable def e4 (n : ℤ) (ζ : ℂ) : ℂ := Complex.exp (-(4 * n * Complex.I) * ζ)

lemma e4_per (n : ℤ) (ζ : ℂ) : e4 n (ζ + (Real.pi / 2 : ℝ)) = e4 n ζ := by
  unfold e4
  rw [mul_add, Complex.exp_add]
  have : -(4 * n * Complex.I) * ((Real.pi / 2 : ℝ) : ℂ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma e4_norm (n : ℤ) (x y : ℝ) : ‖e4 n (x + y * Complex.I)‖ = Real.exp (4 * n * y) := by
  unfold e4
  rw [Complex.norm_exp]
  congr 1
  simp

lemma e4_diff (n : ℤ) : Differentiable ℂ (e4 n) := by unfold e4; fun_prop

/-- Shift of the contour for two functions that are glued together. -/
lemma glue {A B : ℂ → ℂ} (hA : DifferentiableOn ℂ A St) (hB : DifferentiableOn ℂ B {ζ | |ζ.re| < Real.pi / 4}) (ab : ∀ y : ℝ, A (Real.pi / 8 + y * Complex.I) = B (Real.pi / 8 + y * Complex.I))
    (ab' : ∀ y : ℝ, A (3 * Real.pi / 8 + y * Complex.I) = B (-Real.pi / 8 + y * Complex.I)) {K : ℝ} (K0 : 0 ≤ K)
    (bA : ∀ x y : ℝ, Real.pi / 8 ≤ x → x ≤ 3 * Real.pi / 8 → ‖A (x + y * Complex.I)‖ ≤ K * Real.exp (2 * |y|)) (bB : ∀ x y : ℝ, |x| ≤ Real.pi / 8 → ‖B (x + y * Complex.I)‖ ≤ K * Real.exp (2 * |y|))
    {n : ℤ} (hn : n ≠ 0) : (∫ x in (Real.pi / 8)..(3 * Real.pi / 8), A x * e4 n x) + ∫ x in (-Real.pi / 8)..(Real.pi / 8), B x * e4 n x = 0 := by
  have pi0 := Real.pi_pos
  set fA : ℂ → ℂ := fun ζ => A ζ * e4 n ζ
  set fB : ℂ → ℂ := fun ζ => B ζ * e4 n ζ
  have key : ∀ y : ℝ, (∫ x in (Real.pi / 8)..(3 * Real.pi / 8), fA x) + ∫ x in (-Real.pi / 8)..(Real.pi / 8), fB x
      = (∫ x in (Real.pi / 8)..(3 * Real.pi / 8), fA (x + y * Complex.I)) + ∫ x in (-Real.pi / 8)..(Real.pi / 8), fB (x + y * Complex.I) := fun y => by
    have rA := Complex.integral_boundary_rect_eq_zero_of_differentiableOn fA ((Real.pi / 8 : ℝ) : ℂ) ((3 * Real.pi / 8 : ℝ) + (y : ℝ) * Complex.I) ((hA.mul (e4_diff n).differentiableOn).mono fun z hz => by
      rw [Complex.mem_reProdIm] at hz
      have := hz.1
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero] at this
      rw [Set.uIcc_of_le (by linarith)] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩)
    have rB := Complex.integral_boundary_rect_eq_zero_of_differentiableOn fB ((-Real.pi / 8 : ℝ) : ℂ) ((Real.pi / 8 : ℝ) + (y : ℝ) * Complex.I) ((hB.mul (e4_diff n).differentiableOn).mono fun z hz => by
      rw [Complex.mem_reProdIm] at hz
      have := hz.1
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero] at this
      rw [Set.uIcc_of_le (by linarith)] at this
      change |z.re| < Real.pi / 4
      exact abs_lt.2 ⟨by linarith [this.1], by linarith [this.2]⟩)
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add, Complex.ofReal_zero, zero_mul] at rA rB
    have s1 : ∀ t : ℝ, fA ((3 * Real.pi / 8 : ℝ) + t * Complex.I) = fB ((-Real.pi / 8 : ℝ) + t * Complex.I) := fun t => by
      have a := ab' t
      have b := e4_per n ((-Real.pi / 8 : ℝ) + t * Complex.I)
      rw [show ((-Real.pi / 8 : ℝ) : ℂ) + t * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) = ((3 * Real.pi / 8 : ℝ) : ℂ) + t * Complex.I by push_cast; ring] at b
      simp only [fA, fB]
      rw [b]
      congr 1
      push_cast; exact a
    have s2 : ∀ t : ℝ, fA ((Real.pi / 8 : ℝ) + t * Complex.I) = fB ((Real.pi / 8 : ℝ) + t * Complex.I) := fun t => by
      simp only [fA, fB]
      congr 1
      push_cast; exact ab t
    simp only [s1, s2] at rA
    linear_combination rA + rB
  rw [key 0]
  -- the bound
  have bd : ∀ y : ℝ, ‖(∫ x in (Real.pi / 8)..(3 * Real.pi / 8), fA x) + ∫ x in (-Real.pi / 8)..(Real.pi / 8), fB x‖ ≤ Real.pi / 2 * K * (Real.exp (2 * |y|) * Real.exp (4 * n * y)) := fun y => by
    rw [key y]
    have b1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.pi / 8) (b := 3 * Real.pi / 8) (f := fun x : ℝ => fA (x + y * Complex.I)) (C := K * Real.exp (2 * |y|) * Real.exp (4 * n * y)) fun x hx => by
      rw [Set.uIoc_of_le (by linarith)] at hx
      simp only [fA]
      rw [norm_mul, e4_norm]
      exact mul_le_mul_of_nonneg_right (bA x y hx.1.le hx.2) (Real.exp_pos _).le
    have b2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi / 8) (b := Real.pi / 8) (f := fun x : ℝ => fB (x + y * Complex.I)) (C := K * Real.exp (2 * |y|) * Real.exp (4 * n * y)) fun x hx => by
      rw [Set.uIoc_of_le (by linarith)] at hx
      simp only [fB]
      rw [norm_mul, e4_norm]
      exact mul_le_mul_of_nonneg_right (bB x y (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)) (Real.exp_pos _).le
    rw [show |3 * Real.pi / 8 - Real.pi / 8| = Real.pi / 4 by rw [abs_of_nonneg (by linarith)]; ring] at b1
    rw [show |Real.pi / 8 - -Real.pi / 8| = Real.pi / 4 by rw [abs_of_nonneg (by linarith)]; ring] at b2
    refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans_eq ?_)
    ring
  obtain ⟨σ, hσ, s1⟩ : ∃ σ : ℝ, |σ| = 1 ∧ n * σ ≤ -1 := by
    rcases lt_or_gt_of_ne hn with h | h
    · refine ⟨1, abs_one, ?_⟩; rw [mul_one]; exact_mod_cast Int.le_sub_one_of_lt h
    · refine ⟨-1, by simp, ?_⟩; rw [mul_neg_one]; have : (1 : ℝ) ≤ n := by exact_mod_cast h
      linarith
  have L : Tendsto (fun t : ℝ => Real.pi / 2 * K * Real.exp (-(2 * t))) atTop (𝓝 (Real.pi / 2 * K * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)).const_mul _
  rw [mul_zero] at L
  rw [← key 0, ← norm_le_zero_iff]
  refine ge_of_tendsto L ?_
  filter_upwards [eventually_ge_atTop 0] with t t0
  refine (bd (σ * t)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [abs_mul, hσ, one_mul, abs_of_nonneg t0]
  nlinarith [mul_le_mul_of_nonneg_right s1 t0]

end RealTime.Gap
