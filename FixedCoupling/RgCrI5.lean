import FixedCoupling.RgCrI1
import FixedCoupling.RgCrI2
/-!
# From Gaussian domination to the second moment

`crI_sec`: if `Z(h) ≤ Z(0)` for all sources, then `⟨(∑_b ∇_bφ ∇_bg)²⟩ ≤ ∑_b (∇_bg)²`.
-/
open Finset MeasureTheory Filter Topology
open DSTriviality.Spin
namespace Rg
set_option linter.unusedSectionVars false

lemma crI_lim {I z c : ℝ} (hz : 0 ≤ z) (h : ∀ r : ℝ, r ^ 2 * I ≤ 2 * (Real.exp (r ^ 2 / 2 * c) - 1) * z) : I ≤ c * z := by
  have a : ∀ r : ℝ, r ≠ 0 → I ≤ c * Real.exp (r ^ 2 / 2 * c) * z := fun r hr => by
    have r2 : 0 < r ^ 2 := by positivity
    have e : Real.exp (r ^ 2 / 2 * c) - 1 ≤ r ^ 2 / 2 * c * Real.exp (r ^ 2 / 2 * c) := by
      have h1 := Real.add_one_le_exp (-(r ^ 2 / 2 * c))
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (r ^ 2 / 2 * c)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    have h3 := mul_le_mul_of_nonneg_right e hz
    refine le_of_mul_le_mul_left ?_ r2
    have := h r
    linarith
  have L : Tendsto (fun r : ℝ => c * Real.exp (r ^ 2 / 2 * c) * z) (𝓝[≠] 0) (𝓝 (c * z)) := by
    have : Continuous fun r : ℝ => c * Real.exp (r ^ 2 / 2 * c) * z := by fun_prop
    have t := this.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul, Real.exp_zero, mul_one] at t
    exact t.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto L ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using a r hr

variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] {s t : B → V}

/-- The Dirichlet form. -/
def crI_X (s t : B → V) (g φ : V → ℝ) : ℝ := ∑ b, (φ (t b) - φ (s b)) * (g (t b) - g (s b))
/-- The gradient weight. -/
noncomputable def crI_w (s t : B → V) (φ : V → ℝ) : ℝ := Real.exp (-(1 / 2 * ∑ b, (φ (t b) - φ (s b)) ^ 2))

theorem crI_sec {ρ : Measure ℝ} [IsFiniteMeasure ρ] (dom : ∀ h : B → ℝ, crI_Z ρ s t h ≤ crI_Z ρ s t 0) (g : V → ℝ) :
    Integrable (fun φ => crI_X s t g φ ^ 2 * crI_w s t φ) (free V ρ) ∧
      ∫ φ, crI_X s t g φ ^ 2 * crI_w s t φ ∂free V ρ ≤ crI_X s t g g * ∫ φ, crI_w s t φ ∂free V ρ := by
  set c := crI_X s t g g with hc
  have mX : Measurable (crI_X s t g) := by unfold crI_X; fun_prop
  have mw : Measurable (crI_w s t) := by unfold crI_w; fun_prop
  have w0 : ∀ φ, 0 < crI_w s t φ := fun φ => Real.exp_pos _
  let E : ℝ → (V → ℝ) → ℝ := fun r φ => Real.exp (-(1 / 2 * ∑ b, (φ (t b) - φ (s b) - r * (g (t b) - g (s b))) ^ 2))
  have e : ∀ r φ, Real.exp (r * crI_X s t g φ) * crI_w s t φ = Real.exp (r ^ 2 / 2 * c) * E r φ := fun r φ => by
    simp only [E, crI_w]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have : ∑ b, (φ (t b) - φ (s b) - r * (g (t b) - g (s b))) ^ 2 = ∑ b, (φ (t b) - φ (s b)) ^ 2 - 2 * r * crI_X s t g φ + r ^ 2 * c := by
      rw [hc]; unfold crI_X
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun b _ => by ring
    rw [this]; ring
  have IE : ∀ r, Integrable (E r) (free V ρ) := fun r =>
    Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable (by simp only [E]; fun_prop)) (ae_of_all _ fun φ => by
      simp only [E]
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (by norm_num) (sum_nonneg fun b _ => sq_nonneg _))
  have E0 : E 0 = crI_w s t := funext fun φ => by simp only [E, crI_w, zero_mul, sub_zero]
  have Iw : Integrable (crI_w s t) (free V ρ) := E0 ▸ IE 0
  have dE : ∀ r, ∫ φ, E r φ ∂free V ρ ≤ ∫ φ, crI_w s t φ ∂free V ρ := fun r => by
    have h := dom fun b => r * (g (t b) - g (s b))
    unfold crI_Z at h
    simp only [Pi.zero_apply, sub_zero] at h
    exact h
  have It : ∀ r, Integrable (fun φ => Real.exp (r * crI_X s t g φ) * crI_w s t φ) (free V ρ) := fun r => by
    simp only [e]; exact (IE r).const_mul _
  -- the pointwise bound
  have pt : ∀ r φ, 2 * crI_w s t φ + r ^ 2 * (crI_X s t g φ ^ 2 * crI_w s t φ) ≤
      Real.exp (r * crI_X s t g φ) * crI_w s t φ + Real.exp (-r * crI_X s t g φ) * crI_w s t φ := fun r φ => by
    have := mul_le_mul_of_nonneg_right (two_cosh (r * crI_X s t g φ)) (w0 φ).le
    rw [← neg_mul] at this
    nlinarith [this]
  have IX : Integrable (fun φ => crI_X s t g φ ^ 2 * crI_w s t φ) (free V ρ) := by
    refine ((It 1).add (It (-1))).mono' ((mX.pow_const 2).mul mw).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (w0 φ).le)]
    have := pt 1 φ
    have := w0 φ
    simp only [Pi.add_apply]
    linarith
  refine ⟨IX, crI_lim (integral_nonneg fun φ => (w0 φ).le) fun r => ?_⟩
  have m := integral_mono ((Iw.const_mul 2).add (IX.const_mul (r ^ 2))) ((It r).add (It (-r))) (pt r)
  simp only [Pi.add_apply] at m
  rw [integral_add (Iw.const_mul 2) (IX.const_mul (r ^ 2)), integral_add (It r) (It (-r)), integral_const_mul, integral_const_mul] at m
  simp only [e, neg_sq] at m
  rw [integral_const_mul, integral_const_mul] at m
  have d1 := mul_le_mul_of_nonneg_left (dE r) (Real.exp_pos (r ^ 2 / 2 * c)).le
  have d2 := mul_le_mul_of_nonneg_left (dE (-r)) (Real.exp_pos (r ^ 2 / 2 * c)).le
  linarith
end Rg
