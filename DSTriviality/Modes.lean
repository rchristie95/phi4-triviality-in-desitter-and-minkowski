import DSTriviality.WickField
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# The cut-off field as a finite sum of modes

`ψ(x) = ∑ i, ω i * g i x`, with independent standard Gaussian coefficients `ω i`.  On the sphere `g i = e i / √(λ i)`, with
`e i` the orthonormal harmonics of degree `1, …, L`.  We prove that such a field has every property listed in `WickField`,
so the Gaussian moments are no longer an assumption.
-/

open MeasureTheory Filter Topology Real ProbabilityTheory

set_option linter.unusedSectionVars false

namespace DSTriviality

variable {X J : Type*} [MeasurableSpace X] [Fintype J] [DecidableEq J]

/-- Coefficient space. -/
abbrev Coef (J : Type*) := EuclideanSpace ℝ J

/-- The field with coefficients `ω`. -/
noncomputable def field (g : J → X → ℝ) (ω : Coef J) (x : X) : ℝ := ∑ i, ω i * g i x

/-- What is needed of the modes: bounded, zero average, and `∑ g i x ^ 2` independent of `x`. -/
structure Modes (μ : Measure X) (g : J → X → ℝ) (G : ℝ) : Prop where
  meas : ∀ i, Measurable (g i)
  mean : ∀ i, ∫ x, g i x ∂μ = 0
  diag : ∀ x, ∑ i, g i x ^ 2 = G

/-! ### Moments of a real Gaussian -/

lemma gauss_mom3 (v : NNReal) : ∫ x, x ^ 3 ∂(gaussianReal 0 v) = 0 := by
  have h : ∫ x, x ^ 3 ∂(gaussianReal 0 v) = ∫ x, (-x) ^ 3 ∂(gaussianReal 0 v) := by
    conv_lhs => rw [show gaussianReal 0 v = (gaussianReal 0 v).map (fun x => -x) by rw [gaussianReal_map_neg, neg_zero]]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have e : ∀ x : ℝ, (-x) ^ 3 = -(x ^ 3) := fun x => by ring
  simp only [e, integral_neg] at h
  linarith

lemma gauss_mom2 (v : NNReal) : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_of_integral_eq_zero (by fun_prop) (by simpa using integral_id_gaussianReal (μ := 0) (v := v))] at h
  simpa using h

lemma gauss_mom4 (v : NNReal) : ∫ x, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) 4
  have e : mgf (fun x : ℝ => x) (gaussianReal 0 v) = fun t => exp (v * t ^ 2 / 2) := by
    rw [mgf_fun_id_gaussianReal]; ext t; simp
  have dE : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (v * t ^ 2 / 2)) (v * t * exp (v * t ^ 2 / 2)) t := fun t => by
    have := (((hasDerivAt_pow 2 t).const_mul (v : ℝ)).div_const 2).exp
    exact this.congr_deriv (by push_cast; ring)
  have d1 : deriv (fun t : ℝ => exp (v * t ^ 2 / 2)) = fun t => v * t * exp (v * t ^ 2 / 2) := funext fun t => (dE t).deriv
  have d2 : deriv (fun t : ℝ => v * t * exp (v * t ^ 2 / 2)) = fun t => (v + v ^ 2 * t ^ 2) * exp (v * t ^ 2 / 2) := by
    refine funext fun t => HasDerivAt.deriv ?_
    exact (((hasDerivAt_id t).const_mul (v : ℝ)).mul (dE t)).congr_deriv (by simp only [id]; ring)
  have d3 : deriv (fun t : ℝ => (v + v ^ 2 * t ^ 2) * exp (v * t ^ 2 / 2))
      = fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * exp (v * t ^ 2 / 2) := by
    refine funext fun t => HasDerivAt.deriv ?_
    exact ((((hasDerivAt_pow 2 t).const_mul ((v : ℝ) ^ 2)).const_add (v : ℝ)).mul (dE t)).congr_deriv (by push_cast; ring)
  have d4 : deriv (fun t : ℝ => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * exp (v * t ^ 2 / 2))
      = fun t => (3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) * exp (v * t ^ 2 / 2) := by
    refine funext fun t => HasDerivAt.deriv ?_
    exact ((((hasDerivAt_id t).const_mul (3 * (v : ℝ) ^ 2)).add ((hasDerivAt_pow 3 t).const_mul ((v : ℝ) ^ 3))).mul
      (dE t)).congr_deriv (by simp only [id, Pi.add_apply]; push_cast; ring)
  rw [e] at h
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, d1, d2, d3, d4] at h
  simpa using h.symm

/-! ### The field -/

namespace Modes

variable {μ : Measure X} [IsFiniteMeasure μ] {g : J → X → ℝ} {G : ℝ}

lemma G_nonneg [Nonempty X] (m : Modes μ g G) : 0 ≤ G := by
  rw [← m.diag (Classical.arbitrary X)]; positivity

/-- Pointwise Cauchy--Schwarz. -/
lemma field_sq_le (m : Modes μ g G) (ω : Coef J) (x : X) : field g ω x ^ 2 ≤ G * ‖ω‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← m.diag x, mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma field_abs_le (m : Modes μ g G) (ω : Coef J) (x : X) : |field g ω x| ≤ √G * ‖ω‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by rw [← m.diag x]; positivity)]
  exact m.field_sq_le ω x

lemma mode_abs_le (m : Modes μ g G) (i : J) (x : X) : |g i x| ≤ √G := by
  refine Real.abs_le_sqrt ?_
  rw [← m.diag x]
  exact Finset.single_le_sum (f := fun i => g i x ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

lemma meas_field (m : Modes μ g G) : Measurable (Function.uncurry (field g)) := by
  unfold field Function.uncurry
  have := m.meas
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.mul (by fun_prop) ((m.meas i).comp measurable_snd)

lemma measx (m : Modes μ g G) (ω : Coef J) : Measurable (field g ω) := m.meas_field.comp measurable_prodMk_left

lemma cont_field (g : J → X → ℝ) (x : X) : Continuous (fun ω : Coef J => field g ω x) := by
  unfold field; fun_prop

lemma bdd_int {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hB)

lemma mode_int (m : Modes μ g G) (i : J) : Integrable (g i) μ := bdd_int (m.meas i) (m.mode_abs_le i)

/-- The law of the field at a point. -/
lemma law (m : Modes μ g G) (x : X) :
    (stdGaussian (Coef J)).map (fun ω => field g ω x) = gaussianReal 0 G.toNNReal := by
  set u : Coef J := WithLp.toLp 2 (fun i => g i x) with hu
  have e : (fun ω : Coef J => field g ω x) = innerSL ℝ u := by
    ext ω
    simp [field, hu, PiLp.inner_apply]
  rw [e, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm,
    EuclideanSpace.real_norm_sq_eq]
  simp only [hu, m.diag x]

lemma transfer (m : Modes μ g G) (x : X) (n : ℕ) :
    ∫ ω, field g ω x ^ n ∂(stdGaussian (Coef J)) = ∫ p, p ^ n ∂(gaussianReal 0 G.toNNReal) := by
  rw [← m.law x, integral_map (cont_field g x).measurable.aemeasurable (by fun_prop)]

lemma norm_pow_int (n : ℕ) : Integrable (fun ω : Coef J => ‖ω‖ ^ n) (stdGaussian (Coef J)) := by
  have := (IsGaussian.memLp_id (stdGaussian (Coef J)) n (by simp)).integrable_norm_pow'
  simpa using this

lemma pow_int (m : Modes μ g G) (x : X) (n : ℕ) :
    Integrable (fun ω => field g ω x ^ n) (stdGaussian (Coef J)) := by
  refine ((norm_pow_int (J := J) n).const_mul (√G ^ n)).mono' ((cont_field g x).pow n).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [norm_pow, Real.norm_eq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (m.field_abs_le ω x) n

/-- **The cut-off field satisfies all the hypotheses of `WickField`.** -/
theorem wickField [Nonempty X] (m : Modes μ g G) : WickField μ (stdGaussian (Coef J)) (field g) G := by
  have G0 := m.G_nonneg
  have cG : ((G.toNNReal : NNReal) : ℝ) = G := Real.coe_toNNReal _ G0
  have ix : ∀ ω n, Integrable (fun x => field g ω x ^ n) μ := fun ω n =>
    bdd_int ((m.measx ω).pow_const n) (B := (√G * ‖ω‖) ^ n) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (m.field_abs_le ω x) n
  have m2 : ∀ x, ∫ ω, field g ω x ^ 2 ∂(stdGaussian (Coef J)) = G := fun x => by rw [m.transfer, gauss_mom2, cG]
  have m4 : ∀ x, ∫ ω, field g ω x ^ 4 ∂(stdGaussian (Coef J)) = 3 * G ^ 2 := fun x => by rw [m.transfer, gauss_mom4, cG]
  exact
  { meas := m.meas_field
    int4 := fun ω => ix ω 4
    mean := fun ω => by
      unfold field
      rw [integral_finsetSum _ fun i _ => (m.mode_int i).const_mul _]
      simp [integral_const_mul, m.mean]
    mom2_int := fun x => m.pow_int x 2
    mom4_int := fun x => m.pow_int x 4
    mom2 := fun x => (m2 x).le
    mom4 := fun x => (m4 x).le
    int8 := fun ω => ix ω 8
    mom8_int := fun x => m.pow_int x 8
    mom8 := ⟨_, fun x => (m.transfer x 8).le⟩
    mom1_eq := fun x => by
      have := m.transfer x 1
      simpa using this
    mom2_eq := m2
    mom3_eq := fun x => by rw [m.transfer, gauss_mom3]
    mom4_eq := m4 }

end Modes

end DSTriviality
