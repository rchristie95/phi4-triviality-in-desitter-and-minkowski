import FixedCoupling.RgCov13

/-!
`notes/t3_covariance.md`, the analytic part of the proof of Lemma 3: exponential moments of a Gaussian
quadratic form by the trace and the row sums of the covariance.

* `mom_gauss_map`: `A ζ` has the covariance `A S Aᵀ` if `ζ` has the covariance `S`.
* `mom_exp_quad`: if the rows of `M = A S Aᵀ` have `∑ⱼ |Mᵢⱼ| ≤ 1/4`, then `E exp |Aζ|² ≤ exp(2 tr M)`,
  with convergence.
* `mom_exp_quad_bd`: the form with bounds for the diagonal and for the row sums.

Difference from the text: none. The field is a centred Gaussian vector on a finite index set, given by its
law `multivariateGaussian 0 S`. The step from the row sums to the eigenvalues is Gershgorin's theorem.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Real

namespace Rg

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

/-- The linear map of a matrix between Euclidean spaces. -/
noncomputable def mom_L (A : Matrix J V ℝ) : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ J :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => toLp 2 (A *ᵥ ofLp x)
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r x => by ext i; simp [Matrix.mulVec_smul] }

omit [DecidableEq V] [DecidableEq J] in
@[simp] lemma mom_L_apply (A : Matrix J V ℝ) (x : EuclideanSpace ℝ V) (j : J) :
    mom_L A x j = ∑ v, A j v * x v := rfl

/-- The image of a centred Gaussian vector under a matrix. -/
theorem mom_gauss_map {S : Matrix V V ℝ} (hS : S.PosSemidef) (A : Matrix J V ℝ) :
    (multivariateGaussian 0 S).map (mom_L A) = multivariateGaussian 0 (A * S * Aᵀ) := by
  have hM : (A * S * Aᵀ).PosSemidef := by
    simpa using hS.mul_mul_conjTranspose_same A
  refine Measure.ext_of_charFun ?_
  ext t
  have e : ∀ x : EuclideanSpace ℝ V, inner ℝ (mom_L A x) t = inner ℝ x (toLp 2 (Aᵀ *ᵥ ofLp t)) := by
    intro x
    simp only [PiLp.inner_apply, mom_L_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 : charFun ((multivariateGaussian 0 S).map (mom_L A)) t =
      charFun (multivariateGaussian 0 S) (toLp 2 (Aᵀ *ᵥ ofLp t)) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp only [e]
  rw [h1, charFun_multivariateGaussian hS, charFun_multivariateGaussian hM]
  congr 2
  · simp
  · congr 2
    simp only [← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec (ofLp t), ← Matrix.mulVec_transpose]

/-- `E e^{m g²} = (1 - 2m)^{-1/2} ≤ e^{2m}` for a standard normal `g` and `0 ≤ m ≤ 1/4`. -/
lemma mom_one {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1/4) :
    Integrable (fun x : ℝ => Real.exp (m * x ^ 2)) (gaussianReal 0 1) ∧
      ∫ x, Real.exp (m * x ^ 2) ∂(gaussianReal 0 1) ≤ Real.exp (2 * m) := by
  have hb : 0 < 1/2 - m := by linarith
  have e : ∀ x : ℝ, gaussianPDFReal 0 1 x * Real.exp (m * x ^ 2) =
      (√(2 * π))⁻¹ * Real.exp (-(1/2 - m) * x ^ 2) := by
    intro x
    rw [gaussianPDFReal_def, mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2; ring
  constructor
  · rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF 0 1) (Filter.Eventually.of_forall fun x => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul, e]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, e]
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    have e2 : (2 * π)⁻¹ * (π / (1/2 - m)) = (1 - 2 * m)⁻¹ := by
      have := Real.pi_pos
      field_simp
    rw [e2, Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    have h3 : 0 < 1 - 2 * m := by linarith
    rw [inv_le_iff_one_le_mul₀ h3]
    have h4 : 1 + 4 * m ≤ Real.exp (4 * m) := by linarith [Real.add_one_le_exp (4 * m)]
    have : ((2:ℕ):ℝ) * (2 * m) = 4 * m := by push_cast; ring
    rw [this]
    nlinarith

/-- `E exp(∑ mᵢ gᵢ²)` for independent standard normal `gᵢ`. -/
lemma mom_diag {m : J → ℝ} (h0 : ∀ i, 0 ≤ m i) (h1 : ∀ i, m i ≤ 1/4) :
    Integrable (fun x : EuclideanSpace ℝ J => Real.exp (∑ i, m i * x i ^ 2))
        (stdGaussian (EuclideanSpace ℝ J)) ∧
      ∫ x : EuclideanSpace ℝ J, Real.exp (∑ i, m i * x i ^ 2) ∂(stdGaussian (EuclideanSpace ℝ J)) ≤
        Real.exp (2 * ∑ i, m i) := by
  rw [← map_pi_eq_stdGaussian]
  have hc : Continuous fun x : EuclideanSpace ℝ J => Real.exp (∑ i, m i * x i ^ 2) := by fun_prop
  have hm : Measurable (toLp 2 : (J → ℝ) → EuclideanSpace ℝ J) := by fun_prop
  constructor
  · rw [integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable]
    simp only [Function.comp_def, Real.exp_sum]
    exact Integrable.fintype_prod (f := fun i x => Real.exp (m i * x ^ 2))
      fun i => (mom_one (h0 i) (h1 i)).1
  · rw [integral_map hm.aemeasurable hc.aestronglyMeasurable]
    simp only [Real.exp_sum]
    rw [integral_fintype_prod_eq_prod (f := fun i x => Real.exp (m i * x ^ 2)), Finset.mul_sum,
      Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun x => (Real.exp_pos _).le)
      fun i _ => (mom_one (h0 i) (h1 i)).2

/-- Every eigenvalue is at most the largest row sum. -/
lemma mom_eig {M : Matrix J J ℝ} (hM : M.PosSemidef) {r : ℝ} (hr : ∀ i, ∑ j, |M i j| ≤ r) (i : J) :
    hM.1.eigenvalues i ≤ r := by
  have hv : Module.End.HasEigenvalue M.mulVecLin (hM.1.eigenvalues i) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⇑(hM.1.eigenvectorBasis i)) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
      exact hM.1.mulVec_eigenvectorBasis i
    · intro h
      have h2 := hM.1.eigenvectorBasis.orthonormal.ne_zero i
      exact h2 (by ext j; exact congrFun h j)
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hv
  rw [Metric.mem_closedBall, Real.dist_eq] at hk
  have h1 := (abs_le.1 hk).2
  have h2 : |M k k| + ∑ j ∈ Finset.univ.erase k, |M k j| = ∑ j, |M k j| :=
    Finset.add_sum_erase _ (fun j => |M k j|) (Finset.mem_univ k)
  simp only [Real.norm_eq_abs] at h1
  linarith [hr k, le_abs_self (M k k)]

/-- `E exp |X|² ≤ exp(2 tr M)` for a centred Gaussian vector with covariance `M`. -/
lemma mom_exp_sq {M : Matrix J J ℝ} (hM : M.PosSemidef) (hr : ∀ i, ∑ j, |M i j| ≤ 1/4) :
    Integrable (fun x : EuclideanSpace ℝ J => Real.exp (∑ i, x i ^ 2)) (multivariateGaussian 0 M) ∧
      ∫ x : EuclideanSpace ℝ J, Real.exp (∑ i, x i ^ 2) ∂(multivariateGaussian 0 M) ≤
        Real.exp (2 * M.trace) := by
  set m := hM.1.eigenvalues with hm
  have h0 : ∀ i, 0 ≤ m i := hM.eigenvalues_nonneg
  have h1 : ∀ i, m i ≤ 1/4 := mom_eig hM hr
  set U : Matrix J J ℝ := (hM.1.eigenvectorUnitary : Matrix J J ℝ) with hU
  have hUU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  have hsp : M = U * diagonal m * Uᵀ := by
    have := hM.1.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using this
  set s : J → ℝ := fun i => √(m i)
  have hss : diagonal s * diagonal s = diagonal m := by
    rw [diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (h0 i)
  set B := U * diagonal s with hB
  have hBB : B * 1 * Bᵀ = M := by
    rw [hsp, hB, Matrix.mul_one, transpose_mul, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal s), hss, Matrix.mul_assoc]
  have hBt : Bᵀ * B = diagonal m := by
    rw [hB, transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUU,
      Matrix.one_mul, hss]
  have hmap := mom_gauss_map (J := J) Matrix.PosSemidef.one B
  rw [hBB, multivariateGaussian_zero_one] at hmap
  have hq : ∀ x : EuclideanSpace ℝ J, ∑ i, mom_L B x i ^ 2 = ∑ i, m i * x i ^ 2 := by
    intro x
    have e1 : ∑ i, mom_L B x i ^ 2 = (B *ᵥ ofLp x) ⬝ᵥ (B *ᵥ ofLp x) :=
      Finset.sum_congr rfl fun i _ => by rw [pow_two]; rfl
    rw [e1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hBt]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc : Continuous fun x : EuclideanSpace ℝ J => Real.exp (∑ i, x i ^ 2) := by fun_prop
  have hd := mom_diag h0 h1
  have htr : M.trace = ∑ i, m i := by simpa using hM.1.trace_eq_sum_eigenvalues
  rw [← hmap, integrable_map_measure hc.aestronglyMeasurable (by fun_prop),
    integral_map (by fun_prop) hc.aestronglyMeasurable, htr]
  simp only [Function.comp_def, hq]
  exact hd

/-- **Exponential moments of a Gaussian quadratic form.** `ζ` is centred Gaussian with covariance `S`,
`M = A S Aᵀ` is the covariance of `Aζ`. If all row sums of `|M|` are at most `1/4`, then
`E exp |Aζ|² ≤ exp(2 tr M)`. -/
theorem mom_exp_quad {S : Matrix V V ℝ} (hS : S.PosSemidef) (A : Matrix J V ℝ)
    (hr : ∀ i, ∑ j, |(A * S * Aᵀ) i j| ≤ 1/4) :
    Integrable (fun ζ : EuclideanSpace ℝ V => Real.exp (∑ i, (∑ v, A i v * ζ v) ^ 2))
        (multivariateGaussian 0 S) ∧
      ∫ ζ : EuclideanSpace ℝ V, Real.exp (∑ i, (∑ v, A i v * ζ v) ^ 2) ∂(multivariateGaussian 0 S) ≤
        Real.exp (2 * (A * S * Aᵀ).trace) := by
  have hM : (A * S * Aᵀ).PosSemidef := by simpa using hS.mul_mul_conjTranspose_same A
  have h := mom_exp_sq hM hr
  have hc : Continuous fun x : EuclideanSpace ℝ J => Real.exp (∑ i, x i ^ 2) := by fun_prop
  rw [← mom_gauss_map hS A, integrable_map_measure hc.aestronglyMeasurable (by fun_prop),
    integral_map (by fun_prop) hc.aestronglyMeasurable] at h
  exact h

/-- The form used below: the diagonal of the covariance of `Aζ` is at most `e`, a row sum at most `1/4`. -/
theorem mom_exp_quad_bd {S : Matrix V V ℝ} (hS : S.PosSemidef) (A : Matrix J V ℝ)
    (hr : ∀ i, ∑ j, |(A * S * Aᵀ) i j| ≤ 1/4) {T : ℝ} (hT : ∑ i, (A * S * Aᵀ) i i ≤ T) :
    Integrable (fun ζ : EuclideanSpace ℝ V => Real.exp (∑ i, (∑ v, A i v * ζ v) ^ 2))
        (multivariateGaussian 0 S) ∧
      ∫ ζ : EuclideanSpace ℝ V, Real.exp (∑ i, (∑ v, A i v * ζ v) ^ 2) ∂(multivariateGaussian 0 S) ≤
        Real.exp (2 * T) := by
  obtain ⟨h1, h2⟩ := mom_exp_quad hS A hr
  refine ⟨h1, h2.trans (Real.exp_le_exp.2 ?_)⟩
  have : (A * S * Aᵀ).trace = ∑ i, (A * S * Aᵀ) i i := rfl
  linarith

end Rg
