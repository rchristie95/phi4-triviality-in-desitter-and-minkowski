import Mathlib
/-!
Package S4a, Lemma 2 of `laststep.md` (Pisier): the first step. For a centred Gaussian measure `μ` and `F` of class `C¹`,
`E|F - EF|^q ≤ E|F(ζ) - F(ζ')|^q ≤ (π/2)^q E|DF(ζ)ζ'|^q`.
-/
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
namespace Rg

/-- Jensen for the integral of the absolute value. -/
lemma ln_jensen {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {G : Type*} [NormedAddCommGroup G] {f : Ω → G}
    (hf : AEStronglyMeasurable f ν) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ o, ‖f o‖ₑ ∂ν) ^ q ≤ (∫⁻ o, ‖f o‖ₑ ^ q ∂ν) * ν Set.univ ^ (q - 1) := by
  have hq0 : 0 < q := by linarith
  have h := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (p := 1) (q := q) one_pos hq hf
  simp only [eLpNorm', ENNReal.rpow_one, div_one] at h
  have h2 := ENNReal.rpow_le_rpow h hq0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne',
    ENNReal.rpow_one, sub_mul, inv_mul_cancel₀ hq0.ne', one_mul] at h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma ln_path {F : E → H} (hF : ContDiff ℝ 1 F) (x y : E) :
    ‖F x - F y‖ₑ ≤ ∫⁻ θ in Set.Ioc 0 (π / 2), ‖fderiv ℝ F (Real.cos θ • x + Real.sin θ • y) (-Real.sin θ • x + Real.cos θ • y)‖ₑ := by
  have hpi := Real.pi_pos
  have hd : ∀ θ ∈ Set.uIcc 0 (π / 2), HasDerivAt (fun θ : ℝ => F (Real.cos θ • x + Real.sin θ • y))
      (fderiv ℝ F (Real.cos θ • x + Real.sin θ • y) (-Real.sin θ • x + Real.cos θ • y)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ : ℝ => Real.cos θ • x + Real.sin θ • y) (-Real.sin θ • x + Real.cos θ • y) θ :=
      ((Real.hasDerivAt_cos θ).smul_const x).add ((Real.hasDerivAt_sin θ).smul_const y)
    have h0 : HasFDerivAt F (fderiv ℝ F (Real.cos θ • x + Real.sin θ • y)) (Real.cos θ • x + Real.sin θ • y) :=
      (hF.differentiable (by norm_num) _).hasFDerivAt
    exact h0.comp_hasDerivAt θ h1
  have hc : Continuous fun θ : ℝ => fderiv ℝ F (Real.cos θ • x + Real.sin θ • y) (-Real.sin θ • x + Real.cos θ • y) := by
    have := hF.continuous_fderiv (by norm_num)
    exact (this.comp (by fun_prop)).clm_apply (by fun_prop)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by positivity)] at h2
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, zero_smul, one_smul, zero_add, add_zero] at h2
  rw [← neg_sub, ← h2, eNorm_neg]
  exact eNorm_integral_le_lintegral_eNorm _

/-- Pisier's inequality for differences. -/
theorem ln_pisier_diff {μ : Measure E} [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0) {F : E → H} (hF : ContDiff ℝ 1 F)
    {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ z : E × E, ‖F z.1 - F z.2‖ₑ ^ q ∂(μ.prod μ) ≤
      ENNReal.ofReal (π / 2) ^ q * ∫⁻ z : E × E, ‖fderiv ℝ F z.1 z.2‖ₑ ^ q ∂(μ.prod μ) := by
  have hq0 : 0 < q := by linarith
  have hpi := Real.pi_pos
  set R := fun θ : ℝ => (ContinuousLinearMap.rotation θ : E × E →L[ℝ] E × E) with hR
  set g : E × E → H := fun z => fderiv ℝ F z.1 z.2 with hg
  have hgc : Continuous g := by
    have := hF.continuous_fderiv (by norm_num)
    exact (this.comp continuous_fst).clm_apply continuous_snd
  set ν : Measure ℝ := volume.restrict (Set.Ioc 0 (π / 2)) with hν
  have hνu : ν Set.univ = ENNReal.ofReal (π / 2) := by simp [hν]
  have hRc : Continuous fun w : ℝ × (E × E) => R w.1 w.2 := by
    simp only [hR, ContinuousLinearMap.rotation_apply]; fun_prop
  -- the path
  have hpt : ∀ z : E × E, ‖F z.1 - F z.2‖ₑ ≤ ∫⁻ θ, ‖g (R θ z)‖ₑ ∂ν := fun z => ln_path hF z.1 z.2
  have hjoint : Measurable fun w : (E × E) × ℝ => ‖g (R w.2 w.1)‖ₑ ^ q :=
    ((hgc.comp (hRc.comp continuous_swap)).eNorm.measurable).pow_const q
  calc ∫⁻ z : E × E, ‖F z.1 - F z.2‖ₑ ^ q ∂(μ.prod μ)
      ≤ ∫⁻ z, (∫⁻ θ, ‖g (R θ z)‖ₑ ^ q ∂ν) * ENNReal.ofReal (π / 2) ^ (q - 1) ∂(μ.prod μ) := by
        refine lintegral_mono fun z => (ENNReal.rpow_le_rpow (hpt z) hq0.le).trans ?_
        rw [← hνu]
        exact ln_jensen (hgc.comp (hRc.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable hq
    _ = (∫⁻ z, ∫⁻ θ, ‖g (R θ z)‖ₑ ^ q ∂ν ∂(μ.prod μ)) * ENNReal.ofReal (π / 2) ^ (q - 1) :=
        lintegral_mul_const _ hjoint.lintegral_prod_right'
    _ = (∫⁻ θ, ∫⁻ z, ‖g (R θ z)‖ₑ ^ q ∂(μ.prod μ) ∂ν) * ENNReal.ofReal (π / 2) ^ (q - 1) := by
        rw [lintegral_lintegral_swap hjoint.aemeasurable]
    _ = (∫⁻ _θ, ∫⁻ z, ‖g z‖ₑ ^ q ∂(μ.prod μ) ∂ν) * ENNReal.ofReal (π / 2) ^ (q - 1) := by
        congr 1
        refine lintegral_congr fun θ => ?_
        have h5 := IsGaussian.map_rotation_eq_self (μ := μ) (by simpa using hμ) θ
        conv_rhs => rw [← h5]
        rw [lintegral_map ((hgc.eNorm.measurable).pow_const q) (R θ).continuous.measurable]
    _ = _ := by
        rw [lintegral_const, hνu, mul_assoc, mul_comm]
        congr 1
        have h6 : ENNReal.ofReal (π / 2) ≠ 0 := by simpa using hpi
        have h7 := ENNReal.rpow_add (1:ℝ) (q - 1) h6 ENNReal.ofReal_ne_top
        rw [ENNReal.rpow_one, add_sub_cancel] at h7
        exact h7.symm

/-- Symmetrisation. -/
theorem ln_symm {μ : Measure E} [IsProbabilityMeasure μ] {F : E → H} (hF : Continuous F) (hi : Integrable F μ)
    {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ x, ‖F x - ∫ y, F y ∂μ‖ₑ ^ q ∂μ ≤ ∫⁻ z : E × E, ‖F z.1 - F z.2‖ₑ ^ q ∂(μ.prod μ) := by
  have hq0 : 0 < q := by linarith
  rw [lintegral_prod]
  swap
  · exact (((hF.comp continuous_fst).sub (hF.comp continuous_snd)).eNorm.measurable.pow_const q).aemeasurable
  refine lintegral_mono fun x => ?_
  have h1 : F x - ∫ y, F y ∂μ = ∫ y, (F x - F y) ∂μ := by
    rw [integral_sub (integrable_const _) hi]; simp
  rw [h1]
  refine (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) hq0.le).trans ?_
  refine (ln_jensen (continuous_const.sub hF).aestronglyMeasurable hq).trans ?_
  simp
end Rg
