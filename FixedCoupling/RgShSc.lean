import FixedCoupling.RgShDef
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The score identity `sh_ScoreThm` is true: `sh_score`
-/
open MeasureTheory ProbabilityTheory
open scoped Matrix ContDiff
namespace Rg

theorem sh_score : sh_ScoreThm := by
  intro V _ _ K hK Z Z0 Z1 u F hF hc
  set q : (V → ℝ) → ℝ := fun χ => χ ⬝ᵥ K.mulVec χ with hq
  set N : ℝ := ∫ ψ, Real.exp (-(ψ ⬝ᵥ K.mulVec ψ) / 2) * Z ψ with hN
  have N0 : 0 ≤ N := integral_nonneg fun ψ => mul_nonneg (Real.exp_pos _).le (Z0 ψ).le
  have sq : ContDiff ℝ 1 q := by
    simp only [hq, dotProduct, Matrix.mulVec]; fun_prop
  set D : (V → ℝ) → ℝ := fun χ => Real.exp (-(q χ) / 2) * Z χ / N with hD
  have sD : ContDiff ℝ 1 D := ((Real.contDiff_exp.comp ((sq.neg).div_const 2)).mul Z1).div_const N
  have D0 : ∀ χ, 0 ≤ D χ := fun χ => div_nonneg (mul_nonneg (Real.exp_pos _).le (Z0 χ).le) N0
  have key : ∀ G : (V → ℝ) → ℝ, ∫ χ, G χ ∂sh_coarse K Z = ∫ χ, D χ * G χ := fun G => by
    unfold sh_coarse
    rw [integral_withDensity_eq_integral_toReal_smul (sD.continuous.measurable.ennreal_ofReal) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun χ => by
      show (ENNReal.ofReal (D χ)).toReal • G χ = _
      rw [ENNReal.toReal_ofReal (D0 χ), smul_eq_mul])
  have dq : ∀ χ, HasLineDerivAt ℝ q (2 * (χ ⬝ᵥ K.mulVec u)) χ u := fun χ => by
    have sy : u ⬝ᵥ K.mulVec χ = χ ⬝ᵥ K.mulVec u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK, dotProduct_comm]
    have e : (fun t : ℝ => q (χ + t • u)) = fun t => q χ + t * (2 * (χ ⬝ᵥ K.mulVec u)) + t ^ 2 * q u := by
      funext t; simp only [hq, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, sy]; ring
    show HasDerivAt (fun t : ℝ => q (χ + t • u)) _ 0
    rw [e]
    have := (((hasDerivAt_id (0:ℝ)).mul_const (2 * (χ ⬝ᵥ K.mulVec u))).const_add (q χ)).add (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (q u))
    exact this.congr_deriv (by simp)
  have dq' : ∀ χ, fderiv ℝ q χ u = 2 * (χ ⬝ᵥ K.mulVec u) := fun χ =>
    ((sq.differentiable one_ne_zero χ).hasFDerivAt.hasLineDerivAt u).unique (dq χ)
  have dD : ∀ χ, fderiv ℝ D χ u = D χ * (fderiv ℝ Z χ u / Z χ) - (χ ⬝ᵥ K.mulVec u) * D χ := fun χ => by
    have h1 := (sq.differentiable one_ne_zero χ).hasFDerivAt
    have h2 := (Z1.differentiable one_ne_zero χ).hasFDerivAt
    have h5 : HasFDerivAt (fun χ => -(q χ) * (2:ℝ)⁻¹) ((2:ℝ)⁻¹ • -fderiv ℝ q χ) χ := h1.neg.mul_const _
    have h6 : HasFDerivAt (fun χ => Real.exp (-(q χ) * (2:ℝ)⁻¹)) (Real.exp (-(q χ) * (2:ℝ)⁻¹) • (2:ℝ)⁻¹ • -fderiv ℝ q χ) χ := h5.exp
    have h3 : HasFDerivAt (fun χ => Real.exp (-(q χ) * (2:ℝ)⁻¹) * Z χ * N⁻¹)
        (N⁻¹ • (Real.exp (-(q χ) * (2:ℝ)⁻¹) • fderiv ℝ Z χ + Z χ • Real.exp (-(q χ) * (2:ℝ)⁻¹) • (2:ℝ)⁻¹ • -fderiv ℝ q χ)) χ := (h6.mul h2).mul_const _
    have e : D = fun χ => Real.exp (-(q χ) * 2⁻¹) * Z χ * N⁻¹ := by funext χ; simp only [hD, div_eq_mul_inv]
    have h4 : fderiv ℝ D χ u = (N⁻¹ • (Real.exp (-(q χ) * (2:ℝ)⁻¹) • fderiv ℝ Z χ + Z χ • Real.exp (-(q χ) * (2:ℝ)⁻¹) • (2:ℝ)⁻¹ • -fderiv ℝ q χ)) u := by
      rw [e, h3.fderiv]
    have e2 : D χ = Real.exp (-(q χ) * 2⁻¹) * Z χ * N⁻¹ := congrFun e χ
    rw [h4, e2]
    show N⁻¹ * (Real.exp (-(q χ) * (2:ℝ)⁻¹) * fderiv ℝ Z χ u + Z χ * (Real.exp (-(q χ) * (2:ℝ)⁻¹) * ((2:ℝ)⁻¹ * -(fderiv ℝ q χ u)))) = _
    rw [dq' χ]
    have := (Z0 χ).ne'
    field_simp
    ring
  have ii : ∀ G : (V → ℝ) → ℝ, Continuous G → HasCompactSupport G → Integrable G := fun G h h' => h.integrable_of_hasCompactSupport h'
  have cF := hF.continuous
  have cF' : Continuous fun χ => fderiv ℝ F χ u := (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cD' : Continuous fun χ => fderiv ℝ D χ u := (sD.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cZ' : Continuous fun χ => fderiv ℝ Z χ u := (Z1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sF' : HasCompactSupport fun χ => fderiv ℝ F χ u := hc.fderiv_apply (𝕜 := ℝ) u
  have cl : Continuous fun χ : V → ℝ => χ ⬝ᵥ K.mulVec u := by simp only [dotProduct]; fun_prop
  have ibp : ∫ χ, D χ * fderiv ℝ F χ u = -∫ χ, fderiv ℝ D χ u * F χ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (ii _ (cD'.mul cF) hc.mul_left) (ii _ (sD.continuous.mul cF') sF'.mul_left)
      (ii _ (sD.continuous.mul cF) hc.mul_left) (fun χ _ => sD.differentiable one_ne_zero χ) (fun χ _ => hF.differentiable one_ne_zero χ)
  have i1 : Integrable fun χ => -(fderiv ℝ D χ u * F χ) := (ii (fun χ => fderiv ℝ D χ u * F χ) (cD'.mul cF) hc.mul_left).neg
  have i2 : Integrable fun χ => D χ * (F χ * (fderiv ℝ Z χ u / Z χ)) :=
    ii _ (sD.continuous.mul (cF.mul (cZ'.div Z1.continuous fun χ => (Z0 χ).ne'))) (HasCompactSupport.mul_left (f := D) (f' := fun χ => F χ * (fderiv ℝ Z χ u / Z χ)) hc.mul_right)
  rw [key, key, key, ibp, ← integral_neg, ← integral_add i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun χ => ?_)
  show D χ * ((χ ⬝ᵥ K.mulVec u) * F χ) = -(fderiv ℝ D χ u * F χ) + D χ * (F χ * (fderiv ℝ Z χ u / Z χ))
  rw [dD]; ring
end Rg
