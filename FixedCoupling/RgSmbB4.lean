import FixedCoupling.RgSmbA20
/-!
# P5, part 4: the three integrations by parts of Prop. L in one step: `smb_core`

With `Y = χ(J_x)`, `𝔮 = χ_x² + χ_x Y + Y² - u_x(x)`: `(χ_x - Y) 𝔮 = χ_x³ - Y³ - u_x(x)(χ_x - Y)`; one application of the score identity to `𝔮 Φ Θ` gives the reduction of the cube.
-/
open MeasureTheory Filter Topology Finset
open scoped Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ}

/-- `𝔮`. -/
noncomputable def smb_qq {ι : Type*} [Fintype ι] (J : ι → ℝ) (x : ι) (u0 : ℝ) (χ : ι → ℝ) : ℝ := χ x ^ 2 + χ x * (∑ y, J y * χ y) + (∑ y, J y * χ y) ^ 2 - u0
/-- `log Z₁` without its constant, on typical fields. -/
noncomputable def smb_lZ (F : sm_Fam) (a t : ℝ) (QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ) (χ : F.Fld a) : ℝ :=
  -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ

theorem smb_core (hK : (F.C1 a)⁻¹.IsSymm) {C C₀ M : ℝ} {V₀ : (F.par a).Pot} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ}
    (H : sh_LastStep' (F.par a) (F.m a) C (4 * M) (F.g a) V₀ (F.fl a t).1 (F.fl a t).2 QW Q3 EY) {Θ : F.Fld a → ℝ}
    (hΘ : sh1_Cut (sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a))) C₀ Θ) (sΘ : tsupport Θ ⊆ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a))
    {J u : F.Site a → ℝ} {x : F.Site a} (hu : ∀ y, (F.C1 a)⁻¹.mulVec u y = (if y = x then 1 else 0) - J y) {Φ : F.Fld a → ℝ} (hΦ : ContDiff ℝ 1 Φ) (c1 : ℝ) :
    ∫ χ, (χ x ^ 3 - 3 * c1 * χ x - (∑ y, J y * χ y) ^ 3) * (Φ χ * Θ χ) ∂F.law a t =
      ∫ χ, ((3 * (u x - c1) + ∑ y, J y * u y) * χ x + 2 * (∑ y, J y * u y) * ∑ y, J y * χ y) * (Φ χ * Θ χ) ∂F.law a t
      + ∫ χ, smb_qq J x (u x) χ * (fderiv ℝ Φ χ u * Θ χ) ∂F.law a t + ∫ χ, smb_qq J x (u x) χ * (Φ χ * fderiv ℝ Θ χ u) ∂F.law a t
      + ∫ χ, smb_qq J x (u x) χ * (Φ χ * Θ χ) * fderiv ℝ (smb_lZ F a t QW Q3 EY) χ u ∂F.law a t := by
  set μ := F.law a t with hμ
  set j := ∑ y, J y * u y with hj
  set Y : F.Fld a → ℝ := fun χ => ∑ y, J y * χ y with hY
  set q : F.Fld a → ℝ := smb_qq J x (u x) with hq
  have Z1 : ContDiff ℝ 1 (F.Z1 a t) := H.smooth.of_le (by norm_cast)
  have Θ1 : ContDiff ℝ 1 Θ := hΘ.smooth.of_le (by norm_cast)
  have ci : ∀ {f : F.Fld a → ℝ}, Continuous f → HasCompactSupport f → Integrable f μ := fun hf hc => sh1_coarse_int Z1.continuous hf hc
  have cY : Continuous Y := by rw [hY]; fun_prop
  have dq : ContDiff ℝ 1 q := by rw [hq]; unfold smb_qq; fun_prop
  have ax : ∀ (y : F.Site a) (χ : F.Fld a), HasFDerivAt (fun χ : F.Fld a => χ y) (ContinuousLinearMap.proj y : F.Fld a →L[ℝ] ℝ) χ := fun y χ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F.Site a => ℝ) y).hasFDerivAt
  have aY : ∀ χ, HasFDerivAt Y (∑ y, J y • (ContinuousLinearMap.proj y : F.Fld a →L[ℝ] ℝ)) χ := fun χ => HasFDerivAt.fun_sum fun y _ => (ax y χ).const_mul (J y)
  have fq : ∀ χ, fderiv ℝ q χ u = (2 * u x + j) * χ x + (u x + 2 * j) * Y χ := fun χ => by
    have h : HasFDerivAt q _ χ := (((((ax x χ).pow 2).add ((ax x χ).mul (aY χ))).add ((aY χ).pow 2)).sub_const (u x))
    rw [h.fderiv]
    simp [hY, hj]; ring
  have main := sh1_score_last H hΘ sΘ hK (dq.mul hΦ) hu
  change ∫ χ, χ x * ((q χ * Φ χ) * Θ χ) ∂μ = ∫ χ, Y χ * ((q χ * Φ χ) * Θ χ) ∂μ + ∫ χ, fderiv ℝ (fun χ => q χ * Φ χ) χ u * Θ χ ∂μ + ∫ χ, (q χ * Φ χ) * fderiv ℝ Θ χ u ∂μ
      + ∫ χ, (q χ * Φ χ) * Θ χ * fderiv ℝ (smb_lZ F a t QW Q3 EY) χ u ∂μ at main
  have fP : ∀ χ, fderiv ℝ (fun χ => q χ * Φ χ) χ u = q χ * fderiv ℝ Φ χ u + Φ χ * fderiv ℝ q χ u := fun χ => by
    have h : HasFDerivAt (fun χ => q χ * Φ χ) _ χ := (dq.differentiable one_ne_zero χ).hasFDerivAt.mul (hΦ.differentiable one_ne_zero χ).hasFDerivAt
    rw [h.fderiv]; simp
  have cΦ := hΦ.continuous
  have cΘ := Θ1.continuous
  have cq := dq.continuous
  have cdΦ : Continuous fun χ => fderiv ℝ Φ χ u := (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cx : Continuous fun χ : F.Fld a => χ x := continuous_apply x
  have i1 : Integrable (fun χ => χ x * ((q χ * Φ χ) * Θ χ)) μ := ci (cx.mul ((cq.mul cΦ).mul cΘ)) (hΘ.comp.mul_left.mul_left)
  have i2 : Integrable (fun χ => Y χ * ((q χ * Φ χ) * Θ χ)) μ := ci (cY.mul ((cq.mul cΦ).mul cΘ)) (hΘ.comp.mul_left.mul_left)
  have i3 : Integrable (fun χ => q χ * (fderiv ℝ Φ χ u * Θ χ)) μ := ci (cq.mul (cdΦ.mul cΘ)) (hΘ.comp.mul_left.mul_left)
  have i4 : Integrable (fun χ => ((2 * u x + j) * χ x + (u x + 2 * j) * Y χ) * (Φ χ * Θ χ)) μ := ci (((cx.const_mul _).add (cY.const_mul _)).mul (cΦ.mul cΘ)) (hΘ.comp.mul_left.mul_left)
  have i5 : Integrable (fun χ => ((u x - 3 * c1) * χ x - u x * Y χ) * (Φ χ * Θ χ)) μ := ci (((cx.const_mul _).sub (cY.const_mul _)).mul (cΦ.mul cΘ)) (hΘ.comp.mul_left.mul_left)
  have e3 : ∫ χ, fderiv ℝ (fun χ => q χ * Φ χ) χ u * Θ χ ∂μ = ∫ χ, q χ * (fderiv ℝ Φ χ u * Θ χ) ∂μ + ∫ χ, ((2 * u x + j) * χ x + (u x + 2 * j) * Y χ) * (Φ χ * Θ χ) ∂μ := by
    rw [← integral_add i3 i4]
    exact integral_congr_ae (ae_of_all _ fun χ => by dsimp only; rw [fP, fq]; ring)
  have e1 : ∫ χ, (χ x ^ 3 - 3 * c1 * χ x - Y χ ^ 3) * (Φ χ * Θ χ) ∂μ = ∫ χ, χ x * ((q χ * Φ χ) * Θ χ) ∂μ - ∫ χ, Y χ * ((q χ * Φ χ) * Θ χ) ∂μ + ∫ χ, ((u x - 3 * c1) * χ x - u x * Y χ) * (Φ χ * Θ χ) ∂μ := by
    have i12 : Integrable (fun χ => χ x * ((q χ * Φ χ) * Θ χ) - Y χ * ((q χ * Φ χ) * Θ χ)) μ := i1.sub i2
    rw [← integral_sub i1 i2, ← integral_add i12 i5]
    exact integral_congr_ae (ae_of_all _ fun χ => by dsimp only; rw [hq]; unfold smb_qq; ring)
  have e2 : ∫ χ, ((3 * (u x - c1) + j) * χ x + 2 * j * Y χ) * (Φ χ * Θ χ) ∂μ = ∫ χ, ((2 * u x + j) * χ x + (u x + 2 * j) * Y χ) * (Φ χ * Θ χ) ∂μ + ∫ χ, ((u x - 3 * c1) * χ x - u x * Y χ) * (Φ χ * Θ χ) ∂μ := by
    rw [← integral_add i4 i5]
    exact integral_congr_ae (ae_of_all _ fun χ => by dsimp only; ring)
  have e4 : ∫ χ, (q χ * Φ χ) * fderiv ℝ Θ χ u ∂μ = ∫ χ, q χ * (Φ χ * fderiv ℝ Θ χ u) ∂μ := integral_congr_ae (ae_of_all _ fun χ => by dsimp only; ring)
  have e5 : ∫ χ, (q χ * Φ χ) * Θ χ * fderiv ℝ (smb_lZ F a t QW Q3 EY) χ u ∂μ = ∫ χ, q χ * (Φ χ * Θ χ) * fderiv ℝ (smb_lZ F a t QW Q3 EY) χ u ∂μ := integral_congr_ae (ae_of_all _ fun χ => by dsimp only; ring)
  rw [e3, e4, e5] at main
  change ∫ χ, (χ x ^ 3 - 3 * c1 * χ x - Y χ ^ 3) * (Φ χ * Θ χ) ∂μ = ∫ χ, ((3 * (u x - c1) + j) * χ x + 2 * j * Y χ) * (Φ χ * Θ χ) ∂μ + _ + _ + _
  rw [e1, e2]
  linarith
end Rg
