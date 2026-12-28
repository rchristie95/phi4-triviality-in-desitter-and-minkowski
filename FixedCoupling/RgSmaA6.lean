import FixedCoupling.RgSmaA1
import FixedCoupling.RgShDef

/-!
# Package P1, part 6: the law of the coarse field, for any finite index set

`F` is the weight of the spins relative to `N(0,C)`, `c Z(χ) = ∫ F(χ+ζ) dN(0,W)`, `C = C₁+W`. Then `sh_coarse C₁⁻¹ Z` is the law of `𝔨φ' + ξ`.
-/
open MeasureTheory ProbabilityTheory Matrix
namespace Rg
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(1+‖χ‖ⁿ) e^{-χAχ/2}` is integrable. -/
lemma sma_gint {A : Matrix ι ι ℝ} (hA : A.PosDef) (n : ℕ) : Integrable fun χ : ι → ℝ => (1 + ‖χ‖ ^ n) * Real.exp (-(χ ⬝ᵥ A *ᵥ χ) / 2) := by
  obtain ⟨κ, κ0, hκ⟩ := crB_dens hA
  have h := hκ fun χ => 1 + ‖χ‖ ^ n
  have m : MemLp (fun ζ : EuclideanSpace ℝ ι => WithLp.ofLp ζ) n (multivariateGaussian 0 A⁻¹) := by
    have h1 := IsGaussian.memLp_id (multivariateGaussian (0 : EuclideanSpace ℝ ι) A⁻¹) n (by simp)
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℝ).toContinuousLinearMap.comp_memLp' h1
  have i : Integrable (fun ζ : EuclideanSpace ℝ ι => 1 + ‖WithLp.ofLp ζ‖ ^ n) (multivariateGaussian 0 A⁻¹) := (integrable_const _).add (by
    rcases Nat.eq_zero_or_pos n with e | e
    · subst e; simp only [pow_zero]; exact integrable_const _
    · exact m.integrable_norm_pow e.ne')
  have p : 1 ≤ ∫ ζ : EuclideanSpace ℝ ι, 1 + ‖WithLp.ofLp ζ‖ ^ n ∂(multivariateGaussian 0 A⁻¹) := by
    have := integral_mono (integrable_const (1:ℝ)) i fun ζ => by simp only [le_add_iff_nonneg_right]; positivity
    simpa using this
  have e : (fun χ : ι → ℝ => (1 + ‖χ‖ ^ n) * Real.exp (-(χ ⬝ᵥ A *ᵥ χ) / 2)) = fun φ => (1 + ‖φ‖ ^ n) * Real.exp (-(1 / 2) * (φ ⬝ᵥ A *ᵥ φ)) := by
    funext χ; congr 2; ring
  rw [e]
  by_contra hc
  rw [h, integral_undef hc, mul_zero] at p
  linarith

section
variable {A : Matrix ι ι ℝ} (hA : A.PosDef) {Z : (ι → ℝ) → ℝ} (mZ : Measurable Z) (Z0 : ∀ χ, 0 < Z χ) {B : ℝ} (hB : ∀ χ, Z χ ≤ B)
include hA mZ Z0 hB

lemma sma_cint (n : ℕ) : Integrable fun χ : ι → ℝ => (1 + ‖χ‖ ^ n) * (Real.exp (-(χ ⬝ᵥ A *ᵥ χ) / 2) * Z χ) := by
  have := (sma_gint hA n).mul_bdd (c := B) mZ.aestronglyMeasurable (ae_of_all _ fun χ => by rw [Real.norm_eq_abs, abs_of_pos (Z0 χ)]; exact hB χ)
  simpa only [mul_assoc] using this

lemma sma_int : Integrable fun χ : ι → ℝ => Real.exp (-(χ ⬝ᵥ A *ᵥ χ) / 2) * Z χ := by
  have := (sma_cint hA mZ Z0 hB 0).const_mul (1 / 2)
  refine this.congr (ae_of_all _ fun χ => ?_)
  simp only [pow_zero]; ring

lemma sma_ipos : 0 < ∫ χ : ι → ℝ, Real.exp (-(χ ⬝ᵥ A *ᵥ χ) / 2) * Z χ := by
  have p : ∀ χ : ι → ℝ, 0 < Real.exp (-(χ ⬝ᵥ A *ᵥ χ) / 2) * Z χ := fun χ => mul_pos (Real.exp_pos _) (Z0 χ)
  refine (integral_pos_iff_support_of_nonneg (fun χ => (p χ).le) (sma_int hA mZ Z0 hB)).2 ?_
  have : Function.support (fun χ : ι → ℝ => Real.exp (-(χ ⬝ᵥ A *ᵥ χ) / 2) * Z χ) = Set.univ := Set.eq_univ_of_forall fun χ => (p χ).ne'
  rw [this]
  exact isOpen_univ.measure_pos _ Set.univ_nonempty

omit hA hB in
lemma sma_co_meas : Measurable fun χ : ι → ℝ => ENNReal.ofReal (Real.exp (-(χ ⬝ᵥ A *ᵥ χ) / 2) * Z χ / ∫ ψ : ι → ℝ, Real.exp (-(ψ ⬝ᵥ A *ᵥ ψ) / 2) * Z ψ) := by
  have : Measurable fun χ : ι → ℝ => χ ⬝ᵥ A *ᵥ χ := by simp only [dotProduct, mulVec]; fun_prop
  fun_prop

lemma sma_co_prob : IsProbabilityMeasure (sh_coarse A Z) := by
  have p := sma_ipos hA mZ Z0 hB
  refine ⟨?_⟩
  unfold sh_coarse
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal ((sma_int hA mZ Z0 hB).div_const _)
    (ae_of_all _ fun χ => div_nonneg (mul_nonneg (Real.exp_pos _).le (Z0 χ).le) p.le), integral_div, div_self p.ne', ENNReal.ofReal_one]

/-- Integrals against `sh_coarse` as Gaussian integrals. -/
lemma sma_co_eq (f : (ι → ℝ) → ℝ) : (∫ χ, f χ ∂sh_coarse A Z) * ∫ ζ, Z (WithLp.ofLp ζ) ∂(multivariateGaussian 0 A⁻¹) =
    ∫ ζ, f (WithLp.ofLp ζ) * Z (WithLp.ofLp ζ) ∂(multivariateGaussian 0 A⁻¹) := by
  obtain ⟨κ, κ0, hκ⟩ := crB_dens hA
  have p := sma_ipos hA mZ Z0 hB
  rw [hκ Z, hκ fun χ => f χ * Z χ]
  unfold sh_coarse
  rw [integral_withDensity_eq_integral_toReal_smul (sma_co_meas (A := A) mZ Z0) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have e1 : ∫ φ : ι → ℝ, Z φ * Real.exp (-(1 / 2) * (φ ⬝ᵥ A *ᵥ φ)) = ∫ ψ : ι → ℝ, Real.exp (-(ψ ⬝ᵥ A *ᵥ ψ) / 2) * Z ψ :=
    integral_congr_ae (ae_of_all _ fun φ => by dsimp only; rw [mul_comm]; congr 2; ring)
  have e2 : ∀ φ : ι → ℝ, (ENNReal.ofReal (Real.exp (-(φ ⬝ᵥ A *ᵥ φ) / 2) * Z φ / ∫ ψ : ι → ℝ, Real.exp (-(ψ ⬝ᵥ A *ᵥ ψ) / 2) * Z ψ)).toReal • f φ =
      f φ * Z φ * Real.exp (-(1 / 2) * (φ ⬝ᵥ A *ᵥ φ)) / ∫ ψ : ι → ℝ, Real.exp (-(ψ ⬝ᵥ A *ᵥ ψ) / 2) * Z ψ := fun φ => by
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Real.exp_pos _).le (Z0 φ).le) p.le), smul_eq_mul, show -(1 / 2) * (φ ⬝ᵥ A *ᵥ φ) = -(φ ⬝ᵥ A *ᵥ φ) / 2 by ring]; ring
  simp only [e2]
  rw [e1, integral_div]
  generalize (∫ ψ : ι → ℝ, Real.exp (-(ψ ⬝ᵥ A *ᵥ ψ) / 2) * Z ψ) = N at p ⊢
  field_simp

lemma sma_co_mom (n : ℕ) : Integrable (fun χ : ι → ℝ => ‖χ‖ ^ n) (sh_coarse A Z) := by
  have p := sma_ipos hA mZ Z0 hB
  unfold sh_coarse
  rw [integrable_withDensity_iff_integrable_smul' (sma_co_meas (A := A) mZ Z0) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  change Integrable (fun χ : ι → ℝ => (ENNReal.ofReal (Real.exp (-(χ ⬝ᵥ A *ᵥ χ) / 2) * Z χ / ∫ ψ : ι → ℝ, Real.exp (-(ψ ⬝ᵥ A *ᵥ ψ) / 2) * Z ψ)).toReal • ‖χ‖ ^ n) volume
  refine ((sma_cint hA mZ Z0 hB n).div_const (∫ ψ : ι → ℝ, Real.exp (-(ψ ⬝ᵥ A *ᵥ ψ) / 2) * Z ψ)).mono' ?_ (ae_of_all _ fun χ => ?_)
  · exact ((sma_co_meas (A := A) mZ Z0).ennreal_toReal.smul (measurable_norm.pow_const n)).aestronglyMeasurable
  · have q : 0 ≤ Real.exp (-(χ ⬝ᵥ A *ᵥ χ) / 2) * Z χ / ∫ ψ : ι → ℝ, Real.exp (-(ψ ⬝ᵥ A *ᵥ ψ) / 2) * Z ψ := div_nonneg (mul_nonneg (Real.exp_pos _).le (Z0 χ).le) p.le
    rw [ENNReal.toReal_ofReal q, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg q (pow_nonneg (norm_nonneg _) n))]
    exact (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right (by linarith : ‖χ‖ ^ n ≤ 1 + ‖χ‖ ^ n) q).trans (le_of_eq (mul_div_assoc _ _ _).symm))
end

/-- **The law of the coarse field.** -/
theorem sma_law {C C1 W : Matrix ι ι ℝ} (hC : C.PosDef) (h1 : C1.PosDef) (hW : W.PosSemidef) (e : C = C1 + W) (hD : (C1 - C1 * C⁻¹ * C1).PosSemidef)
    {F Z : (ι → ℝ) → ℝ} (mF : Measurable F) (mZ : Measurable Z) {B B' : ℝ} (F0 : ∀ φ, 0 < F φ) (hF : ∀ φ, F φ ≤ B) (Z0 : ∀ χ, 0 < Z χ) (hB' : ∀ χ, Z χ ≤ B')
    {c : ℝ} (c0 : 0 < c) (hZ : ∀ χ, ∫ ζ, F (χ + WithLp.ofLp ζ) ∂(multivariateGaussian 0 W) = c * Z χ)
    {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ] {s : ℝ}
    (hμ : ∀ f : (ι → ℝ) → ℝ, (∫ φ, f (s • φ) ∂μ) * ∫ ζ, F (WithLp.ofLp ζ) ∂(multivariateGaussian 0 C) = ∫ ζ, f (WithLp.ofLp ζ) * F (WithLp.ofLp ζ) ∂(multivariateGaussian 0 C)) :
    sh_coarse C1⁻¹ Z = (μ.prod (multivariateGaussian 0 (C1 - C1 * C⁻¹ * C1))).map fun o => (C1 * C⁻¹) *ᵥ (s • o.1) + WithLp.ofLp o.2 := by
  have hA := h1.inv
  have eA : C1⁻¹⁻¹ = C1 := nonsing_inv_nonsing_inv _ h1.det_pos.ne'.isUnit
  set P := multivariateGaussian (0 : EuclideanSpace ℝ ι) C
  set P1 := multivariateGaussian (0 : EuclideanSpace ℝ ι) C1
  set PD := multivariateGaussian (0 : EuclideanSpace ℝ ι) (C1 - C1 * C⁻¹ * C1)
  set PW := multivariateGaussian (0 : EuclideanSpace ℝ ι) W
  have mo : Measurable fun ζ : EuclideanSpace ℝ ι => WithLp.ofLp ζ := WithLp.measurable_ofLp 2 _
  have mK : Measurable fun x : ι → ℝ => (C1 * C⁻¹) *ᵥ x := by
    exact (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin (C1 * C⁻¹))).measurable
  have mG : Measurable fun o : (ι → ℝ) × EuclideanSpace ℝ ι => (C1 * C⁻¹) *ᵥ (s • o.1) + WithLp.ofLp o.2 :=
    (mK.comp (measurable_fst.const_smul s)).add (mo.comp measurable_snd)
  have mG' : Measurable fun o : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => (C1 * C⁻¹) *ᵥ WithLp.ofLp o.1 + WithLp.ofLp o.2 :=
    (mK.comp (mo.comp measurable_fst)).add (mo.comp measurable_snd)
  have G := sma_gauss hC h1.posSemidef hW e hD
  -- the identity for the indicator of a measurable set
  have key : ∀ S : Set (ι → ℝ), MeasurableSet S → ∫ ζ, (∫ ξ, S.indicator (fun _ => (1:ℝ)) ((C1 * C⁻¹) *ᵥ WithLp.ofLp ζ + WithLp.ofLp ξ) ∂PD) * F (WithLp.ofLp ζ) ∂P =
      c * ∫ χ, S.indicator (fun _ => (1:ℝ)) (WithLp.ofLp χ) * Z (WithLp.ofLp χ) ∂P1 := by
    intro S hS
    have mI : Measurable (S.indicator fun _ => (1:ℝ)) := measurable_const.indicator hS
    have bI : ∀ x, ‖S.indicator (fun _ => (1:ℝ)) x‖ ≤ 1 := fun x => by
      by_cases h : x ∈ S <;> simp [h]
    have bF : ∀ x, ‖F x‖ ≤ B := fun x => by rw [Real.norm_eq_abs, abs_of_pos (F0 x)]; exact hF x
    have B0 : 0 ≤ B := (F0 0).le.trans (hF 0)
    set Ψ : (ι → ℝ) × (ι → ℝ) → ℝ := fun p => S.indicator (fun _ => (1:ℝ)) p.2 * F p.1 with hΨ
    have mΨ : Measurable Ψ := (mI.comp measurable_snd).mul (mF.comp measurable_fst)
    have bΨ : ∀ p, ‖Ψ p‖ ≤ B := fun p => by
      rw [hΨ, norm_mul]
      calc _ ≤ 1 * B := mul_le_mul (bI _) (bF _) (norm_nonneg _) zero_le_one
        _ = B := one_mul B
    have m1 : Measurable fun o : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => (WithLp.ofLp o.1, (C1 * C⁻¹) *ᵥ WithLp.ofLp o.1 + WithLp.ofLp o.2) := (mo.comp measurable_fst).prodMk mG'
    have m2 : Measurable fun o : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => (WithLp.ofLp o.1 + WithLp.ofLp o.2, WithLp.ofLp o.1) :=
      ((mo.comp measurable_fst).add (mo.comp measurable_snd)).prodMk (mo.comp measurable_fst)
    have g := congrArg (fun ν : Measure ((ι → ℝ) × (ι → ℝ)) => ∫ p, Ψ p ∂ν) G
    simp only at g
    rw [integral_map m1.aemeasurable mΨ.aestronglyMeasurable, integral_map m2.aemeasurable mΨ.aestronglyMeasurable,
      integral_prod (fun o : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => Ψ (WithLp.ofLp o.1, (C1 * C⁻¹) *ᵥ WithLp.ofLp o.1 + WithLp.ofLp o.2)) (Integrable.of_bound (mΨ.comp m1).aestronglyMeasurable B (ae_of_all _ fun _ => bΨ _)),
      integral_prod (fun o : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => Ψ (WithLp.ofLp o.1 + WithLp.ofLp o.2, WithLp.ofLp o.1)) (Integrable.of_bound (mΨ.comp m2).aestronglyMeasurable B (ae_of_all _ fun _ => bΨ _))] at g
    simp only [hΨ, integral_mul_const, integral_const_mul] at g
    rw [g, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun χ => ?_)
    dsimp only
    rw [hZ]; ring
  have kF : ∫ ζ, F (WithLp.ofLp ζ) ∂P = c * ∫ χ, Z (WithLp.ofLp χ) ∂P1 := by
    have := key Set.univ MeasurableSet.univ
    simpa using this
  have I0 : 0 < ∫ χ, Z (WithLp.ofLp χ) ∂P1 := by
    obtain ⟨κ, κ0, hκ⟩ := crB_dens hA
    rw [eA] at hκ
    rw [hκ Z]
    refine mul_pos κ0 ((sma_ipos hA mZ Z0 hB').trans_le (le_of_eq (integral_congr_ae (ae_of_all _ fun φ => ?_))))
    dsimp only; rw [mul_comm]; congr 2; ring
  have pr := sma_co_prob hA mZ Z0 hB'
  have pr2 : IsProbabilityMeasure ((μ.prod PD).map fun o => (C1 * C⁻¹) *ᵥ (s • o.1) + WithLp.ofLp o.2) := (Measure.isProbabilityMeasure_map_iff mG.aemeasurable).2 inferInstance
  refine Measure.ext fun S hS => ?_
  rw [← measureReal_eq_measureReal_iff]
  have mI : Measurable (S.indicator fun _ => (1:ℝ)) := measurable_const.indicator hS
  have r1 := sma_co_eq hA mZ Z0 hB' (S.indicator fun _ => (1:ℝ))
  rw [eA] at r1
  have r2 := hμ fun φ => ∫ ξ, S.indicator (fun _ => (1:ℝ)) ((C1 * C⁻¹) *ᵥ φ + WithLp.ofLp ξ) ∂PD
  rw [key S hS, kF, ← r1] at r2
  have r3 : ∫ φ, ∫ ξ, S.indicator (fun _ => (1:ℝ)) ((C1 * C⁻¹) *ᵥ (s • φ) + WithLp.ofLp ξ) ∂PD ∂μ = ∫ χ, S.indicator (fun _ => (1:ℝ)) χ ∂((μ.prod PD).map fun o => (C1 * C⁻¹) *ᵥ (s • o.1) + WithLp.ofLp o.2) := by
    rw [integral_map mG.aemeasurable mI.aestronglyMeasurable, integral_prod (fun o : (ι → ℝ) × EuclideanSpace ℝ ι => S.indicator (fun _ => (1:ℝ)) ((C1 * C⁻¹) *ᵥ (s • o.1) + WithLp.ofLp o.2)) (Integrable.of_bound (mI.comp mG).aestronglyMeasurable 1 (ae_of_all _ fun o => ?_))]
    by_cases h : (C1 * C⁻¹) *ᵥ (s • o.1) + WithLp.ofLp o.2 ∈ S <;> simp [h]
  rw [r3] at r2
  have r4 : ∀ ν : Measure (ι → ℝ), ∫ χ, S.indicator (fun _ => (1:ℝ)) χ ∂ν = ν.real S := fun ν => by rw [integral_indicator hS]; simp
  rw [r4, r4] at r2
  have : 0 < c * ∫ χ, Z (WithLp.ofLp χ) ∂P1 := mul_pos c0 I0
  refine mul_right_cancel₀ this.ne' (Eq.trans ?_ r2.symm)
  ring
end Rg
