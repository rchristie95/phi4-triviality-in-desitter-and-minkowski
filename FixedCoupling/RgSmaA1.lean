import FixedCoupling.RgCrB1

/-!
# Package P1, part 1: two Gaussian representations of the pair (field, coarse field)

`sma_gauss` : `(φ, 𝔨φ+ξ)`, `φ ~ N(0,C)`, `ξ ~ N(0,𝔇)`, has the law of `(χ+ζ, χ)`, `χ ~ N(0,C₁)`, `ζ ~ N(0,w)`, if `C = C₁+w`, `𝔨 = C₁C⁻¹`, `𝔇 = C₁-C₁C⁻¹C₁`.
-/
open MeasureTheory ProbabilityTheory Matrix
namespace Rg
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sma_cf {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (c : ι → ℝ) (l : StrongDual ℝ (EuclideanSpace ℝ ι)) (hl : ∀ ω, l ω = c ⬝ᵥ WithLp.ofLp ω) :
    charFunDual (multivariateGaussian 0 S) l = Complex.exp (((-(c ⬝ᵥ S *ᵥ c) / 2 : ℝ) : ℂ)) := by
  have e : l = InnerProductSpace.toDualMap ℝ _ (WithLp.toLp 2 c) := by
    ext ω
    rw [hl, InnerProductSpace.toDualMap_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [e, ← charFun_eq_charFunDual_toDualMap, charFun_multivariateGaussian hS]
  congr 1
  simp [neg_div]

lemma sma_dual (L : StrongDual ℝ ((ι → ℝ) × (ι → ℝ))) : ∃ a b : ι → ℝ, ∀ x y, L (x, y) = a ⬝ᵥ x + b ⬝ᵥ y := by
  refine ⟨fun i => L (Pi.single i 1, 0), fun i => L (0, Pi.single i 1), fun x y => ?_⟩
  have h : ∀ l : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ x, l x = (fun i => l (Pi.single i 1)) ⬝ᵥ x := fun l x => by
    rw [LinearMap.pi_apply_eq_sum_univ l x, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]; congr 2
    funext j; simp [Pi.single_apply, eq_comm]
  have e : L (x, y) = L (x, 0) + L (0, y) := by rw [← map_add]; simp
  rw [e]
  have h1 := h ((L : _ →ₗ[ℝ] ℝ).comp (LinearMap.inl ℝ (ι → ℝ) (ι → ℝ))) x
  have h2 := h ((L : _ →ₗ[ℝ] ℝ).comp (LinearMap.inr ℝ (ι → ℝ) (ι → ℝ))) y
  simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, ContinuousLinearMap.coe_coe] at h1 h2
  rw [h1, h2]

theorem sma_gauss {C C1 w : Matrix ι ι ℝ} (hC : C.PosDef) (h1 : C1.PosSemidef) (hw : w.PosSemidef) (e : C = C1 + w)
    (hD : (C1 - C1 * C⁻¹ * C1).PosSemidef) :
    ((multivariateGaussian 0 C).prod (multivariateGaussian 0 (C1 - C1 * C⁻¹ * C1))).map
      (fun o => (WithLp.ofLp o.1, (C1 * C⁻¹) *ᵥ WithLp.ofLp o.1 + WithLp.ofLp o.2)) =
    ((multivariateGaussian 0 C1).prod (multivariateGaussian 0 w)).map (fun o => (WithLp.ofLp o.1 + WithLp.ofLp o.2, WithLp.ofLp o.1)) := by
  have s1 : C1ᵀ = C1 := by simpa [IsHermitian] using h1.isHermitian
  have sC : Cᵀ = C := by simpa [IsHermitian] using hC.isHermitian
  have uC : IsUnit C.det := hC.det_pos.ne'.isUnit
  let of : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) := (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℝ).toContinuousLinearMap
  have hof : ∀ x, of x = WithLp.ofLp x := fun x => rfl
  let K : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (C1 * C⁻¹))
  have hK : ∀ x, K x = (C1 * C⁻¹) *ᵥ x := fun x => rfl
  let p1 := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)
  let p2 := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)
  let A : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) × (ι → ℝ) := (of.comp p1).prod ((K.comp (of.comp p1)) + of.comp p2)
  let B : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) × (ι → ℝ) := (of.comp p1 + of.comp p2).prod (of.comp p1)
  change Measure.map A _ = Measure.map B _
  have := hC.posSemidef
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  obtain ⟨a, b, hL⟩ := sma_dual L
  rw [charFunDual_map, charFunDual_map, charFunDual_prod, charFunDual_prod,
    sma_cf hC.posSemidef (a + (C1 * C⁻¹)ᵀ *ᵥ b) _ ?_, sma_cf hD b _ ?_, sma_cf h1 (a + b) _ ?_, sma_cf hw a _ ?_, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.ofReal_add, ← Complex.ofReal_add]
  · congr 2
    have t : ∀ v : ι → ℝ, ((C1 * C⁻¹)ᵀ *ᵥ b) ⬝ᵥ v = b ⬝ᵥ (C1 * C⁻¹) *ᵥ v := fun v => by
      rw [mulVec_transpose, ← dotProduct_mulVec]
    have t2 : C * (C1 * C⁻¹)ᵀ = C1 := by
      rw [transpose_mul, transpose_nonsing_inv, sC, s1, ← mul_assoc, mul_nonsing_inv _ uC, one_mul]
    have t3 : C1 * C⁻¹ * C = C1 := by rw [mul_assoc, nonsing_inv_mul _ uC, mul_one]
    have q1 : (a + (C1 * C⁻¹)ᵀ *ᵥ b) ⬝ᵥ C *ᵥ (a + (C1 * C⁻¹)ᵀ *ᵥ b) = a ⬝ᵥ C *ᵥ a + a ⬝ᵥ C1 *ᵥ b + b ⬝ᵥ C1 *ᵥ a + b ⬝ᵥ (C1 * C⁻¹ * C1) *ᵥ b := by
      rw [mulVec_add, mulVec_mulVec, t2, add_dotProduct, dotProduct_add, dotProduct_add, t, t, mulVec_mulVec, mulVec_mulVec, t3]; ring
    have q2 : a ⬝ᵥ C *ᵥ a = a ⬝ᵥ C1 *ᵥ a + a ⬝ᵥ w *ᵥ a := by rw [e, add_mulVec, dotProduct_add]
    rw [q1, q2, sub_mulVec, dotProduct_sub, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring
  all_goals intro ω
  · change L (WithLp.ofLp (0 : EuclideanSpace ℝ ι) + WithLp.ofLp ω, WithLp.ofLp (0 : EuclideanSpace ℝ ι)) = _
    rw [hL, WithLp.ofLp_zero, zero_add, dotProduct_zero, add_zero]
  · change L (WithLp.ofLp ω + WithLp.ofLp (0 : EuclideanSpace ℝ ι), WithLp.ofLp ω) = _
    rw [hL, WithLp.ofLp_zero, add_zero, add_dotProduct]
  · change L (WithLp.ofLp (0 : EuclideanSpace ℝ ι), (C1 * C⁻¹) *ᵥ WithLp.ofLp (0 : EuclideanSpace ℝ ι) + WithLp.ofLp ω) = _
    rw [hL, WithLp.ofLp_zero, mulVec_zero, zero_add, dotProduct_zero, zero_add]
  · change L (WithLp.ofLp ω, (C1 * C⁻¹) *ᵥ WithLp.ofLp ω + WithLp.ofLp (0 : EuclideanSpace ℝ ι)) = _
    rw [hL, WithLp.ofLp_zero, add_zero, add_dotProduct, mulVec_transpose, ← dotProduct_mulVec]
end Rg
