import FixedCoupling.RgLnP3
import FixedCoupling.RgMom8
/-!
Package S4a, Lemma 2 of `laststep.md` for the law `mom_ga S` of a Gaussian field: products of linear functionals.
-/
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace MatrixOrder
local notation "ℝ≥0∞" => ENNReal
namespace Rg

section
variable {V : Type} [Fintype V] [DecidableEq V]
local notation "EV" => EuclideanSpace ℝ V

/-- The standard variables: `ζ = √S g`. -/
noncomputable def ln_sq (S : Matrix V V ℝ) : EV →L[ℝ] (V → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : V => ℝ).toContinuousLinearMap.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S))

lemma ln_sq_map (S : Matrix V V ℝ) : (stdGaussian EV).map (ln_sq S) = mom_ga S := by
  rw [mom_ga, multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext x; simp [ln_sq]

/-- The vector of a functional. -/
noncomputable def ln_vec (S : Matrix V V ℝ) (L : (V → ℝ) →L[ℝ] ℝ) : EV := (InnerProductSpace.toDual ℝ EV).symm (L.comp (ln_sq S))

lemma ln_vec_apply (S : Matrix V V ℝ) (L : (V → ℝ) →L[ℝ] ℝ) (g : EV) : ⟪ln_vec S L, g⟫ = L (ln_sq S g) := by
  simp [ln_vec]

lemma ln_ga_std {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (S : Matrix V V ℝ) {G : (V → ℝ) → A} (hG : Continuous G) :
    ∫ z, G z ∂(mom_ga S) = ∫ g, G (ln_sq S g) ∂(stdGaussian EV) := by
  rw [← ln_sq_map, integral_map (by fun_prop) hG.aestronglyMeasurable]

lemma ln_std_inner {ι : Type} [Fintype ι] (a b : EuclideanSpace ℝ ι) :
    ∫ g, ⟪a, g⟫ * ⟪b, g⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) = ⟪a, b⟫ := by
  have h := covarianceBilin_apply_eq_cov (μ := stdGaussian (EuclideanSpace ℝ ι)) IsGaussian.memLp_two_id a b
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at h
  rw [h, covariance]
  have h0 : ∀ c : EuclideanSpace ℝ ι, ∫ g, ⟪c, g⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := fun c =>
    integral_strongDual_stdGaussian (innerSL ℝ c)
  simp [h0]

lemma ln_vec_inner (S : Matrix V V ℝ) (L L' : (V → ℝ) →L[ℝ] ℝ) :
    ⟪ln_vec S L, ln_vec S L'⟫ = ∫ z, L z * L' z ∂(mom_ga S) := by
  rw [← ln_std_inner, ln_ga_std S (by fun_prop)]
  simp only [ln_vec_apply]

variable {X I : Type} [Fintype X] [DecidableEq I]

/-- **Lemma 2** for the field: `F(ζ) = ∑_x c_x ∏_{i ∈ A} L_{i,x}(ζ)`. -/
theorem ln_prod_ga (S : Matrix V V ℝ) (L : I → X → (V → ℝ) →L[ℝ] ℝ) (c : X → ℝ) (A : Finset I) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun z => ∑ x, c x * (∏ i ∈ A, L i x z - ∫ w, ∏ i ∈ A, L i x w ∂(mom_ga S))) (ENNReal.ofReal q) (mom_ga S) ≤
      ln_Dn q A.card * ∑ J ∈ A.powerset.erase ∅, ENNReal.ofReal √(∑ x, ∑ y,
        (∫ w, ∏ i ∈ A \ J, L i x w ∂(mom_ga S)) * (∫ w, ∏ i ∈ A \ J, L i y w ∂(mom_ga S)) * (c x * c y) *
          ∏ i ∈ J, ∫ w, L i x w * L i y w ∂(mom_ga S)) := by
  set a : I → X → EV := fun i x => ln_vec S (L i x) with ha
  have hm : ∀ (B : Finset I) x, ∫ w, ∏ i ∈ B, L i x w ∂(mom_ga S) = ln_mean a B x := fun B x => by
    rw [ln_ga_std S (by fun_prop), ln_mean]
    simp only [ln_pr, ha, ln_vec_apply]
  set v : X → EuclideanSpace ℝ Unit := fun x => WithLp.toLp 2 fun _ => c x with hv
  have hvi : ∀ x y, ⟪v x, v y⟫ = c x * c y := fun x y => by simp [hv, PiLp.inner_apply, mul_comm]
  have h := ln_prod_std a hq A.card A rfl Unit v
  have h1 : ∀ J, (∑ x, ∑ y, (∫ w, ∏ i ∈ A \ J, L i x w ∂(mom_ga S)) * (∫ w, ∏ i ∈ A \ J, L i y w ∂(mom_ga S)) * (c x * c y) *
          ∏ i ∈ J, ∫ w, L i x w * L i y w ∂(mom_ga S)) =
      ∑ x, ∑ y, ln_mean a (A \ J) x * ln_mean a (A \ J) y * ⟪v x, v y⟫ * ∏ i ∈ J, ⟪a i x, a i y⟫ := fun J => by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hm, hm, hvi]
    exact congrArg _ (prod_congr rfl fun i _ => (ln_vec_inner S _ _).symm)
  simp only [h1]
  refine le_trans (le_of_eq ?_) h
  have h2 : Continuous fun z : V → ℝ => ∑ x, c x * (∏ i ∈ A, L i x z - ∫ w, ∏ i ∈ A, L i x w ∂(mom_ga S)) := by fun_prop
  have h4 := eLpNorm_map_measure (μ := stdGaussian EV) (f := ln_sq S) (p := ENNReal.ofReal q) h2.aestronglyMeasurable (by fun_prop)
  rw [ln_sq_map] at h4
  rw [h4]
  refine eLpNorm_congr_norm_ae ?_ ?_ (Filter.Eventually.of_forall fun g => ?_)
  · exact (h2.comp (ln_sq S).continuous).aestronglyMeasurable
  · exact ((ln_Fv_smooth a A v).continuous.sub continuous_const).aestronglyMeasurable
  rw [ln_Fv_mean]
  have h3 : ln_Fv a A v g - ∑ x, ln_mean a A x • v x = WithLp.toLp 2 fun _ => ∑ x, c x * (∏ i ∈ A, L i x (ln_sq S g) - ln_mean a A x) := by
    ext k
    simp only [ln_Fv, ln_pr, ha, ln_vec_apply, hv, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [h3, EuclideanSpace.norm_eq]
  simp only [Function.comp, hm]
  simp [Real.sqrt_sq_eq_abs]

/-- The constant for the means. -/
noncomputable def ln_M (k : ℕ) : ℝ := 1 + k * ∫ x : ℝ, |x| ^ k ∂(gaussianReal 0 1)
lemma ln_M_one (k : ℕ) : 1 ≤ ln_M k := by
  have : 0 ≤ ∫ x : ℝ, |x| ^ k ∂(gaussianReal 0 1) := integral_nonneg fun x => by positivity
  unfold ln_M; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) this]

omit [Fintype X] [DecidableEq I] in
lemma ln_mean_le {ι : Type} [Fintype ι] (a : I → X → EuclideanSpace ℝ ι) (B : Finset I) (x : X) :
    |ln_mean a B x| ≤ ln_M B.card * ∏ i ∈ B, ‖a i x‖ := by
  set μ := stdGaussian (EuclideanSpace ℝ ι)
  set k := B.card with hk
  set u : I → EuclideanSpace ℝ ι := fun i => ‖a i x‖⁻¹ • a i x with hu
  have hu1 : ∀ i, ‖u i‖ ≤ 1 := fun i => by
    rw [hu, norm_smul, norm_inv, norm_norm]; exact inv_mul_le_one
  have hua : ∀ i g, ⟪a i x, g⟫ = ‖a i x‖ * ⟪u i, g⟫ := fun i g => by
    rw [hu, real_inner_smul_left, ← mul_assoc]
    by_cases h : ‖a i x‖ = 0
    · rw [norm_eq_zero.1 h]; simp
    · rw [mul_inv_cancel₀ h, one_mul]
  have hP : 0 ≤ ∏ i ∈ B, ‖a i x‖ := prod_nonneg fun i _ => norm_nonneg _
  have hint : ∀ i, Integrable (fun g => |⟪u i, g⟫| ^ k) μ := fun i => by
    have := (IsGaussian.memLp_dual μ (innerSL ℝ (u i)) (k : ℝ≥0∞) (ENNReal.natCast_ne_top _)).integrable_norm_pow'
    simpa using this
  have hmom : ∀ i, ∫ g, |⟪u i, g⟫| ^ k ∂μ ≤ ∫ x : ℝ, |x| ^ k ∂(gaussianReal 0 1) := fun i => by
    have h1 : μ.map (innerSL ℝ (u i)) = (gaussianReal 0 1).map (fun x => ‖u i‖ * x) := by
      rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian, gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp
    have h2 : ∫ g, |⟪u i, g⟫| ^ k ∂μ = ∫ y, |y| ^ k ∂(μ.map (innerSL ℝ (u i))) := by
      rw [integral_map (by fun_prop) (by fun_prop)]; rfl
    rw [h2, h1, integral_map (by fun_prop) (by fun_prop)]
    simp only [abs_mul, mul_pow, abs_norm]
    rw [integral_const_mul]
    exact mul_le_of_le_one_left (integral_nonneg fun x => by positivity) (pow_le_one₀ (norm_nonneg _) (hu1 i))
  have hpt : ∀ g, |∏ i ∈ B, ⟪u i, g⟫| ≤ 1 + ∑ i ∈ B, |⟪u i, g⟫| ^ k := fun g => by
    rw [abs_prod]
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp
    obtain ⟨j, hj, hj'⟩ := B.exists_max_image (fun i => |⟪u i, g⟫|) hB
    calc ∏ i ∈ B, |⟪u i, g⟫| ≤ ∏ _i ∈ B, |⟪u j, g⟫| := prod_le_prod₀ (fun i _ => abs_nonneg _) hj'
      _ = |⟪u j, g⟫| ^ k := prod_const _
      _ ≤ ∑ i ∈ B, |⟪u i, g⟫| ^ k := single_le_sum (f := fun i => |⟪u i, g⟫| ^ k) (fun i _ => by positivity) hj
      _ ≤ _ := by linarith
  have h1 : ln_mean a B x = (∏ i ∈ B, ‖a i x‖) * ∫ g, ∏ i ∈ B, ⟪u i, g⟫ ∂μ := by
    rw [ln_mean, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by simp only [ln_pr, hua, prod_mul_distrib])
  rw [h1, abs_mul, abs_of_nonneg hP, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hP
  have hsi : Integrable (fun g => ∑ i ∈ B, |⟪u i, g⟫| ^ k) μ := integrable_finsetSum _ fun i _ => hint i
  refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => abs_nonneg _)
    ((integrable_const (1:ℝ)).add hsi) (Filter.Eventually.of_forall hpt)).trans ?_)
  have h2 : ∫ g, (1 + ∑ i ∈ B, |⟪u i, g⟫| ^ k) ∂μ = 1 + ∑ i ∈ B, ∫ g, |⟪u i, g⟫| ^ k ∂μ := by
    rw [integral_add (integrable_const _) hsi, integral_finsetSum _ fun i _ => hint i]; simp
  refine h2.le.trans ?_
  have h3 := sum_le_card_nsmul B _ _ fun i _ => hmom i
  rw [nsmul_eq_mul] at h3
  unfold ln_M; linarith

omit [Fintype X] [DecidableEq I] in
/-- Odd moments vanish. -/
lemma ln_mean_odd {ι : Type} [Fintype ι] (a : I → X → EuclideanSpace ℝ ι) {B : Finset I} (hB : Odd B.card) (x : X) : ln_mean a B x = 0 := by
  have h1 := stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ ι))
  have h2 : ln_mean a B x = - ln_mean a B x := by
    conv_lhs => rw [ln_mean, ← h1]
    rw [integral_map (by fun_prop) (ln_pr_smooth a B x).continuous.aestronglyMeasurable, ln_mean, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [ln_pr, LinearIsometryEquiv.coe_neg, inner_neg_right, prod_neg, hB.neg_one_pow]; ring
  linarith
end
end Rg
