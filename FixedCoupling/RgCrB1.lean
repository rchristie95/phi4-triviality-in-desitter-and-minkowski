import Mathlib
/-!
# Package C8, part 1: the Gaussian density and the second moment under a Gaussian law with a weight

* `crB_dens`: the integrals over `N(0,A⁻¹)` are the Lebesgue integrals with the density `e^{-½ φ·Aφ}`, up to one positive factor.
* `crB_shift`: `E[Z e^{t c·ζ}] = e^{t² c·v/2} E[Z(t v + ζ)]`, `A v = c`.
* `crB_second`: if the second differences of `F(ψ) = E[Z(ψ+ζ)]` along `v` are at most `B t²`, then `|E[Z (c·ζ)²] - (c·v) F(0)| ≤ B`.
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal MatrixOrder Matrix.Norms.L2Operator
namespace Rg
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma crB_pi0 : (Measure.pi fun _ : ι => gaussianReal 0 1) =
    (volume : Measure (ι → ℝ)).withDensity fun y => ENNReal.ofReal (((√(2 * Real.pi))⁻¹) ^ Fintype.card ι * Real.exp (-(1 / 2) * ∑ i, y i ^ 2)) := by
  have pdf : ∀ x : ℝ, gaussianPDFReal 0 1 x = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := fun x => by
    simp [gaussianPDFReal]; left; ring
  have e : ∀ x : ι → ℝ, (√(2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (-(1 / 2) * ∑ i, x i ^ 2) = ∏ i, gaussianPDFReal 0 1 (x i) := fun x => by
    simp only [pdf, prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum]
    rw [mul_sum]
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have g0 : ∀ s : ℝ, 0 ≤ gaussianPDFReal 0 1 s := gaussianPDFReal_nonneg 0 1
  have gi : ∀ x, Integrable (fun t : ℝ => gaussianPDFReal 0 1 t) (volume.restrict (s x)) := fun x => (integrable_gaussianPDFReal 0 1).restrict
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (f := fun _ s => gaussianPDFReal 0 1 s) gi) (ae_of_all _ fun φ => prod_nonneg fun x _ => g0 _),
    integral_fintype_prod_eq_prod (fun (_ : ι) s => gaussianPDFReal 0 1 s), ENNReal.ofReal_prod_of_nonneg fun x _ => integral_nonneg fun s => g0 s]
  refine prod_congr rfl fun x _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (gi x) (ae_of_all _ g0), gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs x)]
  rfl

omit [DecidableEq ι] in
lemma crB_pi (f : (ι → ℝ) → ℝ) : ∫ y, f y ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
    ((√(2 * Real.pi))⁻¹) ^ Fintype.card ι * ∫ y : ι → ℝ, f y * Real.exp (-(1 / 2) * ∑ i, y i ^ 2) := by
  rw [crB_pi0, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun y => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring

theorem crB_dens {A : Matrix ι ι ℝ} (hA : A.PosDef) : ∃ κ : ℝ, 0 < κ ∧ ∀ f : (ι → ℝ) → ℝ,
    ∫ ζ, f (WithLp.ofLp ζ) ∂(multivariateGaussian 0 A⁻¹) = κ * ∫ φ : ι → ℝ, f φ * Real.exp (-(1 / 2) * (φ ⬝ᵥ A *ᵥ φ)) := by
  set B := CFC.sqrt A⁻¹ with hB
  have psd : (A⁻¹).PosSemidef := hA.inv.posSemidef
  have hBB : B * B = A⁻¹ := CFC.sqrt_mul_sqrt_self _ psd.nonneg
  have hBs : Bᵀ = B := by
    have := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A⁻¹)).isHermitian
    simpa [IsHermitian] using this
  have dA : IsUnit A.det := hA.det_pos.ne'.isUnit
  have dB : B.det ≠ 0 := by
    intro h
    have h1 := congrArg det hBB
    rw [det_mul, h, zero_mul] at h1
    exact (hA.inv.det_pos).ne h1
  have hBAB : B * A * B = 1 := by
    have h1 : B * (B * A) = 1 := by rw [← mul_assoc, hBB, nonsing_inv_mul _ dA]
    exact mul_eq_one_comm.1 h1
  have hc : (0 : ℝ) < ((√(2 * Real.pi))⁻¹) ^ Fintype.card ι := by positivity
  refine ⟨((√(2 * Real.pi))⁻¹) ^ Fintype.card ι * |(det B)⁻¹|, mul_pos hc (abs_pos.2 (inv_ne_zero dB)), fun f => ?_⟩
  have mB : Measurable fun y : ι → ℝ => B *ᵥ y := (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hmap : (multivariateGaussian 0 A⁻¹).map (WithLp.ofLp) = (Measure.pi fun _ : ι => gaussianReal 0 1).map fun y => B *ᵥ y := by
    rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext y i
    simp [hB]
  have me : MeasurableEmbedding (fun y : ι → ℝ => B *ᵥ y) := by
    refine (Continuous.matrix_mulVec continuous_const continuous_id).measurableEmbedding ?_
    exact mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det B).2 dB.isUnit)
  have ml : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) := (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding
  rw [← ml.integral_map (fun φ => f φ), hmap, me.integral_map, crB_pi, mul_assoc]
  congr 1
  have h2 := Real.map_matrix_volume_pi_eq_smul_volume_pi dB
  have h3 : ∫ φ : ι → ℝ, f φ * Real.exp (-(1 / 2) * (φ ⬝ᵥ A *ᵥ φ)) ∂((volume : Measure (ι → ℝ)).map fun y => B *ᵥ y) =
      |(det B)⁻¹| * ∫ φ : ι → ℝ, f φ * Real.exp (-(1 / 2) * (φ ⬝ᵥ A *ᵥ φ)) := by
    rw [show (fun y : ι → ℝ => B *ᵥ y) = B.mulVecLin from rfl, h2, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  rw [← h3, me.integral_map]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e : (B *ᵥ y) ⬝ᵥ A *ᵥ (B *ᵥ y) = ∑ i, y i ^ 2 := by
    have : (B *ᵥ y) ⬝ᵥ A *ᵥ (B *ᵥ y) = y ⬝ᵥ (B * A * B) *ᵥ y := by
      nth_rw 1 [← hBs]
      rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc]
    rw [this, hBAB, one_mulVec]; simp [dotProduct, pow_two]
  dsimp only
  rw [e]

/-- The shift. -/
theorem crB_shift {A : Matrix ι ι ℝ} (hA : A.PosDef) {c v : ι → ℝ} (hv : A *ᵥ v = c) (Z : (ι → ℝ) → ℝ) (t : ℝ) :
    ∫ ζ, Z (WithLp.ofLp ζ) * Real.exp (t * (c ⬝ᵥ WithLp.ofLp ζ)) ∂(multivariateGaussian 0 A⁻¹) =
      Real.exp (t ^ 2 * (c ⬝ᵥ v) / 2) * ∫ ζ, Z (t • v + WithLp.ofLp ζ) ∂(multivariateGaussian 0 A⁻¹) := by
  obtain ⟨κ, -, h⟩ := crB_dens hA
  have hs : Aᵀ = A := by simpa [IsHermitian] using hA.isHermitian
  rw [h fun φ => Z φ * Real.exp (t * (c ⬝ᵥ φ)), h fun φ => Z (t • v + φ), mul_left_comm]
  congr 1
  rw [← integral_const_mul, ← integral_add_left_eq_self _ (t • v)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  congr 2
  have e1 : v ⬝ᵥ A *ᵥ φ = c ⬝ᵥ φ := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, hv]
  simp only [mulVec_add, mulVec_smul, hv, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, e1]
  rw [dotProduct_comm φ c, dotProduct_comm v c]; ring

/-- `e^s + e^{-s} - 2 = e^{-s}(e^s-1)²`. -/
lemma crB_cosh (s : ℝ) : Real.exp s + Real.exp (-s) - 2 = Real.exp (-s) * (Real.exp s - 1) ^ 2 := by
  have : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (2 - Real.exp s) * this

lemma crB_exp1 (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  have h1 := Real.add_one_le_exp u
  have h2 := Real.add_one_le_exp (-u)
  have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have e1 : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg _)
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg h]
    nlinarith [Real.exp_pos u]
  · have : Real.exp u ≤ 1 := Real.exp_le_one_iff.2 h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos h] at *
    nlinarith

lemma crB_dom {t : ℝ} (ht : |t| ≤ 1) (x : ℝ) : |Real.exp (-(t * x)) * ((Real.exp (t * x) - 1) / t) ^ 2| ≤ 2 * (Real.exp (4 * x) + Real.exp (-(4 * x))) := by
  have a : |t * x| ≤ |x| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht
  have b : |(Real.exp (t * x) - 1) / t| ≤ |x| * Real.exp |x| := by
    rcases eq_or_ne t 0 with h | h
    · subst h; simp; positivity
    · rw [abs_div, div_le_iff₀ (abs_pos.2 h)]
      calc _ ≤ |t * x| * Real.exp |t * x| := crB_exp1 _
        _ ≤ |t * x| * Real.exp |x| := by gcongr
        _ = _ := by rw [abs_mul]; ring
  have c : |x| ^ 2 ≤ 2 * Real.exp |x| := by have := Real.quadratic_le_exp_of_nonneg (abs_nonneg x); nlinarith [abs_nonneg x]
  have d : Real.exp (-(t * x)) ≤ Real.exp |x| := Real.exp_le_exp.2 ((neg_le_abs _).trans a)
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
  calc _ ≤ Real.exp |x| * (|x| * Real.exp |x|) ^ 2 := by gcongr
    _ = |x| ^ 2 * Real.exp |x| ^ 3 := by ring
    _ ≤ 2 * Real.exp |x| * Real.exp |x| ^ 3 := by gcongr
    _ = 2 * Real.exp (4 * |x|) := by rw [show 4 * |x| = (4 : ℕ) * |x| by norm_num, Real.exp_natCast_mul]; ring
    _ ≤ _ := by
      gcongr
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(4 * x))]
      · rw [abs_of_nonpos h, show 4 * -x = -(4 * x) by ring]; linarith [Real.exp_pos (4 * x)]

lemma crB_expint {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (c : ι → ℝ) (a : ℝ) :
    Integrable (fun ζ : EuclideanSpace ℝ ι => Real.exp (a * (c ⬝ᵥ WithLp.ofLp ζ))) (multivariateGaussian 0 S) := by
  have h := (measurePreserving_inner_multivariateGaussian (μ := 0) hS (WithLp.toLp 2 c))
  have h2 := h.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal a)
  refine h2.congr (ae_of_all _ fun ζ => ?_)
  simp [Function.comp, PiLp.inner_apply, dotProduct, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
lemma crB_int3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b c : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    ∫ x, (a x + b x - 2 * c x) ∂μ = ∫ x, a x ∂μ + ∫ x, b x ∂μ - 2 * ∫ x, c x ∂μ := by
  have h1 : ∫ x, (a x + b x) ∂μ = ∫ x, a x ∂μ + ∫ x, b x ∂μ := integral_add ha hb
  have h2 : ∫ x, 2 * c x ∂μ = 2 * ∫ x, c x ∂μ := integral_const_mul _ _
  rw [← h1, ← h2]
  exact integral_sub (ha.add hb) (hc.const_mul 2)

/-- **The second moment.** -/
theorem crB_second {A : Matrix ι ι ℝ} (hA : A.PosDef) {c v : ι → ℝ} (hv : A *ᵥ v = c) {Z : (ι → ℝ) → ℝ} (mZ : Measurable Z) {Cb : ℝ}
    (hZ : ∀ φ, |Z φ| ≤ Cb) {B : ℝ} (hB : ∀ t : ℝ, |t| ≤ 1 → |∫ ζ, Z (t • v + WithLp.ofLp ζ) ∂(multivariateGaussian 0 A⁻¹) +
      ∫ ζ, Z ((-t) • v + WithLp.ofLp ζ) ∂(multivariateGaussian 0 A⁻¹) - 2 * ∫ ζ, Z (WithLp.ofLp ζ) ∂(multivariateGaussian 0 A⁻¹)| ≤ B * t ^ 2) :
    |∫ ζ, Z (WithLp.ofLp ζ) * (c ⬝ᵥ WithLp.ofLp ζ) ^ 2 ∂(multivariateGaussian 0 A⁻¹) -
      (c ⬝ᵥ v) * ∫ ζ, Z (WithLp.ofLp ζ) ∂(multivariateGaussian 0 A⁻¹)| ≤ B := by
  set μ := multivariateGaussian 0 A⁻¹ with hμ
  have psd : (A⁻¹).PosSemidef := hA.inv.posSemidef
  set F : ℝ → ℝ := fun t => ∫ ζ, Z (t • v + WithLp.ofLp ζ) ∂μ with hF
  set F0 := ∫ ζ, Z (WithLp.ofLp ζ) ∂μ
  set σ := c ⬝ᵥ v
  set X : EuclideanSpace ℝ ι → ℝ := fun ζ => c ⬝ᵥ WithLp.ofLp ζ with hX
  have mX : Measurable X := by simp only [hX, dotProduct]; fun_prop
  have mZ' : Measurable fun ζ : EuclideanSpace ℝ ι => Z (WithLp.ofLp ζ) := mZ.comp (WithLp.measurable_ofLp 2 _)
  have iZ : ∀ a : ℝ, Integrable (fun ζ => Z (WithLp.ofLp ζ) * Real.exp (a * X ζ)) μ := fun a =>
    (crB_expint psd c a).bdd_mul mZ'.aestronglyMeasurable (ae_of_all _ fun ζ => hZ _)
  set J : ℝ → ℝ := fun t => ∫ ζ, Z (WithLp.ofLp ζ) * (Real.exp (-(t * X ζ)) * ((Real.exp (t * X ζ) - 1) / t) ^ 2) ∂μ with hJ
  have key : ∀ t, t ≠ 0 → J t = Real.exp (t ^ 2 * σ / 2) * ((F t + F (-t) - 2 * F0) / t ^ 2) + 2 * F0 * ((Real.exp (t ^ 2 * σ / 2) - 1) / t ^ 2) := by
    intro t ht
    have h1 := crB_shift hA hv Z t
    have h2 := crB_shift hA hv Z (-t)
    rw [neg_sq] at h2
    have e0 : F0 = ∫ ζ, Z (WithLp.ofLp ζ) * Real.exp (0 * X ζ) ∂μ := by simp [F0]
    have e : J t = (∫ ζ, Z (WithLp.ofLp ζ) * Real.exp (t * X ζ) ∂μ + ∫ ζ, Z (WithLp.ofLp ζ) * Real.exp (-t * X ζ) ∂μ - 2 * F0) / t ^ 2 := by
      rw [e0, ← crB_int3 (iZ _) (iZ _) (iZ _), ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
      have := crB_cosh (t * X ζ)
      simp only [zero_mul, Real.exp_zero, neg_mul]
      rw [div_pow, ← mul_div_assoc, ← this]; ring
    rw [e, h1, h2]
    simp only [hF]; field_simp; ring
  -- the sequence
  set u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hu
  have u0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have upos : ∀ n, 0 < u n := fun n => by positivity
  have u1 : ∀ n, |u n| ≤ 1 := fun n => by
    rw [abs_of_pos (upos n), hu]; dsimp only; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have une : Tendsto u atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨u0, Eventually.of_forall fun n => (upos n).ne'⟩
  have sl : ∀ x : ℝ, Tendsto (fun n => (Real.exp (u n * x) - 1) / u n) atTop (𝓝 x) := fun x => by
    have h : HasDerivAt (fun t : ℝ => Real.exp (t * x)) x 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const x).exp
      simpa using this
    have := (h.tendsto_slope).comp une
    refine this.congr fun n => ?_
    simp [slope_def_field]
  have L1 : Tendsto (fun n => J (u n)) atTop (𝓝 (∫ ζ, Z (WithLp.ofLp ζ) * X ζ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ζ => Cb * (2 * (Real.exp (4 * X ζ) + Real.exp (-(4 * X ζ))))) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact (mZ'.mul (by fun_prop)).aestronglyMeasurable
    · refine (((crB_expint psd c 4).add ?_).const_mul 2).const_mul Cb
      simpa using crB_expint psd c (-4)
    · refine ae_of_all _ fun ζ => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hZ _) (crB_dom (u1 n) _) (abs_nonneg _) ((abs_nonneg _).trans (hZ 0))
    · refine ae_of_all _ fun ζ => ?_
      have a : Tendsto (fun n => Real.exp (-(u n * X ζ))) atTop (𝓝 1) := by
        have : Tendsto (fun n => -(u n * X ζ)) atTop (𝓝 0) := by simpa using (u0.mul_const (X ζ)).neg
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp this
      simpa using (a.mul ((sl (X ζ)).pow 2)).const_mul (Z (WithLp.ofLp ζ))
  have q0 : Tendsto (fun n => u n ^ 2 * σ / 2) atTop (𝓝 0) := by simpa using ((u0.pow 2).mul_const σ).div_const 2
  have E1 : Tendsto (fun n => Real.exp (u n ^ 2 * σ / 2)) atTop (𝓝 1) := by simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp q0
  have L2 : Tendsto (fun n => (Real.exp (u n ^ 2 * σ / 2) - 1) / u n ^ 2) atTop (𝓝 (σ / 2)) := by
    have h : HasDerivAt (fun t : ℝ => Real.exp (t * (σ / 2))) (σ / 2) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (σ / 2)).exp
      simpa using this
    have w : Tendsto (fun n => u n ^ 2) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨by simpa using u0.pow 2, Eventually.of_forall fun n => (pow_pos (upos n) 2).ne'⟩
    refine ((h.tendsto_slope).comp w).congr fun n => ?_
    simp [slope_def_field, mul_div_assoc]
  have lim : Tendsto (fun n => |J (u n) - 2 * F0 * ((Real.exp (u n ^ 2 * σ / 2) - 1) / u n ^ 2)|) atTop (𝓝 |∫ ζ, Z (WithLp.ofLp ζ) * X ζ ^ 2 ∂μ - σ * F0|) := by
    have := (L1.sub (L2.const_mul (2 * F0))).abs
    rwa [show 2 * F0 * (σ / 2) = σ * F0 by ring] at this
  have lim2 : Tendsto (fun n => Real.exp (u n ^ 2 * σ / 2) * B) atTop (𝓝 B) := by simpa using E1.mul_const B
  refine le_of_tendsto_of_tendsto' lim lim2 fun n => ?_
  rw [key _ (upos n).ne', add_sub_cancel_right, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [abs_div, abs_of_pos (pow_pos (upos n) 2), div_le_iff₀ (pow_pos (upos n) 2)]
  exact hB _ (u1 n)
end
end Rg
