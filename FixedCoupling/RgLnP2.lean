import FixedCoupling.RgLnP1
/-!
Package S4a, Lemma 2 of `laststep.md` in standard variables: `‖F - EF‖_q ≤ c_q ‖ |DF|_HS ‖_q`, `q ≥ 2` real,
`c_q = (π/2) (E|g|^q)^(1/q)`, `g` standard normal. The diagonalisation of the note is replaced by Minkowski over the coordinates.
-/
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
namespace Rg

/-- `(E|g|^q)^(1/q)`. -/
noncomputable def ln_m (q : ℝ) : ℝ≥0∞ := eLpNorm (fun x : ℝ => x) (ENNReal.ofReal q) (gaussianReal 0 1)
/-- The constant of Pisier's inequality. -/
noncomputable def ln_c (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal (π / 2) * ln_m q

lemma ln_m_ne (q : ℝ) : ln_m q ≠ ⊤ := by
  have h := (IsGaussian.memLp_id (gaussianReal 0 1) (ENNReal.ofReal q) ENNReal.ofReal_ne_top)
  exact h.eLpNorm_ne_top
lemma ln_c_ne (q : ℝ) : ln_c q ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ln_m_ne q)

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Moments of a linear functional. -/
lemma ln_lin_moment (L : E →L[ℝ] ℝ) (q : ℝ) :
    eLpNorm (fun y => L y) (ENNReal.ofReal q) (stdGaussian E) = ‖L‖ₑ * ln_m q := by
  have h1 : (stdGaussian E).map L = (gaussianReal 0 1).map (fun x => ‖L‖ * x) := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian, variance_dual_stdGaussian, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  have h2 := eLpNorm_map_measure (μ := stdGaussian E) (f := L) (g := fun x : ℝ => x) (p := ENNReal.ofReal q)
    (by fun_prop) (by fun_prop)
  have h3 := eLpNorm_map_measure (μ := gaussianReal 0 1) (f := fun x => ‖L‖ * x) (g := fun x : ℝ => x) (p := ENNReal.ofReal q)
    (by fun_prop) (by fun_prop)
  have h4 : eLpNorm (fun y => L y) (ENNReal.ofReal q) (stdGaussian E) = eLpNorm (fun x : ℝ => ‖L‖ * x) (ENNReal.ofReal q) (gaussianReal 0 1) := by
    rw [h1] at h2; exact h2.symm.trans h3
  rw [h4]
  have h5 := eLpNorm_const_smul (‖L‖) (fun x : ℝ => x) (ENNReal.ofReal q) (gaussianReal 0 1)
  simpa [ln_m, Pi.smul_def] using h5

variable {κ : Type*} [Fintype κ]

/-- A Gaussian vector `Tζ`, by Minkowski over the coordinates. -/
lemma ln_vec_moment (T : E →L[ℝ] EuclideanSpace ℝ κ) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun y => T y) (ENNReal.ofReal q) (stdGaussian E) ≤
      ENNReal.ofReal √(∑ k, ‖(EuclideanSpace.proj k : EuclideanSpace ℝ κ →L[ℝ] ℝ).comp T‖ ^ 2) * ln_m q := by
  set L := fun k => (EuclideanSpace.proj k : EuclideanSpace ℝ κ →L[ℝ] ℝ).comp T with hL
  have hq2 : ENNReal.ofReal (q / 2) * ENNReal.ofReal 2 = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
  have h1 : eLpNorm (fun y => T y) (ENNReal.ofReal q) (stdGaussian E) ^ (2:ℝ) ≤
      (ENNReal.ofReal √(∑ k, ‖L k‖ ^ 2) * ln_m q) ^ (2:ℝ) := by
    rw [← hq2, ← eLpNorm_norm_rpow (fun y => T y) (by fun_prop) (by norm_num)]
    have h2 : (fun y => ‖T y‖ ^ (2:ℝ)) = ∑ k, fun y => ‖L k y‖ ^ (2:ℝ) := by
      funext y
      simp only [Finset.sum_apply, Real.rpow_two, EuclideanSpace.norm_sq_eq]
      rfl
    rw [h2]
    refine (eLpNorm_sum_le ?_).trans ?_
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · have h3 : ∀ k, eLpNorm (fun y => ‖L k y‖ ^ (2:ℝ)) (ENNReal.ofReal (q / 2)) (stdGaussian E) = ENNReal.ofReal (‖L k‖ ^ 2) * ln_m q ^ (2:ℝ) := by
        intro k
        rw [eLpNorm_norm_rpow (fun y => L k y) (by fun_prop) (by norm_num), hq2, ln_lin_moment, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      rw [Finset.sum_congr rfl fun k _ => h3 k, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
        Real.sq_sqrt (Finset.sum_nonneg fun k _ => by positivity)]
  exact (ENNReal.rpow_le_rpow_iff (by norm_num)).1 h1
end

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The derivative as an array; its norm is the Hilbert-Schmidt norm. -/
noncomputable def ln_gr (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (κ × ι) :=
  WithLp.toLp 2 fun ki => fderiv ℝ F x (EuclideanSpace.single ki.2 1) ki.1

lemma ln_gr_norm (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    √(∑ k, ‖(EuclideanSpace.proj k : EuclideanSpace ℝ κ →L[ℝ] ℝ).comp (fderiv ℝ F x)‖ ^ 2) = ‖ln_gr F x‖ := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(EuclideanSpace.basisFun ι ℝ).norm_dual]
  simp [ln_gr]

lemma ln_gr_cont {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hF : ContDiff ℝ 1 F) : Continuous (ln_gr F) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ki => ?_)
  have := hF.continuous_fderiv (by norm_num)
  exact (EuclideanSpace.proj (𝕜 := ℝ) ki.1).continuous.comp (this.clm_apply continuous_const)

omit [DecidableEq ι] in
lemma ln_Lp_pow {H : Type*} [NormedAddCommGroup H] {μ : Measure (EuclideanSpace ℝ ι)} {q : ℝ} (hq0 : 0 < q)
    {G : EuclideanSpace ℝ ι → H} (hG : Continuous G) : eLpNorm G (ENNReal.ofReal q) μ ^ q = ∫⁻ x, ‖G x‖ₑ ^ q ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top hG.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]

/-- **Lemma 2, one step.** -/
theorem ln_pisier {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hF : ContDiff ℝ 1 F)
    (hi : Integrable F (stdGaussian (EuclideanSpace ℝ ι))) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun x => F x - ∫ y, F y ∂(stdGaussian (EuclideanSpace ℝ ι))) (ENNReal.ofReal q) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ln_c q * eLpNorm (ln_gr F) (ENNReal.ofReal q) (stdGaussian (EuclideanSpace ℝ ι)) := by
  set μ := stdGaussian (EuclideanSpace ℝ ι) with hμ
  have hq0 : 0 < q := by linarith
  have hqn : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le


  refine (ENNReal.rpow_le_rpow_iff hq0).1 ?_
  rw [ln_Lp_pow (G := fun x => F x - ∫ y, F y ∂μ) hq0 (hF.continuous.sub continuous_const), ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ln_Lp_pow hq0 (ln_gr_cont hF)]
  refine (ln_symm hF.continuous hi (by linarith)).trans ((ln_pisier_diff (by simp [hμ]) hF (by linarith)).trans ?_)
  rw [ln_c, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, mul_assoc]
  refine mul_le_mul_right ?_ _
  have hd := hF.continuous_fderiv (by norm_num)
  have hc : Continuous fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => fderiv ℝ F z.1 z.2 :=
    (hd.comp continuous_fst).clm_apply continuous_snd
  rw [lintegral_prod _ (hc.eNorm.measurable.pow_const q).aemeasurable,
    ← lintegral_const_mul _ ((ln_gr_cont hF).eNorm.measurable.pow_const q)]
  refine lintegral_mono fun x => ?_
  have h1 := ln_vec_moment (fderiv ℝ F x) hq
  rw [ln_gr_norm] at h1
  have h2 := ENNReal.rpow_le_rpow h1 hq0.le
  rw [ln_Lp_pow hq0 (fderiv ℝ F x).continuous, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ofReal_norm, mul_comm] at h2
  exact h2
end Rg
