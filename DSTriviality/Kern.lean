module

public import DSTriviality.Torus
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The free kernel, averaged over unit cubes

`(2π)⁻⁴ ∫ |q|⁻² ∏ |∫₀¹ e^{i q_j x} dx|² e^{i q·k} dq = ∬ 1/(4π² |x - y + k|²) dx dy` over pairs of points of the unit cube (`kern_eq`), by the
representation of `|q|⁻²` as an integral of Gaussian functions.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal

namespace DSTriviality.Flat

/-- Lebesgue measure on `(0, 1]`. -/
noncomputable abbrev u01 : Measure ℝ := volume.restrict (Set.Ioc 0 1)

/-- `∫₀¹ e^{i t x} dx`. -/
noncomputable def Fe (t : ℝ) : ℂ := ∫ x, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) ∂u01

lemma Fe_eq {t : ℝ} (h : t ≠ 0) : Fe t = (Complex.exp ((t : ℂ) * Complex.I) - 1) / (t * Complex.I) := by
  have nz : (t : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
  unfold Fe
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have e : ∀ x : ℝ, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I * x) := fun x => by congr 1; push_cast; ring
  simp only [e]
  rw [integral_exp_mul_complex nz]
  simp

lemma Fe_cont : Continuous Fe := by
  unfold Fe
  refine continuous_of_dominated (bound := fun _ => 1) (fun t => ?_) (fun t => ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le) (integrable_const _) (ae_of_all _ fun x => ?_)
  · exact (by fun_prop : Continuous _).aestronglyMeasurable
  · fun_prop

lemma Fe_le (t : ℝ) : ‖Fe t‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)).trans ?_
  simp

/-- The bound for one coordinate. -/
noncomputable def ub (t : ℝ) : ℝ := 20 * (1 + t ^ 2)⁻¹

lemma ub_nonneg (t : ℝ) : 0 ≤ ub t := by unfold ub; positivity

lemma ub_int : Integrable ub := integrable_inv_one_add_sq.const_mul 20

lemma Fe_ub (t : ℝ) : ‖Fe t‖ ^ 2 ≤ ub t := by
  unfold ub
  have a := pow_le_one₀ (n := 2) (norm_nonneg _) (Fe_le t)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases h : t = 0
  · subst h; linarith
  have b : ‖Fe t‖ ^ 2 * t ^ 2 ≤ 4 := by
    rw [← sq_abs t, ← mul_pow]
    have : ‖Fe t‖ * |t| ≤ 2 := by
      rw [Fe_eq h, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, div_mul_cancel₀ _ (abs_ne_zero.2 h)]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
    calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = 4 := by norm_num
  linarith

/-- The bound for one coordinate with a singularity at zero. -/
noncomputable def wb (t : ℝ) : ℝ := ub t * |t| ^ (-(1 / 2) : ℝ)

lemma wb_nonneg (t : ℝ) : 0 ≤ wb t := mul_nonneg (ub_nonneg t) (by positivity)

lemma wb_int : Integrable wb := by
  have m : AEStronglyMeasurable wb := by unfold wb ub; exact (by fun_prop : Measurable fun t : ℝ => 20 * (1 + t ^ 2)⁻¹ * |t| ^ (-(1 / 2) : ℝ)).aestronglyMeasurable
  have p : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2) : ℝ)) (Set.Icc (-1) 1) := by
    have a : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2) : ℝ)) (Set.Ioc 0 1) := by
      have := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2)) (by norm_num))
      exact this.congr_fun (fun t ht => by simp only; rw [abs_of_pos ht.1]) measurableSet_Ioc
    have b : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2) : ℝ)) (Set.Ico (-1) 0) := by
      have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun t : ℝ => |t| ^ (-(1 / 2) : ℝ)) (s := Set.Ioc 0 1) |>.2 a
      refine (this.congr_fun (fun t _ => by simp) ?_).mono_set fun t ht => ?_
      · exact measurableSet_Ioc.preimage measurable_neg
      · simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> linarith [ht.1, ht.2]
    refine ((b.union a).union (integrableOn_singleton (x := (0 : ℝ)) (by simp) (by simp))).mono_set fun t ht => ?_
    rcases lt_trichotomy t 0 with h | h | h
    · exact Or.inl (Or.inl ⟨ht.1, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨h, ht.2⟩)
  have I : Integrable fun t : ℝ => (Set.Icc (-1 : ℝ) 1).indicator (fun t => 20 * |t| ^ (-(1 / 2) : ℝ)) t + ub t :=
    ((integrable_indicator_iff measurableSet_Icc).2 (p.const_mul 20)).add ub_int
  refine I.mono' m (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (wb_nonneg t)]
  have k : 0 ≤ |t| ^ (-(1 / 2) : ℝ) := by positivity
  by_cases h : t ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem h]
    have : ub t ≤ 20 := by
      unfold ub
      have := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t] : 1 ≤ 1 + t ^ 2)
      linarith
    have := mul_le_mul_of_nonneg_right this k
    unfold wb; linarith [ub_nonneg t]
  · rw [Set.indicator_of_notMem h, zero_add]
    have t1 : 1 ≤ |t| := by
      by_contra k; exact h (abs_le.1 (not_le.1 k).le)
    exact mul_le_of_le_one_right (ub_nonneg t) (Real.rpow_le_one_of_one_le_of_nonpos t1 (by norm_num))

/-- The bound in four variables. -/
noncomputable def pb (q : Fin 4 → ℝ) : ℝ := ∏ j, ub (q j) + ∏ j, wb (q j)

lemma pb_int : Integrable pb := (Integrable.fintype_prod (fun _ => ub_int)).add (Integrable.fintype_prod (fun _ => wb_int))

lemma pb_nonneg (q : Fin 4 → ℝ) : 0 ≤ pb q := add_nonneg (prod_nonneg fun _ _ => ub_nonneg _) (prod_nonneg fun _ _ => wb_nonneg _)

/-- `b⁻² ≤ ∏ |q_j|^{-1/2}` when `|q_j| ≤ b`. -/
lemma inv_sq_le {q : Fin 4 → ℝ} (h : ∀ j, q j ≠ 0) {b : ℝ} (hb : ∀ j, |q j| ≤ b) : 1 / b ^ 2 ≤ ∏ j, |q j| ^ (-(1 / 2) : ℝ) := by
  have b0 : 0 < b := (abs_pos.2 (h 0)).trans_le (hb 0)
  calc 1 / b ^ 2 = ∏ _j : Fin 4, b ^ (-(1 / 2) : ℝ) := by
        have : (b ^ (-(1 / 2) : ℝ)) ^ 4 = b ^ (-2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul b0.le]; norm_num
        rw [prod_const, card_univ, Fintype.card_fin, this, Real.rpow_neg b0.le, Real.rpow_two, one_div]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => Real.rpow_le_rpow_of_nonpos (abs_pos.2 (h j)) (hb j) (by norm_num)

lemma ae_ne : ∀ᵐ q : Fin 4 → ℝ, ∀ j, q j ≠ 0 := ae_all_iff.2 fun j => by
  rw [ae_iff]; simp only [not_not]; exact Measure.pi_hyperplane _ j 0

/-- The domination used in all limits. -/
lemma dom_le {q : Fin 4 → ℝ} (h : ∀ j, q j ≠ 0) {b : ℝ} (hb : ∀ j, |q j| ≤ b) {F : Fin 4 → ℝ} (F0 : ∀ j, 0 ≤ F j) (F1 : ∀ j, F j ≤ ub (q j)) :
    (1 + 1 / b ^ 2) * ∏ j, F j ≤ pb q := by
  have a : ∏ j, F j ≤ ∏ j, ub (q j) := Finset.prod_le_prod₀ (fun j _ => F0 j) fun j _ => F1 j
  unfold pb wb
  rw [prod_mul_distrib, add_mul, one_mul, mul_comm (1 / b ^ 2)]
  exact add_le_add a (mul_le_mul a (inv_sq_le h hb) (by positivity) (prod_nonneg fun _ _ => ub_nonneg _))

/-- The heat kernel in one variable. -/
noncomputable def hk (t u : ℝ) : ℝ := (√(4 * Real.pi * t))⁻¹ * Real.exp (-u ^ 2 / (4 * t))

lemma hk_nonneg (t u : ℝ) : 0 ≤ hk t u := by unfold hk; positivity

lemma hk_cont (t : ℝ) : Continuous (hk t) := by unfold hk; fun_prop

lemma hk_le (t : ℝ) (ht : 0 < t) (u : ℝ) : hk t u ≤ (√(4 * Real.pi * t))⁻¹ := by
  unfold hk
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  rw [neg_div]; exact neg_nonpos.2 (by positivity)

lemma gauss_four {t : ℝ} (ht : 0 < t) (u : ℝ) : ∫ q : ℝ, Complex.exp (((q * u : ℝ) : ℂ) * Complex.I) * Complex.exp (((-t * q ^ 2 : ℝ) : ℂ)) = ((2 * Real.pi * hk t u : ℝ) : ℂ) := by
  have pi0 := Real.pi_pos
  have k := fourierIntegral_gaussian (b := (t : ℂ)) (by simpa using ht) (u : ℂ)
  have e : ∀ q : ℝ, Complex.exp (((q * u : ℝ) : ℂ) * Complex.I) * Complex.exp (((-t * q ^ 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * u * q) * Complex.exp (-(t : ℂ) * q ^ 2) := fun q => by
    congr 2 <;> push_cast <;> ring
  simp only [e]
  rw [k]
  have a : ((Real.pi : ℂ) / t) ^ (1 / 2 : ℂ) = ((√(Real.pi / t) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  have b : √(Real.pi / t) = 2 * Real.pi * (√(4 * Real.pi * t))⁻¹ := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have h1 : √(4 * Real.pi * t) * √(4 * Real.pi * t) = 4 * Real.pi * t := Real.mul_self_sqrt (by positivity)
    have h2 : √(4 * Real.pi * t) ≠ 0 := by positivity
    generalize √(4 * Real.pi * t) = s at h1 h2
    have : 2 * Real.pi * s⁻¹ * (2 * Real.pi * s⁻¹) = 4 * Real.pi ^ 2 / (s * s) := by field_simp; norm_num
    rw [this, h1]; field_simp
  rw [a, b]
  unfold hk
  push_cast; ring

/-- The average of the heat kernel over the unit square. -/
noncomputable def hA (t κ : ℝ) : ℝ := ∫ z, hk t (z.1 - z.2 + κ) ∂(u01.prod u01)

lemma Fe_sq (q : ℝ) : ((‖Fe q‖ ^ 2 : ℝ) : ℂ) = ∫ z, Complex.exp (((q * (z.1 - z.2) : ℝ) : ℂ) * Complex.I) ∂(u01.prod u01) := by
  have a : ((‖Fe q‖ ^ 2 : ℝ) : ℂ) = Fe q * (starRingEnd ℂ) (Fe q) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have b : (starRingEnd ℂ) (Fe q) = ∫ x, Complex.exp (((-(q * x) : ℝ) : ℂ) * Complex.I) ∂u01 := by
    unfold Fe
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  rw [a, b, Fe, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [← Complex.exp_add]
  congr 1; push_cast; ring

lemma one_dim {t : ℝ} (ht : 0 < t) (κ : ℝ) :
    ∫ q : ℝ, ((‖Fe q‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((q * κ : ℝ) : ℂ) * Complex.I) * Complex.exp (((-t * q ^ 2 : ℝ) : ℂ)) = ((2 * Real.pi * hA t κ : ℝ) : ℂ) := by
  have e : ∀ q : ℝ, ((‖Fe q‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((q * κ : ℝ) : ℂ) * Complex.I) * Complex.exp (((-t * q ^ 2 : ℝ) : ℂ))
      = ∫ z, Complex.exp (((q * (z.1 - z.2 + κ) : ℝ) : ℂ) * Complex.I) * Complex.exp (((-t * q ^ 2 : ℝ) : ℂ)) ∂(u01.prod u01) := fun q => by
    rw [Fe_sq, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [← Complex.exp_add]
    congr 2; push_cast; ring
  simp only [e]
  rw [integral_integral_swap]
  · simp only [gauss_four ht]
    rw [hA, ← integral_const_mul, ← integral_complex_ofReal]
  · have g : Integrable fun q : ℝ => Real.exp (-t * q ^ 2) := integrable_exp_neg_mul_sq ht
    have g2 : Integrable (fun z : ℝ × (ℝ × ℝ) => Real.exp (-t * z.1 ^ 2) * (1 : ℝ)) (volume.prod (u01.prod u01)) := g.mul_prod (integrable_const 1)
    refine g2.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (by unfold Function.uncurry; fun_prop : Continuous _).aestronglyMeasurable
    · simp only [Function.uncurry]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one, Complex.norm_exp, Complex.ofReal_re]


/-- The free kernel in momentum space, averaged over unit cubes. -/
noncomputable def IK (k : Fin 4 → ℝ) : ℝ := ((2 * Real.pi) ^ 4)⁻¹ * ∫ q : Fin 4 → ℝ, 1 / (∑ j, q j ^ 2) * (∏ j, ‖Fe (q j)‖ ^ 2) * Real.cos (∑ j, q j * k j)

lemma exp_Ioi {s : ℝ} (hs : 0 < s) : IntegrableOn (fun t : ℝ => Real.exp (-t * s)) (Set.Ioi 0) ∧ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t * s) = 1 / s := by
  have e : ∀ t : ℝ, Real.exp (-t * s) = Real.exp (-s * t) := fun t => by congr 1; ring
  simp only [e]
  refine ⟨integrableOn_exp_mul_Ioi (by linarith) 0, ?_⟩
  rw [integral_exp_mul_Ioi (by linarith) 0]; simp [neg_div_neg_eq]

lemma sq_pos' {q : Fin 4 → ℝ} (h : ∀ j, q j ≠ 0) : 0 < ∑ j, q j ^ 2 := sum_pos (fun j _ => by have := h j; positivity) univ_nonempty

lemma inv_int : Integrable fun q : Fin 4 → ℝ => 1 / (∑ j, q j ^ 2) * ∏ j, ‖Fe (q j)‖ ^ 2 := by
  have m : Measurable fun q : Fin 4 → ℝ => 1 / (∑ j, q j ^ 2) * ∏ j, ‖Fe (q j)‖ ^ 2 := by
    have := Fe_cont.measurable
    fun_prop
  refine pb_int.mono' m.aestronglyMeasurable ?_
  filter_upwards [ae_ne] with q hq
  have s := sq_pos' hq
  have P : 0 ≤ ∏ j, ‖Fe (q j)‖ ^ 2 := prod_nonneg fun _ _ => by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine le_trans ?_ (dom_le hq (b := √(∑ j, q j ^ 2)) (fun j => ?_) (fun j => by positivity) fun j => Fe_ub (q j))
  · rw [Real.sq_sqrt s.le]; exact mul_le_mul_of_nonneg_right (by linarith) P
  · exact Real.abs_le_sqrt (single_le_sum (f := fun j => q j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))

/-- The integrand with the Gaussian factor. -/
noncomputable def GF (k : Fin 4 → ℝ) (t : ℝ) (q : Fin 4 → ℝ) : ℂ :=
  ∏ j, (((‖Fe (q j)‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((q j * k j : ℝ) : ℂ) * Complex.I) * Complex.exp (((-t * q j ^ 2 : ℝ) : ℂ)))

lemma GF_eq (k : Fin 4 → ℝ) (t : ℝ) (q : Fin 4 → ℝ) :
    GF k t q = ((∏ j, ‖Fe (q j)‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((∑ j, q j * k j : ℝ) : ℂ) * Complex.I) * ((Real.exp (-t * ∑ j, q j ^ 2) : ℝ) : ℂ) := by
  unfold GF
  rw [prod_mul_distrib, prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum, Complex.ofReal_exp]
  congr 2
  · push_cast; ring
  · rw [Complex.ofReal_sum, sum_mul]
  · rw [mul_sum]; push_cast; rfl

lemma GF_int (k : Fin 4 → ℝ) : Integrable (Function.uncurry (GF k)) ((volume.restrict (Set.Ioi 0)).prod volume) := by
  have m : AEStronglyMeasurable (Function.uncurry (GF k)) ((volume.restrict (Set.Ioi 0)).prod volume) := by
    have := Fe_cont
    exact (by unfold Function.uncurry GF; fun_prop : Continuous (Function.uncurry (GF k))).aestronglyMeasurable
  have nn : ∀ t q, ‖GF k t q‖ = (∏ j, ‖Fe (q j)‖ ^ 2) * Real.exp (-t * ∑ j, q j ^ 2) := fun t q => by
    rw [GF_eq, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (prod_nonneg fun _ _ => by positivity), Real.abs_exp]
  refine (integrable_prod_iff' m).2 ⟨?_, ?_⟩
  · filter_upwards [ae_ne] with q hq
    have a := (exp_Ioi (sq_pos' hq)).1.const_mul (∏ j, ‖Fe (q j)‖ ^ 2)
    refine a.mono' ?_ (ae_of_all _ fun t => ?_)
    · have : Continuous fun t => GF k t q := by unfold GF; fun_prop
      exact this.aestronglyMeasurable
    · exact (nn t q).le
  · refine inv_int.congr ?_
    filter_upwards [ae_ne] with q hq
    simp only [Function.uncurry_apply_pair, nn]
    rw [integral_const_mul, (exp_Ioi (sq_pos' hq)).2, mul_comm]

lemma hA_nonneg (t κ : ℝ) : 0 ≤ hA t κ := integral_nonneg fun _ => hk_nonneg _ _

/-- `IK` as an integral of heat kernels. -/
lemma IK_heat (k : Fin 4 → ℝ) : IK k = ∫ t in Set.Ioi (0 : ℝ), ∏ j, hA t (k j) := by
  have sw := integral_integral_swap (GF_int k)
  have L : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ q, GF k t q = (((2 * Real.pi) ^ 4 * ∏ j, hA t (k j) : ℝ) : ℂ) := fun t ht => by
    unfold GF
    rw [integral_fintype_prod_volume_eq_prod fun j (x : ℝ) => ((‖Fe x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((x * k j : ℝ) : ℂ) * Complex.I) * Complex.exp (((-t * x ^ 2 : ℝ) : ℂ))]
    simp only [one_dim ht]
    rw [← Complex.ofReal_prod, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [setIntegral_congr_fun measurableSet_Ioi L, integral_complex_ofReal, integral_const_mul] at sw
  have R : ∫ q, ∫ t in Set.Ioi (0 : ℝ), GF k t q = ∫ q : Fin 4 → ℝ, ((1 / (∑ j, q j ^ 2) * (∏ j, ‖Fe (q j)‖ ^ 2) : ℝ) : ℂ) * Complex.exp (((∑ j, q j * k j : ℝ) : ℂ) * Complex.I) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne] with q hq
    simp only [GF_eq]
    rw [integral_const_mul, integral_complex_ofReal, (exp_Ioi (sq_pos' hq)).2]
    push_cast; ring
  rw [R] at sw
  have I : Integrable fun q : Fin 4 → ℝ => ((1 / (∑ j, q j ^ 2) * (∏ j, ‖Fe (q j)‖ ^ 2) : ℝ) : ℂ) * Complex.exp (((∑ j, q j * k j : ℝ) : ℂ) * Complex.I) := by
    refine inv_int.norm.mono' ?_ (ae_of_all _ fun q => ?_)
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable inv_int.1).mul (by fun_prop : Continuous _).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  have re := congrArg Complex.re sw
  have r2 := integral_re I
  have c : ∀ q : Fin 4 → ℝ, RCLike.re (((1 / (∑ j, q j ^ 2) * (∏ j, ‖Fe (q j)‖ ^ 2) : ℝ) : ℂ) * Complex.exp (((∑ j, q j * k j : ℝ) : ℂ) * Complex.I))
      = 1 / (∑ j, q j ^ 2) * (∏ j, ‖Fe (q j)‖ ^ 2) * Real.cos (∑ j, q j * k j) := fun q => by
    change Complex.re _ = _
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp only [c] at r2
  rw [Complex.ofReal_re] at re
  have p4 : (2 * Real.pi) ^ 4 ≠ 0 := by have := Real.pi_pos; positivity
  unfold IK
  rw [r2]
  change _ * Complex.re _ = _
  rw [← re, inv_mul_cancel_left₀ p4]

lemma hA_int (k : Fin 4 → ℝ) : IntegrableOn (fun t => ∏ j, hA t (k j)) (Set.Ioi (0 : ℝ)) := by
  have L : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ q, GF k t q = (((2 * Real.pi) ^ 4 * ∏ j, hA t (k j) : ℝ) : ℂ) := fun t ht => by
    unfold GF
    rw [integral_fintype_prod_volume_eq_prod fun j (x : ℝ) => ((‖Fe x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((x * k j : ℝ) : ℂ) * Complex.I) * Complex.exp (((-t * x ^ 2 : ℝ) : ℂ))]
    simp only [one_dim ht]
    rw [← Complex.ofReal_prod, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have a : IntegrableOn (fun t => ∫ q, GF k t q) (Set.Ioi (0 : ℝ)) := (GF_int k).integral_prod_left
  have b := ((integrableOn_congr_fun L measurableSet_Ioi).1 a).re.const_mul ((2 * Real.pi) ^ 4)⁻¹
  have p4 : (2 * Real.pi) ^ 4 ≠ 0 := by have := Real.pi_pos; positivity
  refine b.congr (ae_of_all _ fun t => ?_)
  exact (congrArg (((2 * Real.pi) ^ 4)⁻¹ * ·) (Complex.ofReal_re _)).trans (inv_mul_cancel_left₀ p4 _)

/-- The unit cube. -/
noncomputable abbrev U4 : Measure (Fin 4 → ℝ) := Measure.pi fun _ => u01

lemma heat_time {s : ℝ} (hs : 0 < s) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (((√(4 * Real.pi * t))⁻¹) ^ 4 * Real.exp (-s / (4 * t))) = ENNReal.ofReal (1 / (4 * Real.pi ^ 2 * s)) := by
  have pi0 := Real.pi_pos
  set g : ℝ → ℝ := fun t => if t ≤ 0 then 0 else 1 / (4 * Real.pi ^ 2 * s) * Real.exp (-s / (4 * t)) with hg
  have lim0 : Tendsto (fun t : ℝ => -s / (4 * t)) (𝓝[>] 0) atBot := by
    have : Tendsto (fun t : ℝ => -(s / 4) * t⁻¹) (𝓝[>] 0) atBot := tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by linarith)
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : t ≠ 0 := (Set.mem_Ioi.1 ht).ne'
    field_simp
  have limI : Tendsto (fun t : ℝ => -s / (4 * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => -(s / 4) * t⁻¹) atTop (𝓝 (-(s / 4) * 0)) := tendsto_inv_atTop_zero.const_mul _
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    field_simp
  have cont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [← Set.Ioi_union_left, continuousWithinAt_union]
    refine ⟨?_, continuousWithinAt_singleton⟩
    have g0 : g 0 = 0 := by simp [hg]
    unfold ContinuousWithinAt
    rw [g0]
    have := (Real.tendsto_exp_atBot.comp lim0).const_mul (1 / (4 * Real.pi ^ 2 * s))
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [hg, not_le.2 (Set.mem_Ioi.1 ht)]
  have der : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (((√(4 * Real.pi * t))⁻¹) ^ 4 * Real.exp (-s / (4 * t))) t := fun t ht => by
    have t0 : 0 < t := ht
    have d1 : HasDerivAt (fun t : ℝ => -s / (4 * t)) (s / (4 * t ^ 2)) t := by
      have := ((hasDerivAt_inv t0.ne').const_mul (-(s / 4)))
      refine (this.congr_deriv (by field_simp)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds t0.ne'] with x hx
      field_simp
    have d2 := d1.exp.const_mul (1 / (4 * Real.pi ^ 2 * s))
    refine (d2.congr_deriv ?_).congr_of_eventuallyEq ?_
    · have : (√(4 * Real.pi * t))⁻¹ ^ 4 = 1 / (16 * Real.pi ^ 2 * t ^ 2) := by
        rw [inv_pow, show √(4 * Real.pi * t) ^ 4 = (√(4 * Real.pi * t) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]
        field_simp; norm_num
      rw [this]; field_simp; norm_num
    · filter_upwards [eventually_gt_nhds t0] with x hx
      simp [hg, not_le.2 hx]
  have top : Tendsto g atTop (𝓝 (1 / (4 * Real.pi ^ 2 * s))) := by
    have := ((Real.continuous_exp.tendsto 0).comp limI).const_mul (1 / (4 * Real.pi ^ 2 * s))
    rw [Real.exp_zero, mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [hg, not_le.2 ht]
  have pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ ((√(4 * Real.pi * t))⁻¹) ^ 4 * Real.exp (-s / (4 * t)) := fun t _ => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg cont der pos top) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ pos)),
    integral_Ioi_of_hasDerivAt_of_nonneg cont der pos top]
  simp [hg]

/-- **The averaged free kernel in position space.** -/
theorem kern_eq (k : Fin 4 → ℝ) : ENNReal.ofReal (IK k) = ∫⁻ z, ENNReal.ofReal (1 / (4 * Real.pi ^ 2 * ∑ j, (z.1 j - z.2 j + k j) ^ 2)) ∂(U4.prod U4) := by
  have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin 4) (fun _ => u01) (fun _ => u01)
  have hi : ∀ t : ℝ, 0 < t → ∀ κ, Integrable (fun z : ℝ × ℝ => hk t (z.1 - z.2 + κ)) (u01.prod u01) := fun t ht κ =>
    Integrable.of_bound (((hk_cont t).comp (by fun_prop)).aestronglyMeasurable) _ (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hk_nonneg _ _)]; exact hk_le t ht _)
  have one : ∀ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (∏ j, hA t (k j)) = ∫⁻ z, ENNReal.ofReal (∏ j, hk t (z.1 j - z.2 j + k j)) ∂(U4.prod U4) := fun t ht => by
    unfold hA
    rw [← integral_fintype_prod_eq_prod (fun j (z : ℝ × ℝ) => hk t (z.1 - z.2 + k j)), ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (f := fun j (z : ℝ × ℝ) => hk t (z.1 - z.2 + k j)) fun j => hi t ht (k j)) (ae_of_all _ fun z => prod_nonneg fun _ _ => hk_nonneg _ _),
      ← mp.lintegral_comp (f := fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => ENNReal.ofReal (∏ j, hk t (z.1 j - z.2 j + k j)))]
    · rfl
    · have := hk_cont t
      exact (by fun_prop : Measurable fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => ENNReal.ofReal (∏ j, hk t (z.1 j - z.2 j + k j)))
  have mj : Measurable (Function.uncurry fun (t : ℝ) (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) => ENNReal.ofReal (∏ j, hk t (z.1 j - z.2 j + k j))) := by
    unfold Function.uncurry hk; fun_prop
  rw [IK_heat, ofReal_integral_eq_lintegral_ofReal (hA_int k) (ae_of_all _ fun t => prod_nonneg fun _ _ => hA_nonneg _ _), setLIntegral_congr_fun measurableSet_Ioi one,
    lintegral_lintegral_swap mj.aemeasurable]
  refine lintegral_congr_ae ?_
  have ae : ∀ᵐ z ∂(U4.prod U4), z.1 0 - z.2 0 + k 0 ≠ 0 := by
    rw [ae_iff, Measure.measure_prod_null]
    · refine ae_of_all _ fun x => ?_
      have : (Prod.mk x ⁻¹' {z : (Fin 4 → ℝ) × (Fin 4 → ℝ) | ¬(z.1 0 - z.2 0 + k 0 ≠ 0)}) = {y : Fin 4 → ℝ | y 0 = x 0 + k 0} := by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_not]; constructor <;> intro h <;> linarith
      change U4 (Prod.mk x ⁻¹' {z : (Fin 4 → ℝ) × (Fin 4 → ℝ) | ¬(z.1 0 - z.2 0 + k 0 ≠ 0)}) = 0
      rw [this]; exact Measure.pi_hyperplane _ 0 _
    · simp only [not_not]; exact measurableSet_eq_fun (by fun_prop) measurable_const
  filter_upwards [ae] with z hz
  have s : 0 < ∑ j, (z.1 j - z.2 j + k j) ^ 2 := sum_pos' (fun _ _ => sq_nonneg _) ⟨0, mem_univ _, by positivity⟩
  rw [← heat_time s]
  refine lintegral_congr fun t => ?_
  congr 1
  unfold hk
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum, ← sum_div, sum_neg_distrib]

lemma IK_nonneg (k : Fin 4 → ℝ) : 0 ≤ IK k := by
  rw [IK_heat]; exact integral_nonneg fun t => prod_nonneg fun _ _ => hA_nonneg _ _

end DSTriviality.Flat
