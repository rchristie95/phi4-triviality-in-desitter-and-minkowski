import RealTime.KmsPlanck
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Fourier transform of the two-point function along a geodesic

`planck_transform`: for `0 < ε < 2π` and every real `E`, `∫ e^{-iEs} wGeo(s - iε) ds = e^{εE} planck E`.  The proof computes the inverse transform of the Planck spectrum with
`half_series` and `int_sum` and uses Fourier inversion.
-/

open Set Filter Topology Complex MeasureTheory
open scoped FourierTransform

namespace RealTime.Kms

/-- The integrand of `half_series` is integrable. -/
lemma half_int {c : ℂ} (hc : 0 < c.re) : IntegrableOn (fun t : ℝ => (t : ℂ) * cexp (-c * t) / (1 - Real.exp (-(2 * Real.pi * t)))) (Ioi 0) := by
  have pi0 := Real.pi_pos
  refine ((lin_exp_int hc)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
  have ht : 0 < t := ht
  have y0 : 0 < 2 * Real.pi * t := by positivity
  have b : 2 * Real.pi * t ≤ (1 + 2 * Real.pi * t) * (1 - Real.exp (-(2 * Real.pi * t))) := by
    have h1 := Real.add_one_le_exp (2 * Real.pi * t)
    have h2 : Real.exp (2 * Real.pi * t) * Real.exp (-(2 * Real.pi * t)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(2 * Real.pi * t))]
  have d0 : 0 < 1 - Real.exp (-(2 * Real.pi * t)) := by
    have : Real.exp (-(2 * Real.pi * t)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have n : ‖(1 - Real.exp (-(2 * Real.pi * t)) : ℂ)‖ = 1 - Real.exp (-(2 * Real.pi * t)) := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg d0.le]
  rw [norm_div, norm_mul, exp_norm_c, norm_real, Real.norm_of_nonneg ht.le, n, div_le_iff₀ d0, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have pi1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have : 2 * Real.pi * t ≤ 2 * Real.pi * ((1 + t) * (1 - Real.exp (-(2 * Real.pi * t)))) := b.trans (by nlinarith)
  exact le_of_mul_le_mul_left this (by positivity)

/-- **The inverse transform of the Planck spectrum.** -/
theorem bose_int {z : ℂ} (h1 : -(2 * Real.pi) < z.im) (h2 : z.im < 0) : Integrable (fun E : ℝ => cexp (I * E * z) * planck E) ∧
    (z.re ≠ 0 → ∫ E : ℝ, cexp (I * E * z) * planck E = 2 * Real.pi * wGeo z) := by
  have pi0 := Real.pi_pos
  have pic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast pi0.ne'
  set c : ℂ := I * z with hc
  set c' : ℂ := 2 * Real.pi - I * z with hc'
  have r : 0 < c.re := by simp [hc]; exact h2
  have r' : 0 < c'.re := by simp [hc']; linarith
  have eP : ∀ t ∈ Ioi (0 : ℝ), cexp (I * t * z) * planck t = (2 * Real.pi)⁻¹ * ((t : ℂ) * cexp (-c' * t) / (1 - Real.exp (-(2 * Real.pi * t)))) := fun t ht => by
    have ht : 0 < t := ht
    have d := planck_den ht.ne'
    rw [planck, ite_eq_right ht.ne']
    have e : cexp (-c' * t) = cexp (I * t * z) * (Real.exp (2 * Real.pi * t) : ℂ)⁻¹ := by
      rw [ofReal_exp, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; simp only [hc']; push_cast; ring
    have p : (Real.exp (2 * Real.pi * t) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have d' : (Real.exp (2 * Real.pi * t) : ℂ) - 1 ≠ 0 := by exact_mod_cast d
    rw [e, Real.exp_neg]
    push_cast at d' p ⊢
    generalize cexp (2 * Real.pi * t) = x at *
    rw [show 1 - x⁻¹ = (x - 1) / x by field_simp]
    generalize x - 1 = y at *
    field_simp
  have eN : ∀ t ∈ Ioi (0 : ℝ), cexp (I * (-t : ℝ) * z) * planck (-t) = (2 * Real.pi)⁻¹ * ((t : ℂ) * cexp (-c * t) / (1 - Real.exp (-(2 * Real.pi * t)))) := fun t ht => by
    have ht : 0 < t := ht
    have d := planck_den (neg_ne_zero.2 ht.ne')
    rw [planck, ite_eq_right (neg_ne_zero.2 ht.ne'), show 2 * Real.pi * -t = -(2 * Real.pi * t) by ring]
    rw [show 2 * Real.pi * -t = -(2 * Real.pi * t) by ring] at d
    have e : cexp (-c * t) = cexp (I * (-t : ℝ) * z) := by congr 1; simp only [hc]; push_cast; ring
    have d' : (Real.exp (-(2 * Real.pi * t)) : ℂ) - 1 ≠ 0 := by exact_mod_cast d
    rw [e]
    push_cast at d' ⊢
    generalize cexp (-(2 * Real.pi * t)) = x at *
    rw [show 1 - x = -(x - 1) by ring]
    generalize x - 1 = y at *
    field_simp
  have iP : IntegrableOn (fun E : ℝ => cexp (I * E * z) * planck E) (Ioi 0) := IntegrableOn.congr_fun (Integrable.const_mul (half_int r') _) (fun t ht => (eP t ht).symm) measurableSet_Ioi
  have iN : IntegrableOn (fun E : ℝ => cexp (I * (-E : ℝ) * z) * planck (-E)) (Ioi 0) := IntegrableOn.congr_fun (Integrable.const_mul (half_int r) _) (fun t ht => (eN t ht).symm) measurableSet_Ioi
  have iN' : IntegrableOn (fun E : ℝ => cexp (I * E * z) * planck E) (Iic 0) := by
    have := ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 iN).comp_neg
    simpa using this
  have iA : Integrable (fun E : ℝ => cexp (I * E * z) * planck E) := by
    have := iN'.union iP
    rwa [Iic_union_Ioi, integrableOn_univ] at this
  refine ⟨iA, fun hz => ?_⟩
  have s1 := half_series r
  have s2 := half_series r'
  set A := ∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-c * t) / (1 - Real.exp (-(2 * Real.pi * t))) with hA
  set B := ∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-c' * t) / (1 - Real.exp (-(2 * Real.pi * t))) with hB
  have tot : ∫ E : ℝ, cexp (I * E * z) * planck E = (2 * Real.pi)⁻¹ * (A + B) := by
    rw [← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) iA, compl_Iic, setIntegral_congr_fun measurableSet_Ioi eP, integral_const_mul, mul_add]
    congr 1
    rw [hA, ← integral_const_mul, ← setIntegral_congr_fun measurableSet_Ioi eN]
    have := integral_comp_neg_Ioi 0 fun E : ℝ => cexp (I * E * z) * planck E
    rw [neg_zero] at this
    exact this.symm
  have hs : HasSum (fun n : ℤ => 1 / (c + 2 * Real.pi * n) ^ 2) (A + B) := by
    refine HasSum.of_nat_of_neg_add_one (by simpa using s1) ?_
    refine s2.congr_fun fun n => ?_
    simp only [hc']; push_cast; congr 1; ring
  have k := int_sum hz
  have q : ∀ n : ℤ, 1 / (I * z / (2 * Real.pi) + n) ^ 2 = (2 * Real.pi) ^ 2 * (1 / (c + 2 * Real.pi * n) ^ 2) := fun n => by
    rw [show I * z / (2 * Real.pi) + n = (c + 2 * Real.pi * n) / (2 * Real.pi) by simp only [hc]; field_simp, div_pow, one_div_div, div_eq_mul_one_div]
  simp only [q] at k
  rw [tsum_mul_left, hs.tsum_eq] at k
  rw [tot, wGeo]
  have pp : ((2 * Real.pi : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero pic)
  rw [eq_div_of_mul_eq pp ((mul_comm _ _).trans k)]
  by_cases s0 : Complex.sinh (z / 2) = 0
  · simp [s0]
  · push_cast; field_simp; ring

/-! ### Decay -/

lemma sinh_norm (z : ℂ) : ‖Complex.sinh (z / 2) ^ 2‖ = (Real.cosh z.re - Real.cos z.im) / 2 := by
  have h : ‖Complex.sinh (z / 2)‖ ^ 2 = Real.sinh (z.re / 2) ^ 2 + Real.sin (z.im / 2) ^ 2 := by
    have e : Complex.sinh (z / 2) = (Real.sinh (z.re / 2) * Real.cos (z.im / 2) : ℝ) + (Real.cosh (z.re / 2) * Real.sin (z.im / 2) : ℝ) * I := by
      conv_lhs => rw [← re_add_im z, add_div, mul_div_right_comm, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
      push_cast; ring
    rw [e, ← normSq_eq_norm_sq, normSq_add_mul_I]
    have a := Real.cosh_sq (z.re / 2)
    have b := Real.sin_sq_add_cos_sq (z.im / 2)
    linear_combination (Real.sin (z.im / 2)) ^ 2 * a + (Real.sinh (z.re / 2)) ^ 2 * b
  rw [norm_pow, h]
  have a := Real.cosh_two_mul (z.re / 2)
  have b := Real.cos_two_mul (z.im / 2)
  have c := Real.cosh_sq (z.re / 2)
  have d := Real.sin_sq_add_cos_sq (z.im / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at a b
  rw [a, b]; linarith

lemma cosh_low (s : ℝ) : (1 + s ^ 2) / 4 ≤ Real.cosh s := by
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg s)
  rw [← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_pos (-|s|)
  nlinarith [abs_nonneg s, sq_abs s]

lemma wGeo_line {ε : ℝ} (h1 : 0 < ε) (h2 : ε < 2 * Real.pi) : Continuous (fun s : ℝ => wGeo (s - I * ε)) ∧ Integrable (fun s : ℝ => wGeo (s - I * ε)) ∧
    ∃ C : ℝ, ∀ s : ℝ, ‖wGeo (s - I * ε)‖ ≤ C * (1 + s ^ 2)⁻¹ := by
  have pi0 := Real.pi_pos
  have re : ∀ s : ℝ, ((s : ℂ) - I * ε).re = s := fun s => by simp
  have im : ∀ s : ℝ, ((s : ℂ) - I * ε).im = -ε := fun s => by simp
  have c1 : Real.cos ε < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one ε) fun k => ?_
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h2).1 k
    exact h1.ne' this
  set δ := min 1 (1 - Real.cos ε) with hδ
  have d0 : 0 < δ := lt_min one_pos (by linarith)
  have low : ∀ s : ℝ, δ * ((1 + s ^ 2) / 4) ≤ Real.cosh s - Real.cos ε := fun s => by
    have h := cosh_low s
    have g := Real.one_le_cosh s
    rcases le_total 0 (Real.cos ε) with k | k
    · calc _ ≤ δ * Real.cosh s := mul_le_mul_of_nonneg_left h d0.le
        _ ≤ (1 - Real.cos ε) * Real.cosh s := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ ≤ _ := by nlinarith
    · calc _ ≤ δ * Real.cosh s := mul_le_mul_of_nonneg_left h d0.le
        _ ≤ 1 * Real.cosh s := mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
        _ ≤ _ := by linarith
  have n : ∀ s : ℝ, ‖wGeo (s - I * ε)‖ = 1 / (8 * Real.pi ^ 2 * (Real.cosh s - Real.cos ε)) := fun s => by
    have q : ‖(16 * (Real.pi : ℂ) ^ 2)‖ = 16 * Real.pi ^ 2 := by
      rw [show (16 * (Real.pi : ℂ) ^ 2) = ((16 * Real.pi ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg (by positivity)]
    rw [wGeo, norm_div, norm_neg, norm_one, norm_mul, sinh_norm, re, im, Real.cos_neg, q]
    congr 1; ring
  have pos : ∀ s : ℝ, 0 < Real.cosh s - Real.cos ε := fun s => lt_of_lt_of_le (by positivity) (low s)
  have c : Continuous (fun s : ℝ => wGeo (s - I * ε)) := by
    have cs : Continuous fun s : ℝ => Complex.sinh (((s : ℂ) - I * ε) / 2) := Complex.continuous_sinh.comp (by fun_prop)
    have dn : Continuous fun s : ℝ => 16 * (Real.pi : ℂ) ^ 2 * Complex.sinh (((s : ℂ) - I * ε) / 2) ^ 2 := continuous_const.mul (cs.pow 2)
    refine (continuous_const (y := (-1 : ℂ))).div dn fun s k => ?_
    have := sinh_norm ((s : ℂ) - I * ε)
    have pi1 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast pi0.ne'
    have pic : (16 * (Real.pi : ℂ) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 pi1)
    rw [(mul_eq_zero.1 k).resolve_left pic, norm_zero, re, im, Real.cos_neg] at this
    linarith [pos s]
  have b : ∀ s : ℝ, ‖wGeo (s - I * ε)‖ ≤ (2 * Real.pi ^ 2 * δ)⁻¹ * (1 + s ^ 2)⁻¹ := fun s => by
    rw [n, one_div, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    calc 2 * Real.pi ^ 2 * δ * (1 + s ^ 2) = 8 * Real.pi ^ 2 * (δ * ((1 + s ^ 2) / 4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (low s) (by positivity)
  exact ⟨c, (integrable_inv_one_add_sq.const_mul _).mono' c.aestronglyMeasurable (ae_of_all _ b), _, b⟩

/-- **The Planck spectrum.**  The Fourier transform of the two-point function along the world line of a static observer. -/
theorem planck_transform {ε : ℝ} (h1 : 0 < ε) (h2 : ε < 2 * Real.pi) (E : ℝ) : Integrable (fun s : ℝ => cexp (-(I * E * s)) * wGeo (s - I * ε)) ∧
    ∫ s : ℝ, cexp (-(I * E * s)) * wGeo (s - I * ε) = Real.exp (ε * E) * planck E := by
  have pi0 := Real.pi_pos
  have tp : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨wc, wi, -⟩ := wGeo_line h1 h2
  have en : ∀ s : ℝ, ‖cexp (-(I * E * s))‖ = 1 := fun s => by
    rw [show -(I * E * s) = ((-(E * s) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  refine ⟨wi.norm.mono' ((by fun_prop : Continuous fun s : ℝ => cexp (-(I * E * s))).mul wc).aestronglyMeasurable (ae_of_all _ fun s => by rw [norm_mul, en, one_mul]), ?_⟩
  set φ : ℝ → ℂ := fun E => Real.exp (ε * E) * planck E with hφ
  have φc : Continuous φ := by have := planck_cont; simp only [hφ]; fun_prop
  have im : ∀ s : ℝ, ((s : ℂ) - I * ε).im = -ε := fun s => by simp
  have re : ∀ s : ℝ, ((s : ℂ) - I * ε).re = s := fun s => by simp
  have bi := fun s : ℝ => bose_int (z := (s : ℂ) - I * ε) (by rw [im]; linarith) (by rw [im]; linarith)
  have φe : ∀ s E : ℝ, cexp (I * E * ((s : ℂ) - I * ε)) * planck E = cexp (I * E * s) * φ E := fun s E => by
    simp only [hφ]; rw [ofReal_exp, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; linear_combination (-(E : ℂ) * ε) * I_sq
  have φi : Integrable φ := by
    refine (bi 0).1.congr (ae_of_all _ fun E => ?_)
    simp only; rw [φe]; simp
  have inv : ∀ x : ℝ, x ≠ 0 → 𝓕⁻ φ x = 2 * Real.pi * wGeo ((2 * Real.pi * x : ℝ) - I * ε) := fun x hx => by
    rw [Real.fourierInv_eq', ← (bi _).2 (by rw [re]; positivity)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    rw [φe, smul_eq_mul]; congr 2
    simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
  have ae : 𝓕⁻ φ =ᵐ[volume] fun x => 2 * Real.pi * wGeo ((2 * Real.pi * x : ℝ) - I * ε) := by
    have : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [this] with x hx using inv x hx
  have wi2 : Integrable fun x : ℝ => 2 * Real.pi * wGeo ((2 * Real.pi * x : ℝ) - I * ε) := (wi.comp_mul_left' tp.ne').const_mul _
  have i1 : Integrable (𝓕⁻ φ) := wi2.congr ae.symm
  have i2 : Integrable (𝓕 φ) := by
    have : 𝓕 φ = fun x => 𝓕⁻ φ (-x) := by funext x; rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [this]; exact i1.comp_neg
  have key := φi.fourier_fourierInv_eq i2 (φc.continuousAt (x := E))
  rw [Real.fourier_eq'] at key
  have key' : ∫ v : ℝ, cexp ((-2 * Real.pi * inner ℝ v E : ℝ) * I) • (2 * Real.pi * wGeo ((2 * Real.pi * v : ℝ) - I * ε)) = φ E := by
    rw [← key]
    refine integral_congr_ae ?_
    filter_upwards [ae] with x hx
    rw [hx]
  change _ = φ E
  rw [← key']
  have cv := Measure.integral_comp_mul_left (fun s : ℝ => cexp (-(I * E * s)) * wGeo (s - I * ε)) (2 * Real.pi)
  rw [abs_of_pos (by positivity)] at cv
  have tpc : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast tp.ne'
  refine smul_right_injective ℂ (inv_ne_zero tp.ne') ?_
  simp only
  rw [← cv, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, real_smul]
  push_cast at tpc ⊢
  rw [show -(I * E * (2 * Real.pi * x)) = -2 * Real.pi * (E * x) * I by ring]
  field_simp

end RealTime.Kms
