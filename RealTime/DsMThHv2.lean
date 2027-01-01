import RealTime.DsMThTail2

/-!
# The two-point function of a heavy field at late times

For `M² > 9/4`, `μ = √(M² - 9/4)`: `FM_split` writes `e^{3s/2} FM m b` as a sum of two terms with the factors `e^{± iμs}` and the integrals `KH (1 ± iμ) s b`, which are bounded (`KH_le`) and converge at late
times (`KH_lim`) to `JH (1 ± iμ)`.  `JH_eq`: these limits in closed form.
-/

open Set Filter Topology Complex MeasureTheory

namespace RealTime.DsM.Th

variable {m : ℝ}

/-- The distance of `β` to the half-line `[0, ∞)`. -/
def Low (δ : ℝ) (β : ℂ) : Prop := ∀ x : ℝ, 0 ≤ x → δ * (1 + x) ≤ ‖(x : ℂ) - β‖

lemma Low.slit {δ : ℝ} (d : 0 < δ) {β : ℂ} (h : Low δ β) {y : ℝ} (hy : 0 ≤ y) : (y : ℂ) - β ∈ slitPlane := by
  by_contra n
  rw [mem_slitPlane_iff, not_or, not_not, not_lt, sub_re, ofReal_re, sub_im, ofReal_im] at n
  have b0 : 0 ≤ β.re := by linarith [n.1]
  have q := h β.re b0
  have e : (β.re : ℂ) - β = 0 := by apply Complex.ext <;> simp; linarith [n.2]
  rw [e, norm_zero] at q
  nlinarith

lemma slit_mul {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ slitPlane) : (a : ℂ) * z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  rw [re_ofReal_mul, im_ofReal_mul]
  exact hz.imp (mul_pos ha) (mul_ne_zero ha.ne')

section
variable {δ s : ℝ} {b : ℂ}

lemma cosh_scale (b : ℂ) (s t : ℝ) : (Real.cosh t : ℂ) - b = (Real.exp s : ℂ) * (((Real.exp (-s) * Real.cosh t : ℝ) : ℂ) - (Real.exp (-s) : ℂ) * b) := by
  have : (Real.exp s : ℂ) * (Real.exp (-s) : ℂ) = 1 := by rw [← ofReal_mul, ← Real.exp_add]; simp
  rw [ofReal_mul]; linear_combination (b - (Real.cosh t : ℂ)) * this

lemma cosh_slit (d : 0 < δ) (h : Low δ ((Real.exp (-s) : ℂ) * b)) (t : ℝ) : (Real.cosh t : ℂ) - b ∈ slitPlane := by
  rw [cosh_scale b s]; exact slit_mul (Real.exp_pos s) (h.slit d (by have := Real.cosh_pos t; positivity))

lemma cosh_low (d : 0 < δ) (h : Low δ ((Real.exp (-s) : ℂ) * b)) (t : ℝ) : δ / 2 * Real.exp |t| ≤ ‖(Real.cosh t : ℂ) - b‖ := by
  have c0 := Real.cosh_pos t
  have c1 : Real.exp |t| / 2 ≤ Real.cosh t := by rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|t|)]
  rw [cosh_scale b s, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have k := h (Real.exp (-s) * Real.cosh t) (by positivity)
  have e : Real.exp s * (Real.exp (-s) * Real.cosh t) = Real.cosh t := by rw [← mul_assoc, ← Real.exp_add]; simp
  calc δ / 2 * Real.exp |t| ≤ δ * Real.cosh t := by nlinarith
    _ = Real.exp s * (δ * (Real.exp (-s) * Real.cosh t)) := by rw [mul_left_comm, e]
    _ ≤ Real.exp s * (δ * (1 + Real.exp (-s) * Real.cosh t)) := by gcongr; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left k (Real.exp_pos _).le

/-- Exponential decay of the powers. -/
lemma pow_dec (d : 0 < δ) (h : Low δ ((Real.exp (-s) : ℂ) * b)) {a : ℝ} (a0 : 0 ≤ a) (t : ℝ) : ‖((Real.cosh t : ℂ) - b) ^ ((-a : ℝ) : ℂ)‖ ≤ (δ / 2) ^ (-a) * Real.exp (-(a * |t|)) := by
  rw [norm_cpow_real]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) (cosh_low d h t) (by linarith)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring

lemma pow_cont (d : 0 < δ) (h : Low δ ((Real.exp (-s) : ℂ) * b)) (a : ℂ) : Continuous fun t : ℝ => ((Real.cosh t : ℂ) - b) ^ a :=
  cpc (by fun_prop) a (cosh_slit d h)

lemma exp_dec {c : ℝ} (c0 : 0 < c) : Integrable fun t : ℝ => Real.exp (-(c * |t|)) := (exp_abs_int c0).congr (ae_of_all _ fun t => by simp only [neg_mul])

lemma abs_sinh_le (t : ℝ) : |Real.sinh t| ≤ Real.exp |t| := by
  rw [Real.abs_sinh, Real.sinh_eq]; linarith [Real.exp_pos (-|t|), Real.exp_pos |t|]

/-- Integration by parts. -/
lemma Ia_parts (d : 0 < δ) (h : Low δ ((Real.exp (-s) : ℂ) * b)) {μ : ℝ} (m0 : 0 < μ) :
    ∫ t : ℝ, (Real.cos (μ * t) : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ) = ((3 / (2 * μ) : ℝ) : ℂ) * ∫ t : ℝ, ((Real.sin (μ * t) * Real.sinh t : ℝ) : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-(5 / 2) : ℝ) : ℂ) := by
  have c3 := pow_cont d h ((-(3 / 2) : ℝ) : ℂ)
  have c5 := pow_cont d h ((-(5 / 2) : ℝ) : ℂ)
  have p3 := pow_dec d h (a := 3 / 2) (by norm_num)
  have p5 := pow_dec d h (a := 5 / 2) (by norm_num)
  have i3 := exp_dec (c := 3 / 2) (by norm_num)
  have d2 : 0 < δ / 2 := by positivity
  have sb : ∀ t : ℝ, ‖((Real.sin (μ * t) / μ : ℝ) : ℂ)‖ ≤ μ⁻¹ := fun t => by
    rw [norm_real, Real.norm_eq_abs, abs_div, abs_of_pos m0, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (A := ℂ) (u := fun t : ℝ => ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ)) (v := fun t : ℝ => ((Real.sin (μ * t) / μ : ℝ) : ℂ))
    (u' := fun t => ((-(3 / 2) : ℝ) : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-(5 / 2) : ℝ) : ℂ) * (Real.sinh t : ℂ)) (v' := fun t => (Real.cos (μ * t) : ℂ)) (fun t _ => ?_) (fun t _ => ?_) ?_ ?_ ?_
  · rw [show (∫ t : ℝ, (Real.cos (μ * t) : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ)) = ∫ t : ℝ, ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ) * (Real.cos (μ * t) : ℂ) from integral_congr_ae (ae_of_all _ fun t => mul_comm _ _),
      key, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    push_cast; field_simp
  · have a : HasDerivAt (fun t : ℝ => (Real.cosh t : ℂ) - b) (Real.sinh t : ℂ) t := ((Real.hasDerivAt_cosh t).ofReal_comp).sub_const b
    have o := (hasDerivAt_id ((Real.cosh t : ℂ) - b)).cpow_const (c := ((-(3 / 2) : ℝ) : ℂ)) (cosh_slit d h t)
    refine (HasDerivAt.comp t o a).congr_deriv ?_
    simp only [id, mul_one]
    congr 3; push_cast; ring
  · have a : HasDerivAt (fun t : ℝ => Real.sin (μ * t) / μ) (Real.cos (μ * t)) t := by
      have := (((hasDerivAt_id t).const_mul μ).sin).div_const μ
      refine this.congr_deriv ?_
      simp only [id, mul_one]; field_simp
    exact a.ofReal_comp
  · refine (i3.const_mul ((δ / 2) ^ (-(3 / 2) : ℝ))).mono' (c3.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Pi.mul_apply, norm_mul, norm_real]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (p3 t)
  · refine (i3.const_mul (3 / 2 * (δ / 2) ^ (-(5 / 2) : ℝ) * μ⁻¹)).mono' (((continuous_const.mul c5).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Pi.mul_apply, norm_mul, norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, show |(-(3 / 2) : ℝ)| = 3 / 2 by rw [abs_neg, abs_of_pos]; norm_num]
    calc _ ≤ 3 / 2 * ((δ / 2) ^ (-(5 / 2) : ℝ) * Real.exp (-(5 / 2 * |t|))) * Real.exp |t| * μ⁻¹ := by
          gcongr
          · exact p5 t
          · exact abs_sinh_le t
          · exact sb t
      _ = 3 / 2 * (δ / 2) ^ (-(5 / 2) : ℝ) * μ⁻¹ * (Real.exp (-(5 / 2 * |t|)) * Real.exp |t|) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  · refine (i3.const_mul ((δ / 2) ^ (-(3 / 2) : ℝ) * μ⁻¹)).mono' (c3.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Pi.mul_apply, norm_mul]
    calc _ ≤ (δ / 2) ^ (-(3 / 2) : ℝ) * Real.exp (-(3 / 2 * |t|)) * μ⁻¹ := mul_le_mul (p3 t) (sb t) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-! ### The two terms -/

/-- The integral in the shifted rapidity. -/
noncomputable def KH (w : ℂ) (s : ℝ) (b : ℂ) : ℂ := ∫ u : ℝ, cexp (w * u) * ((xs s u : ℂ) - (Real.exp (-s) : ℂ) * b) ^ ((-(5 / 2) : ℝ) : ℂ)

lemma exp_re_one {w : ℂ} (hw : w.re = 1) (u : ℝ) : ‖cexp (w * u)‖ = Real.exp u := by rw [norm_exp, re_mul_ofReal, hw, one_mul]

lemma KH_bd {w : ℂ} (hw : w.re = 1) (d : 0 < δ) {β : ℂ} (h : Low δ β) (s u : ℝ) : ‖cexp (w * u) * ((xs s u : ℂ) - β) ^ ((-(5 / 2) : ℝ) : ℂ)‖ ≤ δ ^ (-(5 / 2) : ℝ) * DsM.gL 1 u := by
  have e0 := Real.exp_pos u
  have l := xs_low s u
  rw [norm_mul, exp_re_one hw, norm_cpow_real]
  have a : ‖(xs s u : ℂ) - β‖ ^ (-(5 / 2) : ℝ) ≤ (δ * (1 + Real.exp u / 2)) ^ (-(5 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) ((mul_le_mul_of_nonneg_left (by linarith) d.le).trans (h _ (by linarith))) (by norm_num)
  rw [Real.mul_rpow d.le (by positivity)] at a
  have a' : (1 + Real.exp u / 2) ^ (-(5 / 2) : ℝ) ≤ (1 + Real.exp u / 2) ^ (-(3 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  unfold DsM.gL
  rw [one_mul]
  calc _ ≤ Real.exp u * (δ ^ (-(5 / 2) : ℝ) * (1 + Real.exp u / 2) ^ (-(3 / 2) : ℝ)) := by gcongr; exact a.trans (by gcongr)
    _ = _ := by ring

lemma KH_le {w : ℂ} (hw : w.re = 1) (d : 0 < δ) (h : Low δ ((Real.exp (-s) : ℂ) * b)) : ‖KH w s b‖ ≤ δ ^ (-(5 / 2) : ℝ) * ∫ u, DsM.gL 1 u := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((gL_int one_pos (by norm_num)).const_mul _) (ae_of_all _ fun u => KH_bd hw d h s u)

/-- The integral over the original rapidity. -/
lemma KH_shift (w : ℂ) (d : 0 < δ) (h : Low δ ((Real.exp (-s) : ℂ) * b)) :
    ∫ t : ℝ, cexp (w * t) * ((Real.cosh t : ℂ) - b) ^ ((-(5 / 2) : ℝ) : ℂ) = ((Real.exp (-(5 / 2) * s) : ℝ) : ℂ) * cexp (w * s) * KH w s b := by
  rw [← integral_add_right_eq_self _ s, KH, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  have x0 : 0 ≤ xs s u := (by positivity : 0 ≤ Real.exp u / 2).trans (xs_low s u)
  have e : (Real.cosh (u + s) : ℂ) - b = (Real.exp s : ℂ) * ((xs s u : ℂ) - (Real.exp (-s) : ℂ) * b) := by
    rw [cosh_scale b s, xs_cosh, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [e, pos_mul_cpow (Real.exp_pos s) (slitPlane_ne_zero (h.slit d x0)), ← Real.exp_mul, mul_comm s, ofReal_add, mul_add, Complex.exp_add]; ring

lemma alg1 (S ep em c f : ℂ) : S * ((ep - em) / 2) * f = (ep * (c + S * I) * f - ep * (c - S * I) * f + (em * (c - S * I) * f - em * (c + S * I) * f)) / 2 / (2 * I) := by
  have I0 := I_ne_zero
  field_simp; ring

lemma alg2 {μ : ℂ} (hμ : μ ≠ 0) (c x y z e1 e2 K1 K2 : ℂ) : x * (c * (3 / (2 * μ) * ((y * (z * e1) * K1 - y * (z * e2) * K2) / (2 * I)))) =
    x * y * z * (e1 * (c * (3 / 4) / (I * μ) * K1) + e2 * (c * (3 / 4) / (-(I * μ)) * K2)) := by
  have I0 := I_ne_zero
  field_simp; ring

/-- The sine as a sum of two exponentials. -/
lemma sin_split {μ : ℝ} {H : ℝ → ℂ} (He : ∀ t, H (-t) = H t) (i1 : Integrable fun t : ℝ => cexp ((1 + I * μ) * t) * H t) (i2 : Integrable fun t : ℝ => cexp ((1 + -(I * μ)) * t) * H t) :
    ∫ t : ℝ, ((Real.sin (μ * t) * Real.sinh t : ℝ) : ℂ) * H t = ((∫ t : ℝ, cexp ((1 + I * μ) * t) * H t) - ∫ t : ℝ, cexp ((1 + -(I * μ)) * t) * H t) / (2 * I) := by
  set D : ℝ → ℂ := fun t => cexp ((1 + I * μ) * t) * H t - cexp ((1 + -(I * μ)) * t) * H t with hD
  have iD : Integrable D := i1.sub i2
  rw [← integral_sub i1 i2]
  have q : ∫ t : ℝ, D t = ∫ t, (D t + D (-t)) / 2 := by rw [integral_div, integral_add iD iD.comp_neg, integral_neg_eq_self]; ring
  change _ = (∫ t : ℝ, D t) / (2 * I)
  rw [q, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [hD, He]
  have a1 : cexp ((1 + I * μ) * t) = (Real.exp t : ℂ) * (Real.cos (μ * t) + Real.sin (μ * t) * I) := by
    rw [ofReal_cos, ofReal_sin, ← Complex.exp_mul_I, ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have a2 : cexp ((1 + -(I * μ)) * t) = (Real.exp t : ℂ) * (Real.cos (μ * t) - Real.sin (μ * t) * I) := by
    rw [show (Real.cos (μ * t) : ℂ) - Real.sin (μ * t) * I = (Real.cos (-(μ * t)) : ℂ) + Real.sin (-(μ * t)) * I by rw [Real.cos_neg, Real.sin_neg]; push_cast; ring,
      ofReal_cos, ofReal_sin, ← Complex.exp_mul_I, ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have a3 : cexp ((1 + I * μ) * ((-t : ℝ) : ℂ)) = (Real.exp (-t) : ℂ) * (Real.cos (μ * t) - Real.sin (μ * t) * I) := by
    rw [show (Real.cos (μ * t) : ℂ) - Real.sin (μ * t) * I = (Real.cos (-(μ * t)) : ℂ) + Real.sin (-(μ * t)) * I by rw [Real.cos_neg, Real.sin_neg]; push_cast; ring,
      ofReal_cos, ofReal_sin, ← Complex.exp_mul_I, ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have a4 : cexp ((1 + -(I * μ)) * ((-t : ℝ) : ℂ)) = (Real.exp (-t) : ℂ) * (Real.cos (μ * t) + Real.sin (μ * t) * I) := by
    rw [ofReal_cos, ofReal_sin, ← Complex.exp_mul_I, ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [a1, a2, a3, a4, Real.sinh_eq, ofReal_mul, ofReal_div, ofReal_sub, ofReal_ofNat]
  exact alg1 _ _ _ _ _

/-- **The two terms.** -/
theorem FM_split (hm : 9 / 4 < m) (d : 0 < δ) (h : Low δ ((Real.exp (-s) : ℂ) * b)) {μ : ℝ} (hμ : μ = √(m - 9 / 4)) :
    (Real.exp (3 / 2 * s) : ℂ) * FM m b = cexp (I * μ * s) * (((C3 * (3 / 4) : ℝ) : ℂ) / (I * μ) * KH (1 + I * μ) s b) + cexp (-(I * μ) * s) * (((C3 * (3 / 4) : ℝ) : ℂ) / (-(I * μ)) * KH (1 + -(I * μ)) s b) := by
  have m0 : 0 < μ := by rw [hμ]; exact Real.sqrt_pos.2 (by linarith)
  have mc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 m0.ne'
  have c5 := pow_cont d h ((-(5 / 2) : ℝ) : ℂ)
  have p5 := pow_dec d h (a := 5 / 2) (by norm_num)
  set H : ℝ → ℂ := fun t => ((Real.cosh t : ℂ) - b) ^ ((-(5 / 2) : ℝ) : ℂ) with hH
  have He : ∀ t, H (-t) = H t := fun t => by simp only [hH, Real.cosh_neg]
  have iw : ∀ w : ℂ, w.re = 1 → Integrable fun t : ℝ => cexp (w * t) * H t := fun w hw => by
    refine ((exp_dec (c := 3 / 2) (by norm_num)).const_mul ((δ / 2) ^ (-(5 / 2) : ℝ))).mono' ((by fun_prop : Continuous fun t : ℝ => cexp (w * t)).mul c5).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [norm_mul, exp_re_one hw]
    calc _ ≤ Real.exp |t| * ((δ / 2) ^ (-(5 / 2) : ℝ) * Real.exp (-(5 / 2 * |t|))) := mul_le_mul (Real.exp_le_exp.2 (le_abs_self t)) (p5 t) (norm_nonneg _) (Real.exp_pos _).le
      _ = (δ / 2) ^ (-(5 / 2) : ℝ) * (Real.exp |t| * Real.exp (-(5 / 2 * |t|))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have i1 := iw (1 + I * μ) (by simp)
  have i2 := iw (1 + -(I * μ)) (by simp)
  have E := sin_split He i1 i2
  have V : FM m b = C3 * ∫ t : ℝ, (Real.cos (μ * t) : ℂ) * ((Real.cosh t : ℂ) - b) ^ ((-(3 / 2) : ℝ) : ℂ) := by
    have c : ∀ t : ℝ, cM m t = Real.cos (μ * t) := fun t => by rw [cM, ite_eq_right (not_le.2 hm), ← hμ]
    unfold FM Ia
    simp only [c]
  have s1 := KH_shift (1 + I * μ) d h
  have s2 := KH_shift (1 + -(I * μ)) d h
  rw [V, Ia_parts d h m0]
  change _ * (_ * (_ * ∫ t : ℝ, ((Real.sin (μ * t) * Real.sinh t : ℝ) : ℂ) * H t)) = _
  rw [E]
  change (∫ t : ℝ, cexp ((1 + I * μ) * t) * H t) = _ at s1
  change (∫ t : ℝ, cexp ((1 + -(I * μ)) * t) * H t) = _ at s2
  rw [s1, s2]
  have x1 : (Real.exp (3 / 2 * s) : ℂ) * ((Real.exp (-(5 / 2) * s) : ℝ) : ℂ) * (Real.exp s : ℝ) = 1 := by
    rw [← ofReal_mul, ← ofReal_mul, ← Real.exp_add, ← Real.exp_add, show 3 / 2 * s + -(5 / 2) * s + s = 0 by ring, Real.exp_zero, ofReal_one]
  have x2 : cexp ((1 + I * μ) * s) = (Real.exp s : ℝ) * cexp (I * μ * s) := by rw [ofReal_exp, ← Complex.exp_add]; congr 1; ring
  have x3 : cexp ((1 + -(I * μ)) * s) = (Real.exp s : ℝ) * cexp (-(I * μ) * s) := by rw [ofReal_exp, ← Complex.exp_add]; congr 1; ring
  rw [x2, x3]
  have I0 := I_ne_zero
  have y := alg2 mc (C3 : ℂ) (Real.exp (3 / 2 * s) : ℂ) ((Real.exp (-(5 / 2) * s) : ℝ) : ℂ) (Real.exp s : ℝ) (cexp (I * μ * s)) (cexp (-(I * μ) * s)) (KH (1 + I * μ) s b) (KH (1 + -(I * μ)) s b)
  rw [x1, one_mul] at y
  rw [show ((3 / (2 * μ) : ℝ) : ℂ) = 3 / (2 * μ) by push_cast; rfl, show ((C3 * (3 / 4) : ℝ) : ℂ) = C3 * (3 / 4) by push_cast; rfl]
  exact y

/-! ### The limits -/

/-- The limit integral. -/
noncomputable def JH (w z : ℂ) : ℂ := ∫ u : ℝ, cexp (w * u) * ((Real.exp u / 2 : ℝ) + z) ^ ((-(5 / 2) : ℝ) : ℂ)

lemma KH_cont (w : ℂ) (d : 0 < δ) {β : ℂ} (h : Low δ β) (s : ℝ) : Continuous fun u : ℝ => cexp (w * u) * ((xs s u : ℂ) - β) ^ ((-(5 / 2) : ℝ) : ℂ) :=
  (by fun_prop : Continuous fun u : ℝ => cexp (w * u)).mul (cpc ((continuous_ofReal.comp (xs_cont s)).sub continuous_const) _ fun u => h.slit d ((by positivity : 0 ≤ Real.exp u / 2).trans (xs_low s u)))

theorem KH_lim {w : ℂ} (hw : w.re = 1) (d : 0 < δ) {b : ℝ → ℂ} {A : ℂ} (hA : -A ∈ slitPlane) (hl : ∀ᶠ s in atTop, Low δ ((Real.exp (-s) : ℂ) * b s)) (hb : Tendsto (fun s => (Real.exp (-s) : ℂ) * b s) atTop (𝓝 A)) :
    Tendsto (fun s => KH w s (b s)) atTop (𝓝 (JH w (-A))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun u => δ ^ (-(5 / 2) : ℝ) * DsM.gL 1 u) ?_ ?_ ((gL_int one_pos (by norm_num)).const_mul _) (ae_of_all _ fun u => ?_)
  · filter_upwards [hl] with s hs using (KH_cont w d hs s).aestronglyMeasurable
  · filter_upwards [hl] with s hs using ae_of_all _ fun u => KH_bd hw d hs s u
  · refine tendsto_const_nhds.mul ?_
    have t1 : Tendsto (fun s => xs s u) atTop (𝓝 (Real.exp u / 2)) := by
      have : Tendsto (fun s : ℝ => Real.exp (-u - 2 * s)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (by
        have := tendsto_atBot_add_const_left atTop (-u) (tendsto_neg_atTop_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop (two_pos : (0 : ℝ) < 2)))
        exact this)
      have := (this.const_add (Real.exp u)).div_const 2
      rw [add_zero] at this; exact this
    have t2 : Tendsto (fun s => (xs s u : ℂ) - (Real.exp (-s) : ℂ) * b s) atTop (𝓝 (((Real.exp u / 2 : ℝ) : ℂ) + -A)) := by
      rw [← sub_eq_add_neg]; exact ((continuous_ofReal.tendsto _).comp t1).sub hb
    exact (continuousAt_cpow_const (ray_slit hA (by positivity))).tendsto.comp t2

/-- At real points, by substitution. -/
lemma JH_real (w : ℂ) {a : ℝ} (ha : 0 < a) : JH w a = JH w 1 * (a : ℂ) ^ (w - 5 / 2) := by
  have a0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  unfold JH
  rw [← integral_mul_const, ← integral_add_right_eq_self _ (Real.log a)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  have e : ((Real.exp (u + Real.log a) / 2 : ℝ) : ℂ) + a = (a : ℂ) * (((Real.exp u / 2 + 1 : ℝ)) : ℂ) := by
    rw [Real.exp_add, Real.exp_log ha]; push_cast; ring
  have e' : ((Real.exp u / 2 : ℝ) : ℂ) + 1 = ((Real.exp u / 2 + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e, e', pos_mul_cpow ha (ofReal_ne_zero.2 (by positivity)), ofReal_cpow ha.le, cpow_sub _ _ a0, ofReal_add, mul_add, Complex.exp_add, ofReal_neg, cpow_neg, cpow_def_of_ne_zero a0 w, ofReal_log ha.le]
  push_cast
  rw [mul_comm (Complex.log a) w]; ring

lemma JH_holo {w : ℂ} (hw : w.re = 1) : DifferentiableOn ℂ (JH w) slitPlane := by
  refine holo_int (fun z hz => ?_) (fun u z hz => ?_) fun z0 h0 => ?_
  · exact ((by fun_prop : Continuous fun u : ℝ => cexp (w * u)).mul (cpc (by fun_prop : Continuous fun u : ℝ => ((Real.exp u / 2 : ℝ) : ℂ) + z) _ fun u => ray_slit hz (by positivity))).aestronglyMeasurable
  · have : DifferentiableAt ℂ (fun w : ℂ => ((Real.exp u / 2 : ℝ) : ℂ) + w) z := by fun_prop
    exact ((this.cpow_const (ray_slit hz (by positivity))).const_mul _).differentiableWithinAt
  · obtain ⟨R, R0, δ, d, low⟩ := ray_low (A := -z0) (by rwa [neg_neg])
    obtain ⟨R', R0', hR'⟩ := Metric.isOpen_iff.1 isOpen_slitPlane z0 h0
    refine ⟨min R R', lt_min R0 R0', _, (gL_int one_pos (by norm_num)).const_mul (δ ^ (-(5 / 2) : ℝ)), fun z hz => hR' (Metric.ball_subset_ball (min_le_right _ _) hz), fun z hz u => ?_⟩
    have hz' : -z ∈ Metric.ball (-z0) R := by
      have := Metric.ball_subset_ball (min_le_left R R') hz
      rw [Metric.mem_ball, dist_eq_norm] at this ⊢
      rwa [neg_sub_neg, norm_sub_rev]
    have l := low _ hz' (Real.exp u / 2) (by positivity)
    rw [sub_neg_eq_add] at l
    have e0 := Real.exp_pos u
    rw [norm_mul, exp_re_one hw, norm_cpow_real]
    have a := Real.rpow_le_rpow_of_nonpos (by positivity) l (by norm_num : (-(5 / 2) : ℝ) ≤ 0)
    rw [Real.mul_rpow d.le (by positivity)] at a
    have a' : (1 + Real.exp u / 2) ^ (-(5 / 2) : ℝ) ≤ (1 + Real.exp u / 2) ^ (-(3 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    unfold DsM.gL
    rw [one_mul]
    calc _ ≤ Real.exp u * (δ ^ (-(5 / 2) : ℝ) * (1 + Real.exp u / 2) ^ (-(3 / 2) : ℝ)) := by gcongr; exact a.trans (by gcongr)
      _ = _ := by ring

theorem JH_eq {w : ℂ} (hw : w.re = 1) {z : ℂ} (hz : z ∈ slitPlane) : JH w z = JH w 1 * z ^ (w - 5 / 2) := by
  have g : DifferentiableOn ℂ (fun z : ℂ => JH w 1 * z ^ (w - 5 / 2)) slitPlane := fun z hz =>
    ((differentiableAt_id.cpow_const hz).const_mul _).differentiableWithinAt
  have fr : ∃ᶠ z in 𝓝[≠] (1 : ℂ), JH w z = JH w 1 * z ^ (w - 5 / 2) := by
    have t : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx : x ≠ 1 := hx
        exact fun q => hx (ofReal_eq_one.1 q)
    refine t.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (one_pos : (0 : ℝ) < 1))] with x hx using JH_real w hx
  exact ((JH_holo hw).analyticOnNhd isOpen_slitPlane).eqOn_of_preconnected_of_frequently_eq (g.analyticOnNhd isOpen_slitPlane)
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected one_mem_slitPlane fr hz

end

end RealTime.DsM.Th
