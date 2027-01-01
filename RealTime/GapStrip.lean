import RealTime.GapExt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.Liouville

/-!
# Averages over the logarithm of the radius

`k(x, y)` is continuous and bounded, and for fixed `x > 0` a Stieltjes function of `y²`.  The average `M k l c θ` of `k(e^s cos θ, e^s sin θ)` with the weight `exp(-l (s - c)²)`
continues to a holomorphic function of `θ` in the strip `0 < Re θ < π/2`, bounded there by `K e^{2|Im θ|} / sin(2 Re θ)` (`strip`).
-/

open MeasureTheory Filter Topology Metric

namespace RealTime.Gap

/-- An integral of holomorphic functions with a local bound is holomorphic. -/
lemma holo_int {F : ℝ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hd : ∀ s, DifferentiableOn ℂ (F s) U) (hm : ∀ z ∈ U, AEStronglyMeasurable fun s => F s z)
    (hb : ∀ z ∈ U, ∃ g : ℝ → ℝ, Integrable g ∧ ∀ᶠ w in 𝓝 z, ∀ s, ‖F s w‖ ≤ g s) : DifferentiableOn ℂ (fun z => ∫ s, F s z) U := fun z hz => by
  obtain ⟨g, gi, hg⟩ := hb z hz
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 (hg.and (hU.mem_nhds hz))
  have zb : z ∈ ball z r := mem_ball_self r0
  have da : ∀ s, ∀ w ∈ ball z r, DifferentiableAt ℂ (F s) w := fun s w hw => (hd s w (hr hw).2).differentiableAt (hU.mem_nhds (hr hw).2)
  have k := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ)) (F := fun w s => F s w) (F' := fun w s => deriv (F s) w) (x₀ := z) (s := ball z (r / 2)) (bound := fun s => g s / (r / 4))
    (ball_mem_nhds z (by positivity)) (by filter_upwards [hU.mem_nhds hz] with w hw using hm w hw) (gi.mono' (hm z hz) (ae_of_all _ fun s => (hr zb).1 s)) ?_ (ae_of_all _ fun s w hw => ?_)
    (gi.div_const _) (ae_of_all _ fun s w hw => (da s w (ball_subset_ball (by linarith) hw)).hasDerivAt)
  · exact k.2.differentiableAt.differentiableWithinAt
  · -- the derivative is a limit of difference quotients
    obtain ⟨q, hq, inb⟩ : ∃ q : ℕ → ℂ, Tendsto q atTop (𝓝[≠] z) ∧ ∀ n, q n ∈ ball z r := by
      refine ⟨fun n => z + ((r / 2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ), tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩, fun n => ?_⟩
      · have a := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 2)
        have b := (Complex.continuous_ofReal.tendsto _).comp a
        simpa using b.const_add z
      · have : (0 : ℝ) < r / 2 * (1 / ((n : ℝ) + 1)) := by positivity
        change z + _ ≠ z
        intro e
        rw [add_eq_left] at e
        exact this.ne' (by exact_mod_cast e)
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
    have me : ∀ n, AEStronglyMeasurable (fun s => (q n - z)⁻¹ * (F s (q n) - F s z)) (volume : Measure ℝ) := fun n =>
      ((hm _ (hr (inb n)).2).sub (hm z hz)).const_mul _
    refine aestronglyMeasurable_of_tendsto_ae atTop me (ae_of_all _ fun s => ?_)
    have := (hasDerivAt_iff_tendsto_slope.1 (da s z zb).hasDerivAt).comp hq
    exact this.congr fun n => by simp only [Function.comp_apply, slope_def_field]; rw [div_eq_inv_mul]
  · have cb : closedBall w (r / 4) ⊆ ball z r := fun x hx => by
      rw [mem_closedBall] at hx; rw [mem_ball] at hw ⊢
      linarith [dist_triangle x w z]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun x hx => (hr (cb (sphere_subset_closedBall hx))).1 s
    exact (DifferentiableOn.mono (fun x hx => (da s x hx).differentiableWithinAt) ((closure_ball_subset_closedBall).trans cb)).diffContOnCl

/-- Frames with one family of mirrors. -/
structure Fr (k : ℝ → ℝ → ℝ) (C : ℝ) : Prop where
  cont : Continuous fun p : ℝ × ℝ => k p.1 p.2
  bd : ∀ x y, |k x y| ≤ C
  sti : ∀ x, 0 < x → PosSti fun Z => k x √Z

/-- The average over the logarithm of the radius. -/
noncomputable def M (k : ℝ → ℝ → ℝ) (l c θ : ℝ) : ℝ := ∫ s, k (Real.exp s * Real.cos θ) (Real.exp s * Real.sin θ) * Real.exp (-l * (s - c) ^ 2)

/-- The strip. -/
def St : Set ℂ := {ζ | 0 < ζ.re ∧ ζ.re < Real.pi / 2}

lemma St_open : IsOpen St := show IsOpen ({ζ : ℂ | 0 < ζ.re} ∩ {ζ : ℂ | ζ.re < Real.pi / 2}) from (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

lemma cos_re (ζ : ℂ) : (Complex.cos ζ).re = Real.cos ζ.re * Real.cosh ζ.im ∧ (Complex.cos ζ).im = -(Real.sin ζ.re * Real.sinh ζ.im) := by
  have e : Complex.cos ζ = ((Real.cos ζ.re * Real.cosh ζ.im : ℝ) : ℂ) + ((-(Real.sin ζ.re * Real.sinh ζ.im) : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im ζ]
    rw [Complex.cos_add_mul_I]; push_cast; ring
  rw [e]; constructor
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

lemma sin_re (ζ : ℂ) : (Complex.sin ζ).re = Real.sin ζ.re * Real.cosh ζ.im ∧ (Complex.sin ζ).im = Real.cos ζ.re * Real.sinh ζ.im := by
  have e : Complex.sin ζ = ((Real.sin ζ.re * Real.cosh ζ.im : ℝ) : ℂ) + ((Real.cos ζ.re * Real.sinh ζ.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im ζ]
    rw [Complex.sin_add_mul_I]; push_cast; ring
  rw [e]; constructor
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

lemma cosh_le (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have : Real.exp (-|x|) ≤ Real.exp |x| := Real.exp_le_exp.2 (by linarith [abs_nonneg x])
  linarith

lemma cs_norm (ζ : ℂ) : ‖Complex.cos ζ‖ ≤ Real.exp |ζ.im| ∧ ‖Complex.sin ζ‖ ≤ Real.exp |ζ.im| := by
  have h := Real.cosh_sq ζ.im
  have p := Real.sin_sq_add_cos_sq ζ.re
  have c0 := Real.cosh_pos ζ.im
  have key : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 ≤ Real.cosh ζ.im ^ 2 → ‖z‖ ≤ Real.exp |ζ.im| := fun z hz => by
    refine le_trans ?_ (cosh_le ζ.im)
    refine le_of_sq_le_sq ?_ c0.le
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  refine ⟨key _ ?_, key _ ?_⟩
  · rw [(cos_re ζ).1, (cos_re ζ).2]; nlinarith [sq_nonneg (Real.sin ζ.re), sq_nonneg (Real.cos ζ.re)]
  · rw [(sin_re ζ).1, (sin_re ζ).2]; nlinarith [sq_nonneg (Real.sin ζ.re), sq_nonneg (Real.cos ζ.re)]

lemma tan_facts {ζ : ℂ} (h : ζ ∈ St) : 0 < (Complex.cos ζ).re ∧ 0 < (Complex.tan ζ).re ∧ ‖Complex.tan ζ‖ / (Complex.tan ζ).re ≤ 2 * Real.exp (2 * |ζ.im|) / Real.sin (2 * ζ.re) := by
  obtain ⟨h0, h1⟩ := h
  have pi0 := Real.pi_pos
  have c0 : 0 < Real.cos ζ.re := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have s0 : 0 < Real.sin ζ.re := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have C0 : 0 < (Complex.cos ζ).re := by rw [(cos_re ζ).1]; exact mul_pos c0 (Real.cosh_pos _)
  have N0 : 0 < ‖Complex.cos ζ‖ := C0.trans_le (Complex.re_le_norm _)
  have e : (Complex.tan ζ).re = Real.sin ζ.re * Real.cos ζ.re / ‖Complex.cos ζ‖ ^ 2 := by
    rw [Complex.tan_eq_sin_div_cos, Complex.div_re, ← Complex.sq_norm, ← add_div]
    congr 1
    rw [(cos_re ζ).1, (cos_re ζ).2, (sin_re ζ).1, (sin_re ζ).2]
    have := Real.cosh_sq ζ.im
    linear_combination Real.sin ζ.re * Real.cos ζ.re * this
  refine ⟨C0, by rw [e]; positivity, ?_⟩
  have b := mul_le_mul (cs_norm ζ).2 (cs_norm ζ).1 (norm_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_add, ← two_mul] at b
  rw [e, Complex.tan_eq_sin_div_cos, norm_div, Real.sin_two_mul]
  have e2 : ‖Complex.sin ζ‖ / ‖Complex.cos ζ‖ / (Real.sin ζ.re * Real.cos ζ.re / ‖Complex.cos ζ‖ ^ 2) = 2 * (‖Complex.sin ζ‖ * ‖Complex.cos ζ‖) / (2 * Real.sin ζ.re * Real.cos ζ.re) := by field_simp
  rw [e2]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma gauss_norm (l s : ℝ) (q : ℂ) : ‖Complex.exp (-(l : ℂ) * (s - q) ^ 2)‖ = Real.exp (-l * (s - q.re) ^ 2) * Real.exp (l * q.im ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  have : -(l : ℂ) * (s - q) ^ 2 = ((-l : ℝ) : ℂ) * (s - q) ^ 2 := by push_cast; ring
  rw [this, Complex.re_ofReal_mul, sq, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- **The average continues to the strip.** -/
theorem strip {k : ℝ → ℝ → ℝ} {C : ℝ} (h : Fr k C) {l : ℝ} (l0 : 0 < l) (c : ℝ) : ∃ A : ℂ → ℂ, DifferentiableOn ℂ A St ∧ (∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 → A θ = M k l c θ) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ζ ∈ St, ‖A ζ‖ ≤ K * (Real.exp (2 * |ζ.im|) / Real.sin (2 * ζ.re)) := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (h.bd 0 0)
  obtain ⟨E, Ed, Er, Eb, Ec⟩ := ext (h := fun s y => k (Real.exp s) (Real.exp s * y)) (C := C) (fun s y _ => h.bd _ _) (fun y _ => h.cont.comp (f := fun s : ℝ => (Real.exp s, Real.exp s * y)) (by fun_prop)) fun s => by
    have := (h.sti (Real.exp s) (Real.exp_pos s)).scale (a := Real.exp s ^ 2) (by positivity)
    refine fun t d ht hu => (this t d ht hu).trans_eq (Finset.sum_congr rfl fun z hz => ?_)
    beta_reduce
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos s).le]
  set F : ℝ → ℂ → ℂ := fun s ζ => E s (Complex.tan ζ) * Complex.exp (-(l : ℂ) * (s - (Complex.log (Complex.cos ζ) + c)) ^ 2) with hF
  have cn : ∀ ζ ∈ St, Complex.cos ζ ≠ 0 := fun ζ hζ k => by have := (tan_facts hζ).1; rw [k] at this; simp at this
  have sl : ∀ ζ ∈ St, Complex.cos ζ ∈ Complex.slitPlane := fun ζ hζ => Or.inl (tan_facts hζ).1
  have logd : DifferentiableOn ℂ (fun ζ => Complex.log (Complex.cos ζ)) St := fun ζ hζ => (Complex.differentiable_cos ζ).clog (sl ζ hζ) |>.differentiableWithinAt
  have tand : DifferentiableOn ℂ Complex.tan St := fun ζ hζ => (Complex.differentiableAt_tan.2 (cn ζ hζ)).differentiableWithinAt
  -- the bound
  have bd : ∀ s, ∀ ζ ∈ St, ‖F s ζ‖ ≤ C * (‖Complex.tan ζ‖ / (Complex.tan ζ).re) * Real.exp (l * (Real.pi / 2) ^ 2) * Real.exp (-l * (s - ((Complex.log (Complex.cos ζ)).re + c)) ^ 2) := fun s ζ hζ => by
    obtain ⟨h1, h2, h3⟩ := tan_facts hζ
    simp only [hF]
    rw [norm_mul, gauss_norm, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero, Complex.log_im]
    have a : (Complex.cos ζ).arg ^ 2 ≤ (Real.pi / 2) ^ 2 := sq_le_sq' (Complex.neg_pi_div_two_le_arg_iff.2 (Or.inl h1.le)) (Complex.arg_le_pi_div_two_iff.2 (Or.inl h1.le))
    have b : Real.exp (l * (Complex.cos ζ).arg ^ 2) ≤ Real.exp (l * (Real.pi / 2) ^ 2) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left a l0.le)
    calc _ ≤ C * (‖Complex.tan ζ‖ / (Complex.tan ζ).re) * (Real.exp (-l * (s - ((Complex.log (Complex.cos ζ)).re + c)) ^ 2) * Real.exp (l * (Real.pi / 2) ^ 2)) :=
          mul_le_mul (Eb s _ h2) (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le) (by positivity) (mul_nonneg C0 (by positivity))
      _ = _ := by ring
  have gi : ∀ b : ℝ, 0 < b → ∀ e : ℝ, Integrable fun s : ℝ => Real.exp (-b * (s - e) ^ 2) := fun b b0 e => (integrable_exp_neg_mul_sq b0).comp_sub_right e
  refine ⟨fun ζ => ∫ s, F s ζ, holo_int St_open (fun s => ?_) (fun ζ hζ => ?_) (fun ζ hζ => ?_), fun θ t0 t1 => ?_, 2 * C * Real.exp (l * (Real.pi / 2) ^ 2) * √(Real.pi / l), by positivity, fun ζ hζ => ?_⟩
  · refine ((Ed s).comp tand fun ζ hζ => (tan_facts hζ).2.1).mul ?_
    exact (((differentiableOn_const _).sub (logd.add_const _)).pow 2 |>.const_mul _).cexp
  · have g : Continuous fun s : ℝ => Complex.exp (-(l : ℂ) * ((s : ℂ) - (Complex.log (Complex.cos ζ) + c)) ^ 2) :=
      (continuous_const.mul ((Complex.continuous_ofReal.sub continuous_const).pow 2)).cexp
    exact ((Ec _ (tan_facts hζ).2.1).mul g).aestronglyMeasurable
  · -- a local bound
    have c1 : ContinuousAt (fun ζ => ‖Complex.tan ζ‖ / (Complex.tan ζ).re) ζ := by
      have t := (tand.differentiableAt (St_open.mem_nhds hζ)).continuousAt
      exact t.norm.div (Complex.continuous_re.continuousAt.comp t) (tan_facts hζ).2.1.ne'
    have c2 : ContinuousAt (fun ζ => |(Complex.log (Complex.cos ζ)).re|) ζ :=
      (Complex.continuous_re.continuousAt.comp (logd.differentiableAt (St_open.mem_nhds hζ)).continuousAt).abs
    obtain ⟨T, hT⟩ : ∃ T, T = ‖Complex.tan ζ‖ / (Complex.tan ζ).re + 1 := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = |(Complex.log (Complex.cos ζ)).re| + 1 := ⟨_, rfl⟩
    have c1 := c1.eventually_lt_const (lt_add_one _)
    have c2 := c2.eventually_lt_const (lt_add_one _)
    rw [← hT] at c1
    rw [← hB] at c2
    refine ⟨fun s => C * T * Real.exp (l * (Real.pi / 2) ^ 2) * (Real.exp (l * B ^ 2) * Real.exp (-(l / 2) * (s - c) ^ 2)), ((gi (l / 2) (by positivity) c).const_mul _).const_mul _, ?_⟩
    filter_upwards [c1, c2, St_open.mem_nhds hζ] with w w1 w2 hw s
    refine (bd s w hw).trans ?_
    have e1 : Real.exp (-l * (s - ((Complex.log (Complex.cos w)).re + c)) ^ 2) ≤ Real.exp (l * B ^ 2) * Real.exp (-(l / 2) * (s - c) ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have a : (Complex.log (Complex.cos w)).re ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) w2.le 2
      have b := mul_nonneg l0.le (sq_nonneg (s - c - 2 * (Complex.log (Complex.cos w)).re))
      have d := mul_le_mul_of_nonneg_left a l0.le
      nlinarith
    have e2 : C * (‖Complex.tan w‖ / (Complex.tan w).re) ≤ C * T := mul_le_mul_of_nonneg_left w1.le C0
    have T0 : 0 ≤ C * T := (mul_nonneg C0 (div_nonneg (norm_nonneg _) (tan_facts hw).2.1.le)).trans e2
    exact mul_le_mul (mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le) e1 (Real.exp_pos _).le (by positivity)
  · -- real angles
    have cp : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
    have tp : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two t0 t1
    have e : ∀ s : ℝ, F s θ = ((k (Real.exp s) (Real.exp s * Real.tan θ) * Real.exp (-l * (s - (Real.log (Real.cos θ) + c)) ^ 2) : ℝ) : ℂ) := fun s => by
      simp only [hF]
      rw [← Complex.ofReal_tan, Er s _ tp, ← Complex.ofReal_cos, ← Complex.ofReal_log cp.le]
      push_cast; rfl
    change ∫ s, F s θ = _
    rw [integral_congr_ae (ae_of_all _ e), integral_complex_ofReal]
    refine congrArg Complex.ofReal ?_
    unfold M
    rw [← integral_add_right_eq_self (μ := (volume : Measure ℝ)) _ (Real.log (Real.cos θ))]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    beta_reduce
    rw [Real.exp_add, Real.exp_log cp, mul_assoc, Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ cp.ne', show s + Real.log (Real.cos θ) - (Real.log (Real.cos θ) + c) = s - c by ring]
  · obtain ⟨h1, h2, h3⟩ := tan_facts hζ
    refine (norm_integral_le_of_norm_le ((gi l l0 _).const_mul _) (ae_of_all _ fun s => bd s ζ hζ)).trans ?_
    rw [integral_const_mul, integral_sub_right_eq_self (fun s : ℝ => Real.exp (-l * s ^ 2)), integral_gaussian]
    calc _ ≤ C * (2 * Real.exp (2 * |ζ.im|) / Real.sin (2 * ζ.re)) * Real.exp (l * (Real.pi / 2) ^ 2) * √(Real.pi / l) := by gcongr
      _ = _ := by ring

end RealTime.Gap
