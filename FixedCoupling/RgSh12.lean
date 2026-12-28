import FixedCoupling.RgSh11
import FixedCoupling.RgShDef
import FixedCoupling.TiltLim

/-!
# Package S1, part 2: `sh_SteinQuartic` is true: `sh1_stein_quartic`

A law with `∫ g' dP = 𝗏 ∫ (y³+κy) g dP` for all test functions `g` is `quartP κ`: with `g = φ/q`, `q = exp(-𝗏(y⁴/4+κy²/2))`, the left side minus the right side is `∫ φ'/q dP`.
-/
open MeasureTheory Filter Topology ProbabilityTheory FlatTriviality
open scoped ContDiff
namespace Rg

/-- A test function with integral `0` is the derivative of a test function. -/
lemma sh1_prim {ψ : ℝ → ℝ} (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (h0 : ∫ y, ψ y = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∀ y, HasDerivAt φ (ψ y) y := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : ℝ)
  have z : ∀ y, R ≤ |y| → ψ y = 0 := fun y hy => by
    by_contra hn
    have := hR (subset_tsupport ψ hn)
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
    linarith
  have d : ∀ y, HasDerivAt (fun y => ∫ x in (-R)..y, ψ x) (ψ y) y := fun y => (h.continuous.integral_hasStrictDerivAt _ y).hasDerivAt
  refine ⟨_, ?_, HasCompactSupport.intro (isCompact_Icc (a := -|R|) (b := |R|)) fun y hy => ?_, d⟩
  · refine contDiff_infty_iff_deriv.2 ⟨fun y => (d y).differentiableAt, ?_⟩
    rw [show deriv (fun y => ∫ x in (-R)..y, ψ x) = ψ from funext fun y => (d y).deriv]; exact h
  · have hy' : |R| < |y| := by
      by_contra hn
      exact hy (abs_le.1 (not_lt.1 hn))
    have yR : R < |y| := (le_abs_self R).trans_lt hy'
    rcases lt_or_ge y 0 with y0 | y0
    · refine intervalIntegral.integral_zero_ae (ae_of_all _ fun x hx => z x ?_)
      rw [abs_of_neg y0] at yR hy'
      have hR' := neg_abs_le R
      rcases le_total (-R) y with a | a
      · linarith
      · rw [Set.uIoc_of_ge a] at hx
        have := hx.2
        rw [le_abs]; right; linarith
    · rw [abs_of_nonneg y0] at yR hy'
      rw [intervalIntegral.integral_eq_integral_of_support_subset, h0]
      intro x hx
      have : |x| < R := by
        by_contra hn
        exact hx (z x (not_lt.1 hn))
      rw [abs_lt] at this
      exact ⟨this.1, by linarith⟩

lemma sh1_q_pos (κ y : ℝ) : 0 < quartL κ y := Real.exp_pos _
lemma sh1_q_smooth (κ : ℝ) : ContDiff ℝ ∞ (quartL κ) := by unfold quartL; fun_prop
lemma sh1_q_deriv (κ y : ℝ) : HasDerivAt (quartL κ) (-(bx_vv * (y ^ 3 + κ * y)) * quartL κ y) y := by
  have h : HasDerivAt (fun y : ℝ => -(8 * Real.pi ^ 2 / 3 * (y ^ 4 / 4 + κ * y ^ 2 / 2))) (-(8 * Real.pi ^ 2 / 3 * ((4 : ℕ) * y ^ (4 - 1) / 4 + κ * ((2 : ℕ) * y ^ (2 - 1)) / 2))) y :=
    ((((hasDerivAt_pow 4 y).div_const 4).add (((hasDerivAt_pow 2 y).const_mul κ).div_const 2)).const_mul _).neg
  refine h.exp.congr_deriv ?_
  unfold quartL bx_vv; push_cast; ring

/-- The cut-off functions. -/
noncomputable def sh1_b (n : ℕ) : ContDiffBump (0 : ℝ) := ⟨n + 1, n + 2, by positivity, by linarith⟩

lemma sh1_b_lim (y : ℝ) : Tendsto (fun n => sh1_b n y) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |y|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ((sh1_b n).one_of_mem_closedBall ?_).symm
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  change |y| ≤ (n : ℝ) + 1
  linarith

section
variable {P : Measure ℝ} [IsProbabilityMeasure P] {κ : ℝ}

/-- `∫ h dP = c ∫ h q` for test functions. -/
lemma sh1_prop (H : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ y, deriv g y ∂P = bx_vv * ∫ y, (y ^ 3 + κ * y) * g y ∂P) :
    ∃ c : ℝ, ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → ∫ y, h y ∂P = c * ∫ y, h y * quartL κ y := by
  set b : ℝ → ℝ := fun y => sh1_b 0 y with hb
  have b1 : ContDiff ℝ ∞ b := (sh1_b 0).contDiff
  have b2 : HasCompactSupport b := (sh1_b 0).hasCompactSupport
  have q1 := sh1_q_smooth κ
  have q0 := sh1_q_pos κ
  have ii : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → Integrable f := fun f a c => a.integrable_of_hasCompactSupport c
  have iP : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → Integrable f P := fun f a c => a.integrable_of_hasCompactSupport c
  have B : 0 < ∫ y, b y * quartL κ y := by
    refine (b1.continuous.mul q1.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero b2.mul_right (fun y => mul_nonneg (sh1_b 0).nonneg (q0 y).le) (x := 0) ?_
    have : b 0 = 1 := (sh1_b 0).one_of_mem_closedBall (Metric.mem_closedBall_self (sh1_b 0).rIn_pos.le)
    change b 0 * quartL κ 0 ≠ 0; rw [this, one_mul]; exact (q0 0).ne'
  refine ⟨(∫ y, b y ∂P) / ∫ y, b y * quartL κ y, fun h h1 h2 => ?_⟩
  set lam := (∫ y, h y * quartL κ y) / ∫ y, b y * quartL κ y with hl
  have s : ContDiff ℝ ∞ fun y => h y - lam * b y := h1.sub (contDiff_const.mul b1)
  have sc : HasCompactSupport fun y => h y - lam * b y := h2.sub (b2.mul_left (f := fun _ => lam))
  obtain ⟨φ, p1, p2, p3⟩ := sh1_prim (ψ := fun y => (h y - lam * b y) * quartL κ y) (s.mul q1) sc.mul_right (by
    have e : ∀ y, (h y - lam * b y) * quartL κ y = h y * quartL κ y - lam * (b y * quartL κ y) := fun y => by ring
    simp only [e]
    rw [integral_sub (ii (fun y => h y * quartL κ y) (h1.continuous.mul q1.continuous) h2.mul_right) ((ii (fun y => b y * quartL κ y) (b1.continuous.mul q1.continuous) b2.mul_right).const_mul _), integral_const_mul, hl, div_mul_cancel₀ _ B.ne', sub_self])
  have g1 : ContDiff ℝ ∞ fun y => φ y * (quartL κ y)⁻¹ := p1.mul (q1.inv fun y => (q0 y).ne')
  have g2 : HasCompactSupport fun y => φ y * (quartL κ y)⁻¹ := p2.mul_right
  have dg : ∀ y, deriv (fun y => φ y * (quartL κ y)⁻¹) y = (h y - lam * b y) + bx_vv * ((y ^ 3 + κ * y) * (φ y * (quartL κ y)⁻¹)) := fun y => by
    have t : HasDerivAt (fun y => φ y * (quartL κ y)⁻¹) _ y := (p3 y).mul ((sh1_q_deriv κ y).inv (q0 y).ne')
    rw [t.deriv]
    have := (q0 y).ne'
    field_simp
  have k := H _ g1 g2
  simp only [dg] at k
  rw [integral_add (iP _ s.continuous sc) ((iP (fun y => (y ^ 3 + κ * y) * (φ y * (quartL κ y)⁻¹)) ((by fun_prop : Continuous fun y : ℝ => y ^ 3 + κ * y).mul g1.continuous) g2.mul_left).const_mul _), integral_const_mul,
    integral_sub (iP _ h1.continuous h2) ((iP _ b1.continuous b2).const_mul _), integral_const_mul] at k
  have : ∫ y, h y ∂P = lam * ∫ y, b y ∂P := by linarith
  rw [this, hl]; ring

/-- The equation for test functions determines the law. -/
theorem sh1_unique (H : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ y, deriv g y ∂P = bx_vv * ∫ y, (y ^ 3 + κ * y) * g y ∂P) : P = quartP κ := by
  obtain ⟨c, hc⟩ := sh1_prop H
  have qi : Integrable (quartL κ) := by
    by_contra hn
    have := quart_pos κ
    rw [integral_undef hn] at this
    exact lt_irrefl _ this
  have q0 := sh1_q_pos κ
  have all : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ y, |f y| ≤ 1) → ∫ y, f y ∂P = c * ∫ y, f y * quartL κ y := fun f f1 f2 => by
    have bb : ∀ (n : ℕ) y, |sh1_b n y| ≤ 1 := fun n y => by rw [abs_of_nonneg (sh1_b n).nonneg]; exact (sh1_b n).le_one
    have bn : ∀ (n : ℕ) y, |sh1_b n y * f y| ≤ 1 := fun n y => by
      rw [abs_mul]; exact (mul_le_mul (bb n y) (f2 y) (abs_nonneg _) zero_le_one).trans (one_mul 1).le
    have fc := f1.continuous
    have bc : ∀ n : ℕ, Continuous fun y => sh1_b n y := fun n => (sh1_b n).continuous
    have l1 : Tendsto (fun n => ∫ y, sh1_b n y * f y ∂P) atTop (𝓝 (∫ y, f y ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ((bc n).mul fc).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ (bn n)) (ae_of_all _ fun y => ?_)
      have := (sh1_b_lim y).mul_const (f y); rwa [one_mul] at this
    have l2 : Tendsto (fun n => ∫ y, sh1_b n y * f y * quartL κ y) atTop (𝓝 (∫ y, f y * quartL κ y)) := by
      refine tendsto_integral_of_dominated_convergence (quartL κ) (fun n => (((bc n).mul fc).mul (sh1_q_smooth κ).continuous).aestronglyMeasurable) qi (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (q0 y)]; exact mul_le_of_le_one_left (q0 y).le (bn n y)
      · have := ((sh1_b_lim y).mul_const (f y)).mul_const (quartL κ y); rwa [one_mul] at this
    refine tendsto_nhds_unique l1 ((l2.const_mul c).congr fun n => ?_)
    exact (hc _ ((sh1_b n).contDiff.mul f1) (sh1_b n).hasCompactSupport.mul_right).symm
  have c1 : c = (∫ y, quartL κ y)⁻¹ := by
    have := all (fun _ => 1) contDiff_const (by simp)
    simp only [integral_const, probReal_univ, one_mul, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  have all' : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ y, |f y| ≤ 1) → ∫ y, f y ∂P = ∫ y, f y ∂quartP κ := fun f f1 f2 => by
    have e : ∫ y, f y ∂quartP κ = meanL κ f := muL_int κ f
    rw [all f f1 f2, e, c1]; unfold meanL; ring
  refine Measure.ext_of_charFun (funext fun r => ?_)
  have key : ∀ Q : Measure ℝ, IsProbabilityMeasure Q → charFun Q r = ((∫ y, Real.cos (r * y) ∂Q : ℝ) : ℂ) + ((∫ y, Real.sin (r * y) ∂Q : ℝ) : ℂ) * Complex.I := fun Q _ => by
    have i1 : Integrable (fun y : ℝ => ((Real.cos (r * y) : ℝ) : ℂ)) Q :=
      ((integrable_const (1:ℝ)).mono' (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).ofReal
    have i2 : Integrable (fun y : ℝ => ((Real.sin (r * y) : ℝ) : ℂ) * Complex.I) Q :=
      ((integrable_const (1:ℝ)).mono' (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).ofReal.mul_const _
    have e : ∀ y : ℝ, Complex.exp (r * y * Complex.I) = ((Real.cos (r * y) : ℝ) : ℂ) + ((Real.sin (r * y) : ℝ) : ℂ) * Complex.I := fun y => by
      rw [← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [charFun_apply_real]
    simp only [e]
    rw [integral_add i1 i2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  rw [key P inferInstance, key (quartP κ) inferInstance, all' (fun y => Real.cos (r * y)) (by fun_prop) fun y => Real.abs_cos_le_one _,
    all' (fun y => Real.sin (r * y)) (by fun_prop) fun y => Real.abs_sin_le_one _]
end

/-- **`sh_SteinQuartic`**: a law whose moments grow like those of a Gaussian law and satisfy all equations is `quartP κ`. -/
theorem sh1_stein_quartic : sh_SteinQuartic := by
  intro P _ κ A h odd eq
  have ex := sh1_exp h
  refine sh1_unique fun g g1 g2 => sh1_test ex (sh1_trig ex fun n => ?_) g1 g2
  rw [integral_const_mul, integral_add (h _).1 ((h _).1.const_mul κ), integral_const_mul]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show 2 * m + 3 = 2 * (m + 1) + 1 by ring, odd, odd]
    rcases m with _ | m
    · simp
    · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, odd]; simp
  · have := eq m
    rw [show 2 * m + 1 + 3 = 2 * m + 4 by ring, show 2 * m + 1 + 1 = 2 * m + 2 by ring, this, Nat.add_sub_cancel]
    have v := bx_vv_pos.ne'
    push_cast; field_simp
end Rg
