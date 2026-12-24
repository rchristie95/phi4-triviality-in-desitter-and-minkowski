module

public import DSTriviality.SrcState
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Three facts on analytic functions in a disc

* `exists_log`: a function without zeros in a disc is `f(0) exp(g)`.
* `ne_zero_of_lim`: a limit of functions without zeros is not zero, if they are bounded and the values at the centre stay away from zero.
* `coef_bound`: if `g(0) = 0` and `Re g ≤ A` in a disc of radius `r`, the `n`-th derivative at the centre is at most `n! 2A / rⁿ`.
-/

@[expose] public section

open Filter Topology Metric Complex

namespace DSTriviality.Src

lemma exists_log {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R)) (h0 : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ DifferentiableOn ℂ g (ball 0 R) ∧ (∀ z ∈ ball (0:ℂ) R, HasDerivAt g (deriv f z / f z) z) ∧ ∀ z ∈ ball (0:ℂ) R, f z = f 0 * exp (g z) := by
  have hd : DifferentiableOn ℂ (deriv f) (ball 0 R) := hf.deriv isOpen_ball
  obtain ⟨g, g0, hg⟩ := ((hd.div hf h0).isExactOn_ball).with_val_at 0 0
  have m0 : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self hR
  refine ⟨g, g0, fun z hz => (hg z hz).differentiableAt.differentiableWithinAt, hg, fun z hz => ?_⟩
  have fd : ∀ z ∈ ball (0:ℂ) R, HasDerivAt f (deriv f z) z := fun z hz => ((hf z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have k : ∀ z ∈ ball (0:ℂ) R, HasDerivAt (fun z => f z * exp (-g z)) 0 z := fun z hz => by
    refine ((fd z hz).mul (hg z hz).neg.cexp).congr_deriv ?_
    have := h0 z hz
    simp only [Pi.div_apply]
    field_simp; ring
  have c := (convex_ball (0:ℂ) R).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := fun z => f z * exp (-g z))
    (fun z hz => (k z hz).differentiableAt.differentiableWithinAt) (fun z hz => by
      rw [fderivWithin_of_isOpen isOpen_ball hz]
      ext; simpa using (k z hz).deriv) hz m0
  simp only [g0, neg_zero, exp_zero, mul_one] at c
  rw [← c, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

lemma ne_zero_of_lim {f : ℕ → ℂ → ℂ} {R M : ℝ} (hR : 1 < R) (hf : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (ball 0 R) ∧ (∀ z ∈ ball (0:ℂ) R, f n z ≠ 0) ∧ ∀ z ∈ ball (0:ℂ) R, ‖f n z‖ ≤ M)
    {a b : ℂ} (a0 : a ≠ 0) (ha : Tendsto (fun n => f n 0) atTop (𝓝 a)) (hb : Tendsto (fun n => f n 1) atTop (𝓝 b)) : b ≠ 0 := by
  have R0 : 0 < R := by linarith
  have an : 0 < ‖a‖ := norm_pos_iff.2 a0
  set A := max 1 (Real.log (2 * M / ‖a‖)) with hA
  have A0 : 0 < A := lt_of_lt_of_le one_pos (le_max_left _ _)
  set L := 2 * A * 1 / (R - 1)
  have low : ∀ᶠ n in atTop, ‖a‖ / 2 * Real.exp (-L) ≤ ‖f n 1‖ := by
    filter_upwards [hf, ha.norm.eventually_const_le (by linarith : ‖a‖ / 2 < ‖a‖)] with n ⟨d, nz, bd⟩ hn
    obtain ⟨g, g0, gd, -, e⟩ := exists_log R0 d nz
    have m1 : (1:ℂ) ∈ ball (0:ℂ) R := by simpa using hR
    have f0 : 0 < ‖f n 0‖ := lt_of_lt_of_le (by positivity) hn
    have re : ∀ z ∈ ball (0:ℂ) R, (g z).re ≤ A := fun z hz => by
      refine le_trans ?_ (le_max_right _ _)
      have h1 := bd z hz
      rw [e z hz, norm_mul, norm_exp] at h1
      have h2 : Real.exp (g z).re ≤ 2 * M / ‖a‖ := by
        rw [le_div_iff₀ an]
        have := mul_le_mul_of_nonneg_right hn (Real.exp_pos (g z).re).le
        linarith
      rw [← Real.log_exp (g z).re]
      exact Real.log_le_log (Real.exp_pos _) h2
    have bc := borelCaratheodory_zero A0 gd re R0 m1 g0
    rw [norm_one] at bc
    rw [e 1 m1, norm_mul, norm_exp]
    refine mul_le_mul hn (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (norm_nonneg _)
    have := abs_le.1 ((abs_re_le_norm (g 1)).trans bc)
    exact this.1
  have := ge_of_tendsto hb.norm low
  intro b0
  rw [b0, norm_zero] at this
  have : 0 < ‖a‖ / 2 * Real.exp (-L) := by positivity
  linarith

open MeasureTheory intervalIntegral in
lemma coef_bound_lt {g : ℂ → ℂ} {r R A : ℝ} (hr : 0 < r) (hR : r < R) (hg : DifferentiableOn ℂ g (ball 0 R)) (g0 : g 0 = 0) (re : ∀ z ∈ ball (0:ℂ) R, (g z).re ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n g 0‖ ≤ n.factorial * (2 * A / r ^ n) := by
  have sub : closedBall (0:ℂ) r ⊆ ball 0 R := closedBall_subset_ball hR
  have dc : DiffContOnCl ℂ g (ball 0 r) := (hg.mono (closure_ball_subset_closedBall.trans sub)).diffContOnCl
  set G : ℝ → ℂ := fun t => g (circleMap 0 r t) with hG
  have mem : ∀ t, circleMap 0 r t ∈ ball (0:ℂ) R := fun t => sub (circleMap_mem_closedBall _ hr.le t)
  have Gc : Continuous G := hg.continuousOn.comp_continuous (continuous_circleMap _ _) mem
  have cm : ∀ t : ℝ, circleMap 0 r t = r * exp (t * I) := fun t => by simp [circleMap]
  have r0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have pi0 := Real.pi_pos
  -- three integrals
  have i1 : ∫ t in (0:ℝ)..2 * Real.pi, G t = 0 := by
    have c := dc.circleIntegral_sub_inv_smul (w := 0) (mem_ball_self hr)
    rw [g0, smul_zero] at c
    simp only [circleIntegral, deriv_circleMap, sub_zero, smul_eq_mul] at c
    have e : ∀ t : ℝ, circleMap 0 r t * I * ((circleMap 0 r t)⁻¹ * g (circleMap 0 r t)) = I * G t := fun t => by
      have : circleMap 0 r t ≠ 0 := by rw [cm]; exact mul_ne_zero r0 (exp_ne_zero _)
      rw [hG]; field_simp
    simp only [e] at c
    rw [intervalIntegral.integral_const_mul] at c
    exact (mul_eq_zero.1 c).resolve_left I_ne_zero
  have i2 : ∫ t in (0:ℝ)..2 * Real.pi, G t * exp (n * (t * I)) = 0 := by
    have dc' : DiffContOnCl ℂ (fun z => z ^ (n - 1) • g z) (ball 0 r) := (by fun_prop : Differentiable ℂ fun z : ℂ => z ^ (n - 1)).diffContOnCl.smul dc
    have c := dc'.circleIntegral_eq_zero hr.le
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul] at c
    have e : ∀ t : ℝ, circleMap 0 r t * I * (circleMap 0 r t ^ (n - 1) * g (circleMap 0 r t)) = I * r ^ n * (G t * exp (n * (t * I))) := fun t => by
      have h1 : circleMap 0 r t * circleMap 0 r t ^ (n - 1) = r ^ n * exp (n * (t * I)) := by
        rw [← pow_succ', Nat.sub_add_cancel hn, cm, mul_pow, exp_natCast_mul]
      calc _ = I * G t * (circleMap 0 r t * circleMap 0 r t ^ (n - 1)) := by rw [hG]; ring
        _ = _ := by rw [h1]; ring
    simp only [e] at c
    rw [intervalIntegral.integral_const_mul] at c
    exact (mul_eq_zero.1 c).resolve_left (mul_ne_zero I_ne_zero (pow_ne_zero _ r0))
  have i3 : ∫ t in (0:ℝ)..2 * Real.pi, G t * exp (-(n * (t * I))) = 2 * Real.pi * r ^ n / n.factorial * iteratedDeriv n g 0 := by
    have c := dc.circleIntegral_one_div_sub_center_pow_smul hr n
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul, sub_zero] at c
    have e : ∀ t : ℝ, circleMap 0 r t * I * (1 / circleMap 0 r t ^ (n + 1) * g (circleMap 0 r t)) = I * ((r:ℂ) ^ n)⁻¹ * (G t * exp (-(n * (t * I)))) := fun t => by
      have h0 : circleMap 0 r t ≠ 0 := by rw [cm]; exact mul_ne_zero r0 (exp_ne_zero _)
      have h1 : circleMap 0 r t * (1 / circleMap 0 r t ^ (n + 1)) = ((r:ℂ) ^ n)⁻¹ * exp (-(n * (t * I))) := by
        rw [exp_neg, exp_natCast_mul, ← mul_inv, ← mul_pow, ← cm, pow_succ]; field_simp
      calc _ = I * G t * (circleMap 0 r t * (1 / circleMap 0 r t ^ (n + 1))) := by rw [hG]; ring
        _ = _ := by rw [h1]; ring
    simp only [e] at c
    rw [intervalIntegral.integral_const_mul] at c
    have rn : (r:ℂ) ^ n ≠ 0 := pow_ne_zero _ r0
    have hI := I_ne_zero
    have : ∫ t in (0:ℝ)..2 * Real.pi, G t * exp (-(n * (t * I))) = (r:ℂ) ^ n * I⁻¹ * (I * ((r:ℂ) ^ n)⁻¹ * ∫ t in (0:ℝ)..2 * Real.pi, G t * exp (-(n * (t * I)))) := by
      generalize (∫ t in (0:ℝ)..2 * Real.pi, G t * exp (-(n * (t * I)))) = Y
      field_simp
    rw [this, c]; field_simp
  have i4 : ∫ t in (0:ℝ)..2 * Real.pi, exp (-(n * (t * I))) = 0 := by
    have : ∀ t : ℝ, exp (-(n * (t * I))) = exp (-(n * I) * t) := fun t => by congr 1; ring
    simp only [this]
    have n0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [integral_exp_mul_complex (neg_ne_zero.2 (mul_ne_zero n0 I_ne_zero))]
    have : -(n * I) * ((2 * Real.pi : ℝ) : ℂ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
    rw [this, exp_int_mul_two_pi_mul_I]; simp
  have cj : ∫ t in (0:ℝ)..2 * Real.pi, (starRingEnd ℂ) (G t) * exp (-(n * (t * I))) = 0 := by
    have : ∀ t : ℝ, (starRingEnd ℂ) (G t) * exp (-(n * (t * I))) = (starRingEnd ℂ) (G t * exp (n * (t * I))) := fun t => by
      rw [map_mul, ← exp_conj]; congr 2; simp
    simp only [this]
    rw [intervalIntegral.integral_of_le (by positivity)] at i2 ⊢
    rw [integral_conj, i2, map_zero]
  have ec : Continuous fun t : ℝ => exp (-(n * (t * I))) := by fun_prop
  have Cc : Continuous fun t => (starRingEnd ℂ) (G t) := continuous_conj.comp Gc
  have all : ∫ t in (0:ℝ)..2 * Real.pi, ((2 * ((G t).re - A) : ℝ) : ℂ) * exp (-(n * (t * I))) = 2 * Real.pi * r ^ n / n.factorial * iteratedDeriv n g 0 := by
    have e : ∀ t : ℝ, ((2 * ((G t).re - A) : ℝ) : ℂ) * exp (-(n * (t * I))) = G t * exp (-(n * (t * I))) + (starRingEnd ℂ) (G t) * exp (-(n * (t * I))) - 2 * A * exp (-(n * (t * I))) := fun t => by
      rw [← add_mul, add_conj]; push_cast; ring
    simp only [e]
    have I1 : IntervalIntegrable (fun t : ℝ => G t * exp (-(n * (t * I)))) volume 0 (2 * Real.pi) := (Gc.mul ec).intervalIntegrable _ _
    have I2 : IntervalIntegrable (fun t : ℝ => (starRingEnd ℂ) (G t) * exp (-(n * (t * I)))) volume 0 (2 * Real.pi) := (Cc.mul ec).intervalIntegrable _ _
    have I3 : IntervalIntegrable (fun t : ℝ => 2 * (A:ℂ) * exp (-(n * (t * I)))) volume 0 (2 * Real.pi) := (continuous_const.mul ec).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (I1.add I2) I3, intervalIntegral.integral_add I1 I2, intervalIntegral.integral_const_mul, i3, cj, i4]
    ring
  have nb : ‖∫ t in (0:ℝ)..2 * Real.pi, ((2 * ((G t).re - A) : ℝ) : ℂ) * exp (-(n * (t * I)))‖ ≤ ∫ t in (0:ℝ)..2 * Real.pi, 2 * (A - (G t).re) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans_eq ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h1 : ‖exp (-(n * (t * I)))‖ = 1 := by rw [norm_exp]; simp
    have h2 := re _ (mem t)
    change ‖((2 * ((G t).re - A) : ℝ) : ℂ) * exp (-(n * (t * I)))‖ = _
    rw [norm_mul, h1, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonpos (by have : (G t).re ≤ A := h2
                                                                              linarith)]
    ring
  have r1 : ∫ t in (0:ℝ)..2 * Real.pi, (G t).re = 0 := by
    have h := intervalIntegral.intervalIntegral_re (𝕜 := ℂ) (μ := volume) (Gc.intervalIntegrable 0 (2 * Real.pi))
    rw [i1] at h
    simpa using h
  have v : ∫ t in (0:ℝ)..2 * Real.pi, 2 * (A - (G t).re) = 4 * Real.pi * A := by
    have I1 : IntervalIntegrable (fun t : ℝ => (G t).re) volume 0 (2 * Real.pi) := (continuous_re.comp Gc).intervalIntegrable _ _
    have I2 : IntervalIntegrable (fun _ : ℝ => A) volume 0 (2 * Real.pi) := continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub I2 I1, intervalIntegral.integral_const]
    rw [r1, smul_eq_mul]; ring
  rw [all, v] at nb
  have f0 : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have rn := pow_pos hr n
  have nn : ‖(2 * Real.pi * r ^ n / n.factorial : ℂ)‖ = 2 * Real.pi * r ^ n / n.factorial := by
    have : (2 * Real.pi * r ^ n / n.factorial : ℂ) = ((2 * Real.pi * r ^ n / n.factorial : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_mul, nn] at nb
  have : ‖iteratedDeriv n g 0‖ = n.factorial / (2 * Real.pi * r ^ n) * (2 * Real.pi * r ^ n / n.factorial * ‖iteratedDeriv n g 0‖) := by field_simp
  rw [this]
  refine (mul_le_mul_of_nonneg_left nb (by positivity)).trans_eq ?_
  field_simp; ring

/-- **The coefficient bound of Borel and Carathéodory.** -/
lemma coef_bound {g : ℂ → ℂ} {R A : ℝ} (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball 0 R)) (g0 : g 0 = 0) (re : ∀ z ∈ ball (0:ℂ) R, (g z).re ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n g 0‖ ≤ n.factorial * (2 * A / R ^ n) := by
  have l : Tendsto (fun r : ℝ => (n.factorial : ℝ) * (2 * A / r ^ n)) (𝓝[<] R) (𝓝 (n.factorial * (2 * A / R ^ n))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact ((continuousAt_const.div (continuousAt_id.pow n) (pow_pos hR n).ne').const_mul _ : ContinuousAt (fun r : ℝ => (n.factorial : ℝ) * (2 * A / r ^ n)) R)
  refine ge_of_tendsto l ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  exact coef_bound_lt hr.1 hr.2 hg g0 re hn

end DSTriviality.Src
