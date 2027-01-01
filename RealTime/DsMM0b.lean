import RealTime.DsMM0a

/-!
# The limit `M² → 0`: closed forms

`J0_eq`: the limit of the difference `FM m b - FM m (-1)` in closed form.  `FM_m1`: the value at `-1`.  `FM_zero`: **the two-point function of a light field**,
`FM m b = 3/(8π² m) + (8π²)⁻¹ (1/(1 - b) - log((1 - b)/2) - 7/3) + o(1)` as `m → 0`.
-/

open MeasureTheory Filter Topology Set

namespace RealTime.DsM

variable {m : ℝ}

/-- A primitive. -/
noncomputable def Gp (a t : ℝ) : ℝ := 2 * (Real.sinh (t / 2) / (a * √(a + 2 * Real.sinh (t / 2) ^ 2)) + √2 * Real.arsinh (√(2 / a) * Real.sinh (t / 2)) - 2 * Real.sinh (t / 2) / √(a + 2 * Real.sinh (t / 2) ^ 2))

lemma Gp_neg (a t : ℝ) : Gp a (-t) = -Gp a t := by
  unfold Gp
  rw [neg_div, Real.sinh_neg, neg_sq, mul_neg, Real.arsinh_neg]; ring

lemma cosh_three (y : ℝ) : Real.cosh (3 * y) = Real.cosh y * (1 + 4 * Real.sinh y ^ 2) := by
  rw [Real.cosh_three_mul, Real.sinh_sq]; ring

lemma Gp_der {a : ℝ} (ha : 0 < a) (t : ℝ) : HasDerivAt (Gp a) (Real.cosh (3 / 2 * t) * (Real.cosh t - (1 - a)) ^ (-(3 / 2) : ℝ)) t := by
  have e : Real.cosh t - (1 - a) = a + 2 * Real.sinh (t / 2) ^ 2 := by rw [cosh_half]; ring
  have p : 0 < a + 2 * Real.sinh (t / 2) ^ 2 := by positivity
  rw [e, pw32 p, show 3 / 2 * t = 3 * (t / 2) by ring, cosh_three]
  have S : HasDerivAt (fun t : ℝ => Real.sinh (t / 2)) (Real.cosh (t / 2) * (1 / 2)) t := ((hasDerivAt_id t).div_const 2).sinh
  have Q : HasDerivAt (fun t : ℝ => √(a + 2 * Real.sinh (t / 2) ^ 2)) (2 * (2 * Real.sinh (t / 2) * (Real.cosh (t / 2) * (1 / 2))) / (2 * √(a + 2 * Real.sinh (t / 2) ^ 2))) t := by
    refine ((((S.pow 2).const_mul 2).const_add a).sqrt p.ne').congr_deriv ?_
    simp
  have A : HasDerivAt (fun t : ℝ => Real.arsinh (√(2 / a) * Real.sinh (t / 2))) ((√(1 + (√(2 / a) * Real.sinh (t / 2)) ^ 2))⁻¹ * (√(2 / a) * (Real.cosh (t / 2) * (1 / 2)))) t := (S.const_mul _).arsinh
  have r0 := Real.sqrt_pos.2 p
  have D := (((S.div (Q.const_mul a) (by positivity)).add (A.const_mul √2)).sub ((S.const_mul 2).div Q r0.ne')).const_mul 2
  refine D.congr_deriv ?_
  have k : √(1 + (√(2 / a) * Real.sinh (t / 2)) ^ 2) = √(a + 2 * Real.sinh (t / 2) ^ 2) / √a := by
    rw [← Real.sqrt_div p.le, mul_pow, Real.sq_sqrt (by positivity)]; congr 1; field_simp
  have k2 : √(2 / a) = √2 / √a := Real.sqrt_div (by norm_num) a
  have a1 := Real.sqrt_pos.2 ha
  have s2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have rr : √(a + 2 * Real.sinh (t / 2) ^ 2) ^ 2 = a + 2 * Real.sinh (t / 2) ^ 2 := Real.sq_sqrt p.le
  rw [k, k2]
  generalize √(a + 2 * Real.sinh (t / 2) ^ 2) = R at *
  generalize Real.sinh (t / 2) = s at *
  generalize Real.cosh (t / 2) = c at *
  generalize √a = q at *
  have x1 : √2 * ((R / q)⁻¹ * (√2 / q * (c * (1 / 2)))) = c / R := by
    field_simp; linear_combination c * s2
  rw [x1]
  field_simp
  have : s ^ 2 = (R ^ 2 - a) / 2 := by linarith
  simp only [this]; ring

/-- The limit of the primitive at infinity. -/
lemma Gp_top {a : ℝ} (ha : 0 < a) : Tendsto (fun t => Gp a t - Gp 2 t) atTop (𝓝 (√2 * (1 / a - 1 / 2 + Real.log (2 / a)))) := by
  have sT : Tendsto (fun t : ℝ => Real.sinh (t / 2)) atTop atTop := sinh_top.comp (tendsto_id.atTop_div_const two_pos)
  -- with `x = 1/sinh (t/2)`
  have xT : Tendsto (fun t : ℝ => (Real.sinh (t / 2))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp sT
  set φ : ℝ → ℝ → ℝ := fun a x => 1 / √(a * x ^ 2 + 2) with hφ
  have cφ : ∀ a, 0 ≤ a → Tendsto (φ a) (𝓝 0) (𝓝 (1 / √2)) := fun a h => by
    have c : Continuous (φ a) := continuous_const.div (by fun_prop) fun x => (Real.sqrt_pos.2 (by positivity)).ne'
    have := c.tendsto 0
    simpa [hφ] using this
  have sub : ∀ a, 0 < a → ∀ s : ℝ, 0 < s → s / √(a + 2 * s ^ 2) = φ a s⁻¹ := fun a h s hs => by
    have : a * s⁻¹ ^ 2 + 2 = (a + 2 * s ^ 2) / s ^ 2 := by field_simp
    simp only [hφ]
    rw [this, Real.sqrt_div (by positivity), Real.sqrt_sq hs.le, one_div_div]
  set ψ : ℝ → ℝ := fun x => Real.log ((√(2 / a) + √(x ^ 2 + 2 / a)) / (1 + √(x ^ 2 + 1))) with hψ
  have cψ : Tendsto ψ (𝓝 0) (𝓝 (Real.log √(2 / a))) := by
    have c : ContinuousAt ψ 0 := by
      have c1 : Continuous fun x : ℝ => √(2 / a) + √(x ^ 2 + 2 / a) := by fun_prop
      have c2 : Continuous fun x : ℝ => 1 + √(x ^ 2 + 1) := by fun_prop
      have p3 : 0 < √(2 / a) := Real.sqrt_pos.2 (by positivity)
      exact ContinuousAt.log (c1.continuousAt.div c2.continuousAt (by positivity)) (by positivity)
    have := c.tendsto
    have e : ψ 0 = Real.log √(2 / a) := by
      simp only [hψ]; congr 1; norm_num
    rwa [e] at this
  have ars : ∀ s : ℝ, 0 < s → Real.arsinh (√(2 / a) * s) - Real.arsinh s = ψ s⁻¹ := fun s hs => by
    have e1 : √(1 + (√(2 / a) * s) ^ 2) = s * √(s⁻¹ ^ 2 + 2 / a) := by
      rw [show 1 + (√(2 / a) * s) ^ 2 = s ^ 2 * (s⁻¹ ^ 2 + 2 / a) by rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
    have e2 : √(1 + s ^ 2) = s * √(s⁻¹ ^ 2 + 1) := by
      rw [show 1 + s ^ 2 = s ^ 2 * (s⁻¹ ^ 2 + 1) by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
    have p1 : 0 < √(s⁻¹ ^ 2 + 2 / a) := Real.sqrt_pos.2 (by positivity)
    have p2 : 0 < √(s⁻¹ ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
    have p3 : 0 < √(2 / a) := Real.sqrt_pos.2 (by positivity)
    unfold Real.arsinh
    rw [e1, e2, ← Real.log_div (by positivity) (by positivity)]
    simp only [hψ]; congr 1; field_simp
  have T := ((((cφ a ha.le).comp xT).mul_const (1 / a - 2)).sub (((cφ 2 two_pos.le).comp xT).mul_const (1 / 2 - 2))).add ((cψ.comp xT).const_mul √2) |>.const_mul 2
  have v : 2 * (1 / √2 * (1 / a - 2) - 1 / √2 * (1 / 2 - 2) + √2 * Real.log √(2 / a)) = √2 * (1 / a - 1 / 2 + Real.log (2 / a)) := by
    have s2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have : 1 / √2 = √2 / 2 := by field_simp; linarith
    rw [Real.log_sqrt (by positivity), this]; ring
  rw [v] at T
  refine T.congr' ?_
  filter_upwards [sT.eventually_gt_atTop 0] with t ht
  simp only [Function.comp]
  rw [← sub a ha _ ht, ← sub 2 two_pos _ ht, ← ars _ ht]
  unfold Gp
  rw [div_self two_ne_zero, Real.sqrt_one, one_mul]
  field_simp; ring

/-- **The limit at real points.** -/
theorem J0_real {b : ℝ} (hb : b < 1) : J0 b = ((2 * √2 * (1 / (1 - b) - 1 / 2 + Real.log (2 / (1 - b))) : ℝ) : ℂ) := by
  have ha : 0 < 1 - b := by linarith
  have D : ∀ t, HasDerivAt (fun t => Gp (1 - b) t - Gp 2 t) (Real.cosh (3 / 2 * t) * ((Real.cosh t - b) ^ (-(3 / 2) : ℝ) - (Real.cosh t - (-1)) ^ (-(3 / 2) : ℝ))) t := fun t => by
    have d1 := Gp_der ha t
    have d2 := Gp_der two_pos t
    rw [show 1 - (1 - b) = b by ring] at d1
    rw [show (1 : ℝ) - 2 = -1 by norm_num] at d2
    exact (d1.sub d2).congr_deriv (by ring)
  have e : ∀ t : ℝ, (Real.cosh (3 / 2 * t) : ℂ) * j0 b t = ((Real.cosh (3 / 2 * t) * ((Real.cosh t - b) ^ (-(3 / 2) : ℝ) - (Real.cosh t - (-1)) ^ (-(3 / 2) : ℝ)) : ℝ) : ℂ) := fun t => by
    have c1 := Real.one_le_cosh t
    unfold j0
    rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_cpow (by linarith), Complex.ofReal_cpow (by linarith)]; push_cast; rfl
  obtain ⟨R, R0, C, sub, H⟩ := j0_bd (real_Cut hb)
  have I : Integrable fun t : ℝ => Real.cosh (3 / 2 * t) * ((Real.cosh t - b) ^ (-(3 / 2) : ℝ) - (Real.cosh t - (-1)) ^ (-(3 / 2) : ℝ)) := by
    have i : Integrable fun t : ℝ => (Real.cosh (3 / 2 * t) : ℂ) * j0 b t := by
      refine (j0_dom C).mono' ((by fun_prop : Continuous fun t : ℝ => (Real.cosh (3 / 2 * t) : ℂ)).mul (j0_cont (real_Cut hb))).aestronglyMeasurable (ae_of_all _ fun t => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (H b (Metric.mem_ball_self R0) t) (Real.cosh_pos _).le
    simp only [e] at i
    exact i.re.congr (ae_of_all _ fun t => Complex.ofReal_re _)
  have t1 := Gp_top ha
  have t2 : Tendsto (fun t => Gp (1 - b) t - Gp 2 t) atBot (𝓝 (-(√2 * (1 / (1 - b) - 1 / 2 + Real.log (2 / (1 - b)))))) := by
    refine ((t1.comp tendsto_neg_atBot_atTop).neg).congr fun t => ?_
    simp only [Function.comp]; rw [Gp_neg, Gp_neg]; ring
  unfold J0
  simp only [e]
  rw [integral_complex_ofReal, integral_of_hasDerivAt_of_tendsto D I t2 t1]; congr 1; ring

end RealTime.DsM
