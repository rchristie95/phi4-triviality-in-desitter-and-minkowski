import DSTriviality.QuarticLimit

/-!
# The function `c(κ)` of (ckappa), Section `sec:three` of `small_coupling_revised.tex`

`⟨·⟩_c = qav V c` is the mean with density `∝ exp[-V y⁴/4 - c y²/2]`; the text has `c = v κ`, `V = v`.
* `Rg.lat_c_deriv` : `(d/dc) ⟨y²⟩_c = -½ (⟨y⁴⟩_c - ⟨y²⟩_c²)`; with `c = v κ` this is the formula
  `(d/dκ)⟨y²⟩_κ = -(v/2) Var_κ(y²)` of the text (`Rg.lat_c_deriv_kappa`). `Rg.lat_c_var_pos` : the variance
  is positive.
* `Rg.lat_c_cont` : `⟨y²⟩_c` is continuous in `c`. (Strictly decreasing: `DSTriviality.PhiFour.qav_anti`.)
* `Rg.lat_c_top` : `⟨y²⟩_c → ∞` as `c → -∞`.
* `Rg.lat_c_zero` : `0 ≤ ⟨y²⟩_c ≤ 1/c` for `c > 0`, so `⟨y²⟩_c → 0` as `c → ∞`.
Nothing is assumed besides `V > 0`.
-/

open MeasureTheory Filter Topology Set
open DSTriviality DSTriviality.PhiFour DSTriviality.QuarticLaw

namespace Rg

variable {V : ℝ}

theorem lat_c_int (hV : 0 < V) (c : ℝ) (k : ℕ) : Integrable fun y : ℝ => y ^ k * q V c y :=
  q_int hV c (by fun_prop) (gr_pow k)

theorem lat_c_mom_deriv (hV : 0 < V) (k : ℕ) (c : ℝ) :
    HasDerivAt (fun c => ∫ y : ℝ, y ^ (2 * k) * q V c y) (-(1 / 2) * ∫ y : ℝ, y ^ (2 * k + 2) * q V c y) c := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ)) (𝕜 := ℝ)
    (F := fun c y => y ^ (2 * k) * q V c y) (F' := fun c y => -(1 / 2) * (y ^ (2 * k + 2) * q V c y)) (x₀ := c)
    (bound := fun y => y ^ (2 * k + 2) * q V (c - 1) y) (Ioi_mem_nhds (show c - 1 < c by linarith))
    (Eventually.of_forall fun s => (lat_c_int hV s _).aestronglyMeasurable) (lat_c_int hV c _)
    ((lat_c_int hV c _).const_mul _).aestronglyMeasurable
    (Eventually.of_forall fun y s hs => by
      have hs : c - 1 < s := hs
      have p : 0 ≤ y ^ (2 * k + 2) := by
        rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]; positivity
      have q0 := q_pos V s y
      have le : q V s y ≤ q V (c - 1) y := by
        unfold q
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_nonneg (sub_nonneg.2 hs.le) (sq_nonneg y)]
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg p q0.le)]
      have n : ‖(-(1 / 2) : ℝ)‖ = 1 / 2 := by norm_num
      rw [n]
      have := mul_le_mul_of_nonneg_left le p
      have := mul_nonneg p q0.le
      linarith)
    (lat_c_int hV (c - 1) _)
    (Eventually.of_forall fun y s _ => by
      have e : HasDerivAt (fun c => q V c y) (q V s y * (-(1 / 2 * y ^ 2))) s := by
        unfold q
        have := (((hasDerivAt_id s).div_const 2).mul_const (y ^ 2)).const_sub (-(V / 4 * y ^ 4))
        exact this.exp
      convert e.const_mul (y ^ (2 * k)) using 1
      ring)).2
  rw [integral_const_mul] at h
  exact h

/-- `(d/dc) ⟨y²⟩_c = -½ Var_c(y²)`. -/
theorem lat_c_deriv (hV : 0 < V) (c : ℝ) :
    HasDerivAt (fun c => qav V c fun y => y ^ 2)
      (-(1 / 2) * (qav V c (fun y => y ^ 4) - qav V c (fun y => y ^ 2) ^ 2)) c := by
  have h0 := lat_c_mom_deriv hV 0 c
  have h1 := lat_c_mom_deriv hV 1 c
  simp only [mul_zero, pow_zero, one_mul, mul_one, zero_add, Nat.reduceAdd] at h0 h1
  have Z := (q_tot hV c).ne'
  convert h1.div h0 Z using 1
  · rfl
  · simp only [qav]
    field_simp
    ring

/-- The formula of the text, `c = v κ`. -/
theorem lat_c_deriv_kappa (hV : 0 < V) (κ : ℝ) :
    HasDerivAt (fun κ => qav V (V * κ) fun y => y ^ 2)
      (-(V / 2) * (qav V (V * κ) (fun y => y ^ 4) - qav V (V * κ) (fun y => y ^ 2) ^ 2)) κ := by
  have h := (lat_c_deriv hV (V * κ)).comp κ ((hasDerivAt_id κ).const_mul V)
  convert h using 1
  · rfl
  · ring

theorem lat_c_cont (hV : 0 < V) : Continuous fun c => qav V c fun y => y ^ 2 :=
  continuous_iff_continuousAt.2 fun c => (lat_c_deriv hV c).continuousAt

/-- `Var_c(y²) > 0`. -/
theorem lat_c_var_pos (hV : 0 < V) (c : ℝ) :
    0 < qav V c (fun y => y ^ 4) - qav V c (fun y => y ^ 2) ^ 2 := by
  have Z := q_tot hV c
  set m := qav V c fun y => y ^ 2 with hm
  have i0 := q_int1 hV c
  have i2 := lat_c_int hV c 2
  have i4 := lat_c_int hV c 4
  have em : ∫ y, y ^ 2 * q V c y = m * ∫ y, q V c y := by rw [hm, qav, div_mul_cancel₀ _ Z.ne']
  have e : ∀ y : ℝ, (y ^ 2 - m) ^ 2 * q V c y = y ^ 4 * q V c y - 2 * m * (y ^ 2 * q V c y) + m ^ 2 * q V c y :=
    fun y => by ring
  have i : Integrable fun y : ℝ => (y ^ 2 - m) ^ 2 * q V c y := by
    simp only [e]; exact (i4.sub (i2.const_mul _)).add (i0.const_mul _)
  have v : ∫ y, (y ^ 2 - m) ^ 2 * q V c y = (qav V c (fun y => y ^ 4) - m ^ 2) * ∫ y, q V c y := by
    simp only [e]
    have j : Integrable fun y : ℝ => y ^ 4 * q V c y - 2 * m * (y ^ 2 * q V c y) := i4.sub (i2.const_mul _)
    rw [integral_add j (i0.const_mul _), integral_sub i4 (i2.const_mul _), integral_const_mul,
      integral_const_mul, em, qav, sub_mul, div_mul_cancel₀ _ Z.ne']
    ring
  have pos : 0 < ∫ y, (y ^ 2 - m) ^ 2 * q V c y := by
    have nn : ∀ y : ℝ, 0 ≤ (y ^ 2 - m) ^ 2 * q V c y := fun y => mul_nonneg (sq_nonneg _) (q_pos V c y).le
    rw [integral_pos_iff_support_of_nonneg nn i]
    refine IsOpen.measure_pos volume ?_ ?_
    · exact (show Continuous fun y : ℝ => (y ^ 2 - m) ^ 2 * q V c y by fun_prop).isOpen_support
    · refine ⟨1 + |m|, ?_⟩
      rw [Function.mem_support]
      refine mul_ne_zero (pow_ne_zero 2 ?_) (q_pos V c _).ne'
      nlinarith [abs_nonneg m, le_abs_self m, sq_nonneg |m|]
  rw [v] at pos
  exact pos_of_mul_pos_left pos Z.le

/-- `c ⟨y²⟩_c ≤ 1`. -/
theorem lat_c_le (hV : 0 < V) {c : ℝ} (hc : 0 < c) :
    0 ≤ (qav V c fun y => y ^ 2) ∧ (qav V c fun y => y ^ 2) ≤ 1 / c := by
  have Z := q_tot hV c
  have i0 := q_int1 hV c
  have i1 := lat_c_int hV c 1
  have i2 := lat_c_int hV c 2
  have i4 := lat_c_int hV c 4
  have n2 : 0 ≤ ∫ y, y ^ 2 * q V c y := integral_nonneg fun y => mul_nonneg (sq_nonneg _) (q_pos V c y).le
  have n4 : 0 ≤ ∫ y, y ^ 4 * q V c y :=
    integral_nonneg fun y => mul_nonneg (by positivity) (q_pos V c y).le
  refine ⟨div_nonneg n2 Z.le, ?_⟩
  have e : ∀ y : ℝ, HasDerivAt (fun y => y ^ 1 * q V c y)
      (q V c y - V * (y ^ 4 * q V c y) - c * (y ^ 2 * q V c y)) y := by
    intro y
    have h1 : HasDerivAt (fun y => q V c y) (q V c y * (-(V / 4 * (4 * y ^ 3)) - c / 2 * (2 * y))) y := by
      unfold q
      have a := (((hasDerivAt_pow 4 y).const_mul (V / 4)).neg.sub ((hasDerivAt_pow 2 y).const_mul (c / 2))).exp
      convert a using 1
      norm_num
    have := (hasDerivAt_pow 1 y).mul h1
    convert this using 1
    norm_num; ring
  have j : Integrable fun y : ℝ => q V c y - V * (y ^ 4 * q V c y) := i0.sub (i4.const_mul _)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable e (j.sub (i2.const_mul _)) i1
  rw [integral_sub j (i2.const_mul _), integral_sub i0 (i4.const_mul _), integral_const_mul,
    integral_const_mul] at h
  rw [qav, div_le_div_iff₀ Z hc]
  have := mul_nonneg hV.le n4
  linarith

theorem lat_c_zero (hV : 0 < V) : Tendsto (fun c => qav V c fun y => y ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun c : ℝ => 1 / c) atTop (𝓝 0))
  · filter_upwards [eventually_gt_atTop 0] with c hc using (lat_c_le hV hc).1
  · filter_upwards [eventually_gt_atTop 0] with c hc using (lat_c_le hV hc).2

theorem lat_c_top (hV : 0 < V) : Tendsto (fun c => qav V c fun y => y ^ 2) atBot atTop := by
  refine tendsto_atTop.2 fun A => ?_
  -- it is enough to have `⟨y²⟩ ≥ B²/2` for large `B`
  set B := 1 + |A| with hB
  have B1 : 1 ≤ B := by have := abs_nonneg A; linarith
  have BA : A ≤ B ^ 2 / 2 := by
    have := le_abs_self A; have := abs_nonneg A; nlinarith
  set K := 2 * (2 * B) * Real.exp (V / 4 * (B + 2) ^ 4) with hK
  have sm : ∀ᶠ c : ℝ in atBot, K * Real.exp (c / 2) ≤ 1 := by
    have : Tendsto (fun c : ℝ => K * Real.exp (c / 2)) atBot (𝓝 (K * 0)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const two_pos)).const_mul K
    rw [mul_zero] at this
    exact this.eventually_le_const one_pos
  filter_upwards [sm, eventually_le_atBot 0] with c hc c0
  refine BA.trans ?_
  have Z := q_tot hV c
  have i0 := q_int1 hV c
  have i2 := lat_c_int hV c 2
  set N := ∫ y in Icc (-B) B, q V c y with hN
  -- the inner part
  have n1 : N ≤ 2 * B * Real.exp (-c * B ^ 2 / 2) := by
    have := setIntegral_mono_on (s := Icc (-B) B) (g := fun _ => Real.exp (-c * B ^ 2 / 2)) i0.integrableOn
      (integrableOn_const (by simp)) measurableSet_Icc fun y hy => by
        unfold q
        refine Real.exp_le_exp.2 ?_
        have h1 : y ^ 2 ≤ B ^ 2 := by
          have := abs_le.2 hy
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
        have h2 : 0 ≤ V / 4 * y ^ 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ -c / 2 by linarith)]
    refine this.trans (le_of_eq ?_)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
  -- the outer part
  have n2 : Real.exp (-(V / 4 * (B + 2) ^ 4)) * Real.exp (-c * (B ^ 2 + 1) / 2) ≤ ∫ y, q V c y := by
    have h1 : ∫ y in Icc (B + 1) (B + 2), Real.exp (-(V / 4 * (B + 2) ^ 4)) * Real.exp (-c * (B ^ 2 + 1) / 2)
        ≤ ∫ y in Icc (B + 1) (B + 2), q V c y := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) i0.integrableOn measurableSet_Icc fun y hy => ?_
      unfold q
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have y0 : 0 ≤ y := by linarith [hy.1]
      have h1 : y ^ 4 ≤ (B + 2) ^ 4 := pow_le_pow_left₀ y0 hy.2 4
      have h2 : B ^ 2 + 1 ≤ y ^ 2 := by nlinarith [hy.1]
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ V / 4 by positivity)
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ -c / 2 by linarith)
      linarith
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)] at h1
    have h2 := setIntegral_le_integral (s := Icc (B + 1) (B + 2)) i0 (ae_of_all _ fun y => (q_pos V c y).le)
    norm_num at h1
    norm_num
    linarith
  have hNZ : 2 * N ≤ ∫ y, q V c y := by
    refine le_trans ?_ n2
    have e : 2 * (2 * B * Real.exp (-c * B ^ 2 / 2)) = (K * Real.exp (c / 2)) *
        (Real.exp (-(V / 4 * (B + 2) ^ 4)) * Real.exp (-c * (B ^ 2 + 1) / 2)) := by
      have a : Real.exp (-c * B ^ 2 / 2) = Real.exp (V / 4 * (B + 2) ^ 4) * Real.exp (c / 2) *
          (Real.exp (-(V / 4 * (B + 2) ^ 4)) * Real.exp (-c * (B ^ 2 + 1) / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [a, hK]; ring
    calc 2 * N ≤ 2 * (2 * B * Real.exp (-c * B ^ 2 / 2)) := by linarith
      _ = _ := e
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := one_mul _
  -- `y² ≥ B² - B² 1_(|y| ≤ B)`
  have low : B ^ 2 * (∫ y, q V c y) - B ^ 2 * N ≤ ∫ y, y ^ 2 * q V c y := by
    rw [hN, ← integral_indicator measurableSet_Icc, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i0.const_mul _) ((i0.indicator measurableSet_Icc).const_mul _)]
    refine integral_mono ((i0.const_mul _).sub ((i0.indicator measurableSet_Icc).const_mul _)) i2 fun y => ?_
    have q0 := (q_pos V c y).le
    by_cases hy : y ∈ Icc (-B) B
    · rw [indicator_of_mem hy, sub_self]; positivity
    · rw [indicator_of_notMem hy, mul_zero, sub_zero]
      refine mul_le_mul_of_nonneg_right ?_ q0
      have : B < |y| := by
        by_contra h; exact hy (abs_le.1 (not_lt.1 h))
      rw [← sq_abs y]; exact pow_le_pow_left₀ (by linarith) this.le 2
  rw [qav, le_div_iff₀ Z]
  nlinarith [mul_le_mul_of_nonneg_left hNZ (sq_nonneg B)]

end Rg
