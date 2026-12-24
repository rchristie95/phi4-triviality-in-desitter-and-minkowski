module

public import DSTriviality.LightLim

/-!
# The properties `IsGreen Δ` determine the function

`green_unique`: two functions with the properties `IsGreen Δ`, one of them positive, agree at all distances `d > 0`.  With `greenA_pos` this shows that `greenA α` is the only function with the properties `IsGreen (α + 1)`, for every `α > -1/2`.

The quotient `u/v` of two solutions has the derivative `W/(sinh³ v²)` with a constant `W`.  The conditions at infinity say that `exp((3 - 2Δ) d) (u/v - l) → 0` for a constant `l`, which is impossible for `W ≠ 0`.  So `u/v` is constant, and the
condition at `d → 0` gives the constant `1`.
-/

@[expose] public section

open Filter Topology Set
open DSTriviality DSTriviality.PhiFour Light

namespace FlatTriviality

/-- **Uniqueness.** -/
theorem green_unique {Δ : ℝ} {g v : ℝ → ℝ} (hg : IsGreen Δ g) (hv : IsGreen Δ v) (vp : ∀ d, 0 < d → 0 < v (Real.cosh d)) (d : ℝ) (hd : 0 < d) : g (Real.cosh d) = v (Real.cosh d) := by
  obtain ⟨⟨u', u'', H⟩, u0, c, -, u1, u2⟩ := hg
  obtain ⟨⟨v', v'', K⟩, v0, b, b0, v1, v2⟩ := hv
  have sp : ∀ d : ℝ, 0 < d → 0 < Real.sinh d := fun d hd => Real.sinh_pos_iff.2 hd
  -- the Wronskian
  obtain ⟨W, hW⟩ := const_on (f := fun d => (u' d * v (Real.cosh d) - g (Real.cosh d) * v' d) * Real.sinh d ^ 3) fun d hd => by
    obtain ⟨a1, a2, a3⟩ := H d hd
    obtain ⟨b1, b2, b3⟩ := K d hd
    have s0 := sp d hd
    refine (((a2.mul b1).sub (a1.mul b2)).mul ((Real.hasDerivAt_sinh d).pow 3)).congr_deriv ?_
    have e1 : u'' d = Δ * (Δ - 3) * g (Real.cosh d) - 3 * (Real.cosh d / Real.sinh d) * u' d := by linarith
    have e2 : v'' d = Δ * (Δ - 3) * v (Real.cosh d) - 3 * (Real.cosh d / Real.sinh d) * v' d := by linarith
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    rw [e1, e2]; push_cast; field_simp; ring
  set r : ℝ → ℝ := fun d => g (Real.cosh d) / v (Real.cosh d) with hr
  have rd : ∀ d, 0 < d → HasDerivAt r (W / (Real.sinh d ^ 3 * v (Real.cosh d) ^ 2)) d := fun d hd => by
    refine ((H d hd).1.div (K d hd).1 (vp d hd).ne').congr_deriv ?_
    have := sp d hd
    have := vp d hd
    rw [← hW d hd]; field_simp
  set k := 3 - 2 * Δ with hk
  have ex : ∀ x : ℝ, Real.exp (Δ * x) * Real.exp (-(Δ * x)) = 1 := fun x => by rw [← Real.exp_add]; simp
  -- the quotient at infinity
  have q0 : Tendsto (fun d => Real.exp (k * d) * (r d - c / b)) atTop (𝓝 0) := by
    have t := (u2.sub (v2.const_mul (c / b))).div v1 b0.ne'
    rw [mul_zero, sub_zero, zero_div] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    have := vp d hd
    have e : Real.exp ((3 - Δ) * d) = Real.exp (k * d) * Real.exp (Δ * d) := by rw [← Real.exp_add]; congr 1; rw [hk]; ring
    have := Real.exp_pos (Δ * d)
    simp only [hr, Pi.div_apply]
    rw [e]; field_simp; ring
  have W0 : W = 0 := by
    by_contra W0
    have q1 : Tendsto (fun d => Real.exp (k * d) * (r (d + 1) - r d)) atTop (𝓝 0) := by
      have a := ((q0.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_id)).const_mul (Real.exp (-k))).sub q0
      rw [mul_zero, sub_zero] at a
      refine a.congr fun d => ?_
      simp only [Function.comp, id]
      rw [← mul_assoc, ← Real.exp_add, show -k + k * (d + 1) = k * d by ring]; ring
    set m := |W| * Real.exp (-|k|) / (2 * b) ^ 2 with hm
    have m0 : 0 < m := by have := abs_pos.2 W0; positivity
    have ev := v1.eventually_le_const (show b < 2 * b by linarith)
    obtain ⟨D, hD⟩ := eventually_atTop.1 ev
    have low : ∀ᶠ d in atTop, m ≤ |Real.exp (k * d) * (r (d + 1) - r d)| := by
      filter_upwards [eventually_ge_atTop D, eventually_gt_atTop 0] with d d1 d2
      obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope r (fun d => W / (Real.sinh d ^ 3 * v (Real.cosh d) ^ 2)) (lt_add_one d)
        (fun y hy => (rd y (d2.trans_le hy.1)).continuousAt.continuousWithinAt) fun y hy => rd y (d2.trans hy.1)
      rw [add_sub_cancel_left, div_one] at e
      have x0 : 0 < x := d2.trans hx.1
      have s0 := sp x x0
      have p0 := vp x x0
      rw [← e, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos (by positivity : 0 < Real.sinh x ^ 3 * v (Real.cosh x) ^ 2), hm, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have s1 : Real.sinh x ^ 3 ≤ Real.exp (3 * x) := by
        have : Real.sinh x ≤ Real.exp x := by rw [Real.sinh_eq]; have := Real.exp_pos x; have := Real.exp_pos (-x); linarith
        have := pow_le_pow_left₀ s0.le this 3
        rwa [← Real.exp_natCast_mul] at this
      have w1 : (Real.exp (Δ * x) * v (Real.cosh x)) ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left₀ (by positivity) (hD x (d1.trans hx.1.le)) 2
      have w2 : v (Real.cosh x) ^ 2 ≤ Real.exp (-(2 * Δ * x)) * (2 * b) ^ 2 := by
        have := mul_le_mul_of_nonneg_left w1 (Real.exp_pos (-(2 * Δ * x))).le
        rw [mul_pow, ← mul_assoc, sq (Real.exp (Δ * x)), ← Real.exp_add, ← Real.exp_add, show -(2 * Δ * x) + (Δ * x + Δ * x) = 0 by ring, Real.exp_zero, one_mul] at this
        exact this
      have w3 : Real.exp (-|k|) * (Real.exp (3 * x) * Real.exp (-(2 * Δ * x))) ≤ Real.exp (k * d) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have a : k * (x - d) ≤ |k| := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg k) (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
        have b' : 3 * x + -(2 * Δ * x) = k * x := by rw [hk]; ring
        rw [b']; linarith
      calc |W| * Real.exp (-|k|) * (Real.sinh x ^ 3 * v (Real.cosh x) ^ 2)
          ≤ |W| * Real.exp (-|k|) * (Real.exp (3 * x) * (Real.exp (-(2 * Δ * x)) * (2 * b) ^ 2)) := by gcongr
        _ = |W| * (Real.exp (-|k|) * (Real.exp (3 * x) * Real.exp (-(2 * Δ * x)))) * (2 * b) ^ 2 := by ring
        _ ≤ |W| * Real.exp (k * d) * (2 * b) ^ 2 := by gcongr
        _ = _ := by ring
    have := q1.abs
    rw [abs_zero] at this
    exact absurd (ge_of_tendsto this low) (not_le.2 m0)
  -- the quotient is constant
  obtain ⟨A, hA⟩ := const_on (f := r) fun d hd => by have := rd d hd; rwa [W0, zero_div] at this
  have A1 : A = 1 := by
    have t := u0.div v0 (by positivity)
    rw [div_self (by positivity)] at t
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun d (hd : 0 < d) => ?_)) t
    have := vp d hd
    rw [← hA d hd]; simp only [hr, Pi.div_apply]; field_simp
  have := hA d hd
  rw [A1] at this
  exact (div_eq_one_iff_eq (vp d hd).ne').1 this

lemma greenA_pos {α : ℝ} (hα : -(1 / 2) < α) {c : ℝ} (hc : 1 < c) : 0 < greenA α c := by
  have α1 : -1 < α := by linarith
  have q0 : 0 < 1 + α := by linarith
  have A0 := Ap_nn hα q0
  have B0 := Bp_nn q0
  have Q0 : ∀ s ∈ Icc (-1:ℝ) 1, 0 < 2 * c - 2 * 1 * s := fun s hs => by linarith [hs.2]
  have low : ∀ s ∈ Icc (-1:ℝ) 1, Ap α (1 + α) * (2 * c + 2) ^ (-(1 + α)) ≤ jd α (1 + α) (2 * c) 1 s := fun s hs => by
    have a : (2 * c + 2) ^ (-(1 + α)) ≤ qp (2 * c) 1 (1 + α) s := Real.rpow_le_rpow_of_nonpos (Q0 s hs) (by linarith [hs.1]) (by linarith)
    have b : 0 ≤ qp (2 * c) 1 (1 + α + 2) s := Real.rpow_nonneg (Q0 s hs).le _
    have e : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    unfold jd
    exact (mul_le_mul_of_nonneg_left a A0.le).trans (le_add_of_nonneg_right (by positivity))
  have := avs_mono α1 (g := fun _ => Ap α (1 + α) * (2 * c + 2) ^ (-(1 + α))) continuousOn_const (jd_cont (α := α) (p := 1 + α) Q0) low
  rw [avs_const] at this
  have t := tw_pos α1
  have p := Real.rpow_pos_of_pos (by linarith : 0 < 2 * c + 2) (-(1 + α))
  have l := L1_pos α1
  have F : 0 < FL α (1 + α) (2 * c) 1 := lt_of_lt_of_le (by positivity) this
  have := Real.pi_pos
  unfold greenA; positivity

/-- **The covariance of the free field with `Δ = α + 1`, for every `α > -1/2`**: `greenA α` has the properties `IsGreen (α + 1)`, and no other function of the distance has them.  With `weak_free_all` this identifies the limit. -/
theorem greenA_only {α : ℝ} (hα : -(1 / 2) < α) : IsGreen (α + 1) (greenA α) ∧ ∀ g, IsGreen (α + 1) g → ∀ d, 0 < d → g (Real.cosh d) = greenA α (Real.cosh d) :=
  ⟨is_greenA hα, fun _ h d hd => green_unique h (is_greenA hα) (fun _ hx => greenA_pos hα (Real.one_lt_cosh.2 hx.ne')) d hd⟩

/-- For `α = 0` and `α = 1` it is the elementary function of `StatementAdS3.lean`. -/
theorem greenA_zero_one (d : ℝ) (hd : 0 < d) : greenA 0 (Real.cosh d) = green1 (Real.cosh d) ∧ greenA 1 (Real.cosh d) = green2 (Real.cosh d) :=
  ⟨uniq1 (by simpa using is_greenA (α := 0) (by norm_num)) d hd, uniq2 (by have := is_greenA (α := 1) (by norm_num); norm_num at this; exact this) d hd⟩

end FlatTriviality
