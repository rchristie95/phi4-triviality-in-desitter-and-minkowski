module

public import DSTriviality.CumReal
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# From generating functions with positive arguments to characteristic functions

`vit`: bounded holomorphic functions in a disc that tend to zero on a radius tend to zero in the disc (a case of Vitali's theorem).
`gauss_char`: if `log ⟨exp(φ(u k + v l))⟩` is, for all `u, v ≥ 0`, a linear form plus a quadratic form that converges, the characteristic function of `φ(k - l)`, centred, converges to that of a Gaussian law.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Complex

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

/-- One step of the expansion at the centre. -/
lemma vit_step {ρ : ℝ} (r0 : 0 < ρ) (K : ℕ) : ∀ {C : ℝ}, 0 ≤ C → ∀ {d : ℕ → ℂ → ℂ}, (∀ᶠ n in atTop, DifferentiableOn ℂ (d n) (ball 0 ρ) ∧ ∀ z ∈ ball (0:ℂ) ρ, ‖d n z‖ ≤ C) →
    (∀ t : ℝ, 0 < t → t < ρ → Tendsto (fun n => d n t) atTop (𝓝 0)) → ∀ {q : ℝ}, 0 < q → ∀ z ∈ ball (0:ℂ) ρ, ‖z‖ ≤ q * ρ → ∀ ε > 0, ∀ᶠ n in atTop, ‖d n z‖ ≤ q ^ K * C + ε := by
  induction K with
  | zero =>
    intro C C0 d hd _ q _ z hz _ ε e0
    filter_upwards [hd] with n hn
    have := hn.2 z hz
    rw [pow_zero, one_mul]; linarith
  | succ K ih =>
    intro C C0 d hd ht q q0 z hz zq ε e0
    have m0 : (0:ℂ) ∈ ball (0:ℂ) ρ := mem_ball_self r0
    -- the value at the centre
    have c0 : Tendsto (fun n => d n 0) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (Metric.tendsto_atTop'.2 fun η h0 => ?_)
      set t := min (ρ / 2) (η * ρ / (4 * (C + 1)))
      have t0 : 0 < t := lt_min (by positivity) (by positivity)
      have tr : t < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have t2 : t * (2 * C / ρ) ≤ η / 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_right (ρ / 2) (η * ρ / (4 * (C + 1)))) (by positivity : 0 ≤ 2 * C / ρ)
        refine this.trans ?_
        rw [show η * ρ / (4 * (C + 1)) * (2 * C / ρ) = η / 2 * (C / (C + 1)) by field_simp; ring]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
      have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 (ht t t0 tr)).eventually_lt_const (show (0:ℝ) < η / 2 by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.and h1)
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨⟨df, bd⟩, h2⟩ := hN n (le_of_lt hn)
      have tm : (t:ℂ) ∈ ball (0:ℂ) ρ := by rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos t0]; exact tr
      have s := norm_dslope_le_div_of_mapsTo_ball df (R₂ := 2 * C) (fun w hw => by
        rw [mem_closedBall, dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith [bd w hw, bd 0 m0])) tm
      have e := sub_smul_dslope (d n) 0 (t:ℂ)
      rw [sub_zero, smul_eq_mul] at e
      have h3 : ‖d n t - d n 0‖ ≤ η / 2 := by
        rw [← e, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos t0]
        exact (mul_le_mul_of_nonneg_left s t0.le).trans t2
      rw [dist_zero_right, norm_norm]
      have := norm_sub_norm_le (d n 0) (d n t)
      rw [norm_sub_rev] at this
      linarith
    -- the quotient
    set η := ε / (4 * (q * q ^ K + 1)) with hη
    have n0 : 0 < η := by positivity
    have c1 := (tendsto_zero_iff_norm_tendsto_zero.1 c0).eventually_lt_const n0
    have C1 : 0 ≤ (C + η) / ρ := by positivity
    have hs : ∀ᶠ n in atTop, DifferentiableOn ℂ (dslope (d n) 0) (ball 0 ρ) ∧ ∀ z ∈ ball (0:ℂ) ρ, ‖dslope (d n) 0 z‖ ≤ (C + η) / ρ := by
      filter_upwards [hd, c1] with n hn h1
      refine ⟨(differentiableOn_dslope (ball_mem_nhds 0 r0)).2 hn.1, fun z hz => norm_dslope_le_div_of_mapsTo_ball hn.1 (fun w hw => ?_) hz⟩
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hn.2 w hw])
    have hs2 : ∀ t : ℝ, 0 < t → t < ρ → Tendsto (fun n => dslope (d n) 0 t) atTop (𝓝 0) := fun t t0 tr => by
      have ne : (t:ℂ) ≠ 0 := ofReal_ne_zero.2 t0.ne'
      have := ((ht t t0 tr).sub c0).const_mul ((t:ℂ)⁻¹)
      rw [sub_zero, mul_zero] at this
      refine this.congr fun n => ?_
      rw [dslope_of_ne _ ne, slope_def_field, sub_zero]; field_simp
    have main := ih C1 hs hs2 q0 z hz zq (ε / (4 * (q * ρ + ρ))) (by positivity)
    have c2 := (tendsto_zero_iff_norm_tendsto_zero.1 c0).eventually_lt_const (show 0 < ε / 4 by positivity)
    filter_upwards [main, c2] with n h1 h2
    have e := sub_smul_dslope (d n) 0 z
    rw [sub_zero, smul_eq_mul] at e
    have h3 : ‖d n z‖ ≤ ‖z‖ * ‖dslope (d n) 0 z‖ + ‖d n 0‖ := by
      rw [← norm_mul, e]
      have := norm_add_le (d n z - d n 0) (d n 0)
      rwa [sub_add_cancel] at this
    have h4 : ‖z‖ * ‖dslope (d n) 0 z‖ ≤ q * ρ * (q ^ K * ((C + η) / ρ) + ε / (4 * (q * ρ + ρ))) := mul_le_mul zq h1 (norm_nonneg _) (by positivity)
    have h5 : q * ρ * (q ^ K * ((C + η) / ρ) + ε / (4 * (q * ρ + ρ))) = q ^ (K + 1) * C + (q * q ^ K * η + ε / 4 * (q * ρ / (q * ρ + ρ))) := by
      rw [pow_succ]; field_simp; ring
    have h6 : q * ρ / (q * ρ + ρ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h7 : q * q ^ K * η ≤ ε / 4 := by
      have : q * q ^ K * η = ε / 4 * (q * q ^ K / (q * q ^ K + 1)) := by rw [hη]; field_simp
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have h8 : ε / 4 * (q * ρ / (q * ρ + ρ)) ≤ ε / 4 := mul_le_of_le_one_right (by positivity) h6
    linarith

/-- **Convergence spreads from a radius to the disc.** -/
theorem vit {c ρ C : ℝ} {d : ℕ → ℂ → ℂ} (hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (d n) (ball (c:ℂ) ρ) ∧ ∀ z ∈ ball (c:ℂ) ρ, ‖d n z‖ ≤ C)
    (ht : ∀ t : ℝ, c < t → t < c + ρ → Tendsto (fun n => d n t) atTop (𝓝 0)) {z : ℂ} (hz : z ∈ ball (c:ℂ) ρ) : Tendsto (fun n => d n z) atTop (𝓝 0) := by
  have r0 : 0 < ρ := pos_of_mem_ball hz
  have C0 : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hd.exists
    exact (norm_nonneg _).trans (hn.2 z hz)
  have sh : ∀ w ∈ ball (0:ℂ) ρ, w + c ∈ ball (c:ℂ) ρ := fun w hw => by rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.1 hw
  have z' : z - c ∈ ball (0:ℂ) ρ := by rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hz
  have zl := mem_ball_zero_iff.1 z'
  obtain ⟨q, q1, q2⟩ := exists_between ((div_lt_one r0).2 zl)
  have q0 : 0 < q := lt_of_le_of_lt (by positivity) q1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine Metric.tendsto_atTop'.2 fun ε e0 => ?_
  obtain ⟨K, hK⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q2).mul_const C).eventually_lt_const (show 0 * C < ε / 2 by rw [zero_mul]; positivity)).exists
  have := vit_step r0 K C0 (d := fun n w => d n (w + c)) (hd.mono fun n hn => ⟨hn.1.comp (by fun_prop) sh, fun w hw => hn.2 _ (sh w hw)⟩) (fun t t0 t1 => by
    have := ht (t + c) (by linarith) (by linarith)
    push_cast at this; exact this) q0 (z - c) z' ((div_le_iff₀ r0).1 q1.le) (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 this
  refine ⟨N, fun n hn => ?_⟩
  have := hN n (le_of_lt hn)
  simp only [sub_add_cancel] at this
  rw [dist_zero_right, norm_norm]; linarith

end DSTriviality.Src
