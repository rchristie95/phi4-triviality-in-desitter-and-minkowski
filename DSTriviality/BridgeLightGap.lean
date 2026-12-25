module

public import DSTriviality.FreeBd
public import DSTriviality.BridgePaper

/-!
# The statement `LightGap`

`gap_flat` is part (a).  Part (b) is `light_paper`, which is proved under the condition `λ log^{3/2} → 0`, together with the existence of sequences that satisfy this condition and not `λ log² → 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- Sequences with `λ log^{3/2} → 0` and `λ log² → ∞`. -/
theorem gap_exist (a : ℕ → ℝ) (a0 : ∀ n, 0 < a n) (at0 : Tendsto a atTop (𝓝 0)) :
    ∃ l b J, SeqInf l b J a ∧ Tendsto (fun n => l n / J n ^ 2 * Real.log (1 / a n) ^ 2) atTop atTop := by
  set X : ℕ → ℝ := fun n => 1 + Real.log (1 + 1 / a n) with hX
  have X1 : ∀ n, 1 ≤ X n := fun n => one_lg (by have := a0 n; positivity)
  have X0 : ∀ n, 0 < X n := fun n => zero_lt_one.trans_le (X1 n)
  have inv : Tendsto (fun n => 1 / a n) atTop atTop := by
    exact (tendsto_nhdsWithin_iff.2 ⟨at0, Eventually.of_forall a0⟩).inv_tendsto_nhdsGT_zero.congr fun n => (one_div _).symm
  have Lt : Tendsto (fun n => Real.log (1 / a n)) atTop atTop := Real.tendsto_log_atTop.comp inv
  have LX : ∀ n, Real.log (1 / a n) ≤ X n := fun n => by
    have := a0 n
    have h : Real.log (1 / a n) ≤ Real.log (1 + 1 / a n) := Real.log_le_log (by positivity) (by linarith)
    simp only [hX]; linarith
  have Xt : Tendsto X atTop atTop := tendsto_atTop_mono LX Lt
  have q0 : ∀ n, 0 < X n ^ (-(7 / 4) : ℝ) := fun n => Real.rpow_pos_of_pos (X0 n) _
  have cr : ∀ n, ∃ b, Critical (phiSpin (X n ^ (-(7 / 4) : ℝ)) b) 1 := fun n => by
    obtain ⟨b, hb, -⟩ := crit_mass (q0 n) one_pos
    exact ⟨b, hb⟩
  choose b hb using cr
  refine ⟨fun n => X n ^ (-(7 / 4) : ℝ), b, fun _ => 1, ⟨q0, hb, a0, at0, ?_⟩, ?_⟩
  · refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp Xt).congr fun n => ?_
    change X n ^ (-(1 / 4) : ℝ) = X n ^ (-(7 / 4) : ℝ) / 1 ^ 2 * X n ^ (3 / 2 : ℝ)
    rw [one_pow, div_one, ← Real.rpow_add (X0 n)]; norm_num
  · have t : Tendsto (fun n => X n ^ (1 / 4 : ℝ) / 4) atTop atTop := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp Xt).atTop_div_const (by norm_num)
    refine tendsto_atTop_mono' _ ?_ t
    filter_upwards [Lt.eventually_ge_atTop 2, at0.eventually_le_const one_pos] with n hn ha
    have p := a0 n
    have k0 : 1 ≤ 1 / a n := (one_le_div p).2 ha
    have h1 : X n ≤ 2 * Real.log (1 / a n) := by
      have k : Real.log (1 + 1 / a n) ≤ Real.log (2 * (1 / a n)) := Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity)] at k
      have := Real.log_two_lt_d9
      simp only [hX]; linarith
    have e : X n ^ (1 / 4 : ℝ) = X n ^ (-(7 / 4) : ℝ) * X n ^ 2 := by rw [← Real.rpow_two, ← Real.rpow_add (X0 n)]; norm_num
    have h2 := pow_le_pow_left₀ (X0 n).le h1 2
    rw [e, one_pow, div_one]
    have := mul_le_mul_of_nonneg_left h2 (q0 n).le
    linarith

/-- **Theorem `thm:lightgap`.** -/
theorem light_gap : LightGap := ⟨gap_flat, light_paper, gap_exist⟩

end FlatTriviality
