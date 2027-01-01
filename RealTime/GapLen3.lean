import RealTime.GapLen2

/-!
# The inverse correlation length as a function of the coupling
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current FlatTriviality
open DSTriviality.Spin (Law gV gInf)
open DSTriviality.GS (LiebLaw Jin)

/-- The slopes. -/
noncomputable def sl (ρ : Measure ℝ) (J : ℝ≥0) (n : ℕ) : ℝ := -Real.log (GJ ρ J (onAxis (n + 1)) / GJ ρ J (onAxis 0)) / ((n + 1 : ℕ) : ℝ)

/-- **The inverse correlation length.** -/
noncomputable def ml (ρ : Measure ℝ) (J : ℝ≥0) : ℝ := ⨅ n, sl ρ J n

lemma onAxis_zero : onAxis 0 = (0 : Z4) := by ext i; simp [onAxis]

section one
variable {ρ : Measure ℝ} {J : ℝ≥0} (hρ : Law ρ) (fin : ∀ x, SS ρ J x ≠ ∞) (p : ∀ x, 0 < GJ ρ J x)
include hρ fin

lemma GJ_le0 (x : Z4) : GJ ρ J x ≤ GJ ρ J (onAxis 0) := ENNReal.toReal_mono (fin _) (S_mono hρ _ _ fun i => by simp [onAxis_zero])

include p

lemma sl_anti : Antitone (sl ρ J) := slope_anti (w := fun n => GJ ρ J (onAxis n)) (fun _ => p _) (axis_lc hρ fin)

lemma sl_nonneg (n : ℕ) : 0 ≤ sl ρ J n := by
  refine div_nonneg (neg_nonneg.2 (Real.log_nonpos (div_pos (p _) (p _)).le ?_)) (by positivity)
  rw [div_le_one (p _)]; exact GJ_le0 hρ fin _

lemma sl_bdd : BddBelow (Set.range (sl ρ J)) := ⟨0, by rintro _ ⟨n, rfl⟩; exact sl_nonneg hρ fin p n⟩

lemma ml_le (n : ℕ) : ml ρ J ≤ sl ρ J n := ciInf_le (sl_bdd hρ fin p) n

lemma ml_nonneg : 0 ≤ ml ρ J := le_ciInf (sl_nonneg hρ fin p)

lemma sl_lim : Tendsto (sl ρ J) atTop (𝓝 (ml ρ J)) := tendsto_atTop_ciInf (sl_anti hρ fin p) (sl_bdd hρ fin p)

/-- The decay along the axis, without an additional constant. -/
lemma axis_dec (n : ℕ) : GJ ρ J (onAxis n) ≤ GJ ρ J 0 * Real.exp (-(ml ρ J * n)) := by
  rw [← onAxis_zero]
  rcases n with _ | n
  · simp
  have h := ml_le hρ fin p n
  unfold sl at h
  rw [le_div_iff₀ (by positivity), le_neg] at h
  have := Real.exp_le_exp.2 h
  rw [Real.exp_log (div_pos (p _) (p _)), div_le_iff₀ (p _)] at this
  rwa [mul_comm]

/-- **The decay in all directions.** -/
lemma dec_all (x : Z4) : GJ ρ J x ≤ GJ ρ J 0 * Real.exp (-(ml ρ J * nrm x)) := (axis_ge hρ fin x).trans (axis_dec hρ fin p _)

lemma ml_lim : Tendsto (fun n : ℕ => -Real.log (GJ ρ J (onAxis n)) / n) atTop (𝓝 (ml ρ J)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have a := (sl_lim hρ fin p).sub ((tendsto_const_div_atTop_nhds_zero_nat (Real.log (GJ ρ J (onAxis 0)))).comp (tendsto_add_atTop_nat 1))
  rw [sub_zero] at a
  refine a.congr fun n => ?_
  simp only [Function.comp_apply, sl]
  rw [Real.log_div (p _).ne' (p _).ne', ← sub_div]
  congr 1; ring

variable (hL : LiebLaw ρ)
include hL

lemma Y_pos (r : ℕ) : 0 < Yf ρ J r := by
  refine (Yf_nonneg hρ r).lt_of_ne fun h => ?_
  have := exp_pt hρ hL fin r 1 (x := onAxis (r + 1)) (by rw [nrm_onAxis]; omega)
  rw [← h, pow_one, zero_mul] at this
  exact absurd (p _) (not_lt.2 this)

lemma J_posY : (0 : ℝ) < J := by
  obtain ⟨r⟩ : Nonempty ℕ := ⟨0⟩
  have y := Y_pos hρ fin p hL r
  refine (NNReal.coe_nonneg J).lt_of_ne fun h => ?_
  unfold Yf at y; rw [← h, zero_mul] at y; exact lt_irrefl _ y

/-- The lower bound from the inequality of Simon and Lieb. -/
lemma Y_le_ml (r : ℕ) : -Real.log (Yf ρ J r) / (r + 1) ≤ ml ρ J := by
  have y := Y_pos hρ fin p hL r
  have key : ∀ n N : ℕ, N + 1 = (n + 1) * (r + 1) → -Real.log (Yf ρ J r) / (r + 1) ≤ sl ρ J N := fun n N e => by
    have h := exp_pt hρ hL fin r (n + 1) (x := onAxis (N + 1)) (by rw [nrm_onAxis, e])
    rw [← onAxis_zero, ← div_le_iff₀ (p _)] at h
    have l := Real.log_le_log (div_pos (p _) (p _)) h
    rw [Real.log_pow] at l
    unfold sl
    have e' : ((N + 1 : ℕ) : ℝ) = (n + 1) * (r + 1) := by rw [e]; push_cast; ring
    rw [e', div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast at l
    have := mul_le_mul_of_nonneg_right l (by positivity : (0 : ℝ) ≤ r + 1)
    linarith
  refine le_ciInf fun n => ?_
  have e : (n + 1) * (r + 1) = n * r + n + r + 1 := by ring
  have le : n ≤ n * r + n + r := by rw [add_assoc]; exact (Nat.le_add_right n r).trans (Nat.le_add_left _ _)
  exact (key n (n * r + n + r) e.symm).trans (sl_anti hρ fin p le)

lemma ml_le_Y (r : ℕ) : ml ρ J * r - Real.log (8 * (2 * r + 1 : ℝ) ^ 3 * (J * GJ ρ J 0)) ≤ -Real.log (Yf ρ J r) := by
  have y := Y_pos hρ fin p hL r
  have J0 : (0 : ℝ) < J := by
    refine (NNReal.coe_nonneg J).lt_of_ne fun h => ?_
    unfold Yf at y; rw [← h, zero_mul] at y; exact lt_irrefl _ y
  have h := (Y_up hρ fin r).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (axis_dec hρ fin p r) J0.le) (by positivity))
  rw [show 8 * (2 * r + 1 : ℝ) ^ 3 * (J * (GJ ρ J 0 * Real.exp (-(ml ρ J * r)))) = 8 * (2 * r + 1 : ℝ) ^ 3 * (J * GJ ρ J 0) * Real.exp (-(ml ρ J * r)) by ring] at h
  have l := Real.log_le_log y h
  have := p 0
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at l
  linarith

/-- The bounds from the inequality of Simon and Lieb converge to the inverse correlation length. -/
lemma Y_lim : Tendsto (fun r : ℕ => -Real.log (Yf ρ J r) / (r + 1)) atTop (𝓝 (ml ρ J)) := by
  have J0 := J_posY hρ fin p hL
  have p0 := p 0
  have i : Tendsto (fun r : ℕ => (r : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have l1 : Tendsto (fun r : ℕ => Real.log ((r : ℝ) + 1) / (r + 1)) atTop (𝓝 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp i
    exact this
  have l2 : Tendsto (fun r : ℕ => (1 : ℝ) / (r + 1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop i
  have low : Tendsto (fun r : ℕ => ml ρ J - ml ρ J * (1 / (r + 1)) - (Real.log (64 * (J * GJ ρ J 0)) * (1 / (r + 1)) + 3 * (Real.log ((r : ℝ) + 1) / (r + 1)))) atTop (𝓝 (ml ρ J)) := by
    have := (tendsto_const_nhds (x := ml ρ J)).sub (l2.const_mul (ml ρ J)) |>.sub ((l2.const_mul (Real.log (64 * (J * GJ ρ J 0)))).add (l1.const_mul 3))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun r => ?_) fun r => Y_le_ml hρ fin p hL r
  have r1 : (0 : ℝ) < r + 1 := by positivity
  have h := ml_le_Y hρ fin p hL r
  have b : Real.log (8 * (2 * r + 1 : ℝ) ^ 3 * (J * GJ ρ J 0)) ≤ Real.log (64 * (J * GJ ρ J 0)) + 3 * Real.log ((r : ℝ) + 1) := by
    have : 8 * (2 * r + 1 : ℝ) ^ 3 * (J * GJ ρ J 0) ≤ 64 * (J * GJ ρ J 0) * ((r : ℝ) + 1) ^ 3 := by
      have : (2 * r + 1 : ℝ) ^ 3 ≤ (2 * (r + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      calc _ ≤ 8 * (2 * ((r : ℝ) + 1)) ^ 3 * (J * GJ ρ J 0) := by gcongr
        _ = _ := by ring
    refine (Real.log_le_log (by positivity) this).trans_eq ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  dsimp only
  rw [le_div_iff₀ r1]
  have e : (ml ρ J - ml ρ J * (1 / (r + 1)) - (Real.log (64 * (J * GJ ρ J 0)) * (1 / (r + 1)) + 3 * (Real.log ((r : ℝ) + 1) / (r + 1)))) * (r + 1) = ml ρ J * r - (Real.log (64 * (J * GJ ρ J 0)) + 3 * Real.log ((r : ℝ) + 1)) := by
    field_simp; ring
  rw [e]; linarith

end one
end RealTime.Gap
