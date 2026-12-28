import DSTriviality.BubGrow
/-!
# Two estimates for the susceptibility with one logarithm

`crX_bub`: `∑ G² ≤ C (1 + log (2 + ∑ G))` if `G(v) ≤ K/|v|²`.  `crX_iter`: `s X(s) ≤ c (1 + log (2 + X(s/2)))` and any power bound for `X` give `X(s) ≤ C s⁻¹ (1 + |log s|)`,
with `C` that depends on `c` only.
-/
open Finset Filter Topology
namespace Rg
open DSTriviality DSTriviality.Flat DSTriviality.Current

lemma crX_bub_box {G : Z4 → ℝ} (G0 : ∀ v, 0 ≤ G v) {K : ℝ} (g0 : G 0 ≤ K) (gv : ∀ v, v ≠ 0 → G v ≤ K / (nrm v : ℝ) ^ 2) (N : ℕ) :
    ∑ v ∈ zb N, G v ^ 2 ≤ K ^ 2 + 216 * K ^ 2 * ∑ n ∈ range N, ((n : ℝ) + 1)⁻¹ := by
  have K0 : 0 ≤ K := (G0 0).trans g0
  induction N with
  | zero =>
    have : zb 0 = {0} := by
      ext v
      rw [mem_zb, mem_singleton, nrm_le]
      exact ⟨fun h => funext fun i => by have := h i; simp only [Pi.zero_apply]; omega, fun h i => by simp [h]⟩
    rw [this, sum_singleton, range_zero, sum_empty, mul_zero, add_zero]
    exact pow_le_pow_left₀ (G0 0) g0 2
  | succ N ih =>
    rw [← sum_sdiff (zb_sub (Nat.le_succ N)), sum_range_succ]
    have p : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have : ∑ v ∈ zb (N + 1) \ zb N, G v ^ 2 ≤ 216 * K ^ 2 * ((N : ℝ) + 1)⁻¹ := by
      have e : ∀ v ∈ zb (N + 1) \ zb N, G v ^ 2 ≤ (K / ((N : ℝ) + 1) ^ 2) ^ 2 := fun v hv => by
        rw [Finset.mem_sdiff, mem_zb, mem_zb] at hv
        have n1 : nrm v = N + 1 := by omega
        have v0 : v ≠ 0 := fun h => by rw [h, nrm_zero] at n1; omega
        have := gv v v0
        rw [n1] at this; push_cast at this
        exact pow_le_pow_left₀ (G0 v) this 2
      refine (sum_le_card_nsmul _ _ _ e).trans ?_
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (shell_card N) (by positivity)).trans_eq ?_
      field_simp
    rw [mul_add]
    linarith

lemma crX_harm (N : ℕ) : ∑ n ∈ range N, ((n : ℝ) + 1)⁻¹ ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  unfold harmonic at h
  push_cast at h
  exact h

/-- **The bubble with one logarithm.** -/
theorem crX_bub {G : Z4 → ℝ} (G0 : ∀ v, 0 ≤ G v) {K : ℝ} (g0 : G 0 ≤ K) (gv : ∀ v, v ≠ 0 → G v ≤ K / (nrm v : ℝ) ^ 2) {X : ℝ} (hX : ∀ F : Finset Z4, ∑ v ∈ F, G v ≤ X)
    (F : Finset Z4) : ∑ v ∈ F, G v ^ 2 ≤ (433 * K ^ 2 + K) * (1 + Real.log (2 + X)) := by
  classical
  have K0 : 0 ≤ K := (G0 0).trans g0
  have X0 : 0 ≤ X := by simpa using hX ∅
  set r := ⌈X⌉₊ + 1 with hr
  have r1 : (1 : ℝ) ≤ r := by rw [hr]; push_cast; linarith [(Nat.cast_nonneg ⌈X⌉₊ : (0 : ℝ) ≤ _)]
  have rX : X ≤ r := by rw [hr]; push_cast; linarith [Nat.le_ceil X]
  have r2 : (r : ℝ) ≤ 2 + X := by rw [hr]; push_cast; linarith [Nat.ceil_lt_add_one X0]
  have L0 : 0 ≤ Real.log (2 + X) := Real.log_nonneg (by linarith)
  have near : ∑ v ∈ zb r, G v ^ 2 ≤ K ^ 2 + 216 * K ^ 2 * (1 + Real.log (2 + X)) := by
    refine (crX_bub_box G0 g0 gv r).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((crX_harm r).trans ?_) (by positivity)))
    have := Real.log_le_log (by linarith) r2
    linarith
  have far : ∑ v ∈ F \ zb r, G v ^ 2 ≤ K := by
    have e : ∀ v ∈ F \ zb r, G v ^ 2 ≤ K / (r : ℝ) ^ 2 * G v := fun v hv => by
      rw [Finset.mem_sdiff, mem_zb] at hv
      have n1 : (r : ℝ) ≤ nrm v := by exact_mod_cast (by omega : r ≤ nrm v)
      have v0 : v ≠ 0 := fun h => by have := hv.2; rw [h, nrm_zero] at this; omega
      rw [sq (G v)]
      refine mul_le_mul_of_nonneg_right ((gv v v0).trans ?_) (G0 v)
      exact div_le_div_of_nonneg_left K0 (by positivity) (pow_le_pow_left₀ (by linarith) n1 2)
    refine (sum_le_sum e).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hX _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) K0
  have sp : ∑ v ∈ F, G v ^ 2 ≤ ∑ v ∈ F \ zb r, G v ^ 2 + ∑ v ∈ zb r, G v ^ 2 := by
    rw [← sum_union sdiff_disjoint]
    exact sum_le_sum_of_subset_of_nonneg (fun v hv => by by_cases h : v ∈ zb r <;> simp [h, hv]) fun _ _ _ => sq_nonneg _
  have k2 : 0 ≤ K ^ 2 * Real.log (2 + X) := by positivity
  have k1 : 0 ≤ K * Real.log (2 + X) := by positivity
  have k3 : 0 ≤ K ^ 2 := by positivity
  nlinarith

/-- **The logarithm from a power bound.** The constant does not depend on the constant of the power bound. -/
theorem crX_iter {c : ℝ} (c0 : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ → ℝ, (∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ X s) → (∃ A : ℝ, ∀ s ∈ Set.Ioc (0 : ℝ) 1, X s ≤ A / s ^ 2) →
    (∀ s ∈ Set.Ioc (0 : ℝ) 1, s * X s ≤ c * (1 + Real.log (2 + X (s / 2)))) → ∀ s ∈ Set.Ioc (0 : ℝ) 1, X s ≤ C / s * (1 + |Real.log s|) := by
  set B : ℝ := Real.log (2 + c) + Real.log 4 + 1 with hB
  have l1 : 0 ≤ Real.log (2 + c) := Real.log_nonneg (by linarith)
  have l4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have B1 : 1 ≤ B := by linarith
  refine ⟨c * (1 + 4 * B), by positivity, fun X X0 hA h => ?_⟩
  obtain ⟨A, hA⟩ := hA
  have half : ∀ s ∈ Set.Ioc (0 : ℝ) 1, s / 2 ∈ Set.Ioc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩
  have lg : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ -Real.log s := fun s hs => by linarith [Real.log_nonpos hs.1.le hs.2]
  have lh : ∀ s ∈ Set.Ioc (0 : ℝ) 1, Real.log (s / 2) = Real.log s - Real.log 2 := fun s hs => Real.log_div hs.1.ne' (by norm_num)
  have A0 : 0 ≤ A := by have := (X0 1 ⟨one_pos, le_rfl⟩).trans (hA 1 ⟨one_pos, le_rfl⟩); simpa using this
  -- one step
  have step : ∀ s ∈ Set.Ioc (0 : ℝ) 1, Real.log (2 + X s) ≤ B * (1 - Real.log s) + Real.log (2 + X (s / 2)) / 4 := fun s hs => by
    have s0 := hs.1
    set u := Real.log (2 + X (s / 2)) with hu
    have u0 : 0 ≤ u := Real.log_nonneg (by linarith [X0 _ (half s hs)])
    have b1 : 2 + X s ≤ (2 + c) / s * (1 + u) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ s0]
      nlinarith [h s hs, hs.2]
    have b2 := Real.log_le_log (by linarith [X0 s hs]) b1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) s0.ne'] at b2
    have b3 : Real.log (1 + u) ≤ Real.log 4 + u / 4 := by
      have := Real.log_le_sub_one_of_pos (show 0 < (1 + u) / 4 by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at this
      linarith
    have := lg s hs
    nlinarith
  have start : ∀ s ∈ Set.Ioc (0 : ℝ) 1, Real.log (2 + X s) ≤ (Real.log (2 + A) + 2) * (1 - Real.log s) := fun s hs => by
    have s0 := hs.1
    have b1 : 2 + X s ≤ (2 + A) / s ^ 2 := by
      have := hA s hs
      have q : s ^ 2 ≤ 1 := pow_le_one₀ s0.le hs.2
      have : (2 : ℝ) ≤ 2 / s ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
      rw [add_div]; linarith
    have b2 := Real.log_le_log (by linarith [X0 s hs]) b1
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at b2
    have a := lg s hs
    have b : 0 ≤ Real.log (2 + A) := Real.log_nonneg (by linarith)
    push_cast at b2
    nlinarith [mul_nonneg b a]
  set W := Real.log (2 + A) + 2 with hW
  have W0 : 0 ≤ W := by have : 0 ≤ Real.log (2 + A) := Real.log_nonneg (by linarith)
                        linarith
  have all : ∀ k : ℕ, ∀ s ∈ Set.Ioc (0 : ℝ) 1, Real.log (2 + X s) ≤ (2 * B + W * (1 / 2) ^ k) * (1 - Real.log s) := fun k => by
    induction k with
    | zero =>
      intro s hs
      have := start s hs
      have := lg s hs
      rw [pow_zero, mul_one]
      nlinarith
    | succ k ih =>
      intro s hs
      have a := step s hs
      have b := ih _ (half s hs)
      rw [lh s hs] at b
      have d := lg s hs
      set q := W * (1 / 2) ^ k with hq
      have q0 : 0 ≤ q := by positivity
      have e : W * (1 / 2) ^ (k + 1) = q / 2 := by rw [hq, pow_succ]; ring
      rw [e]
      have f : (2 * B + q) * (1 - (Real.log s - Real.log 2)) ≤ (2 * B + q) * (2 * (1 - Real.log s)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
  have fin : ∀ s ∈ Set.Ioc (0 : ℝ) 1, Real.log (2 + X s) ≤ 2 * B * (1 - Real.log s) := fun s hs => by
    have t : Tendsto (fun k : ℕ => (2 * B + W * (1 / 2) ^ k) * (1 - Real.log s)) atTop (𝓝 ((2 * B + W * 0) * (1 - Real.log s))) :=
      ((tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul W))).mul_const _
    rw [mul_zero, add_zero] at t
    exact ge_of_tendsto' t fun k => all k s hs
  intro s hs
  have s0 := hs.1
  have d := lg s hs
  have a := h s hs
  have b := fin _ (half s hs)
  rw [lh s hs] at b
  rw [abs_of_nonpos (by linarith), div_mul_eq_mul_div, le_div_iff₀ s0, mul_comm]
  refine a.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ c0.le
  nlinarith

end Rg
