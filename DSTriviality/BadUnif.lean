module

public import DSTriviality.BadScale

/-!
# Scales at which a slowly growing sequence varies, with a uniform count

`bad w` is the set used in `BadScale.lean`.  `bad_card`: if `w` is monotone and `w j - w 0 ≤ C + log(1 + j)`, then `bad w` has at most `K (1 + log N)³` elements below `N`, where `K` depends on `C` only.
`bad_slow`: outside these sets a sequence of functions `w_n` varies slowly.
-/

@[expose] public section

open Finset Filter Topology

namespace DSTriviality.Flat

/-- The scales at which `w` varies too much in a window. -/
def bad (w : ℕ → ℝ) : Set ℕ := {j | 1 / (win j : ℝ) < w (j + win j) - w (j - win j)}

lemma bad_card {w : ℕ → ℝ} (hw : Monotone w) {C : ℝ} (C0 : 0 ≤ C) (hC : ∀ j : ℕ, w j - w 0 ≤ C + Real.log (1 + j)) {N : ℕ} (hN : 1 ≤ N) :
    ((bad w ∩ Set.Iio N).ncard : ℝ) ≤ 32 * (C + 4) * (1 + Real.log N) ^ 3 := by
  classical
  have W0 : (0 : ℝ) < win N := by exact_mod_cast win_pos N
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set F := (range N).filter fun j => 1 / (win j : ℝ) < w (j + win j) - w (j - win j) with hF
  have e : bad w ∩ Set.Iio N = (F : Set ℕ) := by ext j; simp [hF, bad, and_comm]
  rw [e, Set.ncard_coe_finset]
  have a : (#F : ℝ) * (1 / win N) ≤ ∑ j ∈ F, (w (j + win N) - w (j - win N)) := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun j hj => ?_
    have h := mem_filter.1 hj
    have l : win j ≤ win N := win_mono (mem_range.1 h.1).le
    have p : (0 : ℝ) < win j := by exact_mod_cast win_pos j
    have q : (1 : ℝ) / win N ≤ 1 / win j := one_div_le_one_div_of_le p (by exact_mod_cast l)
    have u : w (j + win j) ≤ w (j + win N) := hw (by omega)
    have v : w (j - win N) ≤ w (j - win j) := hw (by omega)
    linarith [h.2]
  have b : ∑ j ∈ F, (w (j + win N) - w (j - win N)) ≤ ∑ j ∈ range N, (w (j + win N) - w (j - win N)) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => sub_nonneg.2 (hw (by omega))
  have c := (a.trans b).trans (win_sum hw N (win N))
  rw [mul_one_div, div_le_iff₀ W0] at c
  set l := 1 + Real.log N with hl
  have l1 : 1 ≤ l := by linarith [Real.log_nonneg N1]
  have lg2 := Real.log_two_gt_d9
  have lg3 := Real.log_two_lt_d9
  have x1 : Real.log ((N + 2 : ℕ) : ℝ) ≤ 2 * Real.log 2 + Real.log N := by
    have := Real.log_le_log (by positivity) (show ((N + 2 : ℕ) : ℝ) ≤ 2 * 2 * N by push_cast; linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num)] at this
    linarith
  have w1 : (win N : ℝ) ≤ 4 * l := by
    have := Real.natLog_le_logb (N + 2) 2
    unfold win
    refine this.trans ?_
    rw [Real.logb, Nat.cast_ofNat, div_le_iff₀ (Real.log_pos one_lt_two)]
    nlinarith [Real.log_nonneg N1]
  have w2 : win N ≤ N + 2 := Nat.log_le_self _ _
  have w3 : w (N + win N) - w 0 ≤ (C + 4) * l := by
    have h := hC (N + win N)
    have : Real.log (1 + ((N + win N : ℕ) : ℝ)) ≤ 3 * Real.log 2 + Real.log N := by
      have w2' : (win N : ℝ) ≤ N + 2 := by exact_mod_cast w2
      have := Real.log_le_log (by positivity) (show 1 + ((N + win N : ℕ) : ℝ) ≤ 2 ^ 3 * N by push_cast; linarith)
      rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    nlinarith
  have w4 : 0 ≤ w (N + win N) - w 0 := sub_nonneg.2 (hw (Nat.zero_le _))
  calc (#F : ℝ) ≤ 2 * win N * (w (N + win N) - w 0) * win N := c
    _ = 2 * (win N : ℝ) ^ 2 * (w (N + win N) - w 0) := by ring
    _ ≤ 2 * (4 * l) ^ 2 * ((C + 4) * l) := by gcongr
    _ = _ := by ring

/-- Outside the bad sets, which may change with `n`, the functions vary slowly. -/
lemma bad_slow {w : ℕ → ℕ → ℝ} (hw : ∀ n, Monotone (w n)) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) (hE : ∀ n, j n ∉ bad (w n)) (r : ℕ) :
    Tendsto (fun n => w n (j n + r) - w n (j n - r)) atTop (𝓝 0) := by
  have T : Tendsto (fun n => 1 / (win (j n) : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (win_lim.comp hj))
  refine squeeze_zero' (Eventually.of_forall fun n => sub_nonneg.2 (hw n (by omega))) ?_ T
  filter_upwards [(win_lim.comp hj).eventually_ge_atTop r] with n hn
  have h := fun k => hE n (Set.mem_ofPred_eq ▸ k)
  have u : w n (j n + r) ≤ w n (j n + win (j n)) := hw n (Nat.add_le_add_left hn _)
  have v : w n (j n - win (j n)) ≤ w n (j n - r) := hw n (Nat.sub_le_sub_left hn _)
  linarith [not_lt.1 h]

/-- Sets with few elements miss a number close to any given one. -/
lemma near_out {K : ℝ} (K0 : 0 ≤ K) : ∃ K' : ℝ, 0 < K' ∧ ∀ E : Set ℕ, (∀ N : ℕ, 1 ≤ N → ((E ∩ Set.Iio N).ncard : ℝ) ≤ K * (1 + Real.log N) ^ 3) →
    ∀ j : ℕ, ∃ i, j < i ∧ i ∉ E ∧ ((i - j : ℕ) : ℝ) ≤ K' * (1 + Real.log (1 + j)) ^ 3 := by
  have l0 : Tendsto (fun m : ℕ => Real.log (((m + 1 : ℕ) : ℝ)) ^ 3 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).tendsto_div_nhds_zero).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (l0.eventually_lt_const (show (0 : ℝ) < 1 / (8 * K + 1) by positivity))
  refine ⟨8 * K + 4 + m0, by positivity, fun E hE j => ?_⟩
  set x := 1 + Real.log (1 + j) with hx
  have x1 : 1 ≤ x := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + j by linarith [Nat.cast_nonneg (α := ℝ) j])
    linarith
  have x3 : 1 ≤ x ^ 3 := one_le_pow₀ x1
  set m := ⌈(8 * K + 2 + m0) * x ^ 3⌉₊ with hm
  have m1 : (8 * K + 2 + m0) * x ^ 3 ≤ m := Nat.le_ceil _
  have m2 : (m : ℝ) < (8 * K + 2 + m0) * x ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have m00 : (0 : ℝ) ≤ m0 := Nat.cast_nonneg _
  have mm : m0 ≤ m := by
    have : (m0 : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  by_contra! H
  have sub : ((Finset.Ico (j + 1) (j + 1 + m) : Finset ℕ) : Set ℕ) ⊆ E ∩ Set.Iio (j + 1 + m) := fun i hi => by
    have hi := Finset.mem_Ico.1 (Finset.mem_coe.1 hi)
    refine ⟨?_, hi.2⟩
    by_contra k
    have h := H i (by omega) k
    have : ((i - j : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : i - j ≤ m)
    nlinarith
  have c1 := Set.ncard_le_ncard sub ((Set.finite_Iio _).inter_of_right E)
  rw [Set.ncard_coe_finset, Nat.card_Ico, Nat.add_sub_cancel_left] at c1
  have c2 : (m : ℝ) ≤ K * (1 + Real.log ((j + 1 + m : ℕ) : ℝ)) ^ 3 := le_trans (by exact_mod_cast c1) (hE _ (by omega))
  set y := Real.log ((m + 1 : ℕ) : ℝ) with hy
  have y0 : 0 ≤ y := Real.log_natCast_nonneg _
  have l1 : 1 + Real.log ((j + 1 + m : ℕ) : ℝ) ≤ x + y := by
    have : Real.log ((j + 1 + m : ℕ) : ℝ) ≤ Real.log ((1 + j) * ((m + 1 : ℕ) : ℝ)) := Real.log_le_log (by positivity) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) m, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (Nat.cast_nonneg (α := ℝ) m)])
    rw [Real.log_mul (by positivity) (by positivity)] at this
    linarith
  have l2 : (x + y) ^ 3 ≤ 4 * x ^ 3 + 4 * y ^ 3 := by nlinarith [mul_nonneg (add_nonneg (by linarith : 0 ≤ x) y0) (sq_nonneg (x - y))]
  have l3 : (0 : ℝ) ≤ 1 + Real.log ((j + 1 + m : ℕ) : ℝ) := by have := Real.log_natCast_nonneg (j + 1 + m); linarith
  have l4 := c2.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ l3 l1 3).trans l2) K0)
  have l5 : y ^ 3 / ((m + 1 : ℕ) : ℝ) < 1 / (8 * K + 1) := hm0 m mm
  have M0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ M0, one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at l5
  push_cast at l5
  have y3 : 0 ≤ y ^ 3 := by positivity
  have m3 : (0 : ℝ) ≤ m0 * x ^ 3 := by positivity
  linarith

end DSTriviality.Flat
