import RealTime.LatStatement
import RealTime.GapMain

/-!
# The scales at which the field at sharp times converges

`good_scales`: `Slow` and `Tame` hold for all sequences of scales outside a set of density zero.  `good_all`: for all sequences, if `ζ` has a positive limit.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

section cover
open Classical

/-- The number of elements of `B` below `M`. -/
noncomputable def cnt (B : Set ℕ) (M : ℕ) : ℕ := #{j ∈ range M | j ∈ B}

lemma cnt_split (B : Set ℕ) {k M : ℕ} (h : k ≤ M) : cnt B M = cnt B k + #{j ∈ Ico k M | j ∈ B} := by
  unfold cnt
  rw [← card_union_of_disjoint, ← filter_union]
  · congr 2; ext j; simp only [mem_range, mem_union, mem_Ico]; omega
  · rw [disjoint_left]; intro j h1 h2; simp only [mem_filter, mem_range, mem_Ico] at h1 h2; omega

/-- The ends of windows in which more than one element in eight is in `B`. -/
def Crowd (B : Set ℕ) : Set ℕ := {N | ∃ k ≤ N, N + 1 - k < 8 * #{j ∈ Ico k (N + 1) | j ∈ B}}

/-- A covering lemma. -/
lemma crowd_cnt (B : Set ℕ) (M : ℕ) : cnt (Crowd B) M ≤ 8 * cnt B M := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp [cnt]
    by_cases hN : M - 1 ∈ Crowd B
    · obtain ⟨k, hk, hw⟩ := hN
      rw [show M - 1 + 1 = M by omega] at hw
      have a := ih k (by omega)
      have b : #{j ∈ Ico k M | j ∈ Crowd B} ≤ M - k := (card_filter_le _ _).trans_eq (Nat.card_Ico _ _)
      rw [cnt_split _ (show k ≤ M by omega), cnt_split B (show k ≤ M by omega)]
      omega
    · have a := ih (M - 1) (by omega)
      have b : #{j ∈ Ico (M - 1) M | j ∈ Crowd B} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro j hj; rw [mem_Ico] at hj
        rwa [show j = M - 1 by omega]
      rw [cnt_split _ (show M - 1 ≤ M by omega), cnt_split B (show M - 1 ≤ M by omega)]
      omega

lemma ncard_cnt (B : Set ℕ) (M : ℕ) : (B ∩ Set.Iio M).ncard = cnt B M := by
  rw [cnt, ← Set.ncard_coe_finset]; congr 1; ext j; simp [and_comm]

lemma density_crowd {B : Set ℕ} (h : DensityZero B) : DensityZero (Crowd B) := by
  have l := h.const_mul 8
  rw [mul_zero] at l
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) l
  rw [ncard_cnt, ncard_cnt, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast crowd_cnt B N

end cover

section fn
variable {z : ℝ → ℝ} (zp : ∀ k, 0 < k → k < Real.pi → 0 < z k) (mono : ∀ k k', 0 < k → k ≤ k' → k' < Real.pi → z k ≤ z k') (two : ∀ k, 0 < k → 2 * k < Real.pi → z (2 * k) ≤ 4 * z k)

/-- The scales with fast growth. -/
def Jump (z : ℝ → ℝ) : Set ℕ := {j | 11 / 10 * z ((1 / 2) ^ j) < z (2 * (1 / 2) ^ j)}

lemma half_lt (j : ℕ) : 2 * (1 / 2 : ℝ) ^ j < Real.pi := by
  have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith [Real.pi_gt_three]

include zp two in
open Classical in
lemma growth {N : ℕ} (hN : N ∉ Crowd (Jump z)) : ∀ m ≤ N + 1, z (2 ^ m * (1 / 2) ^ N) ≤ (3 / 2) ^ m * z ((1 / 2) ^ N) := by
  have p : ∀ j : ℕ, 0 < z ((1 / 2) ^ j) := fun j => by
    have h1 := half_lt j
    have h2 : (0 : ℝ) < (1 / 2) ^ j := by positivity
    exact zp _ h2 (by linarith)
  have s : ∀ m ≤ N + 1, z (2 ^ m * (1 / 2) ^ N) ≤ 4 ^ #{j ∈ Ico (N + 1 - m) (N + 1) | j ∈ Jump z} * (11 / 10) ^ m * z ((1 / 2) ^ N) := fun m => by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro h
      have ih := ih (by omega)
      have e : (2 : ℝ) ^ (m + 1) * (1 / 2) ^ N = 2 * (1 / 2) ^ (N - m) := by
        obtain ⟨d, rfl⟩ : ∃ d, N = m + d := ⟨N - m, by omega⟩
        have o : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
        rw [Nat.add_sub_cancel_left, pow_add (1 / 2 : ℝ), pow_succ (2 : ℝ)]
        linear_combination 2 * (1 / 2 : ℝ) ^ d * o
      have e' : (2 : ℝ) ^ m * (1 / 2) ^ N = (1 / 2) ^ (N - m) := by
        obtain ⟨d, rfl⟩ : ∃ d, N = m + d := ⟨N - m, by omega⟩
        rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow]; norm_num
      rw [e'] at ih
      have w : #{j ∈ Ico (N + 1 - (m + 1)) (N + 1) | j ∈ Jump z} = (if N - m ∈ Jump z then 1 else 0) + #{j ∈ Ico (N + 1 - m) (N + 1) | j ∈ Jump z} := by
        have i : Ico (N + 1 - (m + 1)) (N + 1) = insert (N - m) (Ico (N + 1 - m) (N + 1)) := by ext j; simp only [mem_Ico, mem_insert]; omega
        have o : N - m ∉ ({j ∈ Ico (N + 1 - m) (N + 1) | j ∈ Jump z} : Finset ℕ) := fun k => by
          have := (mem_Ico.1 (mem_filter.1 k).1).1; omega
        rw [i, filter_insert]
        split_ifs
        · rw [card_insert_of_notMem o, add_comm]
        · rw [zero_add]
      rw [e, w]
      have q : 0 < z ((1 / 2) ^ N) := p N
      split_ifs with hj
      · refine (two _ (by positivity) (half_lt _)).trans ?_
        rw [pow_add, pow_one, pow_succ (11 / 10 : ℝ)]
        have : 0 ≤ (4 : ℝ) ^ #{j ∈ Ico (N + 1 - m) (N + 1) | j ∈ Jump z} * (11 / 10) ^ m * z ((1 / 2) ^ N) := by positivity
        nlinarith
      · have hj : z (2 * (1 / 2) ^ (N - m)) ≤ 11 / 10 * z ((1 / 2) ^ (N - m)) := not_lt.1 hj
        refine hj.trans ?_
        rw [zero_add, pow_succ]
        nlinarith
  intro m hm
  refine (s m hm).trans (mul_le_mul_of_nonneg_right ?_ (p N).le)
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp
  have c : 8 * #{j ∈ Ico (N + 1 - m) (N + 1) | j ∈ Jump z} ≤ m := by
    by_contra h
    push Not at h
    exact hN ⟨N + 1 - m, by omega, by omega⟩
  set r := #{j ∈ Ico (N + 1 - m) (N + 1) | j ∈ Jump z}
  refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
  calc ((4 : ℝ) ^ r * (11 / 10) ^ m) ^ 8 = 4 ^ (8 * r) * ((11 / 10) ^ 8) ^ m := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm r, mul_comm m]
    _ ≤ 4 ^ m * ((11 / 10) ^ 8) ^ m := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) c) (by positivity)
    _ = (4 * (11 / 10) ^ 8) ^ m := (mul_pow _ _ _).symm
    _ ≤ ((3 / 2) ^ 8) ^ m := pow_le_pow_left₀ (by positivity) (by norm_num) m
    _ = ((3 / 2) ^ m) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]

include zp mono two in
/-- The bound for one scale. -/
lemma tame_one {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (h : Nat.log 2 ⌊1 / a⌋₊ ∉ Crowd (Jump z)) (m : ℕ) (hm : 2 ^ m * a ≤ 2) : z (2 ^ m * a) ≤ 16 * (3 / 2) ^ m * z a := by
  set M := Nat.log 2 ⌊1 / a⌋₊ with hM
  have f1 : 1 ≤ ⌊1 / a⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ a0]; linarith)
  have l1 : (2 : ℝ) ^ M * a ≤ 1 := by
    have : ((2 ^ M : ℕ) : ℝ) ≤ 1 / a := (Nat.cast_le.2 (Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le (by positivity))
    rw [le_div_iff₀ a0] at this; exact_mod_cast this
  have l2 : 1 < (2 : ℝ) ^ (M + 1) * a := by
    have h1 : (⌊1 / a⌋₊ : ℝ) + 1 ≤ ((2 ^ (M + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two _
    have := (Nat.lt_floor_add_one (1 / a)).trans_le h1
    rw [div_lt_iff₀ a0] at this; exact_mod_cast this
  have e : (2 : ℝ) ^ M * (1 / 2) ^ M = 1 := by rw [← mul_pow]; norm_num
  have q : (0 : ℝ) < 2 ^ M := by positivity
  have h1 : a ≤ (1 / 2 : ℝ) ^ M := by nlinarith
  have h2 : 1 / 2 * (1 / 2 : ℝ) ^ M ≤ a := by rw [pow_succ] at l2; nlinarith
  have pi3 := Real.pi_gt_three
  have o : (1 / 2 : ℝ) ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have za : 0 < z a := zp a a0 (by linarith)
  have zh : z ((1 / 2) ^ M) ≤ 4 * z a := by
    have := two (1 / 2 * (1 / 2) ^ M) (by positivity) (by linarith)
    rw [show (2 : ℝ) * (1 / 2 * (1 / 2) ^ M) = (1 / 2) ^ M by ring] at this
    linarith [mono _ _ (by positivity) h2 (by linarith)]
  have lo : ∀ m ≤ M, z (2 ^ m * a) ≤ 4 * (3 / 2) ^ m * z a := fun m hm => by
    have g := growth zp two h m (by omega)
    have b : (2 : ℝ) ^ m * (1 / 2) ^ M ≤ 1 := by
      have : (2 : ℝ) ^ m ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hm
      have : (0 : ℝ) < (1 / 2) ^ M := by positivity
      nlinarith
    have c := mono (2 ^ m * a) (2 ^ m * (1 / 2) ^ M) (by positivity) (mul_le_mul_of_nonneg_left h1 (by positivity)) (by linarith)
    have : (3 / 2 : ℝ) ^ m * z ((1 / 2) ^ M) ≤ (3 / 2) ^ m * (4 * z a) := mul_le_mul_of_nonneg_left zh (by positivity)
    linarith
  have pw : ∀ m : ℕ, 0 < (3 / 2 : ℝ) ^ m * z a := fun m => by positivity
  rcases le_or_gt m M with k | k
  · have := lo m k; have := pw m; nlinarith
  · have k2 : m = M + 1 := by
      by_contra ne
      have : (2 : ℝ) ^ (M + 2) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at this
      nlinarith
    subst k2
    have t := two (2 ^ M * a) (by positivity) (by linarith)
    rw [show (2 : ℝ) * (2 ^ M * a) = 2 ^ (M + 1) * a by ring] at t
    have := lo M le_rfl
    have := pw M
    rw [pow_succ (3 / 2 : ℝ)]
    linarith

end fn

/-- **Outside a set of scales of density zero both conditions hold.** -/
theorem good_scales {ρ : Measure ℝ} (T : Gap.Transform ρ) (C : Gap.CritScales ρ) {J : ℝ} (hJ : Critical ρ J) : ∃ E : Set ℕ, DensityZero E ∧
    ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, Nat.log 2 ⌊1 / a n⌋₊ ∉ E) → Gap.Slow ρ J a ∧ Tame ρ J a := by
  obtain ⟨⟨E, hE, hS⟩, -⟩ := C J hJ
  obtain ⟨-, -, -, -, -, -, zp, -, mono, two⟩ := T.2 J hJ
  set z := Gap.zeta ρ J with hz
  -- the jumps outside `E` are finite in number
  have fin : (Jump z \ E).Finite := by
    by_contra inf
    have inf : (Jump z \ E).Infinite := inf
    set j := Nat.nth fun i => i ∈ Jump z \ E with hj
    have jm : ∀ n, j n ∈ Jump z \ E := fun n => Nat.nth_mem_of_infinite inf n
    have js : StrictMono j := Nat.nth_strictMono inf
    have s := hS (fun n => (1 / 2) ^ j n) (fun n => by positivity) ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp js.tendsto_atTop) fun n => by
      have : (1 : ℝ) / (1 / 2) ^ j n = ((2 ^ j n : ℕ) : ℝ) := by rw [one_div, one_div, inv_pow, inv_inv]; push_cast; rfl
      rw [this, Nat.floor_natCast, Nat.log_pow one_lt_two]; exact (jm n).2
    obtain ⟨n, hn⟩ := ((s 2 two_pos).eventually_lt_const (show (1 : ℝ) < 11 / 10 by norm_num)).exists
    have h1 : 11 / 10 * z ((1 / 2) ^ j n) < z (2 * (1 / 2) ^ j n) := (jm n).1
    have h2 := half_lt (j n)
    have h3 : (0 : ℝ) < (1 / 2) ^ j n := by positivity
    rw [div_lt_iff₀ (zp _ h3 (by linarith))] at hn
    linarith
  have dF : DensityZero (Jump z \ E) := by
    have : Tendsto (fun N : ℕ => ((Jump z \ E).ncard : ℝ) / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero (fun N => by positivity) (fun N => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)) this
    exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left fin
  have dJ : DensityZero (Jump z) := by
    refine squeeze_zero (fun N => by positivity) (fun N => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)) (FlatTriviality.density_union hE dF)
    have f : ((E ∪ Jump z \ E) ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun i hi => ⟨?_, hi.2⟩) f)
    by_cases h : i ∈ E
    exacts [Or.inl h, Or.inr ⟨hi.1, h⟩]
  refine ⟨E ∪ Crowd (Jump z), FlatTriviality.density_union hE (density_crowd dJ), fun a ap a0 h => ⟨hS a ap a0 fun n k => h n (Or.inl k), 16, ?_⟩⟩
  filter_upwards [a0.eventually_le_const one_pos] with n hn m hm
  exact tame_one zp mono two (ap n) hn (fun k => h n (Or.inr k)) m hm

/-- **All scales, if `ζ` has a positive limit.** -/
theorem good_all {ρ : Measure ℝ} (T : Gap.Transform ρ) (C : Gap.CritScales ρ) {J : ℝ} (hJ : Critical ρ J) {r : ℝ} (r0 : 0 < r) (h : Tendsto (Gap.zeta ρ J) (𝓝[>] 0) (𝓝 r)) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) :
    Gap.Slow ρ J a ∧ Tame ρ J a := by
  refine ⟨(C J hJ).2 r r0 h a ap a0, ?_⟩
  obtain ⟨-, -, -, -, -, -, zp, ⟨B, hB⟩, -, -⟩ := T.2 J hJ
  have l : Tendsto (fun n => Gap.zeta ρ J (a n)) atTop (𝓝 r) := h.comp (tendsto_nhdsWithin_iff.2 ⟨a0, Eventually.of_forall ap⟩)
  refine ⟨2 * B / r, ?_⟩
  filter_upwards [l.eventually_const_lt (show r / 2 < r by linarith)] with n hn m hm
  have pi3 := Real.pi_gt_three
  have b := hB (2 ^ m * a n) (mul_pos (by positivity) (ap n)) (by linarith)
  have B0 : 0 < B := (zp _ (mul_pos (by positivity) (ap n)) (by linarith)).trans_le b
  have o : (1 : ℝ) ≤ (3 / 2) ^ m := one_le_pow₀ (by norm_num)
  calc _ ≤ B := b
    _ = 2 * B / r * 1 * (r / 2) := by field_simp
    _ ≤ _ := by gcongr

end RealTime.Lat
