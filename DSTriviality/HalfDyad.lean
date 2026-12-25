module

public import DSTriviality.WallDecay

/-!
# Sums over the half-space

`half_sum`: the kernel `R⁻² min(1, h/R)^α min(1, h'/R)^α` applied to `z^{q-3} T^{-2q}`, with `T = max(L, |y|)`, is at most a constant times `z^{q-1} T^{-2q}`, if `1/2 < α ≤ 1` and `3/2 < q < 1 + α`.
This is the step from the bound (alpha) of the paper to (BD).  The paper uses averages over hyperbolic spheres; here the half-space is cut into four parts, and each is summed over dyadic shells.
-/

@[expose] public section

open Finset

namespace DSTriviality.HalfDyad

open Current (Z4 zb mem_zb nrm nrm_zero le_nrm nrm_le nrm_sub_comm le_nrm_sub nrm_sub_le nrm_pos)
open ExitG (mf)

/-! ### Dyadic sums -/

section dyadic
variable {ι : Type*} {V : Finset ι} {a T : ι → ℝ} {A D s M : ℝ}

/-- One shell. -/
lemma shell (a0 : ∀ y ∈ V, 0 ≤ a y) (s0 : 0 ≤ s) {m : ℝ} (m0 : 0 < m) (h : ∑ y ∈ V with T y ≤ 2 * m, a y ≤ A * (2 * m) ^ D) :
    ∑ y ∈ V with (m < T y ∧ T y ≤ 2 * m), a y * T y ^ (-s) ≤ m ^ (-s) * (A * (2 * m) ^ D) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg m0.le _))
  rw [mul_sum]
  refine (sum_le_sum fun y hy => ?_).trans (sum_le_sum_of_subset_of_nonneg (s := V.filter fun y => m < T y ∧ T y ≤ 2 * m) (f := fun y => m ^ (-s) * a y) (fun y hy => ?_) fun y hy _ => ?_)
  · obtain ⟨hV, h1, _⟩ := mem_filter.1 hy
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos m0 h1.le (by linarith)) (a0 y hV)
  · obtain ⟨hV, _, h2⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨hV, h2⟩
  · exact mul_nonneg (Real.rpow_nonneg m0.le _) (a0 y (mem_filter.1 hy).1)

lemma geo {x : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) (n : ℕ) : ∑ j ∈ range n, x ^ j ≤ 1 / (1 - x) := by
  have := (summable_geometric_of_lt_one x0 x1).sum_le_tsum (range n) fun _ _ => pow_nonneg x0 _
  rwa [tsum_geometric_of_lt_one x0 x1, ← one_div] at this

/-- Large values, for `s > D`. -/
theorem dec (a0 : ∀ y ∈ V, 0 ≤ a y) (A0 : 0 ≤ A) (s0 : 0 ≤ s) (M0 : 0 < M) (sD : D < s) (h : ∀ m, M ≤ m → ∑ y ∈ V with T y ≤ m, a y ≤ A * m ^ D) :
    ∑ y ∈ V with M < T y, a y * T y ^ (-s) ≤ 2 ^ D / (1 - 2 ^ (D - s)) * A * M ^ (D - s) := by
  have x0 : (0 : ℝ) < 2 ^ (D - s) := Real.rpow_pos_of_pos two_pos _
  have x1 : (2 : ℝ) ^ (D - s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have step : ∀ n : ℕ, ∑ y ∈ V with (M < T y ∧ T y ≤ 2 ^ n * M), a y * T y ^ (-s) ≤ 2 ^ D * A * M ^ (D - s) * ∑ j ∈ range n, ((2 : ℝ) ^ (D - s)) ^ j := by
    intro n
    induction n with
    | zero =>
      rw [filter_false_of_mem fun y _ h => by rw [pow_zero, one_mul] at h; linarith [h.1, h.2]]
      simp
    | succ n ih =>
      have p : (0 : ℝ) < 2 ^ n * M := by positivity
      have p1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
      have sh := shell (T := T) (A := A) (D := D) (s := s) a0 s0 p (h _ (by nlinarith))
      have cut : ∑ y ∈ V with (M < T y ∧ T y ≤ 2 ^ (n + 1) * M), a y * T y ^ (-s) ≤ ∑ y ∈ V with (M < T y ∧ T y ≤ 2 ^ n * M), a y * T y ^ (-s) + ∑ y ∈ V with (2 ^ n * M < T y ∧ T y ≤ 2 * (2 ^ n * M)), a y * T y ^ (-s) := by
        rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
        refine sum_le_sum fun y hy => ?_
        by_cases c : M < T y
        · have t := mul_nonneg (a0 y hy) (Real.rpow_nonneg (M0.trans c).le (-s))
          rcases le_or_gt (T y) (2 ^ n * M) with k | k
          · rw [ite_eq_left (show M < T y ∧ T y ≤ 2 ^ n * M from ⟨c, k⟩)]; split_ifs <;> linarith
          · by_cases q : T y ≤ 2 ^ (n + 1) * M
            · rw [ite_eq_left (show 2 ^ n * M < T y ∧ T y ≤ 2 * (2 ^ n * M) from ⟨k, by rw [pow_succ] at q; linarith⟩)]; split_ifs <;> linarith
            · rw [ite_eq_right fun h => q h.2]; split_ifs <;> linarith
        · rw [ite_eq_right fun h => c h.1, ite_eq_right fun h => c h.1]
          split_ifs with k
          · exact absurd (by nlinarith [k.1] : M < T y) c
          · linarith
      rw [sum_range_succ, mul_add]
      refine cut.trans (add_le_add ih (sh.trans (le_of_eq ?_)))
      have e : (2 : ℝ) ^ n * M > 0 := p
      rw [Real.mul_rpow two_pos.le p.le, show (2 ^ n * M) ^ (-s) * (A * (2 ^ D * (2 ^ n * M) ^ D)) = 2 ^ D * A * ((2 ^ n * M) ^ (-s) * (2 ^ n * M) ^ D) by ring, ← Real.rpow_add p,
        show -s + D = D - s by ring, Real.mul_rpow (by positivity) M0.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm (n : ℝ)]
      ring
  -- all sites
  obtain ⟨B, hB⟩ : ∃ B, ∀ y ∈ V, T y ≤ B := by
    obtain ⟨B, hB⟩ := (V.image T).bddAbove
    exact ⟨B, fun y hy => hB (mem_coe.2 (mem_image_of_mem _ hy))⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / M) one_lt_two
  have hn' : B ≤ 2 ^ n * M := by rw [div_lt_iff₀ M0] at hn; exact hn.le
  rw [filter_congr fun y hy => show M < T y ↔ M < T y ∧ T y ≤ 2 ^ n * M from ⟨fun h => ⟨h, (hB y hy).trans hn'⟩, And.left⟩]
  refine (step n).trans ((mul_le_mul_of_nonneg_left (geo x0.le x1 n) (by positivity)).trans (le_of_eq ?_))
  ring

/-- Small values, for `s < D`. -/
theorem inc (a0 : ∀ y ∈ V, 0 ≤ a y) (T0 : ∀ y ∈ V, 0 < T y) (A0 : 0 ≤ A) (s0 : 0 ≤ s) (M0 : 0 < M) (sD : s < D) (h : ∀ m, 0 < m → ∑ y ∈ V with T y ≤ m, a y ≤ A * m ^ D) :
    ∑ y ∈ V with T y ≤ M, a y * T y ^ (-s) ≤ 2 ^ s / (1 - 2 ^ (s - D)) * A * M ^ (D - s) := by
  have x0 : (0 : ℝ) < 2 ^ (s - D) := Real.rpow_pos_of_pos two_pos _
  have x1 : (2 : ℝ) ^ (s - D) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have step : ∀ n : ℕ, ∑ y ∈ V with (M / 2 ^ n < T y ∧ T y ≤ M), a y * T y ^ (-s) ≤ 2 ^ s * A * M ^ (D - s) * ∑ j ∈ range n, ((2 : ℝ) ^ (s - D)) ^ j := by
    intro n
    induction n with
    | zero =>
      rw [filter_false_of_mem fun y _ h => by rw [pow_zero, div_one] at h; linarith [h.1, h.2]]
      simp
    | succ n ih =>
      have p : (0 : ℝ) < M / 2 ^ (n + 1) := by positivity
      have e2 : 2 * (M / 2 ^ (n + 1)) = M / 2 ^ n := by rw [pow_succ]; field_simp
      have p1 : M / 2 ^ n ≤ M := div_le_self M0.le (one_le_pow₀ one_le_two)
      have sh := shell (T := T) (A := A) (D := D) (s := s) a0 s0 p (h _ (by positivity))
      rw [e2] at sh
      have cut : ∑ y ∈ V with (M / 2 ^ (n + 1) < T y ∧ T y ≤ M), a y * T y ^ (-s) ≤ ∑ y ∈ V with (M / 2 ^ n < T y ∧ T y ≤ M), a y * T y ^ (-s) + ∑ y ∈ V with (M / 2 ^ (n + 1) < T y ∧ T y ≤ M / 2 ^ n), a y * T y ^ (-s) := by
        rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
        refine sum_le_sum fun y hy => ?_
        have t := mul_nonneg (a0 y hy) (Real.rpow_nonneg (T0 y hy).le (-s))
        by_cases c : M / 2 ^ (n + 1) < T y ∧ T y ≤ M
        · rw [ite_eq_left c]
          rcases le_or_gt (T y) (M / 2 ^ n) with k | k
          · rw [ite_eq_left (show M / 2 ^ (n + 1) < T y ∧ T y ≤ M / 2 ^ n from ⟨c.1, k⟩)]; split_ifs <;> linarith
          · rw [ite_eq_left (show M / 2 ^ n < T y ∧ T y ≤ M from ⟨k, c.2⟩)]; split_ifs <;> linarith
        · rw [ite_eq_right c]; split_ifs <;> linarith
      rw [sum_range_succ, mul_add]
      refine cut.trans (add_le_add ih (sh.trans (le_of_eq ?_)))
      have q : (0 : ℝ) < M / 2 ^ n := by positivity
      rw [← e2, show M / 2 ^ (n + 1) = M / 2 ^ n / 2 by rw [pow_succ]; field_simp, mul_div_cancel₀ _ two_ne_zero, Real.div_rpow q.le two_pos.le, Real.rpow_neg two_pos.le s, div_inv_eq_mul,
        show (M / 2 ^ n) ^ (-s) * 2 ^ s * (A * (M / 2 ^ n) ^ D) = 2 ^ s * A * ((M / 2 ^ n) ^ (-s) * (M / 2 ^ n) ^ D) by ring, ← Real.rpow_add q,
        show -s + D = D - s by ring, Real.div_rpow M0.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
        show (s - D) * (n : ℝ) = -(n * (D - s)) by ring, Real.rpow_neg two_pos.le]
      ring
  obtain ⟨b, b0, hb⟩ : ∃ b, 0 < b ∧ ∀ y ∈ V, b < T y := by
    rcases V.eq_empty_or_nonempty with e | e
    · exact ⟨1, one_pos, fun y hy => by rw [e] at hy; exact absurd hy (notMem_empty y)⟩
    · obtain ⟨y, hy, m⟩ := exists_min_image V T e
      exact ⟨T y / 2, half_pos (T0 y hy), fun z hz => (half_lt_self (T0 y hy)).trans_le (m z hz)⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / b) one_lt_two
  have hn' : M / 2 ^ n ≤ b := by rw [div_lt_iff₀ b0] at hn; rw [div_le_iff₀ (by positivity)]; linarith
  rw [filter_congr fun y hy => show T y ≤ M ↔ M / 2 ^ n < T y ∧ T y ≤ M from ⟨fun h => ⟨hn'.trans_lt (hb y hy), h⟩, And.right⟩]
  refine (step n).trans ((mul_le_mul_of_nonneg_left (geo x0.le x1 n) (by positivity)).trans (le_of_eq ?_))
  ring

end dyadic

/-! ### Sums over boxes -/

lemma sum_pow {β : ℝ} (b1 : -1 < β) (b0 : β ≤ 0) (K : ℕ) : ∑ k ∈ Icc (1 : ℤ) K, (k : ℝ) ^ β ≤ (K : ℝ) ^ (β + 1) / (β + 1) := by
  have g0 : 0 < β + 1 := by linarith
  induction K with
  | zero => rw [show Icc (1 : ℤ) ((0 : ℕ) : ℤ) = ∅ by simp]; simp [Real.zero_rpow g0.ne']
  | succ K ih =>
    have e : Icc (1 : ℤ) ((K + 1 : ℕ) : ℤ) = insert ((K + 1 : ℕ) : ℤ) (Icc (1 : ℤ) K) := by
      ext k; rw [mem_insert, mem_Icc, mem_Icc]; omega
    rw [e, sum_insert (by rw [mem_Icc]; omega)]
    have k0 : (0 : ℝ) < (K + 1 : ℕ) := by positivity
    set t : ℝ := ((K + 1 : ℕ) : ℝ) with ht
    have h := rpow_one_add_le_one_add_mul_self (s := -(1 / t)) (by rw [neg_le_neg_iff, div_le_one k0, ht]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le K)) g0.le (by linarith : β + 1 ≤ 1)
    have q0 : 0 ≤ 1 + -(1 / t) := by
      have : 1 / t ≤ 1 := by rw [div_le_one k0, ht]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le K)
      linarith
    have eK : (K : ℝ) = t * (1 + -(1 / t)) := by field_simp; rw [ht]; push_cast; ring
    have k1 : (K : ℝ) ^ (β + 1) ≤ t ^ (β + 1) - (β + 1) * t ^ β := by
      rw [eK, Real.mul_rpow k0.le q0]
      refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg k0.le _)).trans (le_of_eq ?_)
      have : t ^ (β + 1) * (1 / t) = t ^ β := by rw [Real.rpow_add_one k0.ne']; field_simp
      linear_combination -(β + 1) * this
    have c : (((K + 1 : ℕ) : ℤ) : ℝ) = t := by push_cast; rw [ht]; push_cast; ring
    rw [c]
    have : (K : ℝ) ^ (β + 1) / (β + 1) ≤ (t ^ (β + 1) - (β + 1) * t ^ β) / (β + 1) := div_le_div_of_nonneg_right k1 g0.le
    rw [sub_div, mul_div_cancel_left₀ _ g0.ne'] at this
    linarith

/-- The sum of `y₃^β` over the part of a cube in the half-space, if the centre is not high above the wall. -/
lemma box_sum {β : ℝ} (b1 : -1 < β) (b0 : β ≤ 0) {V : Finset Z4} (hV : ∀ y ∈ V, 0 < y 3) {x : Z4} {m : ℝ} (m0 : 0 ≤ m) (hx : (x 3 : ℝ) ≤ 2 * m) :
    ∑ y ∈ V with (y ≠ x ∧ (nrm (y - x) : ℝ) ≤ m), (y 3 : ℝ) ^ β ≤ 108 / (β + 1) * m ^ (4 + β) := by
  have g0 : 0 < β + 1 := by linarith
  rcases lt_or_ge m 1 with m1 | m1
  · rw [filter_false_of_mem fun y _ h => ?_]
    · rw [sum_empty]; positivity
    · have : 0 < nrm (y - x) := nrm_pos (sub_ne_zero.2 h.1)
      have : (1 : ℝ) ≤ nrm (y - x) := by exact_mod_cast this
      linarith [h.2]
  set n := ⌊m⌋₊ with hn
  have nm : (n : ℝ) ≤ m := Nat.floor_le (by linarith)
  set t : Fin 4 → Finset ℤ := fun i => if i = 3 then Icc 1 (3 * n + 1 : ℕ) else Icc (x i - n) (x i + n) with ht
  set f : Fin 4 → ℤ → ℝ := fun i k => if i = 3 then (k : ℝ) ^ β else 1 with hf
  have x3 : x 3 ≤ 2 * n + 1 := by
    have : m < n + 1 := Nat.lt_floor_add_one m
    have : (x 3 : ℝ) < 2 * n + 2 := by linarith
    have : x 3 < 2 * n + 2 := by exact_mod_cast this
    omega
  have sub : V.filter (fun y => y ≠ x ∧ (nrm (y - x) : ℝ) ≤ m) ⊆ Fintype.piFinset t := fun y hy => by
    obtain ⟨hyV, -, h⟩ := mem_filter.1 hy
    have h := Nat.le_floor h
    refine Fintype.mem_piFinset.2 fun i => ?_
    have l := le_nrm (y - x) i
    rw [Pi.sub_apply] at l
    have p := hV y hyV
    simp only [ht]
    split_ifs with e
    · subst e; rw [mem_Icc]; omega
    · rw [mem_Icc]; omega
  have e : ∀ y ∈ Fintype.piFinset t, (y 3 : ℝ) ^ β = ∏ i, f i (y i) := fun y _ => by simp [Fin.prod_univ_four, hf]
  refine (sum_le_sum_of_subset_of_nonneg sub fun y hy _ => ?_).trans ?_
  · have := Fintype.mem_piFinset.1 hy 3
    simp only [ht, if_true, mem_Icc] at this
    exact Real.rpow_nonneg (by exact_mod_cast (by omega : 0 ≤ y 3)) _
  rw [sum_congr rfl e, ← prod_univ_sum, Fin.prod_univ_four]
  have c : ∀ i : Fin 4, i ≠ 3 → ∑ k ∈ t i, f i k ≤ 3 * m := fun i hi => by
    simp only [ht, hf]
    rw [ite_eq_right hi]
    simp only [ite_eq_right hi, sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
    rw [show (x i + n + 1 - (x i - n)).toNat = 2 * n + 1 by omega]
    push_cast; linarith
  have c0 : ∀ i : Fin 4, i ≠ 3 → 0 ≤ ∑ k ∈ t i, f i k := fun i hi => sum_nonneg fun k _ => by simp only [hf]; rw [ite_eq_right hi]; exact zero_le_one
  have d : ∑ k ∈ t 3, f 3 k ≤ (4 * m) ^ (β + 1) / (β + 1) := by
    simp only [ht, hf, if_true]
    refine (sum_pow b1 b0 _).trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ g0.le) g0.le)
    push_cast; linarith
  have d0 : 0 ≤ ∑ k ∈ t 3, f 3 k := sum_nonneg fun k hk => by
    simp only [ht, if_true, mem_Icc] at hk
    simp only [hf, if_true]
    exact Real.rpow_nonneg (by exact_mod_cast (by omega : 0 ≤ k)) _
  have m0 : 0 < m := by linarith
  have q : (4 : ℝ) ^ (β + 1) ≤ 4 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (by linarith : β + 1 ≤ 1)
  calc _ ≤ (3 * m) * (3 * m) * (3 * m) * ((4 * m) ^ (β + 1) / (β + 1)) :=
        mul_le_mul (mul_le_mul (mul_le_mul (c 0 (by decide)) (c 1 (by decide)) (c0 1 (by decide)) (by positivity)) (c 2 (by decide)) (c0 2 (by decide)) (by positivity)) d d0 (by positivity)
    _ = 27 * 4 ^ (β + 1) / (β + 1) * (m ^ (3 : ℕ) * m ^ (β + 1)) := by rw [Real.mul_rpow (by norm_num) m0.le]; ring
    _ ≤ 27 * 4 / (β + 1) * (m ^ (3 : ℕ) * m ^ (β + 1)) := by gcongr
    _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_add m0]; norm_num
        left; congr 1; ring

/-- The number of sites in a cube. -/
lemma box_card {V : Finset Z4} {x : Z4} {m : ℝ} (m0 : 0 ≤ m) : ∑ y ∈ V with (y ≠ x ∧ (nrm (y - x) : ℝ) ≤ m), (1 : ℝ) ≤ 81 * m ^ (4 : ℝ) := by
  have e4 : m ^ (4 : ℝ) = m ^ (4 : ℕ) := by exact_mod_cast Real.rpow_natCast m 4
  rw [e4]
  rcases lt_or_ge m 1 with m1 | m1
  · rw [filter_false_of_mem fun y _ h => ?_]
    · rw [sum_empty]; positivity
    · have : 0 < nrm (y - x) := nrm_pos (sub_ne_zero.2 h.1)
      have : (1 : ℝ) ≤ nrm (y - x) := by exact_mod_cast this
      linarith [h.2]
  set n := ⌊m⌋₊ with hn
  have nm : (n : ℝ) ≤ m := Nat.floor_le (by linarith)
  have sub : V.filter (fun y => y ≠ x ∧ (nrm (y - x) : ℝ) ≤ m) ⊆ Fintype.piFinset fun i => Icc (x i - n) (x i + n) := fun y hy => by
    have h := Nat.le_floor (mem_filter.1 hy).2.2
    refine Fintype.mem_piFinset.2 fun i => ?_
    have l := le_nrm (y - x) i
    rw [Pi.sub_apply] at l
    rw [mem_Icc]; omega
  rw [sum_const, nsmul_eq_mul, mul_one]
  have c := card_le_card sub
  rw [Fintype.card_piFinset] at c
  simp only [Int.card_Icc, fun i => show (x i + n + 1 - (x i - n)).toNat = 2 * n + 1 by omega, prod_const, card_univ, Fintype.card_fin] at c
  calc _ ≤ (((2 * n + 1) ^ 4 : ℕ) : ℝ) := by exact_mod_cast c
    _ = (2 * n + 1 : ℝ) ^ 4 := by push_cast; ring
    _ ≤ (3 * m) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    _ = _ := by ring

/-! ### The kernel -/

/-- `max(L, |y|)`. -/
noncomputable def Tm (L : ℝ) (y : Z4) : ℝ := max L (nrm y)

lemma Tm_lip (L : ℝ) (x y : Z4) : Tm L y ≤ Tm L x + nrm (y - x) := by
  unfold Tm
  have a : (nrm y : ℝ) ≤ nrm (y - x) + nrm x := by exact_mod_cast le_nrm_sub y x
  have b : (0 : ℝ) ≤ nrm (y - x) := Nat.cast_nonneg _
  exact max_le (by linarith [le_max_left L (nrm x : ℝ)]) (by linarith [le_max_right L (nrm x : ℝ)])

lemma mf_le_one {α h R : ℝ} (α0 : 0 < α) (h0 : 0 ≤ h) (R0 : 0 < R) : mf α h R ≤ 1 :=
  Real.rpow_le_one (le_min zero_le_one (div_nonneg h0 R0.le)) (min_le_left _ _) α0.le

lemma mf_le {α h R : ℝ} (α0 : 0 < α) (h0 : 0 ≤ h) (R0 : 0 < R) : mf α h R ≤ h ^ α * R ^ (-α) := by
  refine (Real.rpow_le_rpow (le_min zero_le_one (div_nonneg h0 R0.le)) (min_le_right _ _) α0.le).trans (le_of_eq ?_)
  rw [Real.div_rpow h0 R0.le, Real.rpow_neg R0.le]; rfl

/-- One term of the sum. -/
noncomputable def term (α q L : ℝ) (x y : Z4) : ℝ :=
  (nrm (y - x) : ℝ) ^ (-2 : ℝ) * mf α (x 3) (nrm (y - x)) * mf α (y 3) (nrm (y - x)) * ((y 3 : ℝ) ^ (q - 3) * Tm L y ^ (-(2 * q)))

section pt
variable {α q L : ℝ} (hα : 1 / 2 < α) (α1 : α ≤ 1) (hq : 3 / 2 < q) (qα : q < 1 + α) (hL : 1 ≤ L) {x y : Z4} (hx : 0 < x 3) (hy : 0 < y 3) (ne : y ≠ x)
include hα α1 hq qα hL hx hy ne

/-- The bound with both factors. -/
lemma term_far : term α q L x y ≤ (x 3 : ℝ) ^ α * ((y 3 : ℝ) ^ (α + q - 3) * (nrm (y - x) : ℝ) ^ (-(2 + 2 * α)) * Tm L y ^ (-(2 * q))) := by
  have h0 : (0 : ℝ) < x 3 := by exact_mod_cast hx
  have y0 : (0 : ℝ) < y 3 := by exact_mod_cast hy
  have r0 : (0 : ℝ) < nrm (y - x) := by exact_mod_cast nrm_pos (sub_ne_zero.2 ne)
  have t0 : 0 < Tm L y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have a := mf_le (α := α) (by linarith) h0.le r0
  have b := mf_le (α := α) (by linarith) y0.le r0
  unfold term
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left a (Real.rpow_nonneg r0.le _)) b (ExitG.mf_pos y0 r0).le (by positivity)) (by positivity)).trans (le_of_eq ?_)
  rw [show α + q - 3 = α + (q - 3) by ring, Real.rpow_add y0, show -(2 + 2 * α) = -2 + (-α + -α) by ring, Real.rpow_add r0, Real.rpow_add r0]
  ring

/-- Points closer than the height. -/
lemma term_near (c : (nrm (y - x) : ℝ) ≤ x 3 / 2) : term α q L x y ≤ 64 * ((x 3 : ℝ) ^ (q - 3) * Tm L x ^ (-(2 * q))) * (1 * (nrm (y - x) : ℝ) ^ (-2 : ℝ)) := by
  have h0 : (0 : ℝ) < x 3 := by exact_mod_cast hx
  have y0 : (0 : ℝ) < y 3 := by exact_mod_cast hy
  have r0 : (0 : ℝ) < nrm (y - x) := by exact_mod_cast nrm_pos (sub_ne_zero.2 ne)
  have t0 : 0 < Tm L y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have s0 : 0 < Tm L x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have a := mf_le_one (α := α) (by linarith) h0.le r0
  have b := mf_le_one (α := α) (by linarith) y0.le r0
  have hT : (x 3 : ℝ) ≤ Tm L x := le_trans (by exact_mod_cast (by have := le_nrm x 3; omega : x 3 ≤ (nrm x : ℤ))) (le_max_right _ _)
  have lip := Tm_lip L y x
  rw [nrm_sub_comm] at lip
  have t1 : Tm L x / 2 ≤ Tm L y := by linarith
  have y1 : (x 3 : ℝ) / 2 ≤ y 3 := by
    have l := le_nrm (y - x) 3
    rw [Pi.sub_apply] at l
    have l' : (x 3 : ℝ) - y 3 ≤ nrm (y - x) := by exact_mod_cast (by omega : x 3 - y 3 ≤ (nrm (y - x) : ℤ))
    linarith
  have u1 : (y 3 : ℝ) ^ (q - 3) ≤ 4 * (x 3 : ℝ) ^ (q - 3) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) y1 (by linarith)).trans ?_
    rw [Real.div_rpow h0.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -(q - 3) ≤ 2)).trans (by norm_num)) (by positivity)
  have u2 : Tm L y ^ (-(2 * q)) ≤ 16 * Tm L x ^ (-(2 * q)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) t1 (by linarith)).trans ?_
    rw [Real.div_rpow s0.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -(-(2 * q)) ≤ 4)).trans (by norm_num)) (by positivity)
  have mx := (ExitG.mf_pos (α := α) h0 r0).le
  have my := (ExitG.mf_pos (α := α) y0 r0).le
  have R0 := Real.rpow_nonneg r0.le (-2)
  unfold term
  calc _ ≤ (nrm (y - x) : ℝ) ^ (-2 : ℝ) * 1 * 1 * ((4 * (x 3 : ℝ) ^ (q - 3)) * (16 * Tm L x ^ (-(2 * q)))) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a R0) b my (by positivity)) (mul_le_mul u1 u2 (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

/-- Points closer than half of `T`. -/
lemma term_mid (c : (nrm (y - x) : ℝ) ≤ Tm L x / 2) : term α q L x y ≤ 16 * ((x 3 : ℝ) ^ α * Tm L x ^ (-(2 * q))) * ((y 3 : ℝ) ^ (α + q - 3) * (nrm (y - x) : ℝ) ^ (-(2 + 2 * α))) := by
  have h0 : (0 : ℝ) < x 3 := by exact_mod_cast hx
  have y0 : (0 : ℝ) < y 3 := by exact_mod_cast hy
  have s0 : 0 < Tm L x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have lip := Tm_lip L y x
  rw [nrm_sub_comm] at lip
  have u2 : Tm L y ^ (-(2 * q)) ≤ 16 * Tm L x ^ (-(2 * q)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith : Tm L x / 2 ≤ Tm L y) (by linarith)).trans ?_
    rw [Real.div_rpow s0.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -(-(2 * q)) ≤ 4)).trans (by norm_num)) (by positivity)
  refine (term_far hα α1 hq qα hL hx hy ne).trans ?_
  calc _ ≤ (x 3 : ℝ) ^ α * ((y 3 : ℝ) ^ (α + q - 3) * (nrm (y - x) : ℝ) ^ (-(2 + 2 * α)) * (16 * Tm L x ^ (-(2 * q)))) := by gcongr
    _ = _ := by ring

/-- Distant points with small `T`. -/
lemma term_low (c : Tm L x / 2 < nrm (y - x)) : term α q L x y ≤ 16 * ((x 3 : ℝ) ^ α * Tm L x ^ (-(2 + 2 * α))) * ((y 3 : ℝ) ^ (α + q - 3) * Tm L y ^ (-(2 * q))) := by
  have h0 : (0 : ℝ) < x 3 := by exact_mod_cast hx
  have y0 : (0 : ℝ) < y 3 := by exact_mod_cast hy
  have t0 : 0 < Tm L y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have s0 : 0 < Tm L x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have u2 : (nrm (y - x) : ℝ) ^ (-(2 + 2 * α)) ≤ 16 * Tm L x ^ (-(2 + 2 * α)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) c.le (by linarith)).trans ?_
    rw [Real.div_rpow s0.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -(-(2 + 2 * α)) ≤ 4)).trans (by norm_num)) (by positivity)
  refine (term_far hα α1 hq qα hL hx hy ne).trans ?_
  calc _ ≤ (x 3 : ℝ) ^ α * ((y 3 : ℝ) ^ (α + q - 3) * (16 * Tm L x ^ (-(2 + 2 * α))) * Tm L y ^ (-(2 * q))) := by gcongr
    _ = _ := by ring

/-- Distant points with large `T`. -/
lemma term_high (c : Tm L x / 2 < nrm (y - x)) : term α q L x y ≤ 81 * (x 3 : ℝ) ^ α * ((y 3 : ℝ) ^ (α + q - 3) * Tm L y ^ (-(2 * q + 2 + 2 * α))) := by
  have h0 : (0 : ℝ) < x 3 := by exact_mod_cast hx
  have y0 : (0 : ℝ) < y 3 := by exact_mod_cast hy
  have t0 : 0 < Tm L y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have lip := Tm_lip L x y
  have u2 : (nrm (y - x) : ℝ) ^ (-(2 + 2 * α)) ≤ 81 * Tm L y ^ (-(2 + 2 * α)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith : Tm L y / 3 ≤ nrm (y - x)) (by linarith)).trans ?_
    rw [Real.div_rpow t0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), mul_comm]
    refine mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -(-(2 + 2 * α)) ≤ 4)).trans (by norm_num)) (by positivity)
  refine (term_far hα α1 hq qα hL hx hy ne).trans ?_
  calc _ ≤ (x 3 : ℝ) ^ α * ((y 3 : ℝ) ^ (α + q - 3) * (81 * Tm L y ^ (-(2 + 2 * α))) * Tm L y ^ (-(2 * q))) := by gcongr
    _ = _ := by rw [show -(2 * q + 2 + 2 * α) = -(2 + 2 * α) + -(2 * q) by ring, Real.rpow_add t0]; ring

end pt

/-- **The sum over the half-space.** -/
theorem half_sum {α q : ℝ} (hα : 1 / 2 < α) (α1 : α ≤ 1) (hq : 3 / 2 < q) (qα : q < 1 + α) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ x : Z4, 0 < x 3 → ∀ V : Finset Z4, (∀ y ∈ V, 0 < y 3) →
    ∑ y ∈ V with y ≠ x, term α q L x y ≤ C * ((x 3 : ℝ) ^ (q - 1) * Tm L x ^ (-(2 * q))) := by
  set A := 108 / (α + q - 3 + 1) with hA
  have A0 : 0 < A := div_pos (by norm_num) (by linarith)
  have g : ∀ e : ℝ, e < 0 → 0 < 1 - (2 : ℝ) ^ e := fun e he => sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two he)
  set D := 4 + (α + q - 3) with hD
  set K1 : ℝ := 2 ^ (2 : ℝ) / (1 - 2 ^ ((2 : ℝ) - 4)) * 81 with hK1
  set K2 : ℝ := 2 ^ D / (1 - 2 ^ (D - (2 + 2 * α))) * A with hK2
  set K3 : ℝ := 2 ^ (2 * q) / (1 - 2 ^ (2 * q - D)) * A with hK3
  set K4 : ℝ := 2 ^ D / (1 - 2 ^ (D - (2 * q + 2 + 2 * α))) * A with hK4
  have k1 : 0 < K1 := mul_pos (div_pos (by positivity) (g _ (by norm_num))) (by norm_num)
  have k2 : 0 < K2 := mul_pos (div_pos (by positivity) (g _ (by rw [hD]; linarith))) A0
  have k3 : 0 < K3 := mul_pos (div_pos (by positivity) (g _ (by rw [hD]; linarith))) A0
  have k4 : 0 < K4 := mul_pos (div_pos (by positivity) (g _ (by rw [hD]; linarith))) A0
  refine ⟨64 * K1 + 32 * K2 + 16 * K3 + 81 * K4, by positivity, fun L hL x hx V hV => ?_⟩
  have h0 : (0 : ℝ) < x 3 := by exact_mod_cast hx
  set h : ℝ := ((x 3 : ℤ) : ℝ) with hh
  set τ := Tm L x with hτ
  have τ0 : 0 < τ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hT : h ≤ τ := le_trans (by rw [hh]; exact_mod_cast (by have := le_nrm x 3; omega : x 3 ≤ (nrm x : ℤ))) (le_max_right _ _)
  set W := V.filter fun y => y ≠ x with hW
  have WV : ∀ y ∈ W, 0 < y 3 := fun y hy => hV y (mem_filter.1 hy).1
  have Wn : ∀ y ∈ W, y ≠ x := fun y hy => (mem_filter.1 hy).2
  have r0 : ∀ y ∈ W, (0 : ℝ) < nrm (y - x) := fun y hy => by exact_mod_cast nrm_pos (sub_ne_zero.2 (Wn y hy))
  have yp : ∀ y ∈ W, (0 : ℝ) < y 3 := fun y hy => by exact_mod_cast WV y hy
  have t0 : ∀ y, 0 < Tm L y := fun y => lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set b : Z4 → ℝ := fun y => (y 3 : ℝ) ^ (α + q - 3) with hb
  have b0 : ∀ y ∈ W, 0 ≤ b y := fun y hy => Real.rpow_nonneg (yp y hy).le _
  -- the four sums
  have s1 : ∑ y ∈ W with (nrm (y - x) : ℝ) ≤ h / 2, 1 * (nrm (y - x) : ℝ) ^ (-2 : ℝ) ≤ K1 * (h / 2) ^ ((4 : ℝ) - 2) :=
    inc (a := fun _ => 1) (T := fun y => (nrm (y - x) : ℝ)) (fun _ _ => zero_le_one) r0 (by norm_num) (by norm_num) (half_pos h0) (by norm_num) fun m m0 => by
      rw [hW, filter_filter]; exact box_card m0.le
  have s2 : ∑ y ∈ W with h / 2 < (nrm (y - x) : ℝ), b y * (nrm (y - x) : ℝ) ^ (-(2 + 2 * α)) ≤ K2 * (h / 2) ^ (D - (2 + 2 * α)) :=
    dec (T := fun y => (nrm (y - x) : ℝ)) b0 A0.le (by linarith) (half_pos h0) (by rw [hD]; linarith) fun m hm => by
      rw [hW, filter_filter]; exact box_sum (by linarith) (by linarith) hV (by linarith) (by linarith)
  have cnt : ∀ m : ℝ, 0 ≤ m → ∑ y ∈ W with Tm L y ≤ m, b y ≤ A * m ^ D := fun m m0 => by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y hy _ => ?_) (box_sum (x := 0) (V := V) (by linarith) (by linarith) hV m0 (by simpa using m0))
    · obtain ⟨hy, k⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨(mem_filter.1 hy).1, fun e => ?_, ?_⟩
      · have := WV y hy; rw [e] at this; simp at this
      · rw [sub_zero]; exact (le_max_right _ _).trans k
    · exact Real.rpow_nonneg (by exact_mod_cast (hV y (mem_filter.1 hy).1).le) _
  have s3 : ∑ y ∈ W with Tm L y ≤ τ, b y * Tm L y ^ (-(2 * q)) ≤ K3 * τ ^ (D - 2 * q) := inc b0 (fun y _ => t0 y) A0.le (by linarith) τ0 (by rw [hD]; linarith) fun m m0 => cnt m m0.le
  have s4 : ∑ y ∈ W with τ < Tm L y, b y * Tm L y ^ (-(2 * q + 2 + 2 * α)) ≤ K4 * τ ^ (D - (2 * q + 2 + 2 * α)) := dec b0 A0.le (by linarith) τ0 (by rw [hD]; linarith) fun m hm => cnt m (τ0.le.trans hm)
  -- the pointwise bound
  set c1 := 64 * (h ^ (q - 3) * τ ^ (-(2 * q))) with hc1
  set c2 := 16 * (h ^ α * τ ^ (-(2 * q))) with hc2
  set c3 := 16 * (h ^ α * τ ^ (-(2 + 2 * α))) with hc3
  set c4 := 81 * h ^ α with hc4
  have p1 : 0 ≤ c1 := by positivity
  have p2 : 0 ≤ c2 := by positivity
  have p3 : 0 ≤ c3 := by positivity
  have p4 : 0 ≤ c4 := by positivity
  have pt : ∑ y ∈ W, term α q L x y ≤ c1 * ∑ y ∈ W with (nrm (y - x) : ℝ) ≤ h / 2, 1 * (nrm (y - x) : ℝ) ^ (-2 : ℝ) + c2 * ∑ y ∈ W with h / 2 < (nrm (y - x) : ℝ), b y * (nrm (y - x) : ℝ) ^ (-(2 + 2 * α))
      + c3 * ∑ y ∈ W with Tm L y ≤ τ, b y * Tm L y ^ (-(2 * q)) + c4 * ∑ y ∈ W with τ < Tm L y, b y * Tm L y ^ (-(2 * q + 2 + 2 * α)) := by
    simp only [sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y hy => ?_
    have B := b0 y hy
    have q1 : 0 ≤ c1 * (1 * (nrm (y - x) : ℝ) ^ (-2 : ℝ)) := by have := r0 y hy; positivity
    have q2 : 0 ≤ c2 * (b y * (nrm (y - x) : ℝ) ^ (-(2 + 2 * α))) := mul_nonneg p2 (mul_nonneg B (Real.rpow_nonneg (r0 y hy).le _))
    have q3 : 0 ≤ c3 * (b y * Tm L y ^ (-(2 * q))) := mul_nonneg p3 (mul_nonneg B (Real.rpow_nonneg (t0 y).le _))
    have q4 : 0 ≤ c4 * (b y * Tm L y ^ (-(2 * q + 2 + 2 * α))) := mul_nonneg p4 (mul_nonneg B (Real.rpow_nonneg (t0 y).le _))
    simp only [mul_ite, mul_zero]
    rcases le_or_gt (nrm (y - x) : ℝ) (h / 2) with c | c
    · have k := term_near hα α1 hq qα hL hx (WV y hy) (Wn y hy) c
      change _ ≤ c1 * _ at k
      rw [ite_eq_left c]; split_ifs <;> linarith
    rcases le_or_gt (nrm (y - x) : ℝ) (τ / 2) with d | d
    · have k := term_mid hα α1 hq qα hL hx (WV y hy) (Wn y hy) d
      change _ ≤ c2 * (b y * _) at k
      rw [ite_eq_left c]; split_ifs <;> linarith
    rcases le_or_gt (Tm L y) τ with e | e
    · have k := term_low hα α1 hq qα hL hx (WV y hy) (Wn y hy) d
      change _ ≤ c3 * (b y * _) at k
      rw [ite_eq_left e]; split_ifs <;> linarith
    · have k := term_high hα α1 hq qα hL hx (WV y hy) (Wn y hy) d
      change _ ≤ c4 * (b y * _) at k
      rw [ite_eq_left e]; split_ifs <;> linarith
  -- the powers
  set Z := h ^ (q - 1) * τ ^ (-(2 * q)) with hZ
  have z0 : 0 < Z := by positivity
  have e1 : c1 * (h / 2) ^ ((4 : ℝ) - 2) ≤ 64 * Z := by
    have : (h / 2) ^ ((4 : ℝ) - 2) ≤ h ^ (2 : ℝ) := by norm_num; nlinarith [sq_nonneg h]
    calc _ ≤ c1 * h ^ (2 : ℝ) := by gcongr
      _ = 64 * (h ^ (q - 3) * h ^ (2 : ℝ) * τ ^ (-(2 * q))) := by rw [hc1]; ring
      _ = _ := by rw [← Real.rpow_add h0, show q - 3 + 2 = q - 1 by ring]
  have e2 : c2 * (h / 2) ^ (D - (2 + 2 * α)) ≤ 32 * Z := by
    have : (h / 2) ^ (D - (2 + 2 * α)) ≤ 2 * h ^ (q - 1 - α) := by
      rw [show D - (2 + 2 * α) = q - 1 - α by rw [hD]; ring, Real.div_rpow h0.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -(q - 1 - α) ≤ 1)
    calc _ ≤ c2 * (2 * h ^ (q - 1 - α)) := by gcongr
      _ = 32 * (h ^ α * h ^ (q - 1 - α) * τ ^ (-(2 * q))) := by rw [hc2]; ring
      _ = _ := by rw [← Real.rpow_add h0, show α + (q - 1 - α) = q - 1 by ring]
  have low : h ^ α * τ ^ (-1 - α - q) ≤ Z := by
    have : h ^ (1 + α - q) ≤ τ ^ (1 + α - q) := Real.rpow_le_rpow h0.le hT (by linarith)
    calc _ = h ^ (q - 1) * (h ^ (1 + α - q) * τ ^ (-1 - α - q)) := by rw [← mul_assoc, ← Real.rpow_add h0]; congr 2; ring
      _ ≤ h ^ (q - 1) * (τ ^ (1 + α - q) * τ ^ (-1 - α - q)) := by gcongr
      _ = _ := by rw [← Real.rpow_add τ0, hZ]; congr 2; ring
  have e3 : c3 * τ ^ (D - 2 * q) ≤ 16 * Z := by
    calc _ = 16 * (h ^ α * (τ ^ (-(2 + 2 * α)) * τ ^ (D - 2 * q))) := by rw [hc3]; ring
      _ = 16 * (h ^ α * τ ^ (-1 - α - q)) := by rw [← Real.rpow_add τ0]; congr 3; rw [hD]; ring
      _ ≤ _ := by gcongr
  have e4 : c4 * τ ^ (D - (2 * q + 2 + 2 * α)) ≤ 81 * Z := by
    calc _ = 81 * (h ^ α * τ ^ (-1 - α - q)) := by rw [hc4, mul_assoc]; congr 3; rw [hD]; ring
      _ ≤ _ := by gcongr
  refine pt.trans ?_
  have f1 := mul_le_mul_of_nonneg_left s1 p1
  have f2 := mul_le_mul_of_nonneg_left s2 p2
  have f3 := mul_le_mul_of_nonneg_left s3 p3
  have f4 := mul_le_mul_of_nonneg_left s4 p4
  have g1 := mul_le_mul_of_nonneg_left e1 k1.le
  have g2 := mul_le_mul_of_nonneg_left e2 k2.le
  have g3 := mul_le_mul_of_nonneg_left e3 k3.le
  have g4 := mul_le_mul_of_nonneg_left e4 k4.le
  linarith

end DSTriviality.HalfDyad
