import FixedCoupling.RgLnC1
/-!
Package S4a: sums over the torus `(ℤ/n)⁴` of powers of `r + |z|`, `|z| < T`, `1/2 ≤ r ≤ T`:
`∑ (r+|z|)^(-e) ≤ 1000 W(e)`, `W(2) = T²`, `W(3) = T`, `W(4) = 1 + log(T/r)`, `W(e) = r^(4-e)` for `e ≥ 5`.
-/
open Finset
namespace Rg
section
variable {n : ℕ} [NeZero n]

lemma ln_cardA (k : ℕ) : (univ.filter fun v : ZMod n => v.valMinAbs.natAbs = k).card ≤ 2 := by
  refine (card_le_card_of_injOn (t := ({(k:ℤ), -(k:ℤ)} : Finset ℤ)) (fun v => v.valMinAbs) ?_ ?_).trans card_le_two
  · intro v hv
    have : v.valMinAbs.natAbs = k := by simpa using hv
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · exact fun v _ w _ h => ZMod.injective_valMinAbs h

lemma ln_cardB (k : ℕ) : (univ.filter fun v : ZMod n => v.valMinAbs.natAbs ≤ k).card ≤ 2 * k + 1 := by
  have h := card_le_card_of_injOn (s := univ.filter fun v : ZMod n => v.valMinAbs.natAbs ≤ k)
    (t := Finset.Icc (-(k:ℤ)) k) (fun v => v.valMinAbs) (fun v hv => by
      have : v.valMinAbs.natAbs ≤ k := by simpa using hv
      simp only [coe_Icc, Set.mem_Icc]; omega) (fun v _ w _ h => ZMod.injective_valMinAbs h)
  rw [Int.card_Icc] at h; omega

/-- The sup distance. -/
def ln_sup (z : norm_Site 4 n) : ℕ := univ.sup fun i => (z i).valMinAbs.natAbs

lemma ln_sup_le (z : norm_Site 4 n) : ln_sup z ≤ cov_len z :=
  Finset.sup_le fun i _ => single_le_sum (f := fun i => (z i).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma ln_shell_card (k : ℕ) : (univ.filter fun z : norm_Site 4 n => ln_sup z = k).card ≤ 8 * (2 * k + 1) ^ 3 := by
  classical
  set A := univ.filter fun v : ZMod n => v.valMinAbs.natAbs = k
  set B := univ.filter fun v : ZMod n => v.valMinAbs.natAbs ≤ k
  have hsub : (univ.filter fun z : norm_Site 4 n => ln_sup z = k) ⊆
      univ.biUnion fun i : Fin 4 => Fintype.piFinset fun j => if j = i then A else B := by
    intro z hz
    have hz : ln_sup z = k := by simpa using hz
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ univ_nonempty fun i => (z i).valMinAbs.natAbs
    refine mem_biUnion.2 ⟨i, mem_univ _, Fintype.mem_piFinset.2 fun j => ?_⟩
    by_cases h : j = i
    · subst h; simp only [if_true, A, mem_filter, mem_univ, true_and]; rw [← hz]; exact hi.symm
    · simp only [h, if_false, B, mem_filter, mem_univ, true_and]; rw [← hz]
      exact le_sup (f := fun i => (z i).valMinAbs.natAbs) (mem_univ j)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have h1 : ∀ i : Fin 4, (Fintype.piFinset fun j => if j = i then A else B).card ≤ 2 * (2 * k + 1) ^ 3 := by
    intro i
    rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i)]
    simp only [if_true]
    refine Nat.mul_le_mul (ln_cardA k) ?_
    calc _ ≤ ∏ _j ∈ univ.erase i, (2 * k + 1) := prod_le_prod' fun j hj => by
          rw [if_neg (ne_of_mem_erase hj)]; exact ln_cardB k
      _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ i)]; simp
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  simp; omega

lemma ln_shell (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) {K : ℕ} (s : Finset (norm_Site 4 n)) (hs : ∀ z ∈ s, ln_sup z < K) :
    ∑ z ∈ s, g (ln_sup z) ≤ ∑ k ∈ range K, 8 * (2 * (k:ℝ) + 1) ^ 3 * g k := by
  rw [← sum_fiberwise_of_maps_to (g := ln_sup) (t := range K) fun z hz => mem_range.2 (hs z hz)]
  refine sum_le_sum fun k _ => ?_
  calc _ = ∑ z ∈ s.filter fun z => ln_sup z = k, g k := sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2]
    _ = ((s.filter fun z => ln_sup z = k).card : ℝ) * g k := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (hg k)
      have := (card_le_card (filter_subset_filter _ (subset_univ s))).trans (ln_shell_card (n := n) k)
      exact_mod_cast this
end

lemma ln_sum_inv {r : ℝ} (hr : 0 < r) (K : ℕ) : ∑ k ∈ range (K + 1), (r + k)⁻¹ ≤ r⁻¹ + Real.log ((r + K) / r) := by
  induction K with
  | zero => simp [hr.ne']
  | succ K ih =>
    rw [sum_range_succ]
    have h0 : 0 < r + K := by positivity
    have h1 : 0 < r + (K + 1 : ℕ) := by positivity
    have h2 := Real.one_sub_inv_le_log_of_pos (div_pos h1 h0)
    have h3 : Real.log ((r + (K+1 : ℕ)) / r) = Real.log ((r + K) / r) + Real.log ((r + (K+1:ℕ)) / (r + K)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    have h4 : 1 - ((r + (K+1:ℕ)) / (r + K))⁻¹ = (r + (K+1:ℕ))⁻¹ := by
      rw [inv_div]; field_simp; push_cast; ring
    rw [h4] at h2
    rw [h3]; linarith

lemma ln_sum_inv2 {r : ℝ} (hr : 0 < r) (K : ℕ) : ∑ k ∈ range (K + 1), ((r + k) ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ + r⁻¹ - (r + K)⁻¹ := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have h0 : 0 < r + K := by positivity
    have h2 : ((r + (K+1:ℕ)) ^ 2)⁻¹ ≤ (r + K)⁻¹ - (r + (K+1:ℕ))⁻¹ := by
      push_cast
      rw [inv_sub_inv (by positivity) (by positivity), ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- The size of `∑_(|z|<T) (r+|z|)^(-e)`. -/
noncomputable def ln_W (r T : ℝ) (e : ℕ) : ℝ :=
  if e ≤ 2 then T ^ 2 else if e = 3 then T else if e = 4 then 1 + Real.log (T / r) else (r ^ (e - 4))⁻¹

lemma ln_W_nonneg {r T : ℝ} (hr : 0 < r) (hT : r ≤ T) (e : ℕ) : 0 ≤ ln_W r T e := by
  have : 0 ≤ Real.log (T / r) := Real.log_nonneg ((one_le_div hr).2 hT)
  have : 0 < T := hr.trans_le hT
  unfold ln_W; split_ifs <;> positivity

theorem ln_sum_W {n : ℕ} [NeZero n] {r T : ℝ} (hr : 1/2 ≤ r) (hT : r ≤ T) {e : ℕ} (he : 2 ≤ e) (s : Finset (norm_Site 4 n))
    (hs : ∀ z ∈ s, (cov_len z : ℝ) < T) : ∑ z ∈ s, ((r + cov_len z) ^ e)⁻¹ ≤ 1000 * ln_W r T e := by
  have hr0 : 0 < r := by linarith
  have hT0 : 0 < T := by linarith
  obtain ⟨K, hK⟩ : ∃ K, ⌈T⌉₊ = K + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 hT0).ne'
  have hK1 : (K:ℝ) < T := by
    have := Nat.ceil_lt_add_one hT0.le
    rw [hK] at this; push_cast at this; linarith
  have h1 : ∑ z ∈ s, ((r + cov_len z) ^ e)⁻¹ ≤ 64 * ∑ k ∈ range (K + 1), (r + k) ^ 3 * ((r + k) ^ e)⁻¹ := by
    calc _ ≤ ∑ z ∈ s, ((r + ln_sup z) ^ e)⁻¹ := by
          refine sum_le_sum fun z _ => ?_
          have : (ln_sup z : ℝ) ≤ cov_len z := by exact_mod_cast ln_sup_le z
          gcongr
      _ ≤ _ := ln_shell (fun k => ((r + k) ^ e)⁻¹) (fun k => by positivity) s (K := K + 1) fun z hz => by
          rw [← hK]; refine Nat.lt_ceil.2 (lt_of_le_of_lt ?_ (hs z hz)); exact_mod_cast ln_sup_le z
      _ ≤ _ := by
          rw [mul_sum]
          refine sum_le_sum fun k _ => ?_
          have h2 : (2 * (k:ℝ) + 1) ^ 3 ≤ (2 * (r + k)) ^ 3 := by gcongr; linarith
          calc _ ≤ 8 * (2 * (r + k)) ^ 3 * ((r + k) ^ e)⁻¹ := by gcongr
            _ = _ := by ring
  refine h1.trans ?_
  have hk0 : ∀ k : ℕ, 0 < r + k := fun k => by positivity
  have hKc : ((K:ℝ) + 1) ≤ 3 * T := by linarith
  unfold ln_W
  split_ifs with h2 h3 h4
  · obtain rfl : e = 2 := le_antisymm h2 he
    have h5 : ∑ k ∈ range (K + 1), (r + k) ^ 3 * ((r + k) ^ 2)⁻¹ ≤ ∑ _k ∈ range (K + 1), (2 * T) := by
      refine sum_le_sum fun k hk => ?_
      have : (k:ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hk)
      have h6 := hk0 k
      rw [show (r + k) ^ 3 * ((r + k) ^ 2)⁻¹ = r + k by field_simp]; linarith
    rw [sum_const, card_range, nsmul_eq_mul] at h5; push_cast at h5
    nlinarith
  · subst h3
    have h5 : ∑ k ∈ range (K + 1), (r + k) ^ 3 * ((r + k) ^ 3)⁻¹ = K + 1 := by
      rw [sum_congr rfl fun k _ => mul_inv_cancel₀ (pow_ne_zero 3 (hk0 k).ne')]; simp
    rw [h5]; linarith
  · subst h4
    have h5 : ∑ k ∈ range (K + 1), (r + k) ^ 3 * ((r + k) ^ 4)⁻¹ = ∑ k ∈ range (K + 1), (r + k)⁻¹ :=
      sum_congr rfl fun k _ => by have := hk0 k; field_simp
    have h6 := ln_sum_inv hr0 K
    have h7 : r⁻¹ ≤ 2 := by rw [inv_le_comm₀ hr0 (by norm_num)]; linarith
    have h8 : Real.log ((r + K) / r) ≤ Real.log 2 + Real.log (T / r) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [← mul_div_assoc]; gcongr; linarith
    have h9 := Real.log_two_lt_d9
    have h10 : 0 ≤ Real.log (T / r) := Real.log_nonneg ((one_le_div hr0).2 hT)
    rw [h5]; linarith
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 5 := ⟨e - 5, by omega⟩
    have h5 : ∑ k ∈ range (K + 1), (r + k) ^ 3 * ((r + k) ^ (j + 5))⁻¹ ≤ (r ^ j)⁻¹ * ∑ k ∈ range (K + 1), ((r + k) ^ 2)⁻¹ := by
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      have h6 := hk0 k
      calc _ = ((r + k) ^ j)⁻¹ * ((r + k) ^ 2)⁻¹ := by
            rw [show j + 5 = j + 2 + 3 by ring, pow_add _ (j+2) 3, pow_add _ j 2]; field_simp
        _ ≤ _ := by gcongr; linarith
    have h6 := ln_sum_inv2 hr0 K
    have h7 : (r ^ 2)⁻¹ ≤ 2 * r⁻¹ := by
      rw [pow_two, mul_inv]
      have : r⁻¹ ≤ 2 := by rw [inv_le_comm₀ hr0 (by norm_num)]; linarith
      gcongr
    have h8 : 0 < (r + K)⁻¹ := inv_pos.2 (hk0 K)
    have h9 : (r ^ (j + 5 - 4))⁻¹ = (r ^ j)⁻¹ * r⁻¹ := by rw [show j + 5 - 4 = j + 1 by omega, pow_succ, mul_inv]
    rw [h9]
    have h10 : 0 < (r ^ j)⁻¹ := by positivity
    have h11 : 0 < r⁻¹ := by positivity
    calc _ ≤ 64 * ((r ^ j)⁻¹ * (3 * r⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by norm_num)
          refine mul_le_mul_of_nonneg_left ?_ h10.le
          linarith
      _ ≤ _ := by nlinarith [mul_pos h10 h11]
end Rg
