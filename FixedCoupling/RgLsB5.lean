import FixedCoupling.RgCrT4
import FixedCoupling.RgLsB4
import FixedCoupling.RgStF1b
import FixedCoupling.RgStE6
import FixedCoupling.RgClos3
/-!
Package S4b (second half), part 5: geometry of big blocks. Distances of sites and of blocks, the size of a neighbourhood of a connected set of blocks,
and sums over connected sets that contain a given block (`lsB_animal`).
-/
open Finset
namespace Rg
variable {L N j : ℕ} [NeZero L]

lemma lsB_sum_bi {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b _ => hf b
    linarith

lemma lsB_len_pi {n : ℕ} [NeZero n] (v : Fin 4 → ℤ) : cov_len (sob_pi n v) ≤ ∑ i, (v i).natAbs :=
  sum_le_sum fun i _ => ZMod.natAbs_min_of_le_div_two n _ _ (by rw [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)

lemma lsB_near (hj : j ≤ N) {k : ℕ} {x y : norm_Site 4 (L ^ N)} (h : st_bk j y ∈ bnd_box k (st_bk j x : st_Blk L N j)) :
    cov_len (y - x) ≤ 4 * (k + 1) * L ^ j := by
  have h1 := (st_mem_nb hj k).2 h
  have h2 : x ∈ st_nb 0 (st_bk j x : st_Blk L N j) := stF_self_nb hj 0 x
  obtain ⟨n, hn, e1⟩ := h1
  obtain ⟨n', hn', e2⟩ := h2
  have e : y - x = sob_pi (L ^ N) (n - n') := by rw [← e1, ← e2]; funext i; simp [sob_pi]
  rw [e]
  refine (lsB_len_pi _).trans ?_
  have : ∀ i ∈ (univ : Finset (Fin 4)), ((n - n') i).natAbs ≤ (k + 1) * L ^ j := fun i _ => by
    have a1 := hn i; have a2 := hn' i
    simp only [sob_sh] at a1 a2
    simp only [Pi.sub_apply]
    push_cast at a1 a2
    zify
    rw [abs_le]
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]
  refine (sum_le_sum this).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

lemma lsB_far (hj : j ≤ N) {k : ℕ} {x y : norm_Site 4 (L ^ N)} (h : cov_len (y - x) ≤ k * L ^ j) :
    st_bk j y ∈ bnd_box k (st_bk j x : st_Blk L N j) := by
  refine (stF_box_iff hj k _ _).2 ⟨x, y, rfl, rfl, fun i => ((y - x) i).valMinAbs, fun i => ?_, fun i => by simp⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast (single_le_sum (f := fun i => ((y - x) i).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h

lemma lsB_fib (hj : j ≤ N) (b : st_Blk L N j) : (univ.filter fun x : norm_Site 4 (L ^ N) => st_bk j x = b).card = (L ^ j) ^ 4 := by
  rw [← stE_card hj b]; congr 1; ext x; simp [st_mem_bl hj]

/-- Two blocks of a connected set. -/
lemma lsB_conn {n : ℕ} {Y : Finset (Fin 4 → ZMod n)} (hY : Conn (clos_torus n) Y) {b : Fin 4 → ZMod n} (hb : b ∈ Y) : ∀ c ∈ Y, c ∈ bnd_box Y.card b := by
  have key : ∀ k : ℕ, k + 1 ≤ Y.card → ∃ Z ⊆ Y, b ∈ Z ∧ k + 1 ≤ Z.card ∧ ∀ c ∈ Z, c ∈ bnd_box k b := by
    intro k
    induction k with
    | zero => intro _; exact ⟨{b}, by simpa using hb, by simp, by simp, fun c hc => by
        rw [mem_singleton.1 hc]; exact bnd_mem_box.2 ⟨0, by simp, by simp⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨Z, h1, h2, h3, h4⟩ := ih (by omega)
      by_cases he : Z = Y
      · exact ⟨Z, h1, h2, by rw [he]; exact hk, fun c hc => bnd_box_mono (Nat.le_succ _) _ (h4 c hc)⟩
      · obtain ⟨y, hy, v, hv, hvZ, ha⟩ := clos_edge _ Y Z hY h1 ⟨b, h2⟩ he
        refine ⟨insert v Z, insert_subset hv h1, mem_insert_of_mem h2, by rw [card_insert_of_notMem hvZ]; omega, fun c hc => ?_⟩
        rcases mem_insert.1 hc with rfl | hc
        · choose z hz hz' using bnd_step_torus n y c ha
          exact crT_box_trans (h4 y hy) (bnd_mem_box.2 ⟨z, by simpa using hz, hz'⟩)
        · exact bnd_box_mono (Nat.le_succ _) _ (h4 c hc)
  have hpos : 0 < Y.card := card_pos.2 ⟨b, hb⟩
  obtain ⟨Z, h1, _, h3, h4⟩ := key (Y.card - 1) (by omega)
  have : Z = Y := eq_of_subset_of_card_le h1 (by omega)
  exact fun c hc => bnd_box_mono (by omega) _ (h4 c (this ▸ hc))

/-- Sites whose block is within `k` blocks of `Y`. -/
def lsB_N (k : ℕ) (Y : Finset (st_Blk L N j)) (x : norm_Site 4 (L ^ N)) : Prop := ∃ b ∈ Y, st_bk j x ∈ bnd_box k b

lemma lsB_N_len (hj : j ≤ N) {k k' : ℕ} {Y : Finset (st_Blk L N j)} (hY : Conn (st_G L N j) Y) {x y : norm_Site 4 (L ^ N)} (hx : lsB_N k Y x) (hy : lsB_N k' Y y) :
    cov_len (y - x) ≤ 4 * (k + k' + Y.card + 1) * L ^ j := by
  obtain ⟨b, hb, h1⟩ := hx
  obtain ⟨c, hc, h2⟩ := hy
  refine lsB_near hj ?_
  have := crT_box_trans (crT_box_trans (crT_box_symm h1) (lsB_conn hY hb c hc)) h2
  exact bnd_box_mono (by omega) _ this

open Classical in
lemma lsB_N_card (hj : j ≤ N) (k : ℕ) (Y : Finset (st_Blk L N j)) :
    (univ.filter fun x => lsB_N k Y x).card ≤ (2 * k + 1) ^ 4 * Y.card * (L ^ j) ^ 4 := by
  have : (univ.filter fun x => lsB_N k Y x) ⊆ Y.biUnion fun b => (bnd_box k b).biUnion fun c => univ.filter fun x : norm_Site 4 (L ^ N) => st_bk j x = c := fun x hx => by
    obtain ⟨b, hb, h⟩ := (mem_filter.1 hx).2
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨b, hb, _, h, rfl⟩
  refine (card_le_card this).trans (card_biUnion_le.trans ((sum_le_sum (g := fun _ => (2 * k + 1) ^ 4 * (L ^ j) ^ 4) fun b _ => ?_).trans (le_of_eq ?_)))
  · refine card_biUnion_le.trans ?_
    rw [sum_congr rfl fun c _ => lsB_fib hj c, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (bnd_card_box k b)
  · rw [sum_const, smul_eq_mul]; ring

open Classical in
/-- The sum over connected sets through a block. -/
theorem lsB_animal {n : ℕ} [NeZero n] (b : Fin 4 → ZMod n) (v : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ k, v k ≤ C * (1 / 12800) ^ k) :
    ∑ Y ∈ univ.filter (fun Y : Finset (Fin 4 → ZMod n) => Conn (clos_torus n) Y ∧ b ∈ Y), v Y.card ≤ 2 * C := by
  set A := univ.filter fun Y : Finset (Fin 4 → ZMod n) => Conn (clos_torus n) Y ∧ b ∈ Y
  set K := (univ : Finset (Fin 4 → ZMod n)).card + 1
  have h1 : ∀ Y ∈ A, Y.card ∈ range K := fun Y _ => mem_range.2 (Nat.lt_succ_of_le (card_le_card (subset_univ Y)))
  rw [← sum_fiberwise_of_maps_to h1]
  have h2 : ∀ k ∈ range K, ∑ Y ∈ A.filter (fun Y => Y.card = k), v Y.card ≤ C * (1 / 2) ^ k := fun k _ => by
    rw [sum_congr rfl fun Y hY => by rw [(mem_filter.1 hY).2], sum_const, nsmul_eq_mul]
    have h3 : (A.filter fun Y => Y.card = k).card ≤ 6400 ^ k := by
      have := (clos_count_torus n b k).2
      rw [← Set.ncard_coe_finset]
      refine le_trans (le_of_eq ?_) this
      congr 1; ext Y; simp [A, and_assoc]
    have h4 : ((A.filter fun Y => Y.card = k).card : ℝ) ≤ 6400 ^ k := by exact_mod_cast h3
    calc _ ≤ ((A.filter fun Y => Y.card = k).card : ℝ) * (C * (1 / 12800) ^ k) := mul_le_mul_of_nonneg_left (h k) (Nat.cast_nonneg _)
      _ ≤ 6400 ^ k * (C * (1 / 12800) ^ k) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = C * (6400 * (1 / 12800)) ^ k := by rw [mul_pow]; ring
      _ = _ := by norm_num
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum]
  have h5 : ∑ k ∈ range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
    have := summable_geometric_two.sum_le_tsum (range K) fun k _ => by positivity
    rwa [tsum_geometric_two] at this
  nlinarith

open Classical in
/-- The sum over connected sets that come within `k` blocks of a site. -/
theorem lsB_animalN (k : ℕ) (x : norm_Site 4 (L ^ N)) (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) (C : ℝ) (hC : 0 ≤ C) (h : ∀ k, v k ≤ C * (1 / 12800) ^ k) :
    ∑ Y ∈ univ.filter (fun Y : Finset (st_Blk L N j) => Conn (st_G L N j) Y ∧ lsB_N k Y x), v Y.card ≤ (2 * k + 1) ^ 4 * (2 * C) := by
  have : (univ.filter fun Y : Finset (st_Blk L N j) => Conn (st_G L N j) Y ∧ lsB_N k Y x) ⊆
      (bnd_box k (st_bk j x : st_Blk L N j)).biUnion fun b => univ.filter fun Y : Finset (st_Blk L N j) => Conn (st_G L N j) Y ∧ b ∈ Y := fun Y hY => by
    obtain ⟨h1, b, hb, h2⟩ := (mem_filter.1 hY).2
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨b, crT_box_symm h2, h1, hb⟩
  refine (sum_le_sum_of_subset_of_nonneg this fun Y _ _ => hv _).trans ?_
  refine (lsB_sum_bi _ _ (fun Y : Finset (st_Blk L N j) => v Y.card) fun Y => hv Y.card).trans ?_
  have h6 : ∀ b ∈ bnd_box k (st_bk j x : st_Blk L N j), ∑ Y ∈ univ.filter (fun Y : Finset (st_Blk L N j) => Conn (st_G L N j) Y ∧ b ∈ Y), v Y.card ≤ 2 * C := fun b _ => by
    have h8 := lsB_animal (n := L ^ (N - j)) b v C hC h
    refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) h8
    ext Y; simp only [mem_filter, mem_univ, true_and]
  refine (sum_le_card_nsmul _ _ _ h6).trans ?_
  have h7 : ((bnd_box k (st_bk j x : st_Blk L N j)).card : ℝ) ≤ (((2 * k + 1) ^ 4 : ℕ) : ℝ) := Nat.cast_le.2 (bnd_card_box k (st_bk j x : st_Blk L N j))
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (h7.trans (le_of_eq ?_)) (by positivity)
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- The numbers. -/
theorem lsB_num (p : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (k:ℝ) ^ p * Real.exp (3 / 10 * k) * (1 / 10) ^ (5 * k) ≤ C * (1 / 12800) ^ k := by
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one p (r := (1 / 2 : ℝ)) (by rw [abs_of_pos] <;> norm_num)
  obtain ⟨C, hC⟩ := h1.bddAbove_range
  refine ⟨max C 1, by positivity, fun k => ?_⟩
  have h2 : (k:ℝ) ^ p * (1 / 2) ^ k ≤ max C 1 := (hC ⟨k, rfl⟩).trans (le_max_left _ _)
  have h3 : Real.exp (3 / 10 * k) ≤ (27183 / 10000) ^ k := by
    rw [← Real.rpow_natCast, ← Real.exp_one_rpow]
    refine (Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp zero_le_one) (z := (k:ℝ)) (by nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])).trans ?_
    exact Real.rpow_le_rpow (by positivity) (by linarith [Real.exp_one_lt_d9]) (by positivity)
  calc _ ≤ (k:ℝ) ^ p * (27183 / 10000) ^ k * (1 / 10) ^ (5 * k) := by gcongr
    _ = (k:ℝ) ^ p * (27183 / 10000 * (1 / 10) ^ 5 * 12800) ^ k * (1 / 12800) ^ k := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_assoc _ _ ((1 / 12800 : ℝ) ^ k), mul_assoc _ _ ((1 / 12800 : ℝ) ^ k), ← mul_pow 12800 (1 / 12800 : ℝ)]
      norm_num; ring
    _ ≤ (k:ℝ) ^ p * (1 / 2) ^ k * (1 / 12800) ^ k := by gcongr; norm_num
    _ ≤ _ := by gcongr
end Rg
