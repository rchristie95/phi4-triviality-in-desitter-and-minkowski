import FixedCoupling.RgLsA2
import FixedCoupling.RgFlDef
/-!
Package S4b (first half), part 3: geometry. Small blocks of side `r = L^J`, big blocks of side `S = L^{J+m}`; `lsA_up` is the big block of a small block.
* `lsA_near`: fields near two small blocks at distance `≤ S - 36 r` belong to equal or touching big blocks;
* `lsA_bl_up`: a big block is the disjoint union of `L^{4m}` small blocks;
* `lsA_nb_up`: 17 layers of small blocks are inside one layer of big blocks.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Rg
variable {L N J m : ℕ} [NeZero L]

/-- The big block of a small block. -/
def lsA_up (m : ℕ) (b : st_Blk L N J) : st_Blk L N (J + m) := st_bk (J + m) (st_cor b)

omit [NeZero L] in
lemma lsA_cor_eq (b : st_Blk L N J) : st_cor b = sob_pi (L ^ N) (st_co b) := rfl

lemma lsA_mem_nb {j k : ℕ} {b : st_Blk L N j} {x : norm_Site 4 (L ^ N)} :
    x ∈ st_nb k b ↔ ∃ n : Fin 4 → ℤ, (∀ i, st_co b i - (k * L ^ j : ℕ) ≤ n i ∧ n i < st_co b i + ((k + 1) * L ^ j : ℕ)) ∧ sob_pi (L ^ N) n = x := by
  unfold st_nb sob_nb sob_cube
  refine exists_congr fun n => and_congr_left fun _ => forall_congr' fun i => and_congr Iff.rfl ?_
  simp only [sob_sh]; push_cast; constructor <;> intro h <;> linarith

lemma lsA_adj {n : ℕ} {a b : Fin 4 → ZMod n} (h : b ∈ bnd_box 1 a) : a = b ∨ (clos_torus n).Adj a b := by
  obtain ⟨z, hz, h⟩ := bnd_mem_box.1 h
  by_cases e : a = b
  · exact Or.inl e
  refine Or.inr ⟨e, fun i => ?_⟩
  have h1 := abs_le.1 (hz i)
  have h2 := h i
  have : z i = -1 ∨ z i = 0 ∨ z i = 1 := by push_cast at h1; omega
  rcases this with q | q | q <;> rw [q] at h2 <;> push_cast at h2
  · exact Or.inr (Or.inl (by rw [h2]; ring))
  · exact Or.inl (by rw [h2]; ring)
  · exact Or.inr (Or.inr h2)

/-- Sites at distance at most one block side. -/
lemma lsA_site_near {j : ℕ} (hj : j ≤ N) (x : norm_Site 4 (L ^ N)) (z : Fin 4 → ℤ) (hz : ∀ i, |z i| ≤ (L ^ j : ℕ)) :
    (st_bk j x : st_Blk L N j) = st_bk j (x + sob_pi (L ^ N) z) ∨ (st_G L N j).Adj (st_bk j x) (st_bk j (x + sob_pi (L ^ N) z)) := by
  refine lsA_adj ((st_mem_nb hj 1).1 ?_)
  have h1 : x ∈ st_bl (st_bk j x : st_Blk L N j) := (st_mem_bl hj).2 rfl
  rw [st_bl, sob_mem_bl] at h1
  obtain ⟨n, hn, hx⟩ := h1
  refine lsA_mem_nb.2 ⟨n + z, fun i => ?_, ?_⟩
  · have h2 := hn i; have h3 := abs_le.1 (hz i)
    simp only [Pi.add_apply]; push_cast at *; constructor <;> linarith
  · conv_rhs => rw [← hx]
    funext i; simp [sob_pi]

lemma lsA_len {n : ℕ} (v : Fin 4 → ZMod n) : ∃ w : Fin 4 → ℤ, (∀ i, |w i| ≤ cov_len v) ∧ sob_pi n w = v := by
  refine ⟨fun i => (v i).valMinAbs, fun i => ?_, ?_⟩
  · rw [cov_len, ← Int.natCast_natAbs]
    exact_mod_cast single_le_sum (f := fun i => (v i).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  · funext i; simp [sob_pi]

theorem lsA_near (hj : J + m ≤ N) {b b' : st_Blk L N J} {x y : norm_Site 4 (L ^ N)} (hx : x ∈ st_nb 17 b) (hy : y ∈ st_nb 17 b')
    (h : cov_len (y - x) + 36 * L ^ J ≤ L ^ (J + m)) : lsA_up m b = lsA_up m b' ∨ (st_G L N (J + m)).Adj (lsA_up m b) (lsA_up m b') := by
  obtain ⟨n, hn, rfl⟩ := lsA_mem_nb.1 hx
  obtain ⟨n', hn', rfl⟩ := lsA_mem_nb.1 hy
  obtain ⟨w, hw, hw'⟩ := lsA_len (sob_pi (L ^ N) n' - sob_pi (L ^ N) n)
  have e : st_cor b' = st_cor b + sob_pi (L ^ N) (st_co b' - n' + w + (n - st_co b)) := by
    rw [lsA_cor_eq, lsA_cor_eq]
    have a : ∀ u v : Fin 4 → ℤ, sob_pi (L ^ N) (u + v) = sob_pi (L ^ N) u + sob_pi (L ^ N) v := fun u v => by funext i; simp [sob_pi]
    have a' : ∀ u v : Fin 4 → ℤ, sob_pi (L ^ N) (u - v) = sob_pi (L ^ N) u - sob_pi (L ^ N) v := fun u v => by funext i; simp [sob_pi]
    rw [a, a, a', a', hw']; abel
  rw [lsA_up, lsA_up, e]
  refine lsA_site_near hj _ _ fun i => ?_
  have h1 := hn i; have h2 := hn' i; have h3 := abs_le.1 (hw i)
  have h4 : ((cov_len (sob_pi (L ^ N) n' - sob_pi (L ^ N) n) + 36 * L ^ J : ℕ) : ℤ) ≤ (L ^ (J + m) : ℕ) := by exact_mod_cast h
  rw [abs_le]; simp only [Pi.add_apply, Pi.sub_apply]; push_cast at *
  constructor <;> linarith

/-- Touching small blocks have equal or touching big blocks. -/
theorem lsA_up_adj (hj : J + m ≤ N) {b b' : st_Blk L N J} (h : (st_G L N J).Adj b b') : lsA_up m b = lsA_up m b' ∨ (st_G L N (J + m)).Adj (lsA_up m b) (lsA_up m b') := by
  have h1 : ∀ i, ∃ z : ℤ, |z| ≤ 1 ∧ b' i = b i + z := fun i => by
    rcases h.2 i with q | q | q
    · exact ⟨0, by simp, by simp [q]⟩
    · exact ⟨-1, by simp, by rw [q]; push_cast; ring⟩
    · exact ⟨1, by simp, by rw [q]; simp⟩
  choose z hz hb using h1
  have e : st_cor b' = st_cor b + sob_pi (L ^ N) (fun i => (L ^ J : ℕ) * z i) := by
    funext i
    have hJN : J ≤ N := by omega
    have h2 : (((b' i).val : ℤ) - ((b i).val + z i) : ℤ) ≡ 0 [ZMOD (L ^ (N - J) : ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; push_cast; rw [ZMod.natCast_val, ZMod.natCast_val]; simp [hb i]
    obtain ⟨c, hc⟩ := Int.modEq_zero_iff_dvd.1 h2
    have h3 : ((L ^ J * (b' i).val : ℕ) : ℤ) = (L ^ J * (b i).val : ℕ) + (L ^ J : ℕ) * z i + (L ^ N : ℕ) * c := by
      have : ((L ^ N : ℕ) : ℤ) = (L ^ J : ℕ) * (L ^ (N - J) : ℕ) := by rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_cancel' hJN]
      rw [this]; push_cast at hc ⊢; linear_combination ((L : ℤ) ^ J) * hc
    have h4 := congrArg (Int.cast : ℤ → ZMod (L ^ N)) h3
    have h5 : ((((L ^ N : ℕ) : ℤ) : ZMod (L ^ N))) = 0 := by rw [Int.cast_natCast]; exact ZMod.natCast_self _
    rw [Int.cast_add, Int.cast_add, Int.cast_mul ((L ^ N : ℕ) : ℤ), h5, zero_mul, add_zero] at h4
    simpa [st_cor, mom_pr, st_co, sob_pi] using h4
  rw [lsA_up, lsA_up, e]
  refine lsA_site_near hj _ _ fun i => ?_
  rw [abs_mul]
  have : (L ^ J : ℕ) ≤ L ^ (J + m) := Nat.pow_le_pow_right (NeZero.pos L) (by omega)
  calc |((L ^ J : ℕ) : ℤ)| * |z i| ≤ |((L ^ J : ℕ) : ℤ)| * 1 := mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
    _ ≤ _ := by rw [mul_one, abs_of_nonneg (by positivity)]; exact_mod_cast this

lemma lsA_cor_val (hj : J ≤ N) (b : st_Blk L N J) (i : Fin 4) : (st_cor b i).val = L ^ J * (b i).val := by
  have h : L ^ J * (b i).val < L ^ N := by
    calc L ^ J * (b i).val < L ^ J * L ^ (N - J) := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos (NeZero.pos L) _)
      _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hj]
  have : st_cor b i = ((L ^ J * (b i).val : ℕ) : ZMod (L ^ N)) := by simp [st_cor, mom_pr, st_co]
  rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt h]

theorem lsA_up_bk (hj : J + m ≤ N) (x : norm_Site 4 (L ^ N)) : lsA_up m (st_bk J x : st_Blk L N J) = st_bk (J + m) x := by
  funext i; apply ZMod.val_injective
  rw [lsA_up, st_bk_val hj, st_bk_val hj, lsA_cor_val (by omega), st_bk_val (by omega), pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ (pow_pos (NeZero.pos L) _)]

/-- The big block as a union of small blocks. -/
theorem lsA_bl_up {A : Type*} [AddCommMonoid A] (hj : J + m ≤ N) (B : st_Blk L N (J + m)) (f : norm_Site 4 (L ^ N) → A) :
    ∑ x ∈ st_bl B, f x = ∑ b ∈ lsA_pre (lsA_up (J := J) m) {B}, ∑ x ∈ st_bl b, f x := by
  classical
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_biUnion, lsA_mem_pre, mem_singleton, st_mem_bl hj, st_mem_bl (by omega : J ≤ N)]
    exact ⟨fun h => ⟨_, (lsA_up_bk hj x).trans h, rfl⟩, fun ⟨b, h1, h2⟩ => by rw [← lsA_up_bk hj, h2, h1]⟩
  · intro b _ b' _ h
    rw [Function.onFun, disjoint_left]; intro x h1 h2
    exact h (((st_mem_bl (by omega)).1 h1).symm.trans ((st_mem_bl (by omega)).1 h2))

theorem lsA_card_pre (hj : J + m ≤ N) (B : st_Blk L N (J + m)) : (lsA_pre (lsA_up (J := J) m) {B}).card = L ^ (4 * m) := by
  have h := lsA_bl_up hj B (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at h
  rw [stD_card hj, sum_congr rfl fun b _ => stD_card (by omega) b, sum_const, smul_eq_mul] at h
  have h1 : 0 < (L ^ J) ^ 4 := by have := NeZero.pos L; positivity
  refine Nat.eq_of_mul_eq_mul_right h1 (h.symm.trans ?_)
  rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring

theorem lsA_card_preT (hj : J + m ≤ N) (T : Finset (st_Blk L N (J + m))) : (lsA_pre (lsA_up (J := J) m) T).card = L ^ (4 * m) * T.card := by
  classical
  have : lsA_pre (lsA_up (J := J) m) T = T.biUnion fun B => lsA_pre (lsA_up (J := J) m) {B} := by ext b; simp [lsA_mem_pre]
  rw [this, card_biUnion, sum_congr rfl fun B _ => lsA_card_pre hj B, sum_const, smul_eq_mul, mul_comm]
  intro B _ B' _ h
  rw [Function.onFun, disjoint_left]; intro b h1 h2
  rw [lsA_mem_pre, mem_singleton] at h1 h2; exact h (h1.symm.trans h2)

/-- 17 small layers lie in one big layer. -/
theorem lsA_nb_up (hj : J + m ≤ N) (hm : 18 ≤ L ^ m) (b : st_Blk L N J) : st_nb 17 b ⊆ st_nb 1 (lsA_up m b) := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := lsA_mem_nb.1 hx
  have h1 : st_cor b ∈ st_bl (lsA_up m b) := (st_mem_bl hj).2 rfl
  rw [st_bl, sob_mem_bl] at h1
  obtain ⟨n₀, hn₀, hx⟩ := h1
  refine lsA_mem_nb.2 ⟨n₀ + (n - st_co b), fun i => ?_, ?_⟩
  · have h2 := hn i; have h3 := hn₀ i
    have h4 : ((18 * L ^ J : ℕ) : ℤ) ≤ (L ^ (J + m) : ℕ) := by
      rw [pow_add, mul_comm (L ^ J)]; exact_mod_cast Nat.mul_le_mul_right _ hm
    simp only [Pi.add_apply, Pi.sub_apply]; push_cast at *; constructor <;> linarith
  · funext i
    have := congrFun hx i
    simp only [sob_pi, lsA_cor_eq, Pi.add_apply, Pi.sub_apply] at this ⊢
    push_cast; rw [this]; ring
end Rg
