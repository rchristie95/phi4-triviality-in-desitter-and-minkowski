import FixedCoupling.RgLnG10
import FixedCoupling.RgClos3
/-!
Package S4a: how to check the hypothesis `sum` of `ln_Act2` on the graph of blocks of the torus (`D = 80`, `6400^n` polymers with `n` blocks through a block).
-/
open Finset
local notation "ℝ≥0∞" => ENNReal
namespace Rg

/-- Every block has at most 80 neighbours. -/
lemma ln_deg80 (N : ℕ) (b : Fin 4 → ZMod N) : ∃ s : Finset (Fin 4 → ZMod N), s.card ≤ 80 ∧ ∀ c, (clos_torus N).Adj b c → c ∈ s :=
  ⟨_, clos_nbT_card N b, fun c h => clos_nbT_mem N b c h⟩

open Classical in
/-- The sum over the polymers through `b`, by the number of blocks. -/
theorem ln_count (N : ℕ) (b : Fin 4 → ZMod N) (V : Finset (Fin 4 → ZMod N)) {f : Finset (Fin 4 → ZMod N) → ℝ≥0∞} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hf : ∀ Y, b ∈ Y → Conn (clos_torus N) Y → f Y ≤ ENNReal.ofReal (a Y.card)) :
    ∑ Y ∈ ln_thr (clos_torus N) b V, f Y ≤ ENNReal.ofReal (∑ n ∈ Icc 1 V.card, (6400:ℝ) ^ n * a n) := by
  have hm : ∀ Y ∈ ln_thr (clos_torus N) b V, Y.card ∈ Icc 1 V.card := fun Y hY => by
    obtain ⟨h1, h2, -⟩ := ln_mem_thr.1 hY
    exact mem_Icc.2 ⟨card_pos.2 ⟨b, h2⟩, card_le_card h1⟩
  rw [← sum_fiberwise_of_maps_to hm, ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (by positivity) (ha n)]
  refine sum_le_sum fun n _ => ?_
  refine (sum_le_card_nsmul _ _ (ENNReal.ofReal (a n)) fun Y hY => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hY
    obtain ⟨-, h3, h4⟩ := ln_mem_thr.1 h1
    rw [← h2]; exact hf Y h3 h4
  · rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    refine mul_le_mul_left ?_ _
    obtain ⟨hfin, hc⟩ := clos_count_torus N b n
    have h5 : ((ln_thr (clos_torus N) b V).filter fun Y => Y.card = n).card ≤ 6400 ^ n := by
      rw [← Set.ncard_coe_finset]
      refine (Set.ncard_le_ncard (fun Y hY => ?_) hfin).trans hc
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hY)
      obtain ⟨-, h3, h4⟩ := ln_mem_thr.1 h1
      exact ⟨h4, h3, h2⟩
    exact_mod_cast h5

lemma ln_geo {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1/2) (m : ℕ) : ∑ n ∈ Icc 1 m, x ^ n ≤ 2 * x := by
  have h : ∀ m : ℕ, ∑ n ∈ Icc 1 m, x ^ n ≤ 2 * x - 2 * x ^ (m + 1) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_Icc_succ_top (by omega)]
      have : x ^ (m + 1 + 1) ≤ x ^ (m + 1) * (1/2) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hx (by positivity)
      have h2 : (0:ℝ) ≤ x ^ (m + 1) := by positivity
      nlinarith [ih]
  exact (h m).trans (by linarith [pow_nonneg hx0 (m + 1)])

open Classical in
/-- **Geometric activities**: `f(Y) ≤ A x^{|Y|}`, `12800 x ≤ 1`. -/
theorem ln_sum_geo (N : ℕ) (b : Fin 4 → ZMod N) (V : Finset (Fin 4 → ZMod N)) {f : Finset (Fin 4 → ZMod N) → ℝ≥0∞} {A x : ℝ} (hA : 0 ≤ A) (hx0 : 0 ≤ x)
    (hx : 12800 * x ≤ 1) (hf : ∀ Y, b ∈ Y → Conn (clos_torus N) Y → f Y ≤ ENNReal.ofReal (A * x ^ Y.card)) :
    ∑ Y ∈ ln_thr (clos_torus N) b V, f Y ≤ ENNReal.ofReal (12800 * A * x) := by
  refine (ln_count N b V (a := fun n => A * x ^ n) (fun n => by positivity) hf).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := ln_geo (x := 6400 * x) (by positivity) (by linarith) V.card
  calc _ = A * ∑ n ∈ Icc 1 V.card, (6400 * x) ^ n := by rw [mul_sum]; exact sum_congr rfl fun n _ => by rw [mul_pow]; ring
    _ ≤ A * (2 * (6400 * x)) := by gcongr
    _ = _ := by ring

open Classical in
/-- **Activities of Lemma 7(b)**: `f(Y) ≤ δ c^{|Y|} θ^{(|Y|-16)_+}`, `6400 c ≥ 1`, `12800 c θ ≤ 1`. -/
theorem ln_sum_tail (N : ℕ) (b : Fin 4 → ZMod N) (V : Finset (Fin 4 → ZMod N)) {f : Finset (Fin 4 → ZMod N) → ℝ≥0∞} {δ c θ : ℝ} (hδ : 0 ≤ δ) (hc : 1 ≤ 6400 * c)
    (hθ : 0 ≤ θ) (hcθ : 12800 * (c * θ) ≤ 1) (hf : ∀ Y, b ∈ Y → Conn (clos_torus N) Y → f Y ≤ ENNReal.ofReal (δ * (c ^ Y.card * θ ^ (Y.card - 16)))) :
    ∑ Y ∈ ln_thr (clos_torus N) b V, f Y ≤ ENNReal.ofReal (17 * (6400 * c) ^ 16 * δ) := by
  have hc0 : 0 < c := by linarith
  refine (ln_count N b V (a := fun n => δ * (c ^ n * θ ^ (n - 16))) (fun n => by positivity) hf).trans (ENNReal.ofReal_le_ofReal ?_)
  set y := 6400 * c with hy
  have h1 : ∀ n, (6400:ℝ) ^ n * (δ * (c ^ n * θ ^ (n - 16))) = δ * (y ^ n * θ ^ (n - 16)) := fun n => by rw [hy, mul_pow]; ring
  simp only [h1]
  rw [← mul_sum]
  have h2 : ∑ n ∈ Icc 1 V.card, y ^ n * θ ^ (n - 16) ≤ ∑ n ∈ Icc 1 (16 + V.card), y ^ n * θ ^ (n - 16) :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega)) fun n _ _ => by positivity
  have h3 : ∀ m, ∑ n ∈ Icc 1 (16 + m), y ^ n * θ ^ (n - 16) = ∑ n ∈ Icc 1 16, y ^ n + y ^ 16 * ∑ k ∈ Icc 1 m, (y * θ) ^ k := fun m => by
    induction m with
    | zero => simp only [add_zero, Icc_eq_empty (show ¬ 1 ≤ 0 by omega), sum_empty, mul_zero]; exact sum_congr rfl fun n hn => by rw [Nat.sub_eq_zero_of_le (mem_Icc.1 hn).2]; simp
    | succ m ih =>
      rw [← add_assoc, sum_Icc_succ_top (show 1 ≤ 16 + m + 1 by omega), ih, sum_Icc_succ_top (show 1 ≤ m + 1 by omega) (fun k => (y * θ) ^ k), show 16 + m + 1 - 16 = m + 1 by omega, mul_add, mul_pow]
      ring
  have h4 : ∑ n ∈ Icc 1 16, y ^ n ≤ 16 * y ^ 16 := by
    refine (sum_le_card_nsmul _ _ (y ^ 16) fun n hn => pow_le_pow_right₀ hc (mem_Icc.1 hn).2).trans (by simp)
  have h5 := ln_geo (x := y * θ) (by positivity) (by rw [hy]; linarith) V.card
  have h6 : 2 * (y * θ) ≤ 1 := by rw [hy]; linarith
  rw [h3] at h2
  calc _ ≤ δ * (16 * y ^ 16 + y ^ 16 * 1) := by
        refine mul_le_mul_of_nonneg_left (h2.trans (add_le_add h4 ?_)) hδ
        exact mul_le_mul_of_nonneg_left (h5.trans h6) (by positivity)
    _ = _ := by ring
end Rg
