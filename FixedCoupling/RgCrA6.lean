import Mathlib
/-!
# Package COEF, part 6: sums over the scales, abstractly

`G i` is the piece of scale `i`, with `|G i| ≤ A q^(-2i)` and `∑ l^k |G i| ≤ A q^((2+k)i)`; `w j = ∑_{i<j} G i`.
-/
open Finset
namespace Rg
variable {V : Type*} [Fintype V]

lemma crA_geo {q : ℝ} (hq : 2 ≤ q) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) : ∑ i ∈ range j, q ^ (m * i) ≤ q ^ (m * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, show m * (j + 1) = m * j + m by ring, pow_add]
    have h1 : 2 ≤ q ^ m := hq.trans (le_self_pow₀ (by linarith) (by omega))
    have h2 : 0 < q ^ (m * j) := by positivity
    nlinarith

/-- The sum of the pieces below `j`. -/
def crA_ws (G : ℕ → V → ℝ) (j : ℕ) (x : V) : ℝ := ∑ i ∈ range j, G i x
lemma crA_ws_succ (G : ℕ → V → ℝ) (j : ℕ) (x : V) : crA_ws G (j + 1) x = crA_ws G j x + G j x := sum_range_succ _ _

section
variable {l : V → ℝ} (hl : ∀ x, 0 ≤ l x) {G : ℕ → V → ℝ} {A q : ℝ} (hA : 0 ≤ A) (hq : 2 ≤ q) {J : ℕ}
  (h1 : ∀ i ≤ J, ∀ x, |G i x| ≤ A * (q ^ (2 * i))⁻¹)
  (h2 : ∀ i ≤ J, ∀ k ≤ 2, ∑ x, l x ^ k * |G i x| ≤ A * q ^ ((2 + k) * i))
include hl hA hq h2

lemma crA_M1 {j : ℕ} (hj : j ≤ J + 1) {k : ℕ} (hk : k ≤ 2) : ∑ x, l x ^ k * |crA_ws G j x| ≤ A * q ^ ((2 + k) * j) := by
  calc _ ≤ ∑ x, ∑ i ∈ range j, l x ^ k * |G i x| := sum_le_sum fun x _ => by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg (hl x) k)
    _ = ∑ i ∈ range j, ∑ x, l x ^ k * |G i x| := sum_comm
    _ ≤ ∑ i ∈ range j, A * q ^ ((2 + k) * i) := sum_le_sum fun i hi => h2 i (by have := mem_range.1 hi; omega) k hk
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (crA_geo hq (by omega) j) hA

include h1
lemma crA_M2 {j : ℕ} (hj : j ≤ J + 1) {k : ℕ} (hk : k ≤ 2) (hk1 : 1 ≤ k) : ∑ x, l x ^ k * crA_ws G j x ^ 2 ≤ 3 * A ^ 2 * q ^ (k * j) := by
  have hq0 : 0 < q := by linarith
  have key : ∀ j ≤ J + 1, ∑ x, l x ^ k * crA_ws G j x ^ 2 ≤ 3 * A ^ 2 * ∑ i ∈ range j, q ^ (k * i) := by
    intro j
    induction j with
    | zero => intro _; simp [crA_ws]
    | succ j ih =>
      intro hj
      have a1 := crA_M1 hl hA hq h2 (by omega : j ≤ J + 1) hk
      have a2 := h2 j (by omega) k hk
      have a3 := ih (by omega)
      rw [sum_range_succ, mul_add]
      have a4 : ∀ x ∈ univ, l x ^ k * crA_ws G (j + 1) x ^ 2 ≤ l x ^ k * crA_ws G j x ^ 2 +
          A * (q ^ (2 * j))⁻¹ * (2 * (l x ^ k * |crA_ws G j x|) + l x ^ k * |G j x|) := fun x _ => by
        rw [crA_ws_succ]
        have b1 := h1 j (by omega) x
        have b2 := pow_nonneg (hl x) k
        have b3 : (crA_ws G j x + G j x) ^ 2 ≤ crA_ws G j x ^ 2 + |G j x| * (2 * |crA_ws G j x| + |G j x|) := by
          have c1 := le_abs_self (crA_ws G j x * G j x)
          rw [abs_mul] at c1
          nlinarith [sq_abs (G j x)]
        have b4 : |G j x| * (2 * |crA_ws G j x| + |G j x|) ≤ A * (q ^ (2 * j))⁻¹ * (2 * |crA_ws G j x| + |G j x|) :=
          mul_le_mul_of_nonneg_right b1 (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left (b3.trans (add_le_add_right b4 _)) b2]
      refine (sum_le_sum a4).trans ?_
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum]
      refine add_le_add a3 ?_
      have a5 : 2 * ∑ x, l x ^ k * |crA_ws G j x| + ∑ x, l x ^ k * |G j x| ≤ 3 * (A * q ^ ((2 + k) * j)) := by linarith
      refine (mul_le_mul_of_nonneg_left a5 (by positivity)).trans (le_of_eq ?_)
      rw [show (2 + k) * j = 2 * j + k * j by ring, pow_add]; field_simp
  exact (key j hj).trans (mul_le_mul_of_nonneg_left (crA_geo hq hk1 j) (by positivity))
end

/-! ### The sums in the coefficients, at one scale `Y = L^j` -/
section fin
variable {l w G : V → ℝ} (hl : ∀ x, 0 ≤ l x) {A Y : ℝ} (hA : 0 ≤ A) (hY : 0 < Y)
  (g1 : ∀ x, |G x| ≤ A / Y ^ 2)
  (g2 : ∀ k ≤ 2, ∑ x, l x ^ k * |G x| ≤ A * Y ^ (2 + k))
  (w1 : ∀ k ≤ 2, ∑ x, l x ^ k * |w x| ≤ A * Y ^ (2 + k))
  (w2 : ∀ k ≤ 2, 1 ≤ k → ∑ x, l x ^ k * w x ^ 2 ≤ 3 * A ^ 2 * Y ^ k)
include hA hY

omit hA hY in
lemma crA_abs_sum {F B : V → ℝ} {S : ℝ} (h : ∀ x, |F x| ≤ B x) (hS : ∑ x, B x ≤ S) : |∑ x, F x| ≤ S :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => h x).trans hS)

include g1 g2 w1 in
lemma crA_c_beta : |∑ x, ((w x + G x) ^ 2 - w x ^ 2)| ≤ 3 * A ^ 2 := by
  have a1 := g2 0 (by norm_num)
  have a2 := w1 0 (by norm_num)
  simp only [pow_zero, one_mul, add_zero] at a1 a2
  refine crA_abs_sum (B := fun x => A / Y ^ 2 * (2 * |w x| + |G x|)) (fun x => ?_) ?_
  · rw [show (w x + G x) ^ 2 - w x ^ 2 = G x * (2 * w x + G x) by ring, abs_mul]
    refine mul_le_mul (g1 x) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_two]
  · rw [← mul_sum, sum_add_distrib, ← mul_sum]
    calc _ ≤ A / Y ^ 2 * (3 * (A * Y ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp

omit [Fintype V] hA hY in
lemma crA_cube (a b : ℝ) : |(a + b) ^ 3 - a ^ 3| ≤ |b| * (3 * a ^ 2 + 3 * (|a| * |b|) + b ^ 2) := by
  rw [show (a + b) ^ 3 - a ^ 3 = b * (3 * a ^ 2 + 3 * (a * b) + b ^ 2) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := abs_le.1 (abs_mul a b).le
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

include hl g1 g2 w1 w2 in
lemma crA_c_theta {s : V → ℝ} (s0 : ∀ x, 0 ≤ s x) (s1 : ∀ x, s x ≤ l x ^ 2) :
    |∑ x, s x * ((w x + G x) ^ 3 - w x ^ 3)| ≤ 13 * A ^ 3 := by
  have a1 := g2 2 le_rfl
  have a2 := w1 2 le_rfl
  have a3 := w2 2 le_rfl (by norm_num)
  refine crA_abs_sum (B := fun x => A / Y ^ 2 * (3 * (l x ^ 2 * w x ^ 2)) + (A / Y ^ 2) ^ 2 * (3 * (l x ^ 2 * |w x|) + l x ^ 2 * |G x|))
    (fun x => ?_) ?_
  · rw [abs_mul, abs_of_nonneg (s0 x)]
    have b0 := g1 x
    have b5 : 0 ≤ A / Y ^ 2 := by positivity
    have b1 : |G x| * (3 * w x ^ 2 + 3 * (|w x| * |G x|) + G x ^ 2) ≤
        A / Y ^ 2 * (3 * w x ^ 2) + (A / Y ^ 2) ^ 2 * (3 * |w x| + |G x|) := by
      have c1 : |G x| * (3 * w x ^ 2) ≤ A / Y ^ 2 * (3 * w x ^ 2) := mul_le_mul_of_nonneg_right b0 (by positivity)
      have c2 : |G x| ^ 2 * (3 * |w x| + |G x|) ≤ (A / Y ^ 2) ^ 2 * (3 * |w x| + |G x|) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) b0 2) (by positivity)
      nlinarith [sq_abs (G x)]
    calc _ ≤ l x ^ 2 * (A / Y ^ 2 * (3 * w x ^ 2) + (A / Y ^ 2) ^ 2 * (3 * |w x| + |G x|)) :=
          mul_le_mul (s1 x) ((crA_cube _ _).trans b1) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum]
    calc _ ≤ A / Y ^ 2 * (3 * (3 * A ^ 2 * Y ^ 2)) + (A / Y ^ 2) ^ 2 * (3 * (A * Y ^ (2 + 2)) + A * Y ^ (2 + 2)) := by gcongr
      _ = _ := by field_simp; ring

include g1 g2 w1 w2 in
lemma crA_c_xi {G0 : ℝ} (hG0 : ∀ x, |G x - G0| ≤ A / Y ^ 3 * l x) :
    |∑ x, ((w x + G x) ^ 3 - w x ^ 3 - 3 * w x ^ 2 * G0)| ≤ 13 * A ^ 3 / Y ^ 2 := by
  have a1 := g2 0 (by norm_num)
  have a2 := w1 0 (by norm_num)
  have a3 := w2 1 (by norm_num) le_rfl
  simp only [pow_zero, one_mul, add_zero, pow_one] at a1 a2 a3
  refine crA_abs_sum (B := fun x => A / Y ^ 3 * (3 * (l x * w x ^ 2)) + (A / Y ^ 2) ^ 2 * (3 * |w x| + |G x|))
    (fun x => ?_) ?_
  · rw [show (w x + G x) ^ 3 - w x ^ 3 - 3 * w x ^ 2 * G0 = 3 * w x ^ 2 * (G x - G0) + G x ^ 2 * (3 * w x + G x) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ 3 * w x ^ 2 * (A / Y ^ 3 * l x) := mul_le_mul_of_nonneg_left (hG0 x) (by positivity)
        _ = _ := by ring
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs (G x)]
      refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (g1 x) 2) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum]
    calc _ ≤ A / Y ^ 3 * (3 * (3 * A ^ 2 * Y)) + (A / Y ^ 2) ^ 2 * (3 * (A * Y ^ 2) + A * Y ^ 2) := by gcongr
      _ = _ := by field_simp; ring

include g2 w1 in
lemma crA_c_pi {D : V → ℝ} (hD : ∀ x, |D x| ≤ 4 * (A / Y ^ 4)) : |∑ x, D x * (2 * w x + G x)| ≤ 12 * A ^ 2 / Y ^ 2 := by
  have a1 := g2 0 (by norm_num)
  have a2 := w1 0 (by norm_num)
  simp only [pow_zero, one_mul, add_zero] at a1 a2
  refine crA_abs_sum (B := fun x => 4 * (A / Y ^ 4) * (2 * |w x| + |G x|)) (fun x => ?_) ?_
  · rw [abs_mul]
    refine mul_le_mul (hD x) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_two]
  · rw [← mul_sum, sum_add_distrib, ← mul_sum]
    calc _ ≤ 4 * (A / Y ^ 4) * (3 * (A * Y ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp; ring
end fin

end Rg
