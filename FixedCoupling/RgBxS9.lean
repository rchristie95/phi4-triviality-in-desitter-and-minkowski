import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
/-!
# Package B-b, part 9: the size of the errors, as functions of `x = log (1/a)`
-/
open Filter Topology Real
namespace Rg

lemma bxS_pw {x C : ℝ} (x1 : 1 ≤ x) (hC : C ≤ x) {i j : ℕ} (h : i + 1 ≤ j) : C * x ^ i ≤ x ^ j :=
  calc C * x ^ i ≤ x * x ^ i := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = x ^ (i + 1) := by ring
    _ ≤ x ^ j := pow_le_pow_right₀ x1 h

/-- `x^N ≤ e^x`. -/
lemma bxS_exp (N : ℕ) : ∀ᶠ x : ℝ in atTop, x ^ N * exp (-x) ≤ 1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero N).eventually_le_const one_pos

theorem bxS_num (q K : ℕ) (hq : K + 11 ≤ q) {Cs C₁ C₂ B : ℝ} (s0 : 0 ≤ Cs) (c1 : 0 ≤ C₁) (c2 : 0 ≤ C₂) (b0 : 0 ≤ B) :
    ∀ᶠ x : ℝ in atTop, ∀ a P T ε X : ℝ, a = exp (-x) → x ^ (q + 3) ≤ P → P ≤ Cs * x ^ (q + 3) → 1 ≤ T → T ≤ x → X ≤ C₂ / (a ^ 2 / x ^ (2 * q)) * ((2 * q + 3) * x) → 0 ≤ ε → ε ≤ B * a ^ 4 →
      80000 * 256 * (C₁ * T ^ 3) / P ^ 2 ≤ ((x ^ K)⁻¹) ^ 2 ∧
      40000 * (C₁ * T ^ 3) ^ 2 * P ^ 4 * (2 * x / (x ^ q) ^ 2) / (x ^ q) ^ 4 ≤ ((x ^ K)⁻¹) ^ 2 ∧
      16 * (P / a) ^ 4 * ε ^ 2 ≤ ((x ^ K)⁻¹) ^ 2 ∧
      40000 / a * (2 * (a ^ 3 * (2048 / P ^ 2) ^ 3 * X) + ε) ≤ ((x ^ K)⁻¹) ^ 2 := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (80000 * 256 * C₁), eventually_ge_atTop (80000 * C₁ ^ 2 * Cs ^ 4), eventually_ge_atTop (16 * Cs ^ 4 * B ^ 2),
    eventually_ge_atTop (160000 * 2048 ^ 3 * C₂ * (2 * q + 3)), eventually_ge_atTop (80000 * B), bxS_exp (4 * q + 13 + 2 * K), bxS_exp (2 * K + 1)]
    with x x1 k1 k2 k3 k4 k5 e1 e2 a P T ε X ha p1 p2 t1 t2 hX ε0 hε
  have x0 : 0 < x := by linarith
  have a0 : 0 < a := by rw [ha]; exact exp_pos _
  have a1 : a ≤ 1 := by rw [ha]; exact exp_le_one_iff.2 (by linarith)
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) p1
  have T0 : 0 ≤ T := by linarith
  rw [← ha] at e1 e2
  have E : ((x ^ K)⁻¹) ^ 2 = 1 / x ^ (2 * K) := by rw [inv_pow, ← pow_mul, one_div, mul_comm]
  rw [E]
  have T3 : T ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ T0 t2 3
  have P4 : P ^ 4 ≤ Cs ^ 4 * x ^ (4 * q + 12) := (pow_le_pow_left₀ P0.le p2 4).trans (le_of_eq (by ring))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc _ ≤ 80000 * 256 * (C₁ * x ^ 3) * x ^ (2 * K) := by gcongr
      _ = 80000 * 256 * C₁ * x ^ (3 + 2 * K) := by ring
      _ ≤ x ^ (2 * (q + 3)) := bxS_pw x1 k1 (by omega)
      _ = (x ^ (q + 3)) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) p1 2
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc _ ≤ 40000 * (C₁ * x ^ 3) ^ 2 * (Cs ^ 4 * x ^ (4 * q + 12)) * (2 * x / (x ^ q) ^ 2) * x ^ (2 * K) := by gcongr
      _ = 80000 * C₁ ^ 2 * Cs ^ 4 * x ^ (4 * q + 19 + 2 * K) / (x ^ q) ^ 2 := by ring
      _ ≤ x ^ (6 * q) / (x ^ q) ^ 2 := div_le_div_of_nonneg_right (bxS_pw x1 k2 (by omega)) (by positivity)
      _ = _ := by rw [div_eq_iff (by positivity)]; ring
  · rw [le_div_iff₀ (by positivity)]
    calc _ ≤ 16 * (Cs ^ 4 * x ^ (4 * q + 12) / a ^ 4) * (B * a ^ 4) ^ 2 * x ^ (2 * K) := by rw [div_pow]; gcongr
      _ = 16 * Cs ^ 4 * B ^ 2 * x ^ (4 * q + 12 + 2 * K) * a ^ 4 := by field_simp; ring
      _ ≤ x ^ (4 * q + 13 + 2 * K) * a ^ 4 := mul_le_mul_of_nonneg_right (bxS_pw x1 k3 (by omega)) (by positivity)
      _ = x ^ (4 * q + 13 + 2 * K) * a * a ^ 3 := by ring
      _ ≤ 1 * 1 := mul_le_mul e1 (pow_le_one₀ a0.le a1) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  · have h1 : 40000 / a * (2 * (a ^ 3 * (2048 / P ^ 2) ^ 3 * X)) ≤ 1 / (2 * x ^ (2 * K)) := by
      have Xb : 0 ≤ C₂ / (a ^ 2 / x ^ (2 * q)) * ((2 * q + 3) * x) := by positivity
      have Pb : (2048 / P ^ 2) ^ 3 ≤ 2048 ^ 3 / x ^ (6 * q + 18) := by
        rw [div_pow]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        calc x ^ (6 * q + 18) = ((x ^ (q + 3)) ^ 2) ^ 3 := by ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) p1 2) 3
      calc _ ≤ 40000 / a * (2 * (a ^ 3 * (2048 ^ 3 / x ^ (6 * q + 18)) * (C₂ / (a ^ 2 / x ^ (2 * q)) * ((2 * q + 3) * x)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
            exact (mul_le_mul_of_nonneg_left hX (by positivity)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Pb (by positivity)) Xb)
        _ = 80000 * 2048 ^ 3 * C₂ * (2 * q + 3) * x ^ (2 * q + 1) / x ^ (6 * q + 18) := by field_simp; ring
        _ ≤ _ := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            calc _ = 160000 * 2048 ^ 3 * C₂ * (2 * q + 3) * x ^ (2 * q + 1 + 2 * K) := by ring
              _ ≤ _ := bxS_pw x1 k4 (by omega)
    have h2 : 40000 / a * ε ≤ 1 / (2 * x ^ (2 * K)) := by
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ 40000 / a * (B * a ^ 4) * (2 * x ^ (2 * K)) := by gcongr
        _ = 80000 * B * x ^ (2 * K) * a ^ 3 := by field_simp; ring
        _ ≤ x ^ (2 * K + 1) * a ^ 3 := mul_le_mul_of_nonneg_right (bxS_pw x1 k5 le_rfl) (by positivity)
        _ = x ^ (2 * K + 1) * a * a ^ 2 := by ring
        _ ≤ 1 * 1 := mul_le_mul e2 (pow_le_one₀ a0.le a1) (by positivity) zero_le_one
        _ = 1 := one_mul 1
    rw [mul_add]
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    field_simp; norm_num

/-- `2^m ≥ a^{-5}` for `m ≥ 8 x`. -/
lemma bxS_two {x : ℝ} {m : ℕ} (x0 : 0 ≤ x) (hm : 8 * x ≤ m) : 1 / (2 : ℝ) ^ m ≤ exp (-x) ^ 5 := by
  have h : exp (5 * x) ≤ 2 ^ m := by
    rw [← rpow_natCast, rpow_def_of_pos (by norm_num)]
    refine exp_le_exp.2 ?_
    have := log_two_gt_d9
    nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ log 2)]
  rw [← exp_natCast_mul]
  calc 1 / (2 : ℝ) ^ m ≤ 1 / exp (5 * x) := one_div_le_one_div_of_le (exp_pos _) h
    _ = _ := by rw [one_div, ← exp_neg]; congr 1; push_cast; ring

/-- The number of steps. -/
lemma bxS_steps (q : ℕ) {C : ℝ} (C0 : 0 ≤ C) : ∀ᶠ x : ℝ in atTop, ∀ (a : ℝ) (n r : ℕ), a = exp (-x) → x ^ (q + 3) ≤ a * n → (r : ℝ) ^ 2 ≤ C / (a ^ 2 / x ^ (2 * q)) * ((2 * q + 3) * x) ^ 2 →
    ⌈8 * x⌉₊ * (r + 1) ≤ n / 32 := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (32 * 9 * (√C * (2 * q + 3) + 1))] with x x1 k a n r ha hn hr
  have x0 : 0 < x := by linarith
  have a0 : 0 < a := by rw [ha]; exact exp_pos _
  have a1 : a ≤ 1 := by rw [ha]; exact exp_le_one_iff.2 (by linarith)
  have r1 : a * r ≤ √C * (2 * q + 3) * x ^ (q + 1) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt C0]
    refine (mul_le_mul_of_nonneg_left hr (sq_nonneg a)).trans (le_of_eq ?_)
    field_simp
    ring
  have m1 : (⌈8 * x⌉₊ : ℝ) ≤ 9 * x := by have := (Nat.ceil_lt_add_one (show 0 ≤ 8 * x by positivity)).le; linarith
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have key : (⌈8 * x⌉₊ : ℝ) * (r + 1) * 32 * a ≤ n * a := by
    have one : (1 : ℝ) ≤ x ^ (q + 1) := one_le_pow₀ x1
    calc _ = (⌈8 * x⌉₊ : ℝ) * (a * r + a) * 32 := by ring
      _ ≤ (9 * x) * (√C * (2 * q + 3) * x ^ (q + 1) + x ^ (q + 1)) * 32 := by gcongr; linarith
      _ = 32 * 9 * (√C * (2 * q + 3) + 1) * x ^ (q + 2) := by ring
      _ ≤ x ^ (q + 3) := bxS_pw x1 k le_rfl
      _ ≤ _ := by linarith
  exact_mod_cast le_of_mul_le_mul_right key a0
end Rg
