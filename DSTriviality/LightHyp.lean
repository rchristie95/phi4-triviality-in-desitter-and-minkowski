module

public import DSTriviality.StatementSphereInf

/-!
# The hypothesis on the coupling of a light field

`SeqLight` and `SeqInf` ask for `λ log^{3/2} → 0`.  This file gives the forms of it that are used in the proofs, and shows that the stronger condition `λ log² → 0` implies it.
-/

@[expose] public section

open Filter Topology

namespace FlatTriviality

lemma rp32_sq {X : ℝ} (h : 0 ≤ X) : (X ^ (3 / 2 : ℝ)) ^ 2 = X ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul h, ← Real.rpow_natCast]; norm_num

lemma rp32_ge {X : ℝ} (h : 1 ≤ X) : X ≤ X ^ (3 / 2 : ℝ) := by
  have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1 : ℝ) ≤ 3 / 2)
  rwa [Real.rpow_one] at this

lemma rp32_le {X : ℝ} (h : 1 ≤ X) : X ^ (3 / 2 : ℝ) ≤ X ^ 2 := by
  have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (3 / 2 : ℝ) ≤ 2)
  rwa [Real.rpow_two] at this

lemma one_lg {t : ℝ} (h : 0 ≤ t) : 1 ≤ 1 + Real.log (1 + t) := le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right h))

section
variable {q Y : ℕ → ℝ}

lemma hyp_cub (Y1 : ∀ n, 1 ≤ Y n) (h : Tendsto (fun n => q n * Y n ^ (3 / 2 : ℝ)) atTop (𝓝 0)) : Tendsto (fun n => q n ^ 2 * Y n ^ 3) atTop (𝓝 0) := by
  have := h.pow 2
  rw [zero_pow two_ne_zero] at this
  exact this.congr fun n => by rw [mul_pow, rp32_sq (zero_le_one.trans (Y1 n))]

lemma hyp_one (q0 : ∀ n, 0 ≤ q n) (Y1 : ∀ n, 1 ≤ Y n) (h : Tendsto (fun n => q n * Y n ^ (3 / 2 : ℝ)) atTop (𝓝 0)) : Tendsto (fun n => q n * Y n) atTop (𝓝 0) :=
  squeeze_zero (fun n => mul_nonneg (q0 n) (zero_le_one.trans (Y1 n))) (fun n => mul_le_mul_of_nonneg_left (rp32_ge (Y1 n)) (q0 n)) h

lemma hyp_sq (q0 : ∀ n, 0 ≤ q n) (Y1 : ∀ n, 1 ≤ Y n) (h : Tendsto (fun n => q n * Y n ^ 2) atTop (𝓝 0)) : Tendsto (fun n => q n * Y n ^ (3 / 2 : ℝ)) atTop (𝓝 0) :=
  squeeze_zero (fun n => mul_nonneg (q0 n) (Real.rpow_nonneg (zero_le_one.trans (Y1 n)) _)) (fun n => mul_le_mul_of_nonneg_left (rp32_le (Y1 n)) (q0 n)) h

end

section
variable {l b J a : ℕ → ℝ} {N : ℕ → ℕ} {Λ : ℕ → Finset Site}

lemma lg_two (N : ℕ) : 1 + Real.log (1 + 2 * (N : ℝ)) ≤ 2 * (1 + Real.log (1 + N)) := by
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h : Real.log (1 + 2 * N) ≤ Real.log ((1 + N) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
  rw [Real.log_pow] at h
  push_cast at h; linarith

theorem SeqLight.q0 (s : SeqLight l b J a N Λ) (n : ℕ) : 0 ≤ l n / J n ^ 2 := div_nonneg (s.quartic n).le (sq_nonneg _)

theorem SeqLight.cub (s : SeqLight l b J a N Λ) : Tendsto (fun n => (l n / J n ^ 2) ^ 2 * (1 + Real.log (1 + 2 * (N n : ℝ))) ^ 3) atTop (𝓝 0) := by
  have h := (hyp_cub (fun n => one_lg (Nat.cast_nonneg (N n))) s.small).const_mul 8
  rw [mul_zero] at h
  refine squeeze_zero (fun n => ?_) (fun n => ?_) h
  · have := one_lg (by positivity : 0 ≤ 2 * (N n : ℝ)); positivity
  · have := one_lg (by positivity : 0 ≤ 2 * (N n : ℝ))
    calc _ ≤ (l n / J n ^ 2) ^ 2 * (2 * (1 + Real.log (1 + (N n : ℝ)))) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (lg_two _) 3) (sq_nonneg _)
      _ = _ := by ring

theorem SeqLight.one (s : SeqLight l b J a N Λ) : Tendsto (fun n => l n / J n ^ 2 * (1 + Real.log (1 + 2 * (N n : ℝ)))) atTop (𝓝 0) := by
  have h := (hyp_one s.q0 (fun n => one_lg (Nat.cast_nonneg (N n))) s.small).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero (fun n => ?_) (fun n => ?_) h
  · have := one_lg (by positivity : 0 ≤ 2 * (N n : ℝ)); have := s.q0 n; positivity
  · exact (mul_le_mul_of_nonneg_left (lg_two _) (s.q0 n)).trans (le_of_eq (by ring))

theorem SeqLight.lam (s : SeqLight l b J a N Λ) : Tendsto (fun n => lamL (l n) (J n)) atTop (𝓝 0) := by
  have h := s.one.const_mul 4
  rw [mul_zero] at h
  have e : ∀ n, lamL (l n) (J n) = 4 * (l n / J n ^ 2) := fun n => by unfold lamL; ring
  refine squeeze_zero (fun n => ?_) (fun n => ?_) h
  · rw [e]; have := s.q0 n; positivity
  · rw [e]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (s.q0 n) (one_lg (by positivity))) (by norm_num)

/-- The stronger condition `λ log² → 0`. -/
theorem SeqLight.of_sq (hl : ∀ n, 0 < l n) (cr : ∀ n, Critical (phiSpin (l n) (b n)) (J n)) (a0 : ∀ n, 0 < a n) (at0 : Tendsto a atTop (𝓝 0)) (inside : ∀ n, Λ n ⊆ cube (N n))
    (grow : ∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |a n * x i| ≤ r) → x ∈ Λ n) (h : Tendsto (fun n => l n / J n ^ 2 * (1 + Real.log (1 + N n)) ^ 2) atTop (𝓝 0)) : SeqLight l b J a N Λ :=
  ⟨hl, cr, a0, at0, inside, grow, hyp_sq (fun n => div_nonneg (hl n).le (sq_nonneg _)) (fun n => one_lg (Nat.cast_nonneg (N n))) h⟩

theorem SeqInf.lg (s : SeqInf l b J a) (n : ℕ) : 1 ≤ 1 + Real.log (1 + 1 / a n) := one_lg (by have := s.pos n; positivity)

theorem SeqInf.cub (s : SeqInf l b J a) : Tendsto (fun n => (l n / J n ^ 2) ^ 2 * (1 + Real.log (1 + 1 / a n)) ^ 3) atTop (𝓝 0) := hyp_cub s.lg s.small

theorem SeqInf.of_sq (hl : ∀ n, 0 < l n) (cr : ∀ n, Critical (phiSpin (l n) (b n)) (J n)) (a0 : ∀ n, 0 < a n) (at0 : Tendsto a atTop (𝓝 0))
    (h : Tendsto (fun n => l n / J n ^ 2 * (1 + Real.log (1 + 1 / a n)) ^ 2) atTop (𝓝 0)) : SeqInf l b J a :=
  ⟨hl, cr, a0, at0, hyp_sq (fun n => div_nonneg (hl n).le (sq_nonneg _)) (fun n => one_lg (by have := a0 n; positivity)) h⟩

end

end FlatTriviality
