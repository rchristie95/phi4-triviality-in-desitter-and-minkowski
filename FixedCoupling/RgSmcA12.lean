import FixedCoupling.RgSmcA11

/-!
# Prop. S, part 12: bumps, and the pointwise bound of the solution `f`
`smc_Bump C₀ R x b`: `0 ≤ b ≤ C₀R⁻⁴`, range `C₀R`. `smc_f_pt` : `|f| ≤ b + C ℓ² (Ω² N + Ω³)`, `N = 1/(R²+d(x,·)²)`, for a solution of a linear equation with the kernel `e_s`.
-/
open Finset Filter Topology FlatTriviality Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg
section
variable {n : ℕ} [NeZero n] {a : ℝ}
def smc_Bump (C₀ R a : ℝ) (x : norm_Site 4 n) (b : norm_Site 4 n → ℝ) : Prop := ∀ y, 0 ≤ b y ∧ b y ≤ C₀ * (R ^ 4)⁻¹ ∧ (b y ≠ 0 → smc_d a x y ≤ C₀ * R)

variable {C₀ R s : ℝ} {x : norm_Site 4 n} {b : norm_Site 4 n → ℝ} (H : smc_Bump C₀ R a x b) (a0 : 0 < a) (C1 : 1 ≤ C₀) (R0 : 0 < R) (aR : a ≤ R) (R1 : R ≤ 1)
include H a0 C1 R0 aR

lemma smc_b1 : a ^ 4 * ∑ y, b y ≤ 81 * C₀ ^ 5 := by
  classical
  have c0 : 0 < C₀ := by linarith
  have e : ∑ y, b y = ∑ y ∈ univ.filter (fun y => smc_d a x y ≤ C₀ * R), b y := by
    rw [sum_filter]; refine sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rfl
    · by_contra hc; exact h ((H y).2.2 hc)
  rw [e]
  calc _ ≤ a ^ 4 * ∑ y ∈ univ.filter (fun y => smc_d a x y ≤ C₀ * R), C₀ * (R ^ 4)⁻¹ := by gcongr with y _; exact (H y).2.1
    _ = (a ^ 4 * ((univ.filter fun y : norm_Site 4 n => smc_d a x y ≤ C₀ * R).card : ℝ)) * (C₀ * (R ^ 4)⁻¹) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (81 * (C₀ * R) ^ 4) * (C₀ * (R ^ 4)⁻¹) := mul_le_mul_of_nonneg_right (smc_cnt a0 (aR.trans (le_mul_of_one_le_left R0.le C1)) x) (by positivity)
    _ = _ := by field_simp

lemma smc_bO (R1 : R ≤ 1) : a ^ 4 * ∑ y, b y * smc_O a y ≤ 162 * C₀ ^ 5 * (1 + C₀) ^ 2 * smc_O a x := by
  have c0 : 0 < C₀ := by linarith
  have ox := smc_O_pos (a := a) x
  calc _ ≤ a ^ 4 * ∑ y, b y * (2 * (1 + C₀) ^ 2 * smc_O a x) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)
        by_cases h : b y = 0
        · simp [h]
        · refine mul_le_mul_of_nonneg_left ?_ (H y).1
          have d := (H y).2.2 h
          refine (smc_O_harn a0 y x).trans ?_
          rw [smc_d_symm]
          have := smc_d_nn a0.le x y
          gcongr; exact d.trans (mul_le_of_le_one_right c0.le R1)
    _ = (a ^ 4 * ∑ y, b y) * (2 * (1 + C₀) ^ 2 * smc_O a x) := by rw [← sum_mul]; ring
    _ ≤ (81 * C₀ ^ 5) * (2 * (1 + C₀) ^ 2 * smc_O a x) := mul_le_mul_of_nonneg_right (smc_b1 H a0 C1 R0 aR) (by positivity)
    _ = _ := by ring

lemma smc_Eb (as : a ≤ s) (y : norm_Site 4 n) : a ^ 4 * ∑ z, smc_e s a y z * b z ≤ 1000000 * C₀ ^ 5 * smc_e R a x y := by
  classical
  have c0 : 0 < C₀ := by linarith
  have h1 : a ^ 4 * ∑ z, smc_e s a y z * b z ≤ a ^ 4 * ∑ z, smc_e a a y z * b z := by
    gcongr with z _; exacts [(H z).1, smc_e_anti a0 as y z]
  refine h1.trans ?_
  have N0 := smc_e_pos (a := a) R0 x y
  have d0 := smc_d_nn a0.le x y
  by_cases c : smc_d a x y ≤ 2 * (C₀ * R)
  · set D := univ.filter fun z => smc_d a y z ≤ 3 * (C₀ * R) with hD
    have R3 : a ≤ 3 * (C₀ * R) := by nlinarith [mul_le_mul_of_nonneg_right C1 R0.le]
    calc _ ≤ a ^ 4 * ∑ z ∈ D, smc_e a a y z * (C₀ * (R ^ 4)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hD, sum_filter]
          refine sum_le_sum fun z _ => ?_
          have e0 := smc_e_pos (a := a) a0 y z
          split_ifs with h
          · exact mul_le_mul_of_nonneg_left (H z).2.1 e0.le
          · have : b z = 0 := by
              by_contra hc
              refine h ?_
              have t := smc_d_tri a0.le y x z
              rw [smc_d_symm y x] at t
              linarith [(H z).2.2 hc]
            rw [this, mul_zero]
      _ = (a ^ 4 * ∑ z ∈ D, smc_e a a y z) * (C₀ * (R ^ 4)⁻¹) := by rw [← sum_mul]; ring
      _ ≤ (8000 * (3 * (C₀ * R)) ^ 2) * (C₀ * (R ^ 4)⁻¹) := mul_le_mul_of_nonneg_right (smc_S0 a0 R3 y D fun z hz => (mem_filter.1 hz).2) (by positivity)
      _ = 72000 * C₀ ^ 3 * (R ^ 2)⁻¹ := by field_simp; norm_num
      _ ≤ 72000 * C₀ ^ 3 * (5 * C₀ ^ 2 * smc_e R a x y) := by
          gcongr
          unfold smc_e
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
          have := pow_le_pow_left₀ d0 c 2
          nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ C1 (n := 2)) (sq_nonneg R)]
      _ ≤ _ := by have : 0 ≤ C₀ ^ 5 * smc_e R a x y := by positivity
                  calc _ = 360000 * (C₀ ^ 5 * smc_e R a x y) := by ring
                    _ ≤ 1000000 * (C₀ ^ 5 * smc_e R a x y) := by gcongr; norm_num
                    _ = _ := by ring
  · have c := not_le.1 c
    calc _ ≤ a ^ 4 * ∑ z, 8 * smc_e R a x y * b z := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
          by_cases h : b z = 0
          · simp [h]
          · refine mul_le_mul_of_nonneg_right ?_ (H z).1
            have t := smc_d_tri a0.le x z y
            rw [smc_d_symm z y] at t
            have h2 : smc_d a x y ≤ 2 * smc_d a y z := by linarith [(H z).2.2 h]
            have h3 : R ≤ smc_d a x y := by nlinarith [mul_le_mul_of_nonneg_right C1 R0.le]
            unfold smc_e
            rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
            have := pow_le_pow_left₀ d0 h2 2; have := pow_le_pow_left₀ R0.le h3 2
            nlinarith [sq_nonneg a]
      _ = 8 * smc_e R a x y * (a ^ 4 * ∑ z, b z) := by rw [← mul_sum]; ring
      _ ≤ 8 * smc_e R a x y * (81 * C₀ ^ 5) := mul_le_mul_of_nonneg_left (smc_b1 H a0 C1 R0 aR) (by positivity)
      _ ≤ _ := by have : 0 ≤ C₀ ^ 5 * smc_e R a x y := by positivity
                  nlinarith
omit H C1 aR
/-- **The pointwise bound**: if `f ≤ b + c₁Ω³ + c₂ Ω² ∑ e_s f` and `∑ Ω f ≤ c₃`, then `∑ e_s f ≤ C ℓ² (N + Ω)`. -/
theorem smc_pt2 (as : a ≤ s) (sR : s ≤ R) (R1 : R ≤ 1) {ℓ c₀ c₁ c₂ c₃ : ℝ} (hℓ : ∀ x : norm_Site 4 n, a ^ 4 * ∑ z, smc_e s a x z ^ 2 ≤ ℓ) (ℓ1 : 1 ≤ ℓ) (h0 : 1 ≤ c₀) (h1 : 1 ≤ c₁) (h2 : 1 ≤ c₂) (h3 : 1 ≤ c₃)
    (Hb : ∀ y : norm_Site 4 n, a ^ 4 * ∑ z, smc_e s a y z * b z ≤ c₀ * smc_e R a x y) {f : norm_Site 4 n → ℝ} (f0 : ∀ y, 0 ≤ f y) (hf : ∀ y, f y ≤ b y + c₁ * smc_O a y ^ 3 + c₂ * smc_O a y ^ 2 * (a ^ 4 * ∑ z, smc_e s a y z * f z))
    (N : a ^ 4 * ∑ y, smc_O a y * f y ≤ c₃) (y : norm_Site 4 n) :
    a ^ 4 * ∑ z, smc_e s a y z * f z ≤ 10 ^ 8 * (c₀ * c₁ * c₂ ^ 2 * c₃) * ℓ ^ 2 * (smc_e R a x y + smc_O a y) := by
  have s0 : 0 < s := lt_of_lt_of_le a0 as
  have s1 : s ≤ 1 := sR.trans R1
  have ℓ0 : 0 ≤ ℓ := by linarith
  have HL : ∀ x ∈ (univ : Finset (norm_Site 4 n)), a ^ 4 * ∑ z, smc_e s a x z ^ 2 ≤ ℓ := fun x _ => hℓ x
  set G : norm_Site 4 n → ℝ := fun y => a ^ 4 * ∑ z, smc_e s a y z * f z with hG
  have G0 : ∀ y, 0 ≤ G y := fun y => mul_nonneg (by positivity) (sum_nonneg fun z _ => mul_nonneg (smc_e_pos s0 y z).le (f0 z))
  -- one step
  have step : ∀ y, G y ≤ c₀ * smc_e R a x y + c₁ * (2200 * ℓ * smc_O a y) + c₂ * (a ^ 4 * ∑ z, smc_e s a y z * (smc_O a z ^ 2 * G z)) := fun y => by
    calc G y ≤ a ^ 4 * ∑ z, smc_e s a y z * (b z + c₁ * smc_O a z ^ 3 + c₂ * smc_O a z ^ 2 * G z) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hf z) (smc_e_pos s0 y z).le) (by positivity)
      _ = a ^ 4 * ∑ z, smc_e s a y z * b z + c₁ * (a ^ 4 * ∑ z, smc_e s a y z * smc_O a z ^ 3) + c₂ * (a ^ 4 * ∑ z, smc_e s a y z * (smc_O a z ^ 2 * G z)) := by
          simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun z _ => by ring
      _ ≤ _ := by have := smc_I1 a0 s0 s1 (mem_univ 0) HL (mem_univ y); have := Hb y; gcongr
  -- crude bound
  have K2 : ∀ y, a ^ 4 * ∑ z, smc_e s a y z * (smc_O a z ^ 2 * G z) ≤ 68 * ℓ * c₃ := fun y => by
    calc _ = a ^ 4 * ∑ u, f u * (a ^ 4 * ∑ z, smc_e s a u z * (smc_O a z ^ 2 * smc_e s a y z)) := by
          simp only [hG, mul_sum]; rw [sum_comm]
          refine sum_congr rfl fun u _ => sum_congr rfl fun z _ => ?_
          rw [smc_e_symm u z]; ring
      _ ≤ a ^ 4 * ∑ u, f u * (68 * ℓ * smc_O a u) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (f0 u)) (by positivity)
          exact smc_I2 a0 s0 s1 (mem_univ 0) HL (mem_univ y) (mem_univ u)
      _ = 68 * ℓ * (a ^ 4 * ∑ y, smc_O a y * f y) := by simp only [mul_sum]; exact sum_congr rfl fun u _ => by ring
      _ ≤ _ := by gcongr
  have oy := smc_O_pos (a := a) y
  have G1 : ∀ z, G z ≤ c₀ * smc_e s a x z + 4500 * (c₁ * c₂ * c₃) * ℓ := fun z => by
    refine (step z).trans ?_
    have e1 : c₀ * smc_e R a x z ≤ c₀ * smc_e s a x z := by gcongr; exact smc_e_anti s0 sR x z
    have e2 : c₁ * (2200 * ℓ * smc_O a z) ≤ 4400 * (c₁ * c₂ * c₃) * ℓ := by
      have := smc_O_le (a := a) z
      calc _ ≤ c₁ * (2200 * ℓ * 2) := by gcongr
        _ = 4400 * (c₁ * 1 * 1) * ℓ := by ring
        _ ≤ _ := by gcongr
    have e3 : c₂ * (68 * ℓ * c₃) ≤ 100 * (c₁ * c₂ * c₃) * ℓ := by
      calc _ = 68 * (1 * c₂ * c₃) * ℓ := by ring
        _ ≤ 100 * (c₁ * c₂ * c₃) * ℓ := by gcongr; norm_num
    have := mul_le_mul_of_nonneg_left (K2 z) (by linarith : 0 ≤ c₂)
    linarith
  have fin : a ^ 4 * ∑ z, smc_e s a y z * (smc_O a z ^ 2 * G z) ≤ c₀ * (68 * ℓ * smc_O a y) + 4500 * (c₁ * c₂ * c₃) * ℓ * (1100 * ℓ * smc_O a y) := by
    calc _ ≤ a ^ 4 * ∑ z, smc_e s a y z * (smc_O a z ^ 2 * (c₀ * smc_e s a x z + 4500 * (c₁ * c₂ * c₃) * ℓ)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (G1 z) (sq_nonneg _)) (smc_e_pos s0 y z).le) (by positivity)
      _ = c₀ * (a ^ 4 * ∑ z, smc_e s a y z * (smc_O a z ^ 2 * smc_e s a x z)) + 4500 * (c₁ * c₂ * c₃) * ℓ * (a ^ 4 * ∑ z, smc_e s a y z * smc_O a z ^ 2) := by
          simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun z _ => by ring
      _ ≤ _ := by
          have i1 := smc_I2 a0 s0 s1 (mem_univ 0) HL (mem_univ x) (mem_univ y)
          have i2 := smc_I3 a0 s0 s1 (mem_univ 0) HL (mem_univ y)
          gcongr
  have N0 := smc_e_pos (a := a) R0 x y
  refine (step y).trans ?_
  set c := c₀ * c₁ * c₂ ^ 2 * c₃ with hc
  have P : ∀ p q r t : ℝ, 1 ≤ p → 1 ≤ q → 1 ≤ r → 1 ≤ t → 1 ≤ p * q * r * t := fun p q r t a b c d => one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) c) d
  have u1 : c₀ ≤ c := by
    calc c₀ = c₀ * 1 * 1 ^ 2 * 1 := by ring
      _ ≤ _ := by rw [hc]; gcongr
  have u2 : c₁ ≤ c := by
    calc c₁ = 1 * c₁ * 1 ^ 2 * 1 := by ring
      _ ≤ _ := by rw [hc]; gcongr
  have u3 : c₂ * c₀ ≤ c := by
    calc c₂ * c₀ = c₀ * 1 * (c₂ * 1) * 1 := by ring
      _ ≤ _ := by rw [hc, sq]; gcongr
  have u4 : c₂ * (c₁ * c₂ * c₃) ≤ c := by
    calc _ = 1 * c₁ * c₂ ^ 2 * c₃ := by ring
      _ ≤ _ := by rw [hc]; gcongr
  have cp : 0 < c := by linarith
  have ℓ2 : ℓ ≤ ℓ ^ 2 := by nlinarith
  have v1 : c₀ * smc_e R a x y ≤ c * ℓ ^ 2 * smc_e R a x y := by gcongr; nlinarith
  have v2 : c₁ * (2200 * ℓ * smc_O a y) ≤ 2200 * (c * ℓ ^ 2 * smc_O a y) := by
    calc _ = 2200 * (c₁ * ℓ * smc_O a y) := by ring
      _ ≤ _ := by gcongr
  have v3 : c₂ * (c₀ * (68 * ℓ * smc_O a y)) ≤ 68 * (c * ℓ ^ 2 * smc_O a y) := by
    calc _ = 68 * ((c₂ * c₀) * ℓ * smc_O a y) := by ring
      _ ≤ _ := by gcongr
  have v4 : c₂ * (4500 * (c₁ * c₂ * c₃) * ℓ * (1100 * ℓ * smc_O a y)) ≤ 4950000 * (c * ℓ ^ 2 * smc_O a y) := by
    calc _ = 4950000 * ((c₂ * (c₁ * c₂ * c₃)) * ℓ ^ 2 * smc_O a y) := by ring
      _ ≤ _ := by gcongr
  have w1 : 0 ≤ c * ℓ ^ 2 * smc_e R a x y := by positivity
  have w2 : 0 ≤ c * ℓ ^ 2 * smc_O a y := by positivity
  have := mul_le_mul_of_nonneg_left fin (by linarith : 0 ≤ c₂)
  nlinarith
end
end Rg
