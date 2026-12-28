import Mathlib
/-!
# P5, part 20: the powers: `smb_alg1` (cancellation of `a`), `smb_alg2` (powers of `y = 𝖫^{1/200}`)
-/
namespace Rg

/-- All powers of `a` cancel. -/
lemma smb_alg1 {a s l α A β ρ R C G g U V W T P c8 c9 q : ℝ} {m N : ℕ} (a0 : 0 < a) (s0 : 0 < s) (β0 : 0 < β) (A0 : 0 < A) (R0 : 0 < R) (hl : l = (a * s)⁻¹) (hα : α = A / s) (hρ : ρ = R / a) :
    β ^ (2 * m + 1) * (G / a ^ 2 * (α * (50000 * C ^ 4 / ρ ^ 2) + G * (16000 * C ^ 3 * ρ ^ 2) * (α ^ 5 * (16 * C ^ 2)) + C * g * C * (α ^ 3 * (4 * C))) * (c9 * ((α * β)⁻¹ * (8196 * T) + V / a * P)))
      + G * (8 * C * (U / s) ^ 2 * ((2 * m + 1) * (β ^ (2 * m) * c8))) * (80000 * (16000 * C ^ 3 * ρ ^ 2))
      + G / a ^ 3 * (8 * C * (U / s) ^ 2 * (C / s) * (β ^ (2 * m + 1) * (c9 * P)) * V
        + 8 * C * (U / s) ^ 2 * (U / s * (C * U ^ N) * (a * ρ) ^ 2) * (β ^ (2 * m + 1) * c9) * W) + a * G * (1 / s ^ 3 * (β ^ (2 * m + 1) * q)) * (V / a ^ 4) =
    β ^ (2 * m) * (G * c9 * (50000 * C ^ 4 * R⁻¹ ^ 2 + 256000 * C ^ 5 * A ^ 4 * G * l ^ 4 * R ^ 2 + 4 * C ^ 3 * A ^ 2 * g * l ^ 2) * (8196 * T + A * β * l * V * P)
      + G * (8 * C * U ^ 2 * l ^ 2 * R ^ 2 * (2 * m + 1) * c8 * 80000 * 16000 * C ^ 3)
      + G * l ^ 3 * β * (8 * C ^ 2 * U ^ 2 * c9 * P * V + 8 * C ^ 2 * U ^ (N + 3) * R ^ 2 * c9 * W + q * V)) := by
  subst hl hα hρ
  have e1 : β ^ (2 * m + 1) = β ^ (2 * m) * β := pow_succ _ _
  have e2 : U ^ (N + 3) = U ^ N * U ^ 3 := pow_add _ _ _
  rw [e1, e2]
  generalize β ^ (2 * m) = B
  generalize U ^ N = UN
  field_simp
  ring

/-- The powers of `y`. -/
lemma smb_alg2 {K y l A β R C G g U V W T P c8 c9 q μ : ℝ} {N : ℕ} (K1 : 1 ≤ K) (y1 : 1 ≤ y) (l0 : 0 ≤ l) (A0 : 0 ≤ A) (β0 : 0 ≤ β) (C0 : 0 ≤ C) (G0 : 0 ≤ G) (g0 : 0 ≤ g) (U0 : 0 ≤ U) (V0 : 0 ≤ V) (W0 : 0 ≤ W) (T0 : 0 ≤ T) (P0 : 0 ≤ P) (c80 : 0 ≤ c8) (c90 : 0 ≤ c9) (q0 : 0 ≤ q) (μ0 : 0 ≤ μ)
    (hl : l ≤ K * y ^ 51) (hA : A ≤ K) (hβ : β ≤ K * y ^ 50) (hR : R ^ 2 = 1 / y ^ 8) (hC : C ≤ K) (hG : G ≤ K / y ^ 200) (hg : g ≤ K / y ^ 200) (hU : U ^ 2 ≤ K * y) (hV : V ≤ K * y ^ 201)
    (hW : U ^ (N + 3) * W ≤ K * y) (hT : T ≤ K * y ^ 168) (hP : P ≤ K / y ^ 400) (h8 : c8 ≤ K) (h9 : c9 ≤ K) (hq : q ≤ K / y ^ 400) (hμ : μ ≤ K) :
    G * c9 * (50000 * C ^ 4 * R⁻¹ ^ 2 + 256000 * C ^ 5 * A ^ 4 * G * l ^ 4 * R ^ 2 + 4 * C ^ 3 * A ^ 2 * g * l ^ 2) * (8196 * T + A * β * l * V * P)
      + G * (8 * C * U ^ 2 * l ^ 2 * R ^ 2 * μ * c8 * 80000 * 16000 * C ^ 3)
      + G * l ^ 3 * β * (8 * C ^ 2 * U ^ 2 * c9 * P * V + 8 * C ^ 2 * U ^ (N + 3) * R ^ 2 * c9 * W + q * V) ≤ 10 ^ 11 * K ^ 30 * (1 / y ^ 4) := by
  have y0 : 0 < y := by linarith
  have K0 : 0 < K := by linarith
  have hRi : R⁻¹ ^ 2 = y ^ 8 := by rw [inv_pow, hR]; field_simp
  rw [hRi, hR]
  have Kp : ∀ {i j : ℕ}, i ≤ j → K ^ i ≤ K ^ j := fun h => pow_le_pow_right₀ K1 h
  have yp : ∀ {i j : ℕ}, i ≤ j → y ^ i ≤ y ^ j := fun h => pow_le_pow_right₀ y1 h
  have yi : ∀ {i j : ℕ}, i ≤ j → 1 / y ^ j ≤ 1 / y ^ i := fun h => one_div_le_one_div_of_le (by positivity) (yp h)
  have b1 : 50000 * C ^ 4 * y ^ 8 + 256000 * C ^ 5 * A ^ 4 * G * l ^ 4 * (1 / y ^ 8) + 4 * C ^ 3 * A ^ 2 * g * l ^ 2 ≤ 306004 * K ^ 14 * y ^ 8 := by
    calc _ ≤ 50000 * K ^ 4 * y ^ 8 + 256000 * K ^ 5 * K ^ 4 * (K / y ^ 200) * (K * y ^ 51) ^ 4 * (1 / y ^ 8) + 4 * K ^ 3 * K ^ 2 * (K / y ^ 200) * (K * y ^ 51) ^ 2 := by gcongr
      _ = 50000 * K ^ 4 * y ^ 8 + 256000 * K ^ 14 * (1 / y ^ 4) + 4 * K ^ 8 * (1 / y ^ 98) := by field_simp
      _ ≤ 50000 * K ^ 14 * y ^ 8 + 256000 * K ^ 14 * y ^ 8 + 4 * K ^ 14 * y ^ 8 := by
          have h1 : 1 ≤ y ^ 8 := one_le_pow₀ y1
          have h2 : 1 / y ^ 4 ≤ y ^ 8 := (div_le_one (by positivity)).2 (one_le_pow₀ y1) |>.trans h1
          have h3 : 1 / y ^ 98 ≤ y ^ 8 := (div_le_one (by positivity)).2 (one_le_pow₀ y1) |>.trans h1
          have h4 := Kp (show 4 ≤ 14 by norm_num)
          have h5 := Kp (show 8 ≤ 14 by norm_num)
          gcongr
      _ = _ := by ring
  have b2 : 8196 * T + A * β * l * V * P ≤ 8197 * K ^ 5 * y ^ 168 := by
    calc _ ≤ 8196 * (K * y ^ 168) + K * (K * y ^ 50) * (K * y ^ 51) * (K * y ^ 201) * (K / y ^ 400) := by gcongr
      _ = 8196 * K ^ 1 * y ^ 168 + K ^ 5 * (1 / y ^ 98) := by field_simp
      _ ≤ 8196 * K ^ 5 * y ^ 168 + K ^ 5 * y ^ 168 := by
          have h1 : 1 ≤ y ^ 168 := one_le_pow₀ y1
          have h3 : 1 / y ^ 98 ≤ y ^ 168 := (div_le_one (by positivity)).2 (one_le_pow₀ y1) |>.trans h1
          have h4 := Kp (show 1 ≤ 5 by norm_num)
          gcongr
      _ = _ := by ring
  have t1 : G * c9 * (50000 * C ^ 4 * y ^ 8 + 256000 * C ^ 5 * A ^ 4 * G * l ^ 4 * (1 / y ^ 8) + 4 * C ^ 3 * A ^ 2 * g * l ^ 2) * (8196 * T + A * β * l * V * P) ≤ 306004 * 8197 * K ^ 30 * (1 / y ^ 4) := by
    calc _ ≤ (K / y ^ 200) * K * (306004 * K ^ 14 * y ^ 8) * (8197 * K ^ 5 * y ^ 168) := by gcongr
      _ = 306004 * 8197 * K ^ 21 * (1 / y ^ 24) := by field_simp
      _ ≤ _ := by have := Kp (show 21 ≤ 30 by norm_num); have := yi (show 4 ≤ 24 by norm_num); gcongr
  have t2 : G * (8 * C * U ^ 2 * l ^ 2 * (1 / y ^ 8) * μ * c8 * 80000 * 16000 * C ^ 3) ≤ 8 * 80000 * 16000 * K ^ 30 * (1 / y ^ 4) := by
    calc _ ≤ (K / y ^ 200) * (8 * K * (K * y) * (K * y ^ 51) ^ 2 * (1 / y ^ 8) * K * K * 80000 * 16000 * K ^ 3) := by gcongr
      _ = 8 * 80000 * 16000 * K ^ 10 * (1 / y ^ 105) := by field_simp
      _ ≤ _ := by have := Kp (show 10 ≤ 30 by norm_num); have := yi (show 4 ≤ 105 by norm_num); gcongr
  have b3 : 8 * C ^ 2 * U ^ 2 * c9 * P * V + 8 * C ^ 2 * U ^ (N + 3) * (1 / y ^ 8) * c9 * W + q * V ≤ 17 * K ^ 6 * (1 / y ^ 7) := by
    calc _ = 8 * C ^ 2 * U ^ 2 * c9 * P * V + 8 * C ^ 2 * (U ^ (N + 3) * W) * (1 / y ^ 8) * c9 + q * V := by ring
      _ ≤ 8 * K ^ 2 * (K * y) * K * (K / y ^ 400) * (K * y ^ 201) + 8 * K ^ 2 * (K * y) * (1 / y ^ 8) * K + (K / y ^ 400) * (K * y ^ 201) := by gcongr
      _ = 8 * K ^ 6 * (1 / y ^ 198) + 8 * K ^ 4 * (1 / y ^ 7) + K ^ 2 * (1 / y ^ 199) := by field_simp
      _ ≤ 8 * K ^ 6 * (1 / y ^ 7) + 8 * K ^ 6 * (1 / y ^ 7) + K ^ 6 * (1 / y ^ 7) := by
          have h1 := yi (show 7 ≤ 198 by norm_num); have h2 := yi (show 7 ≤ 199 by norm_num)
          have h3 := Kp (show 4 ≤ 6 by norm_num); have h4 := Kp (show 2 ≤ 6 by norm_num)
          gcongr
      _ = _ := by ring
  have t3 : G * l ^ 3 * β * (8 * C ^ 2 * U ^ 2 * c9 * P * V + 8 * C ^ 2 * U ^ (N + 3) * (1 / y ^ 8) * c9 * W + q * V) ≤ 17 * K ^ 30 * (1 / y ^ 4) := by
    calc _ ≤ (K / y ^ 200) * (K * y ^ 51) ^ 3 * (K * y ^ 50) * (17 * K ^ 6 * (1 / y ^ 7)) := by gcongr
      _ = 17 * K ^ 11 * (1 / y ^ 4) := by field_simp
      _ ≤ _ := by have := Kp (show 11 ≤ 30 by norm_num); gcongr
  have p : 0 ≤ K ^ 30 * (1 / y ^ 4) := by positivity
  nlinarith
end Rg
