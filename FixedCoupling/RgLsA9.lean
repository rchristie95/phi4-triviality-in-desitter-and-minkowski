import FixedCoupling.RgLsA8
/-!
Package S4b (first half), part 9: the inequalities behind **Lemma 5 (ii), (iii)**.
-/
open Finset
namespace Rg

lemma lsA_exp_lin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : Real.exp t ≤ 1 + 2 * t := by
  have h2 := Real.one_sub_le_exp_neg t
  have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos t
  have h5 : Real.exp t * (1 - t) ≤ 1 := by nlinarith
  nlinarith

lemma lsA_exp_D {t x : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hx : 0 ≤ x) : Real.exp (t * x) ≤ 1 + t * Real.exp (2 * x) := by
  have q1 := Real.one_sub_le_exp_neg (t * x)
  have h3 : Real.exp (t * x) * Real.exp (-(t * x)) = 1 := by rw [← Real.exp_add]; simp
  have q2 : Real.exp (t * x) ≤ Real.exp x := Real.exp_le_exp.2 (mul_le_of_le_one_left hx h1)
  have q3 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have q4 : Real.exp (t * x) ≤ 1 + t * x * Real.exp (t * x) := by nlinarith [Real.exp_pos (t * x)]
  calc _ ≤ 1 + t * x * Real.exp (t * x) := q4
    _ ≤ 1 + t * Real.exp x * Real.exp x := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

lemma lsA_quart {K g x : ℝ} (hg : 0 ≤ g) (h : g * K ^ 2 * 2 ^ 20 ≤ 1) (_hx : 0 ≤ x) : 1 + K * g ^ 2 * x ^ 6 ≤ Real.exp (g * x ^ 4 / 128) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := g * x ^ 4 / 128) (by positivity)
  refine le_trans ?_ h1
  have h2 : K * g * x ^ 2 ≤ 1 / 128 + g * x ^ 4 / 32768 := by
    nlinarith [mul_nonneg hg (sq_nonneg (x ^ 2 - 16384 * K))]
  have h3 : 0 ≤ g * x ^ 4 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  nlinarith

lemma lsA_p6 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (1 + a + b) ^ 6 ≤ 729 * (1 + a ^ 6 + b ^ 6) := by
  have h1 : 0 ≤ a ^ 6 := by positivity
  have h2 : 0 ≤ b ^ 6 := by positivity
  have k : ∀ c : ℝ, 0 ≤ c → 1 + a + b ≤ 3 * c → c ^ 6 ≤ 1 + a ^ 6 + b ^ 6 → (1 + a + b) ^ 6 ≤ 729 * (1 + a ^ 6 + b ^ 6) := fun c h0 h h' => by
    calc (1 + a + b) ^ 6 ≤ (3 * c) ^ 6 := by gcongr
      _ = 729 * c ^ 6 := by ring
      _ ≤ _ := by gcongr
  rcases le_total a b with h | h
  · rcases le_total 1 b with h' | h'
    · exact k b hb (by linarith) (by linarith)
    · exact k 1 zero_le_one (by linarith) (by rw [one_pow]; linarith)
  · rcases le_total 1 a with h' | h'
    · exact k a ha (by linarith) (by linarith)
    · exact k 1 zero_le_one (by linarith) (by rw [one_pow]; linarith)

/-- Behind (ii). -/
theorem lsA_Ireal {C₁ C₂ C₅ : ℝ} (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h5 : 1 ≤ C₅) : ∃ C gs : ℝ, 1 ≤ C ∧ 0 < gs ∧ gs ≤ 1 ∧ ∀ g Λ D ξ s : ℝ, 0 < g → g ≤ gs → 0 ≤ Λ → 0 ≤ D →
    0 ≤ ξ → ξ ≤ C₅ * (Λ + D) → Λ ^ 4 ≤ s →
    Real.exp (-(g / 64) * s + C₂ * g * (1 + D ^ 2)) * (1 + C₁ * g ^ 2 * (1 + ξ) ^ 6) ≤ Real.exp (-(g / 128) * s) * ((1 + C * g) * (1 + C * g * Real.exp (4 * D ^ 2))) := by
  set K := 729 * C₁ * C₅ ^ 6 with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨1 + (2 * C₂ + K + 2 * C₂ * K) + (C₂ + 6 * K + 6 * C₂ * K), min 1 (min (1 / (2 * C₂ + 1)) (1 / (K ^ 2 * 2 ^ 20 + 1))), ?_, by positivity, min_le_left _ _, ?_⟩
  · have : 0 ≤ (2 * C₂ + K + 2 * C₂ * K) + (C₂ + 6 * K + 6 * C₂ * K) := by positivity
    linarith
  intro g Λ D ξ s hg hgs hΛ hD hξ hξ' hs
  have g1 : g ≤ 1 := hgs.trans (min_le_left _ _)
  have g2 : g * (2 * C₂ + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hgs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have g3 : g * (K ^ 2 * 2 ^ 20 + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hgs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have a1 := lsA_exp_lin (t := C₂ * g) (by positivity) (by nlinarith)
  have a2 := lsA_exp_D (t := C₂ * g) (x := D ^ 2) (by positivity) (by nlinarith) (by positivity)
  have a3 := lsA_quart (K := K) hg.le (by nlinarith) hΛ
  have a4 : Real.exp (g * Λ ^ 4 / 128) ≤ Real.exp (g * s / 128) := Real.exp_le_exp.2 (by gcongr)
  have a5 : D ^ 6 ≤ 6 * Real.exp (D ^ 2) := by
    have := Real.pow_div_factorial_le_exp (D ^ 2) (by positivity) 3
    rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial], div_le_iff₀ (by norm_num)] at this
    nlinarith
  have b1 : 1 + C₁ * g ^ 2 * (1 + ξ) ^ 6 ≤ (1 + K * g) * (1 + K * g ^ 2 * Λ ^ 6) * (1 + K * g * D ^ 6) := by
    have c1 : (1 + ξ) ^ 6 ≤ C₅ ^ 6 * (729 * (1 + Λ ^ 6 + D ^ 6)) := by
      calc (1 + ξ) ^ 6 ≤ (C₅ * (1 + Λ + D)) ^ 6 := by gcongr; nlinarith
        _ ≤ _ := by rw [mul_pow]; gcongr; exact lsA_p6 hΛ hD
    have c2 : C₁ * g ^ 2 * (1 + ξ) ^ 6 ≤ K * g ^ 2 * (1 + Λ ^ 6 + D ^ 6) := by
      calc _ ≤ C₁ * g ^ 2 * (C₅ ^ 6 * (729 * (1 + Λ ^ 6 + D ^ 6))) := by gcongr
        _ = _ := by rw [hK]; ring
    have gg : g ^ 2 ≤ g := by nlinarith
    have c3 : K * g ^ 2 ≤ K * g := by gcongr
    have c4 : K * g ^ 2 * D ^ 6 ≤ K * g * D ^ 6 := by gcongr
    have x1 : 0 ≤ K * g := by positivity
    have x2 : 0 ≤ K * g ^ 2 * Λ ^ 6 := by positivity
    have x3 : 0 ≤ K * g * D ^ 6 := by positivity
    have x4 : 1 + K * g + K * g ^ 2 * Λ ^ 6 + K * g * D ^ 6 ≤ (1 + K * g) * (1 + K * g ^ 2 * Λ ^ 6) * (1 + K * g * D ^ 6) := by
      have := mul_nonneg x1 x2; have := mul_nonneg x1 x3; have := mul_nonneg x2 x3; have := mul_nonneg (mul_nonneg x1 x2) x3
      nlinarith
    linarith
  set e2 := Real.exp (2 * D ^ 2)
  set e1 := Real.exp (D ^ 2) with he1
  set e4 := Real.exp (4 * D ^ 2) with he4
  have E0 : 0 < e1 := Real.exp_pos _
  have E2 : 0 < e2 := Real.exp_pos _
  have f1 : e2 ≤ e4 := Real.exp_le_exp.2 (by nlinarith [sq_nonneg D])
  have f2 : e1 ≤ e4 := Real.exp_le_exp.2 (by nlinarith [sq_nonneg D])
  have f3 : e2 * e1 ≤ e4 := by rw [he1, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg D])
  have p1 : (1 + 2 * (C₂ * g)) * (1 + K * g) ≤ 1 + (2 * C₂ + K + 2 * C₂ * K) * g := by
    have : 2 * C₂ * K * (g * g) ≤ 2 * C₂ * K * (g * 1) := by gcongr
    nlinarith
  have p2 : (1 + C₂ * g * e2) * (1 + K * g * D ^ 6) ≤ 1 + (C₂ + 6 * K + 6 * C₂ * K) * g * e4 := by
    have k1 : C₂ * g * e2 ≤ C₂ * g * e4 := by gcongr
    have k2 : K * g * D ^ 6 ≤ K * g * (6 * e4) := by gcongr; exact a5.trans (by linarith)
    have k3 : C₂ * g * e2 * (K * g * D ^ 6) ≤ C₂ * 1 * K * g * (6 * e4) := by
      calc _ ≤ C₂ * g * e2 * (K * g * (6 * e1)) := by gcongr
        _ = C₂ * g * K * g * (6 * (e2 * e1)) := by ring
        _ ≤ _ := by gcongr
    nlinarith
  have s0 : 0 ≤ s := le_trans (by positivity) hs
  calc _ ≤ Real.exp (-(g / 64) * s + C₂ * g * (1 + D ^ 2)) * ((1 + K * g) * (1 + K * g ^ 2 * Λ ^ 6) * (1 + K * g * D ^ 6)) := by gcongr
    _ = Real.exp (-(g / 64) * s) * (Real.exp (C₂ * g) * Real.exp (C₂ * g * D ^ 2)) * ((1 + K * g) * (1 + K * g ^ 2 * Λ ^ 6) * (1 + K * g * D ^ 6)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(g / 64) * s) * ((1 + 2 * (C₂ * g)) * (1 + C₂ * g * e2)) * ((1 + K * g) * Real.exp (g * s / 128) * (1 + K * g * D ^ 6)) := by
        gcongr; exact a3.trans a4
    _ = (Real.exp (-(g / 64) * s) * Real.exp (g * s / 128)) * (((1 + 2 * (C₂ * g)) * (1 + K * g)) * ((1 + C₂ * g * e2) * (1 + K * g * D ^ 6))) := by ring
    _ ≤ (Real.exp (-(g / 64) * s) * Real.exp (g * s / 128)) * ((1 + (2 * C₂ + K + 2 * C₂ * K) * g) * (1 + (C₂ + 6 * K + 6 * C₂ * K) * g * e4)) := by gcongr
    _ ≤ _ := by
        rw [← Real.exp_add, show -(g / 64) * s + g * s / 128 = -(g / 128) * s by ring]
        have z1 : 0 ≤ 2 * C₂ + K + 2 * C₂ * K := by positivity
        have z2 : 0 ≤ C₂ + 6 * K + 6 * C₂ * K := by positivity
        have w1 : (2 * C₂ + K + 2 * C₂ * K) * g ≤ (1 + (2 * C₂ + K + 2 * C₂ * K) + (C₂ + 6 * K + 6 * C₂ * K)) * g := mul_le_mul_of_nonneg_right (by linarith) hg.le
        have w2 : (C₂ + 6 * K + 6 * C₂ * K) * g ≤ (1 + (2 * C₂ + K + 2 * C₂ * K) + (C₂ + 6 * K + 6 * C₂ * K)) * g := mul_le_mul_of_nonneg_right (by linarith) hg.le
        have w3 := mul_le_mul_of_nonneg_right w2 (Real.exp_pos (4 * D ^ 2)).le
        refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) (Real.exp_pos _).le

/-- Behind (iii). `S = ∑_X D²`. -/
theorem lsA_Kreal {C₅ c : ℝ} (h5 : 1 ≤ C₅) (hc : 0 < c) (hc1 : c ≤ 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ g Λ D ξ Q S : ℝ, 0 < g → g ≤ 1 → 0 ≤ Λ → 0 ≤ D → 0 ≤ ξ → ξ ≤ C₅ * (Λ + D) →
    c * min (g * Λ ^ 4) 1 ≤ Q → D ^ 2 ≤ S →
    min (g ^ 3 * (1 + ξ) ^ 9) (g ^ (3 / 4 : ℝ)) * Real.exp (1 / 2 * S) ≤ C * (√g * Q + g * Real.exp (4 * S)) := by
  obtain ⟨E9, hE9⟩ : ∃ E9 : ℝ, ∀ D : ℝ, 0 ≤ D → (1 + D) ^ 9 ≤ E9 * Real.exp (D ^ 2) :=
    ⟨_, fun D hD => by have := stE_pow 9 (ε := 1) one_pos hD; rwa [one_mul] at this⟩
  set K := (2 * C₅) ^ 9 with hK
  have K1 : 1 ≤ K := one_le_pow₀ (by linarith)
  have E90 : 1 ≤ E9 := by have := hE9 0 le_rfl; simpa using this
  refine ⟨K * E9 + K ^ 2 / c + 1, le_add_of_nonneg_left (by positivity), ?_⟩
  intro g Λ D ξ Q S hg hg1 hΛ hD hξ hξ' hQ hS
  have Q0 : 0 ≤ Q := le_trans (by positivity) hQ
  have S0 : 0 ≤ S := le_trans (by positivity) hS
  set h := g ^ (1 / 4 : ℝ) with hh
  have h0 : 0 < h := by positivity
  have h4 : h ^ 4 = g := by rw [hh, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
  have h3 : g ^ (3 / 4 : ℝ) = h ^ 3 := by rw [hh, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
  have h2 : √g = h ^ 2 := by rw [← h4, show h ^ 4 = (h ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h1 : h ≤ 1 := by
    by_contra! hh1
    have : 1 < h ^ 4 := one_lt_pow₀ hh1 (by norm_num)
    linarith
  rw [h2, h3]
  set μ := min (g ^ 3 * (1 + ξ) ^ 9) (h ^ 3) with hμ
  have μ0 : 0 ≤ μ := by positivity
  set E := Real.exp (1 / 2 * S) with hE
  have E1 : 0 < E := Real.exp_pos _
  have Kc : 0 ≤ K ^ 2 / c := by positivity
  by_cases hc2 : Λ ≤ 1 + D
  · have b1 : 1 + ξ ≤ 2 * C₅ * (1 + D) := by nlinarith
    have b2 : μ ≤ g * (K * E9 * Real.exp (D ^ 2)) := by
      calc μ ≤ g ^ 3 * (1 + ξ) ^ 9 := min_le_left _ _
        _ ≤ g * (2 * C₅ * (1 + D)) ^ 9 := by gcongr; exact pow_le_of_le_one hg.le hg1 (by norm_num)
        _ = g * (K * (1 + D) ^ 9) := by rw [mul_pow]
        _ ≤ g * (K * (E9 * Real.exp (D ^ 2))) := by gcongr; exact hE9 D hD
        _ = _ := by ring
    have b3 : Real.exp (D ^ 2) * E ≤ Real.exp (4 * S) := by rw [hE, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    calc μ * E ≤ g * (K * E9 * Real.exp (D ^ 2)) * E := by gcongr
      _ = K * E9 * (g * (Real.exp (D ^ 2) * E)) := by ring
      _ ≤ K * E9 * (g * Real.exp (4 * S)) := by gcongr
      _ ≤ (K * E9 + K ^ 2 / c + 1) * (h ^ 2 * Q + g * Real.exp (4 * S)) := by
          have : 0 ≤ h ^ 2 * Q := by positivity
          have : 0 ≤ g * Real.exp (4 * S) := by positivity
          gcongr <;> linarith
  · push Not at hc2
    have b1 : 1 + ξ ≤ 2 * C₅ * Λ := by nlinarith
    have b2 : μ ≤ K * (g ^ 3 * Λ ^ 9) := by
      calc μ ≤ g ^ 3 * (1 + ξ) ^ 9 := min_le_left _ _
        _ ≤ g ^ 3 * (2 * C₅ * Λ) ^ 9 := by gcongr
        _ = _ := by rw [mul_pow]; ring
    have b3 : μ ^ 2 ≤ K ^ 2 / c * (h ^ 2 * Q) * g := by
      rw [← h4]
      rcases le_total (g * Λ ^ 4) 1 with d | d
      · rw [min_eq_left d] at hQ
        have x1 : h * Λ ≤ 1 := by
          by_contra! hx
          have : 1 < (h * Λ) ^ 4 := one_lt_pow₀ hx (by norm_num)
          rw [mul_pow, h4] at this; linarith
        have hx0 : 0 ≤ h * Λ := by positivity
        calc μ ^ 2 ≤ (K * (g ^ 3 * Λ ^ 9)) ^ 2 := by gcongr
          _ = K ^ 2 * (h ^ 6 * (h * Λ) ^ 18) := by rw [← h4]; ring
          _ ≤ K ^ 2 * (h ^ 6 * (h * Λ) ^ 4) := by gcongr _ * (_ * ?_); exact pow_le_pow_of_le_one hx0 x1 (by norm_num)
          _ = K ^ 2 / c * (h ^ 2 * (c * (g * Λ ^ 4))) * h ^ 4 := by rw [← h4]; field_simp
          _ ≤ _ := by gcongr
      · rw [min_eq_right d, mul_one] at hQ
        calc μ ^ 2 ≤ (h ^ 3) ^ 2 := by gcongr; exact min_le_right _ _
          _ = 1 / c * (h ^ 2 * c) * h ^ 4 := by field_simp
          _ ≤ K ^ 2 / c * (h ^ 2 * Q) * h ^ 4 := by gcongr; exact one_le_pow₀ K1
    have b4 : μ * E ≤ μ ^ 2 / g + g * E ^ 2 := by
      have : 0 ≤ (μ - g * E) ^ 2 / g := by positivity
      have e : (μ - g * E) ^ 2 / g = μ ^ 2 / g - 2 * (μ * E) + g * E ^ 2 := by field_simp; ring
      have := mul_nonneg μ0 E1.le
      linarith
    have b5 : E ^ 2 ≤ Real.exp (4 * S) := by rw [hE, ← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
    have b6 : μ ^ 2 / g ≤ K ^ 2 / c * (h ^ 2 * Q) := by rw [div_le_iff₀ hg]; exact b3
    have b7 : g * E ^ 2 ≤ g * Real.exp (4 * S) := by gcongr
    have z1 : 0 ≤ h ^ 2 * Q := by positivity
    have z2 : 0 ≤ g * Real.exp (4 * S) := by positivity
    have z3 : 0 ≤ K * E9 := by positivity
    nlinarith [mul_nonneg z3 z1, mul_nonneg z3 z2, mul_nonneg Kc z2]
end Rg
