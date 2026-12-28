import FixedCoupling.RgFlB10
import FixedCoupling.RgStE1
/-!
# Package F5c, part 2: the inequalities behind (rb)

`Λ` is the normalised `L⁴` norm of the field on the block, `s = ∑_b φ⁴ ≥ Λ⁴`, `ξ ≤ C₅ (Λ + D)`.
* `flB_R1`: `exp(K₀ - g s/128 + 150 C₁ g (1+ξ)²) (1 + C₁ g² (1+ξ)⁶) ≤ C e^{-gΛ⁴/512} e^{D²/4}`;
* `flB_R2`: a number `Y` below both `exp(C₁ g² s/4 + 26 C₁ g (1+ξ)²)` and `exp(K₀ - g s/128 + 150 C₁ g (1+ξ)²)` satisfies
  `Y (1 + C₁ g² (1+ξ)⁶) ≤ 1 + C r(ξ, D)`, `r` with the constant `c = 1/2`.
-/
namespace Rg

theorem flB_sq3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
theorem flB_p6 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (1 + a + b) ^ 6 ≤ (1 + a) ^ 6 * (1 + b) ^ 6 := by
  rw [← mul_pow]; gcongr; nlinarith [mul_nonneg ha hb]

/-- `1 + y ≤ a⁻¹ e^{a y}`, squared. -/
theorem flB_ey {y : ℝ} (hy : 0 ≤ y) : (1 + y) ^ 2 ≤ 1024 ^ 2 * Real.exp (y / 512) := by
  have h1 : 1 + y ≤ 1024 * Real.exp (y / 1024) := by
    have := Real.add_one_le_exp (y / 1024); linarith
  calc (1 + y) ^ 2 ≤ (1024 * Real.exp (y / 1024)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
theorem flB_eD {D : ℝ} (hD : 0 ≤ D) : (1 + D) ^ 6 ≤ Real.exp 72 * Real.exp (D ^ 2 / 8) := by
  have := stE_pow 6 (ε := 1 / 8) (by norm_num) hD
  norm_num at this ⊢
  rw [show D ^ 2 / 8 = 1 / 8 * D ^ 2 by ring]; exact this

theorem flB_R1 {C₁ C₅ K₀ : ℝ} (h1 : 1 ≤ C₁) (h5 : 1 ≤ C₅) (hK : 0 ≤ K₀) : ∃ C gs : ℝ, 1 ≤ C ∧ 0 < gs ∧ gs ≤ 1 ∧ ∀ g Λ D ξ s : ℝ, 0 < g → g ≤ gs → 0 ≤ Λ → 0 ≤ D →
    0 ≤ ξ → ξ ≤ C₅ * (Λ + D) → Λ ^ 4 ≤ s →
    Real.exp (K₀ - g * s / 128 + 150 * C₁ * g * (1 + ξ) ^ 2) * (1 + C₁ * g ^ 2 * (1 + ξ) ^ 6) ≤ C * Real.exp (-(g * Λ ^ 4) / 512) * Real.exp (D ^ 2 / 4) := by
  set a := 450 * C₁ * C₅ ^ 2 with ha
  have a0 : 0 < a := by positivity
  set W := 1 + 32 * C₁ * (1 + C₅) ^ 6 with hW
  have W1 : 1 ≤ W := by rw [hW]; have : 0 ≤ 32 * C₁ * (1 + C₅) ^ 6 := by positivity
                        linarith
  refine ⟨Real.exp (K₀ + 450 * C₁ + 64 * a ^ 2) * (W * (1024 ^ 2 * Real.exp 72)), min 1 (1 / (8 * a)), ?_, by positivity, min_le_left _ _, ?_⟩
  · have e1 : 1 ≤ Real.exp (K₀ + 450 * C₁ + 64 * a ^ 2) := Real.one_le_exp (by positivity)
    have e2 : 1 ≤ Real.exp 72 := Real.one_le_exp (by norm_num)
    have : 1 ≤ W * (1024 ^ 2 * Real.exp 72) := one_le_mul_of_one_le_of_one_le W1 (one_le_mul_of_one_le_of_one_le (by norm_num) e2)
    exact one_le_mul_of_one_le_of_one_le e1 this
  intro g Λ D ξ s hg hgs hΛ hD hξ hξ' hs
  have g1 : g ≤ 1 := hgs.trans (min_le_left _ _)
  have g2 : g * a ≤ 1 / 8 := by
    have := (le_div_iff₀ (by positivity)).1 (hgs.trans (min_le_right _ _)); linarith
  set y := g * Λ ^ 4 with hy
  have y0 : 0 ≤ y := by positivity
  -- the exponent
  have k1 : (1 + ξ) ^ 2 ≤ 3 * (1 + C₅ ^ 2 * Λ ^ 2 + C₅ ^ 2 * D ^ 2) := by
    calc (1 + ξ) ^ 2 ≤ (1 + C₅ * Λ + C₅ * D) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ _ := (flB_sq3 _ _ _).trans (le_of_eq (by ring))
  have k2 : g * (a * Λ ^ 2) ≤ y / 256 + 64 * a ^ 2 := by
    have : a * Λ ^ 2 ≤ Λ ^ 4 / 256 + 64 * a ^ 2 := by nlinarith [sq_nonneg (Λ ^ 2 / 16 - 8 * a)]
    calc g * (a * Λ ^ 2) ≤ g * (Λ ^ 4 / 256 + 64 * a ^ 2) := by gcongr
      _ = y / 256 + g * (64 * a ^ 2) := by rw [hy]; ring
      _ ≤ _ := by have : g * (64 * a ^ 2) ≤ 1 * (64 * a ^ 2) := by gcongr
                  linarith
  have k3 : K₀ - g * s / 128 + 150 * C₁ * g * (1 + ξ) ^ 2 ≤ (K₀ + 450 * C₁ + 64 * a ^ 2) - y / 256 + D ^ 2 / 8 := by
    have b1 : y ≤ g * s := by rw [hy]; gcongr
    have b2 : 150 * C₁ * g * (1 + ξ) ^ 2 ≤ 150 * C₁ * g * (3 * (1 + C₅ ^ 2 * Λ ^ 2 + C₅ ^ 2 * D ^ 2)) := by gcongr
    have b3 : 150 * C₁ * g * (3 * (1 + C₅ ^ 2 * Λ ^ 2 + C₅ ^ 2 * D ^ 2)) = g * (450 * C₁) + g * (a * Λ ^ 2) + g * a * D ^ 2 := by rw [ha]; ring
    have b4 : g * (450 * C₁) ≤ 1 * (450 * C₁) := by gcongr
    have b5 : g * a * D ^ 2 ≤ 1 / 8 * D ^ 2 := by gcongr
    linarith
  -- the polynomial
  have p1 : g ^ 2 * (1 + Λ) ^ 6 ≤ 32 * (1 + y) ^ 2 := by
    have c1 : (1 + Λ) ^ 2 ≤ 2 * (1 + Λ ^ 2) := by nlinarith [sq_nonneg (1 - Λ)]
    have c2 : (1 + Λ) ^ 6 ≤ 8 * (1 + Λ ^ 2) ^ 3 := by
      calc (1 + Λ) ^ 6 = ((1 + Λ) ^ 2) ^ 3 := by ring
        _ ≤ (2 * (1 + Λ ^ 2)) ^ 3 := by gcongr
        _ = _ := by ring
    have c3 : g * (1 + Λ ^ 2) ^ 2 ≤ 2 * (1 + y) := by
      have : (1 + Λ ^ 2) ^ 2 ≤ 2 * (1 + Λ ^ 4) := by nlinarith [sq_nonneg (1 - Λ ^ 2)]
      calc g * (1 + Λ ^ 2) ^ 2 ≤ g * (2 * (1 + Λ ^ 4)) := by gcongr
        _ = 2 * g + 2 * y := by rw [hy]; ring
        _ ≤ _ := by linarith
    have c4 : g * (1 + Λ ^ 2) ≤ 2 * (1 + y) := le_trans (by
      have : 1 + Λ ^ 2 ≤ (1 + Λ ^ 2) ^ 2 := by nlinarith [sq_nonneg Λ]
      gcongr) c3
    calc g ^ 2 * (1 + Λ) ^ 6 ≤ g ^ 2 * (8 * (1 + Λ ^ 2) ^ 3) := by gcongr
      _ = 8 * ((g * (1 + Λ ^ 2) ^ 2) * (g * (1 + Λ ^ 2))) := by ring
      _ ≤ 8 * ((2 * (1 + y)) * (2 * (1 + y))) := by gcongr
      _ = _ := by ring
  have p2 : 1 + C₁ * g ^ 2 * (1 + ξ) ^ 6 ≤ W * ((1 + y) ^ 2 * (1 + D) ^ 6) := by
    have d1 : (1 + ξ) ^ 6 ≤ (1 + C₅) ^ 6 * ((1 + Λ) ^ 6 * (1 + D) ^ 6) := by
      calc (1 + ξ) ^ 6 ≤ ((1 + C₅) * (1 + Λ + D)) ^ 6 := by
            gcongr; nlinarith [mul_nonneg (by linarith : 0 ≤ C₅) hΛ, mul_nonneg (by linarith : 0 ≤ C₅) hD]
        _ ≤ _ := by rw [mul_pow]; gcongr; exact flB_p6 hΛ hD
    have d2 : 1 ≤ (1 + y) ^ 2 * (1 + D) ^ 6 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
    calc _ ≤ 1 + C₁ * g ^ 2 * ((1 + C₅) ^ 6 * ((1 + Λ) ^ 6 * (1 + D) ^ 6)) := by gcongr
      _ = 1 + C₁ * (1 + C₅) ^ 6 * (1 + D) ^ 6 * (g ^ 2 * (1 + Λ) ^ 6) := by ring
      _ ≤ (1 + y) ^ 2 * (1 + D) ^ 6 + C₁ * (1 + C₅) ^ 6 * (1 + D) ^ 6 * (32 * (1 + y) ^ 2) := by gcongr
      _ = _ := by rw [hW]; ring
  calc _ ≤ Real.exp ((K₀ + 450 * C₁ + 64 * a ^ 2) - y / 256 + D ^ 2 / 8) * (W * ((1024 ^ 2 * Real.exp (y / 512)) * (Real.exp 72 * Real.exp (D ^ 2 / 8)))) := by
        gcongr
        refine p2.trans ?_
        gcongr
        · exact flB_ey y0
        · exact flB_eD hD
    _ = Real.exp (K₀ + 450 * C₁ + 64 * a ^ 2) * (W * (1024 ^ 2 * Real.exp 72)) * (Real.exp (-(y / 256)) * Real.exp (y / 512)) * (Real.exp (D ^ 2 / 8) * Real.exp (D ^ 2 / 8)) := by
        rw [show (K₀ + 450 * C₁ + 64 * a ^ 2) - y / 256 + D ^ 2 / 8 = (K₀ + 450 * C₁ + 64 * a ^ 2) + -(y / 256) + D ^ 2 / 8 by ring, Real.exp_add, Real.exp_add]; ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2 <;> [congr 1; skip] <;> congr 1 <;> ring

theorem flB_e2 {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 2 / x ^ 2 := by
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have := Real.quadratic_le_exp_of_nonneg hx.le; nlinarith

set_option maxHeartbeats 1000000 in
theorem flB_R2 {C₁ C₅ K₀ l : ℝ} (h1 : 1 ≤ C₁) (h5 : 1 ≤ C₅) (hK : 0 ≤ K₀) (hl : 0 ≤ l) : ∃ C gs : ℝ, 0 < C ∧ 0 < gs ∧ gs ≤ 1 ∧
    ∀ g Λ D ξ s Y : ℝ, 0 < g → g ≤ gs → 0 ≤ Λ → 0 ≤ D → 0 ≤ ξ → ξ ≤ C₅ * (Λ + D) → Λ ^ 4 ≤ s → s ≤ l * ξ ^ 4 → 0 ≤ Y →
    Y ≤ Real.exp (C₁ * g ^ 2 / 4 * s + 26 * C₁ * g * (1 + ξ) ^ 2) → Y ≤ Real.exp (K₀ - g * s / 128 + 150 * C₁ * g * (1 + ξ) ^ 2) →
    Y * (1 + C₁ * g ^ 2 * (1 + ξ) ^ 6) ≤ 1 + C * flB_rr (1 / 2) g ξ D := by
  obtain ⟨Ca, ga, a1, a2, a3, R⟩ := flB_R1 h1 (by linarith : 1 ≤ 2 * C₅) hK
  obtain ⟨Cb, gb, b1, b2, b3, S⟩ := flB_R1 h1 h5 hK
  set A := 2 * C₅ * (512 * Ca) with hA
  have A1 : 1 ≤ A := by rw [hA]; nlinarith
  set K₁ := C₁ * l * A ^ 2 / 4 + 52 * C₁ with hK1
  have K10 : 0 ≤ K₁ := by positivity
  set K₂ := K₁ * Real.exp (K₁ * (1 + A ^ 2)) with hK2
  have K20 : 0 ≤ K₂ := by positivity
  set c := A ^ 2 / (16 * C₅ ^ 2) with hc
  have c0 : 0 < c := by positivity
  refine ⟨K₂ * (1 + A ^ 2) + (1 + K₂ * (1 + A ^ 2)) * C₁ * (1 + A) ^ 6 + Cb * (2 / c ^ 2), min ga gb, by positivity, lt_min a2 b2, (min_le_left _ _).trans a3, ?_⟩
  generalize hC : K₂ * (1 + A ^ 2) + (1 + K₂ * (1 + A ^ 2)) * C₁ * (1 + A) ^ 6 + Cb * (2 / c ^ 2) = C
  intro g Λ D ξ s Y hg hgs hΛ hD hξ h h4 hs hY hN hM
  have hg1 : g ≤ 1 := hgs.trans ((min_le_left _ _).trans a3)
  have w0 : 0 ≤ 1 + C₁ * g ^ 2 * (1 + ξ) ^ 6 := by positivity
  set x := g ^ (-1 / 4 : ℝ) with hx
  have x0 : 0 < x := by positivity
  have gx : g * x ^ 4 = 1 := by rw [hx, flB_g4 hg]; exact mul_inv_cancel₀ hg.ne'
  have x1 : 1 ≤ x := by
    by_contra! hh
    have : x ^ 4 < 1 := pow_lt_one₀ x0.le hh (by norm_num)
    nlinarith
  have g12 : g ^ (1 / 2 : ℝ) = g * x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_one_add' hg.le (by norm_num)]; norm_num
  have g34 : g ^ (3 / 4 : ℝ) = g * x := by
    rw [hx, ← Real.rpow_one_add' hg.le (by norm_num)]; norm_num
  have m0 : 0 ≤ flB_m g ξ := by unfold flB_m; positivity
  have n1 : 0 ≤ min (g ^ 2 * (1 + ξ) ^ 6) (g ^ (1 / 2 : ℝ)) := by positivity
  have n2 : 0 ≤ min (g * (1 + ξ ^ 2)) (g ^ (1 / 2 : ℝ)) := by positivity
  have n3 : 0 ≤ g ^ 2 * D ^ 6 := by positivity
  have n4 : 0 ≤ flB_m g ξ * Real.exp (1 / 2 * D ^ 2) := by positivity
  have t1 : 0 ≤ K₂ * (1 + A ^ 2) := by positivity
  have t2 : 0 ≤ (1 + K₂ * (1 + A ^ 2)) * C₁ * (1 + A) ^ 6 := by positivity
  have t3 : 0 ≤ Cb * (2 / c ^ 2) := by positivity
  by_cases hξA : ξ ≤ A * x
  · -- `ξ` at most of order `g^{-1/4}`
    set t := g * (1 + ξ ^ 2) with ht
    have t0 : 0 ≤ t := by positivity
    have xx : 1 ≤ x ^ 2 := one_le_pow₀ x1
    have tA : t ≤ (1 + A ^ 2) * (g * x ^ 2) := by
      have : ξ ^ 2 ≤ (A * x) ^ 2 := by gcongr
      calc t ≤ g * (x ^ 2 + (A * x) ^ 2) := by rw [ht]; gcongr
        _ = _ := by ring
    have gx2 : g * x ^ 2 ≤ 1 := by
      calc g * x ^ 2 ≤ g * x ^ 4 := by gcongr <;> norm_num [x1]
        _ = 1 := gx
    have tB : t ≤ 1 + A ^ 2 := tA.trans (mul_le_of_le_one_right (by positivity) gx2)
    have ex : C₁ * g ^ 2 / 4 * s + 26 * C₁ * g * (1 + ξ) ^ 2 ≤ K₁ * t := by
      have e0 : g * ξ ^ 2 ≤ A ^ 2 * (g * x ^ 2) := by
        calc g * ξ ^ 2 ≤ g * (A * x) ^ 2 := by gcongr
          _ = _ := by ring
      have e1 : g * ξ ^ 4 ≤ A ^ 2 * ξ ^ 2 := by
        calc g * ξ ^ 4 = (g * ξ ^ 2) * ξ ^ 2 := by ring
          _ ≤ (A ^ 2 * (g * x ^ 2)) * ξ ^ 2 := mul_le_mul_of_nonneg_right e0 (sq_nonneg _)
          _ ≤ (A ^ 2 * 1) * ξ ^ 2 := by gcongr
          _ = _ := by ring
      have e2 : (1 + ξ) ^ 2 ≤ 2 * (1 + ξ ^ 2) := by nlinarith [sq_nonneg (1 - ξ)]
      calc _ ≤ C₁ * g ^ 2 / 4 * (l * ξ ^ 4) + 26 * C₁ * g * (2 * (1 + ξ ^ 2)) := by gcongr
        _ = C₁ * g * l / 4 * (g * ξ ^ 4) + 52 * C₁ * t := by rw [ht]; ring
        _ ≤ C₁ * g * l / 4 * (A ^ 2 * ξ ^ 2) + 52 * C₁ * t := by gcongr
        _ = C₁ * l * A ^ 2 / 4 * (g * ξ ^ 2) + 52 * C₁ * t := by ring
        _ ≤ C₁ * l * A ^ 2 / 4 * t + 52 * C₁ * t := by rw [ht]; gcongr; linarith
        _ = _ := by rw [hK1]; ring
    have ey : Y ≤ 1 + K₂ * t := by
      refine (hN.trans (Real.exp_le_exp.2 ex)).trans ?_
      have q1 : Real.exp (K₁ * t) - 1 ≤ K₁ * t * Real.exp (K₁ * t) := by
        have := Real.one_sub_le_exp_neg (K₁ * t)
        have h2 : Real.exp (K₁ * t) * Real.exp (-(K₁ * t)) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (K₁ * t)]
      have q2 : Real.exp (K₁ * t) ≤ Real.exp (K₁ * (1 + A ^ 2)) := Real.exp_le_exp.2 (by gcongr)
      have : K₁ * t * Real.exp (K₁ * t) ≤ K₁ * t * Real.exp (K₁ * (1 + A ^ 2)) := by gcongr
      rw [hK2]; linarith
    set z := g ^ 2 * (1 + ξ) ^ 6 with hz
    have z0 : 0 ≤ z := by positivity
    have zA : z ≤ (1 + A) ^ 6 * (g * x ^ 2) := by
      have : 1 + ξ ≤ (1 + A) * x := by linarith
      calc z ≤ g ^ 2 * ((1 + A) * x) ^ 6 := by rw [hz]; gcongr
        _ = (1 + A) ^ 6 * (g * x ^ 2) * (g * x ^ 4) := by ring
        _ = _ := by rw [gx, mul_one]
    have r1 : t ≤ (1 + A ^ 2) * min t (g ^ (1 / 2 : ℝ)) := by
      rw [g12]; rcases min_cases t (g * x ^ 2) with ⟨m, -⟩ | ⟨m, -⟩ <;> rw [m]
      · nlinarith [mul_nonneg (sq_nonneg A) t0]
      · exact tA
    have r2 : z ≤ (1 + A) ^ 6 * min z (g ^ (1 / 2 : ℝ)) := by
      rw [g12]; rcases min_cases z (g * x ^ 2) with ⟨m, -⟩ | ⟨m, -⟩ <;> rw [m]
      · exact le_mul_of_one_le_left z0 (one_le_pow₀ (by linarith))
      · exact zA
    have w1 : 0 ≤ min t (g ^ (1 / 2 : ℝ)) := n2
    have w2 : 0 ≤ min z (g ^ (1 / 2 : ℝ)) := n1
    have v1 : Y * (1 + C₁ * g ^ 2 * (1 + ξ) ^ 6) ≤ (1 + K₂ * t) * (1 + C₁ * z) := by
      exact (mul_le_mul_of_nonneg_right ey w0).trans (le_of_eq (by rw [hz]; ring))
    have v2 : K₂ * t ≤ K₂ * (1 + A ^ 2) * min t (g ^ (1 / 2 : ℝ)) :=
      (mul_le_mul_of_nonneg_left r1 K20).trans (le_of_eq (by ring))
    have v3 : (1 + K₂ * t) * C₁ * z ≤ (1 + K₂ * (1 + A ^ 2)) * C₁ * (1 + A) ^ 6 * min z (g ^ (1 / 2 : ℝ)) := by
      have u1 : (1 + K₂ * t) * C₁ ≤ (1 + K₂ * (1 + A ^ 2)) * C₁ := mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left tB K20]) (by linarith)
      exact (mul_le_mul u1 r2 z0 (by positivity)).trans (le_of_eq (by ring))
    have v4 : K₂ * (1 + A ^ 2) * min t (g ^ (1 / 2 : ℝ)) ≤ C * min t (g ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) w1
    have v5 : (1 + K₂ * (1 + A ^ 2)) * C₁ * (1 + A) ^ 6 * min z (g ^ (1 / 2 : ℝ)) ≤ C * min z (g ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) w2
    have C0 : 0 ≤ C := by linarith
    have v6 : C * flB_rr (1 / 2) g ξ D = C * min z (g ^ (1 / 2 : ℝ)) + C * (flB_m g ξ * Real.exp (1 / 2 * D ^ 2)) + C * (g ^ 2 * D ^ 6) + C * min t (g ^ (1 / 2 : ℝ)) := by
      unfold flB_rr; ring
    have v7 := mul_nonneg C0 n3
    have v8 := mul_nonneg C0 n4
    rw [v6]
    have v9 : (1 + K₂ * t) * (1 + C₁ * z) = 1 + K₂ * t + (1 + K₂ * t) * C₁ * z := by ring
    linarith
  · push Not at hξA
    have h7 : 0 ≤ C * flB_rr (1 / 2) g ξ D := by
      have : 0 ≤ C := by linarith
      unfold flB_rr; positivity
    by_cases hDΛ : D ≤ Λ
    · -- the field is large in `L⁴`
      have h' : ξ ≤ 2 * C₅ * (Λ + 0) := h.trans (by nlinarith)
      have r := R g Λ 0 ξ s hg (hgs.trans (min_le_left _ _)) hΛ le_rfl hξ h' h4
      have lΛ : 512 * Ca * x ≤ Λ := by
        have : 2 * C₅ * (512 * Ca * x) ≤ 2 * C₅ * Λ := by calc _ = A * x := by rw [hA]; ring
                                                             _ ≤ _ := by linarith
        exact le_of_mul_le_mul_left this (by positivity)
      have y1 : 512 * Ca ≤ g * Λ ^ 4 := by
        calc 512 * Ca ≤ (512 * Ca) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
          _ = g * (512 * Ca * x) ^ 4 := by rw [mul_pow _ x, mul_left_comm, gx, mul_one]
          _ ≤ _ := by gcongr
      have e1 : Ca * Real.exp (-(g * Λ ^ 4) / 512) ≤ 1 := by
        have : Real.exp (-(g * Λ ^ 4) / 512) ≤ Real.exp (-Ca) := Real.exp_le_exp.2 (by linarith)
        have h2 : Real.exp (-Ca) * Real.exp Ca = 1 := by rw [← Real.exp_add]; simp
        have h3 := Real.add_one_le_exp Ca
        calc _ ≤ Real.exp Ca * Real.exp (-Ca) := by gcongr; linarith
          _ = 1 := by rw [mul_comm]; exact h2
      have : Y * (1 + C₁ * g ^ 2 * (1 + ξ) ^ 6) ≤ 1 := (mul_le_mul_of_nonneg_right hM w0).trans (r.trans (by simpa using e1))
      linarith
    · -- the oscillation is large
      push Not at hDΛ
      have r := S g Λ D ξ s hg (hgs.trans (min_le_right _ _)) hΛ hD hξ h h4
      have lD : A * x ≤ 2 * C₅ * D := by nlinarith
      have D2 : c * x ^ 2 ≤ D ^ 2 / 4 := by
        have : (A * x) ^ 2 ≤ (2 * C₅ * D) ^ 2 := by gcongr
        rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      have mg : flB_m g ξ = g * x := by
        unfold flB_m; rw [g34]; refine min_eq_right ?_
        have : x ≤ 1 + ξ := by nlinarith
        calc g * x = g * x * (g * x ^ 4) ^ 2 := by rw [gx]; ring
          _ = g ^ 3 * x ^ 9 := by ring
          _ ≤ _ := by gcongr
      have e1 : Real.exp (D ^ 2 / 4) ≤ 2 / c ^ 2 * (g * x) * Real.exp (1 / 2 * D ^ 2) := by
        have q1 : Real.exp (-(D ^ 2 / 4)) ≤ 2 / c ^ 2 * (g * x) := by
          calc _ ≤ Real.exp (-(c * x ^ 2)) := Real.exp_le_exp.2 (by linarith)
            _ ≤ 2 / (c * x ^ 2) ^ 2 := flB_e2 (by positivity)
            _ = 2 / c ^ 2 * (x ^ 4)⁻¹ := by rw [mul_pow, ← pow_mul, div_mul_eq_div_div, div_eq_mul_inv (2 / c ^ 2)]
            _ = 2 / c ^ 2 * g := by rw [← eq_inv_of_mul_eq_one_left gx]
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hg.le x1) (by positivity)
        calc Real.exp (D ^ 2 / 4) = Real.exp (-(D ^ 2 / 4)) * Real.exp (1 / 2 * D ^ 2) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right q1 (Real.exp_pos _).le
      have y0 : 0 ≤ g * Λ ^ 4 := by positivity
      have e2 : Real.exp (-(g * Λ ^ 4) / 512) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have C0 : 0 ≤ C := by linarith
      have i1 : Cb * Real.exp (-(g * Λ ^ 4) / 512) ≤ Cb := mul_le_of_le_one_right (by linarith) e2
      have i2 := mul_le_mul i1 e1 (Real.exp_pos _).le (by linarith)
      have i3 : Cb * (2 / c ^ 2 * (g * x) * Real.exp (1 / 2 * D ^ 2)) = Cb * (2 / c ^ 2) * (flB_m g ξ * Real.exp (1 / 2 * D ^ 2)) := by rw [mg]; ring
      have i4 : Cb * (2 / c ^ 2) * (flB_m g ξ * Real.exp (1 / 2 * D ^ 2)) ≤ C * (flB_m g ξ * Real.exp (1 / 2 * D ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) n4
      have i5 := (mul_le_mul_of_nonneg_right hM w0).trans r
      have v6 : C * flB_rr (1 / 2) g ξ D = C * min (g ^ 2 * (1 + ξ) ^ 6) (g ^ (1 / 2 : ℝ)) + C * (flB_m g ξ * Real.exp (1 / 2 * D ^ 2)) + C * (g ^ 2 * D ^ 6) +
          C * min (g * (1 + ξ ^ 2)) (g ^ (1 / 2 : ℝ)) := by unfold flB_rr; ring
      have j1 := mul_nonneg C0 n1
      have j2 := mul_nonneg C0 n2
      have j3 := mul_nonneg C0 n3
      rw [v6]; linarith
end Rg
