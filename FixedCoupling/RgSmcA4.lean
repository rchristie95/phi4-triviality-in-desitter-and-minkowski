import FixedCoupling.RgSmcA3

/-!
# Prop. S, part 4: `-ΔΩ = 2Ω³` on the lattice, and `C(2Ω³) ≈ Ω` on the torus of side `P = a n`

`smc_lap_up`, `smc_lap_lo` : the second difference of `2/(1+ρ)`; `smc_COup`, `smc_COlo` : both bounds. No cut near the faces: `2/(1+ρ)+λρ+μ` is a supersolution, since it grows towards the faces.
-/
open Finset Filter Topology FlatTriviality Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg

lemma smc_two {D s a : ℝ} (hD : 0 < D) (a0 : 0 ≤ a) (hs : 0 ≤ s) (h : 2 * s ≤ D ^ 2) : 1 / D + s / D ^ 3 ≤ D / (D ^ 2 - s) ∧ D / (D ^ 2 - s) ≤ 1 / D + s / D ^ 3 + 2 * s ^ 2 / D ^ 5 := by
  have p : 0 < D ^ 2 - s := by have := pow_pos hD 2; linarith
  constructor
  · rw [div_add_div _ _ hD.ne' (by positivity), div_le_div_iff₀ (by positivity) p]
    nlinarith [mul_nonneg hD.le (sq_nonneg s)]
  · have e : 1 / D + s / D ^ 3 + 2 * s ^ 2 / D ^ 5 = (D ^ 4 + s * D ^ 2 + 2 * s ^ 2) / D ^ 5 := by field_simp
    rw [e, div_le_div_iff₀ p (by positivity)]
    have : (D ^ 4 + s * D ^ 2 + 2 * s ^ 2) * (D ^ 2 - s) = D ^ 6 + s ^ 2 * (D ^ 2 - 2 * s) := by ring
    rw [this]
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 h)]

section
variable {t : Fin 4 → ℝ} {R a : ℝ} (hR : ∑ i, t i ^ 2 = R) (a0 : 0 < a) (ha : a ≤ 1 / 4)
include hR a0 ha
lemma smc_pt (i : Fin 4) : 2 / (1 + (R + 2 * a * t i + a ^ 2)) + 2 / (1 + (R - 2 * a * t i + a ^ 2)) = 4 * ((1 + R + a ^ 2) / ((1 + R + a ^ 2) ^ 2 - 4 * a ^ 2 * t i ^ 2)) ∧ 2 * (4 * a ^ 2 * t i ^ 2) ≤ (1 + R + a ^ 2) ^ 2 := by
  have h1 : t i ^ 2 ≤ R := by rw [← hR]; exact single_le_sum (f := fun i => t i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have R0 : 0 ≤ R := (sq_nonneg _).trans h1
  have a2 : a ^ 2 ≤ 1 / 16 := by nlinarith
  have q1 : 0 < 1 + (R + 2 * a * t i + a ^ 2) := by nlinarith [sq_nonneg (t i + a)]
  have q2 : 0 < 1 + (R - 2 * a * t i + a ^ 2) := by nlinarith [sq_nonneg (t i - a)]
  have e : (1 + R + a ^ 2) ^ 2 - 4 * a ^ 2 * t i ^ 2 = (1 + (R + 2 * a * t i + a ^ 2)) * (1 + (R - 2 * a * t i + a ^ 2)) := by ring
  refine ⟨?_, ?_⟩
  · rw [e, div_add_div _ _ q1.ne' q2.ne', mul_div_assoc']; congr 1; ring
  · have : a ^ 2 * t i ^ 2 ≤ 1 / 16 * R := mul_le_mul a2 h1 (sq_nonneg _) (by norm_num)
    nlinarith [sq_nonneg R, sq_nonneg a, mul_nonneg R0 (sq_nonneg a)]

lemma smc_lap_lo : ∑ i, (2 * (2 / (1 + R)) - 2 / (1 + (R + 2 * a * t i + a ^ 2)) - 2 / (1 + (R - 2 * a * t i + a ^ 2))) ≤ a ^ 2 * (1 + 3 * a ^ 2) * (2 * (2 / (1 + R)) ^ 3) := by
  have R0 : 0 ≤ R := by rw [← hR]; exact sum_nonneg fun _ _ => sq_nonneg _
  set D := 1 + R with hD
  set D' := 1 + R + a ^ 2 with hD'
  have D1 : 1 ≤ D := by linarith
  have DD : D ≤ D' := by rw [hD', hD]; nlinarith [sq_nonneg a]
  have D0 : 0 < D' := by linarith
  have s : ∑ i, (2 * (2 / D) - 2 / (1 + (R + 2 * a * t i + a ^ 2)) - 2 / (1 + (R - 2 * a * t i + a ^ 2))) ≤ ∑ i, (4 / D - 4 / D' - 16 * a ^ 2 / D' ^ 3 * t i ^ 2) := sum_le_sum fun i _ => by
    obtain ⟨h1, h2⟩ := smc_pt hR a0 ha i
    have h3 := (smc_two (a := a) D0 a0.le (by positivity) h2).1
    rw [sub_sub, h1]
    have e : 4 * (1 / D' + 4 * a ^ 2 * t i ^ 2 / D' ^ 3) = 4 / D' + 16 * a ^ 2 / D' ^ 3 * t i ^ 2 := by ring
    have : 2 * (2 / D) = 4 / D := by ring
    linarith
  refine s.trans ?_
  rw [sum_sub_distrib, ← mul_sum, hR, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : ((4 : ℕ) : ℝ) * (4 / D - 4 / D') - 16 * a ^ 2 / D' ^ 3 * R = 16 * a ^ 2 * ((D' ^ 2 - R * D) / (D * D' ^ 3)) := by
    have : D' = D + a ^ 2 := by rw [hD', hD]
    have h : a ^ 2 = D' - D := by linarith
    rw [h]; push_cast; field_simp; ring
  rw [e]
  have k : (D' ^ 2 - R * D) / (D * D' ^ 3) ≤ (1 + 3 * a ^ 2) / D ^ 3 := by
    have k1 : D' ^ 2 - R * D ≤ D * (1 + 3 * a ^ 2) := by
      have : D' = D + a ^ 2 := by rw [hD', hD]
      have h : R = D - 1 := by linarith
      rw [this, h]; nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) (sub_nonneg.2 D1), mul_nonneg (sq_nonneg a) (sub_nonneg.2 (show a ^ 2 ≤ 1 by nlinarith))]
    calc _ ≤ D * (1 + 3 * a ^ 2) / (D * D' ^ 3) := by gcongr
      _ = (1 + 3 * a ^ 2) / D' ^ 3 := by field_simp
      _ ≤ _ := by gcongr
  calc _ ≤ 16 * a ^ 2 * ((1 + 3 * a ^ 2) / D ^ 3) := by gcongr
    _ = _ := by rw [div_pow]; ring

lemma smc_lap_up : a ^ 2 * (1 - 10 * a ^ 2) * (2 * (2 / (1 + R)) ^ 3) ≤ ∑ i, (2 * (2 / (1 + R)) - 2 / (1 + (R + 2 * a * t i + a ^ 2)) - 2 / (1 + (R - 2 * a * t i + a ^ 2))) := by
  have R0 : 0 ≤ R := by rw [← hR]; exact sum_nonneg fun _ _ => sq_nonneg _
  set D := 1 + R with hD
  set D' := 1 + R + a ^ 2 with hD'
  have D1 : 1 ≤ D := by linarith
  have DD : D ≤ D' := by rw [hD', hD]; nlinarith [sq_nonneg a]
  have D0 : 0 < D' := by linarith
  have eD : D' = D + a ^ 2 := by rw [hD', hD]
  have s : ∑ i, (4 / D - 4 / D' - 16 * a ^ 2 / D' ^ 3 * t i ^ 2 - 128 * a ^ 4 * R / D' ^ 5 * t i ^ 2) ≤ ∑ i, (2 * (2 / D) - 2 / (1 + (R + 2 * a * t i + a ^ 2)) - 2 / (1 + (R - 2 * a * t i + a ^ 2))) := sum_le_sum fun i _ => by
    obtain ⟨h1, h2⟩ := smc_pt hR a0 ha i
    have h3 := (smc_two (a := a) D0 a0.le (by positivity) h2).2
    rw [← hD'] at h1
    have ti : t i ^ 2 ≤ R := by rw [← hR]; exact single_le_sum (f := fun i => t i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have e : 4 * (1 / D' + 4 * a ^ 2 * t i ^ 2 / D' ^ 3 + 2 * (4 * a ^ 2 * t i ^ 2) ^ 2 / D' ^ 5) = 4 / D' + 16 * a ^ 2 / D' ^ 3 * t i ^ 2 + 128 * a ^ 4 * t i ^ 2 / D' ^ 5 * t i ^ 2 := by ring
    have e2 : 128 * a ^ 4 * t i ^ 2 / D' ^ 5 * t i ^ 2 ≤ 128 * a ^ 4 * R / D' ^ 5 * t i ^ 2 := by gcongr
    have : 2 * (2 / D) = 4 / D := by ring
    linarith
  refine le_trans ?_ s
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hR, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : ((4 : ℕ) : ℝ) * (4 / D - 4 / D') = 16 * a ^ 2 / (D * D') := by rw [eD]; push_cast; field_simp; ring
  have k1 : 128 * a ^ 4 * R / D' ^ 5 * R ≤ 128 * a ^ 4 / D ^ 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : R * R * D ^ 3 ≤ D' ^ 5 := by
      calc _ ≤ D' * D' * D' ^ 3 := by gcongr <;> linarith
        _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 128 * a ^ 4)]
  have k2 : 16 * a ^ 2 * (1 - 2 * a ^ 2) / D ^ 3 ≤ 16 * a ^ 2 / (D * D') - 16 * a ^ 2 / D' ^ 3 * R := by
    have : 16 * a ^ 2 / (D * D') - 16 * a ^ 2 / D' ^ 3 * R = 16 * a ^ 2 * (D' ^ 2 - R * D) / (D * D' ^ 3) := by field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, mul_assoc (16 * a ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h : R = D - 1 := by linarith
    have a2 : a ^ 2 ≤ 1 := by nlinarith
    set b := a ^ 2 with hb
    have b0 : 0 ≤ b := sq_nonneg a
    have j1 : (1 - 2 * b) * D' ^ 2 ≤ D ^ 2 := by
      rw [eD]
      nlinarith [mul_nonneg b0 (mul_nonneg (by linarith : 0 ≤ D) (sub_nonneg.2 D1)), mul_nonneg b0 b0, mul_nonneg (mul_nonneg b0 b0) b0, mul_nonneg (mul_nonneg b0 b0) (by linarith : 0 ≤ D)]
    have j2 : D' ≤ D' ^ 2 - R * D := by rw [eD, h]; nlinarith [mul_nonneg b0 (by linarith : 0 ≤ D)]
    calc (1 - 2 * b) * (D * D' ^ 3) = ((1 - 2 * b) * D' ^ 2) * (D * D') := by ring
      _ ≤ D ^ 2 * (D * D') := by gcongr
      _ = D' * D ^ 3 := by ring
      _ ≤ _ := by gcongr
  rw [e]
  have : a ^ 2 * (1 - 10 * a ^ 2) * (2 * (2 / D) ^ 3) = 16 * a ^ 2 * (1 - 2 * a ^ 2) / D ^ 3 - 128 * a ^ 4 / D ^ 3 := by rw [div_pow]; ring
  linarith
end
end Rg
