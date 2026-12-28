import FixedCoupling.RgSmcA13
import FixedCoupling.RgSmcA15

/-!
# Prop. S, part 16: the direction `g̃`
`smc_dir0` : for every bump `b` at `|x| ≤ ρ/4` and `τ ∈ [0,3]` there is `g̃`, zero for `|y| ≥ 3ρ`, `|g̃| ≤ Mℓ³(N+Ω)`, with
`(C⁻¹ g̃)/a² - τΩ² g̃ = b - DΩ³ + E`, `|E| ≤ M(ℓ² s² R⁻⁴ + ηΩ³)` on the ball, `Mℓ³ρ⁻⁴` on `ρ ≤ |y| ≤ 4ρ`, `MΩ³` outside the ball.
-/
open Finset Filter Topology FlatTriviality Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg

/-- The bound of the error, as a function. -/
noncomputable def smc_Er {n : ℕ} [NeZero n] (a s R ρ : ℝ) (y : norm_Site 4 n) : ℝ :=
  (if smc_r a y ≤ ρ then smc_ℓ n a s ^ 2 * (s ^ 2 * (R ^ 4)⁻¹) + smc_η n a s ρ * smc_O a y ^ 3 else smc_O a y ^ 3) + (if ρ ≤ smc_r a y ∧ smc_r a y ≤ 4 * ρ then smc_ℓ n a s ^ 3 * (ρ ^ 4)⁻¹ else 0)

set_option maxHeartbeats 1000000 in
theorem smc_dir0 (C₀ : ℝ) (C1 : 1 ≤ C₀) : ∃ M, 1 ≤ M ∧ ∀ (n : ℕ) [NeZero n] (a s R ρ : ℝ), smc_Sz M n a s R ρ → 8 * a ≤ ρ → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 3 → ∀ (x : norm_Site 4 n) (b : norm_Site 4 n → ℝ),
    4 * smc_r a x ≤ ρ → 2 * (C₀ * R) ≤ ρ → smc_Bump C₀ R a x b → 0 ≤ smc_D a b ∧ smc_D a b ≤ M ∧ ∃ g : norm_Site 4 n → ℝ, (∀ y, 3 * ρ ≤ smc_r a y → g y = 0) ∧
      (∀ y, |g y| ≤ M * smc_ℓ n a s ^ 3 * (smc_e R a x y + smc_O a y)) ∧
      ∀ y, |smc_H g y / a ^ 2 - τ * smc_O a y ^ 2 * g y - (b y - smc_D a b * smc_O a y ^ 3)| ≤ M * smc_Er a s R ρ y := by
  classical
  obtain ⟨M1, M11, h1⟩ := smc_solf C₀ C1
  obtain ⟨M2, M21, h2⟩ := smc_gb C₀ C1 M1 M11
  obtain ⟨M3, M30, h3⟩ := smc_comm
  have c0 : 0 < C₀ := by linarith
  obtain ⟨M, hM⟩ : ∃ c : ℝ, c = M1 * 30 + M2 * 1000 + M3 * (5 * M2) := ⟨_, rfl⟩
  have u1 : M1 * 30 ≤ M := by rw [hM]; nlinarith
  have u2 : M2 * 1000 ≤ M := by rw [hM]; nlinarith
  have u3 : M2 * 1000 + M3 * (5 * M2) ≤ M := by rw [hM]; nlinarith
  refine ⟨M, by linarith, fun n _ a s R ρ Z a8 τ τ0 τ3 x b hx hR H => ?_⟩
  have a0 := Z.a0; have as := Z.as; have ρ1 := Z.ρ1
  have s0 : 0 < s := lt_of_lt_of_le a0 as
  have R0 : 0 < R := lt_of_lt_of_le s0 Z.sR
  have s1 : s ≤ 1 := Z.sR.trans Z.R1
  have ρ0 : 0 < ρ := by linarith
  have P1 : 1 ≤ a * n := by linarith [Z.P]
  have ℓ1 : 1 ≤ smc_ℓ n a s := smc_ℓ1 s0 s1 P1
  have rx := smc_r_nn (a := a) x
  obtain ⟨D0, D1, f, J, hJ, f0, fe, fb⟩ := h1 n a s R ρ (Z.mono (by linarith)) τ τ0 τ3 x b (by linarith) H
  obtain ⟨g1, g2, g3⟩ := h2 n a s R ρ (Z.mono (by linarith)) x b f H f0 fb
  have hP1 := smc_lP_nn P1
  have θ0 : 0 ≤ smc_η n a s ρ := by unfold smc_η; positivity
  set θ := smc_η n a s ρ with hθ
  set ℓ := smc_ℓ n a s with hℓd
  set D := smc_D a b with hD
  set g := smc_g a f with hg
  have O0 := fun y : norm_Site 4 n => smc_O_pos (a := a) y
  have ℓ3 : 1 ≤ ℓ ^ 3 := one_le_pow₀ ℓ1
  have cb : ∀ y : norm_Site 4 n, 0 ≤ smc_cut a ρ y ∧ smc_cut a ρ y ≤ 1 := fun y => smc_ζ01 _
  have cb1 : ∀ y : norm_Site 4 n, smc_r a y ≤ 2 * ρ → smc_cut a ρ y = 1 := fun y hy => smc_ζ1 (by
    rw [div_le_iff₀ (by positivity)]; have := pow_le_pow_left₀ (smc_r_nn y) hy 2; linarith)
  have cb0 : ∀ y : norm_Site 4 n, 3 * ρ ≤ smc_r a y → smc_cut a ρ y = 0 := fun y hy => smc_ζ0 (by
    rw [le_div_iff₀ (by positivity)]; have := pow_le_pow_left₀ (by positivity) hy 2; linarith)
  refine ⟨D0, by linarith, fun y => smc_cut a ρ y * g y, fun y hy => by dsimp only; rw [cb0 y hy, zero_mul], fun y => ?_, fun y => ?_⟩
  · rw [abs_mul, abs_of_nonneg (cb y).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (cb y).2).trans ((g1 y).trans ?_)
    have := O0 y; have := smc_e_pos (a := a) R0 x y
    gcongr; linarith
  -- the equation
  have Hg : smc_H g y = a ^ 2 * f y := smc_Hg a0 f y
  obtain ⟨k1, k2⟩ := h3 n a ρ a0 ρ0 (by linarith) Z.P g y
  have oy := O0 y
  dsimp only
  by_cases hy : smc_r a y ≤ ρ
  · -- in the ball
    have yB : y ∈ smc_B n a ρ := smc_memB.2 hy
    rw [k1 (Or.inl (by linarith)), cb1 y (by linarith), Hg, one_mul, one_mul, mul_div_cancel_left₀ _ (by positivity : a ^ 2 ≠ 0), fe y yB]
    have e : b y - D * smc_O a y ^ 3 + τ * smc_O a y ^ 2 * (a ^ 4 * ∑ z, smc_cs s a y z * f z - smc_O a y * J) - τ * smc_O a y ^ 2 * g y - (b y - D * smc_O a y ^ 3) =
      -(τ * smc_O a y ^ 2 * (g y - a ^ 4 * ∑ z, smc_cs s a y z * f z)) - τ * smc_O a y ^ 3 * J := by ring
    rw [e]
    have o2 := smc_O_le (a := a) y
    have t1 : |τ * smc_O a y ^ 2 * (g y - a ^ 4 * ∑ z, smc_cs s a y z * f z)| ≤ 3 * 2 ^ 2 * (M2 * ℓ ^ 2 * (s ^ 2 * (R ^ 4)⁻¹)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ * smc_O a y ^ 2)]
      exact mul_le_mul (by gcongr) (g3 y) (abs_nonneg _) (by positivity)
    have t2 : |τ * smc_O a y ^ 3 * J| ≤ 3 * smc_O a y ^ 3 * (M1 * θ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ * smc_O a y ^ 3)]
      exact mul_le_mul (by gcongr) hJ (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    refine (add_le_add t1 t2).trans ?_
    unfold smc_Er
    rw [if_pos hy]
    have p1 : 0 ≤ ℓ ^ 2 * (s ^ 2 * (R ^ 4)⁻¹) := by positivity
    have p2 : 0 ≤ θ * smc_O a y ^ 3 := by positivity
    have p3 : 0 ≤ (if ρ ≤ smc_r a y ∧ smc_r a y ≤ 4 * ρ then ℓ ^ 3 * (ρ ^ 4)⁻¹ else 0) := by split_ifs <;> positivity
    have m0 : 0 ≤ M := by linarith
    have q1 : 12 * M2 * (ℓ ^ 2 * (s ^ 2 * (R ^ 4)⁻¹)) ≤ M * (ℓ ^ 2 * (s ^ 2 * (R ^ 4)⁻¹)) := by gcongr; linarith
    have q2 : 3 * M1 * (θ * smc_O a y ^ 3) ≤ M * (θ * smc_O a y ^ 3) := by gcongr; linarith
    have q3 := mul_nonneg m0 p3
    rw [mul_add, mul_add]
    linarith
  · have hy := not_le.1 hy
    have fy : f y = 0 := f0 y fun h => absurd (smc_memB.1 h) (not_le.2 hy)
    have bz : b y = 0 := by
      by_contra hc
      have := (H y).2.2 hc
      linarith [smc_r_tri a0 x y]
    have e : smc_H (fun z => smc_cut a ρ z * g z) y / a ^ 2 - τ * smc_O a y ^ 2 * (smc_cut a ρ y * g y) - (b y - D * smc_O a y ^ 3) =
      (smc_H (fun z => smc_cut a ρ z * g z) y - smc_cut a ρ y * smc_H g y) / a ^ 2 - τ * smc_O a y ^ 2 * (smc_cut a ρ y * g y) + D * smc_O a y ^ 3 := by rw [Hg, fy, bz]; ring
    rw [e]
    have m0 : 0 ≤ M := by linarith
    have t3 : |D * smc_O a y ^ 3| ≤ M * smc_O a y ^ 3 := by rw [abs_of_nonneg (by positivity)]; gcongr; linarith
    unfold smc_Er
    rw [if_neg (not_le.2 hy)]
    -- the sizes away from the ball
    have oρ : smc_O a y ≤ 2 * (ρ ^ 2)⁻¹ := by
      rw [smc_O_eq, div_eq_mul_inv]; gcongr
      have := pow_le_pow_left₀ ρ0.le hy.le 2; linarith
    have nρ : smc_e R a x y ≤ 2 * (ρ ^ 2)⁻¹ := by
      have d : 3 / 4 * ρ ≤ smc_d a x y := by linarith [smc_r_tri a0 x y]
      unfold smc_e
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (by positivity) d 2
      nlinarith [sq_nonneg R]
    have gρ : |g y| ≤ M2 * ℓ ^ 3 * (4 * (ρ ^ 2)⁻¹) := (g1 y).trans (by gcongr; linarith)
    by_cases h4 : smc_r a y ≤ 4 * ρ
    · rw [if_pos ⟨hy.le, h4⟩]
      have t2 : |τ * smc_O a y ^ 2 * (smc_cut a ρ y * g y)| ≤ 48 * M2 * (ℓ ^ 3 * (ρ ^ 4)⁻¹) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ * smc_O a y ^ 2), abs_mul, abs_of_nonneg (cb y).1]
        have r1 : (ρ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ρ1)
        calc _ ≤ 3 * (2 * (ρ ^ 2)⁻¹) ^ 2 * (1 * (M2 * ℓ ^ 3 * (4 * (ρ ^ 2)⁻¹))) := by
              refine mul_le_mul (by gcongr) (mul_le_mul (cb y).2 gρ (abs_nonneg _) zero_le_one) (mul_nonneg (cb y).1 (abs_nonneg _)) (by positivity)
          _ ≤ 3 * (2 * (ρ ^ 2)⁻¹) ^ 2 * (1 * (M2 * ℓ ^ 3 * (4 * 1))) := by gcongr
          _ = _ := by field_simp; ring
      have t1 : |(smc_H (fun z => smc_cut a ρ z * g z) y - smc_cut a ρ y * smc_H g y) / a ^ 2| ≤ M3 * (5 * M2) * (ℓ ^ 3 * (ρ ^ 4)⁻¹) := by
        by_cases h15 : smc_r a y ≤ 3 / 2 * ρ
        · rw [k1 (Or.inl h15), sub_self, zero_div, abs_zero]; positivity
        · have k := k2 _ _ gρ (g2 y (not_le.1 h15).le a8) h4
          rw [abs_div, abs_of_pos (by positivity : 0 < a ^ 2), div_le_iff₀ (by positivity)]
          refine k.trans (le_of_eq ?_)
          field_simp; ring
      refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add t1 t2)) t3).trans ?_)
      have p : 0 ≤ ℓ ^ 3 * (ρ ^ 4)⁻¹ := by positivity
      have q : (M3 * (5 * M2) + 48 * M2) * (ℓ ^ 3 * (ρ ^ 4)⁻¹) ≤ M * (ℓ ^ 3 * (ρ ^ 4)⁻¹) := by gcongr; linarith
      rw [mul_add]; linarith
    · have h4 := not_le.1 h4
      rw [if_neg (fun h => absurd h.2 (not_le.2 h4)), add_zero, k1 (Or.inr h4.le), sub_self, zero_div, cb0 y (by linarith), zero_mul, mul_zero, sub_zero, zero_add]
      exact t3
end Rg
