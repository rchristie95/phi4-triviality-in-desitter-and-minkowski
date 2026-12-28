import FixedCoupling.RgSmcC35
/-!
# Prop. A, part C36: from the coarse field to the spins
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

lemma smc_trm (F : sm_Fam) (K0 : ℝ) (k m : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {Pl : ℕ}, smc_Yy F K0 k Pl a t → smb_Law F a t → |smc_EX F a t (2 * m) - F.Mo a t m| ≤ Cr / smb_y a ^ 51 * smc_β F K0 a t ^ (2 * m) := by
  rcases m with _ | j
  · refine ⟨0, le_rfl, fun {a t Pl} Y Lw => ?_⟩
    rw [mul_zero, smc_tr0 Y Lw]; simp
  · obtain ⟨Cr, C0, h⟩ := smc_tr F K0 k j
    refine ⟨Cr, C0, fun {a t Pl} Y Lw => (h Y Lw).trans ?_⟩
    have y0 : 0 < smb_y a := by linarith [Y.y1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Y.β1 (by omega)) (by positivity)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem smc_spins (F : sm_Fam) (K0 C1 Cc : ℝ) (k m : ℕ) (C10 : 0 ≤ C1) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {Pl : ℕ}, smc_Yy F K0 k Pl a t → smb_Law F a t → 0 ≤ F.G a → ∀ c : ℝ, |c| ≤ Cc →
    |c * smc_EX F a t (2 * m + 2) + F.G a / bx_vv ^ 2 * smc_EX F a t (2 * m + 4) - (2 * m + 1) * bx_vv * smc_EX F a t (2 * m)| ≤ C1 * (smb_y a)⁻¹ * (1 + F.S a t) ^ m →
      |c * F.Mo a t (m + 1) + F.G a / bx_vv ^ 2 * F.Mo a t (m + 2) - (2 * m + 1) * bx_vv * F.Mo a t m| ≤ Cr * (smb_y a)⁻¹ * (1 + F.S a t) ^ m := by
  obtain ⟨D1, D10, h1⟩ := smc_tr F K0 k m
  obtain ⟨D2, D20, h2⟩ := smc_tr F K0 k (m + 1)
  obtain ⟨D3, D30, h3⟩ := smc_trm F K0 k m
  have vv := smc_vv24
  refine ⟨C1 + |K0| ^ m * (|Cc| * D1 * |K0| + 9 * D2 * |K0| ^ 3 + (2 * m + 1) * bx_vv * D3), by positivity, ?_⟩
  intro a t Pl Y Lw G0 c hc H
  have y1 := Y.y1; have K1 := Y.K1; have b1 := Y.β1; have S0 := Y.S0
  have y0 : 0 < smb_y a := by linarith
  have K00 : 0 ≤ K0 := by linarith
  rw [abs_of_nonneg K00, abs_of_nonneg ((abs_nonneg c).trans hc)]
  have e1 := h1 Y Lw
  have e2 := h2 Y Lw
  have e3 := h3 Y Lw
  rw [show 2 * (m + 1) + 2 = 2 * m + 4 by ring, show m + 1 + 1 = m + 2 by ring, show 2 * (m + 1) + 1 = 2 * m + 3 by ring] at e2
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs Y.B Y.Z
  set b := smc_β F K0 a t with hb
  have b0 : 0 ≤ b := by linarith
  set s := (1 + F.S a t) ^ m with hs
  have s0 : 0 ≤ s := by positivity
  have bn : ∀ n, b ^ (2 * m + n) ≤ K0 ^ m * s * (K0 * smb_y a ^ 50) ^ n := fun n => by
    rw [pow_add, ← Y.βp m]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 Y.βy n) (by positivity)
  have p : ∀ n l : ℕ, n + 1 ≤ l → smb_y a ^ n / smb_y a ^ l ≤ (smb_y a)⁻¹ := fun n l hn => by
    rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ y0, ← pow_succ]; exact pow_le_pow_right₀ y1 hn
  have Cc0 : 0 ≤ Cc := (abs_nonneg c).trans hc
  have f1 : |c * (smc_EX F a t (2 * m + 2) - F.Mo a t (m + 1))| ≤ K0 ^ m * (Cc * D1 * K0) * (smb_y a)⁻¹ * s := by
    rw [abs_mul]
    calc _ ≤ Cc * (D1 / smb_y a ^ 51 * (K0 ^ m * s * (K0 * smb_y a ^ 50) ^ 1)) := mul_le_mul hc (e1.trans (mul_le_mul_of_nonneg_left (bn 1) (by positivity))) (abs_nonneg _) Cc0
      _ = K0 ^ m * (Cc * D1 * K0) * (smb_y a ^ 50 / smb_y a ^ 51) * s := by ring
      _ ≤ _ := by gcongr; exact p 50 51 (by norm_num)
  have f2 : |F.G a / bx_vv ^ 2 * (smc_EX F a t (2 * m + 4) - F.Mo a t (m + 2))| ≤ K0 ^ m * (9 * D2 * K0 ^ 3) * (smb_y a)⁻¹ * s := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 9 / smb_y a ^ 200 * (D2 / smb_y a ^ 51 * (K0 ^ m * s * (K0 * smb_y a ^ 50) ^ 3)) :=
          mul_le_mul ((div_le_self G0 (one_le_pow₀ (by linarith : (1 : ℝ) ≤ bx_vv))).trans i3) (e2.trans (mul_le_mul_of_nonneg_left (bn 3) (by positivity))) (abs_nonneg _) (by positivity)
      _ = K0 ^ m * (9 * D2 * K0 ^ 3) * (smb_y a ^ 150 / smb_y a ^ 251) * s := by rw [mul_pow, ← pow_mul, show 251 = 200 + 51 by norm_num, pow_add, show 50 * 3 = 150 by norm_num]; field_simp
      _ ≤ _ := by gcongr; exact p 150 251 (by norm_num)
  have f3 : |(2 * m + 1) * bx_vv * (smc_EX F a t (2 * m) - F.Mo a t m)| ≤ K0 ^ m * ((2 * m + 1) * bx_vv * D3) * (smb_y a)⁻¹ * s := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (2 * m + 1) * bx_vv * (D3 / smb_y a ^ 51 * (K0 ^ m * s * (K0 * smb_y a ^ 50) ^ 0)) := mul_le_mul_of_nonneg_left (e3.trans (mul_le_mul_of_nonneg_left (bn 0) (by positivity))) (by positivity)
      _ = K0 ^ m * ((2 * m + 1) * bx_vv * D3) * (smb_y a ^ 0 / smb_y a ^ 51) * s := by ring
      _ ≤ _ := by gcongr; exact p 0 51 (by norm_num)
  rw [abs_le] at f1 f2 f3 H ⊢
  constructor <;> linarith [f1.1, f1.2, f2.1, f2.2, f3.1, f3.2, H.1, H.2]
end Rg
