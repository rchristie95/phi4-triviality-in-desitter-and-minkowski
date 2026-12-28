import FixedCoupling.RgSmcB4
import FixedCoupling.RgSmcA16
/-!
# Prop. S, part B9: the sizes satisfy what `smc_dir0` needs
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

lemma smc_side_eq : F.side a = a * ((F.L ^ F.N a : ℕ) : ℝ) := by unfold sm_Fam.side; push_cast; rfl

theorem smc_par (B : sm_Base F) : ∃ c : ℝ, 1 ≤ c ∧ ∀ M : ℝ, 1 ≤ M → ∀ᶠ a : ℝ in 𝓝[>] 0, smc_Sz M (F.L ^ F.N a) a (bx_LL a)⁻¹ (sm_Rb a) (4 * sm_A a) ∧ 8 * a ≤ 4 * sm_A a ∧
    smc_ℓ (F.L ^ F.N a) a (bx_LL a)⁻¹ ≤ c * sm_pl a 1 ∧ smc_η (F.L ^ F.N a) a (bx_LL a)⁻¹ (4 * sm_A a) ≤ c * sm_pl a 1 * bx_LL a ^ (-(5 / 8) : ℝ) := by
  obtain ⟨c0, c01, hQ⟩ := smc_Q_ev B
  set c1 := 4000 * (1 + Real.log (4 * c0) + (F.pw + 4)) with hc1
  have lc : 0 ≤ Real.log (4 * c0) := Real.log_nonneg (by linarith)
  have c1p : 1 ≤ c1 := by rw [hc1]; have : (0 : ℝ) ≤ F.pw := Nat.cast_nonneg _; linarith
  refine ⟨2 + 257 * c1, by linarith, fun M M1 => ?_⟩
  filter_upwards [hQ, smc_len_ev B 48, smc_len_ev B 1, sm_LL.eventually_ge_atTop (32 * M), smc_small (M * (2 + 257 * c1)) 1 (show (0 : ℝ) < 5 / 8 by norm_num) one_pos, smc_small 1 0 (show (0 : ℝ) < 49 / 50 by norm_num) one_pos, sm_pos] with a Q l1 l2 big sm sm2 a0
  have L1 : 1 ≤ bx_LL a := by linarith
  have L0 : 0 < bx_LL a := by linarith
  obtain ⟨R0, -, lR, lA, A1, _⟩ := l1
  have pl1 : sm_pl a 1 = Real.log (bx_LL a) := pow_one _
  have La : bx_LL a ≤ 1 / a := by
    unfold bx_LL; have := Real.log_le_sub_one_of_pos (show 0 < 1 / a by positivity); linarith
  have aL : a ≤ (bx_LL a)⁻¹ := by rw [le_inv_comm₀ a0 L0, ← one_div]; exact La
  have sR : (bx_LL a)⁻¹ ≤ sm_Rb a := by
    rw [smc_Rb_eq L1, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
  set P := F.side a with hP
  have eP : P = a * ((F.L ^ F.N a : ℕ) : ℝ) := smc_side_eq
  have P1 : bx_LL a ^ 13 ≤ P := Q.P1
  have PL : bx_LL a ≤ P := (le_self_pow₀ L1 (by norm_num)).trans P1
  have P0 : 0 < P := by linarith
  -- logarithms
  have lP : ∀ T, 1 ≤ T → T ≤ c0 * bx_LL a ^ (F.pw + 4) → smc_lP T ≤ c1 * Real.log (bx_LL a) := fun T T1 hT => by
    unfold smc_lP
    have h1 : Real.log (4 * T) ≤ Real.log (4 * c0) + (F.pw + 4) * Real.log (bx_LL a) := by
      calc _ ≤ Real.log (4 * c0 * bx_LL a ^ (F.pw + 4)) := Real.log_le_log (by linarith) (by linarith)
        _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have := Q.lg
    rw [hc1]; nlinarith
  have A2 : sm_A a ^ 2 = bx_LL a ^ (5 / 8 : ℝ) := by rw [smc_A_eq L1, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
  have A2L : sm_A a ^ 2 ≤ bx_LL a := by
    rw [A2]; have := Real.rpow_le_rpow_of_exponent_le L1 (show (5 / 8 : ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
  have pn : 0 < bx_LL a ^ (-(5 / 8) : ℝ) := by positivity
  have i1 : (bx_LL a)⁻¹ ≤ bx_LL a ^ (-(5 / 8) : ℝ) := by rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
  have iL : (bx_LL a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L1
  have hl := Q.lg
  have η1 : smc_η (F.L ^ F.N a) a (bx_LL a)⁻¹ (4 * sm_A a) ≤ (2 + 257 * c1) * sm_pl a 1 * bx_LL a ^ (-(5 / 8) : ℝ) := by
    unfold smc_η
    rw [← eP, pl1]
    have h1 := lP P (by linarith) (Q.P2.trans (by gcongr; norm_num))
    have h0 := smc_lP_nn (show 1 ≤ P by linarith)
    have h2 : ((4 * sm_A a) ^ 2)⁻¹ ≤ bx_LL a ^ (-(5 / 8) : ℝ) := by
      rw [mul_pow, A2, Real.rpow_neg L0.le]; exact inv_anti₀ (by positivity) (by nlinarith [show 0 < bx_LL a ^ (5 / 8 : ℝ) by positivity])
    have h3 : (4 * sm_A a) ^ 4 / P ^ 2 ≤ 256 * bx_LL a ^ (-(5 / 8) : ℝ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left i1 (by norm_num))
      rw [div_le_iff₀ (by positivity)]
      calc _ = 256 * (sm_A a ^ 2) ^ 2 := by ring
        _ ≤ 256 * bx_LL a ^ 2 := by gcongr
        _ ≤ 256 * bx_LL a ^ 25 := by gcongr; norm_num
        _ = 256 * (bx_LL a)⁻¹ * (bx_LL a ^ 13) ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    have h4 : (bx_LL a)⁻¹ ^ 2 ≤ (bx_LL a)⁻¹ := by rw [pow_two]; exact mul_le_of_le_one_left (by positivity) iL
    calc _ ≤ bx_LL a ^ (-(5 / 8) : ℝ) + bx_LL a ^ (-(5 / 8) : ℝ) + c1 * Real.log (bx_LL a) * (bx_LL a ^ (-(5 / 8) : ℝ) + 256 * bx_LL a ^ (-(5 / 8) : ℝ)) := by
          gcongr; exacts [aL.trans i1, h4.trans i1]
      _ = (2 * 1 + 257 * c1 * Real.log (bx_LL a)) * bx_LL a ^ (-(5 / 8) : ℝ) := by ring
      _ ≤ (2 * Real.log (bx_LL a) + 257 * c1 * Real.log (bx_LL a)) * bx_LL a ^ (-(5 / 8) : ℝ) := by gcongr
      _ = _ := by ring
  refine ⟨⟨a0, aL, sR, by linarith, ?_, by linarith, by rw [← eP]; linarith, ?_, ?_⟩, ?_, ?_, η1⟩
  · have := inv_anti₀ (by linarith) (show (4 : ℝ) ≤ bx_LL a by linarith); linarith [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  · rw [← eP]
    have n0 : (0 : ℝ) < (F.L ^ F.N a : ℕ) := by by_contra h; rw [eP] at P0; nlinarith
    have e : Real.log ((F.L ^ F.N a : ℕ) : ℝ) = Real.log P + bx_LL a := by
      rw [eP, Real.log_mul a0.ne' n0.ne']; unfold bx_LL; rw [one_div, Real.log_inv]; ring
    have h1 := Real.log_le_sub_one_of_pos P0
    rw [e]
    have h2 : 1 + (Real.log P + bx_LL a) ≤ 2 * P := by linarith
    have h3 : 32 * M * bx_LL a ≤ P := by
      calc _ ≤ bx_LL a * bx_LL a := by gcongr
        _ = bx_LL a ^ 2 := by ring
        _ ≤ bx_LL a ^ 13 := pow_le_pow_right₀ L1 (by norm_num)
        _ ≤ P := P1
    calc _ ≤ M * (2 * P * (4 ^ 2 * bx_LL a)) := by rw [mul_pow]; gcongr
      _ = P * (32 * M * bx_LL a) := by ring
      _ ≤ P * P := by gcongr
      _ = _ := by ring
  · calc _ ≤ M * ((2 + 257 * c1) * sm_pl a 1 * bx_LL a ^ (-(5 / 8) : ℝ)) := by gcongr
      _ ≤ 1 := by linarith
  · linarith
  · unfold smc_ℓ
    rw [← eP, pl1, div_inv_eq_mul]
    refine (lP (P * bx_LL a) (by nlinarith) ?_).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    calc _ ≤ c0 * bx_LL a ^ (F.pw + 3) * bx_LL a := by gcongr; exact Q.P2
      _ = _ := by ring
end Rg
