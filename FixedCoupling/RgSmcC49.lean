import FixedCoupling.RgSmcC45
import FixedCoupling.RgSmcC46
import FixedCoupling.RgSmcC47
/-!
# The other modes, part C49: the row of `M³` for `Xⁿ`, by `smc_71`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

set_option maxHeartbeats 1000000 in
theorem smc_Crown (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (K0 : 0 < K) (h52 : sm_52 F K) (HS : sm_Sψ F K) {CL : ℝ} (CL0 : 0 < CL) {C2 : ℝ} (C20 : 0 ≤ C2) (i n : ℕ) (hn : n ≤ 2 * i + 1) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t →
    ∀ J u, sm_LP F a (sm_Rb a) CL J u → ∀ (β g : F.Site a → ℝ), smc_Uq F a (C2 * sm_pl a 1) g →
      F.G a * (a ^ 3 * ∑ y, |smc_U F a g y| * |∫ χ, sm_Mx J y χ ^ 3 * (∑ z, β z * χ z) ^ n ∂F.law a t|) ≤ ε * smc_E F a t i β := by
  obtain ⟨C, m, C0, h71⟩ := smc_71 B D K0 h52 HS CL0
  obtain ⟨k, hA⟩ := smb_at_ev B D
  obtain ⟨cM, hcM⟩ : ∃ z : ℝ, z = 1 + 2 * ((2 * (3 * (i + 1)) - 1)‼ : ℝ) := ⟨_, rfl⟩
  have cM0 : 0 ≤ cM := by rw [hcM]; positivity
  filter_upwards [h71, smc_sizes2 B |>.choose_spec.2, hA, smb_sz B, smc_len_ev B 1, smc_pl1, smc_small (9 * (cM * (4 * (C + 1) ^ 2) * C2 * (1 + 4 * (1 + K) ^ 2))) (2 * m + 1) (show (0 : ℝ) < 1 / 4 by norm_num) ε0]
    with a h71 ⟨_, _, _, _, G0, _, _, _⟩ hA Z l1 pl sm1 t ht J u HJ β g Us
  have A := hA t ht.1
  have a0 := Z.a0
  have pr := A.pr
  have L1 : 1 ≤ bx_LL a := by linarith [Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have R0 := l1.1
  have G1 : F.G a ≤ 9 * bx_LL a ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ L0]; exact Z.G2
  have p1 : 1 ≤ sm_pl a 1 := smc_pl_one pl 1
  have pm : 1 ≤ sm_pl a m := smc_pl_one pl m
  set κ := C2 * sm_pl a 1 with hκ
  have κ0 : 0 ≤ κ := by positivity
  set N := smc_E F a t i β with hN
  have N1 : 1 ≤ N := smc_E1 _ _
  have S0 := sm_S_nn (F := F) a t
  set s := 1 + F.S a t with hs
  have s0 : 0 < s := by linarith
  have s2 : s ≤ (1 + K) * √(bx_LL a) := by
    have := ht.2; have := Real.one_le_sqrt.2 L1; nlinarith
  set w := (C + 1) * sm_pl a m with hw
  have w1 : 1 ≤ w := by rw [hw]; nlinarith
  set r := (sm_Rb a)⁻¹ with hr
  have r0 : 0 < r := by positivity
  have s32 : √s ^ 3 ≤ (1 + K) ^ 2 * bx_LL a ^ (3 / 4 : ℝ) := by
    have h1 : √s ≤ (1 + K) ^ (1 / 2 : ℝ) * bx_LL a ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      refine (Real.rpow_le_rpow s0.le s2 (by norm_num)).trans (le_of_eq ?_)
      rw [Real.mul_rpow (by linarith) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul L0.le]; norm_num
    calc _ ≤ ((1 + K) ^ (1 / 2 : ℝ) * bx_LL a ^ (1 / 4 : ℝ)) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 3
      _ = (1 + K) ^ (3 / 2 : ℝ) * bx_LL a ^ (3 / 4 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_mul L0.le]; norm_num
      _ ≤ (1 + K) ^ (2 : ℝ) * bx_LL a ^ (3 / 4 : ℝ) := by
          refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
      _ = _ := by rw [Real.rpow_two]
  have row : ∀ y, |smc_U F a g y| * |∫ χ, sm_Mx J y χ ^ 3 * (∑ z, β z * χ z) ^ n ∂F.law a t| ≤ |smc_U F a g y| * (4 * w ^ 2 * (r ^ 3 + √s ^ 3 * (4 * F.Om a y)) * (cM * N)) := fun y => by
    by_cases h0 : smc_U F a g y = 0
    · rw [h0, abs_zero, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have o0 : 0 < F.Om a y := smc_O_pos (a := a) y
    have o2 : F.Om a y ≤ 2 := smc_O_le (a := a) y
    set v := √w * (r + √s * F.Om a y) with hv
    have sw : 1 ≤ √w := Real.one_le_sqrt.2 w1
    have v0 : 0 < v := by have := Real.sqrt_nonneg s; positivity
    have h1 : F.GGk a t (fun z => J y z / a) (fun z => J y z / a) ≤ v ^ 2 := by
      refine (h71 t ht J u HJ y (Us.sp y h0)).trans ?_
      have h2 : r ^ 2 + s * F.Om a y ^ 2 ≤ (r + √s * F.Om a y) ^ 2 := by
        have h3 := Real.sq_sqrt s0.le
        have h4 : 0 ≤ r * (√s * F.Om a y) := by have := Real.sqrt_nonneg s; positivity
        nlinarith [h3, h4]
      rw [hv, mul_pow, Real.sq_sqrt (by linarith)]
      refine mul_le_mul ?_ h2 (by positivity) (by linarith)
      rw [hw]; nlinarith
    have e1 : ∀ χ : F.Fld a, sm_Mx J y χ = ∑ z, J y z / a * χ z := fun χ => by unfold sm_Mx; rw [sum_div]; exact sum_congr rfl fun z _ => by ring
    simp only [e1]
    refine abs_integral_le_integral_abs.trans ((smc_M3i B A v0 h1 hn).trans ?_)
    rw [← hcM]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have w3 : √w ^ 3 ≤ w ^ 2 := by
      have h3 := Real.sq_sqrt (show 0 ≤ w by linarith)
      have : √w ≤ w := by nlinarith
      calc _ = √w ^ 2 * √w := by ring
        _ ≤ w * w := by rw [h3]; exact mul_le_mul_of_nonneg_left this (by linarith)
        _ = _ := by ring
    set o := F.Om a y
    set z := √s * o with hz
    have z0 : 0 ≤ z := by have := Real.sqrt_nonneg s; positivity
    have cu : (r + z) ^ 3 ≤ 4 * (r ^ 3 + z ^ 3) := by nlinarith [mul_nonneg (add_nonneg r0.le z0) (sq_nonneg (r - z))]
    have o3 : z ^ 3 ≤ √s ^ 3 * (4 * o) := by
      rw [hz, mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by have := Real.sqrt_nonneg s; positivity)
      have h4 : o ^ 2 ≤ 4 := by nlinarith
      calc o ^ 3 = o ^ 2 * o := by ring
        _ ≤ 4 * o := mul_le_mul_of_nonneg_right h4 o0.le
    calc _ = √w ^ 3 * (r + z) ^ 3 := by rw [hv, mul_pow]
      _ ≤ w ^ 2 * (4 * (r ^ 3 + √s ^ 3 * (4 * o))) := mul_le_mul w3 (cu.trans (by linarith)) (by positivity) (by positivity)
      _ = _ := by ring
  have r3 : r ^ 3 * sm_A a ^ 2 ≤ bx_LL a ^ (3 / 4 : ℝ) := by
    rw [hr, smc_Rb_eq L1, smc_A_eq L1, ← Real.rpow_neg L0.le, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul L0.le, ← Real.rpow_mul L0.le, ← Real.rpow_add L0]
    exact Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
  have q3 : 0 ≤ √s ^ 3 := pow_nonneg (Real.sqrt_nonneg _) 3
  have ll : 0 ≤ bx_LL a ^ (3 / 4 : ℝ) := by positivity
  have N0 : 0 ≤ N := by linarith
  have pp : sm_pl a (2 * m + 1) = sm_pl a m ^ 2 * sm_pl a 1 := by unfold sm_pl; ring
  calc _ ≤ F.G a * (a ^ 3 * ∑ y, |smc_U F a g y| * (4 * w ^ 2 * (r ^ 3 + √s ^ 3 * (4 * F.Om a y)) * (cM * N))) := by gcongr F.G a * (a ^ 3 * ?_); exact sum_le_sum fun y _ => row y
    _ = F.G a * (4 * w ^ 2 * (cM * N) * (r ^ 3 * (a ^ 3 * ∑ y, |smc_U F a g y|) + 4 * √s ^ 3 * (a ^ 3 * ∑ y, |smc_U F a g y| * F.Om a y))) := by
        simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
    _ ≤ F.G a * (4 * w ^ 2 * (cM * N) * (r ^ 3 * (κ * sm_A a ^ 2) + 4 * √s ^ 3 * κ)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left Us.s0 (by positivity)) (mul_le_mul_of_nonneg_left Us.s1 (by positivity))) (by positivity)) G0
    _ = F.G a * (4 * w ^ 2 * (cM * N) * κ * (r ^ 3 * sm_A a ^ 2 + 4 * √s ^ 3)) := by ring
    _ ≤ 9 * bx_LL a ^ (-1 : ℝ) * (4 * w ^ 2 * (cM * N) * κ * (bx_LL a ^ (3 / 4 : ℝ) + 4 * ((1 + K) ^ 2 * bx_LL a ^ (3 / 4 : ℝ)))) := by
        have h1 : r ^ 3 * sm_A a ^ 2 + 4 * √s ^ 3 ≤ bx_LL a ^ (3 / 4 : ℝ) + 4 * ((1 + K) ^ 2 * bx_LL a ^ (3 / 4 : ℝ)) := add_le_add r3 (mul_le_mul_of_nonneg_left s32 (by norm_num))
        refine mul_le_mul G1 (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity) (by positivity)
    _ = N * (9 * (cM * (4 * (C + 1) ^ 2) * C2 * (1 + 4 * (1 + K) ^ 2)) * sm_pl a (2 * m + 1) * (bx_LL a ^ (-1 : ℝ) * bx_LL a ^ (3 / 4 : ℝ))) := by rw [pp, hκ, hw]; ring
    _ = N * (9 * (cM * (4 * (C + 1) ^ 2) * C2 * (1 + 4 * (1 + K) ^ 2)) * sm_pl a (2 * m + 1) * bx_LL a ^ (-(1 / 4) : ℝ)) := by rw [← Real.rpow_add L0]; norm_num
    _ ≤ N * ε := mul_le_mul_of_nonneg_left sm1 N0
    _ = _ := mul_comm _ _
end Rg
