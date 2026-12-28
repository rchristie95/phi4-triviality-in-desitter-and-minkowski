import FixedCoupling.RgSmaC7
/-!
# P3, part 8: the scales for `a → 0`: `sma_cAt` holds with `k + 1 ≤ c₀ log 𝖫`; `R_b`, `A` against `a`, `z_*` and the side
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)
variable {F : sm_Fam} {a t : ℝ}

theorem sma_cev (B : sm_Base F) : ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ᶠ a in 𝓝[>] 0, 1 ≤ Real.log (bx_LL a) ∧ ∃ M k : ℕ, (k + 1 : ℝ) ≤ c₀ * Real.log (bx_LL a) ∧ ∀ t, F.Rng a t → sma_cAt F a t C M k := by
  obtain ⟨C, C0, hC⟩ := sma_cir' B
  have L0 : (0 : ℝ) < F.L := by exact_mod_cast (by have := B.L1; omega : 0 < F.L)
  have lL : 0 ≤ Real.log F.L := Real.log_nonneg (by exact_mod_cast (by have := B.L1; omega : 1 ≤ F.L))
  have l2 := Real.log_pos (one_lt_two : (1 : ℝ) < 2)
  refine ⟨C, (Real.log F.L + (F.pw + 3 : ℕ)) / Real.log 2 + 2, C0, by positivity, ?_⟩
  filter_upwards [hC, smb_ok B, smb_side B 8, B.side, (Real.tendsto_log_atTop.comp sm_LL).eventually_ge_atTop 1, sm_ev B] with a ir ok sd hs hl ev
  have hl : 1 ≤ Real.log (bx_LL a) := hl
  refine ⟨hl, ?_⟩
  have a0 := ev.1
  have x0 : 0 < bx_LL a := by linarith [ev.2.1]
  obtain ⟨M, M1, h1, h2⟩ := smb_unit a0 sd.1 (c := 1) le_rfl
  have s1 : 1 ≤ F.side a := (one_le_pow₀ ev.2.1).trans hs.1
  have ls : Real.log (F.side a) ≤ (Real.log F.L + (F.pw + 3 : ℕ)) * Real.log (bx_LL a) := by
    have h := Real.log_le_log (by linarith) hs.2
    rw [Real.log_mul L0.ne' (by positivity), Real.log_pow] at h
    nlinarith [mul_le_mul_of_nonneg_left hl lL]
  have ls0 : 0 ≤ Real.log (F.side a) := Real.log_nonneg s1
  refine ⟨M, ⌈Real.log (F.side a) / Real.log 2⌉₊, ?_, fun t ht => ?_⟩
  · have h := (Nat.ceil_lt_add_one (show 0 ≤ Real.log (F.side a) / Real.log 2 by positivity)).le
    have h3 := div_le_div_of_nonneg_right ls l2.le
    calc _ ≤ (Real.log F.L + (F.pw + 3 : ℕ)) * Real.log (bx_LL a) / Real.log 2 + 2 * Real.log (bx_LL a) := by linarith
      _ = _ := by ring
  · have O := ok t ht.1
    refine ⟨O, sd.1, ?_, C0.le, ir, h1, by linarith, ?_, sd.2⟩
    · have := mul_le_mul_of_nonneg_right O.r1 ht.1
      linarith [ht.2]
    · have h := Nat.le_ceil (Real.log (F.side a) / Real.log 2)
      rw [div_le_iff₀ l2, ← Real.log_pow] at h
      have h5 := (Real.log_le_log_iff (by linarith) (by positivity)).1 h
      have : ((F.L ^ F.N a : ℕ) : ℝ) ≤ ((2 ^ ⌈Real.log (F.side a) / Real.log 2⌉₊ * M : ℕ) : ℝ) := by
        push_cast
        refine le_of_mul_le_mul_left ?_ a0
        calc a * (F.L : ℝ) ^ F.N a = F.side a := rfl
          _ ≤ 2 ^ ⌈Real.log (F.side a) / Real.log 2⌉₊ * 1 := by linarith
          _ ≤ 2 ^ ⌈Real.log (F.side a) / Real.log 2⌉₊ * (a * M) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring
      exact_mod_cast this

/-- `a ≤ R_b ≤ 1`, `R_b⁻² ≤ z_*`. -/
lemma sma_cRb (B : sm_Base F) : ∀ᶠ a in 𝓝[>] 0, a ≤ sm_Rb a ∧ 0 < sm_Rb a ∧ sm_Rb a ≤ 1 ∧ (sm_Rb a)⁻¹ ^ 2 ≤ F.zs a := by
  obtain ⟨c, C, c0, hz⟩ := B.zs
  have lim : Tendsto (fun a => bx_LL a ^ (1 / 3 - 1 / 25 : ℝ)) (𝓝[>] 0) atTop := (tendsto_rpow_atTop (by norm_num)).comp sm_LL
  filter_upwards [hz, sm_ev B, lim.eventually_ge_atTop (1 / c)] with a z ev lm
  have x1 := ev.2.1
  have a0 := ev.1
  set x := bx_LL a with hx
  have x0 : 0 < x := by linarith
  have e : sh_Rb2 a = x ^ (-(1 / 25) : ℝ) := by unfold sh_Rb2 sh_e; rw [← hx]; norm_num
  have p : 0 < sh_Rb2 a := by rw [e]; positivity
  have r0 : 0 < sm_Rb a := Real.sqrt_pos.2 p
  have sq : sm_Rb a ^ 2 = x ^ (-(1 / 25) : ℝ) := by unfold sm_Rb; rw [Real.sq_sqrt p.le, e]
  have r1 : sm_Rb a ≤ 1 := by
    have : sm_Rb a ^ 2 ≤ 1 ^ 2 := by rw [sq, one_pow]; exact Real.rpow_le_one_of_one_le_of_nonpos x1 (by norm_num)
    exact (pow_le_pow_iff_left₀ r0.le zero_le_one two_ne_zero).1 this
  refine ⟨?_, r0, r1, ?_⟩
  · have h1 : a ≤ x⁻¹ := by
      rw [bxS_LLe a0, ← hx, Real.exp_neg]
      exact inv_anti₀ x0 (by linarith [Real.add_one_le_exp x])
    have h2 : x⁻¹ ≤ sm_Rb a ^ 2 := by
      rw [sq, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)
    have h3 : sm_Rb a ^ 2 ≤ sm_Rb a := by nlinarith
    linarith
  · refine le_trans ?_ z.1
    rw [inv_pow, sq, Real.rpow_neg x0.le, inv_inv]
    have : x ^ (1 / 3 : ℝ) = x ^ (1 / 3 - 1 / 25 : ℝ) * x ^ (1 / 25 : ℝ) := by rw [← Real.rpow_add x0]; norm_num
    rw [this, ← mul_assoc]
    rw [div_le_iff₀ c0] at lm
    exact le_mul_of_one_le_left (by positivity) (by linarith)

/-- `1 ≤ A ≤ side/96`, `12 ≤ side`. -/
lemma sma_cA (B : sm_Base F) : ∀ᶠ a in 𝓝[>] 0, 1 ≤ sm_A a ∧ 96 * sm_A a ≤ F.side a ∧ 12 ≤ F.side a := by
  filter_upwards [B.side, sm_LL.eventually_ge_atTop 96] with a hs l
  set x := bx_LL a with hx
  have x1 : 1 ≤ x := by linarith
  have e : sm_A a = √(x ^ (5 / 8 : ℝ)) := rfl
  have h1 : 1 ≤ x ^ (5 / 8 : ℝ) := Real.one_le_rpow x1 (by norm_num)
  have h2 : x ^ (5 / 8 : ℝ) ≤ x := by
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)
  have A1 : 1 ≤ sm_A a := by rw [e]; exact Real.one_le_sqrt.2 h1
  have A2 : sm_A a ≤ x := by rw [e]; exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h3 : x ^ 2 ≤ F.side a := (pow_le_pow_right₀ x1 (by omega)).trans hs.1
  exact ⟨A1, by nlinarith, by nlinarith⟩

/-- The distance of `dst` is at least the one used here. -/
lemma sma_cdst (a0 : 0 < a) (x y : F.Site a) : a * sma_cd x y ≤ F.dst a x y := by
  rw [sma_cd_symm]
  refine mul_le_mul_of_nonneg_left ?_ a0.le
  exact_mod_cast nrm_le.2 fun i => single_le_sum (f := fun i => ((y - x) i).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- No wrapping: `|x| ≤ side/4`, `f` in the unit ball around `x`. -/
lemma sma_cwrap (a0 : 0 < a) (s12 : 12 ≤ F.side a) {x y : F.Site a} (hx : F.nr a x ≤ F.side a / 4) (h : a * sma_cd x y ≤ 1) : 3 * nrm (bxS_c y) ≤ F.L ^ F.N a := by
  have h1 := sma_cnr_ge a0 x
  have h2 := sma_cd_tri 0 x y
  rw [sma_cd_zero, sma_cd_zero] at h2
  have h3 : (nrm (bxS_c y) : ℝ) ≤ nrm (bxS_c x) + sma_cd x y := by exact_mod_cast h2
  have h4 := mul_le_mul_of_nonneg_left h3 a0.le
  have : a * (3 * nrm (bxS_c y) : ℝ) ≤ a * (F.L : ℝ) ^ F.N a := by
    show _ ≤ F.side a
    linarith
  exact_mod_cast le_of_mul_le_mul_left this a0
end Rg
