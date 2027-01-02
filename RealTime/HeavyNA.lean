import RealTime.MassNA
import RealTime.HeavyNMono
/-!
# Negative `t` (added bare mass): the law of the coarse field and its typical fields

Copies of the statements of `FixedCoupling/RgSmbA6, RgSmbA7, RgSmbA10, RgSmbA11, RgSmbA12, RgSmbB9, RgSmbB14, RgSmcB2` for `-C_t/4 ≤ τ ≤ 0`; second moments are bounded by their values at `t = 0` (`MassNMono`).
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.Heavy.N
open RealTime.Mass.N RealTime.Heavy
open Rg

section
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)
variable {F : sm_Fam} {a t : ℝ}

end

section
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)
variable {F : sm_Fam} {a t : ℝ}

end

section
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal Nat
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {a t : ℝ}

variable {k : ℕ}

end

section
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal Nat
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {a t : ℝ}
section
variable {M : ℕ} [NeZero M]
end
variable {k k' : ℕ}

end

section
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal Nat
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {a t : ℝ}
/-- **Atypical fields are rare.** -/
theorem smb_typ (B : sm_Base F) (D : sm_Dict F) {k : ℕ} (hA : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, RngH F a t → Mass.N.smb_At F a t k) {C : ℝ} (C0 : 0 ≤ C) (n : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, RngH F a t →
    a ^ 2 * smb_Q F a 0 (smb_s F a) ≤ C * (smb_s F a : ℝ) ^ 6 → (F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ ≤ (bx_LL a ^ n)⁻¹ := by
  obtain ⟨k', hk'⟩ := smb_kd_ev D
  set c := smb_c2 F.q.P k k' C with hc
  have c0 : 0 ≤ c := by rw [hc]; unfold smb_c2; positivity
  set q : ℕ := 4 * F.pw + 14 + n + 1 with hq
  refine ⟨max 1 (8192 * c * Real.exp q), le_max_left _ _, ?_⟩
  set M := max 1 (8192 * c * Real.exp q) with hM
  have M1 : 1 ≤ M := le_max_left _ _
  filter_upwards [hk', hA, smb_sz B, sm_LL.eventually_ge_atTop (64 * smb_nd F.q.P * (F.L : ℝ) ^ 8)] with a Kd A Z big t ht hQ
  have A := A t ht
  have l := Z.l1
  have l0 : 0 < bx_LL a := by linarith
  have a0 := Z.a0
  have L1 : (1 : ℝ) ≤ F.L := by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast A.K.s1
  set x := Real.log (bx_LL a) with hx
  have x1 : 1 ≤ x := by rw [hx, Real.le_log_iff_exp_le l0]; linarith [Real.exp_one_lt_d9]
  have u2 : M * (x / 2) ≤ sh_u M (F.g a) ^ 2 := by
    unfold sh_u; rw [Real.sq_sqrt (mul_nonneg (by linarith) (by linarith [Z.logg]))]; exact mul_le_mul_of_nonneg_left Z.logg (by linarith)
  have u0 : 0 < sh_u M (F.g a) := Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith [Z.logg]))
  have p1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have px : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have p2 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith [(Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le]
  refine (Mass.N.smb_typ1 B A Kd Z.hs hQ u0 p1).trans ?_
  set p := ⌈x⌉₊ with hp
  have h1 : ((2 * p - 1)‼ : ℝ) * (1024 * c / sh_u M (F.g a) ^ 2) ^ p ≤ (bx_LL a ^ q)⁻¹ := by
    calc _ ≤ (2 * p : ℝ) ^ p * (1024 * c / sh_u M (F.g a) ^ 2) ^ p := mul_le_mul_of_nonneg_right (smb_df p) (by positivity)
      _ = (2 * p * (1024 * c / sh_u M (F.g a) ^ 2)) ^ p := (mul_pow _ _ _).symm
      _ ≤ (Real.exp (-q)) ^ p := by
          refine pow_le_pow_left₀ (by positivity) ?_ p
          calc _ ≤ 2 * (2 * x) * (1024 * c / (M * (x / 2))) := by gcongr
            _ = 8192 * c / M := by field_simp; ring
            _ ≤ _ := by
                rw [div_le_iff₀ (by linarith), Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
                exact le_max_right _ _
      _ = Real.exp (-(q * p)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ Real.exp (-(q * x)) := Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
      _ = _ := by rw [Real.exp_neg, Real.exp_natCast_mul, hx, Real.exp_log l0]
  have h2 : ((F.L ^ F.N a : ℕ) : ℝ) ^ 4 / (smb_s F a : ℝ) ^ 4 ≤ 4 * (F.L : ℝ) ^ 8 * bx_LL a ^ (4 * F.pw + 14) := by
    rw [div_le_iff₀ (by positivity)]
    have e : a * ((F.L ^ F.N a : ℕ) : ℝ) ≤ F.L * bx_LL a ^ (F.pw + 3) := by have := Z.sd; unfold sm_Fam.side at this; push_cast; exact this
    have e2 := pow_le_pow_left₀ (by positivity) e 4
    have e3 := pow_le_pow_left₀ zero_le_one (Z.lam B) 2
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < a ^ 4)
    calc _ = (a * ((F.L ^ F.N a : ℕ) : ℝ)) ^ 4 * 1 := by ring
      _ ≤ (F.L * bx_LL a ^ (F.pw + 3)) ^ 4 * (2 * F.L ^ 2 * (a * smb_s F a) ^ 2 * bx_LL a) ^ 2 := mul_le_mul e2 (by linarith) zero_le_one (by positivity)
      _ = _ := by ring
  calc _ = smb_nd F.q.P * (((F.L ^ F.N a : ℕ) : ℝ) ^ 4 / (smb_s F a : ℝ) ^ 4) * 16 * (((2 * p - 1)‼ : ℝ) * (1024 * c / sh_u M (F.g a) ^ 2) ^ p) := by ring
    _ ≤ smb_nd F.q.P * (4 * (F.L : ℝ) ^ 8 * bx_LL a ^ (4 * F.pw + 14)) * 16 * (bx_LL a ^ q)⁻¹ := by gcongr
    _ = (64 * smb_nd F.q.P * (F.L : ℝ) ^ 8) * (bx_LL a ^ (4 * F.pw + 14) * (bx_LL a ^ q)⁻¹) := by ring
    _ ≤ bx_LL a * (bx_LL a ^ (4 * F.pw + 14) * (bx_LL a ^ q)⁻¹) := mul_le_mul_of_nonneg_right big (by positivity)
    _ = _ := by rw [hq]; generalize 4 * F.pw + 14 = A; rw [pow_succ, pow_add]; field_simp

end

section
open MeasureTheory Filter Topology Finset
open scoped Nat
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}
namespace smb_pg
variable {f g : F.Fld a → ℝ}

end smb_pg
end

section
open MeasureTheory Filter Topology Finset FlatTriviality
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

end

section
open MeasureTheory Filter Topology Finset
open scoped Matrix
namespace smc_Po
variable {V : Type*} [Fintype V] {f g : (V → ℝ) → ℝ}
end smc_Po
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

end
end RealTime.Heavy.N
