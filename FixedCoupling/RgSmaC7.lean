import FixedCoupling.RgSmaC6
/-!
# P3, part 7: the three estimates at one spacing: (5.2) (`near`), and (decay1) (`dec1`, `dec2`)
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)
variable {F : sm_Fam} {a t : ℝ}

lemma sma_csq {A B T : ℝ} (A0 : 0 ≤ A) (T0 : 0 ≤ T) (h : A * B ≤ T ^ 2) : √A * √B ≤ T := by
  rw [← Real.sqrt_mul A0]; exact Real.sqrt_le_iff.2 ⟨T0, h⟩

namespace sma_cAt
variable {C : ℝ} {M k : ℕ} (H : sma_cAt F a t C M k) {f : F.Site a → ℝ} {b β : ℝ} {x : F.Site a} {R : ℕ}
include H

theorem near (B : sm_Base F) (b0 : 0 ≤ b) (R1 : 1 ≤ R) (h2 : a * R ≤ 2) (hβ : b * (a * R) ^ 4 ≤ β) (hf : ∀ y, |f y| ≤ b) (hs : ∀ y, f y ≠ 0 → sma_cd x y ≤ R)
    (hn : ∀ y, f y ≠ 0 → 3 * nrm (bxS_c y) ≤ F.L ^ F.N a) :
    F.GG a t f f ≤ 457488 * C * β ^ 2 / (a * R) ^ 2 + 10 ^ 60 * F.S a t * (C * β * F.zs a * ((k + 1) / (1 + F.nr a x ^ 2) + 1 / (a * R) ^ 2 / (1 + F.nr a x ^ 2) ^ 2)) ^ 2 :=
  (sma_cfs2 B H.O H.ht H.C0 H.ir hn fun z => le_rfl).trans (add_le_add (H.first b0 R1 hβ hf hs) (H.near2 B b0 R1 h2 hβ hf hs))

lemma O33 (B : sm_Base F) : F.GG a t (F.O3 a) (F.O3 a) ≤ 4 * F.S a t := by
  have h := smb_S_GG B H.O
  have h0 := sma_cGG_nn B H.O (F.O3 a) (F.O3 a)
  have := mul_le_mul_of_nonneg_right H.O.r1 h0
  linarith

/-- `⟨φ'(f) X'⟩ ≲ S` for unit balls. -/
theorem dec1 (B : sm_Base F) (h2 : a * R ≤ 2) (hf : ∀ y, |f y| ≤ 1) (hs : ∀ y, f y ≠ 0 → sma_cd x y ≤ R) : F.GG a t f (F.O3 a) ≤ 10 ^ 11 * F.S a t := by
  have a0 := H.O.a0
  have S0 := H.S_nn B
  obtain ⟨r, r4, r8⟩ := H.rad
  have Rr : R ≤ r := by
    have : a * (R : ℝ) ≤ a * r := by linarith
    exact_mod_cast le_of_mul_le_mul_left this a0
  have key := H.slow B (g := f) (s := fun _ => 0) (κ := 0) (b := 1) le_rfl zero_le_one (fun _ => le_rfl) x r4 r8 (fun _ _ _ => by simp) (fun y => by
    rw [zero_add]
    by_cases h : f y = 0
    · rw [h, abs_zero]; split_ifs <;> norm_num
    · rw [ite_eq_left ((hs y h).trans Rr)]; exact hf y)
  have k1 : F.GG a t f f ≤ 1024 * (2049 / 2) ^ 6 * F.S a t := key.trans (le_of_eq (by simp))
  refine (sma_cGG_cs B H.O f (F.O3 a)).trans (sma_csq (sma_cGG_nn B H.O f f) (by positivity) ?_)
  calc _ ≤ 1024 * (2049 / 2) ^ 6 * F.S a t * (4 * F.S a t) := mul_le_mul k1 (H.O33 B) (sma_cGG_nn B H.O _ _) (by positivity)
    _ = 1024 * (2049 / 2) ^ 6 * 4 * F.S a t ^ 2 := by ring
    _ ≤ (10 ^ 11) ^ 2 * F.S a t ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = _ := by ring

/-- `⟨φ'(f) X'⟩ ≲ ℓ (1 + z_* S)/(1+|x|²)` for unit balls. -/
theorem dec2 (B : sm_Base F) (b0 : 0 ≤ b) (R1 : 1 ≤ R) (h1 : 1 ≤ a * R) (h2 : a * R ≤ 2) (hβ : b * (a * R) ^ 4 ≤ β) (hf : ∀ y, |f y| ≤ b) (hs : ∀ y, f y ≠ 0 → sma_cd x y ≤ R)
    (hn : ∀ y, f y ≠ 0 → 3 * nrm (bxS_c y) ≤ F.L ^ F.N a) :
    F.GG a t f (F.O3 a) ≤ 10 ^ 32 * C * β * (k + 1) * ((1 + F.zs a * F.S a t) / (1 + F.nr a x ^ 2)) := by
  have a0 := H.O.a0
  have C0 := H.C0
  have z0 := H.O.z0
  have β0 : 0 ≤ β := le_trans (by positivity) hβ
  have S0 := H.S_nn B
  have g2 := H.near2 B b0 R1 h2 hβ hf hs
  have hq : ∀ z, sma_ch F a C f z ≤ 12002 * C * β * sma_cq a x z := fun z => by
    have q0 := sma_cq_pos (a := a) x z
    by_cases h : 4 ≤ a * sma_cd x z
    · refine (H.far b0 R1 h2 hβ hf hs h).trans ?_
      have : 0 ≤ C * β * sma_cq a x z := by positivity
      linarith
    · refine ((H.ball b0 R1 hβ hf hs).2.1 z).trans ?_
      have p0 : 0 ≤ a * sma_cd x z := by positivity
      have q1 : 1 / 17 ≤ sma_cq a x z := one_div_le_one_div_of_le (by positivity) (by nlinarith [not_le.1 h])
      have r1 : 1 ≤ (a * R) ^ 2 := one_le_pow₀ h1
      calc _ ≤ 706 * C * β := div_le_self (by positivity) r1
        _ = 12002 * C * β * (1 / 17) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left q1 (by positivity)
  have sm := H.sumOq x
  set X := 1 + F.nr a x ^ 2 with hX
  have X1 : 1 ≤ X := by rw [hX]; nlinarith [sq_nonneg (F.nr a x)]
  have X0 : 0 < X := by linarith
  have p1 : 4 * (a ^ 4 * ∑ y, sma_ch F a C f y * |F.O3 a y|) ≤ 10 ^ 11 * (C * β * ((k + 1) / X)) := by
    calc _ ≤ 4 * (a ^ 4 * ∑ y, 24004 * C * β * (F.Om a y ^ 2 * sma_cq a x y)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)) (by norm_num)
          have o0 := smb_Om_pos y
          have o2 : F.Om a y ≤ 2 := by
            rw [smb_Om_eq]; exact div_le_self (by norm_num) (by nlinarith [sq_nonneg (F.nr a y)])
          have e : |F.O3 a y| = F.Om a y ^ 3 := abs_of_nonneg (pow_nonneg o0.le 3)
          have q0 := sma_cq_pos (a := a) x y
          rw [e]
          calc _ ≤ 12002 * C * β * sma_cq a x y * (2 * F.Om a y ^ 2) := mul_le_mul (hq y) (by
                calc F.Om a y ^ 3 = F.Om a y * F.Om a y ^ 2 := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_right o2 (sq_nonneg _)) (by positivity) (by positivity)
            _ = _ := by ring
      _ = 96016 * C * β * (a ^ 4 * ∑ y, F.Om a y ^ 2 * sma_cq a x y) := by rw [← mul_sum]; ring
      _ ≤ 96016 * C * β * (331776 * (k + 1) / X) := by gcongr
      _ = 96016 * 331776 * (C * β * ((k + 1) / X)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have in1 : ((k : ℝ) + 1) / X + 1 / (a * R) ^ 2 / X ^ 2 ≤ 2 * ((k + 1) / X) := by
    have r1 : 1 ≤ (a * R) ^ 2 := one_le_pow₀ h1
    have i1 : 1 / (a * R) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact r1
    have i2 : 1 / (a * R) ^ 2 / X ^ 2 ≤ (k + 1) / X := by
      calc _ ≤ 1 / X ^ 2 := div_le_div_of_nonneg_right i1 (by positivity)
        _ ≤ 1 / X := one_div_le_one_div_of_le X0 (le_self_pow₀ X1 (by norm_num))
        _ ≤ _ := div_le_div_of_nonneg_right (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) X0.le
    linarith
  have p2 : √(F.GG a t (fun z => 12 * F.zs a * F.Om a z ^ 2 * sma_ch F a C f z) (fun z => 12 * F.zs a * F.Om a z ^ 2 * sma_ch F a C f z)) * √(F.GG a t (F.O3 a) (F.O3 a))
      ≤ 4 * 10 ^ 30 * (F.S a t * (C * β * F.zs a * ((k + 1) / X))) := by
    refine sma_csq (sma_cGG_nn B H.O _ _) (by positivity) ?_
    calc _ ≤ 10 ^ 60 * F.S a t * (C * β * F.zs a * (2 * ((k + 1) / X))) ^ 2 * (4 * F.S a t) := by
          refine mul_le_mul (g2.trans ?_) (H.O33 B) (sma_cGG_nn B H.O _ _) (by positivity)
          gcongr
      _ = _ := by ring
  refine (sma_cfs B H.O H.ht C0 H.ir hn fun z => le_rfl).trans ((add_le_add p1 p2).trans ?_)
  have u1 : 0 ≤ C * β * ((k + 1) / X) := by positivity
  have u2 : 0 ≤ F.S a t * (C * β * F.zs a * ((k + 1) / X)) := by positivity
  calc _ ≤ 10 ^ 32 * (C * β * ((k + 1) / X)) + 10 ^ 32 * (F.S a t * (C * β * F.zs a * ((k + 1) / X))) :=
        add_le_add (mul_le_mul_of_nonneg_right (by norm_num) u1) (mul_le_mul_of_nonneg_right (by norm_num) u2)
    _ = _ := by ring
end sma_cAt
end Rg
