import FixedCoupling.RgSmaC5
/-!
# P3, part 6: the estimates at one spacing, for weights in a ball of radius `ρ = a R`

`ℓ = k+1`. `|f| ≤ b` in the ball of radius `R` around `x`, `b ρ⁴ ≤ β`. `sma_cball`: potential. `near`: the ball with `ρ ≤ 2`, decay in `|x|`. `shell`: ball around `0`, all radii.
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)
variable {F : sm_Fam} {a t : ℝ}

namespace sma_cAt
variable {C : ℝ} {M k : ℕ} (H : sma_cAt F a t C M k) {f : F.Site a → ℝ} {b β : ℝ} {x : F.Site a} {R : ℕ}
include H

/-- The potential of a weight in a ball, in macroscopic units. -/
lemma ball (b0 : 0 ≤ b) (R1 : 1 ≤ R) (hβ : b * (a * R) ^ 4 ≤ β) (hf : ∀ y, |f y| ≤ b) (hs : ∀ y, f y ≠ 0 → sma_cd x y ≤ R) :
    (a ^ 4 * ∑ y, |f y| ≤ 81 * β) ∧ (∀ z, sma_ch F a C f z ≤ 706 * C * β / (a * R) ^ 2) ∧ ∀ z, 2 * R ≤ sma_cd x z → sma_ch F a C f z ≤ 324 * C * β / (a * sma_cd x z) ^ 2 := by
  have a0 := H.O.a0
  have C0 := H.C0
  have R0 : (1 : ℝ) ≤ R := by exact_mod_cast R1
  obtain ⟨p1, p2, p3⟩ := sma_cpot (n := F.L ^ F.N a) b0 R1 hf hs
  have e : ∀ z, sma_ch F a C f z = a ^ 2 * C * ∑ y, |f y| * (1 / (mx (bxS_c (y - z)) : ℝ) ^ 2) := fun z => by
    unfold sma_ch
    rw [mul_assoc, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  refine ⟨?_, fun z => ?_, fun z hz => ?_⟩
  · calc _ ≤ a ^ 4 * (b * (81 * R ^ 4)) := mul_le_mul_of_nonneg_left p1 (by positivity)
      _ = 81 * (b * (a * R) ^ 4) := by ring
      _ ≤ _ := by linarith
  · rw [e, le_div_iff₀ (by positivity)]
    calc _ ≤ a ^ 2 * C * (b * (706 * (R : ℝ) ^ 2)) * (a * R) ^ 2 := by gcongr; exact p2 z
      _ = 706 * C * (b * (a * R) ^ 4) := by ring
      _ ≤ _ := by gcongr
  · have d0 : (0 : ℝ) < sma_cd x z := by exact_mod_cast (by omega : 0 < sma_cd x z)
    rw [e, le_div_iff₀ (by positivity)]
    calc _ ≤ a ^ 2 * C * (b * (324 * R ^ 4 / (sma_cd x z : ℝ) ^ 2)) * (a * sma_cd x z) ^ 2 := by gcongr; exact p3 z hz
      _ = 324 * C * (b * (a * R) ^ 4) := by field_simp
      _ ≤ _ := by gcongr

/-- `∬ f h`. -/
lemma first (b0 : 0 ≤ b) (R1 : 1 ≤ R) (hβ : b * (a * R) ^ 4 ≤ β) (hf : ∀ y, |f y| ≤ b) (hs : ∀ y, f y ≠ 0 → sma_cd x y ≤ R) :
    8 * (a ^ 4 * ∑ y, sma_ch F a C f y * |f y|) ≤ 457488 * C * β ^ 2 / (a * R) ^ 2 := by
  obtain ⟨p1, p2, -⟩ := H.ball b0 R1 hβ hf hs
  have a0 := H.O.a0
  have C0 := H.C0
  have β0 : 0 ≤ β := le_trans (by positivity) hβ
  calc _ ≤ 8 * (a ^ 4 * ∑ y, 706 * C * β / (a * R) ^ 2 * |f y|) := by gcongr with y; exact p2 y
    _ = 8 * (706 * C * β / (a * R) ^ 2) * (a ^ 4 * ∑ y, |f y|) := by rw [← mul_sum]; ring
    _ ≤ 8 * (706 * C * β / (a * R) ^ 2) * (81 * β) := mul_le_mul_of_nonneg_left p1 (by positivity)
    _ = _ := by ring

/-- Away from the ball. -/
lemma far (b0 : 0 ≤ b) (R1 : 1 ≤ R) (h2 : a * R ≤ 2) (hβ : b * (a * R) ^ 4 ≤ β) (hf : ∀ y, |f y| ≤ b) (hs : ∀ y, f y ≠ 0 → sma_cd x y ≤ R) {z : F.Site a} (hz : 4 ≤ a * sma_cd x z) :
    sma_ch F a C f z ≤ 345 * C * β * sma_cq a x z := by
  have a0 := H.O.a0
  have C0 := H.C0
  have β0 : 0 ≤ β := le_trans (by positivity) hβ
  have h : 2 * R ≤ sma_cd x z := by
    have : a * (2 * R : ℝ) ≤ a * sma_cd x z := by linarith
    exact_mod_cast le_of_mul_le_mul_left this a0
  refine ((H.ball b0 R1 hβ hf hs).2.2 z h).trans ?_
  unfold sma_cq
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 324 * (1 + (a * sma_cd x z) ^ 2) ≤ 345 * (a * sma_cd x z) ^ 2 := by nlinarith
  calc _ = C * β * (324 * (1 + (a * sma_cd x z) ^ 2)) := by ring
    _ ≤ C * β * (345 * (a * sma_cd x z) ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- **The second term of the first-step inequality, ball of radius `ρ ≤ 2`.** -/
theorem near2 (B : sm_Base F) (b0 : 0 ≤ b) (R1 : 1 ≤ R) (h2 : a * R ≤ 2) (hβ : b * (a * R) ^ 4 ≤ β) (hf : ∀ y, |f y| ≤ b) (hs : ∀ y, f y ≠ 0 → sma_cd x y ≤ R) :
    F.GG a t (fun z => 12 * F.zs a * F.Om a z ^ 2 * sma_ch F a C f z) (fun z => 12 * F.zs a * F.Om a z ^ 2 * sma_ch F a C f z)
      ≤ 10 ^ 60 * F.S a t * (C * β * F.zs a * ((k + 1) / (1 + F.nr a x ^ 2) + 1 / (a * R) ^ 2 / (1 + F.nr a x ^ 2) ^ 2)) ^ 2 := by
  have a0 := H.O.a0
  have C0 := H.C0
  have z0 := H.O.z0
  have β0 : 0 ≤ β := le_trans (by positivity) hβ
  have S0 := H.S_nn B
  have R0 : (1 : ℝ) ≤ R := by exact_mod_cast R1
  obtain ⟨r, r4, r8⟩ := H.rad
  set c₁ := 12 * F.zs a * (345 * C * β) with hc1
  set b₂ := 12 * F.zs a * (706 * C * β / (a * R) ^ 2) * (2049 ^ 2 * F.Om a x ^ 2) with hb2
  have c10 : 0 ≤ c₁ := by positivity
  have b20 : 0 ≤ b₂ := by positivity
  have s0 : ∀ z, 0 ≤ c₁ * (F.Om a z ^ 2 * sma_cq a x z) := fun z => mul_nonneg c10 (mul_nonneg (sq_nonneg _) (sma_cq_pos _ _).le)
  have key := H.slow B (g := fun z => 12 * F.zs a * F.Om a z ^ 2 * sma_ch F a C f z) (s := fun z => c₁ * (F.Om a z ^ 2 * sma_cq a x z)) (κ := 2049 ^ 2 * 129) (b := b₂) (by norm_num) b20 s0 x r4 r8
    (fun y z h => by
      have := mul_le_mul_of_nonneg_left (H.Oqslow x r8 h) c10
      calc _ ≤ _ := this
        _ = _ := by ring)
    (fun y => by
      have h0 := sma_ch_nn C0 f y
      rw [abs_of_nonneg (by positivity)]
      by_cases h : sma_cd x y ≤ r
      · rw [ite_eq_left h]
        refine le_trans ?_ (le_add_of_nonneg_left (s0 y))
        have o := H.Oslow r8 h
        have p := (H.ball b0 R1 hβ hf hs).2.1 y
        calc _ = 12 * F.zs a * sma_ch F a C f y * F.Om a y ^ 2 := by ring
          _ ≤ 12 * F.zs a * (706 * C * β / (a * R) ^ 2) * (2049 ^ 2 * F.Om a x ^ 2) := by gcongr
      · rw [ite_eq_right h, add_zero]
        have hz : 4 ≤ a * sma_cd x y := by
          have : (r : ℝ) ≤ sma_cd x y := by exact_mod_cast (not_le.1 h).le
          exact r4.trans (mul_le_mul_of_nonneg_left this a0.le)
        have p := H.far b0 R1 h2 hβ hf hs hz
        calc _ = 12 * F.zs a * F.Om a y ^ 2 * sma_ch F a C f y := rfl
          _ ≤ 12 * F.zs a * F.Om a y ^ 2 * (345 * C * β * sma_cq a x y) := mul_le_mul_of_nonneg_left p (by positivity)
          _ = _ := by rw [hc1]; ring)
  have sm := H.sumOq x
  set X := 1 + F.nr a x ^ 2 with hX
  have X0 : 0 < X := by positivity
  have in1 : 2049 ^ 2 * 129 * (a ^ 4 * ∑ z, c₁ * (F.Om a z ^ 2 * sma_cq a x z)) + b₂ ≤ 10 ^ 18 * (C * β * F.zs a * ((k + 1) / X + 1 / (a * R) ^ 2 / X ^ 2)) := by
    have e1 : a ^ 4 * ∑ z, c₁ * (F.Om a z ^ 2 * sma_cq a x z) = c₁ * (a ^ 4 * ∑ z, F.Om a z ^ 2 * sma_cq a x z) := by rw [← mul_sum]; ring
    have e2 : b₂ = 12 * 706 * 2049 ^ 2 * 4 * (C * β * F.zs a * (1 / (a * R) ^ 2 / X ^ 2)) := by rw [hb2, smb_Om_eq]; field_simp; ring
    rw [e1, e2]
    have q1 : 0 ≤ C * β * F.zs a * ((k + 1) / X) := by positivity
    have q2 : 0 ≤ C * β * F.zs a * (1 / (a * R) ^ 2 / X ^ 2) := by positivity
    calc _ ≤ 2049 ^ 2 * 129 * (c₁ * (331776 * (k + 1) / X)) + 12 * 706 * 2049 ^ 2 * 4 * (C * β * F.zs a * (1 / (a * R) ^ 2 / X ^ 2)) := by gcongr
      _ = 2049 ^ 2 * 129 * 12 * 345 * 331776 * (C * β * F.zs a * ((k + 1) / X)) + 12 * 706 * 2049 ^ 2 * 4 * (C * β * F.zs a * (1 / (a * R) ^ 2 / X ^ 2)) := by rw [hc1]; ring
      _ ≤ 10 ^ 18 * (C * β * F.zs a * ((k + 1) / X)) + 10 ^ 18 * (C * β * F.zs a * (1 / (a * R) ^ 2 / X ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_right (by norm_num) q1) (mul_le_mul_of_nonneg_right (by norm_num) q2)
      _ = _ := by ring
  have in0 : 0 ≤ 2049 ^ 2 * 129 * (a ^ 4 * ∑ z, c₁ * (F.Om a z ^ 2 * sma_cq a x z)) + b₂ :=
    add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (sum_nonneg fun z _ => s0 z))) b20
  refine key.trans ?_
  calc _ ≤ 1024 * (2049 / 2) ^ 6 * F.S a t * (10 ^ 18 * (C * β * F.zs a * ((k + 1) / X + 1 / (a * R) ^ 2 / X ^ 2))) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ in0 in1 2) (by positivity)
    _ = 1024 * (2049 / 2) ^ 6 * 10 ^ 36 * (F.S a t * (C * β * F.zs a * ((k + 1) / X + 1 / (a * R) ^ 2 / X ^ 2)) ^ 2) := by ring
    _ ≤ 10 ^ 60 * (F.S a t * (C * β * F.zs a * ((k + 1) / X + 1 / (a * R) ^ 2 / X ^ 2)) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- **All radii, without decay**: `∬ f G f ≲ ρ⁻² + S (z_* ℓ ρ⁻²)²`. -/
theorem shell (B : sm_Base F) (b0 : 0 ≤ b) (R1 : 1 ≤ R) (hβ : b * (a * R) ^ 4 ≤ β) (hf : ∀ y, |f y| ≤ b) (hs : ∀ y, f y ≠ 0 → sma_cd x y ≤ R)
    (hn : ∀ y, f y ≠ 0 → 3 * nrm (bxS_c y) ≤ F.L ^ F.N a) :
    F.GG a t f f ≤ 457488 * C * β ^ 2 / (a * R) ^ 2 + 10 ^ 60 * F.S a t * (C * β * F.zs a * ((k + 1) / (a * R) ^ 2)) ^ 2 := by
  have a0 := H.O.a0
  have C0 := H.C0
  have z0 := H.O.z0
  have β0 : 0 ≤ β := le_trans (by positivity) hβ
  have S0 := H.S_nn B
  have R0 : (1 : ℝ) ≤ R := by exact_mod_cast R1
  refine (sma_cfs2 B H.O H.ht C0 H.ir hn fun z => le_rfl).trans (add_le_add (H.first b0 R1 hβ hf hs) ?_)
  obtain ⟨r, r4, r8⟩ := H.rad
  set c₁ := 12 * F.zs a * (706 * C * β / (a * R) ^ 2) with hc1
  have c10 : 0 ≤ c₁ := by positivity
  have key := H.slow B (g := fun z => 12 * F.zs a * F.Om a z ^ 2 * sma_ch F a C f z) (s := fun z => c₁ * F.Om a z ^ 2) (κ := 2049 ^ 2) (b := 0) (by norm_num) le_rfl
    (fun z => by positivity) x r4 r8
    (fun y z h => by
      have := mul_le_mul_of_nonneg_left (H.Oslow r8 h) c10
      calc _ ≤ _ := this
        _ = _ := by ring)
    (fun y => by
      have h0 := sma_ch_nn C0 f y
      rw [abs_of_nonneg (by positivity), ite_self, add_zero]
      have p := (H.ball b0 R1 hβ hf hs).2.1 y
      calc _ = 12 * F.zs a * sma_ch F a C f y * F.Om a y ^ 2 := by ring
        _ ≤ _ := by rw [hc1]; gcongr)
  refine key.trans ?_
  have in1 : 2049 ^ 2 * (a ^ 4 * ∑ z, c₁ * F.Om a z ^ 2) + 0 ≤ 10 ^ 15 * (C * β * F.zs a * ((k + 1) / (a * R) ^ 2)) := by
    have e1 : a ^ 4 * ∑ z, c₁ * F.Om a z ^ 2 = c₁ * (a ^ 4 * ∑ z, F.Om a z ^ 2) := by rw [← mul_sum]; ring
    have sm := H.sumO
    rw [e1, add_zero]
    calc _ ≤ 2049 ^ 2 * (c₁ * (5184 * (k + 1))) := by gcongr
      _ = 2049 ^ 2 * 12 * 706 * 5184 * (C * β * F.zs a * ((k + 1) / (a * R) ^ 2)) := by rw [hc1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  calc _ ≤ 1024 * (2049 / 2) ^ 6 * F.S a t * (10 ^ 15 * (C * β * F.zs a * ((k + 1) / (a * R) ^ 2))) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) in1 2) (by positivity)
    _ = 1024 * (2049 / 2) ^ 6 * 10 ^ 30 * (F.S a t * (C * β * F.zs a * ((k + 1) / (a * R) ^ 2)) ^ 2) := by ring
    _ ≤ 10 ^ 60 * (F.S a t * (C * β * F.zs a * ((k + 1) / (a * R) ^ 2)) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring
end sma_cAt
end Rg
