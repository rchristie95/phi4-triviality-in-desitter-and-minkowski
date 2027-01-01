import RealTime.ScaleTheta
import DSTriviality.CritPoint
import DSTriviality.PointLim

/-!
# The decay of the critical two-point function, for every law

`profile`: for every critical law covered by the project (Ising, `φ⁴`) there is `Z ≥ 0` with `J_c Z ≤ 1` and `G_c(x) 4π²|x|² → Z`.
If `Z > 0`, the block averages converge along every sequence of scales.  If `Z = 0`, the sum of `G_c` over two boxes of side `L` is `o(L⁶)`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Scale

open DSTriviality DSTriviality.Flat DSTriviality.Hankel
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm nrm_zero chiB zb_card)
open DSTriviality.Spin (Law gV)
open DSTriviality.GS (LiebLaw)
open FlatTriviality (sq2)

/-- The sup norm tends to infinity. -/
lemma nrm_cof : Tendsto (fun x : Z4 => nrm x) cofinite atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have f : ((zb b : Finset Z4) : Set Z4)ᶜ ∈ (cofinite : Filter Z4) := (zb b).finite_toSet.compl_mem_cofinite
  filter_upwards [f] with x h
  by_contra k
  exact h (mem_coe.2 (mem_zb.2 (by omega)))

lemma sq2_le (x : Z4) : sq2 x ≤ 4 * (nrm x : ℝ) ^ 2 := by
  unfold sq2
  calc ∑ i, (x i : ℝ) ^ 2 ≤ ∑ _i : Fin 4, (nrm x : ℝ) ^ 2 := sum_le_sum fun i _ => by
        rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_nrm x i) 2
    _ = _ := by simp

lemma sq2_nn (x : Z4) : 0 ≤ sq2 x := by unfold sq2; positivity

/-- Sums over two boxes. -/
lemma sg_chi {G : Z4 → ℝ} (G0 : ∀ x, 0 ≤ G x) {L : ℕ} (hL : 1 ≤ L) : sg G L ≤ 81 * (L : ℝ) ^ 4 * chiB G (2 * L) := by
  unfold sg
  have row : ∀ x ∈ zb L, ∑ y ∈ zb L, G (x - y) ≤ chiB G (2 * L) := fun x hx => by
    calc ∑ y ∈ zb L, G (x - y) = ∑ z ∈ (zb L).image fun y => x - y, G z := (Finset.sum_image fun a _ b _ h => by simpa using h).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
          have a := Current.nrm_sub_le x y
          have b : nrm x ≤ L := mem_zb.1 hx
          have c : nrm y ≤ L := mem_zb.1 hy
          exact mem_zb.2 (by omega)) fun _ _ _ => G0 _
  refine (Finset.sum_le_card_nsmul _ _ _ row).trans ?_
  rw [zb_card, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => G0 _)
  have : (1 : ℝ) ≤ L := by exact_mod_cast hL
  push_cast
  calc (2 * L + 1 : ℝ) ^ 4 ≤ (3 * L) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    _ = 81 * L ^ 4 := by ring

variable {ρ : Measure ℝ}

section crit
variable (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ))
include hρ hL fin bd

lemma mono_crit : DSTriviality.Current.Mono4 (GJ ρ (Jc ρ)) := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F⟩ := facts_crit hρ hL fin bd
  exact F.C3

/-- **The profile of the critical two-point function.** -/
theorem profile (hD : DCPLaw ρ) : ∃ Z : ℝ, 0 ≤ Z ∧ Jc ρ * Z ≤ 1 ∧ Tendsto (fun x => GJ ρ (Jc ρ) x * (4 * Real.pi ^ 2 * sq2 x)) cofinite (𝓝 Z) ∧
    (0 < Z → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → ∀ m : ℕ, 1 ≤ m → ∀ k : Z4,
      Tendsto (fun n => BB (GJ ρ (Jc ρ)) (L n / m) k / (L n : ℝ) ^ 6) atTop (𝓝 (Z * (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)))) ∧
    (Z = 0 → Tendsto (fun L : ℕ => sg (GJ ρ (Jc ρ)) L / (L : ℝ) ^ 6) atTop (𝓝 0)) := by
  obtain ⟨U, Tc, c, hU, hT, anti, c0, lo⟩ := crit_theta hρ hL fin bd hD
  have Tp : ∀ j, 0 < Tc j := fun j => (by positivity : 0 < c / (1 + (j : ℝ))).trans_le (lo j)
  obtain ⟨T, T0, JT, hl⟩ := theta_lim hρ hL fin bd hU hT anti fun j => (Tp j).le
  have G0 : ∀ x, 0 ≤ GJ ρ (Jc ρ) x := fun _ => ENNReal.toReal_nonneg
  refine ⟨T, T0, JT, ?_, fun Z0 L hLt m hm k => blocks_T hρ hL fin bd hU hT c0 lo Z0 hl hLt hm k, ?_⟩
  · rcases T0.eq_or_lt with z | z
    · subst z
      have m4 := mono_crit hρ hL fin bd
      set K := 16 * 9 ^ 4 * (Real.pi ^ 2 / 4 * ∫ q, pb q) / (2 * Real.pi) ^ 4 with hK
      set i : Z4 → ℕ := fun x => Nat.log 2 (nrm x) - 4 with hi
      have it : Tendsto i cofinite atTop := by
        have lg : Tendsto (fun n : ℕ => Nat.log 2 n) atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨2 ^ b, fun n hn => Nat.le_log_of_pow_le one_lt_two hn⟩
        exact (tendsto_sub_atTop_nat 4).comp (lg.comp nrm_cof)
      have lim : Tendsto (fun x => 4 * Real.pi ^ 2 * (64 * (K * Tc (i x + 3)))) cofinite (𝓝 0) := by
        have := ((((hl.comp (tendsto_add_atTop_nat 3)).comp it).const_mul K).const_mul 64).const_mul (4 * Real.pi ^ 2)
        rw [mul_zero, mul_zero, mul_zero] at this
        exact this
      refine squeeze_zero' (Eventually.of_forall fun x => mul_nonneg (G0 x) (by have := sq2_nn x; positivity)) ?_ lim
      filter_upwards [nrm_cof.eventually_ge_atTop 16] with x hx
      have l4 : 4 ≤ Nat.log 2 (nrm x) := Nat.le_log_of_pow_le one_lt_two (by omega)
      have e : Nat.log 2 (nrm x) = i x + 4 := by have : i x = Nat.log 2 (nrm x) - 4 := rfl; omega
      have n1 : 16 * 2 ^ i x ≤ nrm x := by
        have := Nat.pow_log_le_self 2 (show nrm x ≠ 0 by omega)
        rw [e, pow_add] at this; omega
      have n2 : nrm x ≤ 32 * 2 ^ i x := by
        have := Nat.lt_pow_succ_log_self one_lt_two (nrm x)
        rw [e, pow_succ, pow_add] at this; omega
      have a := chi_ge m4 (v := x) (r := 4 * 2 ^ i x) (by omega)
      have b := a.trans (chi_Tc hρ hL fin bd hU hT (i x))
      rw [← hK] at b
      push_cast at b
      set q : ℝ := 2 ^ i x with hq
      have q0 : 0 < q := by positivity
      have sx : sq2 x ≤ 4096 * q ^ 2 := (sq2_le x).trans (by
        have : (nrm x : ℝ) ≤ 32 * q := by rw [hq]; exact_mod_cast n2
        nlinarith [Nat.cast_nonneg (α := ℝ) (nrm x)])
      have c1 : 4096 * q ^ 4 * GJ ρ (Jc ρ) x ≤ (2 * (4 * q) + 1) ^ 4 * GJ ρ (Jc ρ) x := by
        refine mul_le_mul_of_nonneg_right ?_ (G0 x)
        calc 4096 * q ^ 4 = (8 * q) ^ 4 := by ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 4
      have e2 : ((2 : ℝ) ^ (i x + 3)) ^ 2 = 64 * q ^ 2 := by rw [pow_add, ← hq]; ring
      rw [e2] at b
      have c2 : q ^ 2 * (GJ ρ (Jc ρ) x * (4096 * q ^ 2)) ≤ q ^ 2 * (64 * (K * Tc (i x + 3))) := by nlinarith
      have c3 := le_of_mul_le_mul_left c2 (by positivity)
      have c4 := (mul_le_mul_of_nonneg_left sx (G0 x)).trans c3
      calc _ = 4 * Real.pi ^ 2 * (GJ ρ (Jc ρ) x * sq2 x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left c4 (by positivity)
    · exact decay_of_blocks (mon_of hρ (fin _)) z fun L hLt m hm k => blocks_T hρ hL fin bd hU hT c0 lo z hl hLt hm k
  · rintro rfl
    set K := 16 * 9 ^ 4 * (Real.pi ^ 2 / 4 * ∫ q, pb q) / (2 * Real.pi) ^ 4 with hK
    have lg : Tendsto (fun L : ℕ => Nat.log 2 L) atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨2 ^ b, fun n hn => Nat.le_log_of_pow_le one_lt_two hn⟩
    have lim : Tendsto (fun L : ℕ => 81 * (64 * (K * Tc (Nat.log 2 L + 3)))) atTop (𝓝 0) := by
      have := ((((hl.comp (tendsto_add_atTop_nat 3)).comp lg).const_mul K).const_mul 64).const_mul 81
      rw [mul_zero, mul_zero, mul_zero] at this
      exact this
    refine squeeze_zero' (Eventually.of_forall fun L => div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => G0 _) (by positivity)) ?_ lim
    filter_upwards [eventually_ge_atTop 1] with L L1
    have L0 : (0 : ℝ) < L := by exact_mod_cast L1
    rw [div_le_iff₀ (by positivity)]
    set i := Nat.log 2 L with hi
    have n1 : 2 ^ i ≤ L := Nat.pow_log_le_self 2 (by omega)
    have n2 : L < 2 ^ i * 2 := by have := Nat.lt_pow_succ_log_self one_lt_two L; rwa [pow_succ] at this
    have a : chiB (GJ ρ (Jc ρ)) (2 * L) ≤ chiB (GJ ρ (Jc ρ)) (4 * 2 ^ i) :=
      sum_le_sum_of_subset_of_nonneg (fun z hz => mem_zb.2 ((mem_zb.1 hz).trans (by omega))) fun _ _ _ => G0 _
    have b := a.trans (chi_Tc hρ hL fin bd hU hT i)
    rw [← hK] at b
    have q1 : (2 : ℝ) ^ i ≤ L := by exact_mod_cast n1
    have e2 : ((2 : ℝ) ^ (i + 3)) ^ 2 = 64 * ((2 : ℝ) ^ i) ^ 2 := by rw [pow_add]; ring
    rw [e2] at b
    have K0 : 0 ≤ K * Tc (i + 3) := by
      have p : 0 < 64 * ((2 : ℝ) ^ i) ^ 2 := by positivity
      have h0 : 0 ≤ chiB (GJ ρ (Jc ρ)) (2 * L) := sum_nonneg fun _ _ => G0 _
      have : 0 ≤ (64 * ((2 : ℝ) ^ i) ^ 2) * (K * Tc (i + 3)) := by linarith
      exact nonneg_of_mul_nonneg_right this p
    have d : chiB (GJ ρ (Jc ρ)) (2 * L) ≤ 64 * (K * Tc (i + 3)) * (L : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q1 2) K0
      nlinarith
    calc _ ≤ 81 * (L : ℝ) ^ 4 * chiB (GJ ρ (Jc ρ)) (2 * L) := sg_chi G0 L1
      _ ≤ 81 * (L : ℝ) ^ 4 * (64 * (K * Tc (i + 3)) * (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left d (by positivity)
      _ = _ := by ring

end crit

end RealTime.Scale
