import FixedCoupling.RgSmGl5
/-!
# Negative `t`, part 0: the lump and the flow for `t ≤ 0` (added bare mass), `-3/2 ≤ τ ≤ 0`

Copy of `Rg.sm_lump` and `Rg.sm_family` for the other sign of `t`.
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open scoped NNReal
set_option linter.unusedVariables false

/-- The negative values of `t`: `-3/2 ≤ τ ≤ 0`. -/
def Rg.sm_Fam.RngN (F : Rg.sm_Fam) (a t : ℝ) : Prop := t ≤ 0 ∧ -(3 * F.zs a) ≤ F.ra a * t

namespace RealTime.Mass.N
open Rg Rg.sY_Idx

/-- The flow with the lump and the last step for the negative `t`. -/
structure sm_BaseN (F : sm_Fam) : Prop where
  lump : ∃ Cω, ∀ᶠ a in 𝓝[>] 0, ∀ t, F.RngN a t → fl_Lump (F.par a) a Cω (F.tl a t) (F.om a)
  last : ∀ k M, 0 < k → k < 1 / 2 → 1 ≤ M → ∃ (C' : ℝ) (c' : ℕ), 0 < C' ∧ ∀ᶠ a in 𝓝[>] 0, ∀ t, F.RngN a t →
    sh_LastOut (F.par a) (F.mm k a) a C' c' M (F.g a) (F.G a) (F.p a) (F.tl a t) (F.om a) (fl_V0 (F.Vb a 0) (F.tl a t)) (F.fl a t).1 (F.fl a t).2

/-- **The lump.** -/
theorem sm_lumpN (F : sm_Fam) {a t D : ℝ} (a0 : 0 < a) (l1 : 1 ≤ bx_LL a) (r0 : 0 < F.ra a) (r4 : F.ra a ≤ 4) (z0 : 0 < F.zs a) (sP : 0 < F.side a) (D0 : 0 ≤ D) (hC : 4 + D ≤ F.Ct)
    (hc : F.ra a * |crit_nu (F.m2 a) (F.V a 0) - F.νc| ≤ D * F.zs a * a ^ 2 * (bx_LL a ^ 3 / F.side a ^ 2)) (hs : a * (F.L : ℝ) ^ F.J a ≤ 1) (ht : F.RngN a t) :
    fl_Lump (F.par a) a 200 (F.tl a t) (F.om a) := by
  set ρ := bx_LL a ^ F.pw with hρ
  have ρ1 : 1 ≤ ρ := one_le_pow₀ l1
  have eρ : bx_LL a ^ (2 * F.pw) = ρ ^ 2 := by rw [hρ, ← pow_mul, mul_comm]
  set κ := bx_LL a ^ 3 / F.side a ^ 2 with hκ
  have κ0 : 0 < κ := by positivity
  have L0 : 0 < bx_LL a := by linarith
  have nr0 : ∀ x, 0 ≤ F.nr a x := fun x => Real.sqrt_nonneg _
  have eO : ∀ x, F.Om a x = 2 / (1 + F.nr a x ^ 2) := fun x => by
    unfold sm_Fam.Om sm_Fam.nr bx_nr conf; rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have eth : ∀ x, F.th a x = (2 / (1 + F.nr a x ^ 2)) ^ 2 + (ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4 + κ := fun x => by unfold sm_Fam.th; rw [eO, eρ]
  have ew : ∀ x, F.w a x = F.zs a * ((ρ ^ 2)⁻¹ * min 1 (max 0 (2 * F.nr a x / ρ - 2))) := fun x => by unfold sm_Fam.w; rw [eρ]; ring
  have p4 : ∀ x, 0 ≤ (ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4 := fun x => by
    have : 0 ≤ min 1 (F.nr a x / ρ) := le_min zero_le_one (div_nonneg (nr0 x) (by linarith))
    positivity
  have th0 : ∀ x, 0 < F.th a x := fun x => by rw [eth]; have := p4 x; positivity
  have C0 : 0 < F.Ct := by linarith
  have et : ∀ x, F.tl a t x = a ^ 2 * (-(F.ra a * t) * (2 / (1 + F.nr a x ^ 2)) ^ 2 + F.ra a * F.w a x) + F.ra a * (F.νc - crit_nu (F.m2 a) (F.V a 0)) := fun x => by
    have : (F.T 0).mass F.νc a t x = F.νc - t * a ^ 2 * F.Om a x ^ 2 * 1 + a ^ 2 * F.w a x := rfl
    unfold sm_Fam.tl; rw [this, eO]; ring
  have rt : F.ra a * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos r0.le ht.1
  have q : 0 < (ρ ^ 2)⁻¹ := by positivity
  have tri := fun x y : F.Site a => sm_nr_tri a0 x y
  refine ⟨a0, hs, fun x => ?_, fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · unfold sm_Fam.om; have := th0 x; positivity
  · rw [et]
    have w1 : 0 ≤ min 1 (max 0 (2 * F.nr a x / ρ - 2)) := le_min zero_le_one (le_max_left _ _)
    have w2 := mul_le_mul_of_nonneg_left (sm_ψ_le ρ1 (nr0 x)) q.le
    have w3 : F.ra a * F.w a x ≤ 4 * F.zs a * ((ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4) := by
      rw [ew]
      calc _ ≤ 4 * (F.zs a * ((ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4)) := by gcongr
        _ = _ := by ring
    have w4 : 0 ≤ F.ra a * F.w a x := by rw [ew]; positivity
    have O : 0 ≤ (2 / (1 + F.nr a x ^ 2)) ^ 2 := by positivity
    have o1 := mul_le_mul_of_nonneg_right ht.2 O
    have o2 := mul_nonpos_of_nonpos_of_nonneg rt O
    have b1 : |F.ra a * (F.νc - crit_nu (F.m2 a) (F.V a 0))| ≤ D * F.zs a * a ^ 2 * κ := by rw [abs_mul, abs_of_pos r0, abs_sub_comm]; exact hc
    have b2 : |-(F.ra a * t) * (2 / (1 + F.nr a x ^ 2)) ^ 2 + F.ra a * F.w a x| ≤ 4 * F.zs a * ((2 / (1 + F.nr a x ^ 2)) ^ 2 + (ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4) := by
      have := mul_nonneg z0.le O; have := mul_nonneg z0.le (p4 x)
      rw [abs_le]; constructor <;> nlinarith
    unfold sm_Fam.om
    rw [eth]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < a ^ 2)]
    set θ := (2 / (1 + F.nr a x ^ 2)) ^ 2 + (ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4 with hθ
    have θ0 : 0 ≤ θ := add_nonneg O (p4 x)
    calc _ ≤ a ^ 2 * (4 * F.zs a * θ) + D * F.zs a * a ^ 2 * κ := by gcongr
      _ ≤ a ^ 2 * (F.Ct * F.zs a * θ) + F.Ct * F.zs a * a ^ 2 * κ := by gcongr <;> linarith
      _ = _ := by ring
  · set d := a * (cov_len (y - x) : ℝ) with hd
    have d0 : 0 ≤ d := by positivity
    have h1 : F.nr a y ≤ F.nr a x + d := tri x y
    have h2 : F.nr a x ≤ F.nr a y + d := by have := tri y x; rwa [← neg_sub y x, cov_len_ok.neg] at this
    have a1 := sm_om_lip (nr0 x) (nr0 y) d0 h2 h1
    have a2 := sm_om_slow (nr0 x) (nr0 y) d0 h2
    have a3 := sm_ψ_lip ρ1 (nr0 x) d0 h1 h2
    have O : 0 ≤ (2 / (1 + F.nr a x ^ 2)) ^ 2 := by positivity
    have Dd : 1 ≤ (1 + d) ^ 4 := one_le_pow₀ (by linarith)
    set θ := (2 / (1 + F.nr a x ^ 2)) ^ 2 + (ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4 with hθ
    have θ1 : (2 / (1 + F.nr a x ^ 2)) ^ 2 ≤ θ := le_add_of_nonneg_right (p4 x)
    have θ0 : 0 ≤ θ := O.trans θ1
    have b1 : |(2 / (1 + F.nr a y ^ 2)) ^ 2 - (2 / (1 + F.nr a x ^ 2)) ^ 2| ≤ 5 * d * (1 + d) ^ 4 * θ := by
      refine a1.trans ?_
      calc _ ≤ d * (1 * (2 / (1 + F.nr a x ^ 2)) ^ 2 + 4 * (1 + d) ^ 4 * (2 / (1 + F.nr a x ^ 2)) ^ 2) := by gcongr; linarith
        _ ≤ d * ((1 + d) ^ 4 * θ + 4 * (1 + d) ^ 4 * θ) := by gcongr
        _ = _ := by ring
    have b2 : |F.w a y - F.w a x| ≤ F.zs a * (32 * d * (1 + d) ^ 4 * θ) := by
      rw [ew, ew, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos z0, abs_of_pos q]
      gcongr
    have e : F.tl a t y - F.tl a t x = a ^ 2 * (-(F.ra a * t) * ((2 / (1 + F.nr a y ^ 2)) ^ 2 - (2 / (1 + F.nr a x ^ 2)) ^ 2) + F.ra a * (F.w a y - F.w a x)) := by
      rw [et, et]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < a ^ 2)]
    unfold sm_Fam.om
    rw [eth]
    calc _ ≤ a ^ 2 * (-(F.ra a * t) * |(2 / (1 + F.nr a y ^ 2)) ^ 2 - (2 / (1 + F.nr a x ^ 2)) ^ 2| + F.ra a * |F.w a y - F.w a x|) := by
          gcongr
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonpos rt, abs_of_pos r0]
      _ ≤ a ^ 2 * (3 * F.zs a * (5 * d * (1 + d) ^ 4 * θ) + 4 * (F.zs a * (32 * d * (1 + d) ^ 4 * θ))) := by
          have h2 : -(F.ra a * t) ≤ 3 * F.zs a := by linarith [ht.2]
          have rt' : 0 ≤ -(F.ra a * t) := by linarith
          generalize -(F.ra a * t) = q1 at h2 rt' ⊢
          gcongr
      _ = 143 / 4 * d * (1 + d) ^ 4 * (4 * F.zs a * a ^ 2 * θ) := by ring
      _ ≤ 200 * d * (1 + d) ^ 4 * (F.Ct * F.zs a * a ^ 2 * (θ + κ)) := by gcongr <;> linarith
  · set d := a * (cov_len (y - x) : ℝ) with hd
    have d0 : 0 ≤ d := by positivity
    have h1 : F.nr a y ≤ F.nr a x + d := tri x y
    have h2 : F.nr a x ≤ F.nr a y + d := by have := tri y x; rwa [← neg_sub y x, cov_len_ok.neg] at this
    have a2 := sm_om_slow (nr0 x) (nr0 y) d0 h2
    have a3 := sm_p4_slow ρ1 (nr0 x) (nr0 y) d0 h1
    have O : 0 ≤ (2 / (1 + F.nr a x ^ 2)) ^ 2 := by positivity
    have Dd : 1 ≤ (1 + d) ^ 4 := one_le_pow₀ (by linarith)
    have k : F.th a y ≤ 200 * (1 + d) ^ 4 * F.th a x := by
      rw [eth, eth]
      have p := p4 x
      have m1 := mul_nonneg (zero_le_one.trans Dd) O
      have m2 := mul_nonneg (zero_le_one.trans Dd) p
      have m3 := mul_le_mul_of_nonneg_right Dd κ0.le
      nlinarith
    unfold sm_Fam.om
    calc _ ≤ F.Ct * F.zs a * a ^ 2 * (200 * (1 + d) ^ 4 * F.th a x) := by gcongr
      _ = _ := by ring

/-- The size of the majorant. -/
lemma sm_th_le (F : sm_Fam) {a : ℝ} (l1 : 1 ≤ bx_LL a) (h : bx_LL a ^ 3 / F.side a ^ 2 ≤ 1) (x : F.Site a) : F.th a x ≤ 6 := by
  unfold sm_Fam.th
  have e : F.Om a x = 2 / (1 + F.nr a x ^ 2) := by unfold sm_Fam.Om sm_Fam.nr bx_nr conf; rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have n0 : 0 ≤ F.nr a x := Real.sqrt_nonneg _
  have o : F.Om a x ≤ 2 := by rw [e, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (F.nr a x)]
  have o0 : 0 ≤ F.Om a x := by rw [e]; positivity
  have m0 : 0 ≤ min 1 (F.nr a x / bx_LL a ^ F.pw) := le_min zero_le_one (by positivity)
  have m1 : min 1 (F.nr a x / bx_LL a ^ F.pw) ^ 4 ≤ 1 := pow_le_one₀ m0 (min_le_left _ _)
  have q : (bx_LL a ^ (2 * F.pw))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ l1)
  have q0 : 0 ≤ (bx_LL a ^ (2 * F.pw))⁻¹ := by positivity
  have := mul_le_mul q m1 (by positivity) zero_le_one
  nlinarith
end RealTime.Mass.N
