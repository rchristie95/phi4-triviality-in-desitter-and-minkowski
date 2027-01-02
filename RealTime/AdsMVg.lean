import RealTime.AdsMVf
import RealTime.HeavyFam
/-!
# A bounded potential, a function of the distance from a plane: the lump of a profile, and the family of tori
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.AdsM.V
open Rg RealTime.Mass
open RealTime.Mass.N (form_le cen_ar cen_ar2 kh kh_sum kh_TT Th_ev)
open MeasureTheory ProbabilityTheory Filter Topology Finset FlatTriviality
open scoped ENNReal NNReal Matrix
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {Pv : Prof} {a t : ℝ} {k k' : ℕ}
open scoped Nat

/-- The point of the sphere is a smooth function of the chart. -/
lemma stereo_smooth : ContDiff ℝ (⊤ : ℕ∞) fun y : Fin 4 → ℝ => ((stereo y : S4) : R5) := by
  have c : ContDiff ℝ (⊤ : ℕ∞) fun y : Fin 4 → ℝ => conf y := by
    unfold conf
    refine contDiff_const.div (by fun_prop) fun y => ?_
    have : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    positivity
  rw [contDiff_piLp]
  intro i
  have d : ∀ j : Fin 4, ContDiff ℝ (⊤ : ℕ∞) fun y : Fin 4 → ℝ => conf y * y j := fun j => c.mul (by fun_prop)
  fin_cases i
  · exact c.sub contDiff_const
  · exact d 0
  · exact d 1
  · exact d 2
  · exact d 3

lemma sm_lip (a0 : 0 < a) (x y : F.Site a) (i : Fin 4) : a * |(((y - x) i).valMinAbs : ℝ)| ≤ a * cov_len (y - x) := by
  refine mul_le_mul_of_nonneg_left ?_ a0.le
  unfold cov_len
  have := single_le_sum (f := fun i => ((y - x) i).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h : (((y - x) i).valMinAbs.natAbs : ℝ) ≤ ((∑ i, ((y - x) i).valMinAbs.natAbs : ℕ) : ℝ) := by exact_mod_cast this
  rwa [Nat.cast_natAbs, Int.cast_abs] at h

/-- **The profile on the torus is Lipschitz**, also where the torus closes, since `q` is even. -/
theorem Wq_lip (Pv : Prof) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (F : sm_Fam) (a : ℝ), 0 < a → ∀ x y : F.Site a, |Wq F Pv a y - Wq F Pv a x| ≤ K * (a * cov_len (y - x)) := by
  obtain ⟨C, C0, hC⟩ := Pv.lip
  refine ⟨C + 1, by linarith, fun F a a0 x y => ?_⟩
  have qa : ∀ s, Pv.q s = Pv.q |s| := fun s => by rcases abs_choice s with h | h <;> rw [h]; rw [Pv.even]
  have tr : ∀ x y : F.Site a, |((y 3).valMinAbs : ℝ)| ≤ |((x 3).valMinAbs : ℝ)| + |(((y - x) 3).valMinAbs : ℝ)| := fun x y => by
    have h1 := ZMod.natAbs_valMinAbs_add_le (x 3) ((y - x) 3)
    have e : x 3 + (y - x) 3 = y 3 := by simp
    rw [e] at h1
    have h2 := h1.trans (Int.natAbs_add_le _ _)
    have h3 : (((y 3).valMinAbs.natAbs : ℕ) : ℝ) ≤ (((x 3).valMinAbs.natAbs + ((y - x) 3).valMinAbs.natAbs : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast [Nat.cast_natAbs] at h3
    exact h3
  have neg : |(((x - y) 3).valMinAbs : ℝ)| = |(((y - x) 3).valMinAbs : ℝ)| := by
    have h : ((x - y) 3).valMinAbs.natAbs = ((y - x) 3).valMinAbs.natAbs := by
      rw [show (x - y) 3 = -((y - x) 3) by simp, ZMod.natAbs_valMinAbs_neg]
    have : ((((x - y) 3).valMinAbs.natAbs : ℕ) : ℝ) = ((((y - x) 3).valMinAbs.natAbs : ℕ) : ℝ) := by rw [h]
    rwa [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at this
  have d0 : 0 ≤ a * (cov_len (y - x) : ℝ) := by positivity
  have l := sm_lip a0 x y 3
  have h : |(|bx_torY a y 3| - |bx_torY a x 3|)| ≤ a * cov_len (y - x) := by
    unfold bx_torY
    rw [abs_mul, abs_mul, abs_of_pos a0, ← mul_sub, abs_mul, abs_of_pos a0]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) a0.le) l
    · have := tr y x; rw [neg] at this; linarith
    · have := tr x y; linarith
  unfold Wq
  rw [qa (bx_torY a y 3), qa (bx_torY a x 3)]
  refine (hC _ _).trans ((mul_le_mul_of_nonneg_left h C0).trans ?_)
  linarith

/-- **The lump**, with a constant majorant. -/
theorem lumpV (F : sm_Fam) (Pv : Prof) {K : ℝ} (K1 : 1 ≤ K) {a t D : ℝ} (a0 : 0 < a) (l1 : 1 ≤ bx_LL a) (r0 : 0 < F.ra a) (r4 : F.ra a ≤ 4) (z0 : 0 < F.zs a) (sP : 0 < F.side a) (D0 : 0 ≤ D) (hC : 4 + D + Pv.Λ * K ≤ F.Ct)
    (hv : ∀ x y : F.Site a, |Wq F Pv a y - Wq F Pv a x| ≤ K * (a * cov_len (y - x))) (hκ1 : bx_LL a ^ 3 / F.side a ^ 2 ≤ 1)
    (hc : F.ra a * |crit_nu (F.m2 a) (F.V a 0) - F.νc| ≤ D * F.zs a * a ^ 2 * (bx_LL a ^ 3 / F.side a ^ 2)) (hs : a * (F.L : ℝ) ^ F.J a ≤ 1) (ht : RngV F Pv a t) :
    fl_Lump (F.par a) a 200 (tlV F Pv a t) (oW F a) := by
  have Λ1 := Pv.Λ1
  have ΛK : Pv.Λ ≤ Pv.Λ * K := le_mul_of_one_le_right (by linarith) K1
  set ρ := bx_LL a ^ F.pw with hρ
  have ρ1 : 1 ≤ ρ := one_le_pow₀ l1
  have eρ : bx_LL a ^ (2 * F.pw) = ρ ^ 2 := by rw [hρ, ← pow_mul, mul_comm]
  have nr0 : ∀ x, 0 ≤ F.nr a x := fun x => Real.sqrt_nonneg _
  have ew : ∀ x, F.w a x = F.zs a * ((ρ ^ 2)⁻¹ * min 1 (max 0 (2 * F.nr a x / ρ - 2))) := fun x => by unfold sm_Fam.w; rw [eρ]; ring
  have et : ∀ x, tlV F Pv a t x = a ^ 2 * (-(F.ra a * t) * Wq F Pv a x + F.ra a * F.w a x) + F.ra a * (F.νc - crit_nu (F.m2 a) (F.V a 0)) := fun x => by
    unfold tlV massV; ring
  have rt : F.ra a * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos r0.le ht.1
  have q : 0 < (ρ ^ 2)⁻¹ := by positivity
  have q1 : (ρ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ρ1)
  have C0 : 0 < F.Ct := by linarith
  have w01 : ∀ x, 0 ≤ F.w a x ∧ F.w a x ≤ F.zs a := fun x => by
    have w1 : 0 ≤ min 1 (max 0 (2 * F.nr a x / ρ - 2)) := le_min zero_le_one (le_max_left _ _)
    have w2 : min 1 (max 0 (2 * F.nr a x / ρ - 2)) ≤ 1 := min_le_left _ _
    rw [ew]
    exact ⟨by positivity, mul_le_of_le_one_right z0.le (mul_le_one₀ q1 w1 w2)⟩
  refine ⟨a0, hs, fun x => ?_, fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · unfold oW; positivity
  · rw [et]
    have W0 := Wq_nn (F := F) Pv (a := a) x
    have W1 := Wq_le1 (F := F) Pv (a := a) x
    obtain ⟨u0, u1⟩ := w01 x
    have rt' : 0 ≤ -(F.ra a * t) := by linarith
    have h2 : -(F.ra a * t) ≤ Pv.Λ * F.zs a := by linarith [ht.2]
    have b1 : |F.ra a * (F.νc - crit_nu (F.m2 a) (F.V a 0))| ≤ D * F.zs a * a ^ 2 * 1 := by
      rw [abs_mul, abs_of_pos r0, abs_sub_comm]; exact hc.trans (by gcongr)
    have b2 : |-(F.ra a * t) * Wq F Pv a x + F.ra a * F.w a x| ≤ Pv.Λ * F.zs a * 1 + 4 * F.zs a := by
      rw [abs_of_nonneg (by positivity)]; gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < a ^ 2)]
    unfold oW
    calc _ ≤ a ^ 2 * (Pv.Λ * F.zs a * 1 + 4 * F.zs a) + D * F.zs a * a ^ 2 * 1 := by gcongr
      _ = (4 + D + Pv.Λ) * (F.zs a * a ^ 2) := by ring
      _ ≤ 6 * F.Ct * (F.zs a * a ^ 2) := by gcongr; linarith
      _ = _ := by ring
  · set d := a * (cov_len (y - x) : ℝ) with hd
    have d0 : 0 ≤ d := by positivity
    have h1 : F.nr a y ≤ F.nr a x + d := sm_nr_tri a0 x y
    have h2 : F.nr a x ≤ F.nr a y + d := by have := sm_nr_tri a0 y x; rwa [← neg_sub y x, cov_len_ok.neg] at this
    have a3 := sm_ψ_lip ρ1 (nr0 x) d0 h1 h2
    have Dd : 1 ≤ (1 + d) ^ 4 := one_le_pow₀ (by linarith)
    have O1 : (2 / (1 + F.nr a x ^ 2)) ^ 2 ≤ 4 := by
      have : 2 / (1 + F.nr a x ^ 2) ≤ 2 := div_le_self (by norm_num) (by nlinarith [sq_nonneg (F.nr a x)])
      calc _ ≤ (2 : ℝ) ^ 2 := by gcongr
        _ = 4 := by norm_num
    have P1 : (ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4 ≤ 1 := by
      have : 0 ≤ min 1 (F.nr a x / ρ) := le_min zero_le_one (div_nonneg (nr0 x) (by linarith))
      exact mul_le_one₀ q1 (by positivity) (pow_le_one₀ this (min_le_left _ _))
    have b2 : |F.w a y - F.w a x| ≤ F.zs a * (32 * d * (1 + d) ^ 4 * 5) := by
      rw [ew, ew, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos z0, abs_of_pos q]
      refine mul_le_mul_of_nonneg_left (a3.trans ?_) z0.le
      gcongr; linarith
    have e : tlV F Pv a t y - tlV F Pv a t x = a ^ 2 * (-(F.ra a * t) * (Wq F Pv a y - Wq F Pv a x) + F.ra a * (F.w a y - F.w a x)) := by
      rw [et, et]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < a ^ 2)]
    unfold oW
    have h2 : -(F.ra a * t) ≤ Pv.Λ * F.zs a := by linarith [ht.2]
    have rt' : 0 ≤ -(F.ra a * t) := by linarith
    calc _ ≤ a ^ 2 * (-(F.ra a * t) * |Wq F Pv a y - Wq F Pv a x| + F.ra a * |F.w a y - F.w a x|) := by
          gcongr
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg rt', abs_of_pos r0]
      _ ≤ a ^ 2 * (Pv.Λ * F.zs a * (K * d * (1 + d) ^ 4) + 4 * (F.zs a * (32 * d * (1 + d) ^ 4 * 5))) := by
          have hv' : |Wq F Pv a y - Wq F Pv a x| ≤ K * d * (1 + d) ^ 4 := (hv x y).trans (le_mul_of_one_le_right (by positivity) Dd)
          gcongr
      _ = d * (1 + d) ^ 4 * ((Pv.Λ * K + 640) * (F.zs a * a ^ 2)) := by ring
      _ ≤ d * (1 + d) ^ 4 * ((200 * (6 * F.Ct)) * (F.zs a * a ^ 2)) := by gcongr; linarith
      _ = _ := by ring
  · have d0 : 0 ≤ a * (cov_len (y - x) : ℝ) := by positivity
    have Dd : 1 ≤ (1 + a * (cov_len (y - x) : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
    have O : 0 ≤ oW F a x := by unfold oW; positivity
    have : oW F a y = oW F a x := rfl
    rw [this]; nlinarith

end RealTime.AdsM.V
