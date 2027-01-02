import RealTime.SoftVf
import RealTime.HeavyFam
/-!
# A potential with a profile: the lump of a profile, and the family of tori
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.Soft.V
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

/-- No wrapping around the torus near the origin. -/
lemma torY_sub (a0 : 0 < a) {R : ℝ} (hs : 4 * R < F.side a) {x y : F.Site a} (hx : F.nr a x ≤ R) (hy : F.nr a y ≤ R) (i : Fin 4) :
    bx_torY a y i - bx_torY a x i = a * ((y - x) i).valMinAbs := by
  have hc : ∀ {z : F.Site a}, F.nr a z ≤ R → |a * (((z i).valMinAbs : ℤ) : ℝ)| ≤ R := fun {z} hz => by
    refine le_trans ?_ hz
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    exact single_le_sum (f := fun i => bx_torY a z i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have h1 := hc hx
  have h2 := hc hy
  rw [abs_le] at h1 h2
  have e : ((y - x) i).valMinAbs = (y i).valMinAbs - (x i).valMinAbs := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨by push_cast; simp, ?_, ?_⟩
    · have h3 : -(F.side a) < 2 * (a * ((y i).valMinAbs - (x i).valMinAbs)) := by linarith
      have h4 : a * (-((F.L ^ F.N a : ℕ) : ℝ)) < a * (((y i).valMinAbs - (x i).valMinAbs) * 2) := by
        refine lt_of_le_of_lt (le_of_eq ?_) (h3.trans_le (le_of_eq (by ring)))
        unfold sm_Fam.side; push_cast; ring
      have h5 := lt_of_mul_lt_mul_left h4 a0.le
      exact_mod_cast h5
    · have h3 : 2 * (a * ((y i).valMinAbs - (x i).valMinAbs)) ≤ F.side a := by linarith
      have h4 : a * (((y i).valMinAbs - (x i).valMinAbs) * 2) ≤ a * (((F.L ^ F.N a : ℕ) : ℝ)) := by
        refine le_trans (le_of_eq (by ring)) (h3.trans (le_of_eq ?_))
        unfold sm_Fam.side; push_cast; ring
      have h5 := le_of_mul_le_mul_left h4 a0
      exact_mod_cast h5
  rw [e]; unfold bx_torY; push_cast; ring

/-- **The profile on the torus is Lipschitz and slowly varying.** -/
theorem Wq_lip (Pv : Prof) : ∃ K R : ℝ, 1 ≤ K ∧ 0 ≤ R ∧ ∀ (F : sm_Fam) (a : ℝ), 0 < a → R < F.side a → ∀ x y : F.Site a,
    |Wq F Pv a y - Wq F Pv a x| ≤ K * (a * cov_len (y - x)) * (1 + a * cov_len (y - x)) ^ 4 * F.Om a x ^ 2 := by
  have sm : ContDiff ℝ (⊤ : ℕ∞) fun y : Fin 4 → ℝ => Pv.f (stereo y) := Pv.smooth.comp stereo_smooth
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport Pv.cpt sm (by simp)
  obtain ⟨R0, hR0⟩ := Pv.cpt.isCompact.isBounded.exists_norm_le
  set R1 := 2 * |R0| + 1 with hR1
  have far : ∀ y : Fin 4 → ℝ, 2 * |R0| < bx_nr y → Pv.f (stereo y) = 0 := fun y hy => by
    by_contra k
    have h1 : ‖y‖ ≤ |R0| := (hR0 y (subset_tsupport _ k)).trans (le_abs_self _)
    have h2 : bx_nr y ≤ 2 * |R0| := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc ∑ i, y i ^ 2 ≤ ∑ _i : Fin 4, |R0| ^ 2 := sum_le_sum fun i _ => by
            rw [← sq_abs (y i)]; exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm y i).trans h1) 2
        _ = _ := by simp; rw [mul_pow, sq_abs]; ring
    linarith
  refine ⟨5 + C + 1, 4 * (R1 + 1), by have := C.2; linarith [C.coe_nonneg], by positivity, fun F a a0 hs x y => ?_⟩
  set d := a * (cov_len (y - x) : ℝ) with hd
  have d0 : 0 ≤ d := by positivity
  have nr0 : ∀ x : F.Site a, 0 ≤ F.nr a x := fun x => Real.sqrt_nonneg _
  have eO : ∀ x : F.Site a, F.Om a x = 2 / (1 + F.nr a x ^ 2) := fun x => by
    unfold sm_Fam.Om sm_Fam.nr bx_nr conf; rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have h1 : F.nr a y ≤ F.nr a x + d := sm_nr_tri a0 x y
  have h2 : F.nr a x ≤ F.nr a y + d := by have := sm_nr_tri a0 y x; rwa [← neg_sub y x, cov_len_ok.neg] at this
  have a1 := sm_om_lip (nr0 x) (nr0 y) d0 h2 h1
  have a2 := sm_om_slow (nr0 x) (nr0 y) d0 h2
  rw [← eO, ← eO] at a1 a2
  have Dd : 1 ≤ (1 + d) ^ 4 := one_le_pow₀ (by linarith)
  have O : 0 ≤ F.Om a x ^ 2 := sq_nonneg _
  have b1 : |F.Om a y ^ 2 - F.Om a x ^ 2| ≤ 5 * d * (1 + d) ^ 4 * F.Om a x ^ 2 := by
    refine a1.trans ?_
    calc _ ≤ d * (1 * F.Om a x ^ 2 + 4 * (1 + d) ^ 4 * F.Om a x ^ 2) := by gcongr; linarith
      _ ≤ d * ((1 + d) ^ 4 * F.Om a x ^ 2 + 4 * (1 + d) ^ 4 * F.Om a x ^ 2) := by gcongr
      _ = _ := by ring
  have b2 : |Pv.f (stereo (bx_torY a y)) - Pv.f (stereo (bx_torY a x))| ≤ (C + 1) * d := by
    have C0 := C.coe_nonneg
    rcases le_or_gt 1 d with k | k
    · have u1 := Pv.nn (stereo (bx_torY a y)); have u2 := Pv.nn (stereo (bx_torY a x))
      have u3 := Pv.le (stereo (bx_torY a y)); have u4 := Pv.le (stereo (bx_torY a x))
      have : |Pv.f (stereo (bx_torY a y)) - Pv.f (stereo (bx_torY a x))| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    by_cases q : 2 * |R0| < F.nr a x ∧ 2 * |R0| < F.nr a y
    · rw [far _ q.1, far _ q.2, sub_zero, abs_zero]; positivity
    have q' : F.nr a x ≤ R1 + 1 ∧ F.nr a y ≤ R1 + 1 := by
      rcases not_and_or.1 q with q | q <;> push Not at q <;> constructor <;> linarith
    have l := hC.dist_le_mul (bx_torY a y) (bx_torY a x)
    rw [Real.dist_eq] at l
    refine l.trans ?_
    have : dist (bx_torY a y) (bx_torY a x) ≤ d := by
      refine (dist_pi_le_iff d0).2 fun i => ?_
      rw [Real.dist_eq, torY_sub a0 hs q'.1 q'.2 i, abs_mul, abs_of_pos a0]
      exact sm_lip a0 x y i
    calc _ ≤ (C : ℝ) * d := by gcongr
      _ ≤ _ := by nlinarith
  have e : Wq F Pv a y - Wq F Pv a x = (F.Om a y ^ 2 - F.Om a x ^ 2) * Pv.f (stereo (bx_torY a y)) + F.Om a x ^ 2 * (Pv.f (stereo (bx_torY a y)) - Pv.f (stereo (bx_torY a x))) := by unfold Wq; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Pv.nn _), abs_of_nonneg O]
  calc _ ≤ 5 * d * (1 + d) ^ 4 * F.Om a x ^ 2 * 1 + F.Om a x ^ 2 * ((C + 1) * d) := by gcongr; exacts [Pv.nn _, Pv.le _]
    _ ≤ 5 * d * (1 + d) ^ 4 * F.Om a x ^ 2 * 1 + F.Om a x ^ 2 * ((C + 1) * d) * (1 + d) ^ 4 := by
      have := C.coe_nonneg
      have := le_mul_of_one_le_right (show 0 ≤ F.Om a x ^ 2 * ((C + 1) * d) by positivity) Dd
      linarith
    _ = _ := by ring


/-- **The lump.** -/
theorem lumpV (F : sm_Fam) (Pv : Prof) {K : ℝ} (K1 : 1 ≤ K) {a t D : ℝ} (a0 : 0 < a) (l1 : 1 ≤ bx_LL a) (r0 : 0 < F.ra a) (r4 : F.ra a ≤ 4) (z0 : 0 < F.zs a) (sP : 0 < F.side a) (D0 : 0 ≤ D) (hC : 4 + D + Pv.Λ * K ≤ F.Ct)
    (hv : ∀ x y : F.Site a, |Wq F Pv a y - Wq F Pv a x| ≤ K * (a * cov_len (y - x)) * (1 + a * cov_len (y - x)) ^ 4 * F.Om a x ^ 2)
    (hc : F.ra a * |crit_nu (F.m2 a) (F.V a 0) - F.νc| ≤ D * F.zs a * a ^ 2 * (bx_LL a ^ 3 / F.side a ^ 2)) (hs : a * (F.L : ℝ) ^ F.J a ≤ 1) (ht : RngV F Pv a t) :
    fl_Lump (F.par a) a 200 (tlV F Pv a t) (F.om a) := by
  have Λ1 := Pv.Λ1
  have ΛK : Pv.Λ ≤ Pv.Λ * K := le_mul_of_one_le_right (by linarith) K1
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
  have et : ∀ x, tlV F Pv a t x = a ^ 2 * (-(F.ra a * t) * Wq F Pv a x + F.ra a * F.w a x) + F.ra a * (F.νc - crit_nu (F.m2 a) (F.V a 0)) := fun x => by
    unfold tlV massV; ring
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
    have W0 := Wq_nn (F := F) Pv (a := a) x
    have W1 := Wq_le (F := F) Pv (a := a) x
    rw [eO] at W1
    have o1 := (mul_le_mul_of_nonneg_right (show -(F.ra a * t) ≤ Pv.Λ * F.zs a by linarith [ht.2]) W0).trans (mul_le_mul_of_nonneg_left W1 (by positivity))
    have o2 : 0 ≤ -(F.ra a * t) * Wq F Pv a x := mul_nonneg (by linarith) W0
    have b1 : |F.ra a * (F.νc - crit_nu (F.m2 a) (F.V a 0))| ≤ D * F.zs a * a ^ 2 * κ := by rw [abs_mul, abs_of_pos r0, abs_sub_comm]; exact hc
    have b2 : |-(F.ra a * t) * Wq F Pv a x + F.ra a * F.w a x| ≤ (F.Ct - D) * F.zs a * ((2 / (1 + F.nr a x ^ 2)) ^ 2 + (ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4) := by
      have v1 := mul_nonneg z0.le O; have v2 := mul_nonneg z0.le (p4 x)
      have v3 := mul_le_mul_of_nonneg_right (show Pv.Λ ≤ F.Ct - D by linarith) v1
      have v4 := mul_le_mul_of_nonneg_right (show 4 ≤ F.Ct - D by linarith) v2
      have v5 : 0 ≤ (F.Ct - D) * (F.zs a * (2 / (1 + F.nr a x ^ 2)) ^ 2) := mul_nonneg (by linarith) v1
      have v6 : 0 ≤ (F.Ct - D) * (F.zs a * ((ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4)) := mul_nonneg (by linarith) v2
      rw [abs_le]; constructor <;> linarith
    unfold sm_Fam.om
    rw [eth]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < a ^ 2)]
    set θ := (2 / (1 + F.nr a x ^ 2)) ^ 2 + (ρ ^ 2)⁻¹ * min 1 (F.nr a x / ρ) ^ 4 with hθ
    have θ0 : 0 ≤ θ := add_nonneg O (p4 x)
    calc _ ≤ a ^ 2 * ((F.Ct - D) * F.zs a * θ) + D * F.zs a * a ^ 2 * κ := by gcongr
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
    have b1 : |Wq F Pv a y - Wq F Pv a x| ≤ K * d * (1 + d) ^ 4 * θ := by
      refine (hv x y).trans ?_
      rw [eO]; gcongr
    have b2 : |F.w a y - F.w a x| ≤ F.zs a * (32 * d * (1 + d) ^ 4 * θ) := by
      rw [ew, ew, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos z0, abs_of_pos q]
      gcongr
    have e : tlV F Pv a t y - tlV F Pv a t x = a ^ 2 * (-(F.ra a * t) * (Wq F Pv a y - Wq F Pv a x) + F.ra a * (F.w a y - F.w a x)) := by
      rw [et, et]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < a ^ 2)]
    unfold sm_Fam.om
    rw [eth]
    calc _ ≤ a ^ 2 * (-(F.ra a * t) * |Wq F Pv a y - Wq F Pv a x| + F.ra a * |F.w a y - F.w a x|) := by
          gcongr
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonpos rt, abs_of_pos r0]
      _ ≤ a ^ 2 * (Pv.Λ * F.zs a * (K * d * (1 + d) ^ 4 * θ) + 4 * (F.zs a * (32 * d * (1 + d) ^ 4 * θ))) := by
          have h2 : -(F.ra a * t) ≤ Pv.Λ * F.zs a := by linarith [ht.2]
          have rt' : 0 ≤ -(F.ra a * t) := by linarith
          generalize -(F.ra a * t) = q1 at h2 rt' ⊢
          gcongr
      _ = d * (1 + d) ^ 4 * ((Pv.Λ * K + 128) * F.zs a * a ^ 2 * θ) := by ring
      _ ≤ d * (1 + d) ^ 4 * (200 * F.Ct * F.zs a * a ^ 2 * (θ + κ)) := by gcongr <;> linarith
      _ = 200 * d * (1 + d) ^ 4 * (F.Ct * F.zs a * a ^ 2 * (θ + κ)) := by ring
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


set_option maxHeartbeats 3000000 in
open RealTime.Heavy Rg.sY_Idx in
/-- **The family.**  The bound `ls` of the bare coupling, the tori and the flow are chosen first; then the lump may have any size. -/
theorem familyV (ha : crit_a) (hc : crit_c) (hl : crit_lim) (hy : crit_asy) :
    ∃ (Nc L : ℕ) (q : st_Prm) (Cp CR Cg Ct ls : ℝ), 0 < ls ∧ ∀ l, 0 < l → l ≤ ls → ∀ νc, Critical (crit_rho l νc) 1 → ∃ r : ℝ, 1 / 2 ≤ r ∧ |r - 1| ≤ 2 * Cg * l ∧
      ∀ pw, 10 ≤ pw → ∃ F : sm_Fam, F.Nc = Nc ∧ F.L = L ∧ F.q = q ∧ F.Cp = Cp ∧ F.CR = CR ∧ F.Cg = Cg ∧ F.Ct = Ct ∧ F.l = l ∧ F.νc = νc ∧ F.r = r ∧ F.pw = pw ∧
        ∀ Pv : Prof, ∃ C₁, sm_Base { F with Ct := C₁ } ∧ BaseV { F with Ct := C₁ } Pv := by
  obtain ⟨L, nL, l₀, κ, ρ₀, Cp, CL, CR, Cc, Mc, hL, -, -, -, -, -, -, -, -, ⟨⟨⟨⟨Ha, Hc⟩, Hl⟩, Hy⟩, Hf⟩⟩ :=
    fl_ex (flA_use (fl_and (fl_and (fl_and (fl_and ha hc) hl) hy) hflowlast)) (P := 8) (Nc := 44) (by norm_num) (by norm_num) one_pos le_rfl 100
  have hL' : (100 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨Cg, l1, Cg0, l10, Ha⟩ := Ha
  obtain ⟨C', l2, C'0, l20, Hc⟩ := Hc Cg Cg0
  obtain ⟨l3, l30, Hl⟩ := Hl Cg Cg0
  obtain ⟨l4, l40, Hy⟩ := Hy Cg Cg0
  obtain ⟨δ, δ0, Hf⟩ := Hf (by norm_num)
  set Ct0 := 2 * (4 + 32 * C') with hCt0
  obtain ⟨Cz, gs, Cz0, gs0, Hf⟩ := Hf (max 1 Cg) 200 (le_max_left _ _) (by norm_num)
  have L1' : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have L0 : (0 : ℝ) < L := by linarith
  refine ⟨44, L, ⟨8, l₀, 1, κ, ρ₀⟩, Cp, CR, Cg, Ct0, min (min (min l1 l2) (min l3 l4)) (min (gs / 2) (min (1 / (8 * Cg)) (1 / 2))), by positivity, ?_⟩
  intro l l0 hls νc cν
  simp only [le_min_iff] at hls
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, h7⟩ := hls
  have h6 : 8 * Cg * l ≤ 1 := by rw [le_div_iff₀ (by positivity)] at h6; linarith
  obtain ⟨zi, νi, hz, Hl⟩ := Hl l l0 h3
  have Hl := Hl 1 L1'
  obtain ⟨nc, cn, -, Hc⟩ := Hc l l0 h2
  have en : nc = νc := by
    have := (sh_crit_unique l0).unique cn cν
    linarith
  subst en
  have hz' := abs_le.1 hz
  refine ⟨1 + zi, by linarith, by rw [add_sub_cancel_left]; linarith, fun pw hpw => ?_⟩
  have m2p : ∀ N : ℕ, 0 ≤ ((L : ℝ) ^ (2 * N))⁻¹ := fun N => by positivity
  have D : ∀ N : ℕ, ∃ (gb : ℕ → ℝ) (V : ℕ → ℝ × ℝ × ℝ) (K : ∀ j, st_Act L N j), 2 ≤ N → crit_Good 44 L N ⟨8, l₀, 1, κ, ρ₀⟩ Cp CR Cg l 1 ((L : ℝ) ^ (2 * N))⁻¹ gb V K := fun N => by
    by_cases hN : 2 ≤ N
    · obtain ⟨gb, V, K, h⟩ := Ha l l0 h1 N hN 1 _ L1' le_rfl (m2p N) le_rfl
      exact ⟨gb, V, K, fun _ => h⟩
    · exact ⟨0, 0, fun _ => 0, fun h => absurd h hN⟩
  choose GB VV KK good using D
  obtain ⟨N, N2, hN⟩ := sm_N (L := L) (by omega) (pw + 3)
  have Good := fun a => good (N a) (N2 a)
  have N1 : ∀ᶠ a in 𝓝[>] 0, bx_LL a ≤ a * (L : ℝ) ^ N a ∧ (N a : ℝ) ≤ 2 * bx_LL a := by
    filter_upwards [hN, sm_LL.eventually_ge_atTop 1] with a h l1
    exact ⟨(le_self_pow₀ l1 (by omega)).trans h.1, h.2.2⟩
  have g01 : ∀ a, GB (N a) 0 ≤ 2 * l := fun a => (Good a).g0 (by have := N2 a; omega) l0 (by linarith)
  have gdec : ∀ a j, j < N a → GB (N a) j ≤ GB (N a) 0 := fun a j hj => by have := ((Good a).near 0 j (by omega)).1; rwa [zero_add] at this
  obtain ⟨J, hJ, hgL⟩ := sm_J (L := L) (by omega) l0 Cg0 (N := N) (gb := fun a => GB (N a)) N1
    (Eventually.of_forall fun a => ⟨fun j hj => ⟨(Good a).pos j hj, (gdec a j hj).trans ((g01 a).trans (by linarith)), ((Good a).asy j hj).2⟩, fun j hj => ((Good a).ratio j hj).1⟩)
    (fun ε ε0 => by
      obtain ⟨T, hT⟩ := Hy ε ε0
      exact ⟨T, Eventually.of_forall fun a => hT l l0 h4 (N a) (N2 a) 1 _ L1' le_rfl (m2p _) le_rfl _ _ _ (Good a)⟩)
  have gpos : ∀ᶠ a in 𝓝[>] 0, 0 < GB (N a) (J a) := hJ.mono fun a h => (Good a).pos _ (by omega)
  have g0 : Tendsto (fun a => GB (N a) (J a)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, gpos⟩
    have := hgL.mul (tendsto_inv_atTop_zero.comp sm_LL)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [sm_LL.eventually_gt_atTop 0] with a h
    simp only [Function.comp]; field_simp
  obtain ⟨mm, hmm⟩ := sm_mm (L := L) (by omega) (N1.mono fun a h => h.1) g0 (hJ.mono fun a h => h.2.2.1)
  refine ⟨{ Nc := 44, L := L, ne := nL, q := ⟨8, l₀, 1, κ, ρ₀⟩, Cp := Cp, CR := CR, Cg := Cg, l := l, νc := nc, r := 1 + zi, Ct := Ct0, pw := pw, N := N, J := J, mm := mm, gb := fun a => GB (N a), V := fun a => VV (N a), K := fun a => KK (N a) },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun Pv => ?_⟩
  obtain ⟨KL, RL, KL1, RL0, hKL⟩ := Wq_lip Pv
  have Λ1 := Pv.Λ1
  set Ct := Ct0 + Pv.Λ * KL with hCt
  refine ⟨Ct, ?_⟩
  have ΛK : 1 ≤ Pv.Λ * KL := one_le_mul_of_one_le_of_one_le Λ1 KL1
  obtain ⟨B, C, B1, C0, Hf⟩ := Hf (6 * Ct) (by linarith)
  have Ctp : 0 < Ct := by linarith
  let F : sm_Fam := { Nc := 44, L := L, ne := nL, q := ⟨8, l₀, 1, κ, ρ₀⟩, Cp := Cp, CR := CR, Cg := Cg, l := l, νc := nc, r := 1 + zi, Ct := Ct, pw := pw, N := N, J := J, mm := mm, gb := fun a => GB (N a), V := fun a => VV (N a), K := fun a => KK (N a) }
  show sm_Base F ∧ BaseV F Pv
  have c00 : 0 < 8 * Real.pi ^ 2 / 9 := by positivity
  have hra : Tendsto F.ra (𝓝[>] 0) (𝓝 (1 + zi)) := by
    rw [Metric.tendsto_nhds]
    intro ε ε0
    obtain ⟨N₀, h⟩ := Hl (ε / 2) (by positivity)
    have : ∀ᶠ a in 𝓝[>] 0, N₀ ≤ N a := by
      filter_upwards [N1, hJ, sm_pos, sm_LL.eventually_ge_atTop 1, sm_inv.eventually_ge_atTop ((L : ℝ) ^ N₀)] with a h1 h2 a0 l1 h3
      rw [← pow_le_pow_iff_right₀ (show 1 < (L : ℝ) by linarith)]
      rw [le_div_iff₀ a0] at h3
      have : a * (L : ℝ) ^ N₀ ≤ a * (L : ℝ) ^ N a := by linarith [h1.1]
      exact le_of_mul_le_mul_left this a0
    filter_upwards [this] with a hN₀
    have := (h (N a) hN₀ 1 _ le_rfl le_rfl (m2p _) le_rfl _ _ _ (Good a)).1
    rw [Real.dist_eq]
    show |1 + (VV (N a) 0).2.1 - (1 + zi)| < ε
    rw [add_sub_add_left_eq_sub]; linarith
  have ra2 : ∀ᶠ a in 𝓝[>] 0, 1 / 2 ≤ F.ra a ∧ F.ra a ≤ 3 / 2 := by
    refine Eventually.of_forall fun a => ?_
    have h := (abs_le.1 ((Good a).z_le 0 (by have := N2 a; omega)).1)
    have g := g01 a
    have : Cg * GB (N a) 0 ≤ Cg * (2 * l) := by gcongr
    show 1 / 2 ≤ 1 + (VV (N a) 0).2.1 ∧ 1 + (VV (N a) 0).2.1 ≤ 3 / 2
    constructor <;> linarith [h.1, h.2]
  have g1l : ∀ a, 0 < GB (N a) 0 ∧ GB (N a) 0 ≤ 1 := fun a => ⟨(Good a).pos 0 (by have := N2 a; omega), (g01 a).trans (by linarith)⟩
  have hg0 : ∀ᶠ a in 𝓝[>] 0, l / 4 ≤ GB (N a) 0 := by
    filter_upwards [ra2] with a h
    have e : GB (N a) 0 = l * (F.ra a) ^ 2 := (Good a).start.1.trans (Good a).start.2
    have q : 1 / 4 ≤ F.ra a ^ 2 := by nlinarith [h.1]
    rw [e]; nlinarith
  have hside : ∀ᶠ a in 𝓝[>] 0, bx_LL a ^ (pw + 3) ≤ F.side a ∧ F.side a ≤ L * bx_LL a ^ (pw + 3) := hN.mono fun a h => ⟨h.1, h.2.1⟩
  have hcr : ∀ a, |crit_nu (F.m2 a) (F.V a 0) - nc| ≤ C' * (N a : ℝ) ^ 3 / (L : ℝ) ^ (2 * N a) := fun a =>
    Hc (N a) (N2 a) 1 _ L1' le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))) le_rfl _ _ _ (Good a)
  have hbg : ∀ a, fl_Bgd (crit_par 44 L (N a) (N a - 2) ⟨8, l₀, 1, κ, ρ₀⟩ Cp 1 (F.m2 a)) CR (max 1 Cg) (F.gb a) (F.Vb a) (F.K a) (F.γ a) := fun a =>
    crit_bgd (Good a) (by have := N2 a; omega) (le_max_right _ _)
  have hok : ∀ a, (crit_par 44 L (N a) (N a - 2) ⟨8, l₀, 1, κ, ρ₀⟩ Cp 1 (F.m2 a)).Ok := fun a =>
    crit_ok (by have := N2 a; omega) (by omega) (by show 80 + 2 * 8 < L; omega) L1' le_rfl (m2p _) le_rfl
  have hm2 : ∀ a, F.m2 a * (L : ℝ) ^ (2 * N a) = 1 := fun a => inv_mul_cancel₀ (by positivity)
  have hG : ∀ a, (4 * F.Vb a (F.J a) 0 four).re = F.G a := fun a => congrArg Prod.fst (ct_crd_V (L := L) (N := N a) (F.V a (F.J a)))
  -- the flow and the last step
  have H : ∀ k M : ℝ, 0 < k → k < 1 / 2 → 1 ≤ M → ∃ (C2 : ℝ) (c2 : ℕ), 0 < C2 ∧ ∀ᶠ a in 𝓝[>] 0,
      (Cz⁻¹ * (F.g a / GB (N a) 0) ^ (1 / 3 : ℝ) ≤ F.p a ∧ F.p a ≤ Cz * (F.g a / GB (N a) 0) ^ (1 / 3 : ℝ)) ∧
      ∀ tt : F.Site a → ℝ, fl_Lump (F.par a) a 200 tt (F.om a) → (∀ x, F.p a * (L : ℝ) ^ (2 * J a) * F.om a x ≤ 6 * Ct * F.g a) →
        sh_Out (F.par a) a C B (6 * Ct) δ (F.g a) (F.G a) (F.p a) (tt) (F.om a) (F.Vb a 0) (F.Vb a (F.J a)) (((F.par a).flow (F.γ a) (fl_V0 (F.Vb a 0) tt) (F.J a))).1 (F.K a (F.J a)) (((F.par a).flow (F.γ a) (fl_V0 (F.Vb a 0) tt) (F.J a))).2 ∧
        sh_LastOut (F.par a) (F.mm k a) a C2 c2 M (F.g a) (F.G a) (F.p a) (tt) (F.om a) (fl_V0 (F.Vb a 0) (tt)) (((F.par a).flow (F.γ a) (fl_V0 (F.Vb a 0) tt) (F.J a))).1 (((F.par a).flow (F.γ a) (fl_V0 (F.Vb a 0) tt) (F.J a))).2 := fun k M k0 k1 M1 => by
    obtain ⟨C2, g1, c2, C20, g10, Hf⟩ := Hf k M k0 k1 M1
    refine ⟨C2, c2, C20, ?_⟩
    have g0' : Tendsto (fun a => GB (N a) (J a)) (𝓝[>] 0) (𝓝 0) := g0.mono_right nhdsWithin_le_nhds
    filter_upwards [sm_pos, sm_LL.eventually_ge_atTop 1, N1, hJ, hmm k k0 k1, g0'.eventually (gt_mem_nhds g10)] with a a0 l1 n1 ⟨j1, j2, j3, j4⟩ ⟨m1, m2, m3, m4⟩ gs
    have R := Hf (N a) (J a) (mm k a) 1 0 (F.m2 a) j1 m1 (hok a) (by rw [hm2]; exact inv_le_one_of_one_le₀ (le_max_left _ _)) (by rw [hm2]; exact le_max_left _ _)
      (F.gb a) (F.Vb a) (F.K a) (F.γ a) ((g01 a).trans (by linarith)) gs.le (hbg a) (by
        have s : 1 ≤ (a * (L : ℝ) ^ N a) ^ 2 := one_le_pow₀ (l1.trans n1.1)
        have gp : 0 < GB (N a) (J a) := (Good a).pos _ (by omega)
        have : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ a ^ 2 * (GB (N a) (J a) * (L : ℝ) ^ (2 * N a)) := by
          calc _ ≤ GB (N a) (J a) * 1 := by rw [mul_one]; exact j3
            _ ≤ GB (N a) (J a) * (a * (L : ℝ) ^ N a) ^ 2 := by gcongr
            _ = _ := by ring
        exact le_of_mul_le_mul_left this (by positivity))
    refine ⟨R.1, fun tt lu sz => ?_⟩
    have Q := R.2 a tt (F.om a) lu sz m2 m3 m4
    have e := hG a
    rw [← e]
    exact Q
  have hzs : ∃ c C, 0 < c ∧ ∀ᶠ a in 𝓝[>] 0, c * bx_LL a ^ (1 / 3 : ℝ) ≤ F.zs a ∧ F.zs a ≤ C * bx_LL a ^ (1 / 3 : ℝ) := by
    obtain ⟨_, _, _, H⟩ := H (1 / 4) 1 (by norm_num) (by norm_num) le_rfl
    refine ⟨Cz⁻¹ * (l / (8 * (8 * Real.pi ^ 2 / 9))) ^ (1 / 3 : ℝ), Cz * (2 / (8 * Real.pi ^ 2 / 9)) ^ (1 / 3 : ℝ), ?_, ?_⟩
    rotate_left
    · filter_upwards [H, gpos, hg0, sm_LL.eventually_gt_atTop 0, hgL.eventually (Icc_mem_nhds (show 8 * Real.pi ^ 2 / 9 / 2 < 8 * Real.pi ^ 2 / 9 by linarith) (show 8 * Real.pi ^ 2 / 9 < 2 * (8 * Real.pi ^ 2 / 9) by linarith))]
        with a h gp g0 l1 hh
      have := sm_zs_bd Cz0 gp (g1l a).1 l1 l0 c00 h.1.1 h.1.2 hh.1 hh.2 g0 (g1l a).2
      exact ⟨this.1, this.2.1⟩
    · positivity
  have zs1 : ∀ᶠ a in 𝓝[>] 0, 1 ≤ F.zs a := by
    obtain ⟨c, _, c0, h⟩ := hzs
    have := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp sm_LL).const_mul_atTop c0
    filter_upwards [h, this.eventually_ge_atTop 1] with a h h'
    exact h'.trans h.1
  have hlump : ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Rng a t → fl_Lump (F.par a) a 200 (F.tl a t) (F.om a) ∧ ∀ x, F.p a * (L : ℝ) ^ (2 * J a) * F.om a x ≤ 6 * Ct * F.g a := by
    filter_upwards [sm_pos, sm_LL.eventually_ge_atTop 1, N1, hJ, ra2, zs1, hside, gpos] with a a0 l1 n1 ⟨j1, j2, j3, j4⟩ r z sd gp t ht
    have LL0 : 0 < bx_LL a := by linarith
    have sd1 : bx_LL a ^ 3 ≤ F.side a := (pow_le_pow_right₀ l1 (by omega)).trans sd.1
    have sP : 0 < F.side a := lt_of_lt_of_le (by positivity) sd1
    have es : F.side a ^ 2 = a ^ 2 * (L : ℝ) ^ (2 * N a) := by show (a * (L : ℝ) ^ N a) ^ 2 = _; ring
    have j3' : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ 1 := j3.trans ((gdec a _ (by omega)).trans (g1l a).2)
    refine ⟨sm_lump F (D := 32 * C') a0 l1 (by linarith) (by linarith) (by linarith) sP (by positivity) (show 4 + 32 * C' ≤ Ct by linarith) ?_ ?_ ht, fun x => ?_⟩
    · have n3 : (N a : ℝ) ^ 3 ≤ (2 * bx_LL a) ^ 3 := by gcongr; exact n1.2
      calc F.ra a * |crit_nu (F.m2 a) (F.V a 0) - nc| ≤ 4 * (C' * (2 * bx_LL a) ^ 3 / (L : ℝ) ^ (2 * N a)) := by
            gcongr
            · linarith
            · exact (hcr a).trans (by gcongr)
        _ = 32 * C' * 1 * a ^ 2 * (bx_LL a ^ 3 / F.side a ^ 2) := by rw [es]; field_simp; ring
        _ ≤ _ := by gcongr
    · have : (a * (L : ℝ) ^ J a) ^ 2 ≤ 1 := by rw [mul_pow, ← pow_mul, mul_comm (J a)]; exact j3'
      exact (sq_le_one_iff₀ (by positivity)).1 this
    · have th := Rg.sm_th_le F l1 (by
        rw [div_le_one (by positivity)]
        have : 1 ≤ F.side a := (one_le_pow₀ l1).trans sd1
        nlinarith) x
      have pz : F.p a * F.zs a = 1 := mul_inv_cancel₀ (fun h => by unfold sm_Fam.zs at z; rw [h, inv_zero] at z; linarith)
      have j3g : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ F.g a := j3
      have gp1 : 0 < F.g a := gp
      have th0 : 0 ≤ F.th a x := by unfold sm_Fam.th; positivity
      have Ct0 : 0 < Ct := by positivity
      calc _ = Ct * (F.p a * F.zs a) * (a ^ 2 * (L : ℝ) ^ (2 * J a)) * F.th a x := by unfold sm_Fam.om; ring
        _ = Ct * (a ^ 2 * (L : ℝ) ^ (2 * J a)) * F.th a x := by rw [pz, mul_one]
        _ ≤ Ct * F.g a * 6 := mul_le_mul (mul_le_mul_of_nonneg_left j3g Ct0.le) th th0 (by positivity)
        _ = _ := by ring
  have hlumpN : ∀ᶠ a in 𝓝[>] 0, ∀ t, RngV F Pv a t → fl_Lump (F.par a) a 200 (tlV F Pv a t) (F.om a) ∧ ∀ x, F.p a * (L : ℝ) ^ (2 * J a) * F.om a x ≤ 6 * Ct * F.g a := by
    filter_upwards [hside.mono fun a h => h.1, sm_LL.eventually_gt_atTop RL, sm_pos, sm_LL.eventually_ge_atTop 1, N1, hJ, ra2, zs1, hside, gpos] with a sd0 rl0 a0 l1 n1 ⟨j1, j2, j3, j4⟩ r z sd gp t ht
    have LL0 : 0 < bx_LL a := by linarith
    have sd1 : bx_LL a ^ 3 ≤ F.side a := (pow_le_pow_right₀ l1 (by omega)).trans sd.1
    have sP : 0 < F.side a := lt_of_lt_of_le (by positivity) sd1
    have es : F.side a ^ 2 = a ^ 2 * (L : ℝ) ^ (2 * N a) := by show (a * (L : ℝ) ^ N a) ^ 2 = _; ring
    have j3' : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ 1 := j3.trans ((gdec a _ (by omega)).trans (g1l a).2)
    have rl : RL < F.side a := rl0.trans_le ((le_self_pow₀ l1 (by omega)).trans sd0)
    refine ⟨lumpV F Pv KL1 (D := 32 * C') a0 l1 (by linarith) (by linarith) (by linarith) sP (by positivity) (show 4 + 32 * C' + Pv.Λ * KL ≤ Ct by linarith) (hKL F a a0 rl) ?_ ?_ ht, fun x => ?_⟩
    · have n3 : (N a : ℝ) ^ 3 ≤ (2 * bx_LL a) ^ 3 := by gcongr; exact n1.2
      calc F.ra a * |crit_nu (F.m2 a) (F.V a 0) - nc| ≤ 4 * (C' * (2 * bx_LL a) ^ 3 / (L : ℝ) ^ (2 * N a)) := by
            gcongr
            · linarith
            · exact (hcr a).trans (by gcongr)
        _ = 32 * C' * 1 * a ^ 2 * (bx_LL a ^ 3 / F.side a ^ 2) := by rw [es]; field_simp; ring
        _ ≤ _ := by gcongr
    · have : (a * (L : ℝ) ^ J a) ^ 2 ≤ 1 := by rw [mul_pow, ← pow_mul, mul_comm (J a)]; exact j3'
      exact (sq_le_one_iff₀ (by positivity)).1 this
    · have th := Rg.sm_th_le F l1 (by
        rw [div_le_one (by positivity)]
        have : 1 ≤ F.side a := (one_le_pow₀ l1).trans sd1
        nlinarith) x
      have pz : F.p a * F.zs a = 1 := mul_inv_cancel₀ (fun h => by unfold sm_Fam.zs at z; rw [h, inv_zero] at z; linarith)
      have j3g : a ^ 2 * (L : ℝ) ^ (2 * J a) ≤ F.g a := j3
      have gp1 : 0 < F.g a := gp
      have th0 : 0 ≤ F.th a x := by unfold sm_Fam.th; positivity
      have Ct0 : 0 < Ct := by positivity
      calc _ = Ct * (F.p a * F.zs a) * (a ^ 2 * (L : ℝ) ^ (2 * J a)) * F.th a x := by unfold sm_Fam.om; ring
        _ = Ct * (a ^ 2 * (L : ℝ) ^ (2 * J a)) * F.th a x := by rw [pz, mul_one]
        _ ≤ Ct * F.g a * 6 := mul_le_mul (mul_le_mul_of_nonneg_left j3g Ct0.le) th th0 (by positivity)
        _ = _ := by ring
  refine ⟨?_, { last := fun k M k0 k1 M1 => ?_ }⟩
  rotate_left
  · obtain ⟨C2, c2, C20, H⟩ := H k M k0 k1 M1
    refine ⟨C2, c2, C20, ?_⟩
    filter_upwards [H, hlumpN] with a h h' t ht
    exact (h.2 _ (h' t ht).1 (h' t ht).2).2
  exact {
    P8 := le_rfl
    Nc := by show 8 * 8 + 24 ≤ 2 * 44; norm_num
    L1 := by show 81 ≤ L; omega
    L2 := by show 80 + 2 * 8 < L; omega
    pw := hpw
    l0 := l0
    l1 := by show l ≤ 1; linarith
    r0 := ⟨by show 1 / 2 ≤ 1 + zi; linarith, by show 1 + zi ≤ 2; linarith⟩
    Ct := by show 0 < Ct; positivity
    crit := cν
    side := hside
    good := Eventually.of_forall Good
    ra := hra
    cr := ⟨C', Eventually.of_forall hcr⟩
    g := hgL
    G := by
      have x0 : Tendsto (fun a => |F.g a * Real.log (F.g a)|) (𝓝[>] 0) (𝓝 0) := by
        have k : Tendsto (fun x : ℝ => |x * Real.log x|) (𝓝 0) (𝓝 0) := by simpa using Real.continuous_mul_log.abs.tendsto 0
        exact k.comp (g0.mono_right nhdsWithin_le_nhds)
      have y := (hgL.mul x0).const_mul Cg
      rw [mul_zero, mul_zero] at y
      have d : Tendsto (fun a => F.G a * bx_LL a - F.g a * bx_LL a) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ y
        filter_upwards [hJ, gpos, sm_LL.eventually_gt_atTop 0] with a h gp l1
        have k := (Good a).g_near (J a) (by omega)
        have gp' : 0 < F.g a := gp
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_pos l1, abs_mul, abs_of_pos gp']
        calc _ ≤ Cg * (F.g a ^ 2 * |Real.log (F.g a)|) * bx_LL a := by gcongr; exact k
          _ = _ := by show _ = Cg * (F.g a * bx_LL a * (F.g a * |Real.log (F.g a)|)); ring
      have := d.add hgL
      rw [zero_add] at this
      refine this.congr fun a => ?_
      show F.G a * bx_LL a - F.g a * bx_LL a + F.g a * bx_LL a = _
      ring
    J := hJ
    mm := hmm
    zs := hzs
    lump := ⟨200, hlump.mono fun a h t ht => (h t ht).1⟩
    out := by
      obtain ⟨_, _, _, H⟩ := H (1 / 4) 1 (by norm_num) (by norm_num) le_rfl
      refine ⟨δ, B, C, 6 * Ct, δ0, ?_⟩
      filter_upwards [H, hlump] with a h h' t ht
      exact (h.2 _ (h' t ht).1 (h' t ht).2).1
    last := fun k M k0 k1 M1 => by
      obtain ⟨C2, c2, C20, H⟩ := H k M k0 k1 M1
      refine ⟨C2, c2, C20, ?_⟩
      filter_upwards [H, hlump] with a h h' t ht
      exact (h.2 _ (h' t ht).1 (h' t ht).2).2 }
end RealTime.Soft.V
