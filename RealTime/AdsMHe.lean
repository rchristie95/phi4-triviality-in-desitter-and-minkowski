import RealTime.AdsMHd
/-!
# The equation for the potential

`uG_pde`: `(-Δ + α(α-1)/y₃²) uG α f = f` in the half-space.
-/
open Filter Topology MeasureTheory FlatTriviality
namespace RealTime.AdsM
open RealTime.Soft

lemma pd_cpt {F : E4 → ℝ} (kF : HasCompactSupport F) (i : Fin 4) : HasCompactSupport (pd i F) := kF.fderiv_apply ℝ (Pi.single i 1)

/-- Integration by parts. -/
lemma pd_parts {F G : E4 → ℝ} (sF : ContDiff ℝ (⊤ : ℕ∞) F) (kF : HasCompactSupport F) (sG : ContDiff ℝ (⊤ : ℕ∞) G) (i : Fin 4) : ∫ x, F x * pd i G x = -∫ x, pd i F x * G x := by
  have cF := (pd_smooth sF i).continuous
  have cG := (pd_smooth sG i).continuous
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := (Pi.single i 1 : E4)) ((cF.mul sG.continuous).integrable_of_hasCompactSupport (pd_cpt kF i).mul_right) ((sF.continuous.mul cG).integrable_of_hasCompactSupport kF.mul_right)
    ((sF.continuous.mul sG.continuous).integrable_of_hasCompactSupport kF.mul_right) (fun x _ => sm_diff sF x) fun x _ => sm_diff sG x

/-- Green's identity. -/
lemma lap_parts {F G : E4 → ℝ} (sF : ContDiff ℝ (⊤ : ℕ∞) F) (kF : HasCompactSupport F) (sG : ContDiff ℝ (⊤ : ℕ∞) G) : ∫ x, F x * lap G x = ∫ x, lap F x * G x := by
  have e1 : ∀ i, ∫ x, F x * pd i (pd i G) x = ∫ x, pd i (pd i F) x * G x := fun i => by
    rw [pd_parts sF kF (pd_smooth sG i) i, pd_parts (pd_smooth sF i) (pd_cpt kF i) sG i, neg_neg]
  simp only [lap_pd sF, lap_pd sG, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => ?_, integral_finsetSum _ fun i _ => ?_]
  · exact Finset.sum_congr rfl fun i _ => e1 i
  · exact ((pd_smooth (pd_smooth sF i) i).continuous.mul sG.continuous).integrable_of_hasCompactSupport (pd_cpt (pd_cpt kF i) i).mul_right
  · exact (sF.continuous.mul (pd_smooth (pd_smooth sG i) i).continuous).integrable_of_hasCompactSupport kF.mul_right

/-- A function that is smooth in the half-space, times a cutoff. -/
lemma cut_smooth {χ u : E4 → ℝ} (sχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ {y | 0 < y 3}) (su : ∀ y : E4, 0 < y 3 → ContDiffAt ℝ (⊤ : ℕ∞) u y) : ContDiff ℝ (⊤ : ℕ∞) fun y => χ y * u y := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases h : 0 < y 3
  · exact sχ.contDiffAt.mul (su y h)
  · have : (fun y : E4 => χ y * u y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun k => h (hχ k)] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- **The equation.** -/
theorem uG_pde {α : ℝ} (α1 : 1 ≤ α) {f : E4 → ℝ} (sf : ContDiff ℝ (⊤ : ℕ∞) f) (hf : Inside f) {y : E4} (y0 : 0 < y 3) : -lap (uG α f) y + α * (α - 1) / y 3 ^ 2 * uG α f y = f y := by
  set m := α * (α - 1) with hm
  set R := ∑ i, y i ^ 2 + 1 with hR
  set χ := chI (y 3) R with hχ
  have χi : Inside χ := chI_in y0 R
  have sχ := chI_smooth (y 3) R
  set v : E4 → ℝ := fun z => χ z * uG α f z with hv
  have sv : ContDiff ℝ (⊤ : ℕ∞) v := cut_smooth sχ χi.2.2 fun z z0 => uG_smooth α1 sf hf.2.1 z0
  have vi : Inside v := ⟨sv.continuous, χi.2.1.mul_right, (tsupport_mul_subset_left).trans χi.2.2⟩
  set O : Set E4 := {z | y 3 / 2 < z 3} ∩ {z | ∑ i, z i ^ 2 < R} with hO
  have oO : IsOpen O := (isOpen_lt continuous_const (continuous_apply 3)).inter (isOpen_lt (by fun_prop) continuous_const)
  have yO : y ∈ O := ⟨by show y 3 / 2 < y 3; linarith, by show ∑ i, y i ^ 2 < R; linarith⟩
  have vO : ∀ z ∈ O, v z = uG α f z := fun z hz => by
    have h1 : y 3 / 2 < z 3 := hz.1
    have h2 : ∑ i, z i ^ 2 < R := hz.2
    simp only [hv]; rw [hχ, chI_one y0 h1.le h2.le, one_mul]
  obtain ⟨sL, iL⟩ := Lo_in sv vi m
  have cD : Continuous fun z => Lo m v z - f z := sL.continuous.sub sf.continuous
  have Z : ∀ᵐ z, z ∈ O → Lo m v z - f z = 0 := by
    refine oO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (cD.locallyIntegrable.locallyIntegrableOn O) fun F sF kF tF => ?_
    have tH : tsupport F ⊆ {z : E4 | 0 < z 3} := fun z hz => by have : y 3 / 2 < z 3 := (tF hz).1; show 0 < z 3; linarith
    have hF : Inside F := ⟨sF.continuous, kF, tH⟩
    have S := src_A α1 sF hF hf
    rw [← hm, TG_symm, uG_TG α1 hf (Lo_in sF hF m).2] at S
    have e1 : ∫ z, uG α f z * Lo m F z = ∫ z, v z * Lo m F z := by
      congr 1; ext z
      by_cases k : z ∈ tsupport F
      · rw [vO z (tF k)]
      · unfold Lo
        rw [image_eq_zero_of_notMem_tsupport k, image_eq_zero_of_notMem_tsupport fun q => k (lap_tsupp F q)]; simp
    have sP := (pot_smooth sF tH m).continuous
    have kP : HasCompactSupport fun z : E4 => m / z 3 ^ 2 * F z := kF.mul_left
    have i1 : Integrable fun z => lap F z * v z := ((lap_smooth sF).continuous.mul sv.continuous).integrable_of_hasCompactSupport (lap_cpt kF).mul_right
    have i1' : Integrable fun z => F z * lap v z := (sF.continuous.mul (lap_smooth sv).continuous).integrable_of_hasCompactSupport kF.mul_right
    have i2 : Integrable fun z : E4 => m / z 3 ^ 2 * F z * v z := (sP.mul sv.continuous).integrable_of_hasCompactSupport kP.mul_right
    have i3 : Integrable fun z => F z * f z := (sF.continuous.mul sf.continuous).integrable_of_hasCompactSupport kF.mul_right
    have n1 : Integrable fun z => -(lap F z * v z) := i1.neg
    have n2 : Integrable fun z => -(F z * lap v z) := i1'.neg
    have e2 : ∫ z, v z * Lo m F z = -(∫ z, lap F z * v z) + ∫ z : E4, m / z 3 ^ 2 * F z * v z := by
      rw [← integral_neg, ← integral_add n1 i2]
      congr 1; ext z; unfold Lo; ring
    have e3 : ∫ z, F z • (Lo m v z - f z) = -(∫ z, F z * lap v z) + (∫ z : E4, m / z 3 ^ 2 * F z * v z) - ∫ z, F z * f z := by
      have j : Integrable fun z : E4 => -(F z * lap v z) + m / z 3 ^ 2 * F z * v z := i1'.neg.add i2
      rw [← integral_neg, ← integral_add n2 i2, ← integral_sub j i3]
      congr 1; ext z; unfold Lo; rw [smul_eq_mul]; ring
    rw [e3, lap_parts sF kF sv, ← e2, ← e1, S, sub_self]
  have Z' : Set.EqOn (fun z => Lo m v z - f z) (fun _ => 0) O := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) ?_ oO cD.continuousOn continuousOn_const
    exact (ae_restrict_iff' oO.measurableSet).2 Z
  have z := Z' yO
  have near : v =ᶠ[𝓝 y] uG α f := by filter_upwards [oO.mem_nhds yO] with z hz using vO z hz
  have z : Lo m v y - f y = 0 := z
  unfold Lo at z
  rw [lap_near near, vO y yO] at z
  linarith

end RealTime.AdsM
