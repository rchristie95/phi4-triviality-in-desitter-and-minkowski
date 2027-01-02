import RealTime.SoftBb
import RealTime.SoftVa
import RealTime.SoftStatement
import RealTime.MassFlat
import DSTriviality.AdSGreen
import DSTriviality.SphGreen
/-!
# The barrier as a potential with compact support, and the Dirichlet Green function on the sphere

`cut_pole`: a potential on the sphere is replaced by one that vanishes near infinity, with an error that is a small source.  `dir_form`: `∫ h (−Δ+2)⁻¹(f − θf)` on the sphere is the form of the Dirichlet Green function.
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ContDiff
namespace RealTime.Soft
open RealTime.Mass Rg DSTriviality.S4

/-- The cutoff near the pole. -/
noncomputable def chp (n : ℕ) (x : R5) : ℝ := Real.smoothTransition (((n : ℝ) + 1) * (1 + x 0) - 1)

lemma chp_s (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (chp n) := Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.add (by fun_prop))).sub contDiff_const)

lemma pole_of {p : S4} (h : 1 + (p : R5) 0 ≤ 0) : p = po := by
  have s := sph_sum p
  have n0 : 0 ≤ ∑ i : Fin 4, (p : R5) i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h0 : (p : R5) 0 = -1 := by nlinarith
  have z : ∑ i : Fin 4, (p : R5) i.succ ^ 2 = 0 := by rw [h0] at s; linarith
  have z' := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 z
  refine Subtype.ext (PiLp.ext fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [h0]; simp [po, pole]
  · rw [pow_eq_zero_iff two_ne_zero |>.1 (z' j (Finset.mem_univ j))]
    fin_cases j <;> simp [po, pole]

lemma c_sphere {F : R5 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) F) : Continuous fun p : S4 => F p := h.continuous.comp continuous_subtypeVal

lemma bdS {F : R5 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) F) : ∃ M, 1 ≤ M ∧ ∀ p : S4, |F p| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := S4)).exists_bound_of_continuousOn (c_sphere h).continuousOn
  exact ⟨max M 1, le_max_right _ _, fun p => (hM p (Set.mem_univ p)).trans (le_max_left _ _)⟩

lemma intS {F : S4 → ℝ} (h : Continuous F) : Integrable F area := c_int ⟨F, h⟩

lemma cut_zero {F : R5 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) F) : Tendsto (fun n : ℕ => ∫ p : S4, (1 - chp n p) * F p ∂area) atTop (𝓝 0) := by
  have z : (0 : ℝ) = ∫ _ : S4, (0 : ℝ) ∂area := by simp
  rw [z]
  obtain ⟨M, M1, hM⟩ := bdS h
  refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => ((continuous_const.sub (c_sphere (chp_s n))).mul (c_sphere h)).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ fun p => ?_) ?_
  · have a := Real.smoothTransition.nonneg (((n : ℝ) + 1) * (1 + (p : R5) 0) - 1)
    have b := Real.smoothTransition.le_one (((n : ℝ) + 1) * (1 + (p : R5) 0) - 1)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by unfold chp; linarith)]
    have : 1 - chp n p ≤ 1 := by unfold chp; linarith
    exact (mul_le_mul this (hM p) (abs_nonneg _) one_pos.le).trans_eq (one_mul _)
  · have ne : ∀ᵐ p : S4 ∂area, p ≠ po := by
      rw [ae_iff]; simp only [not_not]
      exact pt_null po
    filter_upwards [ne] with p hp
    have h0 : 0 < 1 + (p : R5) 0 := by by_contra k; exact hp (pole_of (not_lt.1 k))
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 + (p : R5) 0))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ h0] at hN
    have : chp n p = 1 := Real.smoothTransition.one_of_one_le (by nlinarith)
    rw [this]; ring

/-- **A potential with compact support.** -/
theorem cut_pole {G W G' : R5 → ℝ} (sG : ContDiff ℝ (⊤ : ℕ∞) G) (sW : ContDiff ℝ (⊤ : ℕ∞) W) (sG' : ContDiff ℝ (⊤ : ℕ∞) G') (W0 : ∀ p : S4, 0 ≤ W p) (wz : ∀ p : S4, 0 < (p : R5) 4 → W p = 0) (G0 : ∀ p : S4, 0 < G p) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ (Pv : V.Prof) (τ : ℝ) (A E : R5 → ℝ), (∀ y : Fin 4 → ℝ, 0 < y 3 → Pv.f (stereo y) = 0) ∧ ContDiff ℝ (⊤ : ℕ∞) A ∧ ContDiff ℝ (⊤ : ℕ∞) E ∧ (∀ p : S4, A p = L2 G p + W p * G p) ∧
      (∀ p : S4, A p = -sphLap G p + 2 * G p - 2 * τ * (Pv.f p * G p) + E p) ∧ τ ≤ 0 ∧ -Pv.Λ ≤ 2 * τ ∧ (∀ p : S4, 0 ≤ E p) ∧ ∫ p : S4, E p * G' p ∂area ≤ ε := by
  obtain ⟨M, M1, hM⟩ := bdS sW
  have M0 : 0 < M := by linarith
  obtain ⟨D, sD, eD⟩ := lap_ext sG
  obtain ⟨n, hn⟩ := ((cut_zero ((sW.mul sG).mul sG')).eventually (gt_mem_nhds ε0)).exists
  have a : ∀ p : R5, 0 ≤ chp n p := fun p => Real.smoothTransition.nonneg _
  have b : ∀ p : R5, chp n p ≤ 1 := fun p => Real.smoothTransition.le_one _
  refine ⟨{ f := fun x => chp n x * W x / M, smooth := ((chp_s n).mul sW).div_const M, nn := fun p => div_nonneg (mul_nonneg (a _) (W0 p)) M0.le,
            le := fun p => by rw [div_le_one M0]; exact (mul_le_of_le_one_left (W0 p) (b _)).trans ((le_abs_self _).trans (hM p)), cpt := ?_, Λ := M, Λ1 := M1 }, -M / 2, fun x => -D x + 2 * G x + W x * G x, fun x => (1 - chp n x) * (W x * G x), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin 4 → ℝ) (4 * ((n : ℝ) + 1))) fun y hy => ?_
    rw [mem_closedBall_zero_iff, not_le] at hy
    have h := W_dec y
    have h0 : chp n (stereo y) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      have e : 1 + (stereo y : R5) 0 = DSTriviality.S4.W y := by change 1 + (DSTriviality.S4.W y - 1) = _; ring
      rw [e]
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : ((n : ℝ) + 1) * DSTriviality.S4.W y ≤ ((n : ℝ) + 1) * (4 / (1 + ‖y‖) ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
      have k : ((n : ℝ) + 1) * (4 / (1 + ‖y‖) ^ 2) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one (by positivity)]
        nlinarith [norm_nonneg y]
      linarith
    rw [h0]; simp
  · intro y hy
    have : 0 < (stereo y : R5) 4 := mul_pos (W_pos y) hy
    dsimp only; rw [wz _ this]; simp
  · exact ((sD.neg).add (contDiff_const.mul sG)).add (sW.mul sG)
  · exact (contDiff_const.sub (chp_s n)).mul (sW.mul sG)
  · intro p; dsimp only; rw [eD]; rfl
  · intro p; dsimp only; rw [eD]; field_simp; ring
  · linarith
  · dsimp only; linarith
  · exact fun p => mul_nonneg (by linarith [b p]) (mul_nonneg (W0 p) (G0 p).le)
  · refine (le_of_eq ?_).trans hn.le
    exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; ring)

end RealTime.Soft
