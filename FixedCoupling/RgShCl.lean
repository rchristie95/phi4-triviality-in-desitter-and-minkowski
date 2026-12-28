import FixedCoupling.RgShDef
import DSTriviality.CritPhi
import DSTriviality.BridgeRight
import DSTriviality.PhiField

/-!
# Two proved parts of the Claim: one critical site mass; states exist and have all moments. With them `sh_claim_of_parts`.
-/

open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality

namespace Rg

theorem sh_crit_unique {l : ℝ} (hl : 0 < l) : ∃! b, Critical (phiSpin (l / 4) b) 1 := by
  obtain ⟨m, hm, u⟩ := DSTriviality.Flat.mass_ex (l := l / 4) (by positivity) one_pos
  have h : ∀ b, Critical (phiSpin (l / 4) b) 1 ↔ (1:ℝ) = DSTriviality.Flat.Jc (DSTriviality.GS.nphi (l / 4) (2 * b)) := fun b => crit_phi_eq (by positivity) b 1
  refine ⟨m / 2, (h _).2 ?_, fun b hb => ?_⟩
  · rw [mul_div_cancel₀ _ two_ne_zero]; exact hm.symm
  · have := u (2 * b) ((h b).1 hb).symm
    linarith
theorem sh_st_exist {l b : ℝ} (hl : 0 < l) (hb : Critical (phiSpin (l / 4) b) 1) : ∀ a t : ℝ, 0 < a → a ≤ 1 → 0 ≤ t → (∃ σ, bx_IsSt l b a t σ) ∧ ∀ σ, bx_IsSt l b a t σ →
    (∀ᵐ φ ∂(σ : Measure (Site → ℝ)), Summable fun x : Site => cf a x ^ 3 * |φ x|) ∧
    ∀ (h : C(S4, ℝ)) (m : ℕ), Integrable (fun φ => |sphField a h φ| ^ m) (σ : Measure (Site → ℝ)) := by
  intro a t a0 a1 t0
  have hl4 : 0 < l / 4 := by positivity
  have t0' : (0 : ℝ × ℝ) ≤ (0, t) := ⟨le_rfl, t0⟩
  have eq : ∀ σ, bx_IsSt l b a t σ ↔ DSTriviality.Phi4.IsState (l / 4) (2 * b) 1 (0, t) a σ := fun σ =>
    phi_stateK hl4 fun x y => by have := siteK_cp 1 t a x y; simpa using this
  refine ⟨?_, fun σ hσ => ?_⟩
  · obtain ⟨σ, hσ⟩ := DSTriviality.Phi4.exists_state (mu := 2 * b) (J := 1) (t := (0, t)) (a := a) hl4 t0'
    exact ⟨σ, (eq σ).2 hσ⟩
  have h := (eq σ).1 hσ
  have g := DSTriviality.Phi4.good_ae a0 a1 t0' h
  have g' : ∀ᵐ φ ∂(σ : Measure (Site → ℝ)), Summable fun x : Site => cf a x ^ 3 * |φ x| := by
    filter_upwards [g] with φ hφ
    have : Summable fun x => DSTriviality.Spin.Om a x ^ 3 * |φ x| := hφ
    refine this.congr fun x => ?_
    rw [cf_Om]
  refine ⟨g', fun h' m => ?_⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ p, |h' p| ≤ C := ⟨‖h'‖, fun p => h'.norm_coe_le_norm p⟩
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC (stereo 0))
  have key := (DSTriviality.Phi4.NN_exp a0 a1 t0' h C).const_mul (m.factorial : ℝ)
  have ms : Measurable (sphField a h') := by
    unfold sphField
    exact Measurable.tsum fun x => (measurable_const.mul (measurable_pi_apply x))
  refine Integrable.mono' key (ms.abs.pow_const m).aestronglyMeasurable ?_
  filter_upwards [g'] with φ hφ
  have n0 : ∀ x : Site, 0 ≤ cf a x ^ 3 := fun x => by unfold cf conf; positivity
  have b1 : |sphField a h' φ| ≤ C * DSTriviality.Phi4.NN a φ := by
    have e : DSTriviality.Phi4.NN a φ = ∑' x : Site, cf a x ^ 3 * |φ x| := tsum_congr fun x => by rw [cf_Om]
    rw [e, ← tsum_mul_left, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded (hφ.mul_left C).hasSum fun x => ?_
    have := hC (stereo fun i => a * x i)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ conf (fun i => a * (x i : ℝ)) ^ 3 from n0 x)]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (n0 x)) (abs_nonneg (φ x))
    refine this.trans_eq ?_
    ring
  have nn : 0 ≤ C * DSTriviality.Phi4.NN a φ := (abs_nonneg _).trans b1
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) b1 m).trans ?_
  have := Real.pow_div_factorial_le_exp _ nn m
  rw [div_le_iff₀ (by positivity)] at this
  linarith


/-- **The Claim follows from two statements**: the interface, and the comparison with the infinite lattice. -/
theorem sh_claim_of_parts (B : sh_BoxShort) (I : sh_SDInputs) : sh_MainClaim := sh_of_parts (fun _ hl => sh_crit_unique hl) B I

end Rg
