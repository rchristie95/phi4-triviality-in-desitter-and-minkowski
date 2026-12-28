import FixedCoupling.RgShDef
import FixedCoupling.RgShSc
import FixedCoupling.RgConv
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Package S2', part 1: a smooth cut-off, with a bound that does not depend on the dimension

`sh1_cut` : for a norm `p` on `V → ℝ` there is a smooth even `Θ`, `Θ = 1` for `p ≤ 1`, closed support in `p < 2`, `0 ≤ Θ ≤ 1` and `|DΘ(χ)[g]| ≤ C p(g)`; `C` is ONE number, for all `V`, `p`.
`Θ = η(p * φ)`: the convolution with a probability density of small support is smooth, and it has the Lipschitz constant `1` for `p`, as `p` itself.
`sh1_drop` : what it costs to leave out `Θ`, by Cauchy and Schwarz.
-/
open MeasureTheory Filter Topology
open scoped ContDiff Convolution
namespace Rg

/-- The profile: `1` for `x ≤ 5/4`, `0` for `x ≥ 7/4`. -/
noncomputable def sh1_η (x : ℝ) : ℝ := Real.smoothTransition (2 * (7 / 4 - x))

lemma sh1_η_smooth : ContDiff ℝ ∞ sh1_η := (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)
lemma sh1_η_one {x : ℝ} (h : x ≤ 5 / 4) : sh1_η x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
lemma sh1_η_zero {x : ℝ} (h : 7 / 4 ≤ x) : sh1_η x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

lemma sh1_η_bd : ∃ C : ℝ, 0 < C ∧ ∀ x, |deriv sh1_η x| ≤ C := by
  have c : Continuous (deriv sh1_η) := (contDiff_infty_iff_deriv.1 sh1_η_smooth).2.continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun x => ?_⟩
  by_cases h : x ∈ Set.Icc (1:ℝ) 2
  · exact (hC x h).trans (le_max_left _ _)
  · have : deriv sh1_η x = 0 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · have : sh1_η =ᶠ[𝓝 x] fun _ => 1 := by filter_upwards [gt_mem_nhds (h.trans (by norm_num : (1:ℝ) < 5 / 4))] with y hy using sh1_η_one hy.le
        rw [this.deriv_eq, deriv_const]
      · have : sh1_η =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [lt_mem_nhds ((by norm_num : (7 / 4 : ℝ) < 2).trans h)] with y hy using sh1_η_zero hy.le
        rw [this.deriv_eq, deriv_const]
    rw [this, abs_zero]; exact zero_le_one.trans (le_max_right _ _)

section
variable {V : Type} [Fintype V]

/-- A smooth function near `p` with the same Lipschitz constant. -/
lemma sh1_moll (p : Seminorm ℝ (V → ℝ)) (hp : Continuous p) : ∃ q : (V → ℝ) → ℝ, ContDiff ℝ ∞ q ∧ (∀ χ, |q χ - p χ| ≤ 1 / 8) ∧ (∀ χ χ', |q χ - q χ'| ≤ p (χ - χ')) ∧ ∀ χ, q (-χ) = q χ := by
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 (hp.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 8) : {x | x < (1 / 8 : ℝ)} ∈ 𝓝 (p (0 : V → ℝ))))
  let φ : ContDiffBump (0 : V → ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  set f := φ.normed volume with hf
  have f0 : ∀ x, 0 ≤ f x := φ.nonneg_normed
  have f1 : ∫ x, f x = 1 := φ.integral_normed
  have fc : Continuous f := φ.contDiff_normed (n := 0) |>.continuous
  have fs : HasCompactSupport f := φ.hasCompactSupport_normed
  have ii : ∀ χ, Integrable fun x => f x * p (χ - x) := fun χ => (fc.mul (hp.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport fs.mul_right
  have fi : Integrable f := fc.integrable_of_hasCompactSupport fs
  have e : ∀ χ, (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (p : (V → ℝ) → ℝ)) χ = ∫ x, f x * p (χ - x) := fun χ => rfl
  refine ⟨f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] p, fs.contDiff_convolution_left (n := ⊤) _ φ.contDiff_normed hp.locallyIntegrable, fun χ => ?_, fun χ χ' => ?_, fun χ => ?_⟩
  · have := φ.dist_normed_convolution_le (μ := volume) (g := p) (x₀ := χ) (ε := 1 / 8) hp.aestronglyMeasurable fun x hx => by
      rw [Real.dist_eq]
      refine (abs_sub_map_le_sub p x χ).trans (le_of_lt ?_)
      have : x - χ ∈ Metric.ball (0 : V → ℝ) δ := by rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hx
      exact hδ this
    rwa [Real.dist_eq] at this
  · rw [e, e, ← integral_sub (ii χ) (ii χ')]
    calc _ ≤ ∫ x, |f x * p (χ - x) - f x * p (χ' - x)| := abs_integral_le_integral_abs
      _ ≤ ∫ x, f x * p (χ - χ') := integral_mono ((ii χ).sub (ii χ')).abs (fi.mul_const _) fun x => by
          dsimp only
          rw [← mul_sub, abs_mul, abs_of_nonneg (f0 x)]
          refine mul_le_mul_of_nonneg_left ((abs_sub_map_le_sub p _ _).trans (le_of_eq ?_)) (f0 x)
          congr 1; abel
      _ = _ := by rw [integral_mul_const, f1, one_mul]
  · rw [e, e, ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [show -χ - -x = -(χ - x) by abel, map_neg_eq_map]
    congr 1
    exact φ.normed_neg x

/-- `Θ` is a smooth cut-off for `p`, with the constant `C`. -/
structure sh1_Cut (p : Seminorm ℝ (V → ℝ)) (C : ℝ) (Θ : (V → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Θ
  nn : ∀ χ, 0 ≤ Θ χ
  le : ∀ χ, Θ χ ≤ 1
  one : ∀ χ, p χ ≤ 1 → Θ χ = 1
  supp : ∀ χ ∈ tsupport Θ, p χ < 2
  comp : HasCompactSupport Θ
  even : ∀ χ, Θ (-χ) = Θ χ
  d : ∀ χ g, |fderiv ℝ Θ χ g| ≤ C * p g
  /-- The derivative lives on the fields that are not typical. -/
  d0 : ∀ χ g, p χ ≤ 1 → fderiv ℝ Θ χ g = 0
end

/-- **The cut-off exists**, with one constant for all dimensions. -/
theorem sh1_cut : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (p : Seminorm ℝ (V → ℝ)) (A : ℝ), (∀ χ x, |χ x| ≤ A * p χ) → ∃ Θ, sh1_Cut p C Θ := by
  obtain ⟨C, C0, hC⟩ := sh1_η_bd
  refine ⟨C, C0, fun V _ p A hA => ?_⟩
  have hp : Continuous p := continuousOn_univ.1 (p.convexOn.continuousOn isOpen_univ)
  obtain ⟨q, q1, q2, q3, q4⟩ := sh1_moll p hp
  have cl : tsupport (fun χ => sh1_η (q χ)) ⊆ {χ | p χ ≤ 15 / 8} := closure_minimal (fun χ hχ => by
    by_contra hn
    have hn : 15 / 8 < p χ := not_le.1 hn
    have := (abs_le.1 (q2 χ)).1
    exact hχ (sh1_η_zero (by linarith))) (isClosed_le hp continuous_const)
  have one : ∀ χ, p χ ≤ 9 / 8 → sh1_η (q χ) = 1 := fun χ h => sh1_η_one (by have := (abs_le.1 (q2 χ)).2; linarith)
  refine ⟨fun χ => sh1_η (q χ), sh1_η_smooth.comp q1, fun χ => Real.smoothTransition.nonneg _, fun χ => Real.smoothTransition.le_one _, fun χ h => one χ (by linarith),
    fun χ h => lt_of_le_of_lt (cl h) (by norm_num), ?_, fun χ => by simp only [q4], fun χ g => ?_, fun χ g h => ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V → ℝ) (|A| * 2)) fun χ hχ => ?_
    have h : p χ ≤ 15 / 8 := cl (subset_tsupport _ hχ)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro x
    rw [Real.norm_eq_abs]
    refine (hA χ x).trans ((mul_le_mul_of_nonneg_right (le_abs_self A) (apply_nonneg p χ)).trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg A)
  · have dq : HasFDerivAt q (fderiv ℝ q χ) χ := (q1.differentiable (by simp) χ).hasFDerivAt
    have dη : HasDerivAt sh1_η (deriv sh1_η (q χ)) (q χ) := (sh1_η_smooth.differentiable (by simp) _).hasDerivAt
    have b : |fderiv ℝ q χ g| ≤ p g := by
      have l : HasDerivAt (fun s : ℝ => q (χ + s • g)) (fderiv ℝ q χ g) 0 := dq.hasLineDerivAt g
      have := l.le_of_lip' (apply_nonneg p g) (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, zero_smul, add_zero, sub_zero]
        refine (q3 _ _).trans (le_of_eq ?_)
        rw [add_sub_cancel_left, map_smul_eq_mul, mul_comm])
      exact this
    have e : fderiv ℝ (fun χ => sh1_η (q χ)) χ g = deriv sh1_η (q χ) * fderiv ℝ q χ g := by
      have : HasFDerivAt (fun χ => sh1_η (q χ)) (deriv sh1_η (q χ) • fderiv ℝ q χ) χ := dη.comp_hasFDerivAt χ dq
      rw [this.fderiv]; rfl
    rw [e, abs_mul]
    exact mul_le_mul (hC _) b (abs_nonneg _) C0.le
  · have : (fun χ => sh1_η (q χ)) =ᶠ[𝓝 χ] fun _ => 1 := by
      filter_upwards [(isOpen_lt hp continuous_const).mem_nhds (show p χ < 9 / 8 by linarith)] with χ' h' using one χ' (le_of_lt h')
    rw [this.fderiv_eq]; simp

/-- **Leaving out the cut-off.** `w` is `1 - Θ`, or `DΘ[g]`: it vanishes outside `A` and is at most `B`. -/
theorem sh1_drop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f w : Ω → ℝ} (hf : MemLp f 2 μ) (mw : AEStronglyMeasurable w μ) {A : Set Ω} (hA : MeasurableSet A) {B : ℝ} (B0 : 0 ≤ B)
    (hw : ∀ o, |w o| ≤ B) (h0 : ∀ o ∉ A, w o = 0) : |∫ o, f o * w o ∂μ| ≤ B * √(∫ o, f o ^ 2 ∂μ) * √(μ.real A) := by
  have mw' : MemLp w 2 μ := MemLp.of_bound mw B (ae_of_all _ fun o => by rw [Real.norm_eq_abs]; exact hw o)
  have h1 : |∫ o, f o * w o ∂μ| ≤ ∫ o, |f o| * |w o| ∂μ := by
    refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
    exact integral_congr_ae (ae_of_all _ fun o => abs_mul _ _)
  refine h1.trans ((conv_cs μ hf.abs mw'.abs (fun _ => abs_nonneg _) fun _ => abs_nonneg _).trans ?_)
  simp only [Pi.abs_apply, sq_abs]
  have h2 : ∫ o, w o ^ 2 ∂μ ≤ B ^ 2 * μ.real A := by
    have e : ∫ o, A.indicator (fun _ => B ^ 2) o ∂μ = B ^ 2 * μ.real A := by rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]
    rw [← e]
    refine integral_mono mw'.integrable_sq ((integrable_const _).indicator hA) fun o => ?_
    by_cases ho : o ∈ A
    · rw [Set.indicator_of_mem ho, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw o) 2
    · rw [Set.indicator_of_notMem ho, h0 o ho]; norm_num
  have h3 : √(∫ o, w o ^ 2 ∂μ) ≤ B * √(μ.real A) := by
    refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq B0]
  calc _ ≤ √(∫ o, f o ^ 2 ∂μ) * (B * √(μ.real A)) := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = _ := by ring
end Rg
