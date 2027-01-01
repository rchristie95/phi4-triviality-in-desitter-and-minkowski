import RealTime.GapApx
import DSTriviality.FlatRiem

/-!
# Covariances of smeared fields and rotations

`cw f g v = ∫ f(v + y) g(y) dy`.
`nu_cw`: the covariance `∑∑ f(x/L) g(y/L) S(x-y)`, divided by `L⁴ N`, is `N⁻¹ ∑ S(x) cw(x/L)` up to an error that tends to zero.
`cov_rot`: under `LimK` the difference between the normalised covariances of `f, g` and of the rotated functions tends to zero.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality

/-- A radius of the support, at least one. -/
lemma test_R (f g : Test) : ∃ R : ℝ, 1 ≤ R ∧ (∀ y, R < ‖y‖ → f y = 0 ∧ g y = 0) ∧ ∀ y, |f y| ≤ R ∧ |g y| ≤ R := by
  obtain ⟨R1, R10, f0, f1⟩ := test_sup f
  obtain ⟨R2, R20, g0, g1⟩ := test_sup g
  refine ⟨max 1 (max R1 R2), le_max_left _ _, fun y hy => ⟨f0 _ ?_, g0 _ ?_⟩, fun y => ⟨(f1 y).trans ?_, (g1 y).trans ?_⟩⟩
  · exact ((le_max_left R1 R2).trans (le_max_right _ _)).trans hy.le
  · exact ((le_max_right R1 R2).trans (le_max_right _ _)).trans hy.le
  · exact (le_max_left R1 R2).trans (le_max_right _ _)
  · exact (le_max_right R1 R2).trans (le_max_right _ _)

/-- `∫ f(v + y) g(y) dy`. -/
noncomputable def cwf (f g : Test) (v : Fin 4 → ℝ) : ℝ := ∫ y, f (v + y) * g y

lemma cwf_cont (f g : Test) : Continuous (cwf f g) := by
  obtain ⟨R, R1, -, hb⟩ := test_R f g
  refine continuous_of_dominated (bound := fun y => R * |g y|) (fun v => ?_) (fun v => ae_of_all _ fun y => ?_) ?_ (ae_of_all _ fun y => ?_)
  · exact ((f.continuous.comp (by fun_prop)).mul g.continuous).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hb _).1 (abs_nonneg _)
  · exact (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport).abs.const_mul R
  · exact (f.continuous.comp (by fun_prop)).mul continuous_const

lemma cwf_out {f g : Test} {R : ℝ} (hR : ∀ y, R < ‖y‖ → f y = 0 ∧ g y = 0) {v : Fin 4 → ℝ} (hv : 2 * R < ‖v‖) : cwf f g v = 0 := by
  unfold cwf
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  change f (v + y) * g y = 0
  by_cases hy : R < ‖y‖
  · rw [(hR y hy).2, mul_zero]
  · have : ‖v‖ ≤ ‖v + y‖ + ‖y‖ := by simpa using norm_sub_le (v + y) y
    rw [(hR _ (by linarith)).1, zero_mul]

/-- The same as a test function. -/
noncomputable def cw (f g : Test) : Test := ⟨⟨cwf f g, cwf_cont f g⟩, by
  obtain ⟨R, -, hR, -⟩ := test_R f g
  refine HasCompactSupport.intro (isCompact_closedBall 0 (2 * R)) fun v hv => cwf_out hR ?_
  rwa [mem_closedBall_zero_iff, not_le] at hv⟩

/-- The discrete version. -/
noncomputable def dw (f g : Test) (a : ℝ) (z : Z4) : ℝ := a ^ 4 * ∑' y : Z4, f (ptr a (z + y)) * g (ptr a y)

lemma ptr_add (a : ℝ) (x y : Z4) : ptr a (x + y) = ptr a x + ptr a y := by ext i; simp only [ptr, Pi.add_apply]; push_cast; ring

/-- **Uniform Riemann sums.** -/
lemma dw_lim (f g : Test) {η : ℝ} (η0 : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ a : ℝ, 0 < a → a < δ → ∀ z : Z4, |dw f g a z - cwf f g (ptr a z)| ≤ η := by
  obtain ⟨R, R1, hR, hb⟩ := test_R f g
  set B : Set (Fin 4 → ℝ) := Metric.closedBall 0 (R + 1) with hB
  have Bf : volume B ≠ ∞ := (isCompact_closedBall 0 (R + 1)).measure_lt_top.ne
  set m := (volume B).toReal with hm
  have m0 : 0 ≤ m := ENNReal.toReal_nonneg
  obtain ⟨d, d0, hd⟩ := Metric.uniformContinuous_iff.1 (tens_uc f g) (η / (m + 1)) (by positivity)
  refine ⟨min d 1, lt_min d0 one_pos, min_le_right _ _, fun a a0 ad z => ?_⟩
  have a1 : a ≤ 1 := (ad.trans_le (min_le_right _ _)).le
  have a2 : a < d := ad.trans_le (min_le_left _ _)
  set F : (Fin 4 → ℝ) → ℝ := fun y => f (ptr a z + y) * g y with hF
  have Fc : Continuous F := (f.continuous.comp (by fun_prop)).mul g.continuous
  have Fb : ∀ y, |F y| ≤ R * R := fun y => by rw [hF, abs_mul]; exact mul_le_mul (hb _).1 (hb _).2 (abs_nonneg _) (by linarith)
  have F0 : ∀ y, R < ‖y‖ → F y = 0 := fun y hy => by simp only [hF, (hR y hy).2, mul_zero]
  have nr := fun y => Weak4.fl_near a0 y
  have G0 : ∀ y, y ∉ B → F (ptr a (Weak4.fl a y)) = 0 := fun y hy => F0 _ (by
    rw [hB, mem_closedBall_zero_iff, not_le] at hy
    have h1 := nr y
    have h2 := norm_sub_norm_le y (ptr a (Weak4.fl a y))
    rw [norm_sub_rev] at h1
    change ‖y - ptr a (Weak4.fl a y)‖ ≤ a at h1
    linarith)
  have gm : Measurable fun y => F (ptr a (Weak4.fl a y)) := (measurable_of_countable fun k : Z4 => F (ptr a k)).comp (Weak4.fl_meas a)
  have iB : Integrable (B.indicator fun _ => R * R) := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (integrableOn_const Bf)
  have i1 : Integrable fun y => F (ptr a (Weak4.fl a y)) := iB.mono' gm.aestronglyMeasurable (ae_of_all _ fun y => by
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]; exact Fb _
    · rw [Set.indicator_of_notMem hy, G0 y hy, norm_zero])
  have i2 : Integrable F := iB.mono' Fc.aestronglyMeasurable (ae_of_all _ fun y => by
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]; exact Fb _
    · rw [Set.indicator_of_notMem hy, F0 y (by rw [hB, mem_closedBall_zero_iff, not_le] at hy; linarith), norm_zero])
  have e1 : dw f g a z = ∫ y, F (ptr a (Weak4.fl a y)) := by
    rw [Weak4.int_fib (F := fun k : Z4 => F (ptr a k)) (Weak4.fl_meas a) (pow_pos a0 4).le (Weak4.fl_vol a0) i1]
    unfold dw
    simp only [hF, ptr_add]
  rw [e1, show cwf f g (ptr a z) = ∫ y, F y from rfl, ← integral_sub i1 i2, ← Real.norm_eq_abs]
  have b : ∀ y, ‖F (ptr a (Weak4.fl a y)) - F y‖ ≤ B.indicator (fun _ => η / (m + 1)) y := fun y => by
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      have n1 : ‖ptr a (Weak4.fl a y) - y‖ < d := (nr y).trans_lt a2
      have := hd (a := (ptr a z + ptr a (Weak4.fl a y), ptr a (Weak4.fl a y))) (b := (ptr a z + y, y)) (max_lt (by rw [dist_add_left, dist_eq_norm]; exact n1) (by rw [dist_eq_norm]; exact n1))
      exact this.le
    · rw [Set.indicator_of_notMem hy, G0 y hy, F0 y (by rw [hB, mem_closedBall_zero_iff, not_le] at hy; linarith), sub_zero, norm_zero]
  have iC : Integrable (B.indicator fun _ => η / (m + 1)) := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (integrableOn_const Bf)
  refine (norm_integral_le_of_norm_le iC (ae_of_all _ b)).trans ?_
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul, Measure.real, ← hm, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- The discrete function vanishes outside a box. -/
lemma dw_out {f g : Test} {R : ℝ} (hR : ∀ y, R < ‖y‖ → f y = 0 ∧ g y = 0) {a : ℝ} {z : Z4} (hz : 2 * R < ‖ptr a z‖) : dw f g a z = 0 := by
  unfold dw
  have : ∀ y : Z4, f (ptr a (z + y)) * g (ptr a y) = 0 := fun y => by
    by_cases hy : R < ‖ptr a y‖
    · rw [(hR _ hy).2, mul_zero]
    · have : ‖ptr a z‖ ≤ ‖ptr a z + ptr a y‖ + ‖ptr a y‖ := by simpa using norm_sub_le (ptr a z + ptr a y) (ptr a y)
      rw [ptr_add, (hR _ (by linarith)).1, zero_mul]
  simp only [this, tsum_zero, mul_zero]

/-- The covariance as a sum over differences. -/
lemma nur_dw (S : Z4 → ℝ) {a : ℝ} (a0 : 0 < a) (f g : Test) : a ^ 4 * nur S a f g = ∑' z : Z4, S z * dw f g a z := by
  obtain ⟨R, R1, hR, -⟩ := test_R f g
  obtain ⟨V, hV⟩ := ptr_fin a0 (R + 1)
  set F : Z4 × Z4 → ℝ := fun p => f (ptr a p.1) * g (ptr a p.2) * S (p.1 - p.2) with hF
  have sF : Summable F := summable_of_ne_finset_zero (s := V ×ˢ V) fun p hp => by
    rw [mem_product, not_and_or] at hp
    rcases hp with hp | hp
    · simp only [hF, (hR _ (by linarith [hV _ hp])).1, zero_mul]
    · simp only [hF, (hR _ (by linarith [hV _ hp])).2, mul_zero, zero_mul]
  let e : Z4 × Z4 ≃ Z4 × Z4 := ⟨fun q => (q.1 + q.2, q.2), fun p => (p.1 - p.2, p.2), fun q => by simp, fun p => by simp⟩
  have sG : Summable (F ∘ e) := e.summable_iff.2 sF
  have h1 : nur S a f g = ∑' p, F p := sF.tsum_prod.symm
  rw [h1, ← e.tsum_eq, ← tsum_mul_left]
  have h2 : ∑' q, a ^ 4 * F (e q) = ∑' z, ∑' y, a ^ 4 * F (e (z, y)) := (sG.mul_left (a ^ 4)).tsum_prod
  rw [h2]
  refine tsum_congr fun z => ?_
  unfold dw
  rw [← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun y => ?_
  change a ^ 4 * (f (ptr a (z + y)) * g (ptr a y) * S (z + y - y)) = _
  rw [add_sub_cancel_right]; ring

lemma ptr_pt (L : ℕ) (x : Z4) : ptr (L : ℝ)⁻¹ x = Flat.pt L x := by ext i; simp only [ptr, Flat.pt]; rw [inv_mul_eq_div]

lemma nur_nu (S : Z4 → ℝ) (L : ℕ) (f g : Test) : nur S (L : ℝ)⁻¹ f g = Flat.nu S L f g := by unfold nur Flat.nu; simp only [ptr_pt]

/-- **The covariance and the sum against `cw`**, with an error that is uniform in `S`. -/
theorem nu_cw (f g : Test) {ε : ℝ} (ε0 : 0 < ε) : ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ S : Z4 → ℝ, Fld S → 0 < S 0 →
    |Flat.nu S L f g / ((L : ℝ) ^ 4 * Fh S (ax1 (L : ℝ)⁻¹)) - mw S (L : ℝ)⁻¹ (cw f g)| ≤ ε := by
  obtain ⟨R, R1, hR, -⟩ := test_R f g
  have U := cUp_nonneg
  have oR := om_pos (show 0 ≤ 2 * R by linarith)
  set η := ε * om (2 * R) / (148 * cUp + 1) with hη
  have η0 : 0 < η := by positivity
  obtain ⟨δ, δ0, -, hδ⟩ := dw_lim f g η0
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨n + 1, fun L hL S h s0 => ?_⟩
  have L1 : 1 ≤ L := by omega
  have L0 : (0 : ℝ) < L := by exact_mod_cast L1
  have a0 : 0 < (L : ℝ)⁻¹ := inv_pos.2 L0
  have ad : (L : ℝ)⁻¹ < δ := by
    rw [inv_lt_comm₀ L0 δ0, ← one_div]
    exact hn.trans (by exact_mod_cast hL)
  have N := Fh_inv_pos h s0 L1
  have e : Flat.nu S L f g / ((L : ℝ) ^ 4 * Fh S (ax1 (L : ℝ)⁻¹)) - mw S (L : ℝ)⁻¹ (cw f g) = (∑' x : Z4, S x * (dw f g (L : ℝ)⁻¹ x - cwf f g (ptr (L : ℝ)⁻¹ x))) / Fh S (ax1 (L : ℝ)⁻¹) := by
    have k := nur_dw S a0 f g
    rw [nur_nu] at k
    have k2 : Flat.nu S L f g / ((L : ℝ) ^ 4 * Fh S (ax1 (L : ℝ)⁻¹)) = (∑' z : Z4, S z * dw f g (L : ℝ)⁻¹ z) / Fh S (ax1 (L : ℝ)⁻¹) := by
      rw [← k]; field_simp
    obtain ⟨V, hV⟩ := ptr_fin a0 (2 * R + 1)
    have s1 : Summable fun z : Z4 => S z * dw f g (L : ℝ)⁻¹ z := summable_of_ne_finset_zero (s := V) fun z hz => by rw [dw_out hR (by linarith [hV z hz]), mul_zero]
    have s2 : Summable fun z : Z4 => S z * cwf f g (ptr (L : ℝ)⁻¹ z) := summable_of_ne_finset_zero (s := V) fun z hz => by rw [cwf_out hR (by linarith [hV z hz]), mul_zero]
    rw [k2]
    simp only [mul_sub]
    rw [s1.tsum_sub s2, sub_div]; rfl
  rw [e]
  refine (mw_err' h s0 L1 (η := ε / (148 * cUp + 1)) fun x => ?_).trans ?_
  · by_cases hx : 2 * R < ‖ptr (L : ℝ)⁻¹ x‖
    · rw [dw_out hR hx, cwf_out hR hx, sub_zero, abs_zero]; exact mul_nonneg (by positivity) (om_pos (norm_nonneg _)).le
    · refine (hδ _ a0 ad x).trans ?_
      have := mul_le_mul_of_nonneg_left (om_anti (norm_nonneg _) (not_lt.1 hx)) (show 0 ≤ ε / (148 * cUp + 1) by positivity)
      refine le_trans (le_of_eq ?_) this
      rw [hη]; ring
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

end RealTime.Gap
