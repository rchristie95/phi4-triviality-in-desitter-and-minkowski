import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Package P2, part 1: a smooth concave cut-off function `η` of one variable

`η t = t` for `t ≤ 1`, constant for `t ≥ 2`, `θ = η'`; the second order remainder `E(s,D) = η(s+D) - η(s) - θ(s) D` is quadratic in `D` and Lipschitz with the right factors.
-/
open Set
namespace Rg

lemma sma_mv {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) {C a b : ℝ} (hb : ∀ x ∈ uIcc a b, |f' x| ≤ C) : |f b - f a| ≤ C * |b - a| :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc a b) (fun x _ => (h x).hasDerivWithinAt) (fun x hx => by simpa using hb x hx) (convex_uIcc a b) left_mem_uIcc right_mem_uIcc

lemma sma_uabs {D D' r : ℝ} (h : r ∈ uIcc D D') : |r| ≤ |D| + |D'| := by
  rcases mem_uIcc.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;> linarith [neg_abs_le D, neg_abs_le D', le_abs_self D, le_abs_self D', abs_nonneg D, abs_nonneg D']

/-- The remainder is Lipschitz in `D`. -/
lemma sma_tay {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) {K : ℝ} (K0 : 0 ≤ K) (hK : ∀ x y, |f' x - f' y| ≤ K * |x - y|) (s D D' : ℝ) :
    |(f (s + D) - f s - f' s * D) - (f (s + D') - f s - f' s * D')| ≤ K * (|D| + |D'|) * |D - D'| := by
  have hd : ∀ x, HasDerivAt (fun r => f (s + r) - f s - f' s * r) (f' (s + x) - f' s) x := fun x => by
    have h1 : HasDerivAt (fun r => f (s + r)) (f' (s + x)) x := HasDerivAt.comp_const_add s x (h (s + x))
    exact ((h1.sub_const (f s)).sub ((hasDerivAt_id x).const_mul (f' s))).congr_deriv (by simp)
  refine sma_mv hd fun x hx => (hK _ _).trans ?_
  rw [add_sub_cancel_left]
  have := sma_uabs hx
  gcongr; linarith

lemma sma_tay0 {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) {K : ℝ} (K0 : 0 ≤ K) (hK : ∀ x y, |f' x - f' y| ≤ K * |x - y|) (s D : ℝ) :
    |f (s + D) - f s - f' s * D| ≤ K * D ^ 2 := by
  have := sma_tay h K0 hK s D 0
  simp only [add_zero, sub_self, mul_zero, sub_zero, abs_zero] at this
  rwa [mul_assoc, abs_mul_abs_self, ← sq] at this

lemma sma_lip {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (h1 : ∀ x < 1, f' x = 0) (h2 : ∀ x > 2, f' x = 0) : ∃ K, 0 ≤ K ∧ ∀ x y, |f x - f y| ≤ K * |x - y| := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun x y => sma_mv h fun z _ => ?_⟩
  by_cases a : z < 1
  · rw [h1 z a, abs_zero]; exact le_max_right _ _
  by_cases b : 2 < z
  · rw [h2 z b, abs_zero]; exact le_max_right _ _
  · exact (hK z ⟨not_lt.1 a, not_lt.1 b⟩).trans (le_max_left _ _)

structure sma_Eta (η θ : ℝ → ℝ) (K : ℝ) : Prop where
  K1 : 1 ≤ K
  lo : ∀ t ≤ 1, η t = t ∧ θ t = 1
  hi : ∀ t, 2 ≤ t → η t = η 2 ∧ θ t = 0
  t0 : ∀ t, 0 ≤ θ t
  t1 : ∀ t, θ t ≤ 1
  conc : ∀ s t, η t - η s ≤ θ s * (t - s)
  e0 : ∀ s D, |η (s + D) - η s - θ s * D| ≤ K * D ^ 2
  e1 : ∀ s D s' D', |(η (s + D) - η s - θ s * D) - (η (s' + D') - η s' - θ s' * D')| ≤ K * (|D| + |D'|) * |D - D'| + K * D ^ 2 * |s - s'|
  tl : ∀ s t, |θ s - θ t| ≤ K * |s - t|

theorem sma_eta : ∃ (η θ : ℝ → ℝ) (K : ℝ), sma_Eta η θ K := by
  set θ : ℝ → ℝ := fun t => Real.smoothTransition (2 - t) with hθ
  have cθ : ContDiff ℝ 2 θ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have lo : ∀ t ≤ 1, θ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  have hi : ∀ t, 2 ≤ t → θ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have anti : ∀ s t, s ≤ t → θ t ≤ θ s := fun s t h => Real.smoothTransition.monotone (by linarith)
  have d1 : ∀ x, HasDerivAt θ (deriv θ x) x := fun x => (cθ.differentiable (by norm_num) x).hasDerivAt
  have cd : ContDiff ℝ 1 (deriv θ) := by
    have : ContDiff ℝ (1 + 1) θ := by norm_num; exact cθ
    exact ((contDiff_succ_iff_deriv).1 this).2.2
  have d2 : ∀ x, HasDerivAt (deriv θ) (deriv (deriv θ) x) x := fun x => (cd.differentiable (by norm_num) x).hasDerivAt
  have c2 : Continuous (deriv (deriv θ)) := cd.continuous_deriv (by norm_num)
  have loE : ∀ x < 1, θ =ᶠ[nhds x] fun _ => 1 := fun x hx => by filter_upwards [Iio_mem_nhds hx] with y hy using lo y (le_of_lt hy)
  have hiE : ∀ x > 2, θ =ᶠ[nhds x] fun _ => 0 := fun x hx => by filter_upwards [Ioi_mem_nhds hx] with y hy using hi y (le_of_lt hy)
  have a1 : ∀ x < 1, deriv θ x = 0 := fun x hx => by rw [(loE x hx).deriv_eq]; simp
  have a2 : ∀ x > 2, deriv θ x = 0 := fun x hx => by rw [(hiE x hx).deriv_eq]; simp
  have b1 : ∀ x < 1, deriv (deriv θ) x = 0 := fun x hx => by
    have : deriv θ =ᶠ[nhds x] fun _ => 0 := by filter_upwards [Iio_mem_nhds hx] with y hy using a1 y hy
    rw [this.deriv_eq]; simp
  have b2 : ∀ x > 2, deriv (deriv θ) x = 0 := fun x hx => by
    have : deriv θ =ᶠ[nhds x] fun _ => 0 := by filter_upwards [Ioi_mem_nhds hx] with y hy using a2 y hy
    rw [this.deriv_eq]; simp
  obtain ⟨K1, k1, L1⟩ := sma_lip d1 cd.continuous a1 a2
  obtain ⟨K2, k2, L2⟩ := sma_lip d2 c2 b1 b2
  set η : ℝ → ℝ := fun t => ∫ x in (0:ℝ)..t, θ x with hη
  have dη : ∀ x, HasDerivAt η (θ x) x := fun x => intervalIntegral.integral_hasDerivAt_right (cθ.continuous.intervalIntegrable _ _)
    (cθ.continuous.stronglyMeasurableAtFilter _ _) cθ.continuous.continuousAt
  have η0 : η 0 = 0 := by simp [hη]
  set K := 1 + K1 + K2 with hK
  refine ⟨η, θ, K, by linarith, fun t ht => ⟨?_, lo t ht⟩, fun t ht => ⟨?_, hi t ht⟩, fun t => Real.smoothTransition.nonneg _, fun t => Real.smoothTransition.le_one _, fun s t => ?_, fun s D => ?_, fun s D s' D' => ?_, fun s t => ?_⟩
  · have : ∫ x in (0:ℝ)..t, θ x = ∫ x in (0:ℝ)..t, (1:ℝ) := intervalIntegral.integral_congr fun x hx => lo x (by
      rcases mem_uIcc.1 hx with h | h <;> linarith [h.1, h.2])
    simp only [hη]; rw [this]; simp
  · have h := sma_mv dη (C := 0) (a := 2) (b := t) fun x hx => by
      rw [uIcc_of_le ht] at hx; rw [hi x hx.1, abs_zero]
    rw [zero_mul] at h
    linarith [abs_eq_zero.1 (le_antisymm h (abs_nonneg _))]
  · have hd : ∀ x, HasDerivAt (fun r => η r - θ s * r) (θ x - θ s) x := fun x => ((dη x).sub ((hasDerivAt_id x).const_mul (θ s))).congr_deriv (by simp)
    have cc : Continuous (fun r => η r - θ s * r) := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
    have : η t - θ s * t ≤ η s - θ s * s := by
      rcases le_total s t with h | h
      · refine (antitoneOn_of_deriv_nonpos (convex_Icc s t) cc.continuousOn (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
        rw [interior_Icc] at hx; rw [(hd x).deriv]; linarith [anti s x hx.1.le]
      · refine (monotoneOn_of_deriv_nonneg (convex_Icc t s) cc.continuousOn (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
        rw [interior_Icc] at hx; rw [(hd x).deriv]; linarith [anti x s hx.2.le]
    linarith
  · refine (sma_tay0 dη k1 L1 s D).trans ?_
    gcongr; linarith
  · have e1 := sma_tay dη k1 L1 s' D D'
    have hd : ∀ x, HasDerivAt (fun r => η (r + D) - η r - θ r * D) (θ (x + D) - θ x - deriv θ x * D) x := fun x =>
      ((HasDerivAt.comp_add_const x D (dη (x + D))).sub (dη x)).sub ((d1 x).mul_const D)
    have e2 := sma_mv hd (C := K2 * D ^ 2) (a := s') (b := s) fun x _ => sma_tay0 d1 k2 L2 x D
    have h1 : K1 * (|D| + |D'|) * |D - D'| ≤ K * (|D| + |D'|) * |D - D'| := by gcongr; linarith
    have h2 : K2 * D ^ 2 * |s - s'| ≤ K * D ^ 2 * |s - s'| := by gcongr; linarith
    calc _ ≤ |(η (s' + D) - η s' - θ s' * D) - (η (s' + D') - η s' - θ s' * D')| + |(η (s + D) - η s - θ s * D) - (η (s' + D) - η s' - θ s' * D)| := by
          refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _); ring
      _ ≤ _ := by linarith
  · refine (L1 s t).trans ?_
    gcongr; linarith

/-- `p t = η t - t θ t` is Lipschitz, and vanishes for `t ≤ 1`. -/
lemma sma_Eta.p {η θ : ℝ → ℝ} {K : ℝ} (H : sma_Eta η θ K) {s t : ℝ} (s0 : 0 ≤ s) (t0 : 0 ≤ t) : |(η s - s * θ s) - (η t - t * θ t)| ≤ 4 * K * |s - t| := by
  have K1 := H.K1
  wlog hs : s ≤ 2 generalizing s t
  · by_cases ht : t ≤ 2
    · rw [abs_sub_comm, abs_sub_comm s t]; exact this t0 s0 ht
    · rw [(H.hi s (by linarith)).1, (H.hi s (by linarith)).2, (H.hi t (by linarith)).1, (H.hi t (by linarith)).2]
      simp; positivity
  have a := H.conc s t
  have b := H.conc t s
  have q : |η s - η t| ≤ |s - t| := by
    have := H.t0 s; have := H.t0 t; have := H.t1 s; have := H.t1 t
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (by linarith : s - t ≤ 0), abs_le]; constructor <;> nlinarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ s - t), abs_le]; constructor <;> nlinarith
  have r := H.tl s t
  have e : (η s - s * θ s) - (η t - t * θ t) = (η s - η t) - s * (θ s - θ t) - (s - t) * θ t := by ring
  rw [e]
  have h1 : |s * (θ s - θ t)| ≤ 2 * (K * |s - t|) := by rw [abs_mul, abs_of_nonneg s0]; gcongr
  have h2 : |(s - t) * θ t| ≤ |s - t| := by rw [abs_mul, abs_of_nonneg (H.t0 t)]; exact mul_le_of_le_one_right (abs_nonneg _) (H.t1 t)
  have h3 : 1 * |s - t| ≤ K * |s - t| := by gcongr
  calc _ ≤ |η s - η t| + |s * (θ s - θ t)| + |(s - t) * θ t| := (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ _ := by linarith
end Rg
