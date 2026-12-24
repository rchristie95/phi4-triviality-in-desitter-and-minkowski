module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import DSTriviality.OdeGlob
public import DSTriviality.SrcMix

/-!
# Moving a source into the couplings

Couplings `M + s Q` with `Q ≥ 0`, and a source `H(s)` that solves `H' = -Q m(s)`, `m` the means (equation (3.1) of `notes/transport_notes.md`).
`flow`: the solution exists.  `transport_id`: identity (3.2) for the derivative of the logarithm of the generating function.
-/

@[expose] public section

open MeasureTheory Filter Topology Real Metric
open scoped NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour
open LeeYang (one one_nonneg)

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The exponent. -/
noncomputable def ex (M Q : Matrix ι ι ℝ) (s : ℝ) (H φ : ι → ℝ) : ℝ := PhiFour.pair (M + s • Q) φ + lin H φ

lemma pair_add_smul (M Q : Matrix ι ι ℝ) (s : ℝ) (φ : ι → ℝ) : PhiFour.pair (M + s • Q) φ = PhiFour.pair M φ + s * PhiFour.pair Q φ := by
  have e : ∑ x, ∑ y, (M + s • Q) x y * φ x * φ y = ∑ x, ∑ y, M x y * φ x * φ y + s * ∑ x, ∑ y, Q x y * φ x * φ y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  unfold PhiFour.pair
  rw [e]; ring

/-- A bound for the exponent and for its derivative. -/
noncomputable def bE (M Q : Matrix ι ι ℝ) (B : ℝ) (φ : ι → ℝ) : ℝ := |PhiFour.pair M φ| + B * |PhiFour.pair Q φ| + B * one φ

lemma lin_bd {B : ℝ} {H : ι → ℝ} (hH : ∀ x, |H x| ≤ B) (φ : ι → ℝ) : |lin H φ| ≤ B * one φ := by
  unfold lin LeeYang.one
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hH x) (abs_nonneg _)

lemma ex_le (M Q : Matrix ι ι ℝ) {B s : ℝ} (hs : |s| ≤ B) {H : ι → ℝ} (hH : ∀ x, |H x| ≤ B) (φ : ι → ℝ) : ex M Q s H φ ≤ bE M Q B φ := by
  unfold ex bE
  rw [pair_add_smul]
  have h1 := le_abs_self (PhiFour.pair M φ)
  have h2 : s * PhiFour.pair Q φ ≤ B * |PhiFour.pair Q φ| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  have h3 := (le_abs_self _).trans (lin_bd hH φ)
  linarith

lemma tm_exp_bE (M Q : Matrix ι ι ℝ) {B : ℝ} (B0 : 0 ≤ B) : Tm (nsq (ι := ι)) fun φ => exp (bE M Q B φ) := by
  refine ⟨((((measurable_pair M).norm).add ((measurable_pair Q).norm.const_mul B)).add (one_meas.const_mul B)).exp, exp (B * Fintype.card ι),
    ∑ i, ∑ j, |M i j| + B * ∑ i, ∑ j, |Q i j| + B, (exp_pos _).le, by positivity, fun φ => ?_⟩
  rw [abs_of_pos (exp_pos _), ← exp_add]
  refine exp_le_exp.2 ?_
  have h1 := pair_bound M φ
  have h2 := mul_le_mul_of_nonneg_left (pair_bound Q φ) B0
  have h3 := mul_le_mul_of_nonneg_left (one_le φ) B0
  unfold bE
  linarith

lemma ex_meas' (M Q : Matrix ι ι ℝ) (s : ℝ) (H : ι → ℝ) : Measurable (ex M Q s H) := (measurable_pair _).add (lin_meas _)

variable {ρ : Measure ℝ} (hρ : Law ρ)
include hρ

/-- Continuity along a continuous path. -/
lemma num_cont (M Q : Matrix ι ι ℝ) {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) {θ : ℝ → ℝ} (hθ : Continuous θ) {H : ℝ → ι → ℝ} (hH : Continuous H) :
    Continuous fun s => ∫ φ, f φ * exp (ex M Q (θ s) (H s) φ) ∂free ι ρ := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  set B := |θ s| + 1 + ‖H s‖
  have h1 : ∀ᶠ t in 𝓝 s, |θ t| ≤ B := by
    filter_upwards [hθ.abs.continuousAt.eventually_le_const (show |θ s| < B by simp only [B]; linarith [norm_nonneg (H s)])] with t ht using ht
  have h2 : ∀ᶠ t in 𝓝 s, ‖H t‖ ≤ B := by
    filter_upwards [hH.norm.continuousAt.eventually_le_const (show ‖H s‖ < B by simp only [B]; linarith [abs_nonneg (θ s)])] with t ht using ht
  refine continuousAt_of_dominated (bound := fun φ => |f φ| * exp (bE M Q B φ)) (.of_forall fun t => (hf.1.mul (ex_meas' M Q _ _).exp).aestronglyMeasurable) ?_
    (Tm.int (nsq_int hρ) (hf.abs.mul (tm_exp_bE M Q (by positivity)))) (ae_of_all _ fun φ => ?_)
  · filter_upwards [h1, h2] with t a b
    refine ae_of_all _ fun φ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_exp]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (ex_le M Q a (fun x => (norm_le_pi_norm (H t) x).trans b) φ)) (abs_nonneg _)
  · have : Continuous fun t => ex M Q (θ t) (H t) φ := by
      unfold ex lin; simp only [pair_add_smul]
      exact (continuous_const.add (hθ.mul continuous_const)).add (continuous_finsetSum _ fun x _ => ((continuous_apply x).comp hH).mul continuous_const)
    exact (continuous_const.mul this.rexp).continuousAt

/-- The derivative along a differentiable path. -/
lemma num_path (M Q : Matrix ι ι ℝ) {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) {H H' : ℝ → ι → ℝ} {a b B : ℝ} (hd : ∀ s ∈ Set.Ioo a b, HasDerivAt H (H' s) s)
    (b1 : ∀ s ∈ Set.Ioo a b, |s| ≤ B) (b2 : ∀ s ∈ Set.Ioo a b, ‖H s‖ ≤ B) (b3 : ∀ s ∈ Set.Ioo a b, ‖H' s‖ ≤ B) {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    HasDerivAt (fun s => ∫ φ, f φ * exp (ex M Q s (H s) φ) ∂free ι ρ) (∫ φ, f φ * (PhiFour.pair Q φ + lin (H' s) φ) * exp (ex M Q s (H s) φ) ∂free ι ρ) s := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (b1 s hs)
  have tQ : Tm nsq (PhiFour.pair Q : (ι → ℝ) → ℝ) := by
    have := (tm_exp_bE (0 : Matrix ι ι ℝ) Q zero_le_one)
    refine ⟨measurable_pair Q, this.2.choose, this.2.choose_spec.choose, this.2.choose_spec.choose_spec.1, this.2.choose_spec.choose_spec.2.1, fun φ => ?_⟩
    refine le_trans ?_ (this.2.choose_spec.choose_spec.2.2 φ)
    rw [abs_exp]
    have h1 := add_one_le_exp (bE (0 : Matrix ι ι ℝ) Q 1 φ)
    have h2 : |PhiFour.pair Q φ| ≤ bE (0 : Matrix ι ι ℝ) Q 1 φ := by
      unfold bE; linarith [abs_nonneg (PhiFour.pair (0 : Matrix ι ι ℝ) φ), one_nonneg φ]
    linarith
  have t1 : Tm nsq (one : (ι → ℝ) → ℝ) := by
    refine ⟨one_meas, exp (Fintype.card ι), 1, (exp_pos _).le, zero_le_one, fun φ => ?_⟩
    rw [abs_of_nonneg (one_nonneg φ), ← exp_add]
    have := one_le φ
    linarith [add_one_le_exp (Fintype.card ι + 1 * nsq φ)]
  have T := (hf.mul (Tm.add nsq_nonneg tQ.abs (Tm.mul (Tm.const B) t1))).abs.mul (tm_exp_bE M Q B0)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s φ => f φ * exp (ex M Q s (H s) φ)) (F' := fun s φ => f φ * (PhiFour.pair Q φ + lin (H' s) φ) * exp (ex M Q s (H s) φ))
    (bound := fun φ => |f φ * (|PhiFour.pair Q φ| + B * one φ)| * exp (bE M Q B φ))
    (isOpen_Ioo.mem_nhds hs) (.of_forall fun t => (hf.1.mul (ex_meas' M Q _ _).exp).aestronglyMeasurable) ?_
    ((hf.1.mul ((measurable_pair Q).add (lin_meas _))).mul (ex_meas' M Q _ _).exp).aestronglyMeasurable (ae_of_all _ fun φ t ht => ?_) (Tm.int (nsq_int hρ) T) (ae_of_all _ fun φ t ht => ?_)).2
  · refine (Tm.int (nsq_int hρ) (hf.abs.mul (tm_exp_bE M Q B0))).mono' (hf.1.mul (ex_meas' M Q _ _).exp).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_exp]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (ex_le M Q (b1 s hs) (fun x => (norm_le_pi_norm (H s) x).trans (b2 s hs)) φ)) (abs_nonneg _)
  · rw [Real.norm_eq_abs, abs_mul, abs_exp, abs_mul, abs_mul]
    have h1 : |PhiFour.pair Q φ + lin (H' t) φ| ≤ |(|PhiFour.pair Q φ| + B * one φ)| := by
      refine le_trans ((abs_add_le _ _).trans ?_) (le_abs_self _)
      exact add_le_add le_rfl (lin_bd (fun x => (norm_le_pi_norm (H' t) x).trans (b3 t ht)) φ)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (exp_le_exp.2 (ex_le M Q (b1 t ht) (fun x => (norm_le_pi_norm (H t) x).trans (b2 t ht)) φ)) (exp_pos _).le (by positivity)
  · have h1 : HasDerivAt (fun t => ex M Q t (H t) φ) (PhiFour.pair Q φ + lin (H' t) φ) t := by
      unfold ex lin; simp only [pair_add_smul]
      have h2 := (((hasDerivAt_id t).mul_const (PhiFour.pair Q φ)).const_add (PhiFour.pair M φ)).add
        (HasDerivAt.fun_sum fun x (_ : x ∈ Finset.univ) => ((hasDerivAt_pi.1 (hd t ht)) x).mul_const (φ x))
      refine h2.congr_deriv ?_
      rw [one_mul]
    refine (h1.exp.const_mul (f φ)).congr_deriv ?_
    ring

/-! ### Means and covariances along paths -/

lemma st_cont (M Q : Matrix ι ι ℝ) {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) {θ : ℝ → ℝ} (hθ : Continuous θ) {H : ℝ → ι → ℝ} (hH : Continuous H) :
    Continuous fun s => ∫ φ, f φ ∂st ρ (M + θ s • Q) (H s) := by
  have a := num_cont hρ M Q hf hθ hH
  have b := num_cont hρ M Q (Tm.const 1) hθ hH
  simp only [one_mul] at b
  simp only [st_val]
  exact a.div b fun s => (zz_pos hρ (M + θ s • Q) (H s)).ne'

lemma cv_cont (M Q : Matrix ι ι ℝ) (x y : ι) {θ : ℝ → ℝ} (hθ : Continuous θ) {H : ℝ → ι → ℝ} (hH : Continuous H) :
    Continuous fun s => cv (st ρ (M + θ s • Q) (H s)) x y :=
  (st_cont hρ M Q ((tm_coord x).mul (tm_coord y)) hθ hH).sub ((st_cont hρ M Q (tm_coord x) hθ hH).mul (st_cont hρ M Q (tm_coord y) hθ hH))

/-- The expectation of the pair interaction. -/
lemma ev_pair (N Q : Matrix ι ι ℝ) (H : ι → ℝ) :
    ∫ φ, PhiFour.pair Q φ ∂st ρ N H = 1 / 2 * ∑ x, ∑ y, Q x y * (cv (st ρ N H) x y + mn (st ρ N H) x * mn (st ρ N H) y) := by
  have e : ∀ φ : ι → ℝ, PhiFour.pair Q φ = 1 / 2 * ∑ x, ∑ y, Q x y * (φ x * φ y) := fun φ => by
    unfold PhiFour.pair; congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [e]
  have i : ∀ x y, Integrable (fun φ : ι → ℝ => Q x y * (φ x * φ y)) (st ρ N H) := fun x y => (st_int hρ N H ((tm_coord x).mul (tm_coord y))).const_mul _
  rw [integral_const_mul, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => i x y]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => i x y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul]; unfold cv mn; ring

lemma ev_lin (N : Matrix ι ι ℝ) (H k : ι → ℝ) : ∫ φ, lin k φ ∂st ρ N H = ∑ x, k x * mn (st ρ N H) x := by
  have := int_lin hρ N H k (Tm.const 1)
  simp only [one_mul] at this
  exact this

section ferro
variable (h4 : Four ρ)
include h4

/-- The means change at most by the source times the covariance at the lower source. -/
lemma mn_diff {N : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ N x y) {H0 H H' : ι → ℝ} (n0 : ∀ x, 0 ≤ H0 x) (h1 : ∀ x, H0 x ≤ H x) (h2 : ∀ x, H0 x ≤ H' x) (u : ι) :
    |mn (st ρ N H') u - mn (st ρ N H) u| ≤ ∑ z, |H' z - H z| * cv (st ρ N H0) u z := by
  have d := mn_deriv hρ N H (H' - H) u
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s : ℝ => mn (st ρ N (H + s • (H' - H))) u) (C := ∑ z, |H' z - H z| * cv (st ρ N H0) u z)
    (fun s _ => (d s).hasDerivWithinAt) fun s hs => by
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      have g : ∀ x, H0 x ≤ (H + s • (H' - H)) x := fun x => by
        have a := mul_le_mul_of_nonneg_left (h2 x) hs.1
        have b := mul_le_mul_of_nonneg_left (h1 x) (sub_nonneg.2 hs.2.le)
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; linarith
      rw [abs_mul, abs_of_nonneg (cv_nonneg hρ h0 (fun x => (n0 x).trans (g x)) u z), Pi.sub_apply]
      exact mul_le_mul_of_nonneg_left (ghs_cov hρ h4 h0 n0 g u z) (abs_nonneg _)
  simpa using this

variable {M Q : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ M x y) (Q0 : ∀ x y, 0 ≤ Q x y) {τ : ℝ} (t0 : 0 ≤ τ) {H0 : ι → ℝ} (n0 : ∀ x, 0 ≤ H0 x)
include h0 Q0

omit hρ h4 in
lemma off_nonneg {s : ℝ} (hs : 0 ≤ s) : ∀ x y, x ≠ y → 0 ≤ (M + s • Q) x y := fun x y h => by
  have := mul_nonneg hs (Q0 x y)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linarith [h0 x y h]

include t0 n0
/-- **The flow (3.1).** -/
theorem flow : ∃ H : ℝ → ι → ℝ, H τ = H0 ∧ ContinuousOn H (Set.Icc 0 τ) ∧ (∀ s ∈ Set.Icc 0 τ, ∀ x, H0 x ≤ H s x) ∧
    ∀ s ∈ Set.Ioo 0 τ, HasDerivAt H (fun u => -∑ v, Q u v * mn (st ρ (M + s • Q) (H s)) v) s := by
  set c : ℝ → ℝ := fun t => max 0 (min τ (τ - t)) with hc
  have cc : Continuous c := by fun_prop
  have c0 : ∀ t, 0 ≤ c t := fun t => le_max_left _ _
  have c1 : ∀ t, c t ≤ τ := fun t => max_le t0 (min_le_left _ _)
  have c2 : ∀ t ∈ Set.Icc 0 τ, c t = τ - t := fun t ht => by
    simp only [hc]; rw [min_eq_right (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]
  set v : ℝ → (ι → ℝ) → ι → ℝ := fun t x u => ∑ z, Q u z * mn (st ρ (M + c t • Q) fun y => max (x y) (H0 y)) z with hv
  -- a bound for the covariances
  have cC : Continuous fun s : ℝ => ∑ x, ∑ y, cv (st ρ (M + s • Q) H0) x y :=
    continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => cv_cont hρ M Q x y continuous_id continuous_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 τ) cC.continuousOn
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, t0⟩)
  have cb : ∀ t x y, cv (st ρ (M + c t • Q) H0) x y ≤ C := fun t x y => by
    have p : ∀ x y, 0 ≤ cv (st ρ (M + c t • Q) H0) x y := cv_nonneg hρ (off_nonneg h0 Q0 (c0 t)) n0
    refine le_trans ?_ ((le_abs_self _).trans (hC (c t) ⟨c0 t, c1 t⟩))
    exact (Finset.single_le_sum (f := fun y => cv (st ρ (M + c t • Q) H0) x y) (fun y _ => p x y) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (f := fun x => ∑ y, cv (st ρ (M + c t • Q) H0) x y) (fun x _ => Finset.sum_nonneg fun y _ => p x y) (Finset.mem_univ x))
  set Λ : ℝ≥0 := ⟨(∑ u, ∑ z, Q u z) * (Fintype.card ι * C), mul_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun z _ => Q0 u z) (by positivity)⟩ with hΛ
  have lip : ∀ t, LipschitzWith Λ (v t) := fun t => LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg Λ.2 (norm_nonneg _))).2 fun u => ?_
    have m : ∀ z, |mn (st ρ (M + c t • Q) fun k => max (x k) (H0 k)) z - mn (st ρ (M + c t • Q) fun k => max (y k) (H0 k)) z| ≤ Fintype.card ι * C * ‖x - y‖ := fun z => by
      refine (mn_diff hρ h4 (off_nonneg h0 Q0 (c0 t)) n0 (fun k => le_max_right _ _) (fun k => le_max_right _ _) z).trans ?_
      calc _ ≤ ∑ _k : ι, ‖x - y‖ * C := Finset.sum_le_sum fun k _ =>
            mul_le_mul ((abs_max_sub_max_le_abs _ _ _).trans (norm_le_pi_norm (x - y) k)) (cb t z k) (cv_nonneg hρ (off_nonneg h0 Q0 (c0 t)) n0 z k) (norm_nonneg _)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    change |∑ z, Q u z * _ - ∑ z, Q u z * _| ≤ _
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ z, Q u z * (Fintype.card ι * C * ‖x - y‖) := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg (Q0 u z)]; exact mul_le_mul_of_nonneg_left (m z) (Q0 u z))
      _ = (∑ z, Q u z) * (Fintype.card ι * C * ‖x - y‖) := by rw [Finset.sum_mul]
      _ ≤ (∑ u, ∑ z, Q u z) * (Fintype.card ι * C * ‖x - y‖) := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun u => ∑ z, Q u z) (fun u _ => Finset.sum_nonneg fun z _ => Q0 u z) (Finset.mem_univ u)) (by positivity)
      _ = _ := by rw [hΛ]; simp only; ring
  have vc : ∀ x, Continuous fun t => v t x := fun x => continuous_pi fun u =>
    continuous_finsetSum _ fun z _ => continuous_const.mul (st_cont hρ M Q (tm_coord z) cc continuous_const)
  obtain ⟨P, P0, hP⟩ := ode_global lip vc t0 H0
  -- the solution stays above `H0`
  have ge : ∀ t ∈ Set.Icc 0 τ, ∀ x, H0 x ≤ P t x := fun t ht x => by
    have d : ∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt (fun t => P t x) (v t (P t) x) (Set.Icc 0 τ) t := fun t ht => (hasDerivWithinAt_pi.1 (hP t ht)) x
    have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ) (fun t ht => (d t ht).continuousWithinAt) (fun t ht => (d t (interior_subset ht)).mono interior_subset)
      (fun t _ => Finset.sum_nonneg fun z _ => mul_nonneg (Q0 x z) (mn_nonneg hρ (off_nonneg h0 Q0 (c0 t)) (fun k => (n0 k).trans (le_max_right _ _)) z)) (Set.left_mem_Icc.2 t0) ht ht.1
    simpa only [P0] using this
  have im : ∀ s ∈ Set.Icc 0 τ, τ - s ∈ Set.Icc 0 τ := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun s => P (τ - s), by simp only [sub_self, P0], ?_, fun s hs => ge _ (im s hs), fun s hs => ?_⟩
  · exact ContinuousOn.comp (t := Set.Icc 0 τ) (fun t ht => (hP t ht).continuousWithinAt) (by fun_prop) im
  · have i : τ - s ∈ Set.Ioo 0 τ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have d := (hP _ (Set.Ioo_subset_Icc_self i)).hasDerivAt (Icc_mem_nhds i.1 i.2)
    have d2 := d.scomp s ((hasDerivAt_id s).const_sub τ)
    refine d2.congr_deriv ?_
    ext u
    have mx : (fun y => max (P (τ - s) y) (H0 y)) = P (τ - s) := funext fun y => max_eq_left (ge _ (Set.Ioo_subset_Icc_self i) y)
    simp only [hv, Pi.smul_apply, smul_eq_mul, mx, c2 _ (Set.Ioo_subset_Icc_self i), sub_sub_cancel]
    ring

end ferro

end DSTriviality.Src
