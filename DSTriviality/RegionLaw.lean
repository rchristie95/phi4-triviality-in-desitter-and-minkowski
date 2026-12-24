module

public import DSTriviality.RegionSph
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# From characteristic functions to all test functions

`gauss_exp`: `⟨exp (h, φ)⟩ ≤ exp ⟨(h, φ)²⟩` for `h ≥ 0`.
`wk_exp`: weak convergence and bounds on exponential moments give the convergence of the integrals of all continuous functions of exponential growth.
`muL κ` is the probability measure with the density of `meanL κ`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace DSTriviality.PhiFour

open Src (lin)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ}

/-- Exponential moments from the second moment. -/
lemma gauss_exp (hl : ∀ i, 0 < lam i) {K : Matrix ι ι ℝ} (hK : EntryNonneg K) {h : ι → ℝ} (h0 : ∀ x, 0 ≤ h x) :
    avg lam b K (fun φ => Real.exp (lin h φ)) ≤ Real.exp (avg lam b K fun φ => lin h φ ^ 2) := by
  set T := avg lam b K fun φ => lin h φ ^ 2 with hT
  have T0 : 0 ≤ T := avg_nonneg' hl K fun φ => sq_nonneg _
  have d := fun s => log_ZH (b := b) (K := K) hl 0 h s
  set F : ℝ → ℝ := fun s => Real.log (ZH lam b K (0 + s • h)) with hF
  have cF : Continuous F := continuous_iff_continuousAt.2 fun t => (d t).continuousAt
  obtain ⟨s, ⟨s0, s1⟩, hs⟩ := exists_hasDerivAt_eq_slope F _ zero_lt_one cF.continuousOn fun t _ => d t
  have bd : ∑ z, h z * mH lam b K (0 + s • h) z ≤ T := by
    calc _ ≤ ∑ z, h z * mf lam b K h z := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (by
          have m := mH_le (b := b) hl (K := K) (h := 0 + s • h) (fun x y _ => hK x y) (fun x => by simpa using mul_nonneg s0.le (h0 x)) z
          refine m.trans (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (S2_nonneg hl hK z x))
          simp only [zero_add, Pi.smul_apply, smul_eq_mul]
          exact mul_le_of_le_one_left (h0 x) s1.le) (h0 z)
      _ = T := (sq_sum hl K h).symm
  rw [hs, sub_zero, div_one] at bd
  simp only [hF, one_smul, zero_smul, add_zero, zero_add] at bd
  have z0 : ZH lam b K 0 = ∫ φ, weight lam b K φ := by unfold ZH; simp [lin]
  have p0 := part_pos (b := b) hl K
  have e : avg lam b K (fun φ => Real.exp (lin h φ)) = ZH lam b K h / ∫ φ, weight lam b K φ := rfl
  rw [e, div_le_iff₀ p0]
  have := Real.exp_le_exp.2 (sub_le_iff_le_add.1 bd)
  rwa [Real.exp_add, Real.exp_log (ZH_pos hl _), z0, Real.exp_log p0] at this

/-- The same with the absolute value. -/
lemma gauss_abs (hl : ∀ i, 0 < lam i) {K : Matrix ι ι ℝ} (hK : EntryNonneg K) {h : ι → ℝ} (h0 : ∀ x, 0 ≤ h x) {c : ℝ} (c0 : 0 ≤ c) :
    avg lam b K (fun φ => Real.exp (c * |lin h φ|)) ≤ 2 * Real.exp (c ^ 2 * avg lam b K fun φ => lin h φ ^ 2) := by
  have g := gauss_exp (b := b) hl hK (h := c • h) fun x => mul_nonneg c0 (h0 x)
  simp only [Src.lin_smul, mul_pow, avg_smul'] at g
  have t : ∀ s, Tame fun φ : ι → ℝ => Real.exp (s * lin h φ) := tame_exps h
  have o : avg lam b K (fun φ => Real.exp (c * lin h φ) - Real.exp (-c * lin h φ)) = 0 := avg_odd lam b K fun φ => by
    have : lin h (-φ) = -lin h φ := by unfold lin; simp
    rw [this]; ring_nf
  rw [avg_sub' hl _ (t c) (t (-c))] at o
  have m := avg_mono' (b := b) hl K (tame_expl h c) ((t c).add (t (-c))) fun φ => by
    rcases abs_cases (lin h φ) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · linarith [Real.exp_pos (-c * lin h φ)]
    · rw [show c * -lin h φ = -c * lin h φ by ring]; linarith [Real.exp_pos (c * lin h φ)]
  rw [avg_add' hl _ (t c) (t (-c))] at m
  linarith

/-- Two linear functions that are close have close averages of `cos`. -/
lemma cos_close (hl : ∀ i, 0 < lam i) (K : Matrix ι ι ℝ) (h k : ι → ℝ) {δ : ℝ} (δ0 : 0 < δ) :
    |avg lam b K (fun φ => Real.cos (lin h φ)) - avg lam b K fun φ => Real.cos (lin k φ)| ≤ avg lam b K (fun φ => lin (h - k) φ ^ 2) / δ + δ := by
  have tc : ∀ h : ι → ℝ, Tame fun φ => Real.cos (lin h φ) := fun h => tame_bd (by fun_prop) fun φ => Real.abs_cos_le_one _
  have ts : Tame fun φ => 1 / δ * lin (h - k) φ ^ 2 + δ := ((Tame.const _).mul (tame_npow hl (tame_ln _) 2)).add (.const δ)
  have p : ∀ φ, |Real.cos (lin h φ) - Real.cos (lin k φ)| ≤ 1 / δ * lin (h - k) φ ^ 2 + δ := fun φ => by
    have e : lin (h - k) φ = lin h φ - lin k φ := by unfold lin; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by rw [Pi.sub_apply]; ring
    have c := Real.abs_cos_sub_cos_le (lin h φ) (lin k φ)
    rw [← e] at c
    refine c.trans ?_
    set y := lin (h - k) φ
    rw [one_div_mul_eq_div, div_add' _ _ _ δ0.ne', le_div_iff₀ δ0]
    nlinarith [sq_nonneg (|y| - δ), sq_abs y, abs_nonneg y, sq_nonneg (|y|)]
  have v : avg lam b K (fun φ => 1 / δ * lin (h - k) φ ^ 2 + δ) = avg lam b K (fun φ => lin (h - k) φ ^ 2) / δ + δ := by
    rw [avg_add' hl K ((Tame.const _).mul (tame_npow hl (tame_ln _) 2)) (.const δ), avg_smul', one_div_mul_eq_div]
    congr 1
    have := avg_smul' (lam := lam) (b := b) (K := K) δ fun _ => 1
    simpa only [mul_one, avg_one hl] using this
  have td : Tame fun φ => Real.cos (lin h φ) - Real.cos (lin k φ) := by simpa only [neg_one_mul, sub_eq_add_neg] using (tc h).add ((Tame.const (-1)).mul (tc k))
  rw [← v, ← avg_sub' hl K (tc h) (tc k)]
  have a1 := avg_mono' (b := b) hl K td ts fun φ => (le_abs_self _).trans (p φ)
  have a2 := avg_mono' (b := b) hl K ((Tame.const (-1)).mul td) ts fun φ => by rw [neg_one_mul]; exact (neg_le_abs _).trans (p φ)
  rw [avg_smul', neg_one_mul] at a2
  exact abs_le.2 ⟨by linarith, a1⟩

end DSTriviality.PhiFour

namespace FlatTriviality

open DSTriviality QuarticLaw
open DSTriviality.PhiFour (q_int q_tot)

/-- Weak convergence with exponential moments. -/
lemma wk_exp {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} (h : Tendsto μ atTop (𝓝 ν))
    (hμ : ∀ c : ℝ, ∃ K : ℝ, ∀ᶠ n in atTop, Integrable (fun y : ℝ => Real.exp (c * |y|)) (μ n : Measure ℝ) ∧ ∫ y, Real.exp (c * |y|) ∂(μ n : Measure ℝ) ≤ K) (hν : ∀ c : ℝ, Integrable (fun y : ℝ => Real.exp (c * |y|)) (ν : Measure ℝ))
    {f : ℝ → ℝ} (cf : Continuous f) {C c : ℝ} (hf : ∀ y, |f y| ≤ C * Real.exp (c * |y|)) : Tendsto (fun n => ∫ y, f y ∂(μ n : Measure ℝ)) atTop (𝓝 (∫ y, f y ∂(ν : Measure ℝ))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h
  obtain ⟨K, hK⟩ := hμ (2 * c)
  set K' := max K (∫ y, Real.exp (2 * c * |y|) ∂(ν : Measure ℝ)) with hK'
  -- truncation
  have trunc : ∀ M : ℝ, 0 < M → ∀ m : ProbabilityMeasure ℝ, Integrable (fun y : ℝ => Real.exp (2 * c * |y|)) (m : Measure ℝ) → ∫ y, Real.exp (2 * c * |y|) ∂(m : Measure ℝ) ≤ K' →
      |∫ y, f y ∂(m : Measure ℝ) - ∫ y, max (-M) (min M (f y)) ∂(m : Measure ℝ)| ≤ C ^ 2 * K' / M := fun M M0 m im bm => by
    have sq : ∀ y, f y ^ 2 ≤ C ^ 2 * Real.exp (2 * c * |y|) := fun y => by
      have := pow_le_pow_left₀ (abs_nonneg _) (hf y) 2
      rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at this
      refine this.trans (le_of_eq ?_); congr 2; push_cast; ring
    have g1 : Integrable (fun y => max (-M) (min M (f y))) (m : Measure ℝ) := by
      refine Integrable.of_bound (C := M) (by fun_prop) (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have f1 : Integrable f (m : Measure ℝ) := by
      refine ((im.const_mul (C ^ 2)).add (integrable_const (1:ℝ))).mono' cf.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs]
      have := sq y; have := sq_abs (f y)
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (|f y| - 1), abs_nonneg (f y)]
    rw [← integral_sub f1 g1]
    have nb : ∀ y, ‖f y - max (-M) (min M (f y))‖ ≤ C ^ 2 / M * Real.exp (2 * c * |y|) := fun y => ?_
    refine (norm_integral_le_of_norm_le (im.const_mul (C ^ 2 / M)) (ae_of_all _ nb)).trans ?_
    swap
    · rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ M0]
      refine le_trans ?_ (sq y)
      rcases le_total |f y| M with hy | hy
      · obtain ⟨h1, h2⟩ := abs_le.1 hy
        rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero, zero_mul]; exact sq_nonneg _
      · have : |f y - max (-M) (min M (f y))| ≤ |f y| := by
          rcases abs_cases (f y) with ⟨e, h0⟩ | ⟨e, h0⟩
          · rw [e] at hy ⊢
            rw [min_eq_left hy, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [e] at hy ⊢
            rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; linarith
        rw [← sq_abs (f y), pow_two]
        exact mul_le_mul this hy M0.le (abs_nonneg _)
    · rw [integral_const_mul, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bm (sq_nonneg C)) M0.le
  have K0 : 0 ≤ K' := le_trans (integral_nonneg fun y => (Real.exp_pos _).le) (le_max_right _ _)
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  set M := 4 * (C ^ 2 * K' + 1) / ε with hM
  have M0 : 0 < M := by positivity
  have small : C ^ 2 * K' / M ≤ ε / 4 := by
    rw [div_le_iff₀ M0, hM]; field_simp; linarith
  have hb := h (BoundedContinuousFunction.ofNormedAddCommGroup (fun y => max (-M) (min M (f y))) (by fun_prop) M fun y => by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  filter_upwards [hK, Metric.tendsto_nhds.1 hb (ε / 4) (by positivity)] with n h1 h2
  have t1 := trunc M M0 (μ n) h1.1 (h1.2.trans (le_max_left _ _))
  have t2 := trunc M M0 ν (hν _) (le_max_right _ _)
  rw [Real.dist_eq] at h2 ⊢
  change |∫ y, max (-M) (min M (f y)) ∂(μ n : Measure ℝ) - ∫ y, max (-M) (min M (f y)) ∂(ν : Measure ℝ)| < _ at h2
  have t1 := abs_le.1 (t1.trans small); have t2 := abs_le.1 (t2.trans small); have h2 := abs_lt.1 h2
  rw [abs_lt]; constructor <;> linarith

/-- Lévy's theorem, with real and imaginary part. -/
lemma wk_trig {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} (hc : ∀ t : ℝ, Tendsto (fun n => ∫ y, Real.cos (t * y) ∂(μ n : Measure ℝ)) atTop (𝓝 (∫ y, Real.cos (t * y) ∂(ν : Measure ℝ))))
    (hs : ∀ t : ℝ, Tendsto (fun n => ∫ y, Real.sin (t * y) ∂(μ n : Measure ℝ)) atTop (𝓝 (∫ y, Real.sin (t * y) ∂(ν : Measure ℝ)))) : Tendsto μ atTop (𝓝 ν) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  have e : ∀ m : ProbabilityMeasure ℝ, charFun (m : Measure ℝ) t = ((∫ y, Real.cos (t * y) ∂(m : Measure ℝ) : ℝ) : ℂ) + ((∫ y, Real.sin (t * y) ∂(m : Measure ℝ) : ℝ) : ℂ) * Complex.I := fun m => by
    rw [charFun_apply_real, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    · exact Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun y => by rw [Complex.norm_real]; exact Real.abs_cos_le_one _)
    · exact (Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun y => by rw [Complex.norm_real]; exact Real.abs_sin_le_one _)).mul_const _
  simp only [e]
  exact ((Complex.continuous_ofReal.tendsto _).comp (hc t)).add (((Complex.continuous_ofReal.tendsto _).comp (hs t)).mul_const _)

/-- The measure with the density `quartL κ`. -/
noncomputable def muL (κ : ℝ) : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (quartL κ y / ∫ y, quartL κ y)

lemma quartL_q (κ : ℝ) : quartL κ = q I4 (κ * I4) := by
  ext y; unfold quartL q; rw [vol_val]; congr 1; ring

lemma muL_int (κ : ℝ) (f : ℝ → ℝ) : ∫ y, f y ∂muL κ = meanL κ f := by
  have p : ∀ y, 0 ≤ quartL κ y / ∫ y, quartL κ y := fun y => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
  unfold muL meanL
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold quartL; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (p y), smul_eq_mul]; ring

lemma muL_exp (κ c : ℝ) : Integrable (fun y : ℝ => Real.exp (c * |y|)) (muL κ) := by
  have p : ∀ y, 0 ≤ quartL κ y / ∫ y, quartL κ y := fun y => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
  unfold muL
  rw [integrable_withDensity_iff_integrable_smul' (by unfold quartL; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have := (q_int I4_pos (κ * I4) (f := fun y => Real.exp (c * |y|)) (by fun_prop) (C := 1) (g := |c|) ⟨zero_le_one, abs_nonneg _, fun y => by
    rw [abs_of_pos (Real.exp_pos _), one_mul]
    have k1 : c * |y| ≤ |c| * |y| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    rcases abs_cases y with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h] at k1 ⊢
      exact (Real.exp_le_exp.2 k1).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [h] at k1 ⊢
      exact (Real.exp_le_exp.2 (k1.trans (le_of_eq (by ring)))).trans (le_add_of_nonneg_left (Real.exp_pos _).le)⟩).div_const (∫ y, quartL κ y)
  refine this.congr (ae_of_all _ fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (p y), smul_eq_mul, ← quartL_q]; ring

instance (κ : ℝ) : IsProbabilityMeasure (muL κ) := by
  have h := muL_int κ fun _ => 1
  have Z : 0 < ∫ y, quartL κ y := by rw [quartL_q]; exact q_tot I4_pos _
  have m1 : meanL κ (fun _ => 1) = 1 := by unfold meanL; simp only [one_mul]; exact div_self Z.ne'
  have i : Integrable (fun _ : ℝ => (1:ℝ)) (muL κ) := by simpa using muL_exp κ 0
  have fin : IsFiniteMeasure (muL κ) := (integrable_const_iff.1 i).resolve_left one_ne_zero
  rw [m1, integral_const, smul_eq_mul, mul_one] at h
  exact ⟨by rw [← ENNReal.ofReal_one, ← h, ofReal_measureReal]⟩

end FlatTriviality
