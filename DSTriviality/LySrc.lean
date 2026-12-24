module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import DSTriviality.CxTools
public import DSTriviality.GhsMono

/-!
# Lee and Yang: no zeros for complex sources with positive real part

`Zc μ h = ∫ exp(∑ h_x φ_x) dμ` for complex `h`.  For `φ⁴` and Ising spins with non-negative couplings between different sites, `Zc ≠ 0` if `Re h_x > 0` for all `x`.
For `φ⁴` this is the induction of `LeeYang.lean`, with complex sources, followed by a limit (`ne_zero_of_lim`).  Ising spins are a limit of `φ⁴` spins.
-/

@[expose] public section

open MeasureTheory Filter Topology Complex
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∑ h_x φ_x` for complex `h`. -/
def cl (h : ι → ℂ) (φ : ι → ℝ) : ℂ := ∑ i, h i * (φ i : ℂ)

@[fun_prop] lemma cl_cont (h : ι → ℂ) : Continuous (cl h) := by unfold cl; fun_prop

lemma cl_re (h : ι → ℂ) (φ : ι → ℝ) : (cl h φ).re = lin (fun i => (h i).re) φ := by
  unfold cl lin; rw [re_sum]; exact Finset.sum_congr rfl fun i _ => by rw [re_mul_ofReal]

lemma cl_im (h : ι → ℂ) (φ : ι → ℝ) : (cl h φ).im = lin (fun i => (h i).im) φ := by
  unfold cl lin; rw [im_sum]; exact Finset.sum_congr rfl fun i _ => by rw [im_mul_ofReal]

lemma cl_add (h k : ι → ℂ) (φ : ι → ℝ) : cl (h + k) φ = cl h φ + cl k φ := by simp only [cl, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma cl_smul (w : ℂ) (k : ι → ℂ) (φ : ι → ℝ) : cl (w • k) φ = w * cl k φ := by simp only [cl, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma cl_real (h φ : ι → ℝ) : cl (fun i => (h i : ℂ)) φ = (lin h φ : ℂ) := by unfold cl lin; push_cast; rfl

open LeeYang (one one_nonneg abs_le_one)

lemma norm_cl (h : ι → ℂ) (φ : ι → ℝ) : ‖cl h φ‖ ≤ (∑ i, ‖h i‖) * one φ := by
  unfold cl
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_le_one φ i) (norm_nonneg _)

lemma lin_one (h φ : ι → ℝ) : |lin h φ| ≤ (∑ i, |h i|) * one φ := by
  unfold lin
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le_one φ i) (abs_nonneg _)

lemma one_meas : Measurable (one (ι := ι)) := by unfold one; fun_prop

/-- The Laplace transform of `μ` at a complex source. -/
noncomputable def Zc (μ : Measure (ι → ℝ)) (h : ι → ℂ) : ℂ := ∫ φ, cexp (cl h φ) ∂μ

section
variable {μ : Measure (ι → ℝ)} (g : ∀ c : ℝ, Integrable (fun φ => Real.exp (c * one φ)) μ)
include g

omit g in
lemma tm_exp_norm {c : ℝ} (c0 : 0 ≤ c) (h : ι → ℂ) : Tm (one (ι := ι)) fun φ => Real.exp (c * ‖cl h φ‖) :=
  Tm.exp ((cl_cont h).norm.measurable.const_mul c) (c := c * ∑ i, ‖h i‖) (by positivity) fun φ => by
    have := mul_le_mul_of_nonneg_left (norm_cl h φ) c0
    linarith

lemma cl_int1 (h : ι → ℂ) : Integrable (fun φ => cexp (cl h φ)) μ := by
  refine (Tm.int g (tm_exp_norm zero_le_one h)).mono' (cl_cont h).cexp.aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [norm_exp, one_mul]
  exact Real.exp_le_exp.2 (re_le_norm _)

/-- **Analyticity along complex lines.** -/
lemma Zc_deriv (x y : ι → ℂ) (w : ℂ) : HasDerivAt (fun w : ℂ => Zc μ (x + w • y)) (∫ φ, cl y φ * cexp (cl (x + w • y) φ) ∂μ) w := by
  have e : ∀ (t : ℂ) φ, cl (x + t • y) φ = cl x φ + t * cl y φ := fun t φ => by rw [cl_add, cl_smul]
  have B := Tm.int g ((tm_exp_norm zero_le_one x).mul (tm_exp_norm (by positivity : 0 ≤ ‖w‖ + 2) y))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (w : ℂ) φ => cexp (cl (x + w • y) φ)) (F' := fun (w : ℂ) φ => cl y φ * cexp (cl (x + w • y) φ))
    (Metric.ball_mem_nhds w one_pos) (Eventually.of_forall fun t => (cl_cont _).cexp.aestronglyMeasurable) (cl_int1 g _)
    (((cl_cont y).mul (cl_cont _).cexp).aestronglyMeasurable) (ae_of_all _ fun φ t ht => ?_) B (ae_of_all _ fun φ t _ => ?_)).2
  · have h1 : ‖t‖ ≤ ‖w‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at ht
      have := norm_sub_norm_le t w; linarith
    have h2 : ‖cl y φ‖ ≤ Real.exp ‖cl y φ‖ := (by linarith [Real.add_one_le_exp ‖cl y φ‖])
    rw [norm_mul, e, norm_exp, one_mul]
    have h3 : (cl x φ + t * cl y φ).re ≤ ‖cl x φ‖ + (‖w‖ + 1) * ‖cl y φ‖ := by
      refine (re_le_norm _).trans ((norm_add_le _ _).trans ?_)
      rw [norm_mul]
      have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (cl y φ)); linarith
    refine (mul_le_mul h2 (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · simp only [e]
    have := (((hasDerivAt_id t).mul_const (cl y φ)).const_add (cl x φ)).cexp
    refine this.congr_deriv ?_
    simp only [id]; ring

lemma Zc_diff (x y : ι → ℂ) : Differentiable ℂ fun w : ℂ => Zc μ (x + w • y) := fun w => (Zc_deriv g x y w).differentiableAt

lemma Zc_norm (h : ι → ℂ) : ‖Zc μ h‖ ≤ ∫ φ, Real.exp (lin (fun i => (h i).re) φ) ∂μ := by
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun φ => ?_))
  simp only [norm_exp, cl_re]

lemma Zc_real (h : ι → ℝ) : Zc μ (fun i => (h i : ℂ)) = ((∫ φ, Real.exp (lin h φ) ∂μ : ℝ) : ℂ) := by
  unfold Zc
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun φ => by simp only [cl_real, ofReal_exp])

/-- An identity for real sources that extends to complex sources. -/
lemma Zc_ext {P : (ι → ℂ) → ℂ} (hP : ∀ x y : ι → ℂ, Differentiable ℂ fun w : ℂ => P (x + w • y)) (e : ∀ h : ι → ℝ, Zc μ (fun i => (h i : ℂ)) = P fun i => (h i : ℂ)) (h : ι → ℂ) :
    Zc μ h = P h := by
  set x : ι → ℂ := fun i => ((h i).re : ℂ)
  set y : ι → ℂ := fun i => ((h i).im : ℂ)
  have a1 : AnalyticOnNhd ℂ (fun w : ℂ => Zc μ (x + w • y)) Set.univ := (Zc_diff g x y).differentiableOn.analyticOnNhd isOpen_univ
  have a2 : AnalyticOnNhd ℂ (fun w : ℂ => P (x + w • y)) Set.univ := (hP x y).differentiableOn.analyticOnNhd isOpen_univ
  have fr : ∃ᶠ w in 𝓝[≠] (0:ℂ), Zc μ (x + w • y) = P (x + w • y) := by
    have t : Tendsto (fun n : ℕ => (((1 / ((n:ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (continuous_ofReal.tendsto (0:ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat
        rw [ofReal_zero] at this
        exact this
      · have : (1 / ((n:ℝ) + 1)) ≠ 0 := by positivity
        exact ofReal_ne_zero.2 this
    refine t.frequently (Frequently.of_forall fun n => ?_)
    have := e fun i => (h i).re + 1 / ((n:ℝ) + 1) * (h i).im
    have q : (fun i => (((h i).re + 1 / ((n:ℝ) + 1) * (h i).im : ℝ) : ℂ)) = x + (((1 / ((n:ℝ) + 1) : ℝ)) : ℂ) • y := by
      ext i; simp only [x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rwa [q] at this
  have := a1.eqOn_of_preconnected_of_frequently_eq a2 isPreconnected_univ (Set.mem_univ _) fr (Set.mem_univ I)
  have q : x + I • y = h := by
    ext i; simp only [x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [mul_comm]; exact re_add_im _
  simpa only [q] using this

end

/-- No zeros in the right half-planes. -/
def NZ (μ : Measure (ι → ℝ)) : Prop := ∀ h : ι → ℂ, (∀ i, 0 < (h i).re) → Zc μ h ≠ 0

/-- **Limits.**  If `μ_n` have no zeros, bounded exponential moments, and converge to `μ` on exponentials, then `μ` has no zeros. -/
theorem NZ.lim {μ : ℕ → Measure (ι → ℝ)} {ν : Measure (ι → ℝ)} [NeZero ν] (gν : ∀ c : ℝ, Integrable (fun φ => Real.exp (c * one φ)) ν)
    (g : ∀ᶠ n in atTop, ∀ c : ℝ, Integrable (fun φ => Real.exp (c * one φ)) (μ n)) (nz : ∀ᶠ n in atTop, NZ (μ n))
    (bd : ∀ C : ℝ, ∃ M : ℝ, ∀ᶠ n in atTop, ∀ h : ι → ℝ, (∀ i, |h i| ≤ C) → ∫ φ, Real.exp (lin h φ) ∂μ n ≤ M) (lim : ∀ h : ι → ℂ, Tendsto (fun n => Zc (μ n) h) atTop (𝓝 (Zc ν h))) : NZ ν := by
  intro h hh
  -- a large centre
  have ex : ∃ c : ℝ, 0 < c ∧ ∀ i, ‖h i - c‖ < c := by
    have : ∀ᶠ c : ℝ in atTop, 0 < c ∧ ∀ i, ‖h i - c‖ < c := by
      refine (eventually_gt_atTop 0).and (eventually_all.2 fun i => ?_)
      filter_upwards [eventually_gt_atTop (‖h i‖ ^ 2 / (2 * (h i).re)), eventually_gt_atTop 0] with c hc c0
      rw [div_lt_iff₀ (by have := hh i; positivity)] at hc
      refine lt_of_pow_lt_pow_left₀ 2 c0.le ?_
      rw [← normSq_eq_norm_sq, normSq_apply] at hc ⊢
      simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
      nlinarith
    exact this.exists
  obtain ⟨c, c0, hc⟩ := ex
  -- a radius larger than one
  have ex2 : ∃ R : ℝ, 1 < R ∧ ∀ i, R * ‖h i - c‖ < c := by
    have t : ∀ᶠ R in 𝓝[>] (1:ℝ), ∀ i, R * ‖h i - c‖ < c := eventually_all.2 fun i => by
      have : Tendsto (fun R : ℝ => R * ‖h i - c‖) (𝓝[>] 1) (𝓝 (1 * ‖h i - c‖)) := (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
      exact this.eventually_lt_const (by rw [one_mul]; exact hc i)
    obtain ⟨R, h1, h2⟩ := (t.and self_mem_nhdsWithin).exists
    exact ⟨R, h2, h1⟩
  obtain ⟨R, R1, hR⟩ := ex2
  set x : ι → ℂ := fun _ => (c:ℂ)
  set y : ι → ℂ := fun i => h i - c
  have re : ∀ w ∈ Metric.ball (0:ℂ) R, ∀ i, |(w * y i).re| < c := fun w hw i => by
    refine lt_of_le_of_lt ((abs_re_le_norm _).trans_eq (norm_mul _ _)) (lt_of_le_of_lt ?_ (hR i))
    exact mul_le_mul_of_nonneg_right (by simpa using (mem_ball_zero_iff.1 hw).le) (norm_nonneg _)
  obtain ⟨M, hM⟩ := bd (2 * c)
  have q1 : x + (1:ℂ) • y = h := by ext i; simp [x, y]
  have q0 : x + (0:ℂ) • y = fun _ => ((c:ℝ):ℂ) := by ext i; simp [x]
  refine ne_zero_of_lim (f := fun n w => Zc (μ n) (x + w • y)) (R := R) (M := M) R1 ?_ (a := Zc ν fun _ => ((c:ℝ):ℂ)) ?_ (by simpa only [q0] using lim _) (by simpa only [q1] using lim h)
  · filter_upwards [g, nz, hM] with n gn hn bn
    refine ⟨(Zc_diff gn x y).differentiableOn, fun w hw => hn _ fun i => ?_, fun w hw => (Zc_norm gn _).trans (bn _ fun i => ?_)⟩
    · have := (abs_lt.1 (re w hw i)).1
      simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_re, ofReal_re]; linarith
    · have := abs_lt.1 (re w hw i)
      simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_re, ofReal_re]
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · rw [Zc_real gν]
    refine ofReal_ne_zero.2 (integral_exp_pos ?_).ne'
    refine (gν (∑ _i : ι, |c|)).mono' ((lin_meas _).exp.aestronglyMeasurable) (ae_of_all _ fun φ => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (lin_one _ φ))

/-! ## `φ⁴` spins -/

/-- The measure with density `W`. -/
noncomputable def wd (W : (ι → ℝ) → ℝ) : Measure (ι → ℝ) := volume.withDensity fun φ => ENNReal.ofReal (W φ)

lemma wd_int {W : (ι → ℝ) → ℝ} (W0 : ∀ φ, 0 ≤ W φ) (Wm : Measurable W) (f : (ι → ℝ) → ℂ) : ∫ φ, f φ ∂wd W = ∫ φ, f φ * (W φ : ℂ) := by
  unfold wd
  rw [integral_withDensity_eq_integral_toReal_smul Wm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [ENNReal.toReal_ofReal (W0 φ), real_smul]; ring

lemma wd_intr {W : (ι → ℝ) → ℝ} (W0 : ∀ φ, 0 ≤ W φ) (Wm : Measurable W) (f : (ι → ℝ) → ℝ) : ∫ φ, f φ ∂wd W = ∫ φ, f φ * W φ := by
  unfold wd
  rw [integral_withDensity_eq_integral_toReal_smul Wm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [ENNReal.toReal_ofReal (W0 φ), smul_eq_mul]; ring

lemma wd_integrable {W : (ι → ℝ) → ℝ} (W0 : ∀ φ, 0 ≤ W φ) (Wm : Measurable W) (f : (ι → ℝ) → ℝ) : Integrable f (wd W) ↔ Integrable fun φ => f φ * W φ := by
  unfold wd
  rw [integrable_withDensity_iff_integrable_smul' Wm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun φ => ?_)
  simp only [ENNReal.toReal_ofReal (W0 φ), smul_eq_mul]; ring

lemma one_nsq (c : ℝ) : Integrable fun φ : ι → ℝ => Real.exp (c * one φ) * Real.exp (-nsq φ) := by
  have two : LeeYang.Coer (Matrix.diagonal fun _ : ι => (2:ℝ)) 1 := fun φ => by
    unfold LeeYang.quad
    have : ∀ i, ∑ j, Matrix.diagonal (fun _ : ι => (2:ℝ)) i j * φ i * φ j = 2 * φ i ^ 2 := fun i => by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj]; ring) (by simp), Matrix.diagonal_apply_eq]; ring
    simp only [this, ← Finset.mul_sum]; linarith
  refine (LeeYang.dom_int one_pos two c).congr (ae_of_all _ fun φ => ?_)
  have : LeeYang.quad (Matrix.diagonal fun _ : ι => (2:ℝ)) φ = nsq φ := by
    unfold LeeYang.quad nsq
    have : ∀ i, ∑ j, Matrix.diagonal (fun _ : ι => (2:ℝ)) i j * φ i * φ j = 2 * φ i ^ 2 := fun i => by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj]; ring) (by simp), Matrix.diagonal_apply_eq]; ring
    simp only [this, ← Finset.mul_sum]; ring
  simp only [this]

/-- The property `Good` of `LeeYang.lean` excludes zeros also for complex sources. -/
lemma nz_good {A B : Matrix ι ι ℝ} {f : (ι → ℝ) → ℝ} (f0 : ∀ φ, 0 ≤ f φ) (fm : Measurable f) (hq : LeeYang.Good A B fun φ => (f φ : ℂ))
    (g : ∀ c : ℝ, Integrable (fun φ => Real.exp (c * one φ)) (wd fun φ => f φ * Real.exp (-LeeYang.quad A φ))) : NZ (wd fun φ => f φ * Real.exp (-LeeYang.quad A φ)) := by
  obtain ⟨-, p, np, hp⟩ := hq
  intro h hh
  have Wm : Measurable fun φ => f φ * Real.exp (-LeeYang.quad A φ) := fm.mul (by unfold LeeYang.quad; fun_prop)
  have e := Zc_ext g (P := fun h => MvPolynomial.eval h p * cexp (1 / 2 * ∑ i, ∑ j, (B i j : ℂ) * h i * h j)) (fun x y => by
    have d : ∀ i, Differentiable ℂ fun w : ℂ => (x + w • y) i := fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    refine Differentiable.mul ?_ (Differentiable.cexp ?_)
    · simp only [MvPolynomial.eval_eq']
      refine Differentiable.fun_sum fun m _ => (Differentiable.const_mul ?_ _)
      exact Differentiable.fun_finsetProd fun i _ => (d i).pow _
    · exact Differentiable.const_mul (Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => ((d i).const_mul _).mul (d j)) _) (fun h => by
    have := hp h
    unfold LeeYang.I at this
    unfold Zc
    rw [wd_int (fun φ => mul_nonneg (f0 φ) (Real.exp_pos _).le) Wm]
    have q : (Real.exp (LeeYang.quad B h) : ℂ) = cexp (1 / 2 * ∑ i, ∑ j, (B i j : ℂ) * (h i : ℂ) * (h j : ℂ)) := by
      unfold LeeYang.quad; push_cast; rfl
    dsimp only
    rw [← q, ← this]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only [cl_real]
    unfold LeeYang.ex lin
    push_cast; ring) h
  rw [e]
  exact mul_ne_zero (np h hh) (exp_ne_zero _)

section phi
open LeeYang
variable {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) {J : Matrix ι ι ℝ} (hJ : EntryNonneg J) (sJ : J.IsSymm)
include hl hJ sJ

/-- **No zeros for lattice `φ⁴`.** -/
theorem nz_weight : NZ (wd (weight lam b J)) := by
  obtain ⟨D, D0, hD⟩ := wN_dom (b := b) hl hJ sJ
  have W0 : ∀ φ, 0 ≤ weight lam b J φ := fun φ => (Real.exp_pos _).le
  have Wm : Measurable (weight lam b J) := by unfold weight site PhiFour.pair; fun_prop
  have fm : ∀ N, Measurable (fN lam N) := fun N => by unfold fN; fun_prop
  have fw : ∀ N, Measurable fun φ => fN lam N φ * Real.exp (-LeeYang.quad (AN lam b J N) φ) := fun N => (fm N).mul (by unfold LeeYang.quad; fun_prop)
  have f0 : ∀ N φ, 0 ≤ fN lam N φ := fun N φ => (fN_pos hl hJ sJ N φ).le
  have w0 : ∀ N φ, 0 ≤ fN lam N φ * Real.exp (-LeeYang.quad (AN lam b J N) φ) := fun N φ => mul_nonneg (f0 N φ) (Real.exp_pos _).le
  have DW : ∀ φ, weight lam b J φ ≤ D * Real.exp (-nsq φ) := fun φ => le_of_tendsto (wN_lim hl hJ sJ φ) (hD.mono fun N h => h φ)
  have gW : ∀ c : ℝ, Integrable (fun φ => Real.exp (c * one φ)) (wd (weight lam b J)) := fun c => by
    rw [wd_integrable W0 Wm]
    refine ((one_nsq c).const_mul D).mono' (((one_meas.const_mul c).exp.mul Wm).aestronglyMeasurable) (ae_of_all _ fun φ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (W0 φ))]
    calc _ ≤ Real.exp (c * one φ) * (D * Real.exp (-nsq φ)) := mul_le_mul_of_nonneg_left (DW φ) (Real.exp_pos _).le
      _ = _ := by ring
  have gN : ∀ᶠ N : ℕ in atTop, ∀ c : ℝ, Integrable (fun φ => Real.exp (c * one φ)) (wd fun φ => fN lam N φ * Real.exp (-LeeYang.quad (AN lam b J N) φ)) := by
    filter_upwards [hD] with N h c
    rw [wd_integrable (w0 N) (fw N)]
    refine ((one_nsq c).const_mul D).mono' (((one_meas.const_mul c).exp.mul (fw N)).aestronglyMeasurable) (ae_of_all _ fun φ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (w0 N φ))]
    calc _ ≤ Real.exp (c * one φ) * (D * Real.exp (-nsq φ)) := mul_le_mul_of_nonneg_left (h φ) (Real.exp_pos _).le
      _ = _ := by ring
  have big : ∀ᶠ N : ℕ in atTop, ∀ i, tJ J + 1 ≤ LeeYang.co lam b N i := eventually_all.2 fun i => (co_lim hl hJ sJ i).eventually_ge_atTop _
  have ne : NeZero (wd (weight lam b J)) := ⟨fun k => by
    have h1 := wd_intr W0 Wm fun _ => 1
    rw [k] at h1
    simp only [integral_zero_measure, one_mul] at h1
    exact (part_pos (b := b) hl J).ne h1⟩
  refine NZ.lim (μ := fun N => wd fun φ => fN lam N φ * Real.exp (-LeeYang.quad (AN lam b J N) φ)) gW gN ?_ (fun C => ?_) fun h => ?_
  · filter_upwards [big, gN] with N hN g
    obtain ⟨cA, B, AB, sA, sB, hB, dB⟩ := AN_facts hl hJ sJ hN
    have gd := ((Good.base one_pos cA sB hB dB AB sA).prod one_pos cA sB hB dB (fun i => √(ep lam N i)) N Finset.univ)
    have e : (fun φ : ι → ℝ => (∏ i, ((1 + √(ep lam N i) ^ 2 * φ i ^ 2 : ℝ) : ℂ) ^ N) * 1) = fun φ => ((fN lam N φ : ℝ) : ℂ) := by
      ext φ
      unfold fN
      push_cast
      rw [mul_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      have : √(ep lam N i) ^ 2 = ep lam N i := Real.sq_sqrt (Real.sqrt_nonneg _)
      rw [← Complex.ofReal_pow, this]
    rw [e] at gd
    exact nz_good (f0 N) (fm N) gd g
  · refine ⟨∫ φ : ι → ℝ, D * (Real.exp ((∑ _i : ι, C) * one φ) * Real.exp (-nsq φ)), ?_⟩
    filter_upwards [hD] with N hN h hh
    rw [wd_intr (w0 N) (fw N)]
    refine integral_mono_of_nonneg (ae_of_all _ fun φ : ι → ℝ => mul_nonneg (Real.exp_pos (lin h φ)).le (w0 N φ)) ((one_nsq (∑ _i : ι, C)).const_mul D) (ae_of_all _ fun φ => ?_)
    calc _ ≤ Real.exp ((∑ _i : ι, C) * one φ) * (D * Real.exp (-nsq φ)) := by
          refine mul_le_mul (Real.exp_le_exp.2 (((le_abs_self _).trans (lin_one h φ)).trans ?_)) (hN φ) (w0 N φ) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => hh i) (one_nonneg φ)
      _ = _ := by ring
  · unfold Zc
    simp only [wd_int (w0 _) (fw _), wd_int W0 Wm]
    refine tendsto_integral_filter_of_dominated_convergence (fun φ => D * (Real.exp ((∑ i, ‖h i‖) * one φ) * Real.exp (-nsq φ)))
      (.of_forall fun N => ((cl_cont h).cexp.measurable.mul (fw N).complex_ofReal).aestronglyMeasurable) ?_ ((one_nsq _).const_mul D)
      (ae_of_all _ fun φ => ((continuous_ofReal.tendsto _).comp (wN_lim hl hJ sJ φ)).const_mul _)
    filter_upwards [hD] with N hN
    refine ae_of_all _ fun φ => ?_
    rw [norm_mul, norm_exp, norm_real, Real.norm_eq_abs, abs_of_nonneg (w0 N φ)]
    calc _ ≤ Real.exp ((∑ i, ‖h i‖) * one φ) * (D * Real.exp (-nsq φ)) :=
          mul_le_mul (Real.exp_le_exp.2 ((re_le_norm _).trans (norm_cl h φ))) (hN φ) (w0 N φ) (Real.exp_pos _).le
      _ = _ := by ring

end phi

end DSTriviality.Src
