module

public import DSTriviality.ModeMix
public import DSTriviality.BlockPhi

/-!
# The limit: the average and the other modes

`Sq` is a sequence of finite models with `λ → 0`, `λ X^{3/2} → 0` (`X` a bound for the bubble `G₀²(w,w)`), and a mass near the critical one.  `src_lim`: in the sources of `ModeMix.lean` the law of `ψ(f)` tends to a Gaussian law.
`joint`: `(Y, ψ(f))` has the characteristic function of a pair of independent variables in the limit.
-/

@[expose] public section

open MeasureTheory Real Finset Filter Topology

set_option linter.unusedSectionVars false

namespace DSTriviality.Light1

open PhiFour
open Weak4 (ls ls_tame npow_tame newman0)

lemma tm_of {ι : Type} [Fintype ι] (r : ι → ℝ) (p : ℝ) : Spin.Tm nsq fun φ : ι → ℝ => exp (p * ls r φ) := by
  classical
  obtain ⟨mp, C, c, C0, hC⟩ := tame_exps r p
  refine ⟨mp, C, max c 0, C0, le_max_right _ _, fun φ => (hC φ).trans ?_⟩
  have := mul_le_mul_of_nonneg_right (le_max_left c 0) (nsq_nonneg φ)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 this) C0

/-- The law of a linear function of the field in a source. -/
lemma law_avH {ι : Type} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (K : Matrix ι ι ℝ) (h r : ι → ℝ) :
    ∃ ν : ProbabilityMeasure ℝ, (∀ G : ℝ → ℝ, Continuous G → avH lam b K h (fun φ => G (ls r φ)) = ∫ x, G x ∂(ν : Measure ℝ)) ∧ ∀ p : ℝ, Integrable (fun x : ℝ => exp (p * x)) (ν : Measure ℝ) := by
  have L := Spin.phi4_law (l := 1 / 4) (by norm_num) 0
  set M := Src.st (Spin.phi4 (1 / 4) 0) (KU lam b K) fun x => cU lam x * h x with hM
  have pM : IsProbabilityMeasure M := Src.st_prob L _ _
  set T : (ι → ℝ) → ℝ := fun φ => ls r fun x => cU lam x * φ x with hT
  have mT : Continuous T := by rw [hT]; unfold ls; fun_prop
  refine ⟨⟨M.map T, (Measure.isProbabilityMeasure_map_iff mT.aemeasurable).2 pM⟩, fun G hG => ?_, fun p => ?_⟩
  · rw [avH_st hl]
    exact (integral_map mT.aemeasurable hG.aestronglyMeasurable).symm
  · change Integrable _ (M.map T)
    rw [integrable_map_measure (by fun_prop) mT.aemeasurable]
    refine (Src.st_int L _ _ (tm_of (fun x => r x * cU lam x) p)).congr (ae_of_all _ fun φ => ?_)
    simp only [Function.comp, hT]; unfold ls
    congr 2; exact sum_congr rfl fun _ _ => by ring

/-- From exponential moments to the characteristic function. -/
lemma trig_lim {ν : ℕ → ProbabilityMeasure ℝ} (iν : ∀ n p, Integrable (fun x : ℝ => exp (p * x)) (ν n : Measure ℝ)) {Q : ℝ}
    (L : ∀ p : ℝ, Tendsto (fun n => ∫ x, exp (p * x) ∂(ν n : Measure ℝ)) atTop (𝓝 (exp (p ^ 2 * Q / 2)))) :
    0 ≤ Q ∧ Tendsto (fun n => ∫ x, cos x ∂(ν n : Measure ℝ)) atTop (𝓝 (exp (-(Q / 2)))) ∧ Tendsto (fun n => ∫ x, sin x ∂(ν n : Measure ℝ)) atTop (𝓝 0) := by
  have Q0 : 0 ≤ Q := by
    have h := (L 1).add (L (-1))
    have g : ∀ n, (2 : ℝ) ≤ ∫ x, exp (1 * x) ∂(ν n : Measure ℝ) + ∫ x, exp (-1 * x) ∂(ν n : Measure ℝ) := fun n => by
      rw [← integral_add (iν n 1) (iν n (-1))]
      have : ∫ _, (2 : ℝ) ∂(ν n : Measure ℝ) = 2 := by simp
      rw [← this]
      refine integral_mono (integrable_const _) ((iν n 1).add (iν n (-1))) fun x => ?_
      have h1 := add_one_le_exp (1 * x); have h2 := add_one_le_exp (-1 * x)
      change (2 : ℝ) ≤ exp (1 * x) + exp (-1 * x)
      linarith
    have k := ge_of_tendsto' h g
    have : (1 : ℝ) ≤ exp (Q / 2) := by
      have e1 : (1 : ℝ) ^ 2 * Q / 2 = Q / 2 := by ring
      have e2 : (-1 : ℝ) ^ 2 * Q / 2 = Q / 2 := by ring
      rw [e1, e2] at k; linarith
    have := one_le_exp_iff.1 this
    linarith
  set μ : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.gaussianReal 0 Q.toNNReal, inferInstance⟩ with hμ
  have vv : (Q.toNNReal : ℝ) = Q := Real.coe_toNNReal _ Q0
  have mg : ∀ p : ℝ, ∫ x, exp (p * x) ∂(μ : Measure ℝ) = exp (p ^ 2 * Q / 2) := fun p => by
    have := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := Q.toNNReal)) p
    unfold ProbabilityTheory.mgf at this
    rw [vv] at this
    refine this.trans ?_
    congr 1; ring
  have lw : Tendsto ν atTop (𝓝 μ) := DSTriviality.GS.law_of_mgf iν (fun p => ProbabilityTheory.integrable_exp_mul_gaussianReal p) fun p => by rw [mg]; exact L p
  have cf := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := Q.toNNReal) 1
  rw [charFun_apply_real, vv] at cf
  have ic : Integrable (fun x : ℝ => Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I)) (ProbabilityTheory.gaussianReal 0 Q.toNNReal) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have cr : Complex.exp ((1 : ℝ) * (0 : ℝ) * Complex.I - Q * (1 : ℝ) ^ 2 / 2) = ((exp (-(Q / 2)) : ℝ) : ℂ) := by rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have c1 : ∫ x, cos x ∂(μ : Measure ℝ) = exp (-(Q / 2)) := by
    have := congrArg Complex.re cf
    rw [cr, Complex.ofReal_re] at this
    rw [← this]
    refine Eq.trans ?_ (integral_re ic)
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← Complex.ofReal_mul, one_mul]; exact (Complex.exp_ofReal_mul_I_re x).symm
  have s1 : ∫ x, sin x ∂(μ : Measure ℝ) = 0 := by
    have := congrArg Complex.im cf
    rw [cr, Complex.ofReal_im] at this
    rw [← this]
    refine Eq.trans ?_ (integral_im ic)
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← Complex.ofReal_mul, one_mul]; exact (Complex.exp_ofReal_mul_I_im x).symm
  have w := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 lw
  refine ⟨Q0, ?_, ?_⟩
  · rw [← c1]; exact w (BoundedContinuousFunction.ofNormedAddCommGroup cos continuous_cos 1 fun x => abs_cos_le_one x)
  · rw [← s1]; exact w (BoundedContinuousFunction.ofNormedAddCommGroup sin continuous_sin 1 fun x => abs_sin_le_one x)

/-- Reflection. -/
lemma avH_refl {ι : Type} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ} (K : Matrix ι ι ℝ) (h : ι → ℝ) (p : (ι → ℝ) → ℝ) : avH lam b K (fun x => -h x) p = avH lam b K h fun φ => p (-φ) := by
  have e : ∀ p : (ι → ℝ) → ℝ, Zs lam b K (fun x => -h x) p 1 = Zs lam b K h (fun φ => p (-φ)) 1 := fun p => by
    unfold Zs
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    have h1 : Src.lin (fun x => -h x) (-φ) = Src.lin h φ := sum_congr rfl fun x _ => by simp
    have h2 : weight lam b K (-φ) = weight lam b K φ := by
      unfold weight site pair; simp only [Pi.neg_apply]; congr 2
      · congr 1; exact sum_congr rfl fun _ _ => by ring
      · congr 1; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [h1, h2]
  unfold avH; rw [e, e]

/-! ### Second moments -/

section small
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma avg_ls2 {l b : ι → ℝ} (hl : ∀ i, 0 < l i) (K : Matrix ι ι ℝ) (r : ι → ℝ) : avg l b K (fun φ => ls r φ ^ 2) = ∑ x, ∑ y, r x * r y * S2 l b K x y := by
  have e : ∀ φ : ι → ℝ, ls r φ ^ 2 = 2 * pair (Matrix.of fun x y => r x * r y) φ := fun φ => by
    unfold ls pair; rw [sq, sum_mul_sum, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [Matrix.of_apply]; ring
  simp only [e]
  rw [avg_const_mul, avg_pair hl, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]; rfl

variable {lam : ℝ} {m b : ι → ℝ} {J : Matrix ι ι ℝ} {ρ : ι → ℝ} {A : Finset ι} {e B κ c V1 V2 : ℝ} {u : ι → ℝ} {θ X : ℝ}

end small

/-! ### Sequences of models -/

lemma sq0 {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) : Tendsto (fun n => √(f n)) atTop (𝓝 0) := by
  have := (continuous_sqrt.tendsto 0).comp h
  rwa [sqrt_zero] at this

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
variable {lam : ℕ → ℝ} {m b : ∀ n, ι n → ℝ} {J : ∀ n, Matrix (ι n) (ι n) ℝ} {ρ : ∀ n, ι n → ℝ} {A : ∀ n, Finset (ι n)} {e : ℕ → ℝ} {B κ c V1 V2 : ℝ} {u : ∀ n, ι n → ℝ} {θ X t : ℕ → ℝ}

/-- The assumptions on the sequence. -/
structure Sq (lam : ℕ → ℝ) (m b : ∀ n, ι n → ℝ) (J : ∀ n, Matrix (ι n) (ι n) ℝ) (ρ : ∀ n, ι n → ℝ) (A : ∀ n, Finset (ι n)) (e : ℕ → ℝ) (B κ c V1 V2 : ℝ) (u : ∀ n, ι n → ℝ) (θ X t : ℕ → ℝ) : Prop where
  H : ∀ n, Bs (lam n) (m n) (b n) (J n) (ρ n) (A n) (e n) B κ c V1 V2 (u n) (θ n) (X n)
  lam0 : Tendsto lam atTop (𝓝 0)
  lX : Tendsto (fun n => lam n * ((X n + 1) * √(X n + 1))) atTop (𝓝 0)
  e0 : Tendsto e atTop (𝓝 0)
  t2 : Tendsto t atTop (𝓝 2)

/-- `λ (X + 1)^{3/2}`. -/
noncomputable def yy (lam X : ℕ → ℝ) (n : ℕ) : ℝ := lam n * ((X n + 1) * √(X n + 1))

/-- The mass that is moved. -/
noncomputable def bb (lam X : ℕ → ℝ) (n : ℕ) : ℝ := √√(yy lam X n) / √(X n + 1)

namespace Sq
variable (S : Sq lam m b J ρ A e B κ c V1 V2 u θ X t)
include S

lemma rl0 : Tendsto (fun n => √(lam n)) atTop (𝓝 0) := sq0 S.lam0
lemma zl0 : Tendsto (fun n => zz (lam n)) atTop (𝓝 0) := sq0 S.rl0
lemma y0 : Tendsto (yy lam X) atTop (𝓝 0) := S.lX
lemma L1' (n : ℕ) : 1 ≤ X n + 1 := le_add_of_nonneg_left (S.H n).X0
lemma sL (n : ℕ) : 0 < √(X n + 1) := sqrt_pos.2 (zero_lt_one.trans_le (S.L1' n))
lemma yp (n : ℕ) : 0 < yy lam X n := mul_pos (S.H n).l0 (mul_pos (zero_lt_one.trans_le (S.L1' n)) (S.sL n))
lemma y2 : Tendsto (fun n => √(yy lam X n)) atTop (𝓝 0) := sq0 S.y0
lemma y4 : Tendsto (fun n => √√(yy lam X n)) atTop (𝓝 0) := sq0 S.y2
lemma y4p (n : ℕ) : 0 < √√(yy lam X n) := sqrt_pos.2 (sqrt_pos.2 (S.yp n))
lemma d4 (n : ℕ) : √√(yy lam X n) ^ 4 = yy lam X n := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt (S.yp n).le]
lemma bp (n : ℕ) : 0 < bb lam X n := div_pos (S.y4p n) (S.sL n)

lemma b2 (n : ℕ) : bb lam X n ^ 2 * (X n + 1) = √(yy lam X n) := by
  have L0 := zero_lt_one.trans_le (S.L1' n)
  unfold bb
  rw [div_pow, sq_sqrt (sqrt_nonneg _), sq_sqrt L0.le, div_mul_cancel₀ _ L0.ne']

/-- `λ/β³`. -/
lemma lb3 (n : ℕ) : lam n / bb lam X n ^ 3 = √√(yy lam X n) := by
  have L0 := zero_lt_one.trans_le (S.L1' n)
  have d := S.y4p n; have s := S.sL n
  have h := S.d4 n
  have h2 := sq_sqrt L0.le
  unfold bb
  rw [div_pow, div_div_eq_mul_div, div_eq_iff (by positivity)]
  have : √√(yy lam X n) * √√(yy lam X n) ^ 3 = yy lam X n := by linear_combination h
  rw [this]; unfold yy
  linear_combination (lam n * √(X n + 1)) * h2

/-- `λ (X+1)/β`. -/
lemma lxb (n : ℕ) : lam n * (X n + 1) / bb lam X n = √√(yy lam X n) ^ 3 := by
  have d := S.y4p n; have s := S.sL n
  have h := S.d4 n
  unfold bb
  rw [div_div_eq_mul_div, div_eq_iff d.ne']
  have : √√(yy lam X n) ^ 3 * √√(yy lam X n) = yy lam X n := by linear_combination h
  rw [this]; unfold yy; ring

/-- `√λ/β`. -/
lemma rlb (n : ℕ) : √(lam n) / bb lam X n ≤ √√(yy lam X n) := by
  have L1 := S.L1' n
  have L0 := zero_lt_one.trans_le L1
  have d := S.y4p n; have s := S.sL n
  have l0 := (S.H n).l0
  unfold bb
  rw [div_div_eq_mul_div, div_le_iff₀ d, mul_self_sqrt (sqrt_nonneg _), ← sqrt_mul l0.le]
  refine sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ l0.le)
  exact le_mul_of_one_le_right L0.le (one_le_sqrt.2 L1)

/-- `λ^{3/4} X`. -/
lemma z3X (n : ℕ) : zz (lam n) ^ 3 * (X n + 1) ≤ √√(yy lam X n) ^ 3 := by
  have L1 := S.L1' n
  have L0 := zero_lt_one.trans_le L1
  have z := (S.H n).zp
  have d := S.y4p n
  have l0 := (S.H n).l0
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) four_ne_zero).1 ?_
  have e1 : (√√(yy lam X n) ^ 3) ^ 4 = yy lam X n ^ 3 := by rw [← pow_mul, mul_comm 3 4, pow_mul, S.d4]
  have e2 : zz (lam n) ^ 4 = lam n := by
    have : zz (lam n) ^ 4 = (zz (lam n) ^ 2) ^ 2 := by ring
    rw [this, (S.H n).z2, sq_sqrt l0.le]
  have e3 : (zz (lam n) ^ 3 * (X n + 1)) ^ 4 = lam n ^ 3 * (X n + 1) ^ 4 := by
    have : (zz (lam n) ^ 3 * (X n + 1)) ^ 4 = (zz (lam n) ^ 4) ^ 3 * (X n + 1) ^ 4 := by ring
    rw [this, e2]
  have e4 : yy lam X n ^ 3 = lam n ^ 3 * ((X n + 1) ^ 4 * √(X n + 1)) := by
    have := sq_sqrt L0.le
    unfold yy; linear_combination (lam n ^ 3 * (X n + 1) ^ 3 * √(X n + 1)) * this
  rw [e1, e3, e4]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (one_le_sqrt.2 L1)) (by positivity)

lemma rlb0 : Tendsto (fun n => √(lam n) / bb lam X n) atTop (𝓝 0) := squeeze_zero (fun n => div_nonneg (sqrt_nonneg _) (S.bp n).le) S.rlb S.y4
lemma lb30 : Tendsto (fun n => lam n / bb lam X n ^ 3) atTop (𝓝 0) := S.y4.congr fun n => (S.lb3 n).symm
lemma y43 : Tendsto (fun n => √√(yy lam X n) ^ 3) atTop (𝓝 0) := by simpa using S.y4.pow 3
lemma lxb0 : Tendsto (fun n => lam n * X n / bb lam X n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => div_nonneg (mul_nonneg (S.H n).l0.le (S.H n).X0) (S.bp n).le) (fun n => ?_) S.y43
  rw [← S.lxb n]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (S.H n).l0.le) (S.bp n).le
lemma z3X0 : Tendsto (fun n => zz (lam n) ^ 3 * X n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => mul_nonneg (pow_nonneg (S.H n).zp.le 3) (S.H n).X0) (fun n => ?_) S.y43
  exact (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (S.H n).zp.le 3)).trans (S.z3X n)

lemma b2X : Tendsto (fun n => bb lam X n ^ 2 * X n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => mul_nonneg (sq_nonneg _) (S.H n).X0) (fun n => ?_) S.y2
  rw [← S.b2 n]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

lemma b0 : Tendsto (bb lam X) atTop (𝓝 0) := by
  have h : Tendsto (fun n => bb lam X n ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) S.y2
    rw [← S.b2 n]; exact le_mul_of_one_le_right (sq_nonneg _) (by linarith [(S.H n).X0])
  have := (continuous_sqrt.tendsto 0).comp h
  rw [sqrt_zero] at this
  exact this.congr fun n => by simp only [Function.comp]; exact sqrt_sq (S.bp n).le

/-- `β λ X²`. -/
lemma br2 : Tendsto (fun n => bb lam X n * (√(lam n) * X n) ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => mul_nonneg (S.bp n).le (sq_nonneg _)) (fun n => ?_) (by simpa using S.y4.mul S.y0)
  have L0 := zero_lt_one.trans_le (S.L1' n)
  have l0 := (S.H n).l0
  have s := S.sL n; have X0 := (S.H n).X0; have b := S.bp n
  have e : bb lam X n * (lam n * (X n + 1) ^ 2) = √√(yy lam X n) * yy lam X n := by
    have := sq_sqrt L0.le
    unfold bb; rw [div_mul_eq_mul_div, div_eq_iff s.ne']; unfold yy
    linear_combination (-(√√(lam n * ((X n + 1) * √(X n + 1))) * lam n * (X n + 1))) * this
  rw [← e, mul_pow, sq_sqrt l0.le]
  gcongr; linarith

lemma vl0 : Tendsto (fun n => vv (lam n) (bb lam X n) (m n)) atTop (𝓝 0) := by
  have v0 := (S.H 0).L.v0
  refine squeeze_zero (fun n => ?_) (fun n => ?_) (by simpa using S.rlb0.div_const V1)
  · unfold vv; have := (S.H n).L.V0; have := S.bp n; positivity
  · unfold vv
    rw [(S.H n).z2, ← div_div]
    exact div_le_div_of_nonneg_left (div_nonneg (sqrt_nonneg _) (S.bp n).le) v0 (S.H n).L.vol1

lemma smE {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) : ∀ᶠ n in atTop, ∀ a, |a - 2| ≤ r n → Sm B κ V1 V2 (e n) a := by
  have h : Tendsto (fun n => κ * r n + 27 * B * (κ * (e n * V2) + Eu B κ V1 V2 * e n)) atTop (𝓝 0) := by
    have h1 := (hr.const_mul κ).add ((((S.e0.mul_const V2).const_mul κ).add (S.e0.const_mul (Eu B κ V1 V2))).const_mul (27 * B))
    simpa using h1
  filter_upwards [h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn a ha
  unfold Sm
  have := mul_le_mul_of_nonneg_left ha (S.H n).L.k0
  linarith

lemma scE : ∀ᶠ n in atTop, Sc (e n) B κ V1 V2 (t n) (bb lam X n) := by
  have hr : Tendsto (fun n => |t n - 2| + bb lam X n) atTop (𝓝 0) := by
    have := (S.t2.sub_const 2).abs.add S.b0; simpa using this
  have he : Tendsto (fun n => 4 * e n * V2 * (1 + kk B V1 V2)) atTop (𝓝 0) := by simpa using ((S.e0.const_mul 4).mul_const V2).mul_const (1 + kk B V1 V2)
  filter_upwards [S.smE hr, he.eventually_le_const one_pos, S.b0.eventually_le_const one_pos, S.t2.eventually_le_const (by norm_num : (2 : ℝ) < 3), S.t2.eventually_const_le (by norm_num : (1 : ℝ) < 2)] with n h1 h2 h3 h5 h6
  refine ⟨(S.bp n).le, h3, h3.trans h6, h5, h2, fun β β0 hβ => h1 _ ?_⟩
  have := abs_sub (t n - 2) β
  rw [abs_of_nonneg β0] at this
  rw [show t n - β - 2 = t n - 2 - β by ring]; linarith

lemma dl0 (M : ℝ) : Tendsto (fun n => Dl (lam n) B κ c V1 V2 (X n) M (bb lam X n)) atTop (𝓝 0) := by
  have k := (S.H 0).kX0
  set K := 1 + kT B c V1 V2 * (1 + M) with hK
  have := (S.b2X.const_mul V2).add (((S.b0.mul_const (1 + 2 * K ^ 2)).add (S.br2.const_mul 2)).const_mul (kX B κ V1 V2))
  simp only [mul_zero, zero_mul, add_zero] at this
  refine squeeze_zero (fun n => ?_) (fun n => ?_) this
  · have := S.bp n; have := (S.H n).L.V20; have := (S.H n).X0; unfold Dl Ek; positivity
  · unfold Dl Ek
    have b := S.bp n
    have h : (√(lam n) * X n + K) ^ 2 ≤ 2 * (√(lam n) * X n) ^ 2 + 2 * K ^ 2 := by nlinarith [sq_nonneg (√(lam n) * X n - K)]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h k) b.le
    linarith

variable {M : ℝ} (hM : ∀ᶠ n in atTop, sg (lam n) (m n) (b n) (J n) (u n) (t n) 0 + 1 ≤ M)
include hM

/-- **The law changes little.** -/
lemma close {F : ∀ n, (ι n → ℝ) → ℝ} (hF : ∀ n, Tame (F n)) (F1 : ∀ n φ, |F n φ| ≤ 1) :
    Tendsto (fun n => avg (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n - bb lam X n) (bb lam X n)) (F n) - avg (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n) 0) (F n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η η0 => ?_
  have h := S.dl0 M
  by_cases M0 : 0 < M
  · filter_upwards [hM, S.scE, h.eventually_le_const (by positivity : 0 < 1 / (6 * M ^ 2)), h.eventually_lt_const (by positivity : 0 < η ^ 2 / 4)] with n h1 h2 h3 h4
    have k := (S.H n).near h2 h1 h3 (hF n) (F1 n) (half_pos η0)
    rw [Real.dist_eq, sub_zero]
    refine k.trans_lt ?_
    have : Dl (lam n) B κ c V1 V2 (X n) M (bb lam X n) / (4 * (η / 2)) < η / 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  · exfalso
    obtain ⟨n, hn⟩ := hM.exists
    have : 0 ≤ sg (lam n) (m n) (b n) (J n) (u n) (t n) 0 := by
      unfold sg; exact mul_nonneg (sqrt_nonneg _) (by unfold GG; rw [← (S.H n).avg_lo]; exact avg_nonneg' (S.H n).hl _ fun _ => sq_nonneg _)
    linarith

/-- The second moment. -/
lemma mom2 : ∀ᶠ n in atTop, avg (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n - bb lam X n) (bb lam X n)) (fun φ => Yu (lam n) (m n) (u n) φ ^ 2) ≤ M / V1 ^ 2 := by
  have v0 := (S.H 0).L.v0
  have h := S.dl0 M
  have M0 : 0 < M := by
    obtain ⟨n, hn⟩ := hM.exists
    have : 0 ≤ sg (lam n) (m n) (b n) (J n) (u n) (t n) 0 := by
      unfold sg; exact mul_nonneg (sqrt_nonneg _) (by unfold GG; rw [← (S.H n).avg_lo]; exact avg_nonneg' (S.H n).hl _ fun _ => sq_nonneg _)
    linarith
  filter_upwards [hM, S.scE, h.eventually_le_const (by positivity : 0 < 1 / (6 * M ^ 2))] with n h1 h2 h3
  have k := (S.H n).keep h2 h1 h3 (bb lam X n) (S.bp n).le le_rfl
  have e1 : ∀ φ, Yu (lam n) (m n) (u n) φ ^ 2 = √(lam n) / (∑ x, m n x) ^ 2 * ls (mu (m n) (u n)) φ ^ 2 := fun φ => by
    unfold Yu; rw [mul_pow, (S.H n).z2, div_pow]; ring
  simp only [e1]
  rw [avg_const_mul, (S.H n).avg_lo, div_mul_eq_mul_div]
  exact div_le_div₀ M0.le k (by positivity) (pow_le_pow_left₀ v0.le (S.H n).L.vol1 2)

omit hM

lemma z4 (n : ℕ) : zz (lam n) ^ 4 = lam n := by
  have : zz (lam n) ^ 4 = (zz (lam n) ^ 2) ^ 2 := by ring
  rw [this, (S.H n).z2, sq_sqrt (S.H n).l0.le]

/-- The defect tends to zero, with sources of the size `β/z + 1`. -/
lemma dd0 {k k' : ℝ} (k0 : 0 ≤ k) (k1 : 0 < k') : Tendsto (fun n => Dd (lam n) B c V1 V2 (X n) (bb lam X n) (k * bb lam X n / zz (lam n) + k')) atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Sw (lam n) B c V1 V2 (bb lam X n) (k * bb lam X n / zz (lam n) + k') := by
  have T0 := (S.H 0).sys (a := 0) (β := 0) le_rfl (by norm_num) le_rfl zero_le_one
  have kb0 := T0.kb0; have kg0 := T0.kg0; have B0 := (S.H 0).L.B0
  have cp0 : 0 ≤ Cp B c V1 V2 := zero_le_one.trans (S.H 0).Cp1
  set q := kb B V1 V2 * Cp B c V1 V2 with hq
  have q0 : 0 ≤ q := by positivity
  set g := 3 * (3 * B + kg B V1 V2) * Cp B c V1 V2 with hg
  have g0 : 0 ≤ g := by positivity
  have hs : ∀ n, Sb B c V1 V2 (bb lam X n) (k * bb lam X n / zz (lam n) + k') = k * q / zz (lam n) + k' * q / bb lam X n := fun n => by
    have := (S.bp n).ne'; have := (S.H n).zp.ne'
    unfold Sb; rw [hq]; field_simp
  have lb2 : Tendsto (fun n => lam n / bb lam X n ^ 2) atTop (𝓝 0) := by
    refine (by simpa using S.lb30.mul S.b0 : Tendsto (fun n => lam n / bb lam X n ^ 3 * bb lam X n) atTop (𝓝 0)).congr fun n => ?_
    have := (S.bp n).ne'; field_simp
  have lb1 : Tendsto (fun n => lam n / bb lam X n) atTop (𝓝 0) := by
    refine (by simpa using lb2.mul S.b0 : Tendsto (fun n => lam n / bb lam X n ^ 2 * bb lam X n) atTop (𝓝 0)).congr fun n => ?_
    have := (S.bp n).ne'; field_simp
  have zb1 : Tendsto (fun n => zz (lam n) * (√(lam n) / bb lam X n)) atTop (𝓝 0) := by simpa using S.zl0.mul S.rlb0
  have z30 : Tendsto (fun n => zz (lam n) ^ 3) atTop (𝓝 0) := by simpa using S.zl0.pow 3
  constructor
  · -- the bound, term by term
    have lim := (((S.zl0.const_mul (k * q) |>.const_mul ((k * q) ^ 2)).add (S.lb30.const_mul ((k' * q) ^ 3))).const_mul 256).add
      (((((S.z3X0.const_mul 3).add (zb1.const_mul g)).add z30).const_mul (k * q)).add (((((S.lxb0.const_mul 3).add (lb2.const_mul g)).add lb1).const_mul (k' * q))) |>.const_mul 36)
    simp only [mul_zero, add_zero] at lim
    refine squeeze_zero (fun n => ?_) (fun n => ?_) lim
    · have := S.bp n; have := (S.H n).zp; have := (S.H n).l0; have := (S.H n).X0
      unfold Dd; rw [hs]; positivity
    · have b := S.bp n; have z := (S.H n).zp; have l0 := (S.H n).l0; have X0 := (S.H n).X0
      unfold Dd; rw [hs]
      have r2 := (S.H n).z2
      have l4 := S.z4 n
      have e3 : 3 * X n + 3 * (3 * B + kg B V1 V2) * (Cp B c V1 V2 / bb lam X n) + 1 = 3 * X n + g / bb lam X n + 1 := by rw [hg]; ring
      rw [e3, ← r2]
      have cube : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := fun x y hx hy => by nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y))]
      have c1 := mul_le_mul_of_nonneg_left (cube (k * q / zz (lam n)) (k' * q / bb lam X n) (by positivity) (by positivity)) l0.le
      have e4 : lam n * (4 * ((k * q / zz (lam n)) ^ 3 + (k' * q / bb lam X n) ^ 3)) = 4 * ((k * q) ^ 2 * (k * q * zz (lam n)) + (k' * q) ^ 3 * (lam n / bb lam X n ^ 3)) := by
        have : lam n / zz (lam n) ^ 3 = zz (lam n) := by rw [div_eq_iff (by positivity)]; linear_combination -l4
        have h : lam n * (4 * ((k * q / zz (lam n)) ^ 3 + (k' * q / bb lam X n) ^ 3)) = 4 * ((k * q) ^ 3 * (lam n / zz (lam n) ^ 3) + (k' * q) ^ 3 * (lam n / bb lam X n ^ 3)) := by field_simp
        rw [h, this]; ring
      have e5 : lam n * ((k * q / zz (lam n) + k' * q / bb lam X n) * (3 * X n + g / bb lam X n + 1))
          = k * q * (3 * (zz (lam n) ^ 3 * X n) + g * (zz (lam n) * (zz (lam n) ^ 2 / bb lam X n)) + zz (lam n) ^ 3) + k' * q * (3 * (lam n * X n / bb lam X n) + g * (lam n / bb lam X n ^ 2) + lam n / bb lam X n) := by
        have : lam n / zz (lam n) = zz (lam n) ^ 3 := by rw [div_eq_iff z.ne', ← pow_succ]; exact l4.symm
        have h : lam n * ((k * q / zz (lam n) + k' * q / bb lam X n) * (3 * X n + g / bb lam X n + 1))
            = k * q * (lam n / zz (lam n)) * (3 * X n + g / bb lam X n + 1) + k' * q * (3 * (lam n * X n / bb lam X n) + g * (lam n / bb lam X n ^ 2) + lam n / bb lam X n) := by field_simp
        rw [h, this]; field_simp
      rw [e4] at c1
      calc _ = 64 * (lam n * (k * q / zz (lam n) + k' * q / bb lam X n) ^ 3) + 36 * (lam n * ((k * q / zz (lam n) + k' * q / bb lam X n) * (3 * X n + g / bb lam X n + 1))) := by ring
        _ ≤ _ := by rw [e5]; linarith
  · have lim := ((S.rlb0.const_mul ((k * q) ^ 2)).add (S.lb30.const_mul ((k' * q) ^ 2))).const_mul (128 * q)
    simp only [mul_zero, add_zero] at lim
    filter_upwards [lim.eventually_le_const one_pos] with n hn
    refine le_trans ?_ hn
    have b := S.bp n; have z := (S.H n).zp; have l0 := (S.H n).l0
    have r2 := (S.H n).z2
    have l4 := S.z4 n
    rw [hs, ← r2]
    have sqb : (k * q / zz (lam n) + k' * q / bb lam X n) ^ 2 ≤ 2 * ((k * q / zz (lam n)) ^ 2 + (k' * q / bb lam X n) ^ 2) := by nlinarith [sq_nonneg (k * q / zz (lam n) - k' * q / bb lam X n)]
    have e1 : 64 * (lam n * (kb B V1 V2 * (Cp B c V1 V2 / bb lam X n))) = 64 * q * (lam n / bb lam X n) := by rw [hq]; ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_left sqb (by positivity)).trans (le_of_eq ?_)
    have : lam n / zz (lam n) ^ 2 = zz (lam n) ^ 2 := by rw [div_eq_iff (by positivity), ← pow_add]; exact l4.symm
    have h : 64 * q * (lam n / bb lam X n) * (2 * ((k * q / zz (lam n)) ^ 2 + (k' * q / bb lam X n) ^ 2)) = 128 * q * ((k * q) ^ 2 * (lam n / zz (lam n) ^ 2 / bb lam X n) + (k' * q) ^ 2 * (lam n / bb lam X n ^ 3)) := by field_simp; ring
    rw [h, this]

/-- The critical mass is reached up to `β`. -/
lemma maE {S0 M : ℝ} (S00 : 0 < S0) (h1 : ∀ᶠ n in atTop, S0 ≤ sg (lam n) (m n) (b n) (J n) (u n) (t n) 0) (h2 : ∀ᶠ n in atTop, sg (lam n) (m n) (b n) (J n) (u n) (t n) 0 + 1 ≤ M) :
    ∀ᶠ n in atTop, Ma (lam n) (m n) (b n) (J n) (u n) (e n) B κ c V1 V2 (t n - bb lam X n) (bb lam X n) := by
  set K := 1 + kT B c V1 V2 * (1 + M) with hK
  set D := Cu B V2 ^ 2 * (kd B V1 V2 * (V2 + V2 ^ 2)) * K / S0 with hD
  have h : Tendsto (fun n => 8 * (D * (lam n * X n / bb lam X n + K * (√(lam n) / bb lam X n)))) atTop (𝓝 0) := by simpa using ((S.lxb0.add (S.rlb0.const_mul K)).const_mul D).const_mul 8
  filter_upwards [h1, h2, S.scE, h.eventually_le_const one_pos] with n a1 a2 a3 a4
  have b := S.bp n
  have t0 : 0 ≤ t n := b.le.trans a3.bt
  have k := (S.H n).crit_t (M := M) t0 a3.t3 a3.h1 S00 a1 (by linarith)
  refine ⟨b, a3.b1, sub_nonneg.2 a3.bt, by linarith [a3.t3], a3.h1, a3.sm _ b.le le_rfl, (S.H n).uu_nu b a3.b1 a3.bt a3.t3 k ?_⟩
  have e1 : 8 * (√(lam n) * Kw B c V1 V2 (√(lam n) * X n) M S0) = bb lam X n * (8 * (D * (lam n * X n / bb lam X n + K * (√(lam n) / bb lam X n)))) := by
    have r := sq_sqrt (S.H n).l0.le
    have b' := b.ne'
    unfold Kw
    rw [← hK]
    have h : bb lam X n * (8 * (D * (lam n * X n / bb lam X n + K * (√(lam n) / bb lam X n)))) = 8 * (D * (lam n * X n + K * √(lam n))) := by field_simp
    rw [h, hD]; linear_combination (8 * (Cu B V2 ^ 2 * (kd B V1 V2 * (V2 + V2 ^ 2)) * K / S0) * X n) * r
  rw [e1]
  exact mul_le_of_le_one_right b.le a4

/-- The assumptions on the test function `f`, with the solution `q` of `-Δ q = f°`. -/
structure Ts (_ : Sq lam m b J ρ A e B κ c V1 V2 u θ X t) (f q : ∀ n, ι n → ℝ) (F Q1 Q : ℝ) : Prop where
  bd : ∀ n x, |f n x| ≤ F
  q1 : ∀ᶠ n in atTop, L1 (m n) (q n) ≤ Q1
  eq : Tendsto (fun n => L1 (m n) fun x => q n x - 2 * ap (m n) (S2 (fun x => lam n * m n x) (b n) (J n)) (q n) x - ap (m n) (S2 (fun x => lam n * m n x) (b n) (J n)) (f n) x) atTop (𝓝 0)
  cov : Tendsto (fun n => ∑ x, m n x * (pr (m n) (u n) (f n) x * q n x)) atTop (𝓝 Q)

/-- **The other modes in a source.** -/
lemma src_lim {S0 M : ℝ} (S00 : 0 < S0) (h1 : ∀ᶠ n in atTop, S0 ≤ sg (lam n) (m n) (b n) (J n) (u n) (t n) 0) (h2 : ∀ᶠ n in atTop, sg (lam n) (m n) (b n) (J n) (u n) (t n) 0 + 1 ≤ M)
    {f q : ∀ n, ι n → ℝ} {F Q1 Q : ℝ} (T : S.Ts f q F Q1 Q) {ε : ℝ} (ε0 : 0 < ε) {η : ℕ → ℝ} (l : ∀ n, ε ≤ η n) (r : ∀ n, η n ≤ 1 / ε) (p : ℝ) :
    Tendsto (fun n => avH (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n - bb lam X n) 0) (hs (lam n) (bb lam X n) (m n) (u n) (η n)) fun φ => exp (p * ls (fun x => m n x * pr (m n) (u n) (f n) x) φ)) atTop (𝓝 (exp (p ^ 2 * Q / 2))) := by
  set Φ : ℕ → ℝ := fun n => avH (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n - bb lam X n) 0) (hs (lam n) (bb lam X n) (m n) (u n) (η n)) fun φ => exp (p * ls (fun x => m n x * pr (m n) (u n) (f n) x) φ) with hΦ
  have e1 : ∀ n φ, p * ls (fun x => m n x * pr (m n) (u n) (f n) x) φ = ls (fun x => m n x * pr (m n) (u n) (fun z => p * f n z) x) φ := fun n φ => by
    unfold ls; rw [mul_sum]; exact sum_congr rfl fun x _ => by dsimp only; rw [pr_smul]; ring
  have pos : ∀ n, 0 < Φ n := fun n => by
    simp only [hΦ, e1]; rw [avH_exp]; exact div_pos (ZH_pos (S.H n).hl _) (ZH_pos (S.H n).hl _)
  suffices h : Tendsto (fun n => log (Φ n)) atTop (𝓝 (p ^ 2 * Q / 2)) by
    exact ((continuous_exp.tendsto _).comp h).congr fun n => exp_log (pos n)
  set k := Cu B V2 / ε with hk
  set FF := |p| * F * (1 + Cu B V2 ^ 2) with hFF
  set r1 : ℕ → ℝ := fun n => L1 (m n) fun x => q n x - 2 * ap (m n) (S2 (fun x => lam n * m n x) (b n) (J n)) (q n) x - ap (m n) (S2 (fun x => lam n * m n x) (b n) (J n)) (f n) x with hr1
  have C0 := (S.H 0).L.Cu0
  have k0 : 0 ≤ k := by positivity
  have F0 : 0 ≤ F := by obtain ⟨x0⟩ := (S.H 0).L.ne; exact (abs_nonneg _).trans (T.bd 0 x0)
  have FF0 : 0 ≤ FF := by positivity
  obtain ⟨dd, sw⟩ := S.dd0 k0 (by linarith : 0 < FF + 1)
  -- the bound for the error
  have b1 : Tendsto (fun n => FF * (CI B κ V2 * ((1 + Cu B V2 ^ 2) * (V2 * Dd (lam n) B c V1 V2 (X n) (bb lam X n) (k * bb lam X n / zz (lam n) + (FF + 1)) + |p| * (r1 n + (|t n - 2| + bb lam X n) * Q1))))) atTop (𝓝 0) := by
    have a1 : Tendsto (fun n => |t n - 2| + bb lam X n) atTop (𝓝 0) := by have := (S.t2.sub_const 2).abs.add S.b0; simpa using this
    have := ((((dd.const_mul V2).add ((T.eq.add (a1.mul_const Q1)).const_mul |p|)).const_mul (1 + Cu B V2 ^ 2)).const_mul (CI B κ V2)).const_mul FF
    simpa using this
  have b2 : Tendsto (fun n => p ^ 2 * (∑ x, m n x * (pr (m n) (u n) (f n) x * q n x)) / 2) atTop (𝓝 (p ^ 2 * Q / 2)) := (T.cov.const_mul (p ^ 2)).div_const 2
  have main : ∀ᶠ n in atTop, |log (Φ n) - p ^ 2 * (∑ x, m n x * (pr (m n) (u n) (f n) x * q n x)) / 2| ≤ FF * (CI B κ V2 * ((1 + Cu B V2 ^ 2) * (V2 * Dd (lam n) B c V1 V2 (X n) (bb lam X n) (k * bb lam X n / zz (lam n) + (FF + 1)) + |p| * (r1 n + (|t n - 2| + bb lam X n) * Q1)))) := by
    filter_upwards [S.maE S00 h1 h2, sw, T.q1] with n a1 a2 a3
    have H := S.H n
    have L := H.L
    have z := H.zp; have bp := S.bp n; have V20 := L.V20; have m0 := L.m0
    have η0 : 0 < η n := ε0.trans_le (l n)
    have sys := H.sys a1.a0 a1.a3 (β := 0) le_rfl zero_le_one
    have hH : |bb lam X n * η n / zz (lam n)| * Cu B V2 + |p| * F * (1 + Cu B V2 ^ 2) ≤ k * bb lam X n / zz (lam n) + (FF + 1) := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : bb lam X n * η n / zz (lam n) * Cu B V2 ≤ bb lam X n * (1 / ε) / zz (lam n) * Cu B V2 := by have := r n; gcongr
      have h2 : bb lam X n * (1 / ε) / zz (lam n) * Cu B V2 = k * bb lam X n / zz (lam n) := by rw [hk]; ring
      rw [h2] at h1; linarith
    have CI0 : 0 ≤ CI B κ V2 := by have := L.k0; unfold CI; positivity
    have h := H.cond a1 (W0 := by positivity) (sw := a2) (f := fun z => p * f n z) (q := fun z => p * q n z) (F := |p| * F) (H0 := bb lam X n * η n / zz (lam n))
      (fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (T.bd n x) (abs_nonneg p)) hH
    have e2 : ∑ x, m n x * (pr (m n) (u n) (fun z => p * f n z) x * (p * q n x)) = p ^ 2 * ∑ x, m n x * (pr (m n) (u n) (f n) x * q n x) := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [pr_smul]; ring
    rw [e2] at h
    have e3 : Φ n = avH (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n - bb lam X n) 0) (fun x => m n x * (bb lam X n * η n / zz (lam n) * u n x)) fun φ => exp (ls (fun x => m n x * pr (m n) (u n) (fun z => p * f n z) x) φ) := by
      simp only [hΦ, e1]; rfl
    rw [e3]
    refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)) CI0) FF0)
    · set G0 := S2 (fun x => lam n * m n x) (b n) (J n) with hG0
      have e4 : (fun x => p * q n x - (t n - bb lam X n) * ap (m n) G0 (fun z => p * q n z) x - ap (m n) G0 (fun z => p * f n z) x)
          = fun x => p * ((q n x - 2 * ap (m n) G0 (q n) x - ap (m n) G0 (f n) x) + (2 - (t n - bb lam X n)) * ap (m n) G0 (q n) x) := by
        ext x; rw [ap_smul, ap_smul]; ring
      rw [e4, L1_smul]
      refine mul_le_mul_of_nonneg_left ((L1_add m0 _ _).trans (add_le_add le_rfl ?_)) (abs_nonneg p)
      rw [L1_smul]
      have k1 : |2 - (t n - bb lam X n)| ≤ |t n - 2| + bb lam X n := by
        have := abs_add_le (2 - t n) (bb lam X n)
        rw [abs_of_nonneg bp.le, abs_sub_comm] at this
        rw [show 2 - (t n - bb lam X n) = 2 - t n + bb lam X n by ring]; exact this
      have k2 : L1 (m n) (ap (m n) G0 (q n)) ≤ Q1 := by
        have := L1_ap m0 L.p0 L.s0 (L.up1 (by linarith [H.e1])) (q n)
        rw [one_mul] at this; exact this.trans a3
      exact mul_le_mul k1 k2 (L1_nn m0 _) (by positivity)
  have b3 := squeeze_zero_norm' (main.mono fun n h => by rw [Real.norm_eq_abs]; exact h) b1
  have := b3.add b2
  rw [zero_add] at this
  exact this.congr fun n => by ring

/-- Uniformly in the source. -/
lemma src_unif {S0 M : ℝ} (S00 : 0 < S0) (h1 : ∀ᶠ n in atTop, S0 ≤ sg (lam n) (m n) (b n) (J n) (u n) (t n) 0) (h2 : ∀ᶠ n in atTop, sg (lam n) (m n) (b n) (J n) (u n) (t n) 0 + 1 ≤ M)
    {f q : ∀ n, ι n → ℝ} {F Q1 Q : ℝ} (T : S.Ts f q F Q1 Q) {ε δ : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (δ0 : 0 < δ) :
    0 ≤ Q ∧ ∀ᶠ n in atTop, ∀ η, ε ≤ |η| → |η| ≤ 1 / ε →
      |avH (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n - bb lam X n) 0) (hs (lam n) (bb lam X n) (m n) (u n) η) (fun φ => cos (ls (fun x => m n x * pr (m n) (u n) (f n) x) φ)) - exp (-(Q / 2))| ≤ δ ∧
      |avH (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n - bb lam X n) 0) (hs (lam n) (bb lam X n) (m n) (u n) η) fun φ => sin (ls (fun x => m n x * pr (m n) (u n) (f n) x) φ)| ≤ δ := by
  classical
  set cc : ℕ → ℝ → ℝ := fun n η => avH (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n - bb lam X n) 0) (hs (lam n) (bb lam X n) (m n) (u n) η) fun φ => cos (ls (fun x => m n x * pr (m n) (u n) (f n) x) φ) with hcc
  set ss : ℕ → ℝ → ℝ := fun n η => avH (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n - bb lam X n) 0) (hs (lam n) (bb lam X n) (m n) (u n) η) fun φ => sin (ls (fun x => m n x * pr (m n) (u n) (f n) x) φ) with hss
  have ε2 : ε ≤ 1 / ε := by rw [le_div_iff₀ ε0]; nlinarith
  have lim : ∀ η : ℕ → ℝ, (∀ n, ε ≤ η n) → (∀ n, η n ≤ 1 / ε) → 0 ≤ Q ∧ Tendsto (fun n => cc n (η n)) atTop (𝓝 (exp (-(Q / 2)))) ∧ Tendsto (fun n => ss n (η n)) atTop (𝓝 0) := fun η l r => by
    choose ν hν iν using fun n => law_avH (b := b n) (S.H n).hl (J n + vb (m n) (u n) (t n - bb lam X n) 0) (hs (lam n) (bb lam X n) (m n) (u n) (η n)) fun x => m n x * pr (m n) (u n) (f n) x
    have h := trig_lim iν (Q := Q) fun p => (S.src_lim S00 h1 h2 T ε0 l r p).congr fun n => hν n (fun x => exp (p * x)) (by fun_prop)
    exact ⟨h.1, h.2.1.congr fun n => (hν n cos continuous_cos).symm, h.2.2.congr fun n => (hν n sin continuous_sin).symm⟩
  refine ⟨(lim (fun _ => ε) (fun _ => le_rfl) fun _ => ε2).1, ?_⟩
  -- positive sources
  have pos : ∀ᶠ n in atTop, ∀ η, ε ≤ η → η ≤ 1 / ε → |cc n η - exp (-(Q / 2))| ≤ δ ∧ |ss n η| ≤ δ := by
    set Bd : ℕ → ℝ → Prop := fun n η => ε ≤ η ∧ η ≤ 1 / ε ∧ ¬(|cc n η - exp (-(Q / 2))| ≤ δ ∧ |ss n η| ≤ δ) with hBd
    set η : ℕ → ℝ := fun n => if h : ∃ η, Bd n η then h.choose else ε with hη
    have l : ∀ n, ε ≤ η n ∧ η n ≤ 1 / ε := fun n => by
      simp only [hη]; split_ifs with h
      · exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
      · exact ⟨le_rfl, ε2⟩
    obtain ⟨-, k1, k2⟩ := lim η (fun n => (l n).1) fun n => (l n).2
    have k1 := Metric.tendsto_nhds.1 k1 δ δ0
    have k2 := Metric.tendsto_nhds.1 k2 δ δ0
    filter_upwards [k1, k2] with n g1 g2 η' a1 a2
    by_contra hne
    have ex : ∃ η, Bd n η := ⟨η', a1, a2, hne⟩
    have e : η n = ex.choose := by simp only [hη, dif_pos ex]
    rw [Real.dist_eq, e] at g1 g2
    rw [sub_zero] at g2
    exact ex.choose_spec.2.2 ⟨g1.le, g2.le⟩
  filter_upwards [pos] with n g η a1 a2
  change |cc n η - exp (-(Q / 2))| ≤ δ ∧ |ss n η| ≤ δ
  rcases le_total 0 η with h | h
  · rw [abs_of_nonneg h] at a1 a2; exact g η a1 a2
  · rw [abs_of_nonpos h] at a1 a2
    have k := g (-η) a1 a2
    have e : hs (lam n) (bb lam X n) (m n) (u n) η = fun x => -hs (lam n) (bb lam X n) (m n) (u n) (-η) x := by ext x; unfold hs; ring
    have o : ∀ φ : ι n → ℝ, ls (fun x => m n x * pr (m n) (u n) (f n) x) (-φ) = -ls (fun x => m n x * pr (m n) (u n) (f n) x) φ := fun φ => by unfold ls; rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by simp
    have c1 : cc n η = cc n (-η) := by simp only [hcc]; rw [e, avH_refl]; simp only [o, cos_neg]
    have c2 : ss n η = -ss n (-η) := by
      simp only [hss]; rw [e, avH_refl]; simp only [o, sin_neg]
      unfold avH Zs; simp only [neg_mul, integral_neg, neg_div]
    rw [c1, c2, abs_neg]; exact k

/-- **The average and the other modes are independent in the limit.** -/
theorem joint {S0 M : ℝ} (S00 : 0 < S0) (h1 : ∀ᶠ n in atTop, S0 ≤ sg (lam n) (m n) (b n) (J n) (u n) (t n) 0) (h2 : ∀ᶠ n in atTop, sg (lam n) (m n) (b n) (J n) (u n) (t n) 0 + 1 ≤ M)
    {f q : ∀ n, ι n → ℝ} {F Q1 Q : ℝ} (T : S.Ts f q F Q1 Q) {tn : ℝ → ℝ} (t0 : Tendsto tn (𝓝[>] 0) (𝓝 0))
    (ht : ∀ ε, 0 < ε → Tendsto (fun n => avg (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n) 0) fun φ => tent ε (Yu (lam n) (m n) (u n) φ)) atTop (𝓝 (tn ε)))
    {s χ : ℝ} (hχ : Tendsto (fun n => avg (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n) 0) fun φ => cos (s * Yu (lam n) (m n) (u n) φ)) atTop (𝓝 χ)) :
    Tendsto (fun n => avg (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n) 0) fun φ => cos (s * Yu (lam n) (m n) (u n) φ + ls (fun x => m n x * pr (m n) (u n) (f n) x) φ)) atTop (𝓝 (exp (-(Q / 2)) * χ)) := by
  have Q0 := (S.src_unif S00 h1 h2 T one_pos le_rfl one_pos).1
  set C0 := exp (-(Q / 2)) with hC0
  have C00 : 0 ≤ C0 := (exp_pos _).le
  have C01 : C0 ≤ 1 := exp_le_one_iff.2 (by linarith)
  have v1 := (S.H 0).L.v0
  have M0 : 0 < M := by obtain ⟨n, a, b⟩ := (h1.and h2).exists; linarith
  have cY : ∀ n, Continuous (Yu (lam n) (m n) (u n)) := fun n => by unfold Yu ls; fun_prop
  have cL : ∀ n (r : ι n → ℝ), Continuous (ls r) := fun n r => by unfold ls; fun_prop
  have TF : ∀ n {G : (ι n → ℝ) → ℝ}, Continuous G → (∀ φ, |G φ| ≤ 1) → Tame G := fun n G cG hG => ⟨cG.measurable, 1, 0, zero_le_one, fun φ => by simpa using hG φ⟩
  set a0 : ∀ n, ((ι n → ℝ) → ℝ) → ℝ := fun n p => avg (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n) 0) p with ha0
  set a1 : ∀ n, ((ι n → ℝ) → ℝ) → ℝ := fun n p => avg (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n - bb lam X n) (bb lam X n)) p with ha1
  set g1 : ∀ n, (ι n → ℝ) → ℝ := fun n φ => cos (s * Yu (lam n) (m n) (u n) φ + ls (fun x => m n x * pr (m n) (u n) (f n) x) φ) with hg1
  set g2 : ∀ n, (ι n → ℝ) → ℝ := fun n φ => cos (s * Yu (lam n) (m n) (u n) φ) with hg2
  have d1 : Tendsto (fun n => a1 n (g1 n) - a0 n (g1 n)) atTop (𝓝 0) := S.close h2 (fun n => TF n (by have := cY n; have := cL n; fun_prop) fun φ => abs_cos_le_one _) fun n φ => abs_cos_le_one _
  have d2 : Tendsto (fun n => a1 n (g2 n) - a0 n (g2 n)) atTop (𝓝 0) := S.close h2 (fun n => TF n (by have := cY n; fun_prop) fun φ => abs_cos_le_one _) fun n φ => abs_cos_le_one _
  -- the difference in the model with more mass
  have key : Tendsto (fun n => a1 n (g1 n) - C0 * a1 n (g2 n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ω ω0 => ?_
    have c1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), tn ε < ω / 64 := t0.eventually_lt_const (by positivity)
    have c2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 4 * ε ^ 2 * (M / V1 ^ 2) < ω / 64 := by
      have : Tendsto (fun ε : ℝ => 4 * ε ^ 2 * (M / V1 ^ 2)) (𝓝 0) (𝓝 (4 * 0 ^ 2 * (M / V1 ^ 2))) := (by fun_prop : Continuous fun ε : ℝ => 4 * ε ^ 2 * (M / V1 ^ 2)).tendsto 0
      rw [zero_pow two_ne_zero, mul_zero, zero_mul] at this
      exact (this.mono_left nhdsWithin_le_nhds).eventually_lt_const (by positivity)
    have c3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 / 2 := (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const (by norm_num)
    obtain ⟨ε, e1, e2, e3, e4⟩ := (c1.and (c2.and (c3.and self_mem_nhdsWithin))).exists
    have ε0 : 0 < ε := e4
    have d3 := S.close h2 (F := fun n φ => tent ε (Yu (lam n) (m n) (u n) φ)) (fun n => TF n (by have := cY n; fun_prop) fun φ => by rw [abs_of_nonneg (tent_nn _ _).1]; exact (tent_nn _ _).2) fun n φ => by rw [abs_of_nonneg (tent_nn _ _).1]; exact (tent_nn _ _).2
    have d4 := d3.add (ht ε ε0)
    rw [zero_add] at d4
    have d5 : Tendsto (fun n => vv (lam n) (bb lam X n) (m n) / ε ^ 2) atTop (𝓝 0) := by simpa using S.vl0.div_const (ε ^ 2)
    have d6 : Tendsto (fun n => exp (-(s ^ 2 * vv (lam n) (bb lam X n) (m n) / 2))) atTop (𝓝 1) := by
      have := (continuous_exp.tendsto _).comp ((S.vl0.const_mul (s ^ 2)).div_const 2).neg
      rw [mul_zero, zero_div, neg_zero, exp_zero] at this
      exact this
    filter_upwards [(S.src_unif S00 h1 h2 T ε0 (e3.trans (by norm_num)) (by positivity : 0 < ω / 64)).2, S.mom2 h2, d4.eventually_lt_const e1, d5.eventually_lt_const (by positivity : 0 < ω / 64), d6.eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1)] with n k1 k2 k3 k4 k5
    have h := (S.H n).mix (s := s) (S.bp n) ε0 e3 (by positivity : 0 ≤ ω / 64) C00 C01 (fun x => m n x * pr (m n) (u n) (f n) x) k1
    have k6 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 4 * ε ^ 2)
    have k3' : avg (fun x => lam n * m n x) (b n) (J n + vb (m n) (u n) (t n - bb lam X n) (bb lam X n)) (fun φ => tent ε (Yu (lam n) (m n) (u n) φ)) < ω / 64 := by linarith
    rw [Real.dist_eq, sub_zero]
    change exp _ * |a1 n (g1 n) - C0 * a1 n (g2 n)| ≤ _ at h
    have k7 := mul_le_mul_of_nonneg_right k5 (abs_nonneg (a1 n (g1 n) - C0 * a1 n (g2 n)))
    linarith
  have fin := ((key.sub d1).add (d2.const_mul C0)).add (hχ.const_mul C0)
  simp only [sub_zero, mul_zero, add_zero, zero_add] at fin
  refine fin.congr fun n => ?_
  change _ + C0 * a0 n (g2 n) = a0 n (g1 n)
  ring

end Sq
end DSTriviality.Light1
