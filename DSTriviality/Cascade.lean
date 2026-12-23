import DSTriviality.Modes

/-!
# The variance cascade, steps (iii) and (iv) of Theorem 4

For a tilted measure that satisfies a Poincaré inequality in the coefficients (`Poin`, the output of the Brascamp--Lieb
inequality) and in which the one-point functions do not depend on the point, we bound the variances of the space integrals
of the Wick powers.  The kernels of the note are replaced by sums over modes, so no operator inequality is needed.
-/

open MeasureTheory Filter Topology Real ProbabilityTheory

set_option linter.unusedSectionVars false

namespace DSTriviality

variable {X J : Type*} [MeasurableSpace X] [Fintype J] [DecidableEq J]

/-- Bounded measurable functions. -/
def Bdd (f : X → ℝ) : Prop := Measurable f ∧ ∃ B, ∀ x, |f x| ≤ B

lemma Bdd.mul {f h : X → ℝ} (hf : Bdd f) (hh : Bdd h) : Bdd (fun x => f x * h x) := by
  obtain ⟨mf, B, hB⟩ := hf
  obtain ⟨mh, D, hD⟩ := hh
  refine ⟨mf.mul mh, B * D, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hB x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hB x))

lemma Bdd.int {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Bdd f) : Integrable f μ :=
  hf.2.elim fun _ hB => Modes.bdd_int hf.1 hB

lemma quartic_id : WickField.Quartic (fun p => p) :=
  ⟨measurable_id, 1, one_pos.le, fun p => by simpa using WickField.abs_le_quartic p⟩

lemma quartic_one : WickField.Quartic (fun _ => 1) :=
  ⟨measurable_const, 1, one_pos.le, fun p => by
    have : 0 ≤ p ^ 4 := by positivity
    simpa using this⟩

lemma bdd_one : Bdd (fun _ : X => (1:ℝ)) := ⟨measurable_const, 1, fun _ => by simp⟩

/-- Space integral of `f(x) h(ψ(x))`. -/
noncomputable def sm (μ : Measure X) (g : J → X → ℝ) (f : X → ℝ) (h : ℝ → ℝ) (ω : Coef J) : ℝ :=
  ∫ x, f x * h (field g ω x) ∂μ

/-- Poincaré inequality with constant `γ` for the measure proportional to `exp(-t W)` times the standard Gaussian. -/
def Poin (W : Coef J → ℝ) (t γ : ℝ) : Prop :=
  ∀ (F : Coef J → ℝ) (F' : J → Coef J → ℝ), (∀ i, Continuous (F' i)) →
    (∀ i ω, HasDerivAt (fun τ : ℝ => F (ω + τ • EuclideanSpace.single i 1)) (F' i ω) 0) →
    MemLp F 2 (stdGaussian (Coef J)) → (∀ i, MemLp (F' i) 2 (stdGaussian (Coef J))) →
    tcov (stdGaussian (Coef J)) W t F F ≤ γ * ∑ i, tm (stdGaussian (Coef J)) W t (fun ω => F' i ω ^ 2)

namespace Modes

open WickField

variable {μ : Measure X} [IsFiniteMeasure μ] {g : J → X → ℝ} {G : ℝ}

lemma bdd_mode (m : Modes μ g G) (i : J) : Bdd (g i) := ⟨m.meas i, _, m.mode_abs_le i⟩

lemma field_shift (g : J → X → ℝ) (ω : Coef J) (i : J) (τ : ℝ) (x : X) :
    field g (ω + τ • EuclideanSpace.single i 1) x = field g ω x + τ * g i x := by
  simp only [field, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i] <;> simp +contextual [Pi.single_apply]

lemma field4_le (m : Modes μ g G) (ω : Coef J) (x : X) : field g ω x ^ 4 ≤ G ^ 2 * ‖ω‖ ^ 4 := by
  have := pow_le_pow_left₀ (sq_nonneg _) (m.field_sq_le ω x) 2
  nlinarith

lemma sm_int (m : Modes μ g G) {f : X → ℝ} (hf : Bdd f) {h : ℝ → ℝ} (hh : Quartic h) (ω : Coef J) :
    Integrable (fun x => f x * h (field g ω x)) μ := by
  obtain ⟨mf, B, hB⟩ := hf
  obtain ⟨mh, c, c0, hc⟩ := hh
  refine Modes.bdd_int (mf.mul (mh.comp (m.measx ω))) (B := B * (c * (1 + G ^ 2 * ‖ω‖ ^ 4))) fun x => ?_
  rw [abs_mul]
  refine mul_le_mul (hB x) ((hc _).trans ?_) (abs_nonneg _) ((abs_nonneg _).trans (hB x))
  have := m.field4_le ω x
  gcongr

lemma sm_meas (m : Modes μ g G) {f : X → ℝ} (hf : Bdd f) {h : ℝ → ℝ} (hh : Quartic h) : Measurable (sm μ g f h) := by
  have : Measurable (fun z : Coef J × X => f z.2 * h (field g z.1 z.2)) :=
    (hf.1.comp measurable_snd).mul (hh.1.comp m.meas_field)
  exact (this.stronglyMeasurable.integral_prod_right').measurable

lemma sm_memLp (m : Modes μ g G) {f : X → ℝ} (hf : Bdd f) {h : ℝ → ℝ} (hh : Quartic h) :
    MemLp (sm μ g f h) 2 (stdGaussian (Coef J)) := by
  have hm := m.sm_meas hf hh
  obtain ⟨mf, B, hB⟩ := hf
  obtain ⟨mh, c, c0, hc⟩ := hh
  have n4 : MemLp (fun ω : Coef J => ‖ω‖ ^ 4) 2 (stdGaussian (Coef J)) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa only [← pow_mul] using norm_pow_int (J := J) (4 * 2)
  refine (((memLp_const (1:ℝ)).add (n4.const_mul (G ^ 2))).const_mul (|B| * c * μ.real Set.univ)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  refine (norm_integral_le_of_norm_le_const (C := |B| * (c * (1 + G ^ 2 * ‖ω‖ ^ 4))) (ae_of_all _ fun x => ?_)).trans
    (le_of_eq (by simp only [Pi.add_apply]; ring))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine mul_le_mul ((hB x).trans (le_abs_self B)) ((hc _).trans ?_) (abs_nonneg _) (abs_nonneg _)
  have := m.field4_le ω x
  gcongr

lemma sm_cont (m : Modes μ g G) {f : X → ℝ} (hf : Bdd f) {h : ℝ → ℝ} (hh : Quartic h) (ch : Continuous h) :
    Continuous (sm μ g f h) := by
  refine continuous_iff_continuousAt.2 fun ω₀ => ?_
  have int := fun ω => m.sm_int hf hh ω
  obtain ⟨mf, B, hB⟩ := hf
  obtain ⟨mh, c, c0, hc⟩ := hh
  refine continuousAt_of_dominated (bound := fun _ => |B| * (c * (1 + G ^ 2 * (‖ω₀‖ + 1) ^ 4)))
    (Eventually.of_forall fun ω => (int ω).aestronglyMeasurable) ?_ (integrable_const _)
    (ae_of_all _ fun x => (continuous_const.mul (ch.comp (cont_field g x))).continuousAt)
  filter_upwards [Metric.ball_mem_nhds ω₀ one_pos] with ω hω
  refine ae_of_all _ fun x => ?_
  have hn : ‖ω‖ ≤ ‖ω₀‖ + 1 := by
    have := norm_le_norm_add_norm_sub' ω ω₀
    rw [Metric.mem_ball, dist_eq_norm] at hω
    linarith
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine mul_le_mul ((hB x).trans (le_abs_self B)) ((hc _).trans ?_) (abs_nonneg _) (abs_nonneg _)
  have := m.field4_le ω x
  gcongr
  exact this.trans (by gcongr)

lemma sm_deriv (m : Modes μ g G) {f : X → ℝ} (hf : Bdd f) {h h' : ℝ → ℝ} (hh : Quartic h) (hh' : Quartic h')
    (hd : ∀ p, HasDerivAt h (h' p) p) (i : J) (ω : Coef J) :
    HasDerivAt (fun τ : ℝ => sm μ g f h (ω + τ • EuclideanSpace.single i 1))
      (sm μ g (fun x => f x * g i x) h' ω) 0 := by
  have int := fun ω => m.sm_int hf hh ω
  have int' := m.sm_int (hf.mul (m.bdd_mode i)) hh' ω
  obtain ⟨mf, B, hB⟩ := hf
  obtain ⟨mh, c, c0, hc⟩ := hh'
  have e0 : ω + (0:ℝ) • EuclideanSpace.single i 1 = ω := by simp
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0:ℝ))
    (F := fun τ x => f x * h (field g (ω + τ • EuclideanSpace.single i 1) x))
    (F' := fun τ x => f x * g i x * h' (field g (ω + τ • EuclideanSpace.single i 1) x))
    (bound := fun _ => |B| * √G * (c * (1 + G ^ 2 * (‖ω‖ + 1) ^ 4)))
    (Metric.ball_mem_nhds 0 one_pos) (Eventually.of_forall fun τ => (int _).aestronglyMeasurable) (int _)
    (by simpa only [e0] using int'.aestronglyMeasurable)
    (ae_of_all _ fun x τ hτ => ?_) (integrable_const _) (ae_of_all _ fun x τ _ => ?_)
  · have := key.2
    simp only [e0] at this
    exact this
  · have hn : ‖ω + τ • EuclideanSpace.single i (1:ℝ)‖ ≤ ‖ω‖ + 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, show ‖EuclideanSpace.single i (1:ℝ)‖ = 1 by simp, mul_one]
      rw [mem_ball_zero_iff] at hτ
      linarith
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul (mul_le_mul ((hB x).trans (le_abs_self B)) (m.mode_abs_le i x) (abs_nonneg _) (abs_nonneg _))
      ((hc _).trans ?_) (abs_nonneg _) (by positivity)
    have := m.field4_le (ω + τ • EuclideanSpace.single i 1) x
    gcongr
    exact this.trans (by gcongr)
  · simp only [field_shift]
    have := (hd (field g ω x + τ * g i x)).comp τ (((hasDerivAt_id τ).mul_const (g i x)).const_add (field g ω x))
    exact (this.const_mul (f x)).congr_deriv (by simp; ring)

section tilted
variable {W : Coef J → ℝ} {C t γ : ℝ} (m : Modes μ g G) (mW : Measurable W) (low : ∀ ω, -C ≤ W ω) (hC : 0 ≤ C)
  (ht : t ∈ Set.Icc (0:ℝ) 1)
include m mW low hC ht

/-- If the one-point function is constant, tilted means of space integrals factorise. -/
lemma tm_sm {f : X → ℝ} (hf : Bdd f) {h : ℝ → ℝ} (hh : Quartic h) {c : ℝ}
    (hc : ∀ x, tm (stdGaussian (Coef J)) W t (fun ω => h (field g ω x)) = c) :
    tm (stdGaussian (Coef J)) W t (sm μ g f h) = c * ∫ x, f x ∂μ := by
  have Z := tilt_pos (P := stdGaussian (Coef J)) mW low hC ht
  have fub : Integrable (fun z : Coef J × X => f z.2 * h (field g z.1 z.2) * exp (-(t * W z.1)))
      ((stdGaussian (Coef J)).prod μ) := by
    obtain ⟨mf, B, hB⟩ := hf
    obtain ⟨mh, a, a0, ha⟩ := hh
    have b : Integrable (fun z : Coef J × X => |B| * (a * (1 + G ^ 2 * ‖z.1‖ ^ 4)) * exp C)
        ((stdGaussian (Coef J)).prod μ) :=
      ((((((integrable_const (1:ℝ)).add ((norm_pow_int (J := J) 4).const_mul (G ^ 2))).const_mul a).const_mul |B|).mul_const
        (exp C)).comp_fst μ)
    refine b.mono' ((((mf.comp measurable_snd).mul (mh.comp m.meas_field)).mul
      ((mW.comp measurable_fst).const_mul t).neg.exp).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    refine mul_le_mul (mul_le_mul ((hB _).trans (le_abs_self B)) ((ha _).trans ?_) (abs_nonneg _) (abs_nonneg _))
      (tilt_le mW low hC ht _) (exp_pos _).le (by positivity)
    have := m.field4_le z.1 z.2
    gcongr
  have num : ∀ x, ∫ ω, h (field g ω x) * exp (-(t * W ω)) ∂(stdGaussian (Coef J))
      = c * ∫ ω, exp (-(t * W ω)) ∂(stdGaussian (Coef J)) := fun x => by
    have := hc x
    unfold tm at this
    rwa [div_eq_iff Z.ne'] at this
  unfold tm
  rw [div_eq_iff Z.ne']
  unfold sm
  simp only [← integral_mul_const]
  rw [integral_integral_swap fub]
  simp only [mul_assoc, integral_const_mul, num]
  rw [integral_mul_const]
  ring

lemma second {f : X → ℝ} (hf : Bdd f) {h : ℝ → ℝ} (hh : Quartic h) {c : ℝ}
    (hc : ∀ x, tm (stdGaussian (Coef J)) W t (fun ω => h (field g ω x)) = c) :
    tm (stdGaussian (Coef J)) W t (fun ω => sm μ g f h ω ^ 2)
      = tcov (stdGaussian (Coef J)) W t (sm μ g f h) (sm μ g f h) + (c * ∫ x, f x ∂μ) ^ 2 := by
  unfold tcov
  rw [m.tm_sm mW low hC ht hf hh hc]
  simp only [sq, sub_add_cancel]

/-- One step of the cascade. -/
lemma var_step (hP : Poin W t γ) {f : X → ℝ} (hf : Bdd f) {h h₀ : ℝ → ℝ} (hh : Quartic h) (hh₀ : Quartic h₀)
    (ch : Continuous h₀) {k : ℝ} (hd : ∀ p, HasDerivAt h (k * h₀ p) p) :
    tcov (stdGaussian (Coef J)) W t (sm μ g f h) (sm μ g f h)
      ≤ γ * k ^ 2 * ∑ i, tm (stdGaussian (Coef J)) W t (fun ω => sm μ g (fun x => f x * g i x) h₀ ω ^ 2) := by
  have hq : Quartic (fun p => k * h₀ p) := by
    obtain ⟨mh, c, c0, hc⟩ := hh₀
    refine ⟨mh.const_mul k, |k| * c, by positivity, fun p => ?_⟩
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc p) (abs_nonneg k)
  have e : ∀ i, sm μ g (fun x => f x * g i x) (fun p => k * h₀ p) = fun ω => k * sm μ g (fun x => f x * g i x) h₀ ω := by
    intro i; ext ω
    unfold sm
    rw [← integral_const_mul]
    congr 1; ext x; ring
  have := hP (sm μ g f h) (fun i => sm μ g (fun x => f x * g i x) (fun p => k * h₀ p))
    (fun i => m.sm_cont (hf.mul (m.bdd_mode i)) hq (continuous_const.mul ch))
    (fun i ω => m.sm_deriv hf hh hq hd i ω) (m.sm_memLp hf hh) (fun i => m.sm_memLp (hf.mul (m.bdd_mode i)) hq)
  refine this.trans (le_of_eq ?_)
  simp only [e, mul_pow, tm_const_mul]
  rw [← Finset.mul_sum]; ring

lemma tm_cst (c : ℝ) : tm (stdGaussian (Coef J)) W t (fun _ => c) = c := by
  have := tm_const_mul (P := stdGaussian (Coef J)) (W := W) c (fun _ => 1) t
  rw [tm_one mW low hC ht] at this
  simpa using this

/-- `R₁`: the field itself. -/
lemma lev1 (hP : Poin W t γ) {f : X → ℝ} (hf : Bdd f) :
    tcov (stdGaussian (Coef J)) W t (sm μ g f fun p => p) (sm μ g f fun p => p)
      ≤ γ * ∑ i, (∫ x, f x * g i x ∂μ) ^ 2 := by
  have := m.var_step mW low hC ht hP hf quartic_id quartic_one continuous_const (k := 1)
    (fun p => (hasDerivAt_id p).congr_deriv (by simp))
  simpa only [sm, mul_one, one_pow, m.tm_cst mW low hC ht] using this

/-- `R₂`: the second Wick power. -/
lemma lev2 (hγ : 0 ≤ γ) (hP : Poin W t γ) (c1 : ∀ x, tm (stdGaussian (Coef J)) W t (fun ω => field g ω x) = 0)
    {f : X → ℝ} (hf : Bdd f) :
    tcov (stdGaussian (Coef J)) W t (sm μ g f (w2 G)) (sm μ g f (w2 G))
      ≤ 4 * γ ^ 2 * ∑ i, ∑ j, (∫ x, f x * g i x * g j x ∂μ) ^ 2 := by
  refine (m.var_step mW low hC ht hP hf (quartic_w2 G) quartic_id continuous_id (k := 2) (fun p => ?_)).trans ?_
  · exact ((hasDerivAt_pow 2 p).sub_const G).congr_deriv (by push_cast; ring)
  calc _ ≤ γ * 2 ^ 2 * ∑ i, γ * ∑ j, (∫ x, f x * g i x * g j x ∂μ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        rw [m.second mW low hC ht (hf.mul (m.bdd_mode i)) quartic_id (c := 0) c1]
        simpa using m.lev1 mW low hC ht hP (hf.mul (m.bdd_mode i))
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- `R₃`: the third Wick power.  The mean `a` of the second one enters. -/
lemma lev3 (hγ : 0 ≤ γ) (hP : Poin W t γ) (c1 : ∀ x, tm (stdGaussian (Coef J)) W t (fun ω => field g ω x) = 0)
    {a : ℝ} (c2 : ∀ x, tm (stdGaussian (Coef J)) W t (fun ω => w2 G (field g ω x)) = a)
    {f : X → ℝ} (hf : Bdd f) :
    tcov (stdGaussian (Coef J)) W t (sm μ g f (w3 G)) (sm μ g f (w3 G))
      ≤ 36 * γ ^ 3 * ∑ i, ∑ j, ∑ k, (∫ x, f x * g i x * g j x * g k x ∂μ) ^ 2
        + 9 * γ * a ^ 2 * ∑ i, (∫ x, f x * g i x ∂μ) ^ 2 := by
  refine (m.var_step mW low hC ht hP hf (quartic_w3 G) (quartic_w2 G) (by unfold w2; fun_prop) (k := 3) (fun p => ?_)).trans ?_
  · exact ((hasDerivAt_pow 3 p).sub ((hasDerivAt_id p).const_mul (3 * G))).congr_deriv (by unfold w2; push_cast; ring)
  calc _ ≤ γ * 3 ^ 2 * ∑ i, (4 * γ ^ 2 * (∑ j, ∑ k, (∫ x, f x * g i x * g j x * g k x ∂μ) ^ 2)
          + a ^ 2 * (∫ x, f x * g i x ∂μ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        rw [m.second mW low hC ht (hf.mul (m.bdd_mode i)) (quartic_w2 G) c2, mul_pow]
        exact add_le_add (m.lev2 mW low hC ht hγ hP c1 (hf.mul (m.bdd_mode i))) le_rfl
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- `R₄`, only for the integral over the whole space. -/
lemma lev4 (hγ : 0 ≤ γ) (hP : Poin W t γ) (c1 : ∀ x, tm (stdGaussian (Coef J)) W t (fun ω => field g ω x) = 0)
    {a b : ℝ} (c2 : ∀ x, tm (stdGaussian (Coef J)) W t (fun ω => w2 G (field g ω x)) = a)
    (c3 : ∀ x, tm (stdGaussian (Coef J)) W t (fun ω => w3 G (field g ω x)) = b) :
    tcov (stdGaussian (Coef J)) W t (sm μ g (fun _ => 1) (w4 G)) (sm μ g (fun _ => 1) (w4 G))
      ≤ 576 * γ ^ 4 * ∑ i, ∑ j, ∑ k, ∑ l, (∫ x, g i x * g j x * g k x * g l x ∂μ) ^ 2
        + 144 * γ ^ 2 * a ^ 2 * ∑ i, ∑ j, (∫ x, g i x * g j x ∂μ) ^ 2 := by
  refine (m.var_step mW low hC ht hP bdd_one (quartic_w4 G) (quartic_w3 G) (by unfold w3; fun_prop) (k := 4)
    (fun p => ?_)).trans ?_
  · exact (((hasDerivAt_pow 4 p).sub ((hasDerivAt_pow 2 p).const_mul (6 * G))).add_const (3 * G ^ 2)).congr_deriv
      (by unfold w3; push_cast; ring)
  simp only [one_mul]
  calc _ ≤ γ * 4 ^ 2 * ∑ i, (36 * γ ^ 3 * (∑ j, ∑ k, ∑ l, (∫ x, g i x * g j x * g k x * g l x ∂μ) ^ 2)
          + 9 * γ * a ^ 2 * ∑ j, (∫ x, g i x * g j x ∂μ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        rw [m.second mW low hC ht (m.bdd_mode i) (quartic_w3 G) c3, m.mean i, mul_zero]
        simpa using m.lev3 mW low hC ht hγ hP c1 c2 (m.bdd_mode i)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

end tilted

/-! ### The sums over modes -/

/-- `∬ G(x,z)² dx dz`, written with the modes. -/
noncomputable def Q2 (μ : Measure X) (g : J → X → ℝ) : ℝ := ∑ i, ∑ j, (∫ x, g i x * g j x ∂μ) ^ 2

/-- The propagator. -/
def prop (g : J → X → ℝ) (x z : X) : ℝ := ∑ i, g i x * g i z

lemma prop_abs_le (m : Modes μ g G) (x z : X) : |prop g x z| ≤ G := by
  have G0 : 0 ≤ G := by rw [← m.diag x]; positivity
  refine abs_le_of_sq_le_sq ?_ G0
  calc prop g x z ^ 2 ≤ (∑ i, g i x ^ 2) * ∑ i, g i z ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = G ^ 2 := by rw [m.diag, m.diag, sq]

lemma prop_meas (m : Modes μ g G) : Measurable (fun p : X × X => prop g p.1 p.2) :=
  Finset.measurable_sum _ fun i _ => ((m.meas i).comp measurable_fst).mul ((m.meas i).comp measurable_snd)

lemma prop_pow_int (m : Modes μ g G) (n : ℕ) : Integrable (fun p : X × X => prop g p.1 p.2 ^ n) (μ.prod μ) :=
  (integrable_const (G ^ n)).mono' (m.prop_meas.pow_const n).aestronglyMeasurable (ae_of_all _ fun p => by
    rw [norm_pow, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (m.prop_abs_le _ _) n)

lemma sq_int {f : X → ℝ} : (∫ x, f x ∂μ) ^ 2 = ∫ p, f p.1 * f p.2 ∂(μ.prod μ) := by
  rw [integral_prod_mul, sq]

lemma pair_int {f : X → ℝ} (hf : Bdd f) : Integrable (fun p : X × X => f p.1 * f p.2) (μ.prod μ) :=
  hf.int.mul_prod hf.int

lemma sum2 (m : Modes μ g G) : Q2 μ g = ∫ p, prop g p.1 p.2 ^ 2 ∂(μ.prod μ) := by
  have b := m.bdd_mode
  have i2 : ∀ i j, Integrable (fun p : X × X => (g i p.1 * g j p.1) * (g i p.2 * g j p.2)) (μ.prod μ) :=
    fun i j => pair_int ((b i).mul (b j))
  unfold Q2
  simp only [sq_int]
  simp_rw [← integral_finsetSum _ fun j _ => i2 _ j]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [prop, sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma sum3 (m : Modes μ g G) :
    ∑ i, ∑ j, ∑ k, (∫ x, g i x * g j x * g k x ∂μ) ^ 2 = ∫ p, prop g p.1 p.2 ^ 3 ∂(μ.prod μ) := by
  have b := m.bdd_mode
  have i3 : ∀ i j k, Integrable (fun p : X × X => (g i p.1 * g j p.1 * g k p.1) * (g i p.2 * g j p.2 * g k p.2)) (μ.prod μ) :=
    fun i j k => pair_int (((b i).mul (b j)).mul (b k))
  simp only [sq_int]
  simp_rw [← integral_finsetSum _ fun k _ => i3 _ _ k]
  simp_rw [← integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i3 _ j k]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i3 i j k]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [prop, pow_succ, pow_zero, one_mul, Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma sum4 (m : Modes μ g G) :
    ∑ i, ∑ j, ∑ k, ∑ l, (∫ x, g i x * g j x * g k x * g l x ∂μ) ^ 2 = ∫ p, prop g p.1 p.2 ^ 4 ∂(μ.prod μ) := by
  have b := m.bdd_mode
  have i4 : ∀ i j k l, Integrable (fun p : X × X => (g i p.1 * g j p.1 * g k p.1 * g l p.1)
      * (g i p.2 * g j p.2 * g k p.2 * g l p.2)) (μ.prod μ) :=
    fun i j k l => pair_int ((((b i).mul (b j)).mul (b k)).mul (b l))
  simp only [sq_int]
  simp_rw [← integral_finsetSum _ fun l _ => i4 _ _ _ l]
  simp_rw [← integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i4 _ _ k l]
  simp_rw [← integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i4 _ j k l]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => i4 i j k l]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [prop, pow_succ, pow_zero, one_mul, Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by ring

/-- `|∬ G³| ≤ G_L ∬ G²`. -/
lemma sum3_le (m : Modes μ g G) : ∑ i, ∑ j, ∑ k, (∫ x, g i x * g j x * g k x ∂μ) ^ 2 ≤ G * Q2 μ g := by
  rw [m.sum3, m.sum2, ← integral_const_mul]
  refine integral_mono (m.prop_pow_int 3) ((m.prop_pow_int 2).const_mul G) fun p => ?_
  have := (le_abs_self _).trans (m.prop_abs_le p.1 p.2)
  change prop g p.1 p.2 ^ 3 ≤ G * prop g p.1 p.2 ^ 2
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (prop g p.1 p.2))]

/-- `∬ G⁴ ≤ G_L² ∬ G²`. -/
lemma sum4_le (m : Modes μ g G) :
    ∑ i, ∑ j, ∑ k, ∑ l, (∫ x, g i x * g j x * g k x * g l x ∂μ) ^ 2 ≤ G ^ 2 * Q2 μ g := by
  rw [m.sum4, m.sum2, ← integral_const_mul]
  refine integral_mono (m.prop_pow_int 4) ((m.prop_pow_int 2).const_mul (G ^ 2)) fun p => ?_
  have h : prop g p.1 p.2 ^ 2 ≤ G ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (m.prop_abs_le _ _) 2
  change prop g p.1 p.2 ^ 4 ≤ G ^ 2 * prop g p.1 p.2 ^ 2
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (prop g p.1 p.2))]

end Modes

end DSTriviality
