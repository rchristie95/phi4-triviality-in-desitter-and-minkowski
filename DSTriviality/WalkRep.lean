import DSTriviality.Walk
import DSTriviality.Griffiths2
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The random-walk representation of Brydges, Fröhlich and Spencer, for finite lattice `φ⁴`

One integration by parts in the field at `x`, together with an integral over a time `s` at `x`, gives an exact recursion for
`∫ φ_x p(φ) weight`.  Iterating it gives the sum over walks, and the remainder tends to zero because of the quartic decay in the
local times.  Nothing is assumed beyond ferromagnetic symmetric couplings and positive couplings `lam`.
-/

open MeasureTheory Filter Topology Real Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Walk

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {lam : ι → ℝ} {J : Matrix ι ι ℝ}

/-- Unnormalised expectation. -/
noncomputable def wI (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (p : (ι → ℝ) → ℝ) : ℝ := ∫ φ, p φ * weight lam b J φ

/-- The mass parameters after local times `t`. -/
def shb (lam b t : ι → ℝ) : ι → ℝ := fun i => b i + 2 * lam i * t i

/-- The factor `exp(-∑ (λ t² + b t))`. -/
noncomputable def loc (lam b t : ι → ℝ) : ℝ := exp (-∑ i, (lam i * t i ^ 2 + b i * t i))

lemma loc_add (lam b t t' : ι → ℝ) : loc lam b (t + t') = loc lam b t * loc lam (shb lam b t) t' := by
  unfold loc shb
  rw [← exp_add, ← neg_add, ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring

lemma shb_add (lam b t t' : ι → ℝ) : shb lam b (t + t') = shb lam (shb lam b t) t' := by
  ext i; simp only [shb, Pi.add_apply]; ring

lemma loc_pos (lam b t : ι → ℝ) : 0 < loc lam b t := exp_pos _

/-! ### Integration by parts -/

lemma single_at (φ : ι → ℝ) (x : ι) (t : ℝ) (i : ι) :
    (φ + t • (Pi.single x 1 : ι → ℝ)) i = φ i + t * (if i = x then 1 else 0) := by
  simp [Pi.single_apply]

lemma weight_line (hs : J.IsSymm) (b φ : ι → ℝ) (x : ι) :
    HasLineDerivAt ℝ (weight lam b J) (-(lam x * φ x ^ 3 + b x * φ x - ∑ z, J x z * φ z) * weight lam b J φ) φ
      (Pi.single x 1) := by
  unfold HasLineDerivAt weight site pair
  simp only [single_at]
  set d : ι → ℝ := fun i => if i = x then 1 else 0 with hd
  have c : ∀ i, HasDerivAt (fun t : ℝ => φ i + t * d i) (d i) 0 := fun i =>
    (((hasDerivAt_id (0:ℝ)).mul_const (d i)).const_add (φ i)).congr_deriv (by simp)
  have s1 : HasDerivAt (fun t : ℝ => ∑ i, (lam i / 4 * (φ i + t * d i) ^ 4 + b i / 2 * (φ i + t * d i) ^ 2))
      (∑ i, (lam i * φ i ^ 3 + b i * φ i) * d i) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact ((((c i).pow 4).const_mul (lam i / 4)).add (((c i).pow 2).const_mul (b i / 2))).congr_deriv (by
      simp only [zero_mul, add_zero]; push_cast; ring)
  have s2 : HasDerivAt (fun t : ℝ => ∑ i, ∑ j, J i j * (φ i + t * d i) * (φ j + t * d j))
      (∑ i, ∑ j, (J i j * d i * φ j + J i j * φ i * d j)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact (((c i).const_mul (J i j)).mul (c j)).congr_deriv (by simp only [zero_mul, add_zero])
  have v1 : ∑ i, (lam i * φ i ^ 3 + b i * φ i) * d i = lam x * φ x ^ 3 + b x * φ x := by
    simp [hd]
  have v2 : ∑ i, ∑ j, (J i j * d i * φ j + J i j * φ i * d j) = 2 * ∑ z, J x z * φ z := by
    simp only [Finset.sum_add_distrib]
    have a : ∑ i, ∑ j, J i j * d i * φ j = ∑ z, J x z * φ z := by
      rw [Finset.sum_eq_single x (fun i _ hi => by simp [hd, hi]) (by simp)]; simp [hd]
    have b' : ∑ i, ∑ j, J i j * φ i * d j = ∑ z, J x z * φ z := by
      rw [Finset.sum_comm, Finset.sum_eq_single x (fun i _ hi => by simp [hd, hi]) (by simp)]
      exact Finset.sum_congr rfl fun i _ => by simp [hd, hs.apply x i]
    rw [a, b']; ring
  have := ((s1.neg).add (s2.const_mul (1 / 2))).exp
  refine this.congr_deriv ?_
  rw [v1, v2]
  simp only [zero_mul, add_zero, Pi.add_apply, Pi.neg_apply]
  ring

lemma Tame.add {p q : (ι → ℝ) → ℝ} (hp : Tame p) (hq : Tame q) : Tame (fun φ => p φ + q φ) := by
  obtain ⟨mp, C, c, C0, hC⟩ := hp
  obtain ⟨mq, D, d, D0, hD⟩ := hq
  refine ⟨mp.add mq, C + D, max c d, add_nonneg C0 D0, fun φ => (abs_add_le _ _).trans ?_⟩
  have n := nsq_nonneg φ
  rw [add_mul]
  refine add_le_add ((hC φ).trans ?_) ((hD φ).trans ?_)
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

lemma tame_pow (i : ι) (n : ℕ) : Tame (fun φ : ι → ℝ => φ i ^ n) := by
  induction n with
  | zero => simpa using Tame.const (ι := ι) 1
  | succ n ih => simpa only [pow_succ] using ih.mul (.coord i)

/-- The Schwinger--Dyson equation. -/
lemma schwinger (hl : ∀ i, 0 < lam i) (hs : J.IsSymm) (b : ι → ℝ) (x : ι) {p p' : (ι → ℝ) → ℝ} (tp : Tame p) (tp' : Tame p')
    (hp : ∀ φ, HasLineDerivAt ℝ p (p' φ) φ (Pi.single x 1)) :
    lam x * wI lam b J (fun φ => φ x ^ 2 * (φ x * p φ)) + b x * wI lam b J (fun φ => φ x * p φ)
      = wI lam b J p' + ∑ z, J x z * wI lam b J (fun φ => φ z * p φ) := by
  have t3 := (tame_pow x 2).mul ((Tame.coord x).mul tp)
  have t1 := (Tame.coord x).mul tp
  have tz := fun z => (Tame.coord z).mul tp
  have i3 := (tame_int (b := b) hl J t3).const_mul (lam x)
  have i1 := (tame_int (b := b) hl J t1).const_mul (b x)
  have iz := fun z => (tame_int (b := b) hl J (tz z)).const_mul (J x z)
  have isum := integrable_finsetSum Finset.univ fun z _ => iz z
  have e : ∀ φ : ι → ℝ, p φ * (-(lam x * φ x ^ 3 + b x * φ x - ∑ z, J x z * φ z) * weight lam b J φ)
      = ∑ z, J x z * (φ z * p φ * weight lam b J φ)
        - (lam x * (φ x ^ 2 * (φ x * p φ) * weight lam b J φ) + b x * (φ x * p φ * weight lam b J φ)) := fun φ => by
    have : ∑ z, J x z * (φ z * p φ * weight lam b J φ) = (∑ z, J x z * φ z) * (p φ * weight lam b J φ) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [this]; ring
  have i31 : Integrable (fun φ : ι → ℝ => lam x * (φ x ^ 2 * (φ x * p φ) * weight lam b J φ)
      + b x * (φ x * p φ * weight lam b J φ)) := i3.add i1
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure (ι → ℝ)))
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := p) (f' := p') (g := weight lam b J)
    (g' := fun φ => -(lam x * φ x ^ 3 + b x * φ x - ∑ z, J x z * φ z) * weight lam b J φ) (v := Pi.single x 1)
    (by simpa using tame_int (b := b) hl J tp')
    (by
      simp only [ContinuousLinearMap.mul_apply', e]
      exact isum.sub i31)
    (by simpa using tame_int (b := b) hl J tp) (fun φ _ => hp φ) (fun φ _ => weight_line hs b φ x)
  simp only [ContinuousLinearMap.mul_apply', e] at key
  rw [integral_sub isum i31, integral_add i3 i1, integral_finsetSum _ fun z _ => iz z] at key
  simp only [integral_const_mul] at key
  unfold wI
  linarith

/-- Changing the mass at `x` is a change of the diagonal of the pair coupling. -/
lemma weight_shift (b : ι → ℝ) (x : ι) (s : ℝ) :
    weight lam (shb lam b (Pi.single x s)) J = weight lam b (J + s • Matrix.diagonal (Pi.single x (-(2 * lam x)))) := by
  have : s • Matrix.diagonal (Pi.single x (-(2 * lam x)) : ι → ℝ) = Matrix.diagonal (s • Pi.single x (-(2 * lam x))) := by
    rw [Matrix.diagonal_smul]
  rw [this, weight_diagonal]
  congr 1; ext i
  by_cases h : i = x
  · subst h; simp [shb]; ring
  · simp [shb, h]

lemma pair_shift (φ : ι → ℝ) (x : ι) : pair (Matrix.diagonal (Pi.single x (-(2 * lam x)))) φ = -(lam x * φ x ^ 2) := by
  unfold pair
  have : ∀ i, ∑ j, Matrix.diagonal (Pi.single x (-(2 * lam x)) : ι → ℝ) i j * φ i * φ j
      = (Pi.single x (-(2 * lam x)) : ι → ℝ) i * φ i * φ i := fun i => by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj]; ring) (by simp),
      Matrix.diagonal_apply_eq]
  simp only [this]
  rw [Finset.sum_eq_single x (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same]
  ring

lemma weight_anti (hl : ∀ i, 0 < lam i) (b φ : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) :
    weight lam (shb lam b t) J φ ≤ weight lam b J φ := by
  unfold weight site shb
  refine exp_le_exp.mpr (add_le_add (neg_le_neg (Finset.sum_le_sum fun i _ => ?_)) le_rfl)
  have : 0 ≤ lam i * t i * φ i ^ 2 := mul_nonneg (mul_nonneg (hl i).le (ht i)) (sq_nonneg _)
  linarith

lemma wI_abs_le (hl : ∀ i, 0 < lam i) (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) {p : (ι → ℝ) → ℝ} (tp : Tame p) :
    |wI lam (shb lam b t) J p| ≤ wI lam b J (fun φ => |p φ|) := by
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono (tame_int hl J tp).abs (tame_int hl J tp.abs) fun φ => ?_
  simp only [abs_mul, weight, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (weight_anti hl b φ ht) (abs_nonneg _)

lemma loc_single (b : ι → ℝ) (x : ι) (s : ℝ) : loc lam b (Pi.single x s) = exp (-(lam x * s ^ 2 + b x * s)) := by
  unfold loc
  congr 2
  rw [Finset.sum_eq_single x (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same]

lemma single_nonneg' (x : ι) {s : ℝ} (hs : 0 ≤ s) : (0 : ι → ℝ) ≤ Pi.single x s := fun i => by
  by_cases h : i = x
  · subst h; simpa using hs
  · simp [h]

/-- **One step of the walk.** -/
lemma one_step (hl : ∀ i, 0 < lam i) (hs : J.IsSymm) (b : ι → ℝ) (x : ι) {p p' : (ι → ℝ) → ℝ} (tp : Tame p) (tp' : Tame p')
    (hp : ∀ φ, HasLineDerivAt ℝ p (p' φ) φ (Pi.single x 1))
    (nn : ∀ b, 0 ≤ wI lam b J p' + ∑ z, J x z * wI lam b J (fun φ => φ z * p φ)) :
    ENNReal.ofReal (wI lam b J (fun φ => φ x * p φ)) = stay x (fun t => ENNReal.ofReal (loc lam b t
      * (wI lam (shb lam b t) J p' + ∑ z, J x z * wI lam (shb lam b t) J (fun φ => φ z * p φ)))) := by
  have t1 := (Tame.coord x).mul tp
  set N : ℝ → ℝ := fun s => wI lam (shb lam b (Pi.single x s)) J p'
    + ∑ z, J x z * wI lam (shb lam b (Pi.single x s)) J (fun φ => φ z * p φ) with hN
  set A : ℝ → ℝ := fun s => exp (-(lam x * s ^ 2 + b x * s)) * wI lam (shb lam b (Pi.single x s)) J (fun φ => φ x * p φ) with hA
  have dA : ∀ s, HasDerivAt A (-(exp (-(lam x * s ^ 2 + b x * s)) * N s)) s := fun s => by
    have d1 : HasDerivAt (fun s => exp (-(lam x * s ^ 2 + b x * s))) (exp (-(lam x * s ^ 2 + b x * s)) * -(2 * lam x * s + b x)) s :=
      ((((hasDerivAt_pow 2 s).const_mul (lam x)).add ((hasDerivAt_id s).const_mul (b x))).neg.exp).congr_deriv (by
        push_cast; simp only [Pi.neg_apply, Pi.add_apply, id]; ring)
    have d2 : HasDerivAt (fun s => wI lam (shb lam b (Pi.single x s)) J (fun φ => φ x * p φ))
        (-(lam x * wI lam (shb lam b (Pi.single x s)) J (fun φ => φ x ^ 2 * (φ x * p φ)))) s := by
      have := integral_deriv (b := b) hl J (Matrix.diagonal (Pi.single x (-(2 * lam x)))) t1 s
      simp only [← weight_shift, pair_shift] at this
      refine this.congr_deriv ?_
      unfold wI
      rw [← integral_const_mul, ← integral_neg]
      congr 1; ext φ; ring
    refine (d1.mul d2).congr_deriv ?_
    have sd := schwinger hl hs (shb lam b (Pi.single x s)) x tp tp' hp
    have eb : shb lam b (Pi.single x s) x = b x + 2 * lam x * s := by simp [shb]
    rw [eb] at sd
    simp only [hN]
    rw [← sd]; ring
  have lim : Tendsto A atTop (𝓝 0) := by
    set M := wI lam b J (fun φ => |φ x * p φ|)
    have g : Tendsto (fun s : ℝ => exp (-(lam x * s ^ 2 + b x * s)) * M) atTop (𝓝 0) := by
      have q : Tendsto (fun s : ℝ => lam x * s ^ 2 + b x * s) atTop atTop := by
        have : Tendsto (fun s : ℝ => s * (lam x * s + b x)) atTop atTop :=
          tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (hl x)))
        exact this.congr fun s => by ring
      simpa using (tendsto_exp_neg_atTop_nhds_zero.comp q).mul_const M
    refine squeeze_zero_norm' ?_ g
    filter_upwards [eventually_ge_atTop 0] with s hs0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (wI_abs_le hl b (single_nonneg' x hs0) t1) (exp_pos _).le
  have neg : ∀ s, -(exp (-(lam x * s ^ 2 + b x * s)) * N s) ≤ 0 := fun s =>
    neg_nonpos.2 (mul_nonneg (exp_pos _).le (nn _))
  have int := integrableOn_Ioi_deriv_of_nonpos' (a := 0) (fun s _ => dA s) (fun s _ => neg s) lim
  have val := integral_Ioi_of_hasDerivAt_of_nonpos' (a := 0) (fun s _ => dA s) (fun s _ => neg s) lim
  have A0 : A 0 = wI lam b J (fun φ => φ x * p φ) := by
    have : shb lam b (Pi.single x 0) = b := by ext i; simp [shb]
    simp only [hA, this]; simp
  rw [integral_neg, zero_sub, neg_inj, A0] at val
  unfold stay
  simp only [loc_single]
  have int' : IntegrableOn (fun s => exp (-(lam x * s ^ 2 + b x * s)) * N s) (Ioi 0) :=
    (Integrable.neg int).congr (ae_of_all _ fun s => by simp only [Pi.neg_apply, neg_neg])
  rw [← val, ofReal_integral_eq_lintegral_ofReal int'
    (ae_of_all _ fun s => mul_nonneg (exp_pos _).le (nn _))]

/-! ### The sum over walks -/

/-- Step weights. -/
noncomputable def Je (J : Matrix ι ι ℝ) (a b : ι) : ℝ≥0∞ := ENNReal.ofReal (J a b)

/-- The functional of the local times that the walks integrate. -/
noncomputable def Kt (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (q : (ι → ℝ) → ℝ) (t : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (loc lam b t * wI lam (shb lam b t) J q)

lemma loc_meas (b : ι → ℝ) : Measurable (loc lam b) := by unfold loc; fun_prop

lemma wI_meas (b : ι → ℝ) {q : (ι → ℝ) → ℝ} (mq : Measurable q) : Measurable (fun t => wI lam (shb lam b t) J q) := by
  have : Measurable (fun z : (ι → ℝ) × (ι → ℝ) => q z.2 * weight lam (shb lam b z.1) J z.2) := by
    refine (mq.comp measurable_snd).mul ?_
    unfold weight site pair shb
    fun_prop
  exact (this.stronglyMeasurable.integral_prod_right').measurable

lemma Kt_meas (b : ι → ℝ) {q : (ι → ℝ) → ℝ} (mq : Measurable q) : Measurable (Kt lam b J q) :=
  ((loc_meas b).mul (wI_meas b mq)).ennreal_ofReal

lemma Kt_shift (b t t' : ι → ℝ) (q : (ι → ℝ) → ℝ) :
    ENNReal.ofReal (loc lam b t) * Kt lam (shb lam b t) J q t' = Kt lam b J q (t + t') := by
  unfold Kt
  rw [← ENNReal.ofReal_mul (loc_pos _ _ _).le, loc_add, shb_add, mul_assoc]

/-- What is left after `n` steps. -/
noncomputable def rem (lam : ι → ℝ) (J : Matrix ι ι ℝ) (p : (ι → ℝ) → ℝ) : ℕ → (ι → ℝ) → ι → ℝ≥0∞
  | 0, b, x => ENNReal.ofReal (wI lam b J (fun φ => φ x * p φ))
  | n + 1, b, x => ∑ z, Je J x z * stay x (fun t => ENNReal.ofReal (loc lam b t) * rem lam J p n (shb lam b t) z)

lemma rem_meas {p : (ι → ℝ) → ℝ} (tp : Tame p) (n : ℕ) : ∀ x, ∀ {α : Type u} [MeasurableSpace α] {f : α → ι → ℝ}, Measurable f →
    Measurable (fun a => rem lam J p n (f a) x) := by
  induction n with
  | zero =>
    intro x α _ f hf
    unfold rem
    have : Measurable (fun z : α × (ι → ℝ) => z.2 x * p z.2 * weight lam (f z.1) J z.2) := by
      refine ((((Tame.coord x).mul tp).1).comp measurable_snd).mul ?_
      have hf' : ∀ i, Measurable fun z : α × (ι → ℝ) => f z.1 i := fun i =>
        (measurable_pi_apply i).comp (hf.comp measurable_fst)
      unfold weight site pair
      fun_prop
    exact (this.stronglyMeasurable.integral_prod_right').measurable.ennreal_ofReal
  | succ n ih =>
    intro x α _ f hf
    unfold rem
    refine Finset.measurable_fun_sum _ fun z _ => Measurable.const_mul ?_ _
    refine stay_meas x (F := fun a t => ENNReal.ofReal (loc lam (f a) t) * rem lam J p n (shb lam (f a) t) z) ?_
    have hf' : ∀ i, Measurable fun z : α × (ι → ℝ) => f z.1 i := fun i =>
      (measurable_pi_apply i).comp (hf.comp measurable_fst)
    refine Measurable.mul (Measurable.ennreal_ofReal ?_) (ih z (α := α × (ι → ℝ)) (f := fun q => shb lam (f q.1) q.2) ?_)
    · change Measurable fun q : α × (ι → ℝ) => loc lam (f q.1) q.2
      unfold loc; fun_prop
    · unfold shb; exact measurable_pi_iff.2 fun i => by fun_prop

/-- Quartic decay beats any exponential in the local times. -/
lemma loc_le (hl : ∀ i, 0 < lam i) (b : ι → ℝ) (c : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t : ι → ℝ, loc lam b t ≤ C * exp (-(c * ∑ i, t i)) := by
  refine ⟨exp (∑ i, (c - b i) ^ 2 / (4 * lam i)), (exp_pos _).le, fun t => ?_⟩
  unfold loc
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := hl i
  have h2 : 0 ≤ (2 * lam i * t i - (c - b i)) ^ 2 / (4 * lam i) := by positivity
  have h3 : (2 * lam i * t i - (c - b i)) ^ 2 / (4 * lam i) = lam i * t i ^ 2 - (c - b i) * t i + (c - b i) ^ 2 / (4 * lam i) := by
    field_simp; ring
  linarith

lemma stay_exp (x : ι) {c : ℝ} (hc : 0 < c) :
    stay x (fun t => ENNReal.ofReal (exp (-(c * ∑ i, t i)))) = ENNReal.ofReal c⁻¹ := by
  unfold stay
  have e : ∀ s : ℝ, ∑ i, (Pi.single x s : ι → ℝ) i = s := fun s => by simp
  simp only [e]
  have h : ∀ s : ℝ, -(c * s) = -c * s := fun s => by ring
  simp only [h]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) 0) (ae_of_all _ fun s => (exp_pos _).le),
    integral_exp_mul_Ioi (by linarith) 0]
  simp [neg_div]

lemma rem_le (hl : ∀ i, 0 < lam i) (hJ : EntryNonneg J) {p : (ι → ℝ) → ℝ} (tp : Tame p) (b : ι → ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n x, rem lam J p n b x ≤ C * (1 / 2) ^ n := by
  set S := ∑ x, ∑ z, J x z with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => hJ x z
  set c := 2 * (S + 1) with hc
  have c0 : 0 < c := by positivity
  obtain ⟨D, D0, hD⟩ := loc_le hl b c
  set M := ∑ z, wI lam b J (fun φ => |φ z * p φ|) with hM
  have Mz : ∀ z, 0 ≤ wI lam b J (fun φ => |φ z * p φ|) := fun z =>
    integral_nonneg fun φ => mul_nonneg (abs_nonneg _) (exp_pos _).le
  have M0 : 0 ≤ M := Finset.sum_nonneg fun z _ => Mz z
  have row : ∀ x, ∑ z, Je J x z ≤ ENNReal.ofReal S := fun x => by
    unfold Je
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => hJ x z]
    exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun x => ∑ z, J x z)
      (fun x _ => Finset.sum_nonneg fun z _ => hJ x z) (Finset.mem_univ x))
  have half : ENNReal.ofReal S * ENNReal.ofReal c⁻¹ ≤ 1 / 2 := by
    rw [← ENNReal.ofReal_mul S0, show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, div_le_iff₀ c0, hc]; linarith
  have key : ∀ n x (t : ι → ℝ), 0 ≤ t → ENNReal.ofReal (loc lam b t) * rem lam J p n (shb lam b t) x
      ≤ ENNReal.ofReal (D * M) * (1 / 2) ^ n * ENNReal.ofReal (exp (-(c * ∑ i, t i))) := by
    intro n
    induction n with
    | zero =>
      intro x t ht
      unfold rem
      rw [pow_zero, mul_one, ← ENNReal.ofReal_mul (loc_pos _ _ _).le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := (le_abs_self _).trans (wI_abs_le (J := J) hl b ht ((Tame.coord x).mul tp))
      have h2 := Finset.single_le_sum (f := fun z => wI lam b J (fun φ => |φ z * p φ|)) (fun z _ => Mz z) (Finset.mem_univ x)
      calc _ ≤ loc lam b t * M := mul_le_mul_of_nonneg_left (h1.trans h2) (loc_pos _ _ _).le
        _ ≤ D * exp (-(c * ∑ i, t i)) * M := mul_le_mul_of_nonneg_right (hD t) M0
        _ = _ := by ring
    | succ n ih =>
      intro x t ht
      unfold rem
      rw [Finset.mul_sum]
      have e : ∀ z, ENNReal.ofReal (loc lam b t) * (Je J x z * stay x (fun t' => ENNReal.ofReal (loc lam (shb lam b t) t')
            * rem lam J p n (shb lam (shb lam b t) t') z))
          ≤ Je J x z * (ENNReal.ofReal (D * M) * (1 / 2) ^ n * ENNReal.ofReal (exp (-(c * ∑ i, t i))) * ENNReal.ofReal c⁻¹) := by
        intro z
        have m : Measurable fun t' : ι → ℝ => ENNReal.ofReal (loc lam (shb lam b t) t') * rem lam J p n (shb lam (shb lam b t) t') z :=
          ((loc_meas _).ennreal_ofReal).mul (rem_meas tp n z (by unfold shb; exact measurable_pi_iff.2 fun i => by fun_prop))
        rw [mul_left_comm, ← stay_mul x m]
        refine mul_le_mul_right ?_ _
        rw [← stay_exp x c0, ← stay_mul x (by fun_prop)]
        refine stay_mono x fun t' ht' => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (loc_pos _ _ _).le, ← loc_add, ← shb_add]
        refine (ih z (t + t') (add_nonneg ht ht')).trans (le_of_eq ?_)
        rw [mul_assoc _ (ENNReal.ofReal (exp _)) (ENNReal.ofReal (exp _)), ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
        congr 3
        simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
      refine (Finset.sum_le_sum fun z _ => e z).trans ?_
      rw [← Finset.sum_mul]
      calc _ ≤ ENNReal.ofReal S * (ENNReal.ofReal (D * M) * (1 / 2) ^ n * ENNReal.ofReal (exp (-(c * ∑ i, t i)))
              * ENNReal.ofReal c⁻¹) := mul_le_mul_left (row x) _
        _ = ENNReal.ofReal S * ENNReal.ofReal c⁻¹ * (ENNReal.ofReal (D * M) * (1 / 2) ^ n * ENNReal.ofReal (exp (-(c * ∑ i, t i)))) := by
            ring
        _ ≤ 1 / 2 * (ENNReal.ofReal (D * M) * (1 / 2) ^ n * ENNReal.ofReal (exp (-(c * ∑ i, t i)))) := mul_le_mul_left half _
        _ = _ := by rw [pow_succ]; ring
  refine ⟨ENNReal.ofReal (D * M), ENNReal.ofReal_ne_top, fun n x => ?_⟩
  have := key n x 0 le_rfl
  have z1 : loc lam b 0 = 1 := by simp [loc]
  have z2 : shb lam b 0 = b := by ext i; simp [shb]
  simpa [z1, z2] using this

/-- **The random-walk representation.**  `p` is an observable whose derivative at `x` is `∑ j, δ_{x, y j} q j`. -/
theorem walk_rep (hl : ∀ i, 0 < lam i) (hJ : EntryNonneg J) (hs : J.IsSymm) {κ : Type*} [Fintype κ] [DecidableEq κ] (y : κ → ι)
    {p : (ι → ℝ) → ℝ} {q : κ → (ι → ℝ) → ℝ} (tp : Tame p) (tq : ∀ j, Tame (q j))
    (hp : ∀ x φ, HasLineDerivAt ℝ p (∑ j, if x = y j then q j φ else 0) φ (Pi.single x 1))
    (nq : ∀ b j, 0 ≤ wI lam b J (q j)) (np : ∀ b z, 0 ≤ wI lam b J (fun φ => φ z * p φ)) (b : ι → ℝ) (x : ι) :
    ENNReal.ofReal (wI lam b J (fun φ => φ x * p φ)) = ∑ j, wks (Je J) x (y j) (Kt lam b J (q j)) := by
  have wq : ∀ b x, wI lam b J (fun φ => ∑ j, if x = y j then q j φ else 0) = ∑ j, if x = y j then wI lam b J (q j) else 0 := by
    intro b x
    have ij : ∀ j, Integrable (fun φ => (if x = y j then q j φ else 0) * weight lam b J φ) := fun j => by
      split_ifs
      · exact tame_int hl J (tq j)
      · simp
    unfold wI
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ => ij j]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have tsum' : ∀ x, Tame (fun φ => ∑ j, if x = y j then q j φ else 0) := fun x => by
    have h : ∀ s : Finset κ, Tame (fun φ => ∑ j ∈ s, if x = y j then q j φ else 0) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using Tame.const (ι := ι) 0
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        refine Tame.add (p := fun φ => if x = y a then q a φ else 0) ?_ ih
        split_ifs
        · exact tq a
        · exact Tame.const 0
    exact h Finset.univ
  have nq' : ∀ b x, 0 ≤ ∑ j, if x = y j then wI lam b J (q j) else 0 := fun b x =>
    Finset.sum_nonneg fun j _ => by split_ifs; exacts [nq b j, le_rfl]
  -- one step
  have step : ∀ b x, rem lam J p 0 b x = ∑ j, wk (Je J) 0 x (y j) (Kt lam b J (q j)) + rem lam J p 1 b x := by
    intro b x
    have h := one_step hl hs b x tp (tsum' x) (hp x) fun b => by
      rw [wq]; exact add_nonneg (nq' b x) (Finset.sum_nonneg fun z _ => mul_nonneg (hJ x z) (np b z))
    have e : ∀ t, ENNReal.ofReal (loc lam b t * (wI lam (shb lam b t) J (fun φ => ∑ j, if x = y j then q j φ else 0)
          + ∑ z, J x z * wI lam (shb lam b t) J (fun φ => φ z * p φ)))
        = (∑ j, if x = y j then Kt lam b J (q j) t else 0)
          + ∑ z, Je J x z * (ENNReal.ofReal (loc lam b t) * rem lam J p 0 (shb lam b t) z) := by
      intro t
      have L := (loc_pos lam b t).le
      rw [wq, mul_add, ENNReal.ofReal_add (mul_nonneg L (nq' _ x))
        (mul_nonneg L (Finset.sum_nonneg fun z _ => mul_nonneg (hJ x z) (np _ z))), Finset.mul_sum, Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg L (by split_ifs; exacts [nq _ j, le_rfl]),
        ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg L (mul_nonneg (hJ x z) (np _ z))]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rfl
        · simp
      · refine Finset.sum_congr rfl fun z _ => ?_
        unfold rem Je
        rw [← ENNReal.ofReal_mul L, ← ENNReal.ofReal_mul (hJ x z)]
        congr 1; ring
    have m0 : ∀ j, Measurable fun t => if x = y j then Kt lam b J (q j) t else 0 := fun j => by
      split_ifs
      · exact Kt_meas b (tq j).1
      · exact measurable_const
    have mz : ∀ z, Measurable fun t => ENNReal.ofReal (loc lam b t) * rem lam J p 0 (shb lam b t) z := fun z =>
      ((loc_meas b).ennreal_ofReal).mul (rem_meas tp 0 z (by unfold shb; exact measurable_pi_iff.2 fun i => by fun_prop))
    simp only [e] at h
    rw [stay_add x (Finset.measurable_fun_sum _ fun j _ => m0 j), stay_sum x _ m0, stay_sum x _ fun z => (mz z).const_mul _] at h
    change ENNReal.ofReal _ = _
    rw [h]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      unfold wk
      split_ifs
      · rfl
      · simp [stay]
    · exact Finset.sum_congr rfl fun z _ => stay_mul x (mz z) _
  -- one more step in the remainder
  have rstep : ∀ n b x, rem lam J p n b x = ∑ j, wk (Je J) n x (y j) (Kt lam b J (q j)) + rem lam J p (n + 1) b x := by
    intro n
    induction n with
    | zero => exact step
    | succ n ih =>
      intro b x
      have mr : ∀ n z, Measurable fun t => ENNReal.ofReal (loc lam b t) * rem lam J p n (shb lam b t) z := fun n z =>
        ((loc_meas b).ennreal_ofReal).mul (rem_meas tp n z (by unfold shb; exact measurable_pi_iff.2 fun i => by fun_prop))
      have mk : ∀ z j, Measurable fun t => wk (Je J) n z (y j) (fun t' => Kt lam b J (q j) (t + t')) := fun z j =>
        wk_meas (Je J) n z (y j) (shift_meas (Kt_meas b (tq j).1))
      have e : ∀ z t, ENNReal.ofReal (loc lam b t) * rem lam J p n (shb lam b t) z
          = ∑ j, wk (Je J) n z (y j) (fun t' => Kt lam b J (q j) (t + t'))
            + ENNReal.ofReal (loc lam b t) * rem lam J p (n + 1) (shb lam b t) z := fun z t => by
        rw [ih (shb lam b t) z, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← wk_mul (Je J) n z (y j) (Kt_meas _ (tq j).1)]
        simp only [Kt_shift]
      have l : rem lam J p (n + 1) b x
          = ∑ z, Je J x z * stay x (fun t => ENNReal.ofReal (loc lam b t) * rem lam J p n (shb lam b t) z) := rfl
      have r : rem lam J p (n + 1 + 1) b x
          = ∑ z, Je J x z * stay x (fun t => ENNReal.ofReal (loc lam b t) * rem lam J p (n + 1) (shb lam b t) z) := rfl
      rw [l, r]
      simp only [e]
      have s : ∀ z, stay x (fun t => ∑ j, wk (Je J) n z (y j) (fun t' => Kt lam b J (q j) (t + t'))
            + ENNReal.ofReal (loc lam b t) * rem lam J p (n + 1) (shb lam b t) z)
          = ∑ j, stay x (fun t => wk (Je J) n z (y j) (fun t' => Kt lam b J (q j) (t + t')))
            + stay x (fun t => ENNReal.ofReal (loc lam b t) * rem lam J p (n + 1) (shb lam b t) z) := fun z => by
        rw [stay_add x (Finset.measurable_fun_sum _ fun j _ => mk z j), stay_sum x _ (mk z)]
      simp only [s, mul_add, Finset.sum_add_distrib]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      rfl
  have part : ∀ n, rem lam J p 0 b x = ∑ k ∈ Finset.range n, ∑ j, wk (Je J) k x (y j) (Kt lam b J (q j)) + rem lam J p n b x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [ih, Finset.sum_range_succ, add_assoc, ← rstep n b x]
  obtain ⟨C, hC, bd⟩ := rem_le hl hJ tp b
  have r0 : Tendsto (fun n => rem lam J p n b x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => zero_le) (fun n => bd n x)
    have := ENNReal.Tendsto.const_mul (a := C) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2)
      (by simpa using ENNReal.one_half_lt_one)) (Or.inr hC)
    simpa using this
  have sum := (ENNReal.tendsto_nat_tsum fun k => ∑ j, wk (Je J) k x (y j) (Kt lam b J (q j))).add r0
  have eq : (fun n => ∑ k ∈ Finset.range n, ∑ j, wk (Je J) k x (y j) (Kt lam b J (q j)) + rem lam J p n b x)
      = fun _ => rem lam J p 0 b x := funext fun n => (part n).symm
  rw [eq, add_zero] at sum
  have := tendsto_nhds_unique tendsto_const_nhds sum
  change rem lam J p 0 b x = _
  rw [this]
  unfold wks
  exact tsum_fsum Finset.univ _

end DSTriviality.PhiFour
