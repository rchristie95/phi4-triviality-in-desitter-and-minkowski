import DSTriviality.Comparison
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp

/-!
# Lattice `φ⁴` on a finite set of sites

The weight is `exp(-∑ (λ_i/4 φ_i⁴ + b_i/2 φ_i²) + ½ ∑ J_ij φ_i φ_j)` with `λ_i > 0` and any real `b_i`.
This file proves integrability, differentiates correlations in the pair coupling, and identifies the derivatives of
the two- and four-point functions.
-/

open MeasureTheory Filter Topology Real

namespace DSTriviality.PhiFour

variable {ι : Type*} [Fintype ι]

/-- Single-site part of the action. -/
noncomputable def site (lam b φ : ι → ℝ) : ℝ := ∑ i, (lam i / 4 * φ i ^ 4 + b i / 2 * φ i ^ 2)

/-- Pair interaction `½ ∑ J_ij φ_i φ_j`. -/
noncomputable def pair (J : Matrix ι ι ℝ) (φ : ι → ℝ) : ℝ := 1 / 2 * ∑ i, ∑ j, J i j * φ i * φ j

noncomputable def weight (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (φ : ι → ℝ) : ℝ := exp (-site lam b φ + pair J φ)

/-- Expectation in the finite lattice model. -/
noncomputable def avg (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (p : (ι → ℝ) → ℝ) : ℝ :=
  (∫ φ, p φ * weight lam b J φ) / ∫ φ, weight lam b J φ

/-- `|φ|²`. -/
def nsq (φ : ι → ℝ) : ℝ := ∑ i, φ i ^ 2

lemma nsq_nonneg (φ : ι → ℝ) : 0 ≤ nsq φ := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sq_le_nsq (φ : ι → ℝ) (i : ι) : φ i ^ 2 ≤ nsq φ :=
  Finset.single_le_sum (f := fun i => φ i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

@[fun_prop] lemma measurable_nsq : Measurable (nsq : (ι → ℝ) → ℝ) := by unfold nsq; fun_prop
@[fun_prop] lemma measurable_site (lam b : ι → ℝ) : Measurable (site lam b) := by unfold site; fun_prop
@[fun_prop] lemma measurable_pair (J : Matrix ι ι ℝ) : Measurable (pair J) := by unfold pair; fun_prop
@[fun_prop] lemma measurable_weight (lam b : ι → ℝ) (J : Matrix ι ι ℝ) : Measurable (weight lam b J) := by
  unfold weight; fun_prop

lemma pair_add_smul (J v : Matrix ι ι ℝ) (s : ℝ) (φ : ι → ℝ) : pair (J + s • v) φ = pair J φ + s * pair v φ := by
  simp only [pair, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma pair_bound (J : Matrix ι ι ℝ) (φ : ι → ℝ) : |pair J φ| ≤ (∑ i, ∑ j, |J i j|) * nsq φ := by
  have h : ∀ i j, |J i j * φ i * φ j| ≤ |J i j| * nsq φ := fun i j => by
    rw [mul_assoc, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith [sq_le_nsq φ i, sq_le_nsq φ j, sq_nonneg (φ i + φ j), sq_nonneg (φ i - φ j)]
  have h2 : |∑ i, ∑ j, J i j * φ i * φ j| ≤ (∑ i, ∑ j, |J i j|) * nsq φ := by
    simp only [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j))
  unfold pair
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  linarith [abs_nonneg (∑ i, ∑ j, J i j * φ i * φ j)]

/-! ## Integrability -/

/-- Observables that grow at most like `exp(c |φ|²)`. -/
def Tame (p : (ι → ℝ) → ℝ) : Prop :=
  Measurable p ∧ ∃ C c : ℝ, 0 ≤ C ∧ ∀ φ, |p φ| ≤ C * exp (c * nsq φ)

namespace Tame

lemma const (a : ℝ) : Tame (fun _ : ι → ℝ => a) := ⟨measurable_const, |a|, 0, abs_nonneg _, fun φ => by simp⟩

lemma coord (i : ι) : Tame (fun φ : ι → ℝ => φ i) := by
  refine ⟨measurable_pi_apply i, 1, 1, zero_le_one, fun φ => ?_⟩
  have h1 := add_one_le_exp (nsq φ)
  have h2 := sq_le_nsq φ i
  rw [one_mul, one_mul, abs_le]
  constructor <;> nlinarith [sq_nonneg (φ i - 1), sq_nonneg (φ i + 1)]

lemma mul {p q : (ι → ℝ) → ℝ} (hp : Tame p) (hq : Tame q) : Tame (fun φ => p φ * q φ) := by
  obtain ⟨mp, C, c, C0, hC⟩ := hp
  obtain ⟨mq, D, d, D0, hD⟩ := hq
  refine ⟨mp.mul mq, C * D, c + d, mul_nonneg C0 D0, fun φ => ?_⟩
  rw [abs_mul, add_mul, exp_add]
  calc _ ≤ (C * exp (c * nsq φ)) * (D * exp (d * nsq φ)) :=
        mul_le_mul (hC φ) (hD φ) (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma abs {p : (ι → ℝ) → ℝ} (hp : Tame p) : Tame (fun φ => |p φ|) := by
  obtain ⟨mp, C, c, C0, hC⟩ := hp
  exact ⟨mp.norm, C, c, C0, fun φ => by rw [abs_abs]; exact hC φ⟩

lemma pair (J : Matrix ι ι ℝ) : Tame (PhiFour.pair J) := by
  refine ⟨measurable_pair J, ∑ i, ∑ j, |J i j|, 1, by positivity, fun φ => (pair_bound J φ).trans ?_⟩
  gcongr
  linarith [add_one_le_exp (1 * nsq φ)]

lemma exp_pair (J : Matrix ι ι ℝ) (k : ℝ) (hk : 0 ≤ k) : Tame (fun φ => exp (k * |PhiFour.pair J φ|)) := by
  refine ⟨by fun_prop, 1, k * ∑ i, ∑ j, |J i j|, zero_le_one, fun φ => ?_⟩
  rw [abs_of_pos (exp_pos _), one_mul, mul_assoc]
  gcongr
  exact pair_bound J φ

end Tame

lemma site_int {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (c : ℝ) :
    Integrable (fun φ : ι → ℝ => exp (-site lam b φ + c * nsq φ)) := by
  have one : ∀ i, Integrable (fun t : ℝ => exp (-(lam i / 4 * t ^ 4 + b i / 2 * t ^ 2) + c * t ^ 2)) := fun i => by
    set B := c - b i / 2 + 1
    have g : Integrable (fun t : ℝ => exp (B ^ 2 / lam i) * exp (-1 * t ^ 2)) :=
      (integrable_exp_neg_mul_sq one_pos).const_mul _
    refine g.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
    refine exp_le_exp.mpr ?_
    have h := hl i
    have h2 : 0 ≤ (lam i * t ^ 2 / 2 - B) ^ 2 / lam i := by positivity
    have h3 : (lam i * t ^ 2 / 2 - B) ^ 2 / lam i = lam i / 4 * t ^ 4 - B * t ^ 2 + B ^ 2 / lam i := by
      field_simp; ring
    have : B * t ^ 2 = c * t ^ 2 - b i / 2 * t ^ 2 + t ^ 2 := by simp only [B]; ring
    linarith
  have := Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ)) one
  refine this.congr (ae_of_all _ fun φ => ?_)
  simp only [site, nsq, ← exp_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]

lemma tame_int {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J : Matrix ι ι ℝ) {p : (ι → ℝ) → ℝ} (hp : Tame p) :
    Integrable (fun φ => p φ * weight lam b J φ) := by
  obtain ⟨mp, C, c, C0, hC⟩ := hp
  have g := (site_int (b := b) hl (c + ∑ i, ∑ j, |J i j|)).const_mul C
  refine g.mono' (mp.mul (measurable_weight lam b J)).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, weight, abs_of_pos (exp_pos _)]
  have h1 := (le_abs_self _).trans (pair_bound J φ)
  calc _ ≤ (C * exp (c * nsq φ)) * exp (-site lam b φ + (∑ i, ∑ j, |J i j|) * nsq φ) := by
        gcongr
        exact hC φ
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

lemma weight_int {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J : Matrix ι ι ℝ) : Integrable (weight lam b J) := by
  simpa using tame_int (b := b) hl J (Tame.const 1)

lemma part_pos {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J : Matrix ι ι ℝ) : 0 < ∫ φ, weight lam b J φ :=
  integral_exp_pos (weight_int hl J)

/-! ## Linearity of the expectation -/

lemma avg_sum {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J : Matrix ι ι ℝ) {κ : Type*} (t : Finset κ)
    (p : κ → (ι → ℝ) → ℝ) (hp : ∀ k, Tame (p k)) :
    avg lam b J (fun φ => ∑ k ∈ t, p k φ) = ∑ k ∈ t, avg lam b J (p k) := by
  simp only [avg, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => tame_int hl J (hp k), Finset.sum_div]

lemma avg_const_mul (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (a : ℝ) (p : (ι → ℝ) → ℝ) :
    avg lam b J (fun φ => a * p φ) = a * avg lam b J p := by
  simp only [avg, mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

lemma avg_mul_pair {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J v : Matrix ι ι ℝ) {p : (ι → ℝ) → ℝ} (hp : Tame p) :
    avg lam b J (fun φ => p φ * pair v φ) = 1 / 2 * ∑ i, ∑ j, v i j * avg lam b J (fun φ => p φ * φ i * φ j) := by
  have T : ∀ i j, Tame (fun φ => p φ * φ i * φ j) := fun i j => (hp.mul (.coord i)).mul (.coord j)
  have T' : ∀ i j, Tame (fun φ => v i j * (p φ * φ i * φ j)) := fun i j => (Tame.const _).mul (T i j)
  have e : (fun φ => p φ * pair v φ) = fun φ => 1 / 2 * ∑ q : ι × ι, v q.1 q.2 * (p φ * φ q.1 * φ q.2) := by
    ext φ
    rw [Fintype.sum_prod_type]
    simp only [pair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e, avg_const_mul, avg_sum hl J _ (fun (q : ι × ι) φ => v q.1 q.2 * (p φ * φ q.1 * φ q.2)) fun q => T' q.1 q.2,
    Fintype.sum_prod_type]
  simp only [avg_const_mul]

/-! ## Differentiation in the pair coupling -/

lemma weight_deriv (lam b : ι → ℝ) (J v : Matrix ι ι ℝ) (φ : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun t => weight lam b (J + t • v) φ) (pair v φ * weight lam b (J + s • v) φ) s := by
  simp only [weight, pair_add_smul]
  have h : HasDerivAt (fun t => -site lam b φ + (pair J φ + t * pair v φ)) (pair v φ) s := by
    simpa using (((hasDerivAt_id s).mul_const (pair v φ)).const_add (pair J φ)).const_add (-site lam b φ)
  exact h.exp.congr_deriv (by ring)

lemma integral_deriv {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J v : Matrix ι ι ℝ) {p : (ι → ℝ) → ℝ} (hp : Tame p)
    (s : ℝ) : HasDerivAt (fun t => ∫ φ, p φ * weight lam b (J + t • v) φ)
      (∫ φ, p φ * pair v φ * weight lam b (J + s • v) φ) s := by
  have mp := hp.1
  have T : Tame (fun φ => |p φ| * |pair v φ| * exp ((|s| + 1) * |pair v φ|)) :=
    (hp.abs.mul (Tame.pair v).abs).mul (.exp_pair v _ (by positivity))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t φ => p φ * weight lam b (J + t • v) φ)
    (F' := fun t φ => p φ * pair v φ * weight lam b (J + t • v) φ) (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun t => (mp.mul (measurable_weight _ _ _)).aestronglyMeasurable)
    (tame_int hl _ hp) ((mp.mul (measurable_pair v)).mul (measurable_weight _ _ _)).aestronglyMeasurable
    (ae_of_all _ fun φ t ht => ?_) (tame_int (b := b) hl J T) (ae_of_all _ fun φ t _ => ?_)).2
  · have ht' : |t| ≤ |s| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have := abs_sub_abs_le_abs_sub t s
      linarith
    have e : weight lam b (J + t • v) φ = exp (t * pair v φ) * weight lam b J φ := by
      rw [weight, weight, pair_add_smul, ← exp_add]; congr 1; ring
    have h1 : t * pair v φ ≤ (|s| + 1) * |pair v φ| :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    have w0 : 0 < weight lam b J φ := exp_pos _
    rw [e, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (exp_pos _), abs_of_pos w0, ← mul_assoc]
    gcongr
  · exact ((weight_deriv lam b J v φ t).const_mul (p φ)).congr_deriv (by ring)

lemma avg_deriv {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J v : Matrix ι ι ℝ) {p : (ι → ℝ) → ℝ} (hp : Tame p) (s : ℝ) :
    HasDerivAt (fun t => avg lam b (J + t • v) p)
      (avg lam b (J + s • v) (fun φ => p φ * pair v φ)
        - avg lam b (J + s • v) p * avg lam b (J + s • v) (pair v)) s := by
  have h1 := integral_deriv (b := b) hl J v hp s
  have h2 := integral_deriv (b := b) hl J v (Tame.const 1) s
  simp only [one_mul] at h2
  have Z := (part_pos (b := b) hl (J + s • v)).ne'
  refine (h1.div h2 Z).congr_deriv ?_
  unfold avg
  field_simp

/-! ## Correlation functions -/

section corr
variable (lam b : ι → ℝ) (J : Matrix ι ι ℝ)

noncomputable def S2 (x y : ι) : ℝ := avg lam b J fun φ => φ x * φ y
noncomputable def S4 (x y z w : ι) : ℝ := avg lam b J fun φ => φ x * φ y * φ z * φ w
noncomputable def S6 (x y z w u u' : ι) : ℝ := avg lam b J fun φ => φ x * φ y * φ z * φ w * φ u * φ u'

/-- Connected four-point function. -/
noncomputable def U4 (x y z w : ι) : ℝ :=
  S4 lam b J x y z w - S2 lam b J x y * S2 lam b J z w - S2 lam b J x z * S2 lam b J y w
    - S2 lam b J x w * S2 lam b J y z

/-- Connected six-point function of an even measure: `m₆ - ∑₁₅ m₄ m₂ + 2 ∑₁₅ m₂ m₂ m₂`. -/
noncomputable def U6 (a c d e u u' : ι) : ℝ :=
  let s := S2 lam b J
  let f := S4 lam b J
  S6 lam b J a c d e u u'
    - (s a c * f d e u u' + s a d * f c e u u' + s a e * f c d u u' + s c d * f a e u u' + s c e * f a d u u'
        + s d e * f a c u u' + s u u' * f a c d e
        + s a u * f u' c d e + s c u * f a u' d e + s d u * f a c u' e + s e u * f a c d u'
        + s a u' * f u c d e + s c u' * f a u d e + s d u' * f a c u e + s e u' * f a c d u)
    + 2 * (s u u' * (s a c * s d e + s a d * s c e + s a e * s c d)
        + s a u * (s c u' * s d e + s d u' * s c e + s e u' * s c d)
        + s c u * (s a u' * s d e + s d u' * s a e + s e u' * s a d)
        + s d u * (s a u' * s c e + s c u' * s a e + s e u' * s a c)
        + s e u * (s a u' * s c d + s c u' * s a d + s d u' * s a c))

lemma S2_symm (x y : ι) : S2 lam b J x y = S2 lam b J y x := by
  unfold S2; congr 1; ext φ; ring

end corr

/-- The two-point function as a matrix. -/
noncomputable def Gmat (lam b : ι → ℝ) (J : Matrix ι ι ℝ) : Matrix ι ι ℝ := Matrix.of (S2 lam b J)

/-- Derivative of the two-point function along `J + s v`. -/
noncomputable def dG (lam b : ι → ℝ) (J v : Matrix ι ι ℝ) (x y : ι) : ℝ :=
  1 / 2 * ∑ u, ∑ u', v u u' * (S4 lam b J x y u u' - S2 lam b J x y * S2 lam b J u u')

lemma S2_deriv {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J v : Matrix ι ι ℝ) (s : ℝ) (x y : ι) :
    HasDerivAt (fun t => S2 lam b (J + t • v) x y) (dG lam b (J + s • v) v x y) s := by
  have T : Tame (fun φ : ι → ℝ => φ x * φ y) := (Tame.coord x).mul (.coord y)
  refine (avg_deriv hl J v T s).congr_deriv ?_
  have h2 := avg_mul_pair (b := b) hl (J + s • v) v (Tame.const 1)
  simp only [one_mul] at h2
  rw [avg_mul_pair hl _ v T, h2]
  simp only [dG, S4, S2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma S4_deriv {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J v : Matrix ι ι ℝ) (s : ℝ) (x y z w : ι) :
    HasDerivAt (fun t => S4 lam b (J + t • v) x y z w)
      (1 / 2 * ∑ u, ∑ u', v u u' * (S6 lam b (J + s • v) x y z w u u'
        - S4 lam b (J + s • v) x y z w * S2 lam b (J + s • v) u u')) s := by
  have T : Tame (fun φ : ι → ℝ => φ x * φ y * φ z * φ w) :=
    (((Tame.coord x).mul (.coord y)).mul (.coord z)).mul (.coord w)
  refine (avg_deriv hl J v T s).congr_deriv ?_
  have h2 := avg_mul_pair (b := b) hl (J + s • v) v (Tame.const 1)
  simp only [one_mul] at h2
  rw [avg_mul_pair hl _ v T, h2]
  simp only [S6, S4, S2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `∂G = G v G + ½ ∑ v U₄`. -/
lemma dG_eq (lam b : ι → ℝ) (J : Matrix ι ι ℝ) {v : Matrix ι ι ℝ} (hv : v.IsSymm) (x y : ι) :
    dG lam b J v x y = (Gmat lam b J * v * Gmat lam b J) x y + 1 / 2 * ∑ u, ∑ u', v u u' * U4 lam b J x y u u' := by
  have e1 : (Gmat lam b J * v * Gmat lam b J) x y = ∑ u, ∑ u', v u u' * (S2 lam b J x u * S2 lam b J y u') := by
    simp only [Matrix.mul_apply, Finset.sum_mul, Gmat, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by rw [S2_symm lam b J u' y]; ring
  have e2 : (Gmat lam b J * v * Gmat lam b J) x y = ∑ u, ∑ u', v u u' * (S2 lam b J x u' * S2 lam b J y u) := by
    rw [e1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by rw [hv.apply]
  have e3 : (Gmat lam b J * v * Gmat lam b J) x y = 1 / 2 * ((∑ u, ∑ u', v u u' * (S2 lam b J x u * S2 lam b J y u'))
      + ∑ u, ∑ u', v u u' * (S2 lam b J x u' * S2 lam b J y u)) := by rw [← e1, ← e2]; ring
  rw [e3, dG]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold U4; ring

/-- `∂(-U₄) = ∑_i (G v)_i (-U₄) - ½ ∑ v U₆`. -/
lemma U4_deriv {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J : Matrix ι ι ℝ) {v : Matrix ι ι ℝ} (hv : v.IsSymm) (s : ℝ)
    (x₁ x₂ x₃ x₄ : ι) :
    HasDerivAt (fun t => -U4 lam b (J + t • v) x₁ x₂ x₃ x₄)
      (Flow.oneLeg (Gmat lam b (J + s • v) * v) (fun a c d e => -U4 lam b (J + s • v) a c d e) x₁ x₂ x₃ x₄
        - 1 / 2 * ∑ u, ∑ u', v u u' * U6 lam b (J + s • v) x₁ x₂ x₃ x₄ u u') s := by
  have d2 := fun x y => S2_deriv (b := b) hl J v s x y
  have h := ((((S4_deriv (b := b) hl J v s x₁ x₂ x₃ x₄).sub ((d2 x₁ x₂).mul (d2 x₃ x₄))).sub
    ((d2 x₁ x₃).mul (d2 x₂ x₄))).sub ((d2 x₁ x₄).mul (d2 x₂ x₃))).neg
  refine h.congr_deriv ?_
  set K := J + s • v
  -- one leg, symmetrised in the two ends of `v`
  have leg : ∀ (x : ι) (f : ι → ℝ), ∑ u, (Gmat lam b K * v) x u * f u
      = 1 / 2 * ∑ u, ∑ u', v u u' * (S2 lam b K x u * f u' + S2 lam b K x u' * f u) := by
    intro x f
    have a1 : ∑ u, (Gmat lam b K * v) x u * f u = ∑ u, ∑ u', v u u' * (S2 lam b K x u * f u') := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Gmat, Matrix.of_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by ring
    have a2 : ∑ u, (Gmat lam b K * v) x u * f u = ∑ u, ∑ u', v u u' * (S2 lam b K x u' * f u) := by
      rw [a1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by rw [hv.apply]
    have a3 : ∑ u, (Gmat lam b K * v) x u * f u = 1 / 2 * ((∑ u, ∑ u', v u u' * (S2 lam b K x u * f u'))
      + ∑ u, ∑ u', v u u' * (S2 lam b K x u' * f u)) := by rw [← a1, ← a2]; ring
    rw [a3]
    simp only [← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [Flow.oneLeg]
  rw [leg x₁ (fun u => -U4 lam b K u x₂ x₃ x₄), leg x₂ (fun u => -U4 lam b K x₁ u x₃ x₄),
    leg x₃ (fun u => -U4 lam b K x₁ x₂ u x₄), leg x₄ (fun u => -U4 lam b K x₁ x₂ x₃ u)]
  simp only [dG, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
  simp only [U4, U6]
  rw [S2_symm lam b K u x₂, S2_symm lam b K u x₃, S2_symm lam b K u x₄, S2_symm lam b K u' x₂,
    S2_symm lam b K u' x₃, S2_symm lam b K u' x₄]
  ring

end DSTriviality.PhiFour
