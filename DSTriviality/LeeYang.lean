import DSTriviality.QuarticVar
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# The Lee--Yang property for lattice `φ⁴`, Gaussian part

Consider `∫ q(φ) exp(h·φ - ½ φAφ) dφ` where `A` has nonnegative inverse `B` and `q` is a product of factors `1 + ε φ_i` with `ε`
imaginary.  It equals `p(h) exp(½ hBh)`, where `p` is a polynomial without zeros in `{Re h_i > 0 for all i}` (`Good.step`): a factor
`1 + ε φ_i` acts as `1 + ε ∂_i`, and `∂_i log (p exp(½ hBh))` has positive real part there.  This is the argument of Lieb and Sokal.
On a line `h = z c`, `c_i > 0`, all zeros are imaginary, which gives a finite product (`Good.line`).
-/

open MeasureTheory Filter Topology Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.LeeYang

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Polynomials without zeros in the right half plane -/

/-- No zeros with all real parts positive. -/
def NV (p : MvPolynomial ι ℂ) : Prop := ∀ h : ι → ℂ, (∀ i, 0 < (h i).re) → MvPolynomial.eval h p ≠ 0

/-- `p` as a polynomial in the variable `i`. -/
noncomputable def sec (h : ι → ℂ) (i : ι) (p : MvPolynomial ι ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun j => if j = i then Polynomial.X else Polynomial.C (h j)) p

lemma sec_eval (h : ι → ℂ) (i : ι) (p : MvPolynomial ι ℂ) (t : ℂ) :
    (sec h i p).eval t = MvPolynomial.eval (fun j => if j = i then t else h j) p := by
  unfold sec
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    split_ifs <;> simp

lemma sec_deriv (h : ι → ℂ) (i : ι) (p : MvPolynomial ι ℂ) :
    Polynomial.derivative (sec h i p) = sec h i (MvPolynomial.pderiv i p) := by
  unfold sec
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Polynomial.derivative_mul, hp, MvPolynomial.aeval_X, Derivation.leibniz, map_add, smul_eq_mul, MvPolynomial.pderiv_X]
    by_cases hj : j = i
    · subst hj; simp; ring
    · simp [hj, Pi.single_apply, Ne.symm hj]; ring

/-- The linear form `(B h)_i`. -/
noncomputable def lin (B : Matrix ι ι ℝ) (i : ι) : MvPolynomial ι ℂ := ∑ j, MvPolynomial.C (B i j : ℂ) * MvPolynomial.X j

lemma lin_eval (B : Matrix ι ι ℝ) (i : ι) (h : ι → ℂ) : MvPolynomial.eval h (lin B i) = ∑ j, (B i j : ℂ) * h j := by
  simp [lin]

/-- The action of a factor `1 + ε φ_i`. -/
noncomputable def act (B : Matrix ι ι ℝ) (i : ι) (ε : ℂ) (p : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  p + MvPolynomial.C ε * (MvPolynomial.pderiv i p + lin B i * p)

lemma NV.act {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 ≤ B i j) (dB : ∀ i, 0 < B i i) {p : MvPolynomial ι ℂ} (hp : NV p) (i : ι) {ε : ℂ}
    (hε : ε.re = 0) : NV (act B i ε p) := fun h hh => by
  set P := sec h i p with hP
  have e : (fun j => if j = i then h i else h j) = h := by ext j; split_ifs with hj <;> simp [hj]
  have P0 : P.eval (h i) = MvPolynomial.eval h p := by rw [hP, sec_eval, e]
  have P1 : P.derivative.eval (h i) = MvPolynomial.eval h (MvPolynomial.pderiv i p) := by rw [hP, sec_deriv, sec_eval, e]
  have n0 : P.eval (h i) ≠ 0 := by rw [P0]; exact hp h hh
  have F := (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero n0
  have re1 : 0 ≤ (P.derivative.eval (h i) / P.eval (h i)).re := by
    rw [F]
    have : ∀ s : Multiset ℂ, (∀ z ∈ s, z ∈ P.roots) → 0 ≤ ((s.map fun z => 1 / (h i - z)).sum).re := fun s => by
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons z s ih =>
        intro hs
        rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_re]
        refine add_nonneg ?_ (ih fun w hw => hs w (Multiset.mem_cons_of_mem hw))
        have zr := (Polynomial.mem_roots'.1 (hs z (Multiset.mem_cons_self z s))).2
        have zre : z.re ≤ 0 := by
          by_contra hc
          rw [not_le] at hc
          rw [Polynomial.IsRoot.def, hP, sec_eval] at zr
          refine hp _ (fun j => ?_) zr
          split_ifs
          · exact hc
          · exact hh j
        rw [one_div, Complex.inv_re]
        exact div_nonneg (by rw [Complex.sub_re]; linarith [hh i]) (Complex.normSq_nonneg _)
    exact this _ fun _ h => h
  have re2 : 0 < (∑ j, (B i j : ℂ) * h j).re := by
    rw [Complex.re_sum]
    refine sum_pos' (fun j _ => ?_) ⟨i, mem_univ i, ?_⟩
    · rw [Complex.re_ofReal_mul]; exact mul_nonneg (hB i j) (hh j).le
    · rw [Complex.re_ofReal_mul]; exact mul_pos (dB i) (hh i)
  intro h0
  unfold LeeYang.act at h0
  simp only [map_add, map_mul, MvPolynomial.eval_C, lin_eval] at h0
  rw [← P0, ← P1] at h0
  set w := P.derivative.eval (h i) / P.eval (h i) + ∑ j, (B i j : ℂ) * h j with hw
  have rw0 : 0 < w.re := by rw [hw, Complex.add_re]; linarith
  have h1 : P.eval (h i) * (1 + ε * w) = 0 := by rw [← h0, hw]; field_simp
  have h2 : 1 + ε * w = 0 := (mul_eq_zero.1 h1).resolve_left n0
  have im := congrArg Complex.im h2
  have re := congrArg Complex.re h2
  simp [Complex.mul_re, Complex.mul_im, hε] at im re
  rcases im with h | h
  · rw [h] at re; simp at re
  · linarith

/-! ### Gaussian integrals -/

/-- `½ φAφ`. -/
noncomputable def quad (A : Matrix ι ι ℝ) (φ : ι → ℝ) : ℝ := 1 / 2 * ∑ i, ∑ j, A i j * φ i * φ j

/-- `ℓ¹` norm. -/
def one (φ : ι → ℝ) : ℝ := ∑ i, |φ i|

lemma one_nonneg (φ : ι → ℝ) : 0 ≤ one φ := sum_nonneg fun _ _ => abs_nonneg _
lemma abs_le_one (φ : ι → ℝ) (i : ι) : |φ i| ≤ one φ := single_le_sum (f := fun i => |φ i|) (fun _ _ => abs_nonneg _) (mem_univ i)

/-- Growth at most `exp(c |φ|₁)`. -/
def GT (q : (ι → ℝ) → ℂ) : Prop := Measurable q ∧ ∃ C c : ℝ, 0 ≤ C ∧ ∀ φ, ‖q φ‖ ≤ C * Real.exp (c * one φ)

lemma GT.mul {p q : (ι → ℝ) → ℂ} (hp : GT p) (hq : GT q) : GT fun φ => p φ * q φ := by
  obtain ⟨mp, C, c, C0, hC⟩ := hp
  obtain ⟨mq, D, d, D0, hD⟩ := hq
  refine ⟨mp.mul mq, C * D, c + d, mul_nonneg C0 D0, fun φ => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  calc _ ≤ (C * Real.exp (c * one φ)) * (D * Real.exp (d * one φ)) := mul_le_mul (hC φ) (hD φ) (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma GT.const (a : ℂ) : GT fun _ : ι → ℝ => a := ⟨measurable_const, ‖a‖, 0, norm_nonneg _, fun φ => by simp⟩

lemma GT.coord (i : ι) : GT fun φ : ι → ℝ => (φ i : ℂ) := by
  refine ⟨Complex.measurable_ofReal.comp (measurable_pi_apply i), 1, 1, zero_le_one, fun φ => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, one_mul, one_mul]
  have := Real.add_one_le_exp (one φ)
  linarith [abs_le_one φ i]

lemma GT.add {p q : (ι → ℝ) → ℂ} (hp : GT p) (hq : GT q) : GT fun φ => p φ + q φ := by
  obtain ⟨mp, C, c, C0, hC⟩ := hp
  obtain ⟨mq, D, d, D0, hD⟩ := hq
  refine ⟨mp.add mq, C + D, max c d, add_nonneg C0 D0, fun φ => ?_⟩
  have o := one_nonneg φ
  have e1 : C * Real.exp (c * one φ) ≤ C * Real.exp (max c d * one φ) := by gcongr; exact le_max_left _ _
  have e2 : D * Real.exp (d * one φ) ≤ D * Real.exp (max c d * one φ) := by gcongr; exact le_max_right _ _
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((hC φ).trans e1) ((hD φ).trans e2))

/-- `exp(h · φ)`. -/
noncomputable def ex (h φ : ι → ℝ) : ℝ := Real.exp (∑ i, h i * φ i)

lemma ex_pos (h φ : ι → ℝ) : 0 < ex h φ := Real.exp_pos _
@[fun_prop] lemma one_meas : Measurable (one : (ι → ℝ) → ℝ) := by
  unfold one; exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).norm
@[fun_prop] lemma ex_meas (h : ι → ℝ) : Measurable (ex h) := by unfold ex; fun_prop
@[fun_prop] lemma quad_meas (A : Matrix ι ι ℝ) : Measurable (quad A) := by unfold quad; fun_prop

lemma ex_le (h φ : ι → ℝ) : ex h φ ≤ Real.exp (one h * one φ) := by
  refine Real.exp_le_exp.2 ?_
  calc _ ≤ ∑ i, |h i| * one φ := sum_le_sum fun i _ => (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le_one φ i) (abs_nonneg _))
    _ = _ := by rw [← sum_mul]; rfl

lemma GT.ex (h : ι → ℝ) : GT fun φ => (LeeYang.ex h φ : ℂ) := by
  refine ⟨Complex.measurable_ofReal.comp (ex_meas h), 1, one h, zero_le_one, fun φ => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ex_pos _ _), one_mul]
  exact ex_le h φ

/-- `A` is coercive. -/
def Coer (A : Matrix ι ι ℝ) (δ : ℝ) : Prop := ∀ φ, δ * ∑ i, φ i ^ 2 ≤ quad A φ

section gauss
variable {A : Matrix ι ι ℝ} {δ : ℝ} (δ0 : 0 < δ) (hA : Coer A δ)
include δ0 hA

lemma dom_int (c : ℝ) : Integrable fun φ : ι → ℝ => Real.exp (c * one φ) * Real.exp (-quad A φ) := by
  have o : ∀ i : ι, Integrable (fun t : ℝ => Real.exp (c * |t| - δ * t ^ 2)) := fun _ => by
    refine ((integrable_exp_neg_mul_sq (half_pos δ0)).const_mul (Real.exp (c ^ 2 / (2 * δ)))).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h : 0 ≤ (c - δ * |t|) ^ 2 / (2 * δ) := by positivity
    have e : (c - δ * |t|) ^ 2 / (2 * δ) = c ^ 2 / (2 * δ) - c * |t| + δ / 2 * t ^ 2 := by
      have := sq_abs t
      field_simp; rw [← this]; ring
    linarith
  have := Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ)) o
  refine Integrable.mono' this (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun φ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.exp_add, ← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  have := hA φ
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  unfold one; linarith

lemma GT.int {q : (ι → ℝ) → ℂ} (hq : GT q) : Integrable fun φ => q φ * (Real.exp (-quad A φ) : ℂ) := by
  obtain ⟨mq, C, c, C0, hC⟩ := hq
  refine ((dom_int δ0 hA c).const_mul C).mono' (by fun_prop) (ae_of_all _ fun φ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC φ) (Real.exp_pos _).le

/-- `∫ q(φ) exp(h·φ - ½φAφ) dφ`. -/
noncomputable def I (A : Matrix ι ι ℝ) (q : (ι → ℝ) → ℂ) (h : ι → ℝ) : ℂ := ∫ φ, q φ * (ex h φ : ℂ) * (Real.exp (-quad A φ) : ℂ)

/-- Moving the source in the direction `i`. -/
def mv (h : ι → ℝ) (i : ι) (t : ℝ) : ι → ℝ := fun j => h j + t * if j = i then 1 else 0

lemma ex_mv (h φ : ι → ℝ) (i : ι) (t : ℝ) : ex (mv h i t) φ = Real.exp (∑ j, h j * φ j + t * φ i) := by
  unfold ex mv
  congr 1
  simp only [add_mul, sum_add_distrib]
  congr 1
  simp [mul_assoc]

/-- Differentiation in the source. -/
lemma I_deriv {q : (ι → ℝ) → ℂ} (hq : GT q) (h : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ => I A q (mv h i t)) (I A (fun φ => (φ i : ℂ) * q φ) h) 0 := by
  have m0 : mv h i 0 = h := by ext j; simp [mv]
  set F : ℝ → (ι → ℝ) → ℂ := fun t φ => q φ * (ex (mv h i t) φ : ℂ) * (Real.exp (-quad A φ) : ℂ)
  set F' : ℝ → (ι → ℝ) → ℂ := fun t φ => (φ i : ℂ) * q φ * (ex (mv h i t) φ : ℂ) * (Real.exp (-quad A φ) : ℂ)
  have gq : ∀ t, GT fun φ => q φ * (ex (mv h i t) φ : ℂ) := fun t => hq.mul (.ex _)
  have gq' : ∀ t, GT fun φ => (φ i : ℂ) * q φ * (ex (mv h i t) φ : ℂ) := fun t => ((GT.coord i).mul hq).mul (.ex _)
  obtain ⟨-, C, c, C0, hC⟩ := (GT.coord i).mul hq
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := F') (x₀ := (0:ℝ)) (s := Metric.ball 0 1)
    (bound := fun φ => C * (Real.exp ((c + (one h + 1)) * one φ) * Real.exp (-quad A φ))) (Metric.ball_mem_nhds _ one_pos)
    (.of_forall fun t => (GT.int δ0 hA (gq t)).aestronglyMeasurable) (GT.int δ0 hA (gq 0))
    (GT.int δ0 hA (gq' 0)).aestronglyMeasurable (ae_of_all _ fun φ t ht => ?_) ((dom_int δ0 hA _).const_mul C)
    (ae_of_all _ fun φ t _ => ?_)
  · have := d.2
    simp only [F', m0] at this
    exact this
  · have ht' : |t| < 1 := by simpa using ht
    simp only [F']
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (ex_pos _ _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [add_mul, Real.exp_add, ← mul_assoc]
    refine mul_le_mul (hC φ) ?_ (Real.exp_pos _).le (by positivity)
    rw [ex_mv δ0 hA]
    refine Real.exp_le_exp.2 ?_
    have h1 := ex_le h φ
    unfold ex at h1
    rw [Real.exp_le_exp] at h1
    have h2 : t * φ i ≤ one φ := by
      calc _ ≤ |t| * |φ i| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ 1 * one φ := mul_le_mul ht'.le (abs_le_one φ i) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    linarith
  · have h1 : HasDerivAt (fun t : ℝ => ex (mv h i t) φ) (φ i * ex (mv h i t) φ) t := by
      simp only [ex_mv δ0 hA]
      have : HasDerivAt (fun t : ℝ => ∑ j, h j * φ j + t * φ i) (φ i) t := by
        simpa using ((hasDerivAt_id t).mul_const (φ i)).const_add (∑ j, h j * φ j)
      exact this.exp.congr_deriv (by ring)
    refine ((h1.ofReal_comp.const_mul (q φ)).mul_const _).congr_deriv ?_
    simp only [F']; push_cast; ring

end gauss

/-! ### The induction -/

/-- `q` is a good insertion: the integral is `p(h) exp(½ hBh)` with `p` free of zeros in the right half plane. -/
def Good (A B : Matrix ι ι ℝ) (q : (ι → ℝ) → ℂ) : Prop :=
  GT q ∧ ∃ p : MvPolynomial ι ℂ, NV p ∧ ∀ h : ι → ℝ, I A q h = MvPolynomial.eval (fun j => (h j : ℂ)) p * (Real.exp (quad B h) : ℂ)

lemma eval_deriv (p : MvPolynomial ι ℂ) (h : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ => MvPolynomial.eval (fun j => (mv h i t j : ℂ)) p)
      (MvPolynomial.eval (fun j => (h j : ℂ)) (MvPolynomial.pderiv i p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0:ℝ) a
  | add p q hp hq => simpa only [map_add] using HasDerivAt.fun_add hp hq
  | mul_X p j hp =>
    have h1 : HasDerivAt (fun t : ℝ => (mv h i t j : ℂ)) ((if j = i then (1:ℝ) else 0 : ℝ) : ℂ) 0 := by
      have : HasDerivAt (fun t : ℝ => mv h i t j) (if j = i then (1:ℝ) else 0) 0 := by
        unfold mv
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (if j = i then (1:ℝ) else 0)).const_add (h j)
      exact this.ofReal_comp
    have h2 := hp.mul h1
    simp only [map_mul, MvPolynomial.eval_X]
    refine h2.congr_deriv ?_
    have m0 : ∀ j, mv h i 0 j = h j := fun j => by simp [mv]
    simp only [m0, Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_X]
    by_cases hj : j = i
    · subst hj; simp; ring
    · simp [hj]; ring

lemma quad_deriv {B : Matrix ι ι ℝ} (sB : B.IsSymm) (h : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ => quad B (mv h i t)) (∑ j, B i j * h j) 0 := by
  unfold quad mv
  have d : ∀ j, HasDerivAt (fun t : ℝ => h j + t * if j = i then 1 else 0) (if j = i then (1:ℝ) else 0) 0 := fun j => by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (if j = i then (1:ℝ) else 0)).const_add (h j)
  have := (HasDerivAt.fun_sum (u := univ) fun a _ => HasDerivAt.fun_sum (u := univ) fun b _ => ((d a).const_mul (B a b)).mul (d b)).const_mul (1 / 2 : ℝ)
  refine this.congr_deriv ?_
  change 1 / 2 * ∑ a, ∑ b, (B a b * (if a = i then (1:ℝ) else 0) * (h b + 0 * if b = i then 1 else 0)
    + B a b * (h a + 0 * if a = i then 1 else 0) * (if b = i then (1:ℝ) else 0)) = _
  simp only [zero_mul, add_zero]
  simp only [sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  have e1 : ∑ a, ∑ b, (if a = i then B a b * h b else 0) = ∑ j, B i j * h j := by
    rw [sum_comm]; exact sum_congr rfl fun b _ => by simp
  have e2 : ∑ a, ∑ b, (if b = i then B a b * h a else 0) = ∑ j, B i j * h j :=
    sum_congr rfl fun a _ => by simp [sB.apply i a]
  rw [e1, e2]; ring

section step
variable {A B : Matrix ι ι ℝ} {δ : ℝ} (δ0 : 0 < δ) (hA : Coer A δ) (sB : B.IsSymm) (hB : ∀ i j, 0 ≤ B i j) (dB : ∀ i, 0 < B i i)
include δ0 hA sB hB dB

/-- **A factor `1 + ε φ_i`, `ε` imaginary, keeps the property.** -/
lemma Good.step {q : (ι → ℝ) → ℂ} (hq : Good A B q) (i : ι) {ε : ℂ} (hε : ε.re = 0) : Good A B fun φ => (1 + ε * φ i) * q φ := by
  obtain ⟨gq, p, np, hp⟩ := hq
  have g1 : GT fun φ : ι → ℝ => (φ i : ℂ) * q φ := (GT.coord i).mul gq
  refine ⟨((GT.const 1).add ((GT.const ε).mul (.coord i))).mul gq, act B i ε p, np.act hB dB i hε, fun h => ?_⟩
  have d1 := I_deriv δ0 hA gq h i
  simp only [hp] at d1
  have m0 : mv h i 0 = h := by ext j; simp [mv]
  have d2 := (eval_deriv p h i).mul (quad_deriv sB h i).exp.ofReal_comp
  have u := d1.unique d2
  rw [m0] at u
  have e : I A (fun φ => (1 + ε * φ i) * q φ) h = I A q h + ε * I A (fun φ => (φ i : ℂ) * q φ) h := by
    unfold I
    rw [← integral_const_mul, ← integral_add (GT.int δ0 hA (gq.mul (.ex h))) ((GT.int δ0 hA (g1.mul (.ex h))).const_mul ε)]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only; ring
  rw [e, u, hp]
  unfold act
  simp only [map_add, map_mul, MvPolynomial.eval_C, lin_eval]
  push_cast; ring

/-- Factors `(1 + φ_i²/x)^N`. -/
lemma Good.pow {q : (ι → ℝ) → ℂ} (hq : Good A B q) (i : ι) {r : ℝ} (N : ℕ) :
    Good A B fun φ => ((1 + r ^ 2 * φ i ^ 2 : ℝ) : ℂ) ^ N * q φ := by
  induction N with
  | zero => simpa using hq
  | succ N ih =>
    have h1 := (ih.step δ0 hA sB hB dB i (ε := Complex.I * r) (by simp)).step δ0 hA sB hB dB i (ε := -(Complex.I * r)) (by simp)
    convert h1 using 2 with φ
    push_cast
    have : (1 + -(Complex.I * r) * φ i) * (1 + Complex.I * r * φ i) = 1 + (r:ℂ) ^ 2 * (φ i:ℂ) ^ 2 := by
      linear_combination -((r:ℂ) ^ 2 * (φ i:ℂ) ^ 2) * Complex.I_sq
    rw [← mul_assoc, this, pow_succ]; ring

lemma Good.prod {q : (ι → ℝ) → ℂ} (hq : Good A B q) (r : ι → ℝ) (N : ℕ) (t : Finset ι) :
    Good A B fun φ => (∏ i ∈ t, ((1 + r i ^ 2 * φ i ^ 2 : ℝ) : ℂ) ^ N) * q φ := by
  induction t using Finset.induction_on with
  | empty => simpa using hq
  | insert i t hi ih =>
    have := ih.pow δ0 hA sB hB dB i (r := r i) N
    simpa only [prod_insert hi, mul_assoc] using this

/-- The Gaussian integral itself. -/
lemma Good.base (AB : A * B = 1) (sA : A.IsSymm) : Good A B fun _ => 1 := by
  have pos : 0 < ∫ φ, Real.exp (-quad A φ) := integral_exp_pos (by simpa using dom_int δ0 hA 0)
  refine ⟨.const 1, MvPolynomial.C ((∫ φ, Real.exp (-quad A φ) : ℝ) : ℂ), fun h _ => ?_, fun h => ?_⟩
  · rw [MvPolynomial.eval_C]; exact_mod_cast pos.ne'
  · set k : ι → ℝ := fun i => ∑ j, B i j * h j with hk
    have Ak : ∀ i, ∑ j, A i j * k j = h i := fun i => by
      simp only [hk, mul_sum]
      rw [sum_comm]
      have : ∀ l, ∑ j, A i j * (B j l * h l) = (1 : Matrix ι ι ℝ) i l * h l := fun l => by
        rw [← AB, Matrix.mul_apply, sum_mul]; exact sum_congr rfl fun _ _ => by ring
      simp [this, Matrix.one_apply]
    have sh : ∀ φ, ex h (φ + k) * Real.exp (-quad A (φ + k)) = Real.exp (quad B h) * Real.exp (-quad A φ) := fun φ => by
      unfold ex
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      have q1 : quad A (φ + k) = quad A φ + ∑ i, h i * φ i + 1 / 2 * ∑ i, h i * k i := by
        have a : ∀ i, ∑ j, A i j * (φ + k) i * (φ + k) j = ∑ j, A i j * φ i * φ j + φ i * h i + k i * ∑ j, A i j * φ j + k i * h i := fun i => by
          rw [← Ak i]
          simp only [mul_sum, ← sum_add_distrib, Pi.add_apply]
          exact sum_congr rfl fun _ _ => by ring
        have b : ∑ i, k i * ∑ j, A i j * φ j = ∑ j, φ j * h j := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [← Ak j, mul_sum]
          exact sum_congr rfl fun i _ => by rw [sA.apply i j]; ring
        unfold quad
        simp only [a, sum_add_distrib, b]
        have c1 : ∑ i, h i * φ i = ∑ i, φ i * h i := sum_congr rfl fun _ _ => mul_comm _ _
        have c2 : ∑ i, h i * k i = ∑ i, k i * h i := sum_congr rfl fun _ _ => mul_comm _ _
        rw [c1, c2]; ring
      have q2 : quad B h = 1 / 2 * ∑ i, h i * k i := by
        unfold quad; congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [hk, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [q1, q2]
      simp only [Pi.add_apply, mul_add, sum_add_distrib]; ring
    have e : I A (fun _ => 1) h = ((∫ φ, ex h φ * Real.exp (-quad A φ) : ℝ) : ℂ) := by
      unfold I; rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ fun φ => by simp only [one_mul]; push_cast; rfl)
    rw [e, MvPolynomial.eval_C, ← Complex.ofReal_mul]
    congr 1
    rw [← integral_add_right_eq_self (μ := (volume : Measure (ι → ℝ))) _ k]
    simp only [sh]
    rw [integral_const_mul, mul_comm]

end step

/-! ### Restriction to a line -/

/-- A finite product `exp(γ z²) ∏ (1 + x z²)^{1/2}` with `γ, x ≥ 0`. -/
def Prod (M : ℝ → ℝ) : Prop :=
  ∃ (γ : ℝ) (s : Multiset ℝ), 0 ≤ γ ∧ (∀ x ∈ s, 0 ≤ x) ∧ ∀ z, 0 < M z ∧ M z ^ 2 = Real.exp (2 * γ * z ^ 2) * (s.map fun x => 1 + x * z ^ 2).prod

lemma diag_eval (c : ι → ℂ) (p : MvPolynomial ι ℂ) (z : ℂ) :
    (MvPolynomial.aeval (fun i => Polynomial.C (c i) * Polynomial.X) p : Polynomial ℂ).eval z = MvPolynomial.eval (fun i => c i * z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_C, Polynomial.eval_X]

/-- **Lee--Yang on a line.** -/
lemma Good.line {A B : Matrix ι ι ℝ} (hB : ∀ i j, 0 ≤ B i j) {f : (ι → ℝ) → ℝ} (hq : Good A B fun φ => (f φ : ℂ))
    (f0 : ∀ φ, f (-φ) = f φ) (fp : ∀ h, 0 < ∫ φ, f φ * ex h φ * Real.exp (-quad A φ)) {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    Prod fun z => (∫ φ, f φ * ex (fun i => z * c i) φ * Real.exp (-quad A φ)) / ∫ φ, f φ * Real.exp (-quad A φ) := by
  obtain ⟨-, p, np, hp⟩ := hq
  set J : ℝ → ℝ := fun z => ∫ φ, f φ * ex (fun i => z * c i) φ * Real.exp (-quad A φ) with hJ
  have J0 : ∫ φ, f φ * Real.exp (-quad A φ) = J 0 := by
    simp only [hJ, zero_mul]
    exact integral_congr_ae (ae_of_all _ fun φ => by simp [ex])
  have Jp : ∀ z, 0 < J z := fun z => fp _
  have Je : ∀ z, J (-z) = J z := fun z => by
    simp only [hJ]
    rw [← integral_neg_eq_self (μ := (volume : Measure (ι → ℝ)))]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    have h1 : ex (fun i => -z * c i) (-φ) = ex (fun i => z * c i) φ := by unfold ex; congr 1; exact sum_congr rfl fun _ _ => by simp
    have h2 : quad A (-φ) = quad A φ := by unfold quad; congr 1; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp
    simp only [h1, h2, f0]
  set Q : Polynomial ℂ := MvPolynomial.aeval (fun i => Polynomial.C (c i : ℂ) * Polynomial.X) p with hQ
  have Qe : ∀ z : ℂ, Q.eval z = MvPolynomial.eval (fun i => (c i : ℂ) * z) p := fun z => by
    rw [hQ, diag_eval]
  set γ := quad B c with hγ
  have γ0 : 0 ≤ γ := by
    rw [hγ]; unfold quad
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hB i j) (hc i).le) (hc j).le)
  have JQ : ∀ z : ℝ, (J z : ℂ) = Q.eval (z:ℂ) * (Real.exp (γ * z ^ 2) : ℂ) := fun z => by
    have h1 := hp fun i => z * c i
    have h2 : I A (fun φ => (f φ : ℂ)) (fun i => z * c i) = (J z : ℂ) := by
      unfold I; rw [hJ, ← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ fun φ => by simp only; push_cast; rfl)
    have h3 : quad B (fun i => z * c i) = γ * z ^ 2 := by
      rw [hγ]; unfold quad; simp only [mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have h4 : (fun j => ((z * c j : ℝ) : ℂ)) = fun i => (c i : ℂ) * z := by ext; push_cast; ring
    rw [← h2, h1, Qe, h3, h4]
  -- `Q` is even
  have Qs : Q.comp (-Polynomial.X) = Q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := Set.range fun x : ℝ => (x:ℂ)) ?_
      (Set.infinite_range_of_injective Complex.ofReal_injective))
    rintro _ ⟨x, rfl⟩
    have h1 := JQ x
    have h2 := JQ (-x)
    rw [Je x, h1] at h2
    have ne : (Real.exp (γ * x ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have e : γ * (-x) ^ 2 = γ * x ^ 2 := by ring
    rw [e] at h2
    simpa using (mul_right_cancel₀ ne h2).symm
  have Qn : ∀ z, Q.eval (-z) = Q.eval z := fun z => by
    have := congrArg (Polynomial.eval z) Qs
    simpa [Polynomial.eval_comp] using this
  have Q0 : Q.eval 0 ≠ 0 := fun h => by
    have := JQ 0
    rw [Complex.ofReal_zero, h, zero_mul] at this
    exact (Jp 0).ne' (by exact_mod_cast this)
  -- the roots are imaginary
  have np' : ∀ z : ℂ, 0 < z.re → Q.eval z ≠ 0 := fun z hz => by
    rw [Qe]; exact np _ fun i => by rw [Complex.re_ofReal_mul]; exact mul_pos (hc i) hz
  have re0 : ∀ z ∈ Q.roots, z.re = 0 ∧ z.im ≠ 0 := fun z hz => by
    have h0 : Q.eval z = 0 := (Polynomial.mem_roots'.1 hz).2
    have r : z.re = 0 := by
      rcases lt_trichotomy z.re 0 with h | h | h
      · exact (np' (-z) (by simpa using h) (by rw [Qn, h0])).elim
      · exact h
      · exact (np' z h h0).elim
    refine ⟨r, fun h => Q0 ?_⟩
    have : z = 0 := Complex.ext r h
    rwa [this] at h0
  refine ⟨γ, Q.roots.map fun r => 1 / r.im ^ 2, γ0, fun x hx => ?_, fun z => ⟨div_pos (Jp z) (by rw [J0]; exact Jp 0), ?_⟩⟩
  · obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hx
    positivity
  have fac : ∀ z : ℂ, Q.eval z = Q.leadingCoeff * (Q.roots.map fun r => z - r).prod := fun z => by
    nth_rewrite 1 [(IsAlgClosed.splits Q).eq_prod_roots]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  have key : ∀ s : Multiset ℂ, (∀ r ∈ s, r.re = 0 ∧ r.im ≠ 0) → (s.map fun r => (z:ℂ) - r).prod * (s.map fun r => -(z:ℂ) - r).prod
      = (((s.map fun r => 1 / r.im ^ 2).map fun x => 1 + x * z ^ 2).prod : ℝ) * ((s.map fun r => (0:ℂ) - r).prod * (s.map fun r => -(0:ℂ) - r).prod) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons r s ih =>
      intro hs
      obtain ⟨h1, h2⟩ := hs r (Multiset.mem_cons_self r s)
      have ih' := ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have hr : r = r.im * Complex.I := by apply Complex.ext <;> simp [h1]
      have h2' : (r.im : ℂ) ≠ 0 := by exact_mod_cast h2
      have e : ((z:ℂ) - r) * (-(z:ℂ) - r) = ((1 + 1 / r.im ^ 2 * z ^ 2 : ℝ) : ℂ) * ((0 - r) * (-0 - r)) := by
        have r2 : r ^ 2 = -(r.im:ℂ) ^ 2 := by nth_rewrite 1 [hr]; rw [mul_pow, Complex.I_sq]; ring
        push_cast
        have : ((z:ℂ) - r) * (-(z:ℂ) - r) = r ^ 2 - z ^ 2 := by ring
        rw [this]
        have : ((0:ℂ) - r) * (-0 - r) = r ^ 2 := by ring
        rw [this, r2]; field_simp; ring
      push_cast at ih' e ⊢
      linear_combination ((s.map fun r => (z:ℂ) - r).prod * (s.map fun r => -(z:ℂ) - r).prod) * e
        + (1 + 1 / (r.im:ℂ) ^ 2 * z ^ 2) * ((0 - r) * (-0 - r)) * ih'
  have k := key Q.roots re0
  have E : (J z : ℂ) ^ 2 * (J 0 : ℂ) ^ 2 = ((Real.exp (2 * γ * z ^ 2) * ((Q.roots.map fun r => 1 / r.im ^ 2).map fun x => 1 + x * z ^ 2).prod : ℝ) : ℂ)
      * (J 0 : ℂ) ^ 2 * (J 0 : ℂ) ^ 2 := by
    have a1 : (J z : ℂ) ^ 2 = Q.eval (z:ℂ) * Q.eval (-(z:ℂ)) * (Real.exp (2 * γ * z ^ 2) : ℂ) := by
      rw [JQ z, Qn, show 2 * γ * z ^ 2 = γ * z ^ 2 + γ * z ^ 2 by ring, Real.exp_add]; push_cast; ring
    have a2 : (J 0 : ℂ) ^ 2 = Q.eval (0:ℂ) * Q.eval (-(0:ℂ)) := by
      rw [JQ 0, Qn]; simp; ring
    have a3 : Q.eval (z:ℂ) * Q.eval (-(z:ℂ)) = (((Q.roots.map fun r => 1 / r.im ^ 2).map fun x => 1 + x * z ^ 2).prod : ℝ) * (J 0 : ℂ) ^ 2 := by
      rw [a2, fac z, fac (-z), fac 0, fac (-0)]
      linear_combination Q.leadingCoeff ^ 2 * k
    rw [a1, a3]; push_cast; ring
  have E' : J z ^ 2 = Real.exp (2 * γ * z ^ 2) * ((Q.roots.map fun r => 1 / r.im ^ 2).map fun x => 1 + x * z ^ 2).prod * J 0 ^ 2 := by
    have : (J 0 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos (Jp 0) 2).ne'
    exact_mod_cast mul_right_cancel₀ this E
  rw [J0, div_pow, div_eq_iff (pow_pos (Jp 0) 2).ne']
  exact E'

end DSTriviality.LeeYang
