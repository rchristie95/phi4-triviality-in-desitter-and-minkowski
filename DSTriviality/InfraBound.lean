module

public import DSTriviality.FldGibbs
public import DSTriviality.Theta
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The infrared bound from one reflection

`dom_finite`: for a reflection with couplings `k_x` between mirror images, `⟨(∑ k_x m_x (φ_x - φ_{θx}))²⟩ ≤ ∑ k_x m_x²` in a finite system, for every single-site
law.  This is the infrared bound of Fröhlich, Simon and Spencer for one plane, with its constant.  With `Th_mono` it gives
`J ⟨φ_0²⟩ ≤ cIR` at every coupling with finite susceptibility, with a constant that does not depend on the law (`J_S0`).
-/

@[expose] public section

open MeasureTheory Filter Topology Real Finset ProbabilityTheory

set_option linter.unusedSectionVars false

namespace DSTriviality.Spin

open PhiFour
open scoped ENNReal NNReal

section fin
variable {A F : Type*} [Fintype A] [DecidableEq A] [Fintype F] [DecidableEq F] {ρ : Measure ℝ}

/-- Independent standard Gaussian variables. -/
noncomputable abbrev gm (A : Type*) [Fintype A] : Measure (A → ℝ) := Measure.pi fun _ => gaussianReal 0 1

lemma gm_cos (r : A → ℝ) : ∫ g, cos (∑ x, r x * g x) ∂gm A = exp (-(1 / 2 * ∑ x, r x ^ 2)) := by
  have h : ∫ g, Complex.exp ((∑ x, r x * g x : ℝ) * Complex.I) ∂gm A = Complex.exp (-(1 / 2 * ∑ x, r x ^ 2) : ℝ) := by
    have e : ∀ g : A → ℝ, Complex.exp ((∑ x, r x * g x : ℝ) * Complex.I) = ∏ x, Complex.exp (r x * g x * Complex.I) := fun g => by
      rw [← Complex.exp_sum]; push_cast; rw [sum_mul]
    simp only [e]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun x (t : ℝ) => Complex.exp (r x * t * Complex.I))]
    have f : ∀ x, ∫ t : ℝ, Complex.exp (r x * t * Complex.I) ∂gaussianReal 0 1 = Complex.exp (-(1 / 2 * r x ^ 2)) := fun x => by
      rw [← charFun_apply_real, charFun_gaussianReal]; congr 1; push_cast; ring
    simp only [f]
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [mul_sum, sum_neg_distrib]
  have k := congrArg Complex.re h
  rw [Complex.exp_ofReal_re] at k
  rw [← k, ← RCLike.re_eq_complex_re, ← integral_re]
  · refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re]
  · refine Integrable.of_bound (C := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun g => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]

variable {J : Matrix ((A ⊕ A) ⊕ F) ((A ⊕ A) ⊕ F) ℝ}

lemma two_cosh (y : ℝ) : 2 + y ^ 2 ≤ exp y + exp (-y) := by
  have h : (y / 2) ^ 2 ≤ sinh (y / 2) ^ 2 := by
    rw [sq_le_sq]
    rcases le_total 0 (y / 2) with h | h
    · exact abs_le_abs_of_nonneg h (self_le_sinh_iff.2 h)
    · exact abs_le_abs_of_nonpos h (sinh_le_self_iff.2 h)
  have a := cosh_two_mul (y / 2)
  have b := cosh_sq (y / 2)
  rw [show 2 * (y / 2) = y by ring, cosh_eq] at a
  linarith

lemma bk (φ : (A ⊕ A) ⊕ F → ℝ) (x : A) : |lf φ x - rt φ x| ^ 2 ≤ 4 * nsq φ := by
  have h1 := sq_le_nsq φ (.inl (.inl x))
  have h2 := sq_le_nsq φ (.inl (.inr x))
  have h3 := sq_nonneg (φ (.inl (.inl x)) + φ (.inl (.inr x)))
  have h4 : |lf φ x - rt φ x| ^ 2 = (φ (.inl (.inl x)) - φ (.inl (.inr x))) ^ 2 := sq_abs _
  rw [h4]; nlinarith

lemma dom_int (hρ : Law ρ) (J : Matrix ((A ⊕ A) ⊕ F) ((A ⊕ A) ⊕ F) ℝ) (k m : A → ℝ) (s : ℝ) :
    Integrable (fun φ => (exp (s * ∑ x, k x * m x * (lf φ x - rt φ x)) + exp (-(s * ∑ x, k x * m x * (lf φ x - rt φ x)))) * exp (pair J φ)) (free ((A ⊕ A) ⊕ F) ρ) := by
  have N := nsq_nonneg (ι := (A ⊕ A) ⊕ F)
  set W : ((A ⊕ A) ⊕ F → ℝ) → ℝ := fun φ => ∑ x, k x * m x * (lf φ x - rt φ x) with hW
  have mW : Measurable W := by unfold W lf rt; fun_prop
  have TW : ∀ σ : ℝ, Tm nsq fun φ => exp (σ * W φ) := fun σ => by
    set K := ∑ x, |σ * (k x * m x)| with hK
    have K0 : 0 ≤ K := sum_nonneg fun x _ => abs_nonneg _
    have T : Tm nsq fun φ => exp (σ * W φ - K) := Tm.exp ((mW.const_mul σ).sub_const K) (c := 4 * K) (by positivity) fun φ => by
      rw [hW, hK, mul_sum, ← sum_sub_distrib, mul_sum, sum_mul]
      refine sum_le_sum fun x _ => ?_
      have a1 := bk φ x
      have a2 : |lf φ x - rt φ x| ≤ 1 + |lf φ x - rt φ x| ^ 2 := by nlinarith [sq_nonneg (|lf φ x - rt φ x| - 1)]
      have a3 : σ * (k x * m x * (lf φ x - rt φ x)) ≤ |σ * (k x * m x)| * |lf φ x - rt φ x| := by rw [← abs_mul, ← mul_assoc]; exact le_abs_self _
      have a4 := mul_le_mul_of_nonneg_left (a2.trans (add_le_add_right a1 1)) (abs_nonneg (σ * (k x * m x)))
      linarith
    have := (Tm.const (N := nsq) (exp K)).mul T
    simpa only [← exp_add, add_sub_cancel] using this
  refine ev_int hρ J (Tm.add N (TW s) ?_)
  simpa only [neg_mul] using TW (-s)

/-- **Gaussian domination for one reflection.** -/
theorem dom_exp (hρ : Law ρ) (R : RefJ J) (m : A → ℝ) (s : ℝ) :
    ∫ φ, (exp (s * ∑ x, J (.inl (.inl x)) (.inl (.inr x)) * m x * (lf φ x - rt φ x)) + exp (-(s * ∑ x, J (.inl (.inl x)) (.inl (.inr x)) * m x * (lf φ x - rt φ x)))) * exp (pair J φ) ∂free _ ρ
      ≤ 2 * exp (s ^ 2 / 2 * ∑ x, J (.inl (.inl x)) (.inl (.inr x)) * m x ^ 2) * ∫ φ, exp (pair J φ) ∂free ((A ⊕ A) ⊕ F) ρ := by
  have := hρ.fin
  set k : A → ℝ := fun x => J (.inl (.inl x)) (.inl (.inr x)) with hk
  have k0 : ∀ x, 0 ≤ k x := R.pos
  set c := ∑ x, k x * m x ^ 2 with hc
  set W : ((A ⊕ A) ⊕ F → ℝ) → ℝ := fun φ => ∑ x, k x * m x * (lf φ x - rt φ x) with hW
  have N := nsq_nonneg (ι := (A ⊕ A) ⊕ F)
  set u : (A → ℝ) → (F → ℝ) → ℝ := fun a f => exp (hP J a f + 1 / 2 * ∑ x, k x * a x ^ 2) with hu
  set U : ((A ⊕ A) ⊕ F → ℝ) → ℝ := fun φ => u (lf φ) (md φ) * u (rt φ) (md φ) with hU
  set θ : ((A ⊕ A) ⊕ F → ℝ) → (A → ℝ) → ℝ := fun φ g => ∑ x, √(k x) * (lf φ x - rt φ x) * g x with hθ
  set β : (A → ℝ) → ℝ := fun g => ∑ x, √(k x) * m x * g x with hβ
  -- completing the square
  have sq : ∀ φ, exp (pair J φ) = U φ * exp (-(1 / 2 * ∑ x, k x * (lf φ x - rt φ x) ^ 2)) := fun φ => by
    rw [hU]; simp only [hu]
    rw [← exp_add, ← exp_add, pair_half R φ]
    congr 1
    have : ∑ x, k x * (lf φ x - rt φ x) ^ 2 = ∑ x, k x * lf φ x ^ 2 + ∑ x, k x * rt φ x ^ 2 - 2 * ∑ x, k x * lf φ x * rt φ x := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [this]; ring
  have G : ∀ φ (σ : ℝ), ∫ g, cos (θ φ g + σ * β g) ∂gm A = exp (-(1 / 2 * ∑ x, k x * (lf φ x - rt φ x) ^ 2)) * exp (-(σ * W φ)) * exp (-(σ ^ 2 / 2 * c)) := fun φ σ => by
    have e : ∀ g, θ φ g + σ * β g = ∑ x, (√(k x) * (lf φ x - rt φ x + σ * m x)) * g x := fun g => by
      rw [hθ, hβ, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
    simp only [e]
    rw [gm_cos, ← exp_add, ← exp_add]
    congr 1
    have : ∑ x, (√(k x) * (lf φ x - rt φ x + σ * m x)) ^ 2 = ∑ x, k x * (lf φ x - rt φ x) ^ 2 + 2 * (σ * W φ) + σ ^ 2 * c := by
      rw [hW, hc]; simp only [mul_sum]
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_pow, sq_sqrt (k0 x)]; ring
    rw [this]; ring
  have ci : ∀ h : (A → ℝ) → ℝ, Measurable h → Integrable (fun g => cos (h g)) (gm A) := fun h mh =>
    Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have mβ : Measurable β := by unfold β; fun_prop
  have mθ : ∀ φ, Measurable (θ φ) := fun φ => by unfold θ; fun_prop
  have mθ2 : Measurable fun p : ((A ⊕ A) ⊕ F → ℝ) × (A → ℝ) => θ p.1 p.2 := by unfold θ lf rt; fun_prop
  -- the difference of the two sides
  have D : ∀ φ, 2 * exp (s ^ 2 / 2 * c) * exp (pair J φ) - (exp (s * W φ) + exp (-(s * W φ))) * exp (pair J φ)
      = 2 * exp (s ^ 2 / 2 * c) * ∫ g, U φ * (cos (θ φ g) * (1 - cos (s * β g))) ∂gm A := fun φ => by
    have e : ∀ g, U φ * (cos (θ φ g) * (1 - cos (s * β g))) = U φ * (cos (θ φ g + 0 * β g) - 1 / 2 * (cos (θ φ g + s * β g) + cos (θ φ g + (-s) * β g))) := fun g => by
      rw [zero_mul, add_zero, neg_mul, ← sub_eq_add_neg, cos_add, cos_sub]; ring
    simp only [e]
    have i := fun σ : ℝ => ci (fun g => θ φ g + σ * β g) ((mθ φ).add (mβ.const_mul σ))
    have i2 : Integrable (fun g => 1 / 2 * (cos (θ φ g + s * β g) + cos (θ φ g + (-s) * β g))) (gm A) := ((i s).add (i (-s))).const_mul _
    rw [integral_const_mul, integral_sub (i 0) i2, integral_const_mul, integral_add (i s) (i (-s)), G, G, G, sq φ]
    have x1 : exp (s ^ 2 / 2 * c) * exp (-(s ^ 2 / 2 * c)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [neg_sq, neg_mul, neg_neg]
    norm_num
    set P := U φ * exp (-(1 / 2 * ∑ x, k x * (lf φ x - rt φ x) ^ 2))
    linear_combination ((U φ * exp (-(1 / 2 * ∑ x, k x * (lf φ x - rt φ x) ^ 2)) * (exp (s * W φ) + exp (-(s * W φ))))) * x1
  have TU : Tm nsq U := by
    have e : U = fun φ => exp (pair J φ) * exp (1 / 2 * ∑ x, k x * (lf φ x - rt φ x) ^ 2) := funext fun φ => by
      rw [sq φ, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    rw [e]
    refine (tm_exp J).mul (Tm.exp (by unfold lf rt; fun_prop) (c := 2 * ∑ x, k x) (mul_nonneg zero_le_two (sum_nonneg fun x _ => k0 x)) fun φ => ?_)
    rw [mul_assoc, sum_mul, mul_sum, mul_sum]
    refine sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_left (bk φ x) (k0 x)
    rw [sq_abs] at this; linarith
  have IU : Integrable U (free ((A ⊕ A) ⊕ F) ρ) := Tm.int (nsq_int hρ) TU
  have I1 : Integrable (fun φ => exp (pair J φ)) (free ((A ⊕ A) ⊕ F) ρ) := Tm.int (nsq_int hρ) (tm_exp J)
  have I2 : Integrable (fun φ => (exp (s * W φ) + exp (-(s * W φ))) * exp (pair J φ)) (free ((A ⊕ A) ⊕ F) ρ) := dom_int hρ J k m s
  have key : 0 ≤ ∫ φ, ∫ g, U φ * (cos (θ φ g) * (1 - cos (s * β g))) ∂gm A ∂free ((A ⊕ A) ⊕ F) ρ := by
    have I : Integrable (fun p : ((A ⊕ A) ⊕ F → ℝ) × (A → ℝ) => U p.1 * (cos (θ p.1 p.2) * (1 - cos (s * β p.2)))) ((free ((A ⊕ A) ⊕ F) ρ).prod (gm A)) := by
      refine (IU.comp_fst (gm A)).mul_bdd (c := 2) ?_ (ae_of_all _ fun p => ?_)
      · exact ((measurable_cos.comp mθ2).mul (measurable_const.sub (measurable_cos.comp ((mβ.comp measurable_snd).const_mul s)))).aestronglyMeasurable
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have a1 := abs_cos_le_one (θ p.1 p.2)
        have a2 : |1 - cos (s * β p.2)| ≤ 2 := by rw [abs_le]; constructor <;> linarith [neg_one_le_cos (s * β p.2), cos_le_one (s * β p.2)]
        nlinarith [abs_nonneg (cos (θ p.1 p.2)), abs_nonneg (1 - cos (s * β p.2))]
    rw [integral_integral_swap I]
    refine integral_nonneg fun g => ?_
    have e : ∀ φ, U φ * (cos (θ φ g) * (1 - cos (s * β g))) = (1 - cos (s * β g)) * ((u (lf φ) (md φ) * cos (∑ x, √(k x) * g x * lf φ x)) * (u (rt φ) (md φ) * cos (∑ x, √(k x) * g x * rt φ x))
        + (u (lf φ) (md φ) * sin (∑ x, √(k x) * g x * lf φ x)) * (u (rt φ) (md φ) * sin (∑ x, √(k x) * g x * rt φ x))) := fun φ => by
      have : θ φ g = ∑ x, √(k x) * g x * lf φ x - ∑ x, √(k x) * g x * rt φ x := by rw [hθ, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
      rw [this, cos_sub, hU]; ring
    simp only [e]
    rw [Pi.zero_apply, integral_const_mul]
    refine mul_nonneg (by linarith [cos_le_one (s * β g)]) ?_
    rw [integral_add]
    · exact add_nonneg (fub fun a f => u a f * cos (∑ x, √(k x) * g x * a x)) (fub fun a f => u a f * sin (∑ x, √(k x) * g x * a x))
    · have : (fun φ => (u (lf φ) (md φ) * cos (∑ x, √(k x) * g x * lf φ x)) * (u (rt φ) (md φ) * cos (∑ x, √(k x) * g x * rt φ x))) = fun φ => U φ * (cos (∑ x, √(k x) * g x * lf φ x) * cos (∑ x, √(k x) * g x * rt φ x)) := funext fun φ => by rw [hU]; ring
      rw [this]
      refine IU.mul_bdd (c := 1) (Measurable.aestronglyMeasurable (by unfold lf rt; fun_prop)) (ae_of_all _ fun φ => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]; exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _)
    · have : (fun φ => (u (lf φ) (md φ) * sin (∑ x, √(k x) * g x * lf φ x)) * (u (rt φ) (md φ) * sin (∑ x, √(k x) * g x * rt φ x))) = fun φ => U φ * (sin (∑ x, √(k x) * g x * lf φ x) * sin (∑ x, √(k x) * g x * rt φ x)) := funext fun φ => by rw [hU]; ring
      rw [this]
      refine IU.mul_bdd (c := 1) (Measurable.aestronglyMeasurable (by unfold lf rt; fun_prop)) (ae_of_all _ fun φ => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]; exact mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) (abs_sin_le_one _)
  have E := integral_congr_ae (μ := free ((A ⊕ A) ⊕ F) ρ) (ae_of_all _ D)
  rw [integral_sub (I1.const_mul _) I2, integral_const_mul, integral_const_mul] at E
  have := mul_nonneg (by positivity : 0 ≤ 2 * exp (s ^ 2 / 2 * c)) key
  linarith

/-- **The infrared bound for one reflection**, in a finite system. -/
theorem dom_finite (hρ : Law ρ) (R : RefJ J) (m : A → ℝ) :
    ev ρ J (fun φ => (∑ x, J (.inl (.inl x)) (.inl (.inr x)) * m x * (lf φ x - rt φ x)) ^ 2) ≤ ∑ x, J (.inl (.inl x)) (.inl (.inr x)) * m x ^ 2 := by
  set k : A → ℝ := fun x => J (.inl (.inl x)) (.inl (.inr x)) with hk
  have k0 : ∀ x, 0 ≤ k x := R.pos
  set c := ∑ x, k x * m x ^ 2 with hc
  have c0 : 0 ≤ c := sum_nonneg fun x _ => mul_nonneg (k0 x) (sq_nonneg _)
  have N := nsq_nonneg (ι := (A ⊕ A) ⊕ F)
  set W : ((A ⊕ A) ⊕ F → ℝ) → ℝ := fun φ => ∑ x, k x * m x * (lf φ x - rt φ x) with hW
  have Z := Z_pos hρ J
  change ev ρ J (fun φ => W φ ^ 2) ≤ _
  unfold ev
  rw [div_le_iff₀ Z]
  have TW : Tm nsq W := Tm.sum N _ fun x => (Tm.const _).mul (by
    have := Tm.add N (tm_coord (ι := (A ⊕ A) ⊕ F) (.inl (.inl x))) ((Tm.const (-1)).mul (tm_coord (.inl (.inr x))))
    simp only [neg_one_mul, ← sub_eq_add_neg] at this
    exact this)
  have I1 : Integrable (fun φ => exp (pair J φ)) (free ((A ⊕ A) ⊕ F) ρ) := Tm.int (nsq_int hρ) (tm_exp J)
  have I2 := ev_int hρ J (TW.pow 2)
  set z := ∫ φ, exp (pair J φ) ∂free ((A ⊕ A) ⊕ F) ρ with hz
  set I := ∫ φ, W φ ^ 2 * exp (pair J φ) ∂free ((A ⊕ A) ⊕ F) ρ with hI
  -- the second order in `r`
  have key : ∀ r : ℝ, r ^ 2 * I ≤ 2 * (exp (r ^ 2 / 2 * c) - 1) * z := fun r => by
    have d := dom_exp hρ R m r
    change ∫ φ, (exp (r * W φ) + exp (-(r * W φ))) * exp (pair J φ) ∂free _ ρ ≤ 2 * exp (r ^ 2 / 2 * c) * z at d
    have low : ∫ φ, (2 + r ^ 2 * W φ ^ 2) * exp (pair J φ) ∂free _ ρ ≤ ∫ φ, (exp (r * W φ) + exp (-(r * W φ))) * exp (pair J φ) ∂free ((A ⊕ A) ⊕ F) ρ := by
      refine integral_mono ?_ (dom_int hρ J k m r) fun φ => mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      · refine ((I1.const_mul 2).add (I2.const_mul (r ^ 2))).congr (ae_of_all _ fun φ => ?_)
        simp only [Pi.add_apply]; ring
      · rw [← mul_pow]; exact two_cosh _
    have e : ∫ φ, (2 + r ^ 2 * W φ ^ 2) * exp (pair J φ) ∂free ((A ⊕ A) ⊕ F) ρ = 2 * z + r ^ 2 * I := by
      rw [hz, hI, ← integral_const_mul, ← integral_const_mul, ← integral_add (I1.const_mul 2) (I2.const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun φ => by ring)
    rw [e] at low
    linarith
  suffices h : I / z ≤ c by rwa [div_le_iff₀ Z] at h
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  set q := min (1 / (c + 1)) (2 * ε / (c ^ 2 + 1)) with hq
  have q0 : 0 < q := by positivity
  have q1 : q * c ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (min_le_left (1 / (c + 1)) (2 * ε / (c ^ 2 + 1))) c0
    refine h.trans ?_
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  have q2 : q * c ^ 2 ≤ 2 * ε := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (1 / (c + 1)) (2 * ε / (c ^ 2 + 1))) (sq_nonneg c)
    refine h.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have k := key (√q)
  rw [sq_sqrt q0.le] at k
  have qc : 0 ≤ q / 2 * c := by positivity
  have ex := abs_le.1 (abs_exp_sub_one_sub_id_le (x := q / 2 * c) (by rw [abs_of_nonneg qc]; linarith))
  have k2 : q * I ≤ q * ((c + ε) * z) := by
    refine k.trans ?_
    have a : 2 * (exp (q / 2 * c) - 1) ≤ q * (c + ε) := by nlinarith [ex.2, mul_le_mul_of_nonneg_left q2 q0.le]
    calc _ ≤ q * (c + ε) * z := mul_le_mul_of_nonneg_right a Z.le
      _ = _ := by ring
  rw [div_le_iff₀ Z]
  exact le_of_mul_le_mul_left k2 q0

end fin

/-! ### The lattice -/

section inf
variable {d : ℕ} {ρ : Measure ℝ} {K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {θ : (Fin d → ℤ) → (Fin d → ℤ)} {N : (Fin d → ℤ) → Prop}

/-- The infrared bound for one reflection in a finite symmetric set; `B` is a set of points next to the plane. -/
theorem dom_vol (hρ : Law ρ) (M : Mirror K θ N) {V B : Finset (Fin d → ℤ)} (hV : ∀ x ∈ V, θ x ∈ V) (hB : B ⊆ V) (BN : ∀ x ∈ B, N x) {κ : ℝ} (κ0 : 0 < κ)
    (hK : ∀ x ∈ B, K x (θ x) = κ) :
    κ * ∑ x ∈ B, ∑ y ∈ B, (gV ρ K V x y - gV ρ K V x (θ y) - gV ρ K V (θ x) y + gV ρ K V (θ x) (θ y)) ≤ #B := by
  classical
  let A := {v : V // N v}
  let F := {v : V // ¬ N v ∧ θ v = v}
  let f : (A ⊕ A) ⊕ F → V := Sum.elim (Sum.elim (fun a => a.1) fun a => ⟨θ a.1, hV _ a.1.2⟩) fun a => a.1
  have inj : Function.Injective f := by
    rintro ((a | a) | a) ((b | b) | b) h <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at h
    · rw [Subtype.ext h]
    · have h' : (a.1 : Fin d → ℤ) = θ b.1 := congrArg Subtype.val h
      exact absurd a.2 (h' ▸ M.dis _ b.2)
    · exact absurd a.2 (h ▸ b.2.1)
    · have h' : θ a.1 = (b.1 : Fin d → ℤ) := congrArg Subtype.val h
      exact absurd b.2 (h' ▸ M.dis _ a.2)
    · have h' : θ a.1 = θ b.1 := congrArg Subtype.val h
      have : (a.1 : Fin d → ℤ) = b.1 := by rw [← M.inv a.1, h', M.inv]
      rw [Subtype.ext (Subtype.ext this)]
    · have h' : θ a.1 = (b.1 : Fin d → ℤ) := congrArg Subtype.val h
      have : (a.1 : Fin d → ℤ) = b.1 := by rw [← M.inv a.1, h', b.2.2]
      exact absurd a.2 (this ▸ b.2.1)
    · exact absurd b.2 (h ▸ a.2.1)
    · have h' : (a.1 : Fin d → ℤ) = θ b.1 := congrArg Subtype.val h
      have : (b.1 : Fin d → ℤ) = a.1 := by rw [← M.inv b.1, ← h', a.2.2]
      exact absurd b.2 (this ▸ a.2.1)
    · rw [Subtype.ext h]
  have sur : Function.Surjective f := fun v => by
    by_cases h : N v
    · exact ⟨.inl (.inl ⟨v, h⟩), rfl⟩
    · by_cases k : N (θ v)
      · exact ⟨.inl (.inr ⟨⟨θ v, hV _ v.2⟩, k⟩), Subtype.ext (M.inv v)⟩
      · exact ⟨.inr ⟨v, h, M.fix _ h k⟩, rfl⟩
  let e : (A ⊕ A) ⊕ F ≃ V := Equiv.ofBijective f ⟨inj, sur⟩
  have R : RefJ (fun p q => K (e p) (e q)) := by
    refine ⟨fun p q => M.symm _ _, fun a b => M.Ki _ _, fun a b => ?_, fun a b h => ?_, fun a => M.nonneg _ _⟩
    · change K (θ a.1) b.1 = K a.1 b.1
      conv_lhs => rw [← b.2.2]
      exact M.Ki _ _
    · exact M.cross _ _ a.2 b.2 fun k => h (Subtype.ext (Subtype.ext k))
  -- sums over `B`
  have sB : ∀ g : (Fin d → ℤ) → ℝ, ∑ v : A, (if (v.1 : Fin d → ℤ) ∈ B then g v.1 else 0) = ∑ x ∈ B, g x := fun g => by
    have i : Function.Injective fun v : A => (v.1 : Fin d → ℤ) := fun v w h => Subtype.ext (Subtype.ext h)
    refine (sum_map univ ⟨_, i⟩ fun x => if x ∈ B then g x else 0).symm.trans ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter, Finset.mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun h => h.2, fun h => ⟨⟨⟨⟨x, hB h⟩, BN x h⟩, rfl⟩, h⟩⟩
  have key := dom_finite hρ R fun v => if (v.1 : Fin d → ℤ) ∈ B then 1 else 0
  let co : (V → ℝ) → (Fin d → ℤ) → ℝ := fun φ x => if h : x ∈ V then φ ⟨x, h⟩ else 0
  have cV : ∀ φ x (h : x ∈ V), co φ x = φ ⟨x, h⟩ := fun φ x h => dite_eq_left h
  have ke : ∀ v : A, (v.1 : Fin d → ℤ) ∈ B → K (e (.inl (.inl v))) (e (.inl (.inr v))) = κ := fun v h => hK _ h
  have o1 : ∑ v : A, K (e (.inl (.inl v))) (e (.inl (.inr v))) * (if (v.1 : Fin d → ℤ) ∈ B then (1 : ℝ) else 0) ^ 2 = κ * #B := by
    have := sB fun _ => κ
    rw [sum_const, nsmul_eq_mul, mul_comm] at this
    rw [← this]
    refine sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rw [ke v h]; ring
    · ring
  have o2 : ∀ φ : V → ℝ, ∑ v : A, K (e (.inl (.inl v))) (e (.inl (.inr v))) * (if (v.1 : Fin d → ℤ) ∈ B then (1 : ℝ) else 0) * (lf (fun p => φ (e p)) v - rt (fun p => φ (e p)) v)
      = κ * ∑ x ∈ B, (co φ x - co φ (θ x)) := fun φ => by
    rw [mul_sum, ← sB]
    refine sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rw [ke v h, cV φ _ v.1.2, cV φ _ (hV _ v.1.2)]; simp only [mul_one]; rfl
    · ring
  have eq := ev_equiv hρ e (fun a b : V => K a b) fun φ => (∑ v : A, K (e (.inl (.inl v))) (e (.inl (.inr v))) * (if (v.1 : Fin d → ℤ) ∈ B then (1 : ℝ) else 0) * (lf φ v - rt φ v)) ^ 2
  have key := eq.trans_le key
  simp only [o1, o2] at key
  let KV : Matrix V V ℝ := fun a b => K a b
  change ev ρ KV _ ≤ _ at key
  have Tc : ∀ x, Tm (nsq (ι := V)) fun φ => co φ x := fun x => by
    by_cases h : x ∈ V
    · simp only [cV _ x h]; exact tm_coord _
    · have : (fun φ => co φ x) = fun _ => (0 : ℝ) := funext fun φ => dite_eq_right h
      rw [this]; exact Tm.const _
  have gc : ∀ x y, x ∈ V → y ∈ V → ev ρ KV (fun φ => co φ x * co φ y) = gV ρ K V x y := fun x y hx hy => by
    simp only [cV _ _ hx, cV _ _ hy]; unfold gV; rw [dite_eq_left ⟨hx, hy⟩]; rfl
  have ex : ∀ φ : V → ℝ, (κ * ∑ x ∈ B, (co φ x - co φ (θ x))) ^ 2 = κ ^ 2 * ∑ x ∈ B, ∑ y ∈ B, (co φ x * co φ y + (-1) * (co φ x * co φ (θ y)) + (-1) * (co φ (θ x) * co φ y) + co φ (θ x) * co φ (θ y)) := fun φ => by
    rw [mul_pow, sq (∑ x ∈ B, _), sum_mul_sum]
    congr 1
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [ex] at key
  have T2 : ∀ x y, Tm (nsq (ι := V)) fun φ => co φ x * co φ y := fun x y => (Tc x).mul (Tc y)
  have T3 : ∀ x y, Tm (nsq (ι := V)) fun φ => (-1) * (co φ x * co φ y) := fun x y => (Tm.const _).mul (T2 x y)
  have T : ∀ x y, Tm (nsq (ι := V)) fun φ => co φ x * co φ y + (-1) * (co φ x * co φ (θ y)) + (-1) * (co φ (θ x) * co φ y) + co φ (θ x) * co φ (θ y) := fun x y =>
    Tm.add nsq_nonneg (Tm.add nsq_nonneg (Tm.add nsq_nonneg (T2 _ _) (T3 _ _)) (T3 _ _)) (T2 _ _)
  have ea : ∀ {f g : (V → ℝ) → ℝ}, Tm nsq f → Tm nsq g → ev ρ KV (fun φ => f φ + g φ) = ev ρ KV f + ev ρ KV g := fun {f g} hf hg => by
    unfold ev; simp only [add_mul]
    rw [integral_add (ev_int hρ KV hf) (ev_int hρ KV hg), add_div]
  rw [ev_mul, ev_sum hρ _ _ fun x => Tm.sum nsq_nonneg _ fun y => T x y] at key
  have S : ∑ x ∈ B, ev ρ KV (fun φ => ∑ y ∈ B, (co φ x * co φ y + (-1) * (co φ x * co φ (θ y)) + (-1) * (co φ (θ x) * co φ y) + co φ (θ x) * co φ (θ y)))
      = ∑ x ∈ B, ∑ y ∈ B, (gV ρ K V x y - gV ρ K V x (θ y) - gV ρ K V (θ x) y + gV ρ K V (θ x) (θ y)) := by
    refine sum_congr rfl fun x hx => ?_
    rw [ev_sum hρ _ _ fun y => T x y]
    refine sum_congr rfl fun y hy => ?_
    have x1 := hB hx
    have y1 := hB hy
    rw [ea (Tm.add nsq_nonneg (Tm.add nsq_nonneg (T2 _ _) (T3 _ _)) (T3 _ _)) (T2 _ _), ea (Tm.add nsq_nonneg (T2 _ _) (T3 _ _)) (T3 _ _), ea (T2 _ _) (T3 _ _), ev_mul, ev_mul,
      gc _ _ x1 y1, gc _ _ x1 (hV _ y1), gc _ _ (hV _ x1) y1, gc _ _ (hV _ x1) (hV _ y1)]
    ring
  rw [S] at key
  refine le_of_mul_le_mul_left (a := κ) ?_ κ0
  linarith

/-- The infrared bound for one reflection, in infinite volume. -/
theorem dom_inf (hρ : Law ρ) (M : Mirror K θ N) (fin : ∀ x y, gInf ρ K x y ≠ ∞) {B : Finset (Fin d → ℤ)} (BN : ∀ x ∈ B, N x) {κ : ℝ} (κ0 : 0 < κ)
    (hK : ∀ x ∈ B, K x (θ x) = κ) :
    κ * ∑ x ∈ B, ∑ y ∈ B, ((gInf ρ K x y).toReal - (gInf ρ K x (θ y)).toReal - (gInf ρ K (θ x) y).toReal + (gInf ρ K (θ x) (θ y)).toReal) ≤ #B := by
  classical
  have mono : ∀ x y, Monotone fun V => ENNReal.ofReal (gV ρ K V x y) := fun x y V W h => ENNReal.ofReal_le_ofReal (gV_mono hρ M.nonneg h x y)
  have lim : ∀ x y, Tendsto (fun V => gV ρ K V x y) atTop (𝓝 (gInf ρ K x y).toReal) := fun x y => by
    have := (ENNReal.tendsto_toReal (fin x y)).comp (tendsto_atTop_iSup (mono x y))
    refine this.congr fun V => ?_
    exact ENNReal.toReal_ofReal (gV_nonneg hρ M.nonneg V x y)
  set s : Finset (Fin d → ℤ) → Finset (Fin d → ℤ) := fun V => V ∪ V.image θ with hs
  have st : Tendsto s atTop atTop := tendsto_atTop_mono (fun V => subset_union_left) tendsto_id
  have L := (tendsto_finsetSum B fun x _ => tendsto_finsetSum B fun y _ =>
    ((((lim x y).comp st).sub ((lim x (θ y)).comp st)).sub ((lim (θ x) y).comp st)).add ((lim (θ x) (θ y)).comp st)).const_mul κ
  refine le_of_tendsto L ?_
  filter_upwards [eventually_ge_atTop B] with V h
  refine dom_vol hρ M (V := s V) (fun y hy => ?_) (fun x hx => mem_union_left _ (h hx)) BN κ0 hK
  rcases mem_union.1 hy with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 h
    rw [M.inv]; exact mem_union_left _ hz

end inf

end DSTriviality.Spin

namespace DSTriviality.Flat

open Current Hankel
open Spin (Law gInf)
open scoped ENNReal NNReal

lemma two_sum (w : ℕ → ℝ) : HasSum (fun n : ℕ => (if n = 0 then 1 else if n = 1 then -1 else 0 : ℝ) * w n) (w 0 - w 1) := by
  have h : HasSum (fun n : ℕ => (if n = 0 then 1 else if n = 1 then -1 else 0 : ℝ) * w n) (∑ n ∈ range 2, (if n = 0 then 1 else if n = 1 then -1 else 0 : ℝ) * w n) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by
      rw [mem_range, not_lt] at hn
      rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  simpa [sum_range_succ, sub_eq_add_neg] using h

/-- At momentum `π` the Fourier series is at most `w_0 - w_1`. -/
lemma four_pi {w : ℕ → ℝ} (h : Hk w) (s : Summable w) : four w π ≤ w 0 - w 1 := by
  have k := pos_func h s (g := fun n => (if n = 0 then 1 else if n = 1 then -1 else 0) - co π n) (G := 3) (fun n => (abs_sub _ _).trans (by
    have := co_le π n
    have : |(if n = 0 then 1 else if n = 1 then -1 else 0 : ℝ)| ≤ 1 := by split_ifs <;> norm_num
    linarith)) fun x x0 x1 => by
      have a := co_sum x0 x1 π
      have b := two_sum fun n => x ^ n
      rw [pow_zero, pow_one] at b
      have c := b.sub a
      simp only [← sub_mul] at c
      rw [c.tsum_eq, cos_pi, show 1 - 2 * x * -1 + x ^ 2 = (1 + x) ^ 2 by ring, sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg x0 (by linarith : 0 ≤ 1 - x), mul_nonneg (mul_nonneg x0 x0) (by linarith : 0 ≤ 1 - x)]
  have b := two_sum w
  have c := b.sub (four_summable h s π).hasSum
  simp only [← sub_mul] at c
  rw [c.tsum_eq] at k
  unfold four; linarith

variable {ρ : Measure ℝ} {J : ℝ≥0}

/-- The infrared bound at zero momentum in the planes. -/
theorem layer (hρ : Law ρ) (J0 : 0 < J) (hs : ∑' x, SS ρ J x ≠ ∞) :
    J * ∑' y : Fin 3 → ℤ, ((SS ρ J (Fin.cons 0 y : Fin 4 → ℤ)).toReal - (SS ρ J (Fin.cons 1 y : Fin 4 → ℤ)).toReal) ≤ 1 / 2 := by
  classical
  have fin : ∀ x y, gInf ρ (fl J) x y ≠ ∞ := fun x y => by rw [gInf_trans hρ]; exact SS_top hs _
  have F := fld_of hρ hs
  set T : ℤ → (Fin 3 → ℤ) → ℝ := fun n y => (SS ρ J (Fin.cons n y : Fin 4 → ℤ)).toReal with hT
  have D : Dir T := F.ax
  have L := (avg_lim ((D.sum1 0).sub (D.sum1 1))).const_mul (J : ℝ)
  refine le_of_tendsto L ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have i : Function.Injective fun y : Fin 3 → ℤ => (Fin.cons 1 y : Fin 4 → ℤ) := fun y z h => funext fun l => by simpa using congrFun h l.succ
  have ry : ∀ y : Fin 3 → ℤ, Spin.refl (0 : Fin 4) ((1 : ℕ) : ℤ) (Fin.cons 1 y : Fin 4 → ℤ) = (Fin.cons 0 y : Fin 4 → ℤ) := fun y => by
    ext l
    refine Fin.cases ?_ (fun l => ?_) l
    · rw [Spin.refl_same]; simp
    · rw [Spin.refl_other (Fin.succ_ne_zero l)]; simp
  have k := Spin.dom_inf hρ (mir_ax (J := J) 1) fin (B := (cube 3 ℓ).map ⟨_, i⟩) (fun x hx => ?_) (κ := J) (by exact_mod_cast J0) fun x hx => ?_
  · rw [card_map, card_cube, sum_map] at k
    simp only [sum_map, Function.Embedding.coeFn_mk, ry, gInf_trans hρ] at k
    have e : ∀ (a b : ℤ) (y z : Fin 3 → ℤ), (Fin.cons a y : Fin 4 → ℤ) - (Fin.cons b z : Fin 4 → ℤ) = (Fin.cons (a - b) (y - z) : Fin 4 → ℤ) := fun a b y z => by
      ext l; refine Fin.cases ?_ (fun l => ?_) l <;> simp
    have c : ∀ y z : Fin 3 → ℤ, (SS ρ J ((Fin.cons 1 y : Fin 4 → ℤ) - (Fin.cons 1 z : Fin 4 → ℤ))).toReal - (SS ρ J ((Fin.cons 1 y : Fin 4 → ℤ) - (Fin.cons 0 z : Fin 4 → ℤ))).toReal
        - (SS ρ J ((Fin.cons 0 y : Fin 4 → ℤ) - (Fin.cons 1 z : Fin 4 → ℤ))).toReal + (SS ρ J ((Fin.cons 0 y : Fin 4 → ℤ) - (Fin.cons 0 z : Fin 4 → ℤ))).toReal = 2 * (T 0 (y - z) - T 1 (y - z)) := fun y z => by
      have ev := D.even 1 (y - z)
      simp only [e, sub_self, sub_zero, zero_sub]
      change T 0 _ - T 1 _ - T (-1) _ + T 0 _ = _
      rw [ev]; ring
    simp only [c, ← mul_sum] at k
    have l0 : (0 : ℝ) < (ℓ : ℝ) ^ 3 := by positivity
    rw [mul_left_comm, inv_mul_le_iff₀ l0]
    push_cast at k; linarith
  · obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx
    simp
  · obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx
    refine ite_eq_left ⟨0, ?_, fun l hl => ?_⟩
    · rw [Spin.refl_same]; simp
    · rw [Spin.refl_other hl]

/-- The constant in the infrared bound. -/
noncomputable def cIR : ℝ := 4 * (16 * 9 ^ 4 * (π ^ 2 / 4 * ∫ q, pb q) / (2 * π) ^ 4)

/-- **The infrared bound at the origin**: `J ⟨φ_0²⟩ ≤ cIR`, for every even single-site law and every coupling with finite susceptibility. -/
theorem J_S0 (hρ : Law ρ) (hs : ∑' x, SS ρ J x ≠ ∞) (s0 : 0 < (SS ρ J 0).toReal) : J * (SS ρ J 0).toReal ≤ cIR := by
  have F := fld_of hρ hs
  set S : Z4 → ℝ := fun x => (SS ρ J x).toReal with hS
  have h := chi_Th F s0 (r := 0) (M := 1) le_rfl (by norm_num)
  have z : chiB S 0 = S 0 := by
    have : zb 0 = {0} := by ext x; rw [mem_zb, mem_singleton]; exact ⟨fun h => by by_contra n; have := nrm_pos n; omega, fun h => by rw [h, nrm_zero]⟩
    unfold chiB; rw [this, sum_singleton]
  rw [z, Nat.cast_one, inv_one, one_pow, one_mul] at h
  set q := 16 * 9 ^ 4 * (π ^ 2 / 4 * ∫ q, pb q) / (2 * π) ^ 4 with hq
  have t1 := Th_mono F zero_le_one (by linarith [pi_gt_three] : (1 : ℝ) ≤ π) le_rfl
  have t0 := Th_nonneg F 1
  have q0 : 0 < q := by
    by_contra n
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 n) t0
    change 0 < S 0 at s0
    linarith
  rcases eq_or_lt_of_le (show 0 ≤ J from J.2) with j | j
  · rw [← j]; unfold cIR; rw [NNReal.coe_zero, zero_mul]; positivity
  have p : (J : ℝ) * Th S π ≤ 4 := by
    set T : ℤ → (Fin 3 → ℤ) → ℝ := fun n y => S (Fin.cons n y : Fin 4 → ℤ) with hT
    have D : Dir T := F.ax
    have e : (![π, 0, 0, 0] : Fin 4 → ℝ) = (Fin.cons π (0 : Fin 3 → ℝ) : Fin 4 → ℝ) := by ext l; fin_cases l <;> rfl
    have f := four_pi (D.hk 0) (D.wv_sum 0)
    have w : ∀ n : ℕ, wv T 0 n = ∑' y, T n y := fun n => by
      unfold wv; exact tsum_congr fun y => by simp [dt]
    have g := layer hρ j hs
    rw [(D.sum1 0).tsum_sub (D.sum1 1)] at g
    rw [w, w, Nat.cast_zero, Nat.cast_one] at f
    unfold Th
    rw [e, Fh_cons, D.eq_four, cos_pi]
    have := mul_le_mul_of_nonneg_left f J.2
    change (J : ℝ) * _ ≤ J * _ at this
    linarith
  unfold cIR
  calc (J : ℝ) * S 0 ≤ J * (q * Th S π) := by gcongr; exact h.trans (by gcongr)
    _ = q * (J * Th S π) := by ring
    _ ≤ q * 4 := by gcongr
    _ = _ := by ring

end DSTriviality.Flat
