import RealTime.DsMThRate
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The transition rate of a detector in closed form

`JE_eq`: `∫ e^{-iEs} GM m s ds = (4π³)⁻¹ Γ(3/4 + ν/2 + iE/2) Γ(3/4 - ν/2 - iE/2) Γ(3/4 + ν/2 - iE/2) Γ(3/4 - ν/2 + iE/2)` with `ν² = 9/4 - m`.  The double integral over the time `s` and the
rapidity `t` factorises in the variables `(s + t)/2`, `(s - t)/2`, because `cosh s + cosh t = 2 cosh((s + t)/2) cosh((s - t)/2)`; the factors are beta integrals.
-/

open Set Filter Topology Complex MeasureTheory

namespace RealTime.DsM.Th

/-- The beta integral on the real line. -/
lemma beta_line {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) : Integrable (fun u : ℝ => cexp (p * u) * ((1 + Real.exp u : ℝ) : ℂ) ^ (-(p + q))) ∧
    ∫ u : ℝ, cexp (p * u) * ((1 + Real.exp u : ℝ) : ℂ) ^ (-(p + q)) = Gamma p * Gamma q / Gamma (p + q) := by
  set g : ℝ → ℂ := fun x => (x : ℂ) ^ (p - 1) * (1 - (x : ℂ)) ^ (q - 1) with hg
  have e : ∀ u : ℝ, |Real.sigmoid u * (1 - Real.sigmoid u)| • g (Real.sigmoid u) = cexp (p * u) * ((1 + Real.exp u : ℝ) : ℂ) ^ (-(p + q)) := fun u => by
    have s0 := Real.sigmoid_pos u
    have s1 : 0 < 1 - Real.sigmoid u := sub_pos.2 (Real.sigmoid_lt_one u)
    have E0 : 0 < 1 + Real.exp u := by positivity
    have v1 : 1 - Real.sigmoid u = (1 + Real.exp u)⁻¹ := by rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg]
    have v0 : Real.sigmoid u = Real.exp u * (1 + Real.exp u)⁻¹ := by
      rw [Real.sigmoid_def, Real.exp_neg]; field_simp; ring
    have c : ∀ {x : ℝ} (_ : 0 < x) (a : ℂ), (x : ℂ) * (x : ℂ) ^ (a - 1) = (x : ℂ) ^ a := fun {x} hx a => by
      have n : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
      rw [cpow_sub _ _ n, cpow_one]; field_simp
    rw [abs_of_pos (mul_pos s0 s1), real_smul, hg]
    simp only
    rw [show (1 - (Real.sigmoid u : ℂ)) = ((1 - Real.sigmoid u : ℝ) : ℂ) by push_cast; rfl]
    calc _ = ((Real.sigmoid u : ℂ) * (Real.sigmoid u : ℂ) ^ (p - 1)) * (((1 - Real.sigmoid u : ℝ) : ℂ) * ((1 - Real.sigmoid u : ℝ) : ℂ) ^ (q - 1)) := by push_cast; ring
      _ = (Real.sigmoid u : ℂ) ^ p * ((1 - Real.sigmoid u : ℝ) : ℂ) ^ q := by rw [c s0, c s1]
      _ = _ := by
        have n : ((1 + Real.exp u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 E0.ne'
        rw [v1, v0, ofReal_mul, ofReal_mul_cpow (Real.exp_pos u).le, mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.2 (by positivity)), ofReal_inv,
          inv_cpow _ _ (by rw [arg_ofReal_of_nonneg E0.le]; exact Real.pi_pos.ne), cpow_neg]
        congr 1
        rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_pos u).ne'), ← ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]
  have d : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt Real.sigmoid (Real.sigmoid u * (1 - Real.sigmoid u)) univ u := fun u _ => (Real.hasDerivAt_sigmoid u).hasDerivWithinAt
  have im : Real.sigmoid '' univ = Ioo 0 1 := by rw [image_univ, Real.range_sigmoid]
  have ii := betaIntegral_convergent hp hq
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at ii
  have i1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ d Real.sigmoid_injective.injOn g).1 (by rw [im]; exact ii)
  have v := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ d Real.sigmoid_injective.injOn g
  rw [im, setIntegral_univ] at v
  rw [integrableOn_univ] at i1
  simp only [e] at i1 v
  refine ⟨i1, ?_⟩
  rw [← v, ← betaIntegral_eq_Gamma_mul_div _ _ hp hq, betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- `cosh^{-3/2}` -/
noncomputable def chp (u : ℝ) : ℝ := Real.cosh u ^ (-(3 / 2) : ℝ)

lemma gam32 : Gamma (3 / 2) = ((√Real.pi / 2 : ℝ) : ℂ) := by
  have : Gamma (((3 / 2 : ℝ)) : ℂ) = ((√Real.pi / 2 : ℝ) : ℂ) := by
    rw [Gamma_ofReal, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; push_cast; ring
  rw [← this]; push_cast; rfl

/-- The Fourier–Laplace transform of `cosh^{-3/2}`. -/
lemma chp_ft {w : ℂ} (hw : |w.re| < 3 / 2) : Integrable (fun u : ℝ => cexp (w * u) * (chp u : ℂ)) ∧
    ∫ u : ℝ, cexp (w * u) * (chp u : ℂ) = ((√2 * (2 / √Real.pi) : ℝ) : ℂ) * (Gamma (3 / 4 + w / 2) * Gamma (3 / 4 - w / 2)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hw
  have n2 : (w / 2).re = w.re / 2 := by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_re]
  have n3 : (3 / 4 : ℂ).re = 3 / 4 := by rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  have hp : 0 < (3 / 4 + w / 2).re := by rw [add_re, n2, n3]; linarith
  have hq : 0 < (3 / 4 - w / 2).re := by rw [sub_re, n2, n3]; linarith
  obtain ⟨i, v⟩ := beta_line hp hq
  rw [show (3 / 4 + w / 2) + (3 / 4 - w / 2) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring] at i v
  set g : ℝ → ℂ := fun u => cexp ((3 / 4 + w / 2) * u) * ((1 + Real.exp u : ℝ) : ℂ) ^ (-((3 / 2 : ℝ) : ℂ)) with hg
  have e : ∀ u : ℝ, cexp (w * u) * (chp u : ℂ) = ((2 ^ (3 / 2 : ℝ) : ℝ) : ℂ) * g (2 * u) := fun u => by
    have a : Real.cosh u = Real.exp (-u) * (1 + Real.exp (2 * u)) / 2 := by
      rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add, show -u + 2 * u = u by ring, add_comm]
    have p : 0 < 1 + Real.exp (2 * u) := by positivity
    have b : chp u = 2 ^ (3 / 2 : ℝ) * (Real.exp (3 / 2 * u) * (1 + Real.exp (2 * u)) ^ (-(3 / 2) : ℝ)) := by
      unfold chp
      rw [a, Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow (Real.exp_pos _).le p.le, ← Real.exp_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, show -u * -(3 / 2) = 3 / 2 * u by ring]
      ring
    rw [b, hg]; simp only
    rw [← ofReal_neg, ← ofReal_cpow p.le, ofReal_mul, ofReal_mul, ofReal_exp, mul_left_comm, ← mul_assoc (cexp _), ← Complex.exp_add]
    congr 3; push_cast; ring_nf
  simp only [e]
  refine ⟨(i.comp_mul_left' two_ne_zero).const_mul _, ?_⟩
  have t2 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [integral_const_mul, Measure.integral_comp_mul_left g 2, v, t2, show Gamma ((3 / 2 : ℝ) : ℂ) = Gamma (3 / 2) by push_cast; rfl, gam32, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), real_smul]
  have : (√Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  push_cast; field_simp

lemma cM_nu {m : ℝ} {ν : ℂ} (h : ν ^ 2 = ((9 / 4 - m : ℝ) : ℂ)) : (∀ t : ℝ, (cM m t : ℂ) = (cexp (ν * t) + cexp (-(ν * t))) / 2) ∧ |ν.re| ≤ kap m := by
  have sq : ∀ t : ℝ, Complex.cosh (ν * t) = (cexp (ν * t) + cexp (-(ν * t))) / 2 := fun t => rfl
  unfold cM kap
  split_ifs with k
  · have h' : ν ^ 2 = ((√(9 / 4 - m) : ℝ) : ℂ) ^ 2 := by rw [h, ← ofReal_pow, Real.sq_sqrt (by linarith)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with e | e
    · refine ⟨fun t => ?_, ?_⟩
      · rw [← sq, e]; push_cast; rfl
      · rw [e, ofReal_re, abs_of_nonneg (Real.sqrt_nonneg _)]
    · refine ⟨fun t => ?_, ?_⟩
      · rw [← sq, e, neg_mul, Complex.cosh_neg]; push_cast; rfl
      · rw [e, neg_re, abs_neg, ofReal_re, abs_of_nonneg (Real.sqrt_nonneg _)]
  · have h' : ν ^ 2 = ((√(m - 9 / 4) : ℝ) * I : ℂ) ^ 2 := by
      rw [h, mul_pow, ← ofReal_pow, Real.sq_sqrt (by linarith), I_sq]; push_cast; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with e | e
    · refine ⟨fun t => ?_, ?_⟩
      · rw [← sq, e, show ((√(m - 9 / 4) : ℝ) * I : ℂ) * t = ((√(m - 9 / 4) * t : ℝ) : ℂ) * I by push_cast; ring, Complex.cosh_mul_I]; push_cast; rfl
      · rw [e]; simp
    · refine ⟨fun t => ?_, ?_⟩
      · rw [← sq, e, show -((√(m - 9 / 4) : ℝ) * I : ℂ) * t = -(((√(m - 9 / 4) * t : ℝ) : ℂ) * I) by push_cast; ring, Complex.cosh_neg, Complex.cosh_mul_I]; push_cast; rfl
      · rw [e]; simp

/-- The product formula for the sum. -/
lemma chp_sum (s v : ℝ) : (Real.cosh (s - 2 * v) - -Real.cosh s) ^ (-(3 / 2) : ℝ) = 2 ^ (-(3 / 2) : ℝ) * (chp v * chp (s - v)) := by
  have e1 := Real.cosh_add (s - v) v
  have e2 := Real.cosh_sub (s - v) v
  have : Real.cosh (s - 2 * v) - -Real.cosh s = 2 * (Real.cosh v * Real.cosh (s - v)) := by
    rw [show s - 2 * v = s - v - v by ring]; nth_rewrite 2 [show s = s - v + v by ring]
    rw [e1, e2]; ring
  have p1 := Real.cosh_pos v
  have p2 := Real.cosh_pos (s - v)
  rw [this, Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow p1.le p2.le]; rfl

lemma chp_even (v : ℝ) : chp (-v) = chp v := by unfold chp; rw [Real.cosh_neg]

/-- The integral over the rapidity. -/
lemma kR_conv {m : ℝ} (km : kap m < 3 / 2) {ν : ℂ} (h : ν ^ 2 = ((9 / 4 - m : ℝ) : ℂ)) (s : ℝ) :
    (kR m (-Real.cosh s) : ℂ) = ((2 * 2 ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) * ∫ v : ℝ, cexp (ν * (s - 2 * v)) * ((chp v * chp (s - v) : ℝ) : ℂ) := by
  obtain ⟨c, hr⟩ := cM_nu h
  have b1 : -Real.cosh s < 1 := by linarith [Real.cosh_pos s]
  set Q : ℝ → ℝ := fun t => (Real.cosh t - -Real.cosh s) ^ (-(3 / 2) : ℝ) with hQ
  have Qe : ∀ t, Q (-t) = Q t := fun t => by simp only [hQ, Real.cosh_neg]
  have Qc : Continuous Q := (Real.continuous_cosh.sub continuous_const).rpow_const fun t => Or.inl (cosh_sub_pos b1 t).ne'
  have Q0 : ∀ t, 0 ≤ Q t := fun t => Real.rpow_nonneg (cosh_sub_pos b1 t).le _
  have I1 : Integrable fun t : ℝ => cexp (ν * t) * (Q t : ℂ) := by
    refine ((rap_int (kap_nonneg m) km).const_mul 2).mono' (by fun_prop : Continuous fun t : ℝ => cexp (ν * t) * (Q t : ℂ)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have q : Q t ≤ Real.cosh t ^ (-(3 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos (Real.cosh_pos t) (by linarith [Real.cosh_pos s]) (by norm_num)
    have a : Real.exp (ν * t).re ≤ 2 * Real.cosh (kap m * t) := by
      have : (ν * t).re ≤ |kap m * t| := by
        rw [re_mul_ofReal, abs_mul, abs_of_nonneg (kap_nonneg m)]
        exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hr (abs_nonneg t))
      exact (Real.exp_le_exp.2 this).trans (exp_le_cosh _)
    rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (Q0 t), ← mul_assoc]
    exact mul_le_mul a q (Q0 t) (by have := Real.cosh_pos (kap m * t); positivity)
  have e : (kR m (-Real.cosh s) : ℂ) = ∫ t : ℝ, cexp (ν * t) * (Q t : ℂ) := by
    unfold kR
    rw [← integral_complex_ofReal]
    have : ∀ t : ℝ, ((cM m t * (Real.cosh t - -Real.cosh s) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) = (cexp (ν * t) * (Q t : ℂ) + cexp (ν * (-t : ℝ)) * (Q (-t) : ℂ)) / 2 := fun t => by
      rw [Qe, ofReal_mul, c, ofReal_neg, mul_neg]; ring
    simp only [this]
    rw [integral_div, integral_add I1 (by simpa using I1.comp_neg), integral_neg_eq_self (fun t : ℝ => cexp (ν * t) * (Q t : ℂ))]; ring
  have f : ∀ v : ℝ, cexp (ν * (s - 2 * v)) * ((chp v * chp (s - v) : ℝ) : ℂ) = ((2 ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (fun t : ℝ => cexp (ν * t) * (Q t : ℂ)) (s - 2 * v) := fun v => by
    simp only [hQ]
    have k : ((2 ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ((2 ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) = 1 := by rw [← ofReal_mul, ← Real.rpow_add two_pos]; norm_num
    have hs : ((s - 2 * v : ℝ) : ℂ) = s - 2 * v := by push_cast; rfl
    rw [chp_sum, ofReal_mul (2 ^ (-(3 / 2) : ℝ)), hs]
    linear_combination (-(cexp (ν * (s - 2 * v)) * ((chp v * chp (s - v) : ℝ) : ℂ))) * k
  simp only [f]
  rw [integral_const_mul, e]
  have h2 := Measure.integral_comp_mul_left (fun x : ℝ => (fun t : ℝ => cexp (ν * t) * (Q t : ℂ)) (s - x)) 2
  rw [integral_sub_left_eq_self (fun t : ℝ => cexp (ν * t) * (Q t : ℂ))] at h2
  rw [h2, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), real_smul, ← mul_assoc, ← mul_assoc, ← ofReal_mul, ← ofReal_mul, mul_assoc 2, ← Real.rpow_add two_pos]
  norm_num

/-- **The closed formula.** -/
theorem JE_eq {m : ℝ} (km : kap m < 3 / 2) {ν : ℂ} (h : ν ^ 2 = ((9 / 4 - m : ℝ) : ℂ)) (E : ℝ) :
    JE m E = (4 * Real.pi ^ 3 : ℂ)⁻¹ * (Gamma (3 / 4 + ν / 2 + I * E / 2) * Gamma (3 / 4 - ν / 2 - I * E / 2) * (Gamma (3 / 4 + ν / 2 - I * E / 2) * Gamma (3 / 4 - ν / 2 + I * E / 2))) := by
  have hr := (cM_nu h).2
  have rI : (I * (E : ℂ)).re = 0 := by simp
  have ra : |(-(I * E) + ν).re| < 3 / 2 := by rw [add_re, neg_re, rI, neg_zero, zero_add]; linarith
  have rb : |(-(I * E) - ν).re| < 3 / 2 := by rw [sub_re, neg_re, rI, neg_zero, zero_sub, abs_neg]; linarith
  obtain ⟨ia, va⟩ := chp_ft ra
  obtain ⟨ib, vb⟩ := chp_ft rb
  have conv := integral_convolution (ContinuousLinearMap.mul ℝ ℂ) (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) ib ia
  simp only [convolution, ContinuousLinearMap.mul_apply'] at conv
  have e : ∀ s : ℝ, cexp (-(I * E * s)) * GM m s = ((C3 * (2 * 2 ^ (-(3 / 2) : ℝ)) : ℝ) : ℂ) *
      ∫ v : ℝ, cexp ((-(I * E) - ν) * v) * (chp v : ℂ) * (cexp ((-(I * E) + ν) * (s - v : ℝ)) * (chp (s - v) : ℂ)) := fun s => by
    have g : GM m s = ((C3 * kR m (-Real.cosh s) : ℝ) : ℂ) := by
      rw [← FM_kR m (by linarith [Real.cosh_pos s] : -Real.cosh s < 1), GM]; push_cast; rfl
    have w : ∀ v : ℝ, cexp ((-(I * E) - ν) * v) * (chp v : ℂ) * (cexp ((-(I * E) + ν) * (s - v : ℝ)) * (chp (s - v) : ℂ)) = cexp (-(I * E * s)) * (cexp (ν * (s - 2 * v)) * ((chp v * chp (s - v) : ℝ) : ℂ)) := fun v => by
      rw [ofReal_mul, ← mul_assoc (cexp (-(I * E * s))), ← Complex.exp_add, mul_mul_mul_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    simp only [w]
    rw [integral_const_mul, g, ofReal_mul, kR_conv km h, ofReal_mul C3]; ring
  unfold JE
  simp only [e]
  rw [integral_const_mul, conv, va, vb]
  have a1 : (3 / 4 : ℂ) + (-(I * E) - ν) / 2 = 3 / 4 - ν / 2 - I * E / 2 := by ring
  have a2 : (3 / 4 : ℂ) - (-(I * E) - ν) / 2 = 3 / 4 + ν / 2 + I * E / 2 := by ring
  have a3 : (3 / 4 : ℂ) + (-(I * E) + ν) / 2 = 3 / 4 + ν / 2 - I * E / 2 := by ring
  have a4 : (3 / 4 : ℂ) - (-(I * E) + ν) / 2 = 3 / 4 - ν / 2 + I * E / 2 := by ring
  rw [a1, a2, a3, a4]
  have t2 : (2 : ℝ) ^ (-(3 / 2) : ℝ) = (2 * √2)⁻¹ := by
    rw [Real.rpow_neg two_pos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have k : C3 * (2 * 2 ^ (-(3 / 2) : ℝ)) * (√2 * (2 / √Real.pi)) * (√2 * (2 / √Real.pi)) = (4 * Real.pi ^ 3)⁻¹ := by
    have p0 := Real.sqrt_pos.2 Real.pi_pos
    have p2 : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have s0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
    have pi0 := Real.pi_pos
    rw [t2, C3]
    have : (4 * Real.pi ^ 3 : ℝ) = 4 * Real.pi ^ 2 * √Real.pi ^ 2 := by rw [p2]; ring
    rw [this]; field_simp; norm_num
  have k' := congrArg (fun x : ℝ => (x : ℂ)) k
  simp only [ofReal_mul, ofReal_inv, ofReal_pow] at k'
  push_cast at k' ⊢
  rw [← k']; ring

/-- **The rate is strictly positive.** -/
theorem JE_pos {m : ℝ} (km : kap m < 3 / 2) (E : ℝ) : ∃ x : ℝ, 0 < x ∧ JE m E = x := by
  obtain ⟨x, x0, hx⟩ := JE_nonneg km E
  refine ⟨x, lt_of_le_of_ne x0 fun k => ?_, hx⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℂ, ν ^ 2 = ((9 / 4 - m : ℝ) : ℂ) := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have hr := abs_le.1 (cM_nu hν).2
  rw [JE_eq km hν, ← k, ofReal_zero] at hx
  have n2 : ∀ w : ℂ, (w / 2).re = w.re / 2 := fun w => by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_re]
  have n3 : (3 / 4 : ℂ).re = 3 / 4 := by rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  have rI : (I * (E : ℂ)).re = 0 := by simp
  have g : ∀ z : ℂ, 0 < z.re → Gamma z ≠ 0 := fun z hz => Gamma_ne_zero_of_re_pos hz
  have pi0 : (4 * Real.pi ^ 3 : ℂ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (ofReal_ne_zero.2 Real.pi_pos.ne')))
  refine mul_ne_zero pi0 (mul_ne_zero (mul_ne_zero (g _ ?_) (g _ ?_)) (mul_ne_zero (g _ ?_) (g _ ?_))) hx <;>
  · simp only [add_re, sub_re, n2, n3, rI]; linarith [hr.1, hr.2]

end RealTime.DsM.Th
