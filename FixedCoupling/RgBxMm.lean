import FixedCoupling.BridgeSphereLaw

/-!
# The method of moments, first part: convergence of the characteristic functions

`bx_tay` : `|cos x - T_N(x)| ≤ |x|^N/N!`, the same for `sin`.
`bx_Cv` : a function of which the means converge.  It is closed under sums; if the mixed moments converge, all polynomials belong to it (`bx_Cv_poly`), and with exponential moments
of the limit also `cos` and `sin` of linear functions (`bx_Cv_trig`).
-/

open MeasureTheory Filter Topology

namespace Rg

/-! ### Taylor polynomials of `cos` and `sin` -/

lemma bx_tay_pos (N : ℕ) : ∀ c : ℂ, c.re = 0 → ‖c‖ = 1 → ∀ x : ℝ, 0 ≤ x → ‖Complex.exp (c * x) - ∑ j ∈ Finset.range N, (c * x) ^ j / (j.factorial : ℂ)‖ ≤ x ^ N / N.factorial := by
  induction N with
  | zero =>
    intro c c0 _ x _
    simp [Complex.norm_exp, c0]
  | succ N ih =>
    intro c c0 c1 x x0
    have dl : ∀ y : ℝ, HasDerivAt (fun y : ℝ => c * (y : ℂ)) c y := fun y => by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c
    have d : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (c * y) - ∑ j ∈ Finset.range (N + 1), (c * y) ^ j / (j.factorial : ℂ))
        (c * (Complex.exp (c * y) - ∑ j ∈ Finset.range N, (c * y) ^ j / (j.factorial : ℂ))) y := fun y => by
      have s : HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (N + 1), (c * y) ^ j / (j.factorial : ℂ)) (∑ j ∈ Finset.range (N + 1), (j * (c * y) ^ (j - 1) * c) / (j.factorial : ℂ)) y :=
        HasDerivAt.fun_sum fun j _ => ((dl y).fun_pow j).div_const _
      refine ((dl y).cexp.sub s).congr_deriv ?_
      rw [Finset.sum_range_succ', mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
        have h2 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast j.succ_ne_zero
        rw [Nat.factorial_succ]; push_cast
        field_simp
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x) (B := fun y => y ^ (N + 1) / (N + 1).factorial) (B' := fun y => y ^ N / N.factorial)
      (fun y _ => (d y).continuousAt.continuousWithinAt) (fun y _ => (d y).hasDerivWithinAt) ?_ (fun y => ?_) (fun y hy => ?_) ⟨x0, le_rfl⟩
    · rw [Finset.sum_range_succ']; simp
    · refine ((hasDerivAt_pow (N + 1) y).div_const _).congr_deriv ?_
      have h1 : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
      have h2 : ((N : ℝ) + 1) ≠ 0 := by exact_mod_cast N.succ_ne_zero
      rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast
      field_simp
    · rw [norm_mul, c1, one_mul]; exact ih c c0 c1 y hy.1

/-- Taylor's formula for `cos` and `sin`. -/
lemma bx_tay (N : ℕ) (x : ℝ) : |Real.cos x - ∑ j ∈ Finset.range N, (Complex.I ^ j / (j.factorial : ℂ)).re * x ^ j| ≤ |x| ^ N / N.factorial ∧
    |Real.sin x - ∑ j ∈ Finset.range N, (Complex.I ^ j / (j.factorial : ℂ)).im * x ^ j| ≤ |x| ^ N / N.factorial := by
  have h : ‖Complex.exp (Complex.I * x) - ∑ j ∈ Finset.range N, (Complex.I * x) ^ j / (j.factorial : ℂ)‖ ≤ |x| ^ N / N.factorial := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; exact bx_tay_pos N _ (by simp) (by simp) x h
    · rw [abs_of_nonpos h]
      have := bx_tay_pos N (-Complex.I) (by simp) (by simp) (-x) (by linarith)
      simpa using this
  have e : ∀ j, (Complex.I * x) ^ j / (j.factorial : ℂ) = Complex.I ^ j / (j.factorial : ℂ) * ((x ^ j : ℝ) : ℂ) := fun j => by push_cast; rw [mul_pow]; ring
  have r : (Complex.exp (Complex.I * x) - ∑ j ∈ Finset.range N, (Complex.I * x) ^ j / (j.factorial : ℂ)).re = Real.cos x - ∑ j ∈ Finset.range N, (Complex.I ^ j / (j.factorial : ℂ)).re * x ^ j := by
    simp only [e]
    rw [Complex.sub_re, Complex.re_sum, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    congr 1; exact Finset.sum_congr rfl fun j _ => Complex.re_mul_ofReal _ _
  have i : (Complex.exp (Complex.I * x) - ∑ j ∈ Finset.range N, (Complex.I * x) ^ j / (j.factorial : ℂ)).im = Real.sin x - ∑ j ∈ Finset.range N, (Complex.I ^ j / (j.factorial : ℂ)).im * x ^ j := by
    simp only [e]
    rw [Complex.sub_im, Complex.im_sum, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    congr 1; exact Finset.sum_congr rfl fun j _ => Complex.im_mul_ofReal _ _
  rw [← r, ← i]
  exact ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩

/-! ### Convergence of means -/

section
variable {X : Type*} [MeasurableSpace X] {μ : ℕ → Measure X} {ν : Measure X}

/-- `F` is integrable for all the laws, and the means converge. -/
structure bx_Cv (μ : ℕ → Measure X) (ν : Measure X) (F : X → ℝ) : Prop where
  i : ∀ n, Integrable F (μ n)
  j : Integrable F ν
  l : Tendsto (fun n => ∫ x, F x ∂μ n) atTop (𝓝 (∫ x, F x ∂ν))

lemma bx_Cv.add {F G : X → ℝ} (hF : bx_Cv μ ν F) (hG : bx_Cv μ ν G) : bx_Cv μ ν fun x => F x + G x := by
  refine ⟨fun n => (hF.i n).add (hG.i n), hF.j.add hG.j, ?_⟩
  have := hF.l.add hG.l
  rw [← integral_add hF.j hG.j] at this
  exact this.congr fun n => (integral_add (hF.i n) (hG.i n)).symm

lemma bx_Cv.smul {F : X → ℝ} (hF : bx_Cv μ ν F) (c : ℝ) : bx_Cv μ ν fun x => c * F x := by
  refine ⟨fun n => (hF.i n).const_mul c, hF.j.const_mul c, ?_⟩
  have := hF.l.const_mul c
  rw [← integral_const_mul] at this
  exact this.congr fun n => (integral_const_mul _ _).symm

lemma bx_Cv.zero : bx_Cv μ ν fun _ => (0 : ℝ) := ⟨fun _ => integrable_zero _ _ _, integrable_zero _ _ _, by simp⟩

lemma bx_Cv.sum {α : Type*} (s : Finset α) {F : α → X → ℝ} (h : ∀ a, bx_Cv μ ν (F a)) : bx_Cv μ ν fun x => ∑ a ∈ s, F a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bx_Cv.zero
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

/-- A function that can be approximated by such functions, with errors that are small in the mean. -/
lemma bx_Cv_approx {F : X → ℝ} (hi : ∀ n, Integrable F (μ n)) (hj : Integrable F ν)
    (h : ∀ ε : ℝ, 0 < ε → ∃ G R : X → ℝ, bx_Cv μ ν G ∧ bx_Cv μ ν R ∧ (∀ x, |F x - G x| ≤ R x) ∧ ∫ x, R x ∂ν < ε) : bx_Cv μ ν F := by
  refine ⟨hi, hj, Metric.tendsto_atTop'.2 fun ε e0 => ?_⟩
  obtain ⟨G, R, hG, hR, b, s⟩ := h (ε / 4) (by positivity)
  have a1 := (Metric.tendsto_nhds.1 hG.l) (ε / 4) (by positivity)
  have a2 := hR.l.eventually (gt_mem_nhds s)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (a1.and a2)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn.le
  have d : ∀ m : Measure X, Integrable F m → Integrable G m → Integrable R m → |∫ x, F x ∂m - ∫ x, G x ∂m| ≤ ∫ x, R x ∂m := fun m iF iG iR => by
    rw [← integral_sub iF iG]
    exact (abs_integral_le_integral_abs).trans (integral_mono (iF.sub iG).abs iR b)
  have d1 := d _ (hi n) (hG.i n) (hR.i n)
  have d2 := d _ hj hG.j hR.j
  rw [Real.dist_eq] at h1 ⊢
  rw [abs_le] at d1 d2
  rw [abs_lt] at h1 ⊢
  constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, h1.1, h1.2]

/-- `cos L` and `sin L`, if all powers of `L` converge and `L` has an exponential moment in the limit. -/
lemma bx_Cv_trig [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν] {L : X → ℝ} (mL : Measurable L) (h : ∀ k : ℕ, bx_Cv μ ν fun x => L x ^ k)
    (hE : Integrable (fun x => Real.exp (2 * |L x|)) ν) : (bx_Cv μ ν fun x => Real.cos (L x)) ∧ bx_Cv μ ν fun x => Real.sin (L x) := by
  set E := ∫ x, Real.exp (2 * |L x|) ∂ν with hE'
  have small : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∫ x, 1 / ((2 * N).factorial : ℝ) * L x ^ (2 * N) ∂ν < ε := fun ε e0 => by
    have t : Tendsto (fun N : ℕ => (1 / 4 : ℝ) ^ N * E) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_const E
      rwa [zero_mul] at this
    obtain ⟨N, hN⟩ := (t.eventually (gt_mem_nhds e0)).exists
    refine ⟨N, lt_of_le_of_lt ?_ hN⟩
    rw [hE', ← integral_const_mul]
    refine integral_mono (((h (2 * N)).smul _).j) (hE.const_mul _) fun x => ?_
    have := Real.pow_div_factorial_le_exp (2 * |L x|) (by positivity) (2 * N)
    have e : (2 * |L x|) ^ (2 * N) = 4 ^ N * L x ^ (2 * N) := by rw [mul_pow, pow_mul 2, pow_mul |L x|, sq_abs, ← pow_mul (L x)]; norm_num
    rw [e] at this
    have p : (0 : ℝ) < 4 ^ N := by positivity
    dsimp only
    calc _ = (1 / 4 : ℝ) ^ N * (4 ^ N * L x ^ (2 * N) / (2 * N).factorial) := by rw [one_div_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have key : ∀ (f : ℝ → ℝ) (c : ℕ → ℝ), Measurable f → (∀ x, |f x| ≤ 1) → (∀ N x, |f x - ∑ j ∈ Finset.range N, c j * x ^ j| ≤ |x| ^ N / N.factorial) → bx_Cv μ ν fun x => f (L x) := fun f c mf bf hf => by
    have ii : ∀ m : Measure X, IsProbabilityMeasure m → Integrable (fun x => f (L x)) m := fun m _ =>
      Integrable.of_bound (C := 1) (mf.comp mL).aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact bf _)
    refine bx_Cv_approx (fun n => ii _ inferInstance) (ii _ inferInstance) fun ε e0 => ?_
    obtain ⟨N, hN⟩ := small ε e0
    refine ⟨fun x => ∑ j ∈ Finset.range (2 * N), c j * L x ^ j, fun x => 1 / ((2 * N).factorial : ℝ) * L x ^ (2 * N), bx_Cv.sum _ fun j => (h j).smul _, (h _).smul _, fun x => ?_, hN⟩
    refine (hf (2 * N) (L x)).trans (le_of_eq ?_)
    rw [pow_mul, sq_abs, ← pow_mul]; ring
  exact ⟨key _ _ Real.measurable_cos Real.abs_cos_le_one fun N x => (bx_tay N x).1, key _ _ Real.measurable_sin Real.abs_sin_le_one fun N x => (bx_tay N x).2⟩

end
end Rg
