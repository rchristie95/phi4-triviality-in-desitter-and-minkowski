module

public import DSTriviality.Transport2

/-!
# Cumulants of real observables, and the generating function in a large source

`cu_real`: for real `k` the cumulants `cu` are the derivatives at zero of `t ↦ log ⟨exp(t ∑ k_x φ_x)⟩`.
`start_bound`: in a source `≥ h₀ + L` the logarithm of the generating function of `φ(f)`, `0 ≤ f ≤ R`, is its mean plus half its variance, up to `6 R³ V / L`.
-/

@[expose] public section

open MeasureTheory Filter Topology Real

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Derivatives of a function that is real on the real axis. -/
lemma iter_real (n : ℕ) : ∀ {g : ℂ → ℂ} {q : ℝ → ℝ}, AnalyticAt ℂ g 0 → (∀ᶠ t : ℝ in 𝓝 0, g t = q t) → iteratedDeriv n g 0 = ((iteratedDeriv n q 0 : ℝ) : ℂ) := by
  induction n with
  | zero => intro g q _ e; simpa using e.self_of_nhds
  | succ n ih =>
    intro g q hg e
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    refine ih hg.deriv ?_
    have c : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_ofReal.tendsto 0
    filter_upwards [e.eventually_nhds, c.eventually hg.eventually_analyticAt] with t h1 h2
    have d := h2.differentiableAt.hasDerivAt
    have r : HasDerivAt q (deriv g t).re t := by
      refine d.real_of_complex.congr_of_eventuallyEq ?_
      filter_upwards [h1] with s hs
      rw [hs, Complex.ofReal_re]
    have a : HasDerivAt (fun s : ℝ => (q s : ℂ)) (deriv g t) t := by
      refine d.comp_ofReal.congr_of_eventuallyEq ?_
      filter_upwards [h1] with s hs using hs.symm
    rw [r.deriv]
    exact a.unique r.ofReal_comp

variable {ρ : Measure ℝ} (hρ : Law ρ)
include hρ

/-- **Cumulants of real observables.** -/
theorem cu_real (N : Matrix ι ι ℝ) (H k : ι → ℝ) {n : ℕ} (hn : 1 ≤ n) : cu (st ρ N H) (fun x => (k x : ℂ)) n = ((iteratedDeriv n (fun t : ℝ => lg (st ρ N H) (t • k)) 0 : ℝ) : ℂ) := by
  have := st_prob hρ N H
  have g := st_one hρ N H
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold cu
  rw [Nat.add_sub_cancel, iteratedDeriv_succ']
  set F : ℂ → ℂ := fun z => Zc (st ρ N H) (z • fun x => (k x : ℂ)) with hF
  have Fd : Differentiable ℂ F := by
    have := Zc_diff g 0 fun x => (k x : ℂ); simpa only [zero_add] using this
  have Fr : ∀ t : ℝ, F t = ((∫ φ, exp (lin (t • k) φ) ∂st ρ N H : ℝ) : ℂ) := fun t => by
    rw [← Zc_real g]
    simp only [hF]; congr 1
    ext x; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; rfl
  have F0 : F 0 = 1 := by simp only [hF, zero_smul]; unfold Zc cl; simp
  have an : ∀ z, AnalyticAt ℂ F z := fun z => Fd.analyticAt z
  refine iter_real m ?_ (Eventually.of_forall fun t => ?_)
  · exact (an 0).deriv.div (an 0) (by rw [F0]; exact one_ne_zero)
  · have L := logZ_deriv hρ N H k t
    have z : 0 < ∫ φ, exp (lin (t • k) φ) ∂st ρ N H := integral_exp_pos (by
      refine (st_one hρ N H (∑ i, |(t • k) i|)).mono' (lin_meas _).exp.aestronglyMeasurable (ae_of_all _ fun φ => ?_)
      rw [Real.norm_eq_abs, abs_exp]; exact exp_le_exp.2 ((le_abs_self _).trans (lin_one _ φ)))
    have d := (Fd t).hasDerivAt
    have r : HasDerivAt (fun s : ℝ => ∫ φ, exp (lin (s • k) φ) ∂st ρ N H) (deriv F t).re t := by
      have := d.real_of_complex
      simpa only [Fr, Complex.ofReal_re] using this
    have a : HasDerivAt (fun s : ℝ => ((∫ φ, exp (lin (s • k) φ) ∂st ρ N H : ℝ) : ℂ)) (deriv F t) t := by
      have := d.comp_ofReal
      simpa only [Fr] using this
    have e := a.unique r.ofReal_comp
    have : deriv (fun t : ℝ => lg (st ρ N H) (t • k)) t = (deriv F t).re / ∫ φ, exp (lin (t • k) φ) ∂st ρ N H := (r.log z.ne').deriv
    rw [this, logDeriv_apply, Fr, e]
    push_cast; rfl

/-- The third derivative. -/
noncomputable def t3 (ν : Measure (ι → ℝ)) (k : ι → ℝ) : ℝ := ∑ x, ∑ y, k x * k y * ∑ z, k z * k3 ν x y z

lemma vr_deriv (N : Matrix ι ι ℝ) (H k : ι → ℝ) (s : ℝ) : HasDerivAt (fun s : ℝ => vr (st ρ N (H + s • k)) k) (t3 (st ρ N (H + s • k)) k) s := by
  unfold vr t3
  exact HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => (cv_deriv hρ N H k x y s).const_mul _

lemma cu_three (N : Matrix ι ι ℝ) (H k : ι → ℝ) : cu (st ρ N H) (fun x => (k x : ℂ)) 3 = ((t3 (st ρ N H) k : ℝ) : ℂ) := by
  rw [cu_real hρ N H k (by norm_num)]
  congr 1
  have d1 : deriv (fun t : ℝ => lg (st ρ N H) (t • k)) = fun s => ∫ φ, lin k φ ∂st ρ N (H + s • k) := funext fun s => (logZ_deriv hρ N H k s).deriv
  have d2 : deriv (fun s : ℝ => ∫ φ, lin k φ ∂st ρ N (H + s • k)) = fun s => vr (st ρ N (H + s • k)) k := funext fun s => (mean_deriv hρ N H k s).deriv
  have d3 : deriv (fun s : ℝ => vr (st ρ N (H + s • k)) k) = fun s => t3 (st ρ N (H + s • k)) k := funext fun s => (vr_deriv hρ N H k s).deriv
  rw [iteratedDeriv_succ', d1, iteratedDeriv_succ', d2, iteratedDeriv_one, d3]
  simp

/-- Taylor's formula with a lower bound on the variance. -/
lemma logZ_ge (N : Matrix ι ι ℝ) (H k : ι → ℝ) {C : ℝ} (hC : ∀ s ∈ Set.Icc (0:ℝ) 1, C ≤ vr (st ρ N (H + s • k)) k) :
    ∫ φ, lin k φ ∂st ρ N H + C / 2 ≤ lg (st ρ N H) k := by
  have := st_prob hρ N H
  set m0 := ∫ φ, lin k φ ∂st ρ N H
  have q : H + (0:ℝ) • k = H := by simp
  have A1 : MonotoneOn (fun s : ℝ => ∫ φ, lin k φ ∂st ρ N (H + s • k) - C * s) (Set.Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (fun s _ => ((mean_deriv hρ N H k s).sub ((hasDerivAt_id s).const_mul C)).continuousAt.continuousWithinAt)
      (fun s _ => ((mean_deriv hρ N H k s).sub ((hasDerivAt_id s).const_mul C)).hasDerivWithinAt) fun s hs => by
        rw [interior_Icc] at hs
        have := hC s ⟨hs.1.le, hs.2.le⟩
        linarith
  have m1 : ∀ s ∈ Set.Icc (0:ℝ) 1, m0 + C * s ≤ ∫ φ, lin k φ ∂st ρ N (H + s • k) := fun s hs => by
    have := A1 (Set.left_mem_Icc.2 zero_le_one) hs hs.1
    simp only [q, mul_zero, sub_zero] at this; linarith
  have d : ∀ s : ℝ, HasDerivAt (fun s : ℝ => lg (st ρ N H) (s • k) - (m0 * s + C / 2 * s ^ 2)) (∫ φ, lin k φ ∂st ρ N (H + s • k) - (m0 + C * s)) s := fun s => by
    refine ((logZ_deriv hρ N H k s).sub (((hasDerivAt_id s).const_mul m0).add ((hasDerivAt_pow 2 s).const_mul (C / 2)))).congr_deriv ?_
    push_cast; ring
  have A2 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 1) (fun s _ => (d s).continuousAt.continuousWithinAt) (fun s _ => (d s).hasDerivWithinAt) fun s hs => by
    rw [interior_Icc] at hs
    have := m1 s ⟨hs.1.le, hs.2.le⟩
    linarith
  have := A2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have l0 : lg (st ρ N H) 0 = 0 := by unfold lg lin; simp
  simp only [zero_smul, one_smul, l0] at this
  norm_num at this
  linarith

/-- **The generating function in a large source.** -/
theorem start_bound (ly : LY.{u} ρ) (h4 : Four ρ) {N : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ N x y) {w J : ι → ℝ} (w0 : ∀ x, 0 < w x) {h L V R : ℝ} (hh : 0 ≤ h) (L0 : 0 < L) (R0 : 0 < R)
    (hJ : ∀ x, h + L ≤ J x) (hV : vr (st ρ N (h • w)) w ≤ V) {f : ι → ℝ} (f0 : ∀ x, 0 ≤ f x) (fR : ∀ x, f x ≤ R) :
    |lg (st ρ N fun x => w x * J x) (fun x => w x * f x) - (∑ x, w x * f x * mn (st ρ N fun x => w x * J x) x + 1 / 2 * vr (st ρ N fun x => w x * J x) fun x => w x * f x)| ≤ 6 * R ^ 3 * V / L := by
  have w0' := fun x => (w0 x).le
  set H : ι → ℝ := fun x => w x * J x with hH
  set k : ι → ℝ := fun x => w x * f x with hk
  have k0 : ∀ x, 0 ≤ k x := fun x => mul_nonneg (w0' x) (f0 x)
  have J0 : ∀ x, 0 ≤ J x := fun x => by linarith [hJ x]
  have H0 : ∀ x, 0 ≤ H x := fun x => mul_nonneg (w0' x) (J0 x)
  set C := 12 * R ^ 3 * V / L with hC
  -- the third derivative
  have T : ∀ s : ℝ, 0 ≤ s → |t3 (st ρ N (H + s • k)) k| ≤ C := fun s s0 => by
    have a := theoremA hρ ly h4 h0 w0 (J := fun x => J x + s * f x) (h := h + L) (r := L / 2) (fun x => by linarith [hJ x, mul_nonneg s0 (f0 x)]) (by positivity) (by linarith)
      (f := fun x => ((f x / R : ℝ) : ℂ)) (fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (f0 x) R0.le), div_le_one R0]; exact fR x) (n := 3) (by norm_num)
    have e1 : (fun x => w x * (J x + s * f x)) = H + s • k := by ext x; simp only [hH, hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : (fun x => (w x : ℂ) * ((f x / R : ℝ) : ℂ)) = fun x => ((k x / R : ℝ) : ℂ) := by ext x; simp only [hk]; push_cast; ring
    rw [e1, e2, cu_three hρ, Complex.norm_real, Real.norm_eq_abs] at a
    have e3 : t3 (st ρ N (H + s • k)) k = R ^ 3 * t3 (st ρ N (H + s • k)) fun x => k x / R := by
      unfold t3
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      field_simp
    have b : vr (st ρ N fun x => w x * (J x + s * f x - L / 2)) (fun x => w x * ‖((f x / R : ℝ) : ℂ)‖) ≤ V := by
      refine le_trans (vr_mono hρ h4 h0 (fun x => ?_) (fun x => ?_) (fun x => mul_nonneg (w0' x) (norm_nonneg _)) fun x => ?_) hV
      · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hh (w0' x)
      · simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [hJ x, mul_nonneg s0 (f0 x)]) (w0' x)
      · refine mul_le_of_le_one_right (w0' x) ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (f0 x) R0.le), div_le_one R0]; exact fR x
    rw [e3, abs_mul, abs_of_pos (by positivity : 0 < R ^ 3)]
    calc _ ≤ R ^ 3 * ((Nat.factorial 3 : ℝ) * (V / (L / 2) ^ (3 - 2))) := by
          refine mul_le_mul_of_nonneg_left (a.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b (by positivity)) (by positivity)
      _ = C := by rw [hC]; simp only [Nat.factorial]; push_cast; norm_num; field_simp; ring
  -- the variance along the segment
  have q : H + (0:ℝ) • k = H := by simp
  have up : ∀ s ∈ Set.Icc (0:ℝ) 1, vr (st ρ N (H + s • k)) k ≤ vr (st ρ N H) k := fun s hs =>
    vr_mono hρ h4 h0 H0 (fun x => by have := mul_nonneg hs.1 (k0 x); simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith) k0 fun _ => le_rfl
  have lo : ∀ s ∈ Set.Icc (0:ℝ) 1, vr (st ρ N H) k - C ≤ vr (st ρ N (H + s • k)) k := fun s hs => by
    have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ => vr (st ρ N (H + s • k)) k) (f' := fun s => t3 (st ρ N (H + s • k)) k) (C := C) (fun s _ => (vr_deriv hρ N H k s).hasDerivWithinAt)
      (fun s (hs : s ∈ Set.Icc (0:ℝ) 1) => T s hs.1) (Set.left_mem_Icc.2 zero_le_one) hs
    simp only [q, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] at this
    have C0 : 0 ≤ C := (abs_nonneg _).trans (T 0 le_rfl)
    have h1 := (abs_le.1 this).1
    have h2 := mul_le_mul_of_nonneg_left hs.2 C0
    linarith
  have a := logZ_le hρ N H k up
  have b := logZ_ge hρ N H k lo
  rw [ev_lin hρ] at a b
  have C0 : 0 ≤ C := (abs_nonneg _).trans (T 0 le_rfl)
  have e : 6 * R ^ 3 * V / L = C / 2 := by rw [hC]; ring
  rw [e, abs_le]
  constructor
  · linarith
  · have : lg (st ρ N H) k ≤ _ := a
    linarith

end DSTriviality.Src
