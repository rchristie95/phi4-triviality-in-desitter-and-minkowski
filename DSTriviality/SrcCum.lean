module

public import DSTriviality.LyLaw

/-!
# Cumulants in a source (Theorem A of `notes/broken_phase_notes.md`)

`cu μ k n` is the `n`-th cumulant of the complex observable `∑ k_x φ_x`: the `n`-th derivative at zero of `log ∫ exp(z ∑ k_x φ_x) dμ`, written without a choice of the logarithm.
`theoremA`: in a source `J ≥ h > 0` the cumulants of order `n ≥ 3` of `φ(f)`, `|f| ≤ 1`, are at most `n! V_r r^{2-n}`, for `0 < r < h`.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour
open LeeYang (one one_nonneg)

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The `n`-th cumulant (`n ≥ 1`) of `∑ k_x φ_x`. -/
noncomputable def cu (μ : Measure (ι → ℝ)) (k : ι → ℂ) (n : ℕ) : ℂ := iteratedDeriv (n - 1) (logDeriv fun z : ℂ => Zc μ (z • k)) 0

/-- The variance of `∑ k_x φ_x`. -/
noncomputable def vr (μ : Measure (ι → ℝ)) (k : ι → ℝ) : ℝ := ∑ x, ∑ y, k x * k y * cv μ x y

variable {ρ : Measure ℝ} (hρ : Law ρ)
include hρ

lemma Zc_shift (K : Matrix ι ι ℝ) (H : ι → ℝ) (k : ι → ℂ) : Zc (st ρ K H) k = Zc (st ρ K 0) ((fun x => (H x : ℂ)) + k) / Zc (st ρ K 0) fun x => (H x : ℂ) := by
  have t := st_tilt hρ K 0 H
  rw [zero_add] at t
  rw [Zc_real (st_one hρ K 0)]
  unfold Zc
  rw [← t, integral_tilted, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [cl_add, cl_real, Complex.exp_add, Complex.real_smul]
  push_cast; ring

/-- No zeros as long as the total source has positive real part. -/
lemma nz_src (ly : LY.{u} ρ) {K : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ K x y) {H : ι → ℝ} (Hp : ∀ x, 0 < H x) {k : ι → ℂ} (hk : ∀ x, 0 < H x + (k x).re) : Zc (st ρ K H) k ≠ 0 := by
  rw [Zc_shift hρ]
  refine div_ne_zero (ly ι K h0 _ fun x => ?_) (ly ι K h0 _ fun x => ?_)
  · simpa using hk x
  · simpa using Hp x

lemma vr_eq (K : Matrix ι ι ℝ) (H k : ι → ℝ) : ∫ φ, lin k φ * lin k φ ∂st ρ K H - (∫ φ, lin k φ ∂st ρ K H) * ∫ φ, lin k φ ∂st ρ K H = vr (st ρ K H) k := by
  have a : ∀ f : (ι → ℝ) → ℝ, Tm nsq f → ∫ φ, f φ * lin k φ ∂st ρ K H = ∑ z, k z * ∫ φ, f φ * φ z ∂st ρ K H := fun f hf => int_lin hρ K H k hf
  have b : ∫ φ, lin k φ ∂st ρ K H = ∑ z, k z * ∫ φ, φ z ∂st ρ K H := by simpa using a (fun _ => 1) (Tm.const 1)
  have c : ∀ z, ∫ φ, lin k φ * φ z ∂st ρ K H = ∑ y, k y * ∫ φ, φ z * φ y ∂st ρ K H := fun z => by
    rw [← a _ (tm_coord z)]; exact integral_congr_ae (ae_of_all _ fun φ => mul_comm _ _)
  rw [a _ (tm_lin k), b]
  simp only [c]
  unfold vr cv
  rw [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The logarithm of the generating function. -/
lemma logZ_deriv (K : Matrix ι ι ℝ) (H k : ι → ℝ) (s : ℝ) : HasDerivAt (fun s : ℝ => Real.log (∫ φ, Real.exp (lin (s • k) φ) ∂st ρ K H)) (∫ φ, lin k φ ∂st ρ K (H + s • k)) s := by
  have b := num_deriv hρ K H k (Tm.const 1) s
  simp only [one_mul] at b
  have z := zz_pos hρ K (H + s • k)
  have z0 := zz_pos hρ K H
  have e : ∀ s : ℝ, Real.log (∫ φ, Real.exp (lin (s • k) φ) ∂st ρ K H) = Real.log (∫ φ, Real.exp (PhiFour.pair K φ + lin (H + s • k) φ) ∂free ι ρ) - Real.log (∫ φ, Real.exp (PhiFour.pair K φ + lin H φ) ∂free ι ρ) := fun s => by
    rw [st_val, Real.log_div ?_ z0.ne']
    · congr 2
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      dsimp only; rw [← Real.exp_add, lin_add]; congr 1; ring
    · have : ∀ φ, Real.exp (lin (s • k) φ) * Real.exp (PhiFour.pair K φ + lin H φ) = Real.exp (PhiFour.pair K φ + lin (H + s • k) φ) := fun φ => by
        rw [← Real.exp_add, lin_add]; congr 1; ring
      simp only [this]
      exact (zz_pos hρ K (H + s • k)).ne'
  simp only [e]
  refine ((b.log z.ne').sub_const _).congr_deriv ?_
  rw [st_val]

lemma mean_deriv (K : Matrix ι ι ℝ) (H k : ι → ℝ) (s : ℝ) : HasDerivAt (fun s : ℝ => ∫ φ, lin k φ ∂st ρ K (H + s • k)) (vr (st ρ K (H + s • k)) k) s := by
  have := st_deriv hρ K H k (tm_lin k) s
  rwa [vr_eq hρ] at this

/-- Taylor's formula with an upper bound on the variance. -/
lemma logZ_le (K : Matrix ι ι ℝ) (H k : ι → ℝ) {C : ℝ} (hC : ∀ s ∈ Set.Icc (0:ℝ) 1, vr (st ρ K (H + s • k)) k ≤ C) :
    Real.log (∫ φ, Real.exp (lin k φ) ∂st ρ K H) ≤ ∫ φ, lin k φ ∂st ρ K H + C / 2 := by
  have := st_prob hρ K H
  set m0 := ∫ φ, lin k φ ∂st ρ K H
  have q : H + (0:ℝ) • k = H := by simp
  have A1 : AntitoneOn (fun s : ℝ => ∫ φ, lin k φ ∂st ρ K (H + s • k) - C * s) (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) (fun s _ => ((mean_deriv hρ K H k s).sub ((hasDerivAt_id s).const_mul C)).continuousAt.continuousWithinAt)
      (fun s _ => ((mean_deriv hρ K H k s).sub ((hasDerivAt_id s).const_mul C)).hasDerivWithinAt) fun s hs => by
        rw [interior_Icc] at hs
        have := hC s ⟨hs.1.le, hs.2.le⟩
        linarith
  have m1 : ∀ s ∈ Set.Icc (0:ℝ) 1, ∫ φ, lin k φ ∂st ρ K (H + s • k) ≤ m0 + C * s := fun s hs => by
    have := A1 (Set.left_mem_Icc.2 zero_le_one) hs hs.1
    simp only [q, mul_zero, sub_zero] at this; linarith
  have d : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.log (∫ φ, Real.exp (lin (s • k) φ) ∂st ρ K H) - (m0 * s + C / 2 * s ^ 2)) (∫ φ, lin k φ ∂st ρ K (H + s • k) - (m0 + C * s)) s := fun s => by
    refine ((logZ_deriv hρ K H k s).sub (((hasDerivAt_id s).const_mul m0).add ((hasDerivAt_pow 2 s).const_mul (C / 2)))).congr_deriv ?_
    push_cast; ring
  have A2 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) 1) (fun s _ => (d s).continuousAt.continuousWithinAt) (fun s _ => (d s).hasDerivWithinAt) fun s hs => by
    rw [interior_Icc] at hs
    have := m1 s ⟨hs.1.le, hs.2.le⟩
    linarith
  have := A2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have l0 : ∀ φ : ι → ℝ, lin 0 φ = 0 := fun φ => by unfold lin; simp
  simp only [zero_smul, one_smul, l0, Real.exp_zero, integral_const, probReal_univ, Real.log_one, smul_eq_mul, mul_one] at this
  norm_num at this
  linarith

/-- **Theorem A.** -/
theorem theoremA (ly : LY.{u} ρ) (h4 : Four ρ) {K : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ K x y) {w J : ι → ℝ} (w0 : ∀ x, 0 < w x) {h r : ℝ} (hJ : ∀ x, h ≤ J x) (r0 : 0 < r) (rh : r < h)
    {f : ι → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    ‖cu (st ρ K fun x => w x * J x) (fun x => w x * f x) n‖ ≤ n.factorial * (vr (st ρ K fun x => w x * (J x - r)) (fun x => w x * ‖f x‖) / r ^ (n - 2)) := by
  set H : ι → ℝ := fun x => w x * J x with hH
  set k : ι → ℂ := fun x => w x * f x with hk
  set V := vr (st ρ K fun x => w x * (J x - r)) (fun x => w x * ‖f x‖) with hV
  have := st_prob hρ K H
  have g := st_one hρ K H
  set F : ℂ → ℂ := fun z => Zc (st ρ K H) (z • k) with hF
  have Fd : ∀ z, HasDerivAt F (∫ φ, cl k φ * Complex.exp (cl (z • k) φ) ∂st ρ K H) z := fun z => by
    have := Zc_deriv g 0 k z; simpa only [zero_add] using this
  have F0 : F 0 = 1 := by
    simp only [hF, zero_smul]
    unfold Zc cl; simp
  -- the shifted real source
  have zk : ∀ z ∈ ball (0:ℂ) r, ∀ x, |((z • k) x).re| ≤ r * (w x * ‖f x‖) := fun z hz x => by
    refine (Complex.abs_re_le_norm _).trans ?_
    have : ‖z‖ ≤ r := (mem_ball_zero_iff.1 hz).le
    simp only [hk, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (w0 x)]
    exact mul_le_mul_of_nonneg_right this (mul_nonneg (w0 x).le (norm_nonneg _))
  have zk' : ∀ z ∈ ball (0:ℂ) r, ∀ x, |((z • k) x).re| ≤ r * w x := fun z hz x => (zk z hz x).trans (by
    have := mul_le_mul_of_nonneg_left (hf x) (mul_nonneg r0.le (w0 x).le); linarith)
  have Hr : ∀ x, w x * h ≤ H x := fun x => mul_le_mul_of_nonneg_left (hJ x) (w0 x).le
  have nz : ∀ z ∈ ball (0:ℂ) r, F z ≠ 0 := fun z hz => by
    refine nz_src hρ ly h0 (fun x => lt_of_lt_of_le (mul_pos (w0 x) (r0.trans rh)) (Hr x)) fun x => ?_
    have h1 := (abs_le.1 (zk' z hz x)).1
    have h2 := Hr x
    have h3 := mul_lt_mul_of_pos_left rh (w0 x)
    linarith
  have FD : Differentiable ℂ F := fun z => (Fd z).differentiableAt
  obtain ⟨G, G0, Gd, G', Ge⟩ := exists_log r0 FD.differentiableOn nz
  set κ : ℂ := ∫ φ, cl k φ ∂st ρ K H with hκ
  have κe : deriv F 0 = κ := by rw [(Fd 0).deriv]; simp only [zero_smul]; unfold cl; simp [hκ, cl]
  -- the upper bound of the real part
  have up : ∀ z ∈ ball (0:ℂ) r, (G z - κ * z).re ≤ r ^ 2 * V / 2 := fun z hz => by
    set u : ι → ℝ := fun x => ((z • k) x).re with hu
    have a1 : Real.exp (G z).re ≤ ∫ φ, Real.exp (lin u φ) ∂st ρ K H := by
      have := Zc_norm g (z • k)
      rwa [show Zc (st ρ K H) (z • k) = F z from rfl, Ge z hz, F0, one_mul, Complex.norm_exp] at this
    have a2 : (G z).re ≤ Real.log (∫ φ, Real.exp (lin u φ) ∂st ρ K H) := by
      rw [← Real.log_exp (G z).re]; exact Real.log_le_log (Real.exp_pos _) a1
    have a3 := logZ_le hρ K H u (C := r ^ 2 * V) fun s hs => by
      have us : ∀ x, |s * u x| ≤ r * w x := fun x => by
        rw [abs_mul, abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (zk' z hz x)
      have nn : ∀ x, 0 ≤ w x * (J x - r) := fun x => mul_nonneg (w0 x).le (by have := hJ x; linarith)
      have le : ∀ x, w x * (J x - r) ≤ (H + s • u) x := fun x => by
        have := (abs_le.1 (us x)).1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hH]; linarith
      rw [hV]
      unfold vr
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have c1 := ghs_cov hρ h4 h0 nn le x y
      have c2 := cv_nonneg hρ h0 (fun x => (nn x).trans (le x)) x y
      calc u x * u y * cv (st ρ K (H + s • u)) x y ≤ (r * (w x * ‖f x‖)) * (r * (w y * ‖f y‖)) * cv (st ρ K (H + s • u)) x y := by
            refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) c2
            rw [abs_mul]
            exact mul_le_mul (zk z hz x) (zk z hz y) (abs_nonneg _) (mul_nonneg r0.le (mul_nonneg (w0 x).le (norm_nonneg _)))
        _ ≤ (r * (w x * ‖f x‖)) * (r * (w y * ‖f y‖)) * cv (st ρ K fun x => w x * (J x - r)) x y := by
            refine mul_le_mul_of_nonneg_left c1 ?_
            have := w0 x; have := w0 y; positivity
        _ = _ := by ring
    have a4 : (κ * z).re = ∫ φ, lin u φ ∂st ρ K H := by
      have i : Integrable (cl k) (st ρ K H) := by
        have := cl_int1 g k
        refine (((g (∑ i, ‖k i‖))).mono' (cl_cont k).aestronglyMeasurable (ae_of_all _ fun φ => ?_))
        refine (norm_cl k φ).trans ?_
        linarith [Real.add_one_le_exp ((∑ i, ‖k i‖) * one φ)]
      rw [mul_comm, hκ, ← integral_const_mul]
      have := (integral_re (𝕜 := ℂ) (i.const_mul z)).symm
      refine this.trans (integral_congr_ae (ae_of_all _ fun φ => ?_))
      change (z * cl k φ).re = _
      rw [← cl_smul, cl_re]
    rw [Complex.sub_re, a4]; linarith
  have b := coef_bound r0 (g := fun z => G z - κ * z) (Gd.sub (by fun_prop)) (by simp [G0]) up (n := n) (by omega)
  -- the derivatives
  have e : iteratedDeriv n (fun z => G z - κ * z) 0 = cu (st ρ K H) k n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have ev : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ ball (0:ℂ) r := isOpen_ball.mem_nhds (mem_ball_self r0)
    have d1 : deriv (fun z => G z - κ * z) =ᶠ[𝓝 0] fun z => logDeriv F z - κ := by
      filter_upwards [ev] with z hz
      have : HasDerivAt (fun z => G z - κ * z) (deriv F z / F z - κ * 1) z := (G' z hz).sub ((hasDerivAt_id z).const_mul κ)
      rw [this.deriv, mul_one, logDeriv_apply]
    unfold cu
    rw [show m + 2 - 1 = m + 1 by omega, iteratedDeriv_succ', (d1.iteratedDeriv_eq (m + 1)), iteratedDeriv_succ', iteratedDeriv_succ']
    congr 1
    ext z
    rw [deriv_sub_const]
  rw [e] at b
  refine b.trans_eq ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  have := r0.ne'
  congr 1
  field_simp
  ring

end DSTriviality.Src
