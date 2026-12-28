import DSTriviality.RegionLaw
import FixedCoupling.RgBxDef
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Package S1, part 1: moments with Gaussian growth, and the equation for trigonometric functions

`P` satisfies `∫ y^(2m) dP ≤ A^m m!` and the moment equations. Then all exponential moments are finite (`sh1_exp`), and
`i t ∫ e^{ity} dP = 𝗏 ∫ (y³+κy) e^{ity} dP` (`sh1_trig`), by Taylor polynomials and dominated convergence.
-/
open MeasureTheory Filter Topology
namespace Rg
section
variable {P : Measure ℝ} [IsProbabilityMeasure P] {A κ V : ℝ}

omit [IsProbabilityMeasure P] in
/-- All exponential moments are finite. -/
lemma sh1_exp (h : ∀ m : ℕ, Integrable (fun y => y ^ m) P ∧ ∫ y, y ^ (2 * m) ∂P ≤ A ^ m * m.factorial) (s : ℝ) : Integrable (fun y => Real.exp (s * |y|)) P := by
  have A0 : 0 ≤ A := by
    have h1 := (h 1).2
    have h0 : 0 ≤ ∫ y, y ^ (2 * 1) ∂P := integral_nonneg fun y => by simp only [mul_one]; exact sq_nonneg y
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at h1 h0
    exact h0.trans h1
  obtain ⟨δ, δ0, δA⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * A ≤ 1 / 2 := ⟨1 / (2 * (A + 1)), by positivity, by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith⟩
  have q : Integrable (fun y : ℝ => Real.exp (δ * y ^ 2)) P := by
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun y => (Real.exp_pos _).le)).1 ?_
    have e : ∀ y : ℝ, ENNReal.ofReal (Real.exp (δ * y ^ 2)) = ∑' m : ℕ, ENNReal.ofReal ((δ * y ^ 2) ^ m / m.factorial) := fun y => by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (Real.summable_pow_div_factorial _), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp only [e]
    rw [lintegral_tsum fun m => by fun_prop]
    have b : ∀ m : ℕ, ∫⁻ y, ENNReal.ofReal ((δ * y ^ 2) ^ m / m.factorial) ∂P ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := fun m => by
      have e2 : (fun y : ℝ => (δ * y ^ 2) ^ m / m.factorial) = fun y => δ ^ m / m.factorial * y ^ (2 * m) := by ext y; rw [mul_pow, ← pow_mul]; ring
      rw [← ofReal_integral_eq_lintegral_ofReal (by rw [e2]; exact (h _).1.const_mul _) (ae_of_all _ fun y => by change (0:ℝ) ≤ _; positivity), e2, integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ δ ^ m / m.factorial * (A ^ m * m.factorial) := mul_le_mul_of_nonneg_left (h m).2 (by positivity)
        _ = (δ * A) ^ m := by have : (m.factorial : ℝ) ≠ 0 := by positivity
                              rw [mul_pow]; field_simp
        _ ≤ _ := pow_le_pow_left₀ (by positivity) δA m
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum b)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  refine (q.const_mul (Real.exp (s ^ 2 / (4 * δ)))).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e : s ^ 2 / (4 * δ) + δ * y ^ 2 - s * |y| = (2 * δ * |y| - s) ^ 2 / (4 * δ) := by rw [← sq_abs y]; field_simp; ring
  have : 0 ≤ (2 * δ * |y| - s) ^ 2 / (4 * δ) := by positivity
  linarith

/-- `T_N(y) = ∑_{j<N} (i t y)^j / j!`. -/
noncomputable def sh1_T (t : ℝ) (N : ℕ) (y : ℝ) : ℂ := ∑ j ∈ Finset.range N, ((t * y : ℝ) * Complex.I) ^ j / (j.factorial : ℂ)

lemma sh1_T_le (t : ℝ) (N : ℕ) (y : ℝ) : ‖sh1_T t N y‖ ≤ Real.exp (|t| * |y|) := by
  refine (norm_sum_le _ _).trans ?_
  have e : ∀ j : ℕ, ‖((t * y : ℝ) * Complex.I) ^ j / (j.factorial : ℂ)‖ = (|t| * |y|) ^ j / j.factorial := fun j => by
    rw [norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, Complex.norm_natCast]
  simp only [e]
  exact Real.sum_le_exp_of_nonneg (by positivity) N

lemma sh1_T_lim (t y : ℝ) : Tendsto (fun N => sh1_T t N y) atTop (𝓝 (Complex.exp ((t * y : ℝ) * Complex.I))) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) _).tendsto_sum_nat

lemma sh1_T_meas (t : ℝ) (N : ℕ) : Continuous (sh1_T t N) := by unfold sh1_T; fun_prop

lemma sh1_cub (κ y : ℝ) : |y ^ 3 + κ * y| ≤ (6 + |κ|) * Real.exp |y| := by
  have h3 := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) 3
  have h1 := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) 1
  norm_num [Nat.factorial] at h3 h1
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_pow, add_mul]
  exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left h1 (abs_nonneg κ))

/-- **The equation for `e^{ity}`.** -/
theorem sh1_trig (ex : ∀ s : ℝ, Integrable (fun y => Real.exp (s * |y|)) P)
    (hn : ∀ n : ℕ, ∫ y, (n : ℝ) * y ^ (n - 1) ∂P = V * ∫ y, (y ^ (n + 3) + κ * y ^ (n + 1)) ∂P) (t : ℝ) :
    (t * Complex.I) * ∫ y, Complex.exp ((t * y : ℝ) * Complex.I) ∂P = V * ∫ y, ((y ^ 3 + κ * y : ℝ) : ℂ) * Complex.exp ((t * y : ℝ) * Complex.I) ∂P := by
  have im : ∀ n : ℕ, Integrable (fun y : ℝ => y ^ n) P := fun n => by
    refine ((ex 1).const_mul (n.factorial : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    have := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) n
    rw [div_le_iff₀ (by positivity)] at this
    rw [Real.norm_eq_abs, abs_pow, one_mul]; linarith
  -- one power
  have one : ∀ j : ℕ, ∫ y, (((j : ℝ) * y ^ (j - 1) : ℝ) : ℂ) ∂P = V * ∫ y, ((y ^ 3 + κ * y : ℝ) : ℂ) * (y : ℂ) ^ j ∂P := fun j => by
    have e : ∀ y : ℝ, ((y ^ 3 + κ * y : ℝ) : ℂ) * (y : ℂ) ^ j = ((y ^ (j + 3) + κ * y ^ (j + 1) : ℝ) : ℂ) := fun y => by push_cast; ring
    simp only [e]
    rw [integral_complex_ofReal, integral_complex_ofReal, hn j]; push_cast; rfl
  have ij : ∀ j : ℕ, Integrable (fun y : ℝ => ((y ^ 3 + κ * y : ℝ) : ℂ) * (y : ℂ) ^ j) P := fun j => by
    have := ((im (j + 3)).add ((im (j + 1)).const_mul κ)).ofReal (𝕜 := ℂ)
    refine this.congr (ae_of_all _ fun y => ?_)
    change (((y ^ (j + 3) + κ * y ^ (j + 1) : ℝ)) : ℂ) = _; push_cast; ring
  have tj : ∀ (j : ℕ) (y : ℝ), ((t * y : ℝ) * Complex.I) ^ j / (j.factorial : ℂ) = (t * Complex.I) ^ j / (j.factorial : ℂ) * (y : ℂ) ^ j := fun j y => by push_cast; ring
  have fin : ∀ N, (t * Complex.I) * ∫ y, sh1_T t N y ∂P = V * ∫ y, ((y ^ 3 + κ * y : ℝ) : ℂ) * sh1_T t (N + 1) y ∂P := fun N => by
    have R : ∫ y, ((y ^ 3 + κ * y : ℝ) : ℂ) * sh1_T t (N + 1) y ∂P = ∑ j ∈ Finset.range (N + 1), (t * Complex.I) ^ j / (j.factorial : ℂ) * ∫ y, ((y ^ 3 + κ * y : ℝ) : ℂ) * (y : ℂ) ^ j ∂P := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun j _ => (ij j).const_mul _]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [sh1_T, tj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have L : ∫ y, sh1_T t N y ∂P = ∑ j ∈ Finset.range N, (t * Complex.I) ^ j / (j.factorial : ℂ) * ∫ y, (y : ℂ) ^ j ∂P := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun j _ => (((im j).ofReal (𝕜 := ℂ)).congr (ae_of_all _ fun y => by push_cast; rfl)).const_mul _]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [sh1_T, tj]
    rw [R, L, Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ']
    have z : (V : ℂ) * ((t * Complex.I) ^ 0 / (Nat.factorial 0 : ℂ) * ∫ y, ((y ^ 3 + κ * y : ℝ) : ℂ) * (y : ℂ) ^ 0 ∂P) = 0 := by
      have := one 0
      simp only [Nat.cast_zero, zero_mul, Complex.ofReal_zero, integral_zero] at this
      rw [mul_left_comm, ← this, mul_zero]
    rw [z, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := one (j + 1)
    rw [mul_left_comm, mul_left_comm (V : ℂ), ← this]
    have e : ∫ y, (((j + 1 : ℕ) : ℝ) * y ^ (j + 1 - 1) : ℝ) ∂P = (j + 1 : ℝ) * ∫ y, y ^ j ∂P := by rw [integral_const_mul]; push_cast; rfl
    have e' : ∫ y, (y : ℂ) ^ j ∂P = ((∫ y, y ^ j ∂P : ℝ) : ℂ) := by rw [← integral_complex_ofReal]; push_cast; rfl
    rw [integral_complex_ofReal, e, e', Nat.factorial_succ]
    have h1 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have h2 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast j.succ_ne_zero
    push_cast; field_simp; ring
  have l1 : Tendsto (fun N => ∫ y, sh1_T t N y ∂P) atTop (𝓝 (∫ y, Complex.exp ((t * y : ℝ) * Complex.I) ∂P)) :=
    tendsto_integral_of_dominated_convergence _ (fun N => (sh1_T_meas t N).aestronglyMeasurable) (ex |t|) (fun N => ae_of_all _ (sh1_T_le t N)) (ae_of_all _ (sh1_T_lim t))
  have l2 : Tendsto (fun N => ∫ y, ((y ^ 3 + κ * y : ℝ) : ℂ) * sh1_T t (N + 1) y ∂P) atTop (𝓝 (∫ y, ((y ^ 3 + κ * y : ℝ) : ℂ) * Complex.exp ((t * y : ℝ) * Complex.I) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun N => ((by fun_prop : Continuous fun y : ℝ => ((y ^ 3 + κ * y : ℝ) : ℂ)).mul (sh1_T_meas t (N + 1))).aestronglyMeasurable)
      ((ex (1 + |t|)).const_mul (6 + |κ|)) (fun N => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ((sh1_T_lim t y).comp (tendsto_add_atTop_nat 1)).const_mul _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul 1 |t|, Real.exp_add, one_mul, ← mul_assoc]
    exact mul_le_mul (sh1_cub κ y) (sh1_T_le t _ y) (norm_nonneg _) (by positivity)
  refine tendsto_nhds_unique (l1.const_mul _) ((l2.const_mul (V : ℂ)).congr fun N => (fin N).symm)

/-! ### From trigonometric functions to test functions -/

/-- Fubini for `∫∫ w(y) K(v) e^{2πi v y}`. -/
lemma sh1_fub {w : ℝ → ℂ} {K : ℝ → ℂ} (hw : Integrable w P) (hK : Integrable K) :
    ∫ y, w y * (∫ v, K v * Complex.exp ((2 * Real.pi * v * y : ℝ) * Complex.I)) ∂P = ∫ v, K v * ∫ y, w y * Complex.exp ((2 * Real.pi * v * y : ℝ) * Complex.I) ∂P := by
  have i : Integrable (fun x : ℝ × ℝ => (w x.1 * K x.2) * Complex.exp ((2 * Real.pi * x.2 * x.1 : ℝ) * Complex.I)) (P.prod volume) := by
    refine (hw.mul_prod hK).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have := integral_integral_swap (f := fun y v => (w y * K v) * Complex.exp ((2 * Real.pi * v * y : ℝ) * Complex.I)) i
  simp only [mul_assoc, integral_const_mul] at this ⊢
  rw [this]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

open scoped ContDiff FourierTransform SchwartzMap in
/-- Fourier inversion for a test function. -/
lemma sh1_inv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (𝓕 fun y => (g y : ℂ)) ∧ ∀ y : ℝ, (g y : ℂ) = ∫ v, 𝓕 (fun y => (g y : ℂ)) v * Complex.exp ((2 * Real.pi * v * y : ℝ) * Complex.I) := by
  have c1 : ContDiff ℝ ∞ fun y => (g y : ℂ) := Complex.ofRealCLM.contDiff.comp hg
  have c2 : HasCompactSupport fun y => (g y : ℂ) := hc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  let G : 𝓢(ℝ, ℂ) := c2.toSchwartzMap c1
  have G1 : (G : ℝ → ℂ) = fun y => (g y : ℂ) := rfl
  have i : Integrable (𝓕 fun y => (g y : ℂ)) := by
    have := (𝓕 G : 𝓢(ℝ, ℂ)).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe, G1] at this
  refine ⟨i, fun y => ?_⟩
  have := c1.continuous.fourierInv_fourier_eq (c1.continuous.integrable_of_hasCompactSupport c2) i
  have h := congrFun this y
  rw [Real.fourierInv_eq'] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]; congr 4; ring

open scoped ContDiff FourierTransform in
/-- **The equation for test functions.** -/
theorem sh1_test (ex : ∀ s : ℝ, Integrable (fun y => Real.exp (s * |y|)) P)
    (tr : ∀ t : ℝ, (t * Complex.I) * ∫ y, Complex.exp ((t * y : ℝ) * Complex.I) ∂P = V * ∫ y, ((y ^ 3 + κ * y : ℝ) : ℂ) * Complex.exp ((t * y : ℝ) * Complex.I) ∂P)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : ∫ y, deriv g y ∂P = V * ∫ y, (y ^ 3 + κ * y) * g y ∂P := by
  have g' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  obtain ⟨i1, e1⟩ := sh1_inv hg hc
  obtain ⟨i2, e2⟩ := sh1_inv g' hc.deriv
  have dc : deriv (fun y => (g y : ℂ)) = fun y => ((deriv g y : ℝ) : ℂ) := by
    ext y; exact ((hg.differentiable (by simp) y).hasDerivAt.ofReal_comp).deriv
  have F : 𝓕 (fun y => ((deriv g y : ℝ) : ℂ)) = fun v : ℝ => (2 * Real.pi * Complex.I * v) • 𝓕 (fun y => (g y : ℂ)) v := by
    rw [← dc]
    refine Real.fourier_deriv ?_ ?_ ?_
    · exact ((hg.continuous.integrable_of_hasCompactSupport hc).ofReal)
    · exact fun y => (hg.differentiable (by simp) y).hasDerivAt.ofReal_comp.differentiableAt
    · rw [dc]; exact (g'.continuous.integrable_of_hasCompactSupport hc.deriv).ofReal
  have iw : Integrable (fun y : ℝ => ((y ^ 3 + κ * y : ℝ) : ℂ)) P := by
    refine ((ex 1).const_mul (6 + |κ|)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun y => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, one_mul]; exact sh1_cub κ y
  have a := sh1_fub (P := P) (integrable_const (1 : ℂ)) i2
  have b := sh1_fub (P := P) iw i1
  simp only [← e2, one_mul] at a
  simp only [← e1] at b
  have key : ((∫ y, deriv g y ∂P : ℝ) : ℂ) = ((V * ∫ y, (y ^ 3 + κ * y) * g y ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, a, Complex.ofReal_mul, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
    rw [b, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have := tr (2 * Real.pi * v)
    simp only [F, smul_eq_mul]
    rw [mul_left_comm, ← this]; push_cast; ring
  exact_mod_cast key
end
end Rg
