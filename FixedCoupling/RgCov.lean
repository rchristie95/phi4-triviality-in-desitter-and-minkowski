import FixedCoupling.RgPoly

/-!
notes/small_coupling_revised.tex, Section sec:split, and notes/t3_covariance.md, Section 2.
* `cov_sum_inv_sq`: `∑ₙ (v + 2πn)⁻² = 1/(4 sin²(v/2))` for real `v` with `sin(v/2) ≠ 0` (equal to the text).
* `cov_poisson`: Poisson's formula as used in the note. The transform is written `f(x) = ∫ H(s) e^{isx} ds`,
  so no normalising constant is left open.
* `cov_Cut N h f`: what is used of `f₀` and its transform `h`. `cov_cut_f0` proves it for the function of the
  text, `f₀(x) = (sin(x/2N)/(x/2N))^N`, for every `N ≥ 2`.
Difference: `h` is only shown to be continuous. The text says that it has finitely many derivatives; this is
not used in the results formalised here.
-/

open MeasureTheory Filter Topology Complex
open scoped FourierTransform Real Convolution

namespace Rg

/-- The transform `∫ h(s) e^{isx} ds`. -/
noncomputable def cov_ft (h : ℝ → ℝ) (x : ℝ) : ℂ := ∫ s : ℝ, (h s : ℂ) * cexp (((s * x : ℝ) : ℂ) * I)

/-- Convolution of real functions, `∫ f(u) g(s - u) du`. -/
noncomputable def cov_conv (f g : ℝ → ℝ) (s : ℝ) : ℝ := ∫ u, f u * g (s - u)

lemma cov_conv_eq (f g : ℝ → ℝ) : cov_conv f g = f ⋆[ContinuousLinearMap.mul ℝ ℝ] g := rfl

lemma cov_fourier (h : ℝ → ℝ) (ξ : ℝ) :
    𝓕 (fun s => (h s : ℂ)) ξ = cov_ft h (-(2 * π * ξ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, cov_ft]
  congr 1; ext s
  rw [smul_eq_mul, mul_comm]
  congr 3; push_cast; ring

lemma cov_ft_eq (h : ℝ → ℝ) (x : ℝ) :
    cov_ft h x = 𝓕 (fun s => (h s : ℂ)) (-(x / (2 * π))) := by
  rw [cov_fourier]; congr 1; field_simp

lemma cov_integrable_conv {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (cov_conv f g) := by
  rw [cov_conv_eq]; exact hf.integrable_convolution _ hg

/-- The transform of a convolution is the product. -/
lemma cov_ft_conv {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    cov_ft (cov_conv f g) x = cov_ft f x * cov_ft g x := by
  rw [cov_ft_eq, cov_ft_eq, cov_ft_eq]
  refine Eq.trans ?_ (Real.fourier_mul_convolution_eq (R := ℂ) (f₁ := fun s => (f s : ℂ))
    (f₂ := fun s => (g s : ℂ)) hf.ofReal hg.ofReal _)
  refine congrArg (fun k : ℝ → ℂ => 𝓕 k (-(x / (2 * π)))) (funext fun s => ?_)
  simp only [cov_conv, convolution, ContinuousLinearMap.mul_apply']
  rw [← integral_complex_ofReal]; congr 1; ext u; push_cast; rfl

lemma cov_conv_neg {f g : ℝ → ℝ} (hf : ∀ s, f (-s) = f s) (hg : ∀ s, g (-s) = g s) (s : ℝ) :
    cov_conv f g (-s) = cov_conv f g s := by
  unfold cov_conv
  rw [← integral_neg_eq_self]
  congr 1; ext u
  rw [hf, show -s - -u = -(s - u) by ring, hg]

lemma cov_conv_supp {f g : ℝ → ℝ} {a b : ℝ} (hf : ∀ s, a < |s| → f s = 0)
    (hg : ∀ s, b < |s| → g s = 0) (s : ℝ) (hs : a + b < |s|) : cov_conv f g s = 0 := by
  unfold cov_conv
  have h0 : (fun u => f u * g (s - u)) = fun _ => 0 := by
    ext u
    by_cases h : a < |u|
    · simp [hf u h]
    · rw [hg, mul_zero]
      have := abs_add_le u (s - u)
      rw [add_sub_cancel] at this; push Not at h; linarith
  rw [h0]; simp

/-! ### Box splines -/

/-- The normalised box of half width `a`. -/
noncomputable def cov_box (a : ℝ) : ℝ → ℝ := (Set.Icc (-a) a).indicator fun _ => (2 * a)⁻¹

lemma cov_box_integrable (a : ℝ) : Integrable (cov_box a) :=
  (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))

lemma cov_box_neg (a s : ℝ) : cov_box a (-s) = cov_box a s := by
  unfold cov_box
  by_cases h : s ∈ Set.Icc (-a) a
  · have h' : -s ∈ Set.Icc (-a) a := ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem]
    exact fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩

lemma cov_box_supp (a s : ℝ) (hs : a < |s|) : cov_box a s = 0 :=
  Set.indicator_of_notMem (fun h => absurd (abs_le.2 h) (not_le.2 hs)) _

lemma cov_box_ft {a : ℝ} (ha : 0 < a) (x : ℝ) : cov_ft (cov_box a) x = Real.sinc (a * x) := by
  have h1 : cov_ft (cov_box a) x = ∫ s in (-a)..a, ((2 * a)⁻¹ : ℂ) * cexp ((x * I) * s) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc, cov_ft]
    congr 1; ext s
    by_cases h : s ∈ Set.Icc (-a) a
    · rw [cov_box, Set.indicator_of_mem h, Set.indicator_of_mem h]
      push_cast; congr 2; ring
    · rw [cov_box, Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp
  rw [h1, intervalIntegral.integral_const_mul]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  by_cases hx : x = 0
  · subst hx; simp; field_simp; ring
  · have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    rw [integral_exp_mul_complex (by simp [hx']), Real.sinc_of_ne_zero (by positivity)]
    push_cast
    rw [Complex.sin]
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    rw [show (x * I * a : ℂ) = a * x * I by ring, show (x * I * -a : ℂ) = -(a * x) * I by ring]
    field_simp
    linear_combination (cexp (a * x * I) - cexp (-(a * x * I))) * I_sq

lemma cov_conv_box_continuous {f : ℝ → ℝ} (hf : Integrable f) (a : ℝ) (ha : 0 < a) :
    Continuous (cov_conv f (cov_box a)) := by
  have h : cov_conv f (cov_box a) = fun s =>
      (2 * a)⁻¹ * ((∫ u in (0:ℝ)..(s + a), f u) - ∫ u in (0:ℝ)..(s - a), f u) := by
    ext s
    rw [intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable,
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc, ← integral_const_mul, cov_conv]
    congr 1; ext u
    by_cases h : u ∈ Set.Icc (s - a) (s + a)
    · rw [cov_box, Set.indicator_of_mem h, Set.indicator_of_mem, mul_comm]
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · rw [cov_box, Set.indicator_of_notMem h, Set.indicator_of_notMem]
      · simp
      · exact fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩
  rw [h]
  have := intervalIntegral.continuous_primitive (μ := volume) (f := f)
    (fun _ _ => hf.intervalIntegrable) 0
  fun_prop

/-- The box spline: the `(n+1)`-fold convolution of the box. -/
noncomputable def cov_spl (a : ℝ) : ℕ → ℝ → ℝ
  | 0 => cov_box a
  | n + 1 => cov_conv (cov_spl a n) (cov_box a)

lemma cov_spl_integrable (a : ℝ) (n : ℕ) : Integrable (cov_spl a n) := by
  induction n with
  | zero => exact cov_box_integrable a
  | succ n ih => exact cov_integrable_conv ih (cov_box_integrable a)

lemma cov_spl_neg (a : ℝ) (n : ℕ) (s : ℝ) : cov_spl a n (-s) = cov_spl a n s := by
  induction n generalizing s with
  | zero => exact cov_box_neg a s
  | succ n ih => exact cov_conv_neg ih (cov_box_neg a) s

lemma cov_spl_supp (a : ℝ) (n : ℕ) (s : ℝ) (hs : (n + 1) * a < |s|) : cov_spl a n s = 0 := by
  induction n generalizing s with
  | zero => exact cov_box_supp a s (by simpa using hs)
  | succ n ih => exact cov_conv_supp ih (cov_box_supp a) s (by push_cast at hs; linarith)

lemma cov_spl_ft {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    cov_ft (cov_spl a n) x = ((Real.sinc (a * x) ^ (n + 1) : ℝ) : ℂ) := by
  induction n with
  | zero => simpa [cov_spl] using cov_box_ft ha x
  | succ n ih =>
    rw [cov_spl, cov_ft_conv (cov_spl_integrable a n) (cov_box_integrable a), ih, cov_box_ft ha]
    push_cast; ring

lemma cov_supp_closed {h : ℝ → ℝ} (hc : Continuous h) {r : ℝ} (hr : 0 < r)
    (hs : ∀ s, r < |s| → h s = 0) (s : ℝ) (h1 : r ≤ |s|) : h s = 0 := by
  have hcl : IsClosed {s | h s = 0} := isClosed_eq hc continuous_const
  have hs0 : s ≠ 0 := by rintro rfl; simp at h1; linarith
  have ht : Tendsto (fun e : ℝ => s * (1 + e)) (𝓝[>] 0) (𝓝 s) := by
    have : Tendsto (fun e : ℝ => s * (1 + e)) (𝓝 0) (𝓝 (s * (1 + 0))) :=
      Continuous.tendsto (by fun_prop) _
    rw [add_zero, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hcl.mem_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  refine hs _ ?_
  have he : 0 < e := he
  rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 1 + e)]
  nlinarith [abs_pos.2 hs0]

/-! ### Cutoffs -/

/-- What the text uses of `f₀` and its transform `h`: `h` is continuous, even, supported in
`[-1/2, 1/2]`, `f(x) = ∫ h(s) e^{isx} ds`, and `f` decays like `(1+|x|)^{-N}`. -/
structure cov_Cut (N : ℕ) (h f : ℝ → ℝ) : Prop where
  cont : Continuous h
  even : ∀ s, h (-s) = h s
  supp : ∀ s, 1 / 2 ≤ |s| → h s = 0
  ft : ∀ x, cov_ft h x = f x
  decay : ∃ C, ∀ x, |f x| * (1 + |x|) ^ N ≤ C

/-- `f₀(x) = (sin(x/2N)/(x/2N))^N`, as in the text (value one at zero). -/
noncomputable def cov_f0 (N : ℕ) (x : ℝ) : ℝ := Real.sinc (x / (2 * N)) ^ N

lemma cov_sinc_decay {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |Real.sinc (a * x)| * (1 + |x|) ≤ 1 + a⁻¹ := by
  have h1 := Real.abs_sinc_le_one (a * x)
  have h2 : |Real.sinc (a * x)| * |x| ≤ a⁻¹ := by
    by_cases hx : x = 0
    · subst hx; simp; positivity
    · rw [Real.sinc_of_ne_zero (by positivity), abs_div, abs_mul, abs_of_pos ha]
      have := Real.abs_sin_le_one (a * x)
      have hx' := abs_pos.2 hx
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      field_simp; linarith
  linarith

/-- The cutoff of the text satisfies everything, for every `N ≥ 2`. -/
theorem cov_cut_f0 {N : ℕ} (hN : 2 ≤ N) :
    cov_Cut N (cov_spl (1 / (2 * N)) (N - 1)) (cov_f0 N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have ha : (0:ℝ) < 1 / (2 * ((n + 2 : ℕ) : ℝ)) := by positivity
  have hc : Continuous (cov_spl (1 / (2 * ((n + 2 : ℕ) : ℝ))) (n + 2 - 1)) :=
    cov_conv_box_continuous (cov_spl_integrable _ n) _ ha
  refine ⟨hc, cov_spl_neg _ _, ?_, ?_, ?_⟩
  · refine cov_supp_closed hc (by norm_num) fun s hs => cov_spl_supp _ _ s ?_
    have e : ((n + 2 - 1 : ℕ) + 1 : ℝ) * (1 / (2 * ((n + 2 : ℕ) : ℝ))) = 1 / 2 := by
      rw [show n + 2 - 1 = n + 1 from rfl]; push_cast; field_simp; ring
    rw [e]; exact hs
  · intro x
    rw [show n + 2 - 1 = n + 1 from rfl, cov_spl_ft ha, cov_f0, one_div, ← div_eq_inv_mul]
  · refine ⟨(1 + (1 / (2 * ((n + 2 : ℕ) : ℝ)))⁻¹) ^ (n + 2), fun x => ?_⟩
    rw [cov_f0, abs_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have := cov_sinc_decay ha x
    rwa [show 1 / (2 * ((n + 2 : ℕ) : ℝ)) * x = x / (2 * ((n + 2 : ℕ) : ℝ)) by ring] at this

/-! ### Poisson -/

/-- Poisson's formula in the form of the text: `∑ₙ f(t(θ + 2πn)) = t⁻¹ ∑ₖ H(k/t) e^{ikθ}` for `H`
continuous with support in `[-r, r]`. The sum on the right is finite. -/
theorem cov_poisson {H f : ℝ → ℝ} {r C : ℝ} (hH : Continuous H) (hs : ∀ s, r ≤ |s| → H s = 0)
    (hf : ∀ x, cov_ft H x = f x) (hd : ∀ x, |f x| * (1 + |x|) ^ 2 ≤ C) {t : ℝ} (ht : 0 < t)
    (θ : ℝ) :
    ((∑' n : ℤ, f (t * (θ + 2 * π * n)) : ℝ) : ℂ) =
      (t : ℂ)⁻¹ * ∑' k : ℤ, (H (k / t) : ℂ) * cexp (((k * θ : ℝ) : ℂ) * I) := by
  set g : ℝ → ℂ := fun s => (H (s / t) : ℂ) * cexp (((s * θ : ℝ) : ℂ) * I) with hg
  have hgc : Continuous g := by fun_prop
  have hgs : ∀ s, t * r ≤ |s| → g s = 0 := by
    intro s h
    have : H (s / t) = 0 := hs _ (by rw [abs_div, abs_of_pos ht, le_div_iff₀ ht]; linarith)
    simp [hg, this]
  have hgF : ∀ ξ : ℝ, 𝓕 g ξ = t * f (t * (θ - 2 * π * ξ)) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul, ← hf, cov_ft]
    have := Measure.integral_comp_div (fun s : ℝ =>
      (H s : ℂ) * cexp (((s * (t * (θ - 2 * π * ξ)) : ℝ) : ℂ) * I)) t
    rw [abs_of_pos ht] at this
    rw [← Complex.real_smul, ← this]
    congr 1; ext s
    rw [hg, smul_eq_mul]; simp only
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; field_simp; ring
  have hC : 0 ≤ C := le_trans (by positivity : (0:ℝ) ≤ |f 0| * (1 + |0|) ^ 2) (hd 0)
  have hbase : ∀ x : ℝ, |x| ^ (-(2:ℝ)) = (x ^ 2)⁻¹ := by
    intro x
    rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs]
  have hO1 : g =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop (t * r)] with s h
    rw [hgs s h]; simp; positivity
  have hO2 : (𝓕 g) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (C / t) ?_
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop (|θ| + 1)]
      with ξ h
    rw [Real.norm_eq_abs] at h
    rw [hgF, hbase, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht, abs_of_nonneg (by positivity : 0 ≤ (ξ ^ 2)⁻¹)]
    have h1 := hd (t * (θ - 2 * π * ξ))
    have h2 : |ξ| ≤ |θ - 2 * π * ξ| := by
      have h3 := abs_sub_abs_le_abs_sub (2 * π * ξ) θ
      rw [abs_sub_comm, abs_mul, abs_of_pos Real.two_pi_pos] at h3
      nlinarith [Real.pi_gt_three, abs_nonneg θ, abs_nonneg ξ]
    have h4 : t * |ξ| ≤ 1 + |t * (θ - 2 * π * ξ)| := by
      rw [abs_mul, abs_of_pos ht]; nlinarith
    have hξ : 0 < |ξ| := by linarith [abs_nonneg θ]
    have h5 : |f (t * (θ - 2 * π * ξ))| * (t * |ξ|) ^ 2 ≤ C :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 2)
        (abs_nonneg _)) h1
    rw [mul_pow, sq_abs] at h5
    have hξ2 : 0 < ξ ^ 2 := by rw [← sq_abs]; positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hξ2, le_div_iff₀ ht]
    nlinarith
  have key := Real.tsum_eq_tsum_fourier_of_rpow_decay hgc (by norm_num : (1:ℝ) < 2) hO1 hO2 0
  simp only [zero_add, hgF] at key
  have h1 : ∑' n : ℤ, g n = ∑' k : ℤ, (H (k / t) : ℂ) * cexp (((k * θ : ℝ) : ℂ) * I) := rfl
  rw [← h1, key]
  have h2 : ∀ n : ℤ, (AddCircle.fourier n ((0:ℝ) : UnitAddCircle) : ℂ) = 1 := by
    intro n; simp
  simp only [h2, mul_one]
  rw [tsum_mul_left, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast ht.ne'), one_mul,
    Complex.ofReal_tsum, ← (Equiv.neg ℤ).tsum_eq]
  congr 1; ext n; simp [sub_eq_add_neg]

lemma cov_tent_ft (x : ℝ) : cov_ft (cov_spl (1/2) 1) x = ((Real.sinc (x / 2) ^ 2 : ℝ) : ℂ) := by
  rw [cov_spl_ft (by norm_num)]; congr 3; ring

/-- `∑ₙ (v + 2πn)⁻² = 1/(4 sin²(v/2))` for real `v` with `sin(v/2) ≠ 0`. -/
theorem cov_sum_inv_sq {v : ℝ} (hv : Real.sin (v / 2) ≠ 0) :
    HasSum (fun n : ℤ => 1 / (v + 2 * π * n) ^ 2) (1 / (4 * Real.sin (v / 2) ^ 2)) := by
  have hne : ∀ n : ℤ, v + 2 * π * n ≠ 0 := by
    intro n h
    apply hv
    rw [show v / 2 = ((-n : ℤ) : ℝ) * π by push_cast; linarith]
    exact Real.sin_int_mul_pi _
  have hc : Continuous (cov_spl (1/2) 1) :=
    cov_conv_box_continuous (cov_spl_integrable _ 0) _ (by norm_num)
  have hs : ∀ s, 1 ≤ |s| → cov_spl (1/2) 1 s = 0 :=
    cov_supp_closed hc one_pos fun s hs => cov_spl_supp _ _ s (by norm_num; exact hs)
  have hP := cov_poisson hc hs cov_tent_ft (C := (1 + (1/2:ℝ)⁻¹) ^ 2) (fun x => by
    rw [abs_pow, ← mul_pow]
    have := cov_sinc_decay (by norm_num : (0:ℝ) < 1/2) x
    rw [show x / 2 = 1 / 2 * x by ring]
    exact pow_le_pow_left₀ (by positivity) this 2) one_pos v
  have h0 : cov_spl (1/2) 1 0 = 1 := by
    simp only [cov_spl, cov_conv, zero_sub, cov_box_neg]
    have : (fun u => cov_box (1/2) u * cov_box (1/2) u) = cov_box (1/2) := by
      ext u; unfold cov_box
      by_cases h : u ∈ Set.Icc (-(1/2) : ℝ) (1/2)
      · rw [Set.indicator_of_mem h]; norm_num
      · rw [Set.indicator_of_notMem h]; norm_num
    rw [this]
    have := cov_box_ft (by norm_num : (0:ℝ) < 1/2) 0
    simp only [cov_ft, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      Real.sinc_zero, ofReal_one] at this
    rw [integral_complex_ofReal] at this
    exact_mod_cast this
  have hz : ∑' k : ℤ, (cov_spl (1/2) 1 (k / 1) : ℂ) * cexp (((k * v : ℝ) : ℂ) * I) = 1 := by
    rw [tsum_eq_single (0:ℤ)]
    · rw [Int.cast_zero, zero_div, h0]; simp
    · intro k hk
      rw [hs, ofReal_zero, zero_mul]
      rw [div_one, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  rw [hz] at hP
  simp only [one_mul, ofReal_one, inv_one] at hP
  have hP' : ∑' n : ℤ, Real.sinc ((v + 2 * π * n) / 2) ^ 2 = 1 := by exact_mod_cast hP
  have hterm : ∀ n : ℤ, Real.sinc ((v + 2 * π * n) / 2) ^ 2 =
      (4 * Real.sin (v / 2) ^ 2) * (1 / (v + 2 * π * n) ^ 2) := by
    intro n
    rw [Real.sinc_of_ne_zero (div_ne_zero (hne n) two_ne_zero),
      show (v + 2 * π * n) / 2 = v / 2 + n * π by ring, Real.sin_add_int_mul_pi, div_pow, mul_pow,
      ← zpow_natCast ((-1:ℝ) ^ n), ← zpow_mul, mul_comm n, zpow_mul]
    norm_num
    have := hne n
    rw [show v / 2 + n * π = (v + 2 * π * n) / 2 by ring]
    field_simp; norm_num
  simp only [hterm] at hP'
  have hsum : Summable fun n : ℤ => (4 * Real.sin (v / 2) ^ 2) * (1 / (v + 2 * π * n) ^ 2) := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h] at hP'; norm_num at hP'
  have h4 : 4 * Real.sin (v / 2) ^ 2 ≠ 0 := by positivity
  have hs2 := hsum.hasSum
  rw [hP'] at hs2
  convert hs2.div_const (4 * Real.sin (v / 2) ^ 2) using 1
  ext n; field_simp

end Rg
