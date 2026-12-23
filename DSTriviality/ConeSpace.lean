module

public import DSTriviality.ConeKernel
public import DSTriviality.BridgeCrit

/-!
# The one-particle space of the massless free field is `L²(d³p/2|p|)`

A test function `f` at positive times gives the function `kk f p = ∫ f(y) e^{-y₀|p| - i y·p} dy` on the light cone, and the inner product of two of them in
`L²(d³p/2|p|)` is the reflected free covariance (`kk_inner`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace ComplexConjugate CompactlySupported

namespace DSTriviality.Mink

open Flat FlatTriviality OS

/-- The spatial part. -/
noncomputable def sp (y : Fin 4 → ℝ) : P := WithLp.toLp 2 ![y 1, y 2, y 3]

lemma sp_cont : Continuous sp := by unfold sp; exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

lemma sp_sub (x y : Fin 4 → ℝ) : sp (x - y) = sp x - sp y := by ext i; fin_cases i <;> simp [sp]
lemma sp_add (x y : Fin 4 → ℝ) : sp (x + y) = sp x + sp y := by ext i; fin_cases i <;> simp [sp]
lemma sp_smul (c : ℝ) (y : Fin 4 → ℝ) : sp (c • y) = c • sp y := by ext i; fin_cases i <;> simp [sp]

lemma sp_norm (y : Fin 4 → ℝ) : ‖sp y‖ ^ 2 = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sp]

/-- `e^{-y₀|p| - i y·p}`. -/
noncomputable def pw (y : Fin 4 → ℝ) (p : P) : ℂ := Complex.exp (-(y 0 : ℂ) * ‖p‖ - Complex.I * ⟪sp y, p⟫)

lemma pw_cont : Continuous (Function.uncurry pw) := by
  have := sp_cont
  unfold Function.uncurry pw; fun_prop

lemma pw_c1 (p : P) : Continuous fun y => pw y p := by
  have := sp_cont
  unfold pw; fun_prop

lemma pw_c2 (y : Fin 4 → ℝ) : Continuous fun p => pw y p := by unfold pw; fun_prop

lemma pw_norm (y : Fin 4 → ℝ) (p : P) : ‖pw y p‖ = Real.exp (-y 0 * ‖p‖) := by
  rw [pw, Complex.norm_exp]; simp

lemma pw_mul (x y : Fin 4 → ℝ) (p : P) : conj (pw x p) * pw y p = Complex.exp (-((x 0 + y 0 : ℝ) : ℂ) * ‖p‖ + Complex.I * ⟪sp x - sp y, p⟫) := by
  rw [pw, pw, ← Complex.exp_conj, ← Complex.exp_add, inner_sub_left]
  congr 1
  simp only [map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- The function on the light cone that belongs to a test function. -/
noncomputable def kk (f : Test) (p : P) : ℂ := ∫ y, (f y : ℂ) * pw y p

lemma test_int (f : Test) : Integrable (fun y => f y) (volume : Measure (Fin 4 → ℝ)) := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

lemma pos_le {f : Test} (hf : PosTime f) (y : Fin 4 → ℝ) (p : P) : ‖(f y : ℂ) * pw y p‖ ≤ |f y| := by
  rw [norm_mul, pw_norm, Complex.norm_real, Real.norm_eq_abs]
  by_cases h : f y = 0
  · simp [h]
  · exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith [hf y h, norm_nonneg p]))

lemma kk_cont {f : Test} (hf : PosTime f) : Continuous (kk f) := by
  have fc : Continuous fun y => (f y : ℂ) := Complex.continuous_ofReal.comp f.continuous
  have a : ∀ p, Continuous fun y => (f y : ℂ) * pw y p := fun p => fc.mul (pw_c1 p)
  have b : ∀ y, Continuous fun p => (f y : ℂ) * pw y p := fun y => continuous_const.mul (pw_c2 y)
  exact continuous_of_dominated (bound := fun y => |f y|) (fun p => (a p).aestronglyMeasurable) (fun p => ae_of_all _ fun y => pos_le hf y p) (test_int f).abs (ae_of_all _ b)

/-- The integral of the test functions against the kernel at reflected points. -/
lemma refl_kern (f g : Test) : ∫ z : PP, f z.1 * g z.2 * (1 / ((z.1 0 + z.2 0) ^ 2 + ‖sp z.1 - sp z.2‖ ^ 2)) = ∫ z : PP, timeRefl f z.1 * g z.2 * invSq z := by
  set θ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun y i => (if i = 0 then -y i else y i) with hθ
  have e0 : ∀ y, θ y = Function.update y 0 (-y 0) := fun y => by
    ext i; by_cases h : i = 0
    · subst h; simp [hθ]
    · simp [hθ, h]
  have mp : MeasurePreserving θ (volume : Measure (Fin 4 → ℝ)) volume := by
    refine volume_preserving_pi (f := fun (i : Fin 4) (x : ℝ) => if i = 0 then -x else x) fun i => ?_
    by_cases h : i = 0
    · simp only [h, ite_true]; exact Measure.measurePreserving_neg volume
    · simp only [h, ite_false]; exact MeasurePreserving.id volume
  have inv : ∀ y, θ (θ y) = y := fun y => by ext i; by_cases h : i = 0 <;> simp [hθ, h]
  have θc : Continuous θ := by simp only [hθ]; refine continuous_pi fun i => ?_; split_ifs <;> fun_prop
  let e : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) := ⟨⟨θ, θ, inv, inv⟩, θc, θc⟩
  have m2 := mp.prod (MeasurePreserving.id (volume : Measure (Fin 4 → ℝ)))
  have em : MeasurableEmbedding (Prod.map θ (id : (Fin 4 → ℝ) → (Fin 4 → ℝ))) := (e.prodCongr (Homeomorph.refl _)).measurableEmbedding
  refine Eq.trans ?_ (m2.integral_comp em fun z : PP => timeRefl f z.1 * g z.2 * invSq z)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Prod.map, id]
  rw [refl_apply, ← e0, inv]
  congr 1
  unfold invSq
  congr 1
  rw [← sp_sub, sp_norm, Fin.sum_univ_four]
  simp [hθ]; ring

/-- The inner product for functions supported at times `≥ δ`. -/
lemma kk_far {f g : Test} {δ : ℝ} (d : 0 < δ) (hf : ∀ y, f y ≠ 0 → δ ≤ y 0) (hg : ∀ y, g y ≠ 0 → δ ≤ y 0) :
    Integrable (fun p => conj (kk f p) * kk g p) cone ∧ ∫ p, conj (kk f p) * kk g p ∂cone = ((2 * Real.pi * ∫ z : PP, timeRefl f z.1 * g z.2 * invSq z : ℝ) : ℂ) := by
  have : SFinite cone := by unfold cone; infer_instance
  set G : P → PP → ℂ := fun p z => ((f z.1 * g z.2 : ℝ) : ℂ) * Complex.exp (-((z.1 0 + z.2 0 : ℝ) : ℂ) * ‖p‖ + Complex.I * ⟪sp z.1 - sp z.2, p⟫) with hG
  have fc := f.continuous
  have gc := g.continuous
  have sc := sp_cont
  have Gc : Continuous (Function.uncurry G) := by simp only [hG]; unfold Function.uncurry; fun_prop
  have I : Integrable (Function.uncurry G) (cone.prod vp) := by
    have b : Integrable (fun w : P × PP => Real.exp (-(2 * δ) * ‖w.1‖) * (|f w.2.1| * |g w.2.2|)) (cone.prod vp) :=
      (cone_dec (by linarith : 0 < 2 * δ)).mul_prod ((test_int f).abs.mul_prod (test_int g).abs)
    refine b.mono' Gc.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    obtain ⟨p, x, y⟩ := w
    simp only [Function.uncurry, hG]
    rw [norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs, abs_mul, mul_comm]
    by_cases h : f x * g y = 0
    · rw [← abs_mul, h]; simp
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
      have a := hf x (left_ne_zero_of_mul h)
      have b := hg y (right_ne_zero_of_mul h)
      simp
      nlinarith [norm_nonneg p]
  have e : ∀ p, conj (kk f p) * kk g p = ∫ z, G p z ∂vp := fun p => by
    unfold kk
    rw [← integral_conj, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hG, ← pw_mul, map_mul, Complex.conj_ofReal]; push_cast; ring
  simp only [e]
  refine ⟨I.integral_prod_left, ?_⟩
  rw [integral_integral_swap I, ← refl_kern, ← integral_const_mul, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [hG]
  rw [integral_const_mul]
  by_cases h : f z.1 * g z.2 = 0
  · simp [h]
  · have a := hf _ (left_ne_zero_of_mul h)
    have b := hg _ (right_ne_zero_of_mul h)
    rw [cone_kern' (by simpa using by linarith : 0 < ((z.1 0 + z.2 0 : ℝ) : ℂ).re)]
    push_cast; ring

/-- The normalisation of `freeCov`. -/
noncomputable def N0 : ℝ := ∫ z in boxes 1, invSq z

lemma cov_N0 (f g : Test) : ∫ z : PP, f z.1 * g z.2 * invSq z = N0 * freeCov f g := by
  unfold N0 freeCov; rw [mul_comm, div_mul_cancel₀ _ box_int_pos.ne']

lemma timeVec_zero (t : ℝ) : timeVec t 0 = t := by simp [timeVec]
lemma sp_timeVec (t : ℝ) : sp (timeVec t) = 0 := by ext i; fin_cases i <;> simp [sp, timeVec]

lemma pw_add (x y : Fin 4 → ℝ) (p : P) : pw (x + y) p = pw x p * pw y p := by
  unfold pw; rw [← Complex.exp_add, sp_add, inner_add_left, Pi.add_apply]; congr 1; push_cast; ring

lemma kk_shift (a : Fin 4 → ℝ) (f : Test) (p : P) : kk (shift a f) p = pw a p * kk f p := by
  unfold kk
  rw [← integral_add_right_eq_self (μ := (volume : Measure (Fin 4 → ℝ))) (fun y => ((shift a f y : ℝ) : ℂ) * pw y p) a, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [shift_apply, add_sub_cancel_right, pw_add]; ring

lemma pw_time (t : ℝ) (p : P) : pw (timeVec t) p = ((Real.exp (-t * ‖p‖) : ℝ) : ℂ) := by
  rw [pw, timeVec_zero, sp_timeVec]; push_cast; simp

lemma shift_far {f : Test} (hf : PosTime f) (t : ℝ) (y) (h : shift (timeVec t) f y ≠ 0) : t ≤ y 0 := by
  rw [shift_apply] at h
  have := hf _ h
  rw [Pi.sub_apply, timeVec_zero] at this; linarith

lemma shift_cov {f g : Test} (t : ℝ) : freeCov (timeRefl (shift (timeVec t) f)) (shift (timeVec t) g) = freeCov (timeRefl f) (shift (timeVec (2 * t)) g) := by
  have := free_euclid.transl (timeVec t) (timeRefl (shift (timeVec t) f)) (shift (timeVec t) g)
  rw [← this, refl_shift_time, shift_shift, shift_shift]
  congr 1
  · rw [show timeVec t + timeVec (-t) = 0 by ext i; by_cases h : i = 0 <;> simp [timeVec, h], shift_zero]
  · congr 1; ext i; by_cases h : i = 0
    · subst h; simp [timeVec]; ring
    · simp [timeVec, h]

lemma shift_lim (f g : Test) : Tendsto (fun t => freeCov (timeRefl (shift (timeVec t) f)) (shift (timeVec t) g)) (𝓝[>] 0) (𝓝 (freeCov (timeRefl f) g)) := by
  simp only [shift_cov]
  have c : Continuous fun t : ℝ => timeVec (2 * t) := by unfold timeVec; exact (continuous_single (A := fun _ : Fin 4 => ℝ) 0).comp (by fun_prop)
  have l := c.tendsto 0
  rw [mul_zero, show timeVec 0 = 0 from Pi.single_zero 0] at l
  exact ((cov_cont free_euclid (timeRefl f) g).comp l).mono_left nhdsWithin_le_nhds

/-- The regularised inner product. -/
lemma kk_reg {f g : Test} (hf : PosTime f) (hg : PosTime g) {t : ℝ} (ht : 0 < t) :
    Integrable (fun p => ((Real.exp (-(2 * t) * ‖p‖) : ℝ) : ℂ) * (conj (kk f p) * kk g p)) cone ∧
    ∫ p, ((Real.exp (-(2 * t) * ‖p‖) : ℝ) : ℂ) * (conj (kk f p) * kk g p) ∂cone = ((2 * Real.pi * (N0 * freeCov (timeRefl (shift (timeVec t) f)) (shift (timeVec t) g)) : ℝ) : ℂ) := by
  have := kk_far ht (shift_far hf t) (shift_far hg t)
  rw [cov_N0] at this
  have e : ∀ p, conj (kk (shift (timeVec t) f) p) * kk (shift (timeVec t) g) p = ((Real.exp (-(2 * t) * ‖p‖) : ℝ) : ℂ) * (conj (kk f p) * kk g p) := fun p => by
    rw [kk_shift, kk_shift, pw_time, map_mul, Complex.conj_ofReal, show -(2 * t) * ‖p‖ = -t * ‖p‖ + -t * ‖p‖ by ring, Real.exp_add]; push_cast; ring
  simpa only [e] using this

lemma exp_lim (r : ℝ) : Tendsto (fun t : ℝ => Real.exp (-(2 * t) * r)) (𝓝[>] 0) (𝓝 1) := by
  have := (by fun_prop : Continuous fun t : ℝ => Real.exp (-(2 * t) * r)).tendsto 0
  simp only [mul_zero, neg_zero, zero_mul, Real.exp_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- **The functions `kk f` are square integrable.** -/
lemma kk_mem {f : Test} (hf : PosTime f) : MemLp (kk f) 2 cone := by
  have m := (kk_cont hf).aestronglyMeasurable (μ := cone)
  refine (memLp_two_iff_integrable_sq_norm m).2 ⟨by fun_prop, ?_⟩
  set u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hu
  have u0 : ∀ n, 0 < u n := fun n => by simp only [hu]; positivity
  have ul : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall u0⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => by positivity)]
  have sq : ∀ p, conj (kk f p) * kk f p = ((‖kk f p‖ ^ 2 : ℝ) : ℂ) := fun p => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have one : ∀ n, ∫⁻ p, ENNReal.ofReal (Real.exp (-(2 * u n) * ‖p‖) * ‖kk f p‖ ^ 2) ∂cone
      = ENNReal.ofReal (2 * Real.pi * (N0 * freeCov (timeRefl (shift (timeVec (u n)) f)) (shift (timeVec (u n)) f))) := fun n => by
    obtain ⟨i, e⟩ := kk_reg hf hf (u0 n)
    simp only [sq, ← Complex.ofReal_mul] at i e
    rw [integral_complex_ofReal] at e
    have j : Integrable (fun p => Real.exp (-(2 * u n) * ‖p‖) * ‖kk f p‖ ^ 2) cone := i.re.congr (ae_of_all _ fun p => Complex.ofReal_re _)
    rw [← Complex.ofReal_injective e, ofReal_integral_eq_lintegral_ofReal j (ae_of_all _ fun p => by positivity)]
  have L : Tendsto (fun n => ∫⁻ p, ENNReal.ofReal (Real.exp (-(2 * u n) * ‖p‖) * ‖kk f p‖ ^ 2) ∂cone) atTop (𝓝 (ENNReal.ofReal (2 * Real.pi * (N0 * freeCov (timeRefl f) f)))) := by
    simp only [one]
    exact ENNReal.tendsto_ofReal ((((shift_lim f f).comp ul).const_mul _).const_mul _)
  have F := lintegral_liminf_le (μ := cone) (f := fun n p => ENNReal.ofReal (Real.exp (-(2 * u n) * ‖p‖) * ‖kk f p‖ ^ 2)) (u := atTop) fun n => by
    have := (kk_cont hf).measurable
    fun_prop
  rw [L.liminf_eq] at F
  refine (le_of_eq (lintegral_congr fun p => ?_)).trans_lt (F.trans_lt ENNReal.ofReal_lt_top)
  have := ENNReal.tendsto_ofReal (((exp_lim ‖p‖).comp ul).mul_const (‖kk f p‖ ^ 2))
  rw [one_mul] at this
  exact this.liminf_eq.symm

/-- **The inner product is the reflected free covariance.** -/
lemma kk_inner {f g : Test} (hf : PosTime f) (hg : PosTime g) : ∫ p, conj (kk f p) * kk g p ∂cone = ((2 * Real.pi * N0 * freeCov (timeRefl f) g : ℝ) : ℂ) := by
  have I : Integrable (fun p => conj (kk f p) * kk g p) cone := by
    have := (kk_mem hg).integrable_mul (kk_mem hf).star
    exact this.congr (ae_of_all _ fun p => mul_comm _ _)
  have a : Tendsto (fun t : ℝ => ∫ p, ((Real.exp (-(2 * t) * ‖p‖) : ℝ) : ℂ) * (conj (kk f p) * kk g p) ∂cone) (𝓝[>] 0) (𝓝 (∫ p, conj (kk f p) * kk g p ∂cone)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖conj (kk f p) * kk g p‖) (Eventually.of_forall fun t => ?_) ?_ I.norm (ae_of_all _ fun p => ?_)
    · exact (by fun_prop : Continuous fun p : P => ((Real.exp (-(2 * t) * ‖p‖) : ℝ) : ℂ)).aestronglyMeasurable.mul I.1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine ae_of_all _ fun p => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by have := Set.mem_Ioi.1 ht; nlinarith [norm_nonneg p]))
    · have := ((Complex.continuous_ofReal.tendsto _).comp (exp_lim ‖p‖)).mul_const (conj (kk f p) * kk g p)
      rwa [Complex.ofReal_one, one_mul] at this
  have b := (Complex.continuous_ofReal.tendsto _).comp (((shift_lim f g).const_mul N0).const_mul (2 * Real.pi))
  rw [mul_assoc]
  refine tendsto_nhds_unique a (b.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (kk_reg hf hg ht).2.symm

end DSTriviality.Mink
