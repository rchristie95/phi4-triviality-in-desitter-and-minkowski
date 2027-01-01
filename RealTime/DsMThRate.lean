import RealTime.DsMThPatch

/-!
# The transition rate of a detector, for every mass

`JE m E = ∫ e^{-iEs} GM m s ds`.  `line_shift`: the contour can be moved in the strip.  `rate_eq`: `∫ e^{-iEs} FM m (cosh (s - iε)) ds = e^{εE} e^{-πE} JE m E`.  `JE` is real, even and not negative.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Matrix

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m r : ℝ}

lemma cosh_neg_int {δ : ℝ} (d : 0 < δ) : Integrable fun s : ℝ => Real.cosh s ^ (-δ) := by simpa using rap_int le_rfl d

lemma cosh_neg_lim {δ : ℝ} (d : 0 < δ) : Tendsto (fun T : ℝ => Real.cosh T ^ (-δ)) atTop (𝓝 0) := by
  have t : Tendsto Real.cosh atTop atTop := tendsto_atTop_mono (fun x => (by rw [Real.cosh_eq]; linarith [Real.exp_pos (-x), Real.add_one_le_exp x] : x / 2 ≤ Real.cosh x)) (tendsto_id.atTop_div_const two_pos)
  exact (tendsto_rpow_neg_atTop d).comp t

/-- **The contour can be moved.** -/
lemma line_shift {f : ℂ → ℂ} {y : ℝ} (hy : |y| < Real.pi) (h : DifferentiableOn ℂ f {z | |z.im| < Real.pi}) {C δ : ℝ} (d : 0 < δ) (b : ∀ z : ℂ, |z.im| ≤ |y| → ‖f z‖ ≤ C * Real.cosh z.re ^ (-δ)) :
    Integrable (fun s : ℝ => f (s + y * I)) ∧ ∫ s : ℝ, f (s + y * I) = ∫ s : ℝ, f s := by
  have row : ∀ u : ℝ, |u| ≤ |y| → Integrable fun s : ℝ => f (s + u * I) := fun u hu => by
    have c : Continuous fun s : ℝ => f (s + u * I) := by
      refine h.continuousOn.comp_continuous (by fun_prop) fun s => ?_
      simpa using hu.trans_lt hy
    refine ((cosh_neg_int d).const_mul C).mono' c.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    simpa using b (s + u * I) (by simpa using hu)
  have i1 := row y le_rfl
  have i0 := row 0 (by simp)
  simp only [ofReal_zero, zero_mul, add_zero] at i0
  refine ⟨i1, ?_⟩
  have col : ∀ T : ℝ, ‖∫ u in (0 : ℝ)..y, f (T + u * I)‖ ≤ C * Real.cosh T ^ (-δ) * |y| := fun T => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y) (f := fun u : ℝ => f (T + u * I)) (C := C * Real.cosh T ^ (-δ)) fun u hu => by
      have hu' : |u| ≤ |y| := by
        rcases le_total 0 y with k | k
        · rw [uIoc_of_le k] at hu; rw [abs_of_pos hu.1, abs_of_nonneg k]; exact hu.2
        · rw [uIoc_of_ge k] at hu; rw [abs_of_nonpos hu.2, abs_of_nonpos k]; linarith [hu.1]
      simpa using b (T + u * I) (by simpa using hu')
    simpa using this
  have rect : ∀ T : ℝ, (∫ s in (-T)..T, f s) - (∫ s in (-T)..T, f (s + y * I)) + I * (∫ u in (0 : ℝ)..y, f (T + u * I)) - I * (∫ u in (0 : ℝ)..y, f ((-T : ℝ) + u * I)) = 0 := fun T => by
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (-T : ℝ) (T + y * I) (h.mono fun z hz => by
      have hz := (Complex.mem_reProdIm.1 hz).2
      simp only [ofReal_im, add_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at hz
      have : |z.im| ≤ |y| := by
        rcases le_total 0 y with k | k
        · rw [uIcc_of_le k] at hz; rw [abs_of_nonneg hz.1, abs_of_nonneg k]; exact hz.2
        · rw [uIcc_of_ge k] at hz; rw [abs_of_nonpos hz.2, abs_of_nonpos k]; linarith [hz.1]
      exact this.trans_lt hy)
    simpa using this
  have t0 := intervalIntegral_tendsto_integral i0 tendsto_neg_atTop_atBot tendsto_id
  have t1 := intervalIntegral_tendsto_integral i1 tendsto_neg_atTop_atBot tendsto_id
  have cl : Tendsto (fun T : ℝ => C * Real.cosh T ^ (-δ) * |y|) atTop (𝓝 0) := by simpa using ((cosh_neg_lim d).const_mul C).mul_const |y|
  have v1 : Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..y, f (T + u * I)) atTop (𝓝 0) := squeeze_zero_norm col cl
  have v2 : Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..y, f ((-T : ℝ) + u * I)) atTop (𝓝 0) := squeeze_zero_norm (fun T => by simpa only [Real.cosh_neg] using col (-T)) cl
  have t := ((t0.sub t1).add (v1.const_mul I)).sub (v2.const_mul I)
  simp only [id, rect, mul_zero, add_zero, sub_zero] at t
  exact (sub_eq_zero.1 (tendsto_nhds_unique t tendsto_const_nhds)).symm

/-- The Fourier transform of the two-point function at the distance `iπ`. -/
noncomputable def JE (m E : ℝ) : ℂ := ∫ s : ℝ, cexp (-(I * E * s)) * GM m s

lemma ex_norm (E : ℝ) (z : ℂ) : ‖cexp (-(I * E * z))‖ = Real.exp (E * z.im) := by rw [norm_exp]; congr 1; simp

lemma GM_ex (km : kap m < 3 / 2) (E : ℝ) {y : ℝ} (hy : |y| < Real.pi) : Integrable (fun s : ℝ => cexp (-(I * E * s)) * GM m (s + y * I)) ∧
    ∫ s : ℝ, cexp (-(I * E * s)) * GM m (s + y * I) = Real.exp (-(E * y)) * JE m E := by
  have d0 : 0 < (3 / 2 - kap m) / 2 := by linarith
  obtain ⟨C, C0, hC⟩ := GM_le (m := m) d0.le (by linarith) hy
  obtain ⟨i, v⟩ := line_shift (f := fun z => cexp (-(I * E * z)) * GM m z) hy ((by fun_prop : Differentiable ℂ fun z => cexp (-(I * E * z))).differentiableOn.mul (GM_holo km)) d0
    (C := Real.exp (|E| * |y|) * C) fun z hz => by
      rw [norm_mul, ex_norm, mul_assoc]
      refine mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans ?_)) (hC z hz) (norm_nonneg _) (Real.exp_pos _).le
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have e : ∀ s : ℝ, cexp (-(I * E * s)) * GM m (s + y * I) = Real.exp (-(E * y)) * (cexp (-(I * E * (s + y * I))) * GM m (s + y * I)) := fun s => by
    rw [← mul_assoc, ofReal_exp, ← Complex.exp_add]; congr 2; push_cast; linear_combination (E * y) * I_sq
  simp only [e]
  refine ⟨i.const_mul _, ?_⟩
  rw [integral_const_mul, v]; rfl

/-- **The rate**, as the Fourier transform of the two-point function at `s - iε`. -/
theorem rate_eq (km : kap m < 3 / 2) (E : ℝ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 2 * Real.pi) : Integrable (fun s : ℝ => cexp (-(I * E * s)) * FM m (Complex.cosh (s - I * ε))) ∧
    ∫ s : ℝ, cexp (-(I * E * s)) * FM m (Complex.cosh (s - I * ε)) = Real.exp (ε * E) * (Real.exp (-(Real.pi * E)) * JE m E) := by
  have hy : |Real.pi - ε| < Real.pi := abs_lt.2 ⟨by linarith, by linarith⟩
  have e : ∀ s : ℝ, FM m (Complex.cosh (s - I * ε)) = GM m (s + ((Real.pi - ε : ℝ) : ℂ) * I) := fun s => by
    unfold GM
    rw [show (s : ℂ) + ((Real.pi - ε : ℝ) : ℂ) * I = (s - I * ε) + Real.pi * I by push_cast; ring, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    simp
  simp only [e]
  obtain ⟨i, v⟩ := GM_ex km E hy
  refine ⟨i, ?_⟩
  rw [v, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]; congr 3; ring

lemma JE_even (m E : ℝ) : JE m (-E) = JE m E := by
  unfold JE
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only
  rw [ofReal_neg, ofReal_neg, GM_even]; congr 2; ring

/-! ### The rate is not negative -/

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Positivity of the Fourier transform of a matrix element, with a Gaussian factor. -/
lemma pos_gauss [CompleteSpace K] {u : ℝ → K} (cu : Continuous u) {B : ℝ} (bu : ∀ s, ‖u s‖ ≤ B) {F : ℝ → ℂ} (h : ∀ s t, inner ℂ (u t) (u s) = F (s - t)) (E : ℝ) {b : ℝ} (b0 : 0 < b) :
    ∃ x : ℝ, 0 ≤ x ∧ ∫ s : ℝ, cexp (-(I * E * s)) * F s * Real.exp (-(b / 2) * s ^ 2) = x := by
  have cF : Continuous F := by
    have : F = fun s => inner ℂ (u 0) (u s) := by funext s; rw [h, sub_zero]
    rw [this]; exact continuous_const.inner cu
  have bF : ∀ s, ‖F s‖ ≤ B * B := fun s => by
    have := h s 0; rw [sub_zero] at this; rw [← this]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (bu _) (bu _) (norm_nonneg _) ((norm_nonneg _).trans (bu 0)))
  have gi : Integrable fun s : ℝ => Real.exp (-b * s ^ 2) := integrable_exp_neg_mul_sq b0
  set g : ℝ → ℂ := fun s => cexp (-(I * E * s)) * Real.exp (-b * s ^ 2) with hg
  have cg : Continuous g := by fun_prop
  have ng : ∀ s, ‖g s‖ = Real.exp (-b * s ^ 2) := fun s => by
    rw [hg]; simp only
    rw [norm_mul, ex_norm, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; simp
  have ig : Integrable fun s => g s • u s := by
    refine (gi.mul_const B).mono' (cg.smul cu).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [norm_smul, ng]; exact mul_le_mul_of_nonneg_left (bu s) (Real.exp_pos _).le
  set v := ∫ s, g s • u s with hv
  -- the double integral
  set G : ℝ × ℝ → ℂ := fun z => cexp (-(I * E * z.2)) * F z.2 * Real.exp (-b * ((z.2 + z.1) ^ 2 + z.1 ^ 2)) with hG
  have iG : Integrable G (volume.prod volume) := by
    have q0 : 0 < b / 4 := by linarith
    have i2 := ((integrable_exp_neg_mul_sq q0).mul_prod (integrable_exp_neg_mul_sq q0)).const_mul (B * B)
    refine i2.mono' (by fun_prop : Continuous G).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [hG]; simp only
    rw [norm_mul, norm_mul, ex_norm, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ofReal_im, mul_zero, Real.exp_zero, one_mul, ← Real.exp_add]
    refine mul_le_mul (bF _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le ((norm_nonneg _).trans (bF 0))
    nlinarith [mul_nonneg b0.le (sq_nonneg (3 / 2 * z.2 + 2 * z.1)), mul_nonneg b0.le (sq_nonneg z.1), mul_nonneg b0.le (sq_nonneg z.2)]
  have e1 : inner ℂ v v = ∫ t, ∫ x, G (t, x) := by
    have a : ∀ t, inner ℂ (g t • u t) v = ∫ x, G (t, x) := fun t => by
      rw [hv, ← integral_inner ig, ← integral_add_right_eq_self _ t]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hG, hg]
      rw [inner_smul_left, inner_smul_right, h, add_sub_cancel_right, map_mul, conj_ofReal, ← Complex.exp_conj]
      have : cexp (-(I * E * x)) = cexp (conj (-(I * E * t))) * cexp (-(I * E * (x + t : ℝ))) := by
        rw [← Complex.exp_add]; congr 1; simp only [map_neg, map_mul, conj_I, conj_ofReal]; push_cast; ring
      have k : Real.exp (-b * ((x + t) ^ 2 + t ^ 2)) = Real.exp (-b * t ^ 2) * Real.exp (-b * (x + t) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      rw [this, k, ofReal_mul]; ring
    have c : inner ℂ v v = conj (∫ t, inner ℂ v (g t • u t)) := by rw [integral_inner ig, ← hv, inner_conj_symm]
    rw [c, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun t => by simp only; rw [inner_conj_symm, a])
  have e2 : ∀ x : ℝ, ∫ t : ℝ, G (t, x) = cexp (-(I * E * x)) * F x * Real.exp (-(b / 2) * x ^ 2) * (√(Real.pi / (2 * b)) : ℝ) := fun x => by
    have a : ∀ t : ℝ, G (t, x) = cexp (-(I * E * x)) * F x * Real.exp (-(b / 2) * x ^ 2) * (Real.exp (-(2 * b) * (t + x / 2) ^ 2) : ℝ) := fun t => by
      simp only [hG]
      rw [mul_assoc _ (Real.exp (-(b / 2) * x ^ 2) : ℂ), ← ofReal_mul, ← Real.exp_add]; congr 4; ring
    simp only [a]
    rw [integral_const_mul, integral_complex_ofReal, integral_add_right_eq_self (fun t : ℝ => Real.exp (-(2 * b) * t ^ 2)), integral_gaussian]
  rw [integral_integral_swap iG] at e1
  simp only [e2] at e1
  rw [integral_mul_const, inner_self_eq_norm_sq_to_K] at e1
  have s0 : 0 < √(Real.pi / (2 * b)) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  refine ⟨‖v‖ ^ 2 / √(Real.pi / (2 * b)), by positivity, ?_⟩
  rw [ofReal_div, ofReal_pow, eq_div_iff (ofReal_ne_zero.2 s0.ne')]
  exact e1.symm

lemma boost_cont : Continuous boost := continuous_matrix fun i j => by
  have c1 := Real.continuous_cosh
  have c2 := Real.continuous_sinh
  have c0 : ∀ c : ℝ, Continuous fun _ : ℝ => c := fun c => continuous_const
  fin_cases i <;> fin_cases j
  all_goals first | exact c1 | exact c2 | exact c0 0 | exact c0 1

lemma orbit_cont {W : ℂ → ℂ} {E : Euclid} {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : E.T → K} (P : Particle .dS W 0 E k w U q) (φ : K) :
    Continuous fun s => U (time 1 s) φ := by
  have b : Continuous fun s => time 1 s := boost_cont.congr fun s => (time_one s).symm
  exact (P.U_cont φ).comp (b.subtype_mk fun s => time_isom isom_one s)

/-- **The rate is real and not negative.** -/
theorem JE_nonneg (km : kap m < 3 / 2) (E : ℝ) : ∃ x : ℝ, 0 ≤ x ∧ JE m E = x := by
  have P := particleM (r := 1) km one_pos
  obtain ⟨φ, h⟩ := time_sing P isom_one
  have g := particle_grp P isom_one
  have pos : ∀ b : ℝ, 0 < b → ∃ x : ℝ, 0 ≤ x ∧ ∫ s : ℝ, cexp (-(I * E * s)) * GM m s * Real.exp (-(b / 2) * s ^ 2) = x := fun b hb => by
    refine pos_gauss (u := fun s => UM m (time 1 s) φ) ?_ (B := ‖φ‖) (fun s => ?_) (F := fun s => GM m s) (fun s t => ?_) E hb
    · exact orbit_cont P φ
    · have := g.iso s φ φ
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
      exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast this)).le
    · have a := g.add t (s - t)
      rw [add_sub_cancel] at a
      change inner ℂ (UM m (time 1 t) φ) (UM m (time 1 s) φ) = _
      have a' : UM m (time 1 s) φ = UM m (time 1 t) (UM m (time 1 (s - t)) φ) := congrArg (fun A : Ks m →L[ℂ] Ks m => A φ) a
      rw [a', P.U_unitary _ (time_isom isom_one t), h, ofReal_one, one_mul]
  have lim : Tendsto (fun b : ℝ => ∫ s : ℝ, cexp (-(I * E * s)) * GM m s * Real.exp (-(b / 2) * s ^ 2)) (𝓝[>] 0) (𝓝 (JE m E)) := by
    obtain ⟨i, -⟩ := GM_ex km E (y := 0) (by simpa using Real.pi_pos)
    simp only [ofReal_zero, zero_mul, add_zero] at i
    refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ => ‖cexp (-(I * E * s)) * GM m s‖) (Eventually.of_forall fun b => ?_) ?_ i.norm (ae_of_all _ fun s => ?_)
    · exact i.aestronglyMeasurable.mul (by fun_prop : Continuous fun s : ℝ => (Real.exp (-(b / 2) * s ^ 2) : ℂ)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with b hb
      have hb : 0 < b := hb
      refine ae_of_all _ fun s => ?_
      rw [norm_mul _ (Real.exp _ : ℂ), norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      nlinarith [mul_nonneg hb.le (sq_nonneg s)]
    · have c : Continuous fun b : ℝ => cexp (-(I * E * s)) * GM m s * (Real.exp (-(b / 2) * s ^ 2) : ℂ) := by fun_prop
      have := c.tendsto 0
      simp only [zero_div, neg_zero, zero_mul, Real.exp_zero, ofReal_one, mul_one] at this
      exact this.mono_left nhdsWithin_le_nhds
  have cl : IsClosed ((fun x : ℝ => (x : ℂ)) '' Ici 0) := Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
  obtain ⟨x, hx, e⟩ := cl.mem_of_tendsto lim (by
    filter_upwards [self_mem_nhdsWithin] with b hb
    obtain ⟨x, hx, e⟩ := pos b hb
    exact ⟨x, hx, e.symm⟩)
  exact ⟨x, hx, e.symm⟩

/-- **The rate does not vanish identically**: otherwise the two-point function would vanish. -/
theorem JE_ne (km : kap m < 3 / 2) : ∃ E : ℝ, JE m E ≠ 0 := by
  by_contra k
  push Not at k
  have pi0 := Real.pi_pos
  have i : Integrable fun s : ℝ => GM m s := by simpa using (GM_ex km 0 (y := 0) (by simpa using pi0)).1
  have c : Continuous fun s : ℝ => GM m s := (GM_holo km).continuousOn.comp_continuous continuous_ofReal fun s => by simpa using pi0
  have z : FourierTransform.fourier (fun s : ℝ => GM m s) = fun _ => 0 := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul, ← k (2 * Real.pi * w)]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [smul_eq_mul]
    congr 2; push_cast; ring
  have inv := c.fourierInv_fourier_eq i (by rw [z]; exact integrable_zero _ _ _)
  have v : ∀ s : ℝ, GM m s = 0 := fun s => by
    have := congrFun inv s
    rw [z, Real.fourierInv_eq] at this
    rw [← this]; simp
  -- the identity theorem in the strip
  have o : IsOpen {z : ℂ | |z.im| < Real.pi} := isOpen_lt (by fun_prop) continuous_const
  have cv : Convex ℝ {z : ℂ | |z.im| < Real.pi} := by
    have : {z : ℂ | |z.im| < Real.pi} = Complex.imLm ⁻¹' Ioo (-Real.pi) Real.pi := by ext z; simp [abs_lt]
    rw [this]; exact (convex_Ioo _ _).linear_preimage _
  have m0 : (0 : ℂ) ∈ {z : ℂ | |z.im| < Real.pi} := by simpa using pi0
  have t : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ofReal_ne_zero.2 hx
  have eq := ((GM_holo km).analyticOnNhd o).eqOn_zero_of_preconnected_of_frequently_eq_zero cv.isPreconnected m0 (t.frequently (Eventually.frequently (Eventually.of_forall v)))
  obtain ⟨y, h, h0, h1⟩ := (((GM_top km).eventually (eventually_gt_atTop 0)).and (Ioo_mem_nhdsLT pi0)).exists
  have a := GM_axis m h0 h1
  rw [eq (show I * (y : ℂ) ∈ {z : ℂ | |z.im| < Real.pi} by simpa [abs_of_pos h0] using h1)] at a
  have : (FM m (-Real.cos y : ℝ)).re = 0 := ofReal_eq_zero.1 a.symm
  linarith

end RealTime.DsM.Th
