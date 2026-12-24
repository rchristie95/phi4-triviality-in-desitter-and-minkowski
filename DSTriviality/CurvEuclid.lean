module

public import DSTriviality.CurvFock

/-!
# The Euclidean points

Vectors smeared over points at positive Euclidean time (`Qv`), and the proof that these points are enough: a vector that is orthogonal to the vectors of all points of the open
half-sphere (`sphere_orth`), or of the quarter-space `x₀ > 0`, `x₃ > 0` (`half_orth`), vanishes.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Matrix

namespace DSTriviality.Mink

open FlatTriviality

/-! ### Smeared vectors -/

section smear

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] {ν : Measure Y} [SFinite ν]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Continuous functions with compact support in the set `O`. -/
def Tst (O : Set Y) (f : Y → ℝ) : Prop := Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ O

/-- The vector smeared with `f`. -/
noncomputable def Qv (ν : Measure Y) (κ : Y → K) (f : Y → ℝ) : K := ∫ y, (f y : ℂ) • κ y ∂ν

variable {O : Set Y} {κ : Y → K}

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [CompleteSpace K] in
lemma smear_cont (o : IsOpen O) (c : ContinuousOn κ O) {f : Y → ℝ} (h : Tst O f) : Continuous fun y => (f y : ℂ) • κ y := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ tsupport f
  · exact (Complex.continuous_ofReal.comp h.1).continuousAt.smul (c.continuousAt (o.mem_nhds (h.2.2 hy)))
  · have : (fun y => (f y : ℂ) • κ y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hy] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero, zero_smul]
    exact continuousAt_const.congr this.symm

omit [SFinite ν] [CompleteSpace K] in
lemma smear_int (o : IsOpen O) (fin : ∀ C, IsCompact C → C ⊆ O → ν C < ⊤) (c : ContinuousOn κ O) {f : Y → ℝ} (h : Tst O f) : Integrable (fun y => (f y : ℂ) • κ y) ν := by
  have cc := smear_cont o c h
  have hm : MeasurableSet (tsupport f) := (isClosed_tsupport f).measurableSet
  have a : IntegrableOn (fun y => (f y : ℂ) • κ y) (tsupport f) ν := by
    obtain ⟨C, hC⟩ := h.2.1.isCompact.exists_bound_of_continuousOn cc.continuousOn
    exact Measure.integrableOn_of_bounded (fin _ h.2.1.isCompact h.2.2).ne cc.aestronglyMeasurable (M := C) ((ae_restrict_iff' hm).2 (ae_of_all _ hC))
  refine (integrableOn_iff_integrable_of_support_subset fun y hy => ?_).1 a
  refine subset_tsupport f fun k => hy ?_
  simp only [k, Complex.ofReal_zero, zero_smul]

omit [SFinite ν] in
lemma Qv_ip (o : IsOpen O) (fin : ∀ C, IsCompact C → C ⊆ O → ν C < ⊤) (c : ContinuousOn κ O) {f : Y → ℝ} (h : Tst O f) (x : K) : inner ℂ x (Qv ν κ f) = ∫ y, (f y : ℂ) * inner ℂ x (κ y) ∂ν := by
  unfold Qv
  rw [← integral_inner (smear_int o fin c h)]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [inner_smul_right])

omit [SFinite ν] in
lemma Qv_add (o : IsOpen O) (fin : ∀ C, IsCompact C → C ⊆ O → ν C < ⊤) (c : ContinuousOn κ O) {f g : Y → ℝ} (h : Tst O f) (h' : Tst O g) : Qv ν κ (f + g) = Qv ν κ f + Qv ν κ g := by
  unfold Qv
  rw [← integral_add (smear_int o fin c h) (smear_int o fin c h')]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [Pi.add_apply, Complex.ofReal_add, add_smul])

omit [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [SFinite ν] in
lemma Qv_smul (t : ℝ) (f : Y → ℝ) : Qv ν κ (t • f) = (t : ℂ) • Qv ν κ f := by
  unfold Qv
  rw [← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul])

/-- Inner products as double integrals. -/
lemma Qv_ip2 (o : IsOpen O) (fin : ∀ C, IsCompact C → C ⊆ O → ν C < ⊤) (c : ContinuousOn κ O) {f g : Y → ℝ} (h : Tst O f) (h' : Tst O g) :
    inner ℂ (Qv ν κ f) (Qv ν κ g) = ∫ z : Y × Y, ((f z.1 * g z.2 : ℝ) : ℂ) * inner ℂ (κ z.1) (κ z.2) ∂ν.prod ν := by
  have If := smear_int o fin c h
  have Ig := smear_int o fin c h'
  have e : ∀ z : Y × Y, ((f z.1 * g z.2 : ℝ) : ℂ) * inner ℂ (κ z.1) (κ z.2) = inner ℂ ((f z.1 : ℂ) • κ z.1) ((g z.2 : ℂ) • κ z.2) := fun z => by
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]; push_cast; ring
  have I : Integrable (fun z : Y × Y => inner ℂ ((f z.1 : ℂ) • κ z.1) ((g z.2 : ℂ) • κ z.2)) (ν.prod ν) := by
    refine (If.norm.mul_prod Ig.norm).mono' ?_ (ae_of_all _ fun z => norm_inner_le_norm _ _)
    exact (((smear_cont o c h).comp continuous_fst).inner ((smear_cont o c h').comp continuous_snd)).aestronglyMeasurable
  simp only [e]
  rw [integral_prod _ I, ← inner_conj_symm, Qv_ip o fin c h, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [integral_inner Ig, inner_smul_left, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, inner_conj_symm]; rfl

variable [LocallyCompactSpace Y] [T2Space Y]

omit [SFinite ν] in
/-- Test functions detect all points. -/
lemma Qv_orth (o : IsOpen O) (fin : ∀ C, IsCompact C → C ⊆ O → ν C < ⊤) (pos : ∀ V, IsOpen V → V ⊆ O → V.Nonempty → ν V ≠ 0) (c : ContinuousOn κ O) {ψ : K}
    (h : ∀ f, Tst O f → inner ℂ ψ (Qv ν κ f) = 0) {y : Y} (hy : y ∈ O) : inner ℂ ψ (κ y) = 0 := by
  obtain ⟨C, Cc, yC, CO⟩ := exists_compact_subset o hy
  obtain ⟨χ, χ1, χ0, χc, χr⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := y)) (isOpen_interior (s := C)).isClosed_compl (Set.disjoint_compl_right_iff_subset.2 (by simpa using yC))
  have χs : tsupport χ ⊆ O := by
    refine (closure_minimal (fun z hz => ?_) Cc.isClosed).trans CO
    by_contra k; exact hz (χ0 fun h => k (interior_subset h))
  set F : Y → ℂ := fun z => inner ℂ ψ (κ z) with hF
  have Fc : ContinuousOn F O := continuousOn_const.inner c
  -- the real functions `χ G`, `G` the real or imaginary part
  have key : ∀ L : ℂ → ℝ, Continuous L → L 0 = 0 → (∀ (r : ℝ) z, L (r * z) = r * L z) → (∀ f, Tst O f → ∫ z, f z * L (F z) ∂ν = 0) → L (F y) = 0 := fun L Lc L0 Ls hL => by
    have T1 : Tst O fun z => χ z * L (F z) := by
      have s1 : tsupport (fun z => χ z * L (F z)) ⊆ tsupport χ := closure_mono fun z hz => left_ne_zero_of_mul hz
      refine ⟨?_, χc.mono fun z hz => left_ne_zero_of_mul hz, s1.trans χs⟩
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hz : z ∈ tsupport χ
      · exact χ.continuous.continuousAt.mul (Lc.continuousAt.comp (Fc.continuousAt (o.mem_nhds (χs hz))))
      · have : (fun z => χ z * L (F z)) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with x hx
          rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
        exact continuousAt_const.congr this.symm
    have g := hL _ T1
    have nn : ∀ z, 0 ≤ χ z * L (F z) * L (F z) := fun z => by rw [mul_assoc]; exact mul_nonneg (χr z).1 (mul_self_nonneg _)
    have I : Integrable (fun z => χ z * L (F z) * L (F z)) ν := by
      have T2 := smear_int (K := ℂ) (κ := fun z => (L (F z) : ℂ)) o fin (Complex.continuous_ofReal.comp_continuousOn (Lc.comp_continuousOn Fc)) T1
      refine T2.re.congr (ae_of_all _ fun z => ?_)
      simp [← Complex.ofReal_mul]
    have z := (integral_eq_zero_iff_of_nonneg nn I).1 g
    by_contra k
    set V : Set Y := O ∩ {z | L (F z) ≠ 0 ∧ χ z ≠ 0} with hV
    have Vo : IsOpen V := by
      have : V = (O ∩ (fun z => L (F z)) ⁻¹' {0}ᶜ) ∩ χ ⁻¹' {0}ᶜ := by ext z; simp [hV, and_assoc]
      rw [this]
      exact ((Lc.comp_continuousOn Fc).isOpen_inter_preimage o isOpen_compl_singleton).inter (isOpen_compl_singleton.preimage χ.continuous)
    refine pos V Vo Set.inter_subset_left ⟨y, hy, k, by rw [χ1 rfl]; exact one_ne_zero⟩ (measure_mono_null (fun z hz => ?_) z)
    exact mul_ne_zero (mul_ne_zero hz.2.2 hz.2.1) hz.2.1
  have Hz : ∀ f, Tst O f → ∫ z, (f z : ℂ) * F z ∂ν = 0 ∧ Integrable (fun z => (f z : ℂ) * F z) ν := fun f hf => by
    refine ⟨by rw [← Qv_ip o fin c hf]; exact h f hf, ?_⟩
    exact smear_int (K := ℂ) o fin Fc hf
  refine Complex.ext ?_ ?_
  · refine key Complex.re Complex.continuous_re Complex.zero_re (fun r z => by simp) fun f hf => ?_
    have := congrArg Complex.re (Hz f hf).1
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ (Hz f hf).2] at this
    simpa using this
  · refine key Complex.im Complex.continuous_im Complex.zero_im (fun r z => by simp) fun f hf => ?_
    have := congrArg Complex.im (Hz f hf).1
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ (Hz f hf).2] at this
    simpa using this

end smear

/-! ### The identity theorem -/

/-- A holomorphic function on a convex open set that vanishes on a small segment vanishes. -/
lemma ident {Ω : Set ℂ} (o : IsOpen Ω) (v : Convex ℝ Ω) {F : ℂ → ℂ} (d : DifferentiableOn ℂ F Ω) {z0 e : ℂ} (h0 : z0 ∈ Ω) (e0 : e ≠ 0) (h : ∀ᶠ t : ℝ in 𝓝 0, F (z0 + t * e) = 0) :
    ∀ z ∈ Ω, F z = 0 := by
  have an := d.analyticOnNhd o
  refine an.eqOn_zero_of_preconnected_of_frequently_eq_zero v.isPreconnected h0 ?_
  have t : Tendsto (fun t : ℝ => z0 + t * e) (𝓝[≠] 0) (𝓝[≠] z0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => z0 + t * e := by fun_prop
      have := this.tendsto 0
      rw [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs k
      have : (s : ℂ) * e = 0 := by simpa using k
      exact hs (by simpa [e0] using this)
  exact t.frequently (h.filter_mono nhdsWithin_le_nhds).frequently

/-! ### The quarter-space -/

/-- Points `(i x₀, x₁, x₂, x₃)` with `x₀ > 0` and `x₃ > 0` are enough. -/
theorem half_orth {ψ : OneP} (h : ∀ x : Fin 4 → ℝ, 0 < x 0 → 0 < x 3 → inner ℂ ψ (kpt ![Complex.I * x 0, x 1, x 2, x 3]) = 0) : ψ = 0 := by
  refine kpt_total' fun x => ?_
  rw [← inner_conj_symm, map_eq_zero]
  have o : IsOpen {z : ℂ | -1 < z.im ∧ z.im < 1} := (isOpen_lt continuous_const Complex.continuous_im).and (isOpen_lt Complex.continuous_im continuous_const)
  have v : Convex ℝ {z : ℂ | -1 < z.im ∧ z.im < 1} := (convex_halfSpace_im_gt (-1)).inter (convex_halfSpace_im_lt 1)
  have t : ∀ z ∈ {z : ℂ | -1 < z.im ∧ z.im < 1}, Tb ![Complex.I, (x 0 : ℂ), x 1, z] := fun z hz => by
    unfold Tb spi sp
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val, Complex.ofReal_im, Real.norm_eq_abs, abs_zero, sq_abs, Complex.I_im]
    rw [Real.sqrt_lt' one_pos]; nlinarith [hz.1, hz.2]
  have d := kpt_holo ψ o (w := fun z => ![Complex.I, (x 0 : ℂ), x 1, z]) t fun i => by
    fin_cases i
    · exact differentiableOn_const _
    · exact differentiableOn_const _
    · exact differentiableOn_const _
    · exact differentiableOn_id
  refine ident o v d (z0 := 1) (e := 1) (by simp) one_ne_zero ?_ (x 2 : ℂ) (by simp)
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
  have := h ![1, x 0, x 1, 1 + s] (by simp) (by simp; linarith)
  simpa using this

/-! ### The half-sphere -/

/-- The point of the half-sphere with the Minkowski coordinates `e^{ia} y`, for `y₀ > 0` and `y₀² - y₁² - y₂² - y₃² = 1`, is `(sin a, -y₁, -y₂, -y₃, -cos a)/y₀`. -/
theorem sphere_orth {ψ : OneP} (h : ∀ (a : ℝ) (y : Fin 4 → ℝ), 0 < a → a < Real.pi → 0 < y 0 → y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 = 1 → inner ℂ ψ (kpt fun i => Complex.exp (Complex.I * a) * y i) = 0) :
    ψ = 0 := by
  have pi0 := Real.pi_pos
  -- all points `i r y`
  have A : ∀ y : Fin 4 → ℝ, 0 < y 0 → y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 < y 0 ^ 2 → inner ℂ ψ (kpt fun i => Complex.I * y i) = 0 := fun y y0 hy => by
    set r : ℝ := √(y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) with hr
    have r0 : 0 < r := Real.sqrt_pos.2 (by linarith)
    have r2 : r ^ 2 = y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 := Real.sq_sqrt (by linarith)
    set u : Fin 4 → ℝ := fun i => y i / r with hu
    have u0 : 0 < u 0 := div_pos y0 r0
    have u1 : u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2 - u 3 ^ 2 = 1 := by
      simp only [hu, div_pow, ← sub_div]; rw [← r2]; exact div_self (by positivity)
    have o : IsOpen {z : ℂ | 0 < z.re ∧ z.re < Real.pi} := (isOpen_lt continuous_const Complex.continuous_re).and (isOpen_lt Complex.continuous_re continuous_const)
    have v : Convex ℝ {z : ℂ | 0 < z.re ∧ z.re < Real.pi} := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)
    have t : ∀ z ∈ {z : ℂ | 0 < z.re ∧ z.re < Real.pi}, Tb fun i => Complex.exp (Complex.I * z) * u i := fun z hz => by
      set c := (Complex.exp (Complex.I * z)).im with hc
      have c0 : 0 < c := by
        rw [hc, Complex.exp_im]
        have : (Complex.I * z).im = z.re := by simp
        rw [this]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
      have e : ∀ i, (Complex.exp (Complex.I * z) * u i).im = c * u i := fun i => by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      unfold Tb spi sp
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val, e, Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_lt' (mul_pos c0 u0)]
      have : 0 < c ^ 2 := by positivity
      nlinarith
    have d := kpt_holo ψ o (w := fun z i => Complex.exp (Complex.I * z) * u i) t fun i => by fun_prop
    have g := ident o v d (z0 := (Real.pi / 2 : ℝ)) (e := 1) ⟨by simp; positivity, by simp; linarith⟩ one_ne_zero (by
      filter_upwards [lt_mem_nhds (show (-(Real.pi / 2) : ℝ) < 0 by linarith), gt_mem_nhds (show (0 : ℝ) < Real.pi / 2 by linarith)] with s h1 h2
      have := h (Real.pi / 2 + s) u (by linarith) (by linarith) u0 u1
      simpa using this) ((Real.pi / 2 : ℝ) - Complex.I * (Real.log r : ℝ)) ⟨by simp; positivity, by simp; linarith⟩
    have ex : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) - Complex.I * (Real.log r : ℝ))) = Complex.I * r := by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) - Complex.I * (Real.log r : ℝ)) = (Real.log r : ℝ) + Real.pi / 2 * Complex.I by push_cast; linear_combination (-(Real.log r : ℂ)) * Complex.I_sq,
        Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log r0, Complex.exp_pi_div_two_mul_I, mul_comm]
    rw [ex] at g
    convert g using 4 with i
    have : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
    simp only [hu]; push_cast; field_simp
  refine kpt_total' fun x => ?_
  rw [← inner_conj_symm, map_eq_zero]
  set B : ℝ := (1 + ‖x‖ ^ 2) with hB
  have B1 : 1 ≤ B := by rw [hB]; nlinarith [sq_nonneg ‖x‖]
  have n2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  -- `s² |x|² < 1` for `|s| < 1/B`
  have small : ∀ s : ℝ, |s| < B⁻¹ → (s * x 0) ^ 2 + (s * x 1) ^ 2 + (s * x 2) ^ 2 < 1 := fun s hs => by
    have a : |s| * B < 1 := by
      calc |s| * B < B⁻¹ * B := mul_lt_mul_of_pos_right hs (by linarith)
        _ = 1 := inv_mul_cancel₀ (by linarith)
    have b : (|s| * B) ^ 2 < 1 := (sq_lt_one_iff₀ (by positivity)).2 a
    rw [mul_pow, sq_abs] at b
    have c : ‖x‖ ^ 2 ≤ B ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left c (sq_nonneg s)
    rw [n2] at this; nlinarith
  have o : IsOpen {z : ℂ | -B⁻¹ < z.im ∧ z.im < B⁻¹} := (isOpen_lt continuous_const Complex.continuous_im).and (isOpen_lt Complex.continuous_im continuous_const)
  have v : Convex ℝ {z : ℂ | -B⁻¹ < z.im ∧ z.im < B⁻¹} := (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  have t : ∀ z ∈ {z : ℂ | -B⁻¹ < z.im ∧ z.im < B⁻¹}, Tb ![Complex.I, z * x 0, z * x 1, z * x 2] := fun z hz => by
    unfold Tb spi sp
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, Real.norm_eq_abs, sq_abs, Complex.I_im]
    rw [Real.sqrt_lt' one_pos, one_pow]; exact small _ (abs_lt.2 hz)
  have d := kpt_holo ψ o (w := fun z => ![Complex.I, z * x 0, z * x 1, z * x 2]) t fun i => by
    fin_cases i
    · exact differentiableOn_const _
    · exact differentiableOn_id.mul_const _
    · exact differentiableOn_id.mul_const _
    · exact differentiableOn_id.mul_const _
  have B0 : 0 < B⁻¹ := by positivity
  have g := ident o v d (z0 := 0) (e := Complex.I) (by simpa using B0) Complex.I_ne_zero (by
    filter_upwards [lt_mem_nhds (neg_lt_zero.2 B0), gt_mem_nhds B0] with s h1 h2
    have := A ![1, s * x 0, s * x 1, s * x 2] (by simp) (by simpa using small s (abs_lt.2 ⟨h1, h2⟩))
    convert this using 4 with i
    fin_cases i <;> simp <;> ring) 1 (by simpa using B0)
  simpa using g

end DSTriviality.Mink
