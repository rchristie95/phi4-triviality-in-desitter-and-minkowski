module

public import DSTriviality.StatementSphere

/-!
# The sphere `S⁴` in the stereographic chart

`W y = 2/(1 + |y|²)` and `st y` is the point of the unit sphere of `ℝ⁵` with stereographic coordinates `y`.
`|st y - st z|² = W(y) W(z) |y - z|²` (`st_dist`), and the surface measure of the sphere is `W⁴ dy` (`st_map`).
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal Pointwise

namespace DSTriviality.S4

/-- `ℝ⁵` with its Euclidean norm. -/
abbrev E5 := EuclideanSpace ℝ (Fin 5)

/-- The conformal factor. -/
noncomputable def W (y : Fin 4 → ℝ) : ℝ := 2 / (1 + ∑ i, y i ^ 2)

/-- The point with stereographic coordinates `y`. -/
noncomputable def st (y : Fin 4 → ℝ) : E5 := !₂[W y - 1, W y * y 0, W y * y 1, W y * y 2, W y * y 3]

lemma den_pos (y : Fin 4 → ℝ) : 0 < 1 + ∑ i, y i ^ 2 := by positivity

lemma W_pos (y : Fin 4 → ℝ) : 0 < W y := by unfold W; positivity

lemma W_two (y : Fin 4 → ℝ) : W y ≤ 2 := by
  unfold W
  exact div_le_self zero_le_two (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))

lemma W_den (y : Fin 4 → ℝ) : W y * (1 + ∑ i, y i ^ 2) = 2 := div_mul_cancel₀ _ (den_pos y).ne'

lemma W_cont : Continuous W := by 
  have : Continuous fun y : Fin 4 → ℝ => 1 + ∑ i, y i ^ 2 := by fun_prop
  exact continuous_const.div this fun y => (den_pos y).ne'

lemma st_cont : Continuous st := by
  have := W_cont
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

lemma st_norm (y : Fin 4 → ℝ) : ‖st y‖ = 1 := by
  have h := W_den y
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [st, Fin.sum_univ_five, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at h ⊢
  simp
  linear_combination W y * h

lemma st_dist (y z : Fin 4 → ℝ) : ‖st y - st z‖ ^ 2 = W y * W z * ∑ i, (y i - z i) ^ 2 := by
  have h := W_den y
  have k := W_den z
  rw [EuclideanSpace.norm_sq_eq]
  simp only [st, Fin.sum_univ_five, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, PiLp.sub_apply] at h k ⊢
  simp
  linear_combination (W y - W z) * h - (W y - W z) * k

/-- The point with coordinates `y`, as an element of the sphere. -/
noncomputable def sp (y : Fin 4 → ℝ) : Metric.sphere (0 : E5) 1 := ⟨st y, by simp [st_norm]⟩

lemma sp_cont : Continuous sp := st_cont.subtype_mk _

/-- The point that has no coordinates. -/
noncomputable def pole : E5 := !₂[-1, 0, 0, 0, 0]

lemma st_0 (y : Fin 4 → ℝ) : st y 0 = W y - 1 := rfl

lemma st_s (y : Fin 4 → ℝ) (i : Fin 4) : st y i.succ = W y * y i := by fin_cases i <;> rfl

lemma st_inj : Function.Injective st := fun y z h => by
  have a : W y = W z := by
    have := congrArg (fun v : E5 => v 0) h
    simp only [st_0] at this; linarith
  ext i
  have b := congrArg (fun v : E5 => v i.succ) h
  simp only [st_s, a] at b
  exact mul_left_cancel₀ (W_pos z).ne' b

lemma st_surj {p : E5} (hp : ‖p‖ = 1) (h : p ≠ pole) : ∃ y, st y = p := by
  have n : p 0 ^ 2 + ∑ i : Fin 4, p i.succ ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq p
    rw [hp, Fin.sum_univ_succ] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    linarith
  have p0 : 0 < 1 + p 0 := by
    have a : p 0 ^ 2 ≤ 1 := by linarith [sum_nonneg fun (i : Fin 4) (_ : i ∈ univ) => sq_nonneg (p i.succ)]
    have b := (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith) : |p 0| ≤ 1)).1
    refine lt_of_le_of_ne (by linarith) fun k => h ?_
    have c : p 0 = -1 := by linarith
    have d : ∑ i : Fin 4, p i.succ ^ 2 = 0 := by rw [c] at n; linarith
    have e := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 d
    ext i
    refine Fin.cases c (fun j => ?_) i
    have := pow_eq_zero_iff two_ne_zero |>.1 (e j (mem_univ _))
    rw [this]; fin_cases j <;> rfl
  have w : W (fun i => p i.succ / (1 + p 0)) = 1 + p 0 := by
    unfold W
    simp only [div_pow]
    rw [← sum_div, div_eq_iff (by positivity)]
    field_simp
    linarith
  refine ⟨fun i => p i.succ / (1 + p 0), ?_⟩
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [st_0, w]; ring
  · rw [st_s, w]; field_simp

/-! ### The surface measure -/

/-- `(r, y) ↦ r st(y)`. -/
noncomputable def ray (v : E5) : E5 := v 0 • st fun i => v i.succ

/-- The derivative of `ray`. -/
noncomputable def rayN (r w : ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![w - 1, -(r * w ^ 2 * y 0), -(r * w ^ 2 * y 1), -(r * w ^ 2 * y 2), -(r * w ^ 2 * y 3);
    w * y 0, r * (w - w ^ 2 * y 0 * y 0), -(r * w ^ 2 * y 0 * y 1), -(r * w ^ 2 * y 0 * y 2), -(r * w ^ 2 * y 0 * y 3);
    w * y 1, -(r * w ^ 2 * y 1 * y 0), r * (w - w ^ 2 * y 1 * y 1), -(r * w ^ 2 * y 1 * y 2), -(r * w ^ 2 * y 1 * y 3);
    w * y 2, -(r * w ^ 2 * y 2 * y 0), -(r * w ^ 2 * y 2 * y 1), r * (w - w ^ 2 * y 2 * y 2), -(r * w ^ 2 * y 2 * y 3);
    w * y 3, -(r * w ^ 2 * y 3 * y 0), -(r * w ^ 2 * y 3 * y 1), -(r * w ^ 2 * y 3 * y 2), r * (w - w ^ 2 * y 3 * y 3)]

/-- The derivative of `ray` at `v`. -/
noncomputable def rayM (v : E5) : Matrix (Fin 5) (Fin 5) ℝ := rayN (v 0) (W fun i => v i.succ) fun i => v i.succ

lemma rayN_gram (r : ℝ) {w : ℝ} {y : Fin 4 → ℝ} (h : w * (1 + ∑ i, y i ^ 2) = 2) : (rayN r w y).transpose * rayN r w y =
    Matrix.diagonal ![1, (r * w) ^ 2, (r * w) ^ 2, (r * w) ^ 2, (r * w) ^ 2] := by
  rw [Fin.sum_univ_four] at h
  unfold rayN
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]
  · linear_combination w * h
  · linear_combination (-r * w ^ 2 * y 0) * h
  · linear_combination (-r * w ^ 2 * y 1) * h
  · linear_combination (-r * w ^ 2 * y 2) * h
  · linear_combination (-r * w ^ 2 * y 3) * h
  · linear_combination (-r * w ^ 2 * y 0) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 0 * y 0) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 0 * y 1) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 0 * y 2) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 0 * y 3) * h
  · linear_combination (-r * w ^ 2 * y 1) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 1 * y 0) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 1 * y 1) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 1 * y 2) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 1 * y 3) * h
  · linear_combination (-r * w ^ 2 * y 2) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 2 * y 0) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 2 * y 1) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 2 * y 2) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 2 * y 3) * h
  · linear_combination (-r * w ^ 2 * y 3) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 3 * y 0) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 3 * y 1) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 3 * y 2) * h
  · linear_combination (r ^ 2 * w ^ 3 * y 3 * y 3) * h

lemma rayM_det {v : E5} (hv : 0 < v 0) : |(rayM v).det| = v 0 ^ 4 * W (fun i => v i.succ) ^ 4 := by
  have h := congrArg Matrix.det (rayN_gram (v 0) (W_den fun i => v i.succ))
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_five] at h
  change (rayM v).det * (rayM v).det = _ at h
  simp at h
  have w := W_pos fun i => v i.succ
  rw [← abs_of_pos (by positivity : 0 < v 0 ^ 4 * W (fun i => v i.succ) ^ 4), ← sq_eq_sq_iff_abs_eq_abs, sq, h]
  ring

/-- The derivative as a linear map. -/
noncomputable def rayD (v : E5) : E5 →L[ℝ] E5 := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (rayM v))

lemma rayD_det (v : E5) : (rayD v).det = (rayM v).det := by
  unfold rayD ContinuousLinearMap.det
  rw [LinearMap.coe_toContinuousLinearMap, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

lemma rayD_apply (v u : E5) (i : Fin 5) : rayD v u i = ∑ j, rayM v i j * u j := rfl

lemma W_deriv {y y' : Fin 4 → ℝ} : HasDerivAt (fun s : ℝ => W (y + s • y')) (-(W y ^ 2 * ∑ i, y i * y' i)) 0 := by
  have a : HasDerivAt (fun s : ℝ => 1 + ∑ i, (y + s • y') i ^ 2) (∑ i, 2 * (y i * y' i)) 0 := by
    refine (HasDerivAt.fun_sum fun i _ => ?_).const_add 1
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (y' i)).const_add (y i)).pow 2
    refine this.congr_deriv ?_
    simp [mul_assoc]
  have b := a.inv (by simpa using (den_pos y).ne')
  have c := b.const_mul 2
  refine (c.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · unfold W; simp only [zero_smul, add_zero]; rw [← mul_sum]; have := (den_pos y).ne'; field_simp
  · change W _ = _; unfold W; rw [div_eq_mul_inv]; rfl

lemma W_smooth : ContDiff ℝ ⊤ W := by unfold W; exact contDiff_const.div (by fun_prop) fun y => (den_pos y).ne'

lemma ray_deriv (v : E5) : HasFDerivAt ray (rayD v) v := by
  have d : DifferentiableAt ℝ ray v := by
    have w : Differentiable ℝ W := W_smooth.differentiable (by simp)
    have k : DifferentiableAt ℝ (fun v : E5 => W fun i => v i.succ) v := DifferentiableAt.comp v (g := W) (f := fun v : E5 => fun i : Fin 4 => v i.succ) w.differentiableAt (differentiableAt_pi.2 fun i => by fun_prop)
    refine DifferentiableAt.smul (f := fun v : E5 => st fun i => v i.succ) (by fun_prop : DifferentiableAt ℝ (fun v : E5 => v 0) v) ?_
    rw [differentiableAt_euclidean]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [st_0]; fun_prop
    · simp only [st_s]; fun_prop
  have e : fderiv ℝ ray v = rayD v := by
    ext1 u
    have l : HasDerivAt (fun s : ℝ => ray (v + s • u)) (fderiv ℝ ray v u) 0 := by
      have a : HasDerivAt (fun s : ℝ => v + s • u) u 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
      have b : HasFDerivAt ray (fderiv ℝ ray v) (v + (0 : ℝ) • u) := by simpa using d.hasFDerivAt
      exact b.comp_hasDerivAt 0 a
    have w := W_deriv (y := fun i => v i.succ) (y' := fun i => u i.succ)
    have r : HasDerivAt (fun s : ℝ => v 0 + s * u 0) (u 0) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u 0)).const_add (v 0)
    have c : ∀ i, HasDerivAt (fun s : ℝ => ray (v + s • u) i) (fderiv ℝ ray v u i) 0 := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 l
    ext i
    refine (c i).unique ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · have := r.mul (w.sub_const 1)
      refine this.congr_deriv ?_
      simp [rayD_apply, rayM, rayN, Fin.sum_univ_five, Fin.sum_univ_four]
      ring
    · have z : HasDerivAt (fun s : ℝ => v j.succ + s * u j.succ) (u j.succ) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u j.succ)).const_add (v j.succ)
      have := r.mul (w.mul z)
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      · fin_cases j <;> simp [rayD_apply, rayM, rayN, Fin.sum_univ_five, Fin.sum_univ_four] <;> ring
      · change ray (v + s • u) j.succ = _
        unfold ray
        rw [PiLp.smul_apply, st_s]; rfl
  rw [← e]; exact d.hasFDerivAt

/-- Coordinates of `ℝ⁵` as a pair. -/
lemma pair_mp : MeasurePreserving (fun v : E5 => (v 0, fun i : Fin 4 => v i.succ)) volume ((volume : Measure ℝ).prod volume) :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) 0).comp (PiLp.volume_preserving_ofLp (Fin 5))

lemma ray_line : volume {v : E5 | ∃ r : ℝ, v = r • pole} = 0 := by
  have := Measure.addHaar_submodule (volume : Measure E5) (Submodule.span ℝ {pole}) (fun h => by
    have a := finrank_span_singleton (K := ℝ) (v := pole) (fun k => by
      have := congrArg (fun v : E5 => v 0) k
      simp [pole] at this)
    rw [h, finrank_top] at a
    simp at a)
  refine measure_mono_null (fun v ⟨r, hr⟩ => ?_) this
  exact Submodule.mem_span_singleton.2 ⟨r, hr.symm⟩

/-- **The surface measure of the sphere in the chart.** -/
theorem st_map : (volume.withDensity fun y => ENNReal.ofReal (W y ^ 4)).map sp = (volume : Measure E5).toSphere := by
  have wm : Measurable fun y => ENNReal.ofReal (W y ^ 4) := (W_cont.pow 4).measurable.ennreal_ofReal
  refine Measure.ext fun s hs => ?_
  have ms : MeasurableSet (sp ⁻¹' s) := sp_cont.measurable hs
  rw [Measure.map_apply sp_cont.measurable hs, withDensity_apply _ ms, Measure.toSphere_apply' _ hs]
  set B : Set (ℝ × (Fin 4 → ℝ)) := Set.Ioo 0 1 ×ˢ (sp ⁻¹' s) with hB
  have mB : MeasurableSet B := measurableSet_Ioo.prod ms
  set A : Set E5 := (fun v : E5 => (v 0, fun i : Fin 4 => v i.succ)) ⁻¹' B with hA
  have mA : MeasurableSet A := pair_mp.measurable mB
  have inj : Set.InjOn ray A := fun u hu v hv h => by
    have u0 : 0 < u 0 := hu.1.1
    have v0 : 0 < v 0 := hv.1.1
    have n := congrArg norm h
    unfold ray at n h
    rw [norm_smul, norm_smul, st_norm, st_norm, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos u0, abs_of_pos v0] at n
    rw [n] at h
    have k := st_inj (smul_right_injective E5 v0.ne' h)
    ext i
    exact Fin.cases n (fun j => congrFun k j) i
  have im : volume (Set.Ioo (0 : ℝ) 1 • ((↑) '' s : Set E5)) = volume (ray '' A) := by
    refine measure_congr (ae_eq_set.2 ⟨measure_mono_null ?_ ray_line, ?_⟩)
    · rintro _ ⟨⟨r, hr, _, ⟨p, hp, rfl⟩, rfl⟩, hn⟩
      by_cases h : (p : E5) = pole
      · exact ⟨r, by rw [← h]⟩
      · obtain ⟨y, hy⟩ := st_surj (by simpa using p.2) h
        refine absurd ⟨WithLp.toLp 2 (Fin.cons r y), ⟨hr, ?_⟩, ?_⟩ hn
        · have : sp y = p := Subtype.ext hy
          change sp y ∈ s
          rwa [this]
        · change r • st y = r • (p : E5)
          rw [hy]
    · rw [Set.diff_eq_empty.2, measure_empty]
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨v 0, hv.1, _, ⟨_, hv.2, rfl⟩, rfl⟩
  have cv := lintegral_abs_det_fderiv_eq_addHaar_image volume mA (fun v _ => (ray_deriv v).hasFDerivWithinAt) inj
  have e : ∫⁻ v in A, ENNReal.ofReal |(rayD v).det| = ∫⁻ v in A, (fun q : ℝ × (Fin 4 → ℝ) => ENNReal.ofReal (q.1 ^ 4) * ENNReal.ofReal (W q.2 ^ 4)) (v 0, fun i => v i.succ) :=
    setLIntegral_congr_fun mA fun v hv => by
      have v0 : 0 < v 0 := hv.1.1
      simp only [rayD_det, rayM_det v0]
      exact ENNReal.ofReal_mul (by positivity)
  have m : Measurable fun q : ℝ × (Fin 4 → ℝ) => ENNReal.ofReal (q.1 ^ 4) * ENNReal.ofReal (W q.2 ^ 4) := by
    have := W_cont.measurable
    fun_prop
  rw [e, pair_mp.setLIntegral_comp_preimage mB m, hB, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun r : ℝ => ENNReal.ofReal (r ^ 4)) (g := fun y => ENNReal.ofReal (W y ^ 4)) (by fun_prop) wm.aemeasurable] at cv
  have r5 : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 4) = ENNReal.ofReal (1 / 5) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((by fun_prop : Continuous fun r : ℝ => r ^ 4).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) (ae_of_all _ fun r => by positivity),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  rw [im, ← cv, r5, ← mul_assoc]
  have : (Module.finrank ℝ E5 : ℝ≥0∞) * ENNReal.ofReal (1 / 5) = 1 := by
    rw [finrank_euclideanSpace_fin, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), show ENNReal.ofReal 5 = ((5 : ℕ) : ℝ≥0∞) by norm_num]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  rw [this, one_mul]

end DSTriviality.S4
