import Mathlib

/-!
# The Fourier series of a function with support in a box

`box_series`: a continuous function with support inside of a box of side one is given by its Fourier series in this box, if the coefficients are summable.
-/

open Filter Topology MeasureTheory
open scoped Real

namespace RealTime.Wick

variable {ι : Type*} [Fintype ι]

/-- The plane wave `e^{2πi k·x}`. -/
noncomputable def pwv (k : ι → ℤ) (x : ι → ℝ) : ℂ := Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))

lemma pwv_torus (k : ι → ℤ) (x : ι → ℝ) : UnitAddTorus.mFourier k (fun i => (x i : UnitAddCircle)) = pwv k x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply, pwv]
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

/-- **Fourier series in a box.** -/
theorem box_series {f : (ι → ℝ) → ℂ} (cf : Continuous f) {b : ι → ℝ} {δ : ℝ} (δ0 : 0 < δ) (supp : ∀ x, f x ≠ 0 → ∀ i, x i ∈ Set.Icc (b i + δ) (b i + 1 - δ))
    (sm : Summable fun k : ι → ℤ => ∫ x, pwv (-k) x * f x) {x : ι → ℝ} (hx : ∀ i, x i ∈ Set.Ioo (b i) (b i + 1)) :
    HasSum (fun k : ι → ℤ => (∫ x, pwv (-k) x * f x) * pwv k x) (f x) := by
  -- the periodic function that agrees with `f` in the box
  let s : UnitAddTorus ι → ι → ℝ := fun t i => (AddCircle.equivIoc 1 (b i) (t i) : ℝ)
  have sq : ∀ t i, ((s t i : ℝ) : UnitAddCircle) = t i := fun t i => (AddCircle.equivIoc 1 (b i)).symm_apply_apply (t i)
  have sx : ∀ y : ι → ℝ, (∀ i, y i ∈ Set.Ioc (b i) (b i + 1)) → s (fun i => (y i : UnitAddCircle)) = y := fun y hy => by
    funext i
    have := (AddCircle.equivIoc 1 (b i)).apply_symm_apply ⟨y i, hy i⟩
    exact congrArg Subtype.val this
  have gc : Continuous fun t => f (s t) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases h : ∃ i, s t i ∉ Set.Icc (b i + δ) (b i + 1 - δ)
    · obtain ⟨i, hi⟩ := h
      have cl : IsClosed ((fun y : ℝ => (y : UnitAddCircle)) '' Set.Icc (b i + δ) (b i + 1 - δ)) := (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
      have nt : t i ∉ (fun y : ℝ => (y : UnitAddCircle)) '' Set.Icc (b i + δ) (b i + 1 - δ) := by
        rintro ⟨y, hy, e⟩
        have h1 := (AddCircle.equivIoc 1 (b i)).apply_symm_apply ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
        have h2 : s t i = y := by
          change ((AddCircle.equivIoc 1 (b i) (t i) : ℝ)) = y
          rw [← e]; exact congrArg Subtype.val h1
        exact hi (h2 ▸ hy)
      have ev : ∀ᶠ t' in 𝓝 t, f (s t') = 0 := by
        filter_upwards [(continuous_apply i).continuousAt.preimage_mem_nhds (cl.isOpen_compl.mem_nhds nt)] with t' ht'
        by_contra k
        exact ht' ⟨s t' i, supp _ k i, sq t' i⟩
      exact (continuousAt_const (y := (0 : ℂ))).congr (ev.mono fun _ h => h.symm)
    · push Not at h
      refine cf.continuousAt.comp (continuousAt_pi.2 fun i => ?_)
      have ne : t i ≠ (b i : UnitAddCircle) := fun k => by
        have h1 : s t i = b i + 1 := by
          change ((AddCircle.equivIoc 1 (b i) (t i) : ℝ)) = _
          have h1 := (AddCircle.equivIoc 1 (b i)).apply_symm_apply ⟨b i + 1, ⟨by linarith, le_rfl⟩⟩
          have h2 : ((b i + 1 : ℝ) : UnitAddCircle) = b i := by
            rw [AddCircle.coe_add]; simp
          rw [k, ← h2]; exact congrArg Subtype.val h1
        have := (h i).2
        linarith
      have c1 : ContinuousAt (fun z : UnitAddCircle => (AddCircle.equivIoc 1 (b i) z : ℝ)) (t i) := continuous_subtypeVal.continuousAt.comp (AddCircle.continuousAt_equivIoc 1 (b i) ne)
      exact ContinuousAt.comp (f := fun t : UnitAddTorus ι => t i) (g := fun z : UnitAddCircle => (AddCircle.equivIoc 1 (b i) z : ℝ)) c1 (continuous_apply i).continuousAt
  have co : ∀ k, UnitAddTorus.mFourierCoeff (fun t => f (s t)) k = ∫ x, pwv (-k) x * f x := fun k => by
    rw [UnitAddTorus.mFourierCoeff_eq_integral _ k b]
    have z : ∫ x, pwv (-k) x * f x = ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (b i) (b i + 1)}, pwv (-k) x * f x := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
      have : f y = 0 := by
        by_contra k
        exact hy fun i => ⟨by linarith [(supp y k i).1], by linarith [(supp y k i).2]⟩
      rw [this, mul_zero]
    rw [z]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi' fun i => measurableSet_Ioc) fun y hy => ?_
    simp only [smul_eq_mul]
    rw [pwv_torus, sx y hy]
  have sm' : Summable (UnitAddTorus.mFourierCoeff (⟨_, gc⟩ : C(UnitAddTorus ι, ℂ))) := sm.congr fun k => (co k).symm
  have := UnitAddTorus.hasSum_mFourier_series_apply_of_summable sm' (fun i => (x i : UnitAddCircle))
  have e : (fun k : ι → ℤ => (∫ x, pwv (-k) x * f x) * pwv k x) = fun k => UnitAddTorus.mFourierCoeff (⟨_, gc⟩ : C(UnitAddTorus ι, ℂ)) k • UnitAddTorus.mFourier k (fun i => (x i : UnitAddCircle)) := by
    funext k
    rw [pwv_torus, smul_eq_mul]; congr 1; exact (co k).symm
  rw [e]
  convert this using 1
  exact (congrArg f (sx x fun i => ⟨(hx i).1, (hx i).2.le⟩)).symm

end RealTime.Wick
