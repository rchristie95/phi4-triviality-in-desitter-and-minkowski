import RealTime.MassQR
/-!
# Calculus on the sphere for the barrier

`lap_comp`: the chain rule for `Δ_S`.  `lap_ext`: `Δ_S u` is the restriction of a smooth function.  `ramp`: a smooth convex function that is constant on the left and has slope one on the right.
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ContDiff
namespace RealTime.Soft
open RealTime.Mass Rg DSTriviality.S4

lemma p_ne (p : S4) : (p : R5) ≠ 0 := fun h => by have := sph_norm p; rw [h] at this; simp at this

/-- `|∇_S u|²`. -/
noncomputable def grS (u : R5 → ℝ) (p : S4) : ℝ := ∑ i, (fderiv ℝ (DSTriviality.S4.ext u) (p : R5) (stdOrthonormalBasis ℝ R5 i)) ^ 2

lemma grS_nn (u : R5 → ℝ) (p : S4) : 0 ≤ grS u p := sum_nonneg fun _ _ => sq_nonneg _

/-- **The chain rule.** -/
theorem lap_comp {u : R5 → ℝ} (hu : ContDiff ℝ 2 u) {φ φ1 φ2 : ℝ → ℝ} (h1 : ∀ s, HasDerivAt φ (φ1 s) s) (h2 : ∀ s, HasDerivAt φ1 (φ2 s) s) (p : S4) :
    sphLap (fun x => φ (u x)) p = φ1 (u p) * sphLap u p + φ2 (u p) * grS u p := by
  have S : ContDiffAt ℝ 2 (DSTriviality.S4.ext u) (p : R5) := ext_smooth hu (p_ne p)
  have e0 : DSTriviality.S4.ext u (p : R5) = u p := by unfold DSTriviality.S4.ext; rw [sph_norm, inv_one, one_smul]
  have near : ∀ᶠ x in 𝓝 (p : R5), fderiv ℝ (fun x => φ (DSTriviality.S4.ext u x)) x = φ1 (DSTriviality.S4.ext u x) • fderiv ℝ (DSTriviality.S4.ext u) x := by
    filter_upwards [S.eventually (by simp)] with x hx
    exact ((h1 _).comp_hasFDerivAt x (hx.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have d1 : HasFDerivAt (DSTriviality.S4.ext u) (fderiv ℝ (DSTriviality.S4.ext u) p) (p : R5) := (S.differentiableAt (by norm_num)).hasFDerivAt
  have d2 : HasFDerivAt (fderiv ℝ (DSTriviality.S4.ext u)) (fderiv ℝ (fderiv ℝ (DSTriviality.S4.ext u)) p) (p : R5) := ((S.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have d3 : HasFDerivAt (fun x => φ1 (DSTriviality.S4.ext u x)) (φ2 (DSTriviality.S4.ext u p) • fderiv ℝ (DSTriviality.S4.ext u) p) (p : R5) := (h2 _).comp_hasFDerivAt _ d1
  have d4 := d3.smul d2
  change Laplacian.laplacian (fun x => φ (DSTriviality.S4.ext u x)) (p : R5) = φ1 (u p) * Laplacian.laplacian (DSTriviality.S4.ext u) (p : R5) + _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  unfold grS
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Filter.EventuallyEq.fderiv_eq near]
  have d5 : fderiv ℝ (fun x => φ1 (DSTriviality.S4.ext u x) • fderiv ℝ (DSTriviality.S4.ext u) x) (p : R5) = _ := d4.fderiv
  rw [d5, e0]
  simp
  ring

/-- `|∇u|² = ½ Δ u² - u Δ u`. -/
lemma grS_eq {u : R5 → ℝ} (hu : ContDiff ℝ 2 u) (p : S4) : grS u p = sphLap (fun x => u x ^ 2) p / 2 - u p * sphLap u p := by
  have := lap_comp hu (φ := fun s => s ^ 2) (φ1 := fun s => 2 * s) (φ2 := fun _ => 2) (fun s => by simpa using hasDerivAt_pow 2 s) (fun s => by simpa using (hasDerivAt_id s).const_mul 2) p
  rw [this]; ring

/-- **`Δ_S u` is a smooth function.** -/
theorem lap_ext {u : R5 → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) : ∃ D : R5 → ℝ, ContDiff ℝ (⊤ : ℕ∞) D ∧ ∀ p : S4, D p = sphLap u p := by
  set ρ : R5 → ℝ := fun x => Real.smoothTransition (4 * ‖x‖ ^ 2 - 1) with hρ
  have sρ : ContDiff ℝ (⊤ : ℕ∞) ρ := Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  refine ⟨fun x => ρ x * Laplacian.laplacian (DSTriviality.S4.ext u) x, contDiff_iff_contDiffAt.2 fun x => ?_, fun p => ?_⟩
  · by_cases h : x = 0
    · subst h
      have z : (fun x => ρ x * Laplacian.laplacian (DSTriviality.S4.ext u) x) =ᶠ[𝓝 (0 : R5)] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : R5) (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
        have h1 : ‖x‖ < 1 / 2 := by simpa using hx
        have : ρ x = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg x])
        rw [this, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq z
    · refine sρ.contDiffAt.mul ?_
      have S : ContDiffAt ℝ (⊤ : ℕ∞) (DSTriviality.S4.ext u) x := by
        refine hu.contDiffAt.comp x (f := fun y : R5 => ‖y‖⁻¹ • y) (ContDiffAt.smul (f := fun y : R5 => ‖y‖⁻¹) (g := fun y : R5 => y) ?_ contDiffAt_id)
        exact (contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.2 h)
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
      refine ContDiffAt.sum fun i _ => ?_
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have s1 : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (DSTriviality.S4.ext u)) x := S.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      have s2 : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ (DSTriviality.S4.ext u))) x := s1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      exact (s2.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  · have : ρ p = 1 := Real.smoothTransition.one_of_one_le (by rw [sph_norm]; norm_num)
    change ρ p * Laplacian.laplacian (DSTriviality.S4.ext u) (p : R5) = Laplacian.laplacian (DSTriviality.S4.ext u) (p : R5)
    rw [this, one_mul]

/-- **The ramp.** -/
theorem ramp {δ : ℝ} (δ0 : 0 < δ) : ∃ φ φ1 φ2 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ1 ∧ ContDiff ℝ (⊤ : ℕ∞) φ2 ∧ (∀ s, HasDerivAt φ (φ1 s) s) ∧ (∀ s, HasDerivAt φ1 (φ2 s) s) ∧
    (∀ s, 0 ≤ φ1 s ∧ φ1 s ≤ 1) ∧ (∀ s ≤ -δ, φ1 s = 0) ∧ (∀ s, 0 ≤ s → φ1 s = 1) ∧ (∀ s, 0 ≤ φ2 s) ∧ (∀ s, 0 < s → φ2 s = 0) ∧ (∀ s, 3 * δ ≤ φ s) ∧ (∀ s, 0 ≤ s → s ≤ φ s) ∧ ∀ s, φ s ≤ max s 0 + 4 * δ := by
  set φ1 : ℝ → ℝ := fun s => Real.smoothTransition (1 + s / δ) with hφ1
  have s1 : ContDiff ℝ (⊤ : ℕ∞) φ1 := Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_id.div_const δ))
  have b1 : ∀ s, 0 ≤ φ1 s ∧ φ1 s ≤ 1 := fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have z1 : ∀ s ≤ -δ, φ1 s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by
    have : s / δ ≤ -1 := by rw [div_le_iff₀ δ0]; linarith
    linarith)
  have o1 : ∀ s, 0 ≤ s → φ1 s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by have := div_nonneg hs δ0.le; linarith)
  have mono : Monotone φ1 := fun s t h => Real.smoothTransition.monotone (by gcongr)
  have ii : ∀ x y, IntervalIntegrable φ1 volume x y := fun x y => s1.continuous.intervalIntegrable x y
  have d0 : ∀ s, HasDerivAt (fun s => 3 * δ + ∫ u in (-δ)..s, φ1 u) (φ1 s) s := fun s => by
    simpa using (intervalIntegral.integral_hasDerivAt_right (ii _ _) (s1.continuous.stronglyMeasurableAtFilter _ _) s1.continuous.continuousAt).const_add (3 * δ)
  have d1 : ∀ s, HasDerivAt φ1 (deriv φ1 s) s := fun s => (s1.differentiable (by simp)).differentiableAt.hasDerivAt
  have left : ∀ s ≤ -δ, ∫ u in (-δ)..s, φ1 u = 0 := fun s hs => by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro u hu
      rw [Set.uIcc_of_ge hs] at hu
      exact z1 u hu.2
  refine ⟨fun s => 3 * δ + ∫ u in (-δ)..s, φ1 u, φ1, deriv φ1, ?_, s1, ?_, d0, d1, b1, z1, o1, fun s => mono.deriv_nonneg, fun s hs => ?_, fun s => ?_, fun s hs => ?_, fun s => ?_⟩
  · have e : deriv (fun s => 3 * δ + ∫ u in (-δ)..s, φ1 u) = φ1 := funext fun s => (d0 s).deriv
    rw [show ((⊤ : ℕ∞) : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨fun s => (d0 s).differentiableAt, by simp, by rw [e]; exact s1⟩
  · exact ((contDiff_succ_iff_deriv (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).1 (by simpa using s1)).2.2
  · have : φ1 =ᶠ[𝓝 s] fun _ => 1 := by filter_upwards [lt_mem_nhds hs] with u hu using o1 u (le_of_lt hu)
    rw [this.deriv_eq]; simp
  · dsimp only
    rcases le_total s (-δ) with h | h
    · rw [left s h]; simp
    · have := intervalIntegral.integral_nonneg (μ := volume) h fun u _ => (b1 u).1
      linarith
  · have a1 : (0 : ℝ) ≤ ∫ u in (-δ)..0, φ1 u := intervalIntegral.integral_nonneg (by linarith) fun u _ => (b1 u).1
    have a2 : ∫ u in (0 : ℝ)..s, φ1 u = s := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
      · simp
      · intro u hu
        rw [Set.uIcc_of_le hs] at hu
        exact o1 u hu.1
    have a3 := intervalIntegral.integral_add_adjacent_intervals (ii (-δ) 0) (ii 0 s)
    dsimp only
    linarith
  · dsimp only
    rcases le_total s (-δ) with h | h
    · rw [left s h]; linarith [le_max_right s 0]
    · have := intervalIntegral.integral_mono_on h (ii _ _) (intervalIntegrable_const (c := (1 : ℝ))) fun u _ => (b1 u).2
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
      linarith [le_max_left s 0]

end RealTime.Soft
