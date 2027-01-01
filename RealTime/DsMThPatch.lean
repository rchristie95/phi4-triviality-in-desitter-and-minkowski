import RealTime.DsMThConc
import RealTime.DsMThUniq

/-!
# Equilibrium for the field of every mass

`patch_ne`: in every static patch there is a test function whose vector does not vanish.  Then the theorems about the field: the KMS condition at `2π` and at no other temperature, and the return to equilibrium.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Matrix ContDiff

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m r : ℝ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : (sphereM m r).T → K}

/-- The standard observer at time zero. -/
def e4 : Fin 5 → ℝ := ![0, 0, 0, 0, 1]

lemma vol_ball {δ : ℝ} (d : 0 < δ) : 0 < vol .dS (Metric.ball e4 δ) := by
  have cf : Continuous fun Y : Fin 5 → ℝ => form .dS Y Y := form_cont .dS
  have ms : Measurable fun Y : Fin 5 → ℝ => (√(Space.dS.sgn * form .dS Y Y))⁻¹ • Y := (Real.continuous_sqrt.comp (continuous_const.mul cf)).measurable.inv.smul measurable_id
  unfold vol
  rw [Measure.map_apply ms Metric.isOpen_ball.measurableSet, _root_.smul_apply, smul_eq_mul]
  refine ENNReal.mul_pos (by norm_num) ?_
  have f0 : form .dS ((1 / 2 : ℝ) • e4) ((1 / 2 : ℝ) • e4) = 1 / 4 := by simp [form, e4, Space.sgn]; norm_num
  have o : ∀ᶠ Y in 𝓝 ((1 / 2 : ℝ) • e4), Y ∈ {Y : Fin 5 → ℝ | 0 < Space.dS.sgn * form .dS Y Y ∧ Space.dS.sgn * form .dS Y Y < 1} := by
    have c : Continuous fun Y : Fin 5 → ℝ => Space.dS.sgn * form .dS Y Y := continuous_const.mul cf
    refine (c.continuousAt.eventually (Ioo_mem_nhds (a := 0) (b := 1) ?_ ?_)) <;> beta_reduce <;> rw [f0] <;> norm_num [Space.sgn]
  have b : ∀ᶠ Y in 𝓝 ((1 / 2 : ℝ) • e4), (√(Space.dS.sgn * form .dS Y Y))⁻¹ • Y ∈ Metric.ball e4 δ := by
    have n : √(Space.dS.sgn * form .dS ((1 / 2 : ℝ) • e4) ((1 / 2 : ℝ) • e4)) = 1 / 2 := by
      rw [f0, show Space.dS.sgn = 1 from rfl, one_mul, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have c : ContinuousAt (fun Y : Fin 5 → ℝ => (√(Space.dS.sgn * form .dS Y Y))⁻¹ • Y) ((1 / 2 : ℝ) • e4) :=
      ((Real.continuous_sqrt.comp (continuous_const.mul cf)).continuousAt.inv₀ (by change √(Space.dS.sgn * form .dS ((1 / 2 : ℝ) • e4) ((1 / 2 : ℝ) • e4)) ≠ 0; rw [n]; norm_num)).smul continuousAt_id
    refine c.eventually (Metric.isOpen_ball.mem_nhds ?_)
    beta_reduce
    rw [n, smul_smul]; norm_num [d]
  have nb := o.and b
  rw [Measure.restrict_apply (ms Metric.isOpen_ball.measurableSet)]
  refine (Measure.measure_pos_of_mem_nhds volume (x := (1 / 2 : ℝ) • e4) ?_).ne'
  filter_upwards [nb] with Y hY
  exact ⟨hY.2, hY.1⟩

/-- The two-point function with one argument on the world line of the standard observer, at the complex time `iθ`. -/
noncomputable def gth (θ : ℝ) (X : Fin 5 → ℝ) : ℂ := formC .dS (real X) (bar (path 1 (I * θ)))

lemma gth_eq (θ : ℝ) (X : Fin 5 → ℝ) : gth θ X = (X 0 : ℂ) * (Real.sin θ * I) + X 4 * Real.cos θ := by
  unfold gth
  rw [path_bar]
  unfold path
  rw [show conj (I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * I by rw [map_mul, conj_I, conj_ofReal]; push_cast; ring]
  simp [formC, real, Space.sgn, mv, Complex.cosh_mul_I, Complex.sinh_mul_I]

/-- There is a point where the two-point function is positive nearby. -/
lemma near_pos (km : kap m < 3 / 2) : ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi ∧ ∃ δ > 0, ∀ X ∈ Metric.ball e4 δ, 0 < (FM m (gth θ X)).re := by
  have pi0 := Real.pi_pos
  obtain ⟨y, h, h0, h1⟩ := (((GM_top km).eventually (eventually_gt_atTop 0)).and (Ioo_mem_nhdsLT pi0)).exists
  have t0 : 0 < Real.pi - y := by linarith
  have t1 : Real.pi - y < Real.pi := by linarith
  rw [← Real.cos_pi_sub] at h
  generalize Real.pi - y = θ at *
  refine ⟨θ, t0, t1, ?_⟩
  have cg : Continuous (gth θ) := by
    rw [funext (gth_eq θ)]
    exact ((Complex.continuous_ofReal.comp (continuous_apply 0)).mul continuous_const).add ((Complex.continuous_ofReal.comp (continuous_apply 4)).mul continuous_const)
  have ge : gth θ e4 = (Real.cos θ : ℝ) := by rw [gth_eq]; simp [e4]
  have cut4 : gth θ e4 ∈ Cut := by
    rw [ge, Cut_iff]
    rintro ⟨-, h⟩
    rw [ofReal_re] at h
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl t1.le t0
    rw [Real.cos_zero] at this; linarith
  have c1 : ContinuousAt (FM m) (gth θ e4) := ((FM_holo km).differentiableAt (Cut_open.mem_nhds cut4)).continuousAt
  have c2 : ContinuousAt (fun X => FM m (gth θ X)) e4 := ContinuousAt.comp (g := FM m) c1 cg.continuousAt
  have cF : ContinuousAt (fun X => (FM m (gth θ X)).re) e4 := Complex.continuous_re.continuousAt.comp c2
  have ev := cF.eventually (lt_mem_nhds (show 0 < (FM m (gth θ e4)).re by rw [ge]; exact h))
  exact Metric.eventually_nhds_iff_ball.1 ev

/-- A positive test function with a small support. -/
lemma bump {δ : ℝ} (d0 : 0 < δ) : ∃ f : TestFn, (∀ X, 0 ≤ f.1 X) ∧ (∀ X ∈ tsupport f.1, |X 0| < X 4) ∧ (∀ X, X ∉ Metric.ball e4 δ → f.1 X = 0) ∧ ∃ η > 0, η ≤ δ ∧ ∀ X ∈ Metric.ball e4 η, f.1 X = 1 := by
  set ρ := min (δ / 2) (1 / 4) with hρ
  have ρ0 : 0 < ρ := lt_min (by linarith) (by norm_num)
  have l1 : ρ ≤ δ / 2 := min_le_left _ _
  have l2 : ρ ≤ 1 / 4 := min_le_right _ _
  clear_value ρ
  let χ : ContDiffBump e4 := ⟨ρ / 2, ρ, by linarith, by linarith⟩
  have ts : tsupport χ = Metric.closedBall e4 ρ := χ.tsupport_eq
  refine ⟨⟨χ, χ.contDiff, χ.hasCompactSupport⟩, fun X => χ.nonneg, fun X hX => ?_, fun X hX => ?_, ρ / 2, by linarith, by linarith, fun X hX => χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hX)⟩
  · have hX : X ∈ Metric.closedBall e4 ρ := by rw [← ts]; exact hX
    have h := (pi_norm_le_iff_of_nonneg ρ0.le).1 (mem_closedBall_iff_norm.1 hX)
    have h0 := abs_le.1 (h 0)
    have h4 := abs_le.1 (h 4)
    simp [e4] at h0 h4
    rw [abs_lt]; constructor <;> linarith [h0.1, h0.2, h4.1, h4.2]
  · refine image_eq_zero_of_notMem_tsupport fun k => hX ?_
    have k : X ∈ Metric.closedBall e4 ρ := by rw [← ts]; exact k
    exact Metric.closedBall_subset_ball (by linarith) k

lemma std_ne (km : kap m < 3 / 2) (r0 : 0 < r) (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) : ∃ f : TestFn, (∀ X ∈ tsupport f.1, |X 0| < X 4) ∧ w f ≠ 0 := by
  obtain ⟨θ, t0, t1, δ, d0, hδ⟩ := near_pos km
  obtain ⟨f, f0, sp, fb, η, e0, e1, one⟩ := bump d0
  refine ⟨f, sp, fun z => ?_⟩
  have tZ : Tube .dS (path 1 (I * θ)) := by have := path_tube isom_one 0 t0 t1; rwa [ofReal_zero, zero_add] at this
  obtain ⟨i, v⟩ := P.w_inner f _ tZ
  rw [z, inner_zero_right] at v
  have v' := congrArg Complex.re v
  rw [zero_re, ← RCLike.re_eq_complex_re, ← integral_re i] at v'
  have e : ∀ X, RCLike.re ((f.1 X : ℂ) * dSW m r (formC .dS (real X) (bar (path 1 (I * θ))))) = f.1 X * (r * (FM m (gth θ X)).re) := fun X => by
    rw [RCLike.re_eq_complex_re, dSW_eq, re_ofReal_mul, re_ofReal_mul]; rfl
  have i' := i.re
  simp only [e] at v' i'
  have nn : ∀ X, 0 ≤ f.1 X * (r * (FM m (gth θ X)).re) := fun X => by
    by_cases h : X ∈ Metric.ball e4 δ
    · exact mul_nonneg (f0 X) (mul_pos r0 (hδ X h)).le
    · rw [fb X h, zero_mul]
  refine ((integral_pos_iff_support_of_nonneg nn i').2 ?_).ne v'
  refine (vol_ball e0).trans_le (measure_mono fun X hX => ?_)
  rw [Function.mem_support, one X hX, one_mul]
  exact (mul_pos r0 (hδ X (Metric.ball_subset_ball e1 hX))).ne'

/-- **In every static patch there is a test function whose vector does not vanish.** -/
theorem patch_ne (km : kap m < 3 / 2) (r0 : 0 < r) (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) : ∃ f ∈ patch Λ, w f ≠ 0 := by
  obtain ⟨f, sp, wf0⟩ := std_ne km r0 P
  obtain ⟨M, m', a, b⟩ := isom_inv l
  obtain ⟨t1, t2⟩ := test_comp M b a f.2
  have mem : (⟨_, t1⟩ : TestFn) ∈ patch Λ := fun X hX _ => by
    have s1 := sp _ (t2 X hX)
    have s2 : X = Λ *ᵥ (M *ᵥ X) := by rw [Matrix.mulVec_mulVec, a, Matrix.one_mulVec]
    exact (inPatch_iff l s2).2 s1
  refine ⟨⟨_, t1⟩, mem, fun z => wf0 ?_⟩
  have cov' := P.cov Λ f ⟨_, t1⟩ l fun X _ => by
    change f.1 (M *ᵥ (Λ *ᵥ X)) = f.1 X
    rw [Matrix.mulVec_mulVec, b, Matrix.one_mulVec]
  rw [z] at cov'
  have n := P.U_unitary Λ l (w f) (w f)
  rw [cov', inner_zero_left] at n
  exact inner_self_eq_zero.1 n.symm

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : K → H} {Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H} {Φ : TestFn → H →L[ℂ] H}

/-- **The vacuum is thermal for every observer**, at the inverse temperature `2π` and at no other. -/
theorem field_thermal (km : kap m < 3 / 2) (r0 : 0 < r) (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) (F : FreeTheory .dS (sphereM m r) w U q e Γ Φ) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) :
    ThermalState (2 * Real.pi) (vN (Φ '' patch Λ)) (fun s => Γ (time Λ s)) (e 0) ∧ ∀ β : ℝ, 0 < β → ThermalState β (vN (Φ '' patch Λ)) (fun s => Γ (time Λ s)) (e 0) → β = 2 * Real.pi := by
  have W := field_weyl P F l
  have T := thermal_of_weyl W (fun f hf g hg => particle_kms km r0 P l hf hg) (by positivity)
  refine ⟨T, fun β hβ h => ?_⟩
  obtain ⟨f, hf, ne⟩ := patch_ne km r0 P l
  exact W.unique (time_mix km r0 P l) ne (Set.subset_centralizer_centralizer (Set.mem_image_of_mem Φ hf)) hβ (by positivity) h T

end RealTime.DsM.Th
