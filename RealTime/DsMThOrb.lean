import RealTime.DsMThVec
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville

/-!
# Holomorphic families of square integrable functions

`Fam μ a g`: a family `g z` of functions, continuous in `z` on the closed strip and holomorphic inside for every argument, with a square integrable majorant for bounded `Re z`.  The vectors
`vec μ g z` of `L²(μ)` are then norm continuous on the closed strip (`Fam.cont_vec`) and holomorphic inside (`Fam.holo_vec`).

This general file has the same content as `RealTime/KmsOrb.lean`, in a namespace of its own, so that the two parts of the project do not depend on each other.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate

namespace RealTime.DsM.Th

variable {P : Type*} [MeasurableSpace P] {μ : Measure P} {a : ℝ} {g : ℂ → P → ℂ}

/-- A family of functions in `L²(μ)` on the strip. -/
structure Fam (μ : Measure P) (a : ℝ) (g : ℂ → P → ℂ) : Prop where
  meas : ∀ z ∈ strip a, AEStronglyMeasurable (g z) μ
  cont : ∀ p, ContinuousOn (fun z => g z p) (strip a)
  holo : ∀ p, DifferentiableOn ℂ (fun z => g z p) (strip' a)
  bound : ∀ R : ℝ, ∃ M : P → ℝ, Integrable (fun p => M p ^ 2) μ ∧ ∀ z ∈ strip a, |z.re| ≤ R → ∀ p, ‖g z p‖ ≤ M p

lemma Fam.mem (h : Fam μ a g) {z : ℂ} (hz : z ∈ strip a) : MemLp (g z) 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm (h.meas z hz)).2 ?_
  obtain ⟨M, hM, b⟩ := h.bound |z.re|
  refine hM.mono' ((h.meas z hz).norm.pow 2) (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (b z hz le_rfl p) 2

open Classical in
/-- The vectors of the family. -/
noncomputable def vec (μ : Measure P) (g : ℂ → P → ℂ) (z : ℂ) : Lp ℂ 2 μ := if h : MemLp (g z) 2 μ then h.toLp else 0

lemma vec_ae {z : ℂ} (h : MemLp (g z) 2 μ) : vec μ g z =ᵐ[μ] g z := by unfold vec; rw [dite_eq_left h]; exact h.coeFn_toLp

lemma vec_ip (χ : Lp ℂ 2 μ) {z : ℂ} (h : MemLp (g z) 2 μ) : inner ℂ χ (vec μ g z) = ∫ p, g z p * conj (χ p) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [vec_ae h] with p hp
  rw [hp]; rfl

lemma vec_ip2 {z w : ℂ} (h : MemLp (g z) 2 μ) (k : MemLp (g w) 2 μ) : inner ℂ (vec μ g z) (vec μ g w) = ∫ p, g w p * conj (g z p) ∂μ := by
  rw [vec_ip _ k]
  refine integral_congr_ae ?_
  filter_upwards [vec_ae h] with p hp
  rw [hp]

lemma amgm {x y s t : ℝ} (hx : 0 ≤ x) (h1 : x ≤ s) (hy : 0 ≤ y) (h2 : y ≤ t) : x * y ≤ s ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (s - t), mul_le_mul h1 h2 hy (hx.trans h1), sq_nonneg (s + t)]

lemma Fam.cont_ip (h : Fam μ a g) {z0 w0 : ℂ} (hz : z0 ∈ strip a) (hw : w0 ∈ strip a) :
    Tendsto (fun x : ℂ × ℂ => inner ℂ (vec μ g x.1) (vec μ g x.2)) (𝓝[strip a] z0 ×ˢ 𝓝[strip a] w0) (𝓝 (inner ℂ (vec μ g z0) (vec μ g w0))) := by
  obtain ⟨M, hM, b⟩ := h.bound (max |z0.re| |w0.re| + 1)
  have ev : ∀ {y : ℂ}, |y.re| < max |z0.re| |w0.re| + 1 → ∀ᶠ z in 𝓝[strip a] y, z ∈ strip a ∧ |z.re| ≤ max |z0.re| |w0.re| + 1 := fun {y} hy =>
    (eventually_mem_nhdsWithin).and (((continuous_re.abs.tendsto y).eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds |>.mono fun z hz => hz.le)
  have e1 := ev (y := z0) (by linarith [le_max_left |z0.re| |w0.re|])
  have e2 := ev (y := w0) (by linarith [le_max_right |z0.re| |w0.re|])
  have e := e1.prod_mk e2
  rw [vec_ip2 (h.mem hz) (h.mem hw)]
  have t : Tendsto (fun x : ℂ × ℂ => ∫ p, g x.2 p * conj (g x.1 p) ∂μ) (𝓝[strip a] z0 ×ˢ 𝓝[strip a] w0) (𝓝 (∫ p, g w0 p * conj (g z0 p) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => M p ^ 2 + M p ^ 2) ?_ ?_ (hM.add hM) (ae_of_all _ fun p => ?_)
    · filter_upwards [e] with x hx
      exact (h.meas _ hx.2.1).mul (continuous_conj.comp_aestronglyMeasurable (h.meas _ hx.1.1))
    · filter_upwards [e] with x hx
      refine ae_of_all _ fun p => ?_
      rw [norm_mul, RCLike.norm_conj]
      exact amgm (norm_nonneg _) (b _ hx.2.1 hx.2.2 p) (norm_nonneg _) (b _ hx.1.1 hx.1.2 p)
    · exact ((h.cont p w0 hw).tendsto.comp tendsto_snd).mul ((continuous_conj.tendsto _).comp ((h.cont p z0 hz).tendsto.comp tendsto_fst))
  refine t.congr' ?_
  filter_upwards [e] with x hx
  rw [vec_ip2 (h.mem hx.1.1) (h.mem hx.2.1)]

/-- **Norm continuity up to the boundary.** -/
theorem Fam.cont_vec (h : Fam μ a g) : ContinuousOn (vec μ g) (strip a) := by
  intro z0 hz
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have n : ∀ z, ‖vec μ g z‖ ^ 2 = (inner ℂ (vec μ g z) (vec μ g z)).re := fun z => (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have dg : Tendsto (fun z : ℂ => (z, z)) (𝓝[strip a] z0) (𝓝[strip a] z0 ×ˢ 𝓝[strip a] z0) := tendsto_id.prodMk tendsto_id
  have t1 := (continuous_re.tendsto _).comp ((h.cont_ip hz hz).comp dg)
  have cz : Tendsto (fun z : ℂ => (z, z0)) (𝓝[strip a] z0) (𝓝[strip a] z0 ×ˢ 𝓝[strip a] z0) := tendsto_id.prodMk (tendsto_const_pure.mono_right (pure_le_nhdsWithin hz))
  have t2 := (continuous_re.tendsto _).comp ((h.cont_ip hz hz).comp cz)
  have t3 := (t1.sub (t2.const_mul 2)).add_const (‖vec μ g z0‖ ^ 2)
  have q := (Real.continuous_sqrt.tendsto _).comp t3
  rw [n z0, show (inner ℂ (vec μ g z0) (vec μ g z0)).re - 2 * (inner ℂ (vec μ g z0) (vec μ g z0)).re + (inner ℂ (vec μ g z0) (vec μ g z0)).re = 0 by ring, Real.sqrt_zero] at q
  refine q.congr fun z => ?_
  simp only [Function.comp]
  rw [← n z, ← n z0, ← Real.sqrt_sq (norm_nonneg (vec μ g z - vec μ g z0)), norm_sub_sq (𝕜 := ℂ)]
  rfl

/-- **Holomorphy inside.** -/
theorem Fam.holo_vec (h : Fam μ a g) (χ : Lp ℂ 2 μ) : DifferentiableOn ℂ (fun z => inner ℂ χ (vec μ g z)) (strip' a) := by
  intro z0 hz0
  obtain ⟨M, hM, b⟩ := h.bound (|z0.re| + 1)
  have o : IsOpen (strip' a ∩ {z | |z.re| < |z0.re| + 1}) := (strip'_open a).inter (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨δ, d0, hδ⟩ := Metric.isOpen_iff.1 o z0 ⟨hz0, by simp⟩
  have d2 : 0 < δ / 2 := by positivity
  have sub : ∀ z ∈ Metric.ball z0 (δ / 2), Metric.closedBall z (δ / 2) ⊆ strip' a ∩ {z | |z.re| < |z0.re| + 1} := fun z hz w hw => hδ (by
    have := dist_triangle w z z0; rw [Metric.mem_ball] at hz ⊢; rw [Metric.mem_closedBall] at hw; linarith)
  have df : ∀ z ∈ Metric.ball z0 (δ / 2), ∀ p, DifferentiableAt ℂ (fun z => g z p) z := fun z hz p =>
    (h.holo p).differentiableAt ((strip'_open a).mem_nhds (sub z hz (Metric.mem_closedBall_self d2.le)).1)
  have dv : ∀ z ∈ Metric.ball z0 (δ / 2), ∀ p, ‖deriv (fun z => g z p) z‖ ≤ M p / (δ / 2) := fun z hz p => by
    refine norm_deriv_le_of_forall_mem_sphere_norm_le d2 ?_ fun w hw => ?_
    · refine ((h.holo p).mono ?_).diffContOnCl
      rw [closure_ball z d2.ne']
      exact fun w hw => (sub z hz hw).1
    · have := sub z hz (Metric.sphere_subset_closedBall hw)
      exact b w (strip'_sub a this.1) this.2.le p
  have c2 : Integrable (fun p => ‖χ p‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable χ)).1 (Lp.memLp χ)
  have mc : AEStronglyMeasurable (fun p => conj (χ p)) μ := continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable χ)
  have inS : Metric.ball z0 (δ / 2) ∈ 𝓝 z0 := Metric.ball_mem_nhds _ d2
  have st : ∀ z ∈ Metric.ball z0 (δ / 2), z ∈ strip a := fun z hz => strip'_sub a (sub z hz (Metric.mem_closedBall_self d2.le)).1
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := μ) (F := fun z p => g z p * conj (χ p)) (F' := fun z p => deriv (fun z => g z p) z * conj (χ p))
    (bound := fun p => (M p / (δ / 2)) ^ 2 + ‖χ p‖ ^ 2) inS (by filter_upwards [inS] with z hz using (h.meas z (st z hz)).mul mc) ?_ ?_ (ae_of_all _ fun p z hz => ?_) ?_
    (ae_of_all _ fun p z hz => (df z hz p).hasDerivAt.mul_const _)
  · refine (key.2.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [inS] with z hz
    exact vec_ip χ (h.mem (st z hz))
  · refine (hM.add c2).mono' ((h.meas z0 (strip'_sub a hz0)).mul mc) (ae_of_all _ fun p => ?_)
    rw [norm_mul, RCLike.norm_conj]
    exact amgm (norm_nonneg _) (b z0 (strip'_sub a hz0) (by linarith) p) (norm_nonneg _) le_rfl
  · refine AEStronglyMeasurable.mul ?_ mc
    obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[≠] z0)
    have hu' : Tendsto u atTop (𝓝 z0) := hu.mono_right nhdsWithin_le_nhds
    have ev : ∀ᶠ n in atTop, u n ∈ Metric.ball z0 (δ / 2) := hu'.eventually inS
    obtain ⟨N, hN⟩ := eventually_atTop.1 ev
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun n : ℕ => fun p => (u (n + N) - z0)⁻¹ * (g (u (n + N)) p - g z0 p)) (fun n => ?_) (ae_of_all _ fun p => ?_)
    · exact ((h.meas _ (st _ (hN _ (by omega)))).sub (h.meas z0 (strip'_sub a hz0))).const_mul _
    · have s := (df z0 (Metric.mem_ball_self d2) p).hasDerivAt.tendsto_slope
      have := s.comp (hu.comp (tendsto_add_atTop_nat N))
      refine this.congr fun n => ?_
      simp [slope]
  · rw [norm_mul, RCLike.norm_conj]
    exact amgm (norm_nonneg _) (dv z hz p) (norm_nonneg _) le_rfl
  · have : Integrable (fun p => (δ / 2)⁻¹ ^ 2 * M p ^ 2) μ := hM.const_mul _
    refine Integrable.add (this.congr (ae_of_all _ fun p => ?_)) c2
    change (δ / 2)⁻¹ ^ 2 * M p ^ 2 = (M p / (δ / 2)) ^ 2
    rw [mul_comm, ← mul_pow, ← div_eq_mul_inv]

end RealTime.DsM.Th
