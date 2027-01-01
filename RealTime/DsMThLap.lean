import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The Fourier–Laplace transform of a Schwartz function at complex momenta

`lap u q = ∫ u(x) exp(i q·x) dx` for `u` a real Schwartz function on `ℝ⁴` and `q ∈ ℂ⁴` such that `Im q·x ≥ 0` on the support of `u` (`Good u q`).  It is bounded by
`C/(1 + |q|²)` with `C` independent of `q` (`lap_le`, by two integrations by parts), continuous in `q` up to the boundary (`lap_cont`) and holomorphic along holomorphic families of `q`
(`lap_holo`).

This general file has the same content as `RealTime/KmsLap.lean`, in a namespace of its own, so that the two parts of the project do not depend on each other.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate SchwartzMap LineDeriv

namespace RealTime.DsM.Th

/-- `q·x`. -/
def dt (q : Fin 4 → ℂ) (x : Fin 4 → ℝ) : ℂ := ∑ i, q i * x i

/-- `exp(i q·x)` is bounded by one on the support of `u`. -/
def Good (u : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℂ) : Prop := ∀ x ∈ tsupport u, 0 ≤ ∑ i, (q i).im * x i

/-- `∫ u(x) exp(i q·x) dx`. -/
noncomputable def lap (u : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℂ) : ℂ := ∫ x, (u x : ℂ) * cexp (I * dt q x)

lemma dt_im (q : Fin 4 → ℂ) (x : Fin 4 → ℝ) : (dt q x).im = ∑ i, (q i).im * x i := by simp [dt]

lemma dt_cont (q : Fin 4 → ℂ) : Continuous (dt q) := by unfold dt; fun_prop

lemma exp_norm (q : Fin 4 → ℂ) (x : Fin 4 → ℝ) : ‖cexp (I * dt q x)‖ = Real.exp (-∑ i, (q i).im * x i) := by
  rw [norm_exp, ← dt_im]; simp

lemma good_le {u v : (Fin 4 → ℝ) → ℝ} {q : Fin 4 → ℂ} (h : Good u q) (s : tsupport v ⊆ tsupport u) (x : Fin 4 → ℝ) : ‖(v x : ℂ) * cexp (I * dt q x)‖ ≤ |v x| := by
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  by_cases hx : v x = 0
  · simp [hx]
  · refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [exp_norm, Real.exp_le_one_iff, neg_nonpos]
    exact h x (s (subset_tsupport _ hx))

variable (u : 𝓢(Fin 4 → ℝ, ℝ))

lemma lap_meas (v : 𝓢(Fin 4 → ℝ, ℝ)) (q : Fin 4 → ℂ) : Continuous fun x => (v x : ℂ) * cexp (I * dt q x) := by
  have := dt_cont q
  exact (continuous_ofReal.comp v.continuous).mul (by fun_prop)

lemma lap_int {q : Fin 4 → ℂ} (h : Good u q) {v : 𝓢(Fin 4 → ℝ, ℝ)} (s : tsupport v ⊆ tsupport u) : Integrable fun x => (v x : ℂ) * cexp (I * dt q x) :=
  v.integrable.norm.mono' (lap_meas v q).aestronglyMeasurable (ae_of_all _ fun x => good_le h s x)

lemma lap_norm {q : Fin 4 → ℂ} (h : Good u q) {v : 𝓢(Fin 4 → ℝ, ℝ)} (s : tsupport v ⊆ tsupport u) : ‖lap v q‖ ≤ ∫ x, |v x| :=
  norm_integral_le_of_norm_le v.integrable.norm (ae_of_all _ fun x => good_le h s x)

/-- The derivative in the direction `i`. -/
noncomputable def dd (i : Fin 4) (v : 𝓢(Fin 4 → ℝ, ℝ)) : 𝓢(Fin 4 → ℝ, ℝ) := ∂_{(Pi.single i (1 : ℝ) : Fin 4 → ℝ)} v

lemma dd_supp (i : Fin 4) (v : 𝓢(Fin 4 → ℝ, ℝ)) : tsupport (dd i v) ⊆ tsupport v := SchwartzMap.tsupport_lineDerivOp_subset _ v

/-- **Integration by parts.** -/
lemma lap_ibp {q : Fin 4 → ℂ} (h : Good u q) (i : Fin 4) {v : 𝓢(Fin 4 → ℝ, ℝ)} (s : tsupport v ⊆ tsupport u) : q i * lap v q = I * lap (dd i v) q := by
  set m : Fin 4 → ℝ := Pi.single i 1 with hm
  have e1 : ∀ x, HasLineDerivAt ℝ (fun x => (v x : ℂ)) ((dd i v x : ℝ) : ℂ) x m := fun x => by
    have a : HasLineDerivAt ℝ v (dd i v x) x m := by
      have := (v.differentiableAt (x := x)).hasFDerivAt.hasLineDerivAt m
      rwa [← SchwartzMap.lineDerivOp_apply_eq_fderiv] at this
    exact HasDerivAt.ofReal_comp a
  have e2 : ∀ x, HasLineDerivAt ℝ (fun x => cexp (I * dt q x)) (cexp (I * dt q x) * (I * q i)) x m := fun x => by
    have l : ∀ t : ℝ, dt q (x + t • m) = dt q x + t * q i := fun t => by
      simp only [dt, Pi.add_apply, Pi.smul_apply, hm, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ofReal_add, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp [mul_comm]
    have d : HasDerivAt (fun t : ℝ => I * (dt q x + t * q i)) (I * q i) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (q i)).const_add (dt q x)).const_mul I
      simpa using this
    have := d.cexp
    unfold HasLineDerivAt
    simp only [l]
    simpa using this
  have k := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume) (f := fun x => (v x : ℂ)) (f' := fun x => ((dd i v x : ℝ) : ℂ))
    (g := fun x => cexp (I * dt q x)) (g' := fun x => cexp (I * dt q x) * (I * q i)) (v := m) (B := ContinuousLinearMap.mul ℝ ℂ)
    (lap_int u h ((dd_supp i v).trans s)) (by
      have := (lap_int u h s).mul_const (I * q i)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp [mul_assoc]) (lap_int u h s) (fun x _ => e1 x) (fun x _ => e2 x)
  simp only [ContinuousLinearMap.mul_apply'] at k
  have k' : ∫ x, (v x : ℂ) * (cexp (I * dt q x) * (I * q i)) = lap v q * (I * q i) := by
    unfold lap; rw [← integral_mul_const]; simp only [mul_assoc]
  rw [k'] at k
  have : lap v q * (I * q i) = -lap (dd i v) q := k
  linear_combination (-I) * this + (lap v q * q i) * I_sq

/-- The constant of `lap_le`. -/
noncomputable def lapC : ℝ := (∫ x, |u x|) + ∑ i, ∫ x, |dd i (dd i u) x|

/-- **Decay, uniformly in the complex momentum.** -/
theorem lap_le {q : Fin 4 → ℂ} (h : Good u q) : (1 + ∑ i, ‖q i‖ ^ 2) * ‖lap u q‖ ≤ lapC u := by
  have a : ∀ i, ‖q i‖ ^ 2 * ‖lap u q‖ ≤ ∫ x, |dd i (dd i u) x| := fun i => by
    have e : q i ^ 2 * lap u q = -lap (dd i (dd i u)) q := by
      rw [pow_two, mul_assoc, lap_ibp u h i subset_rfl, mul_left_comm, lap_ibp u h i (dd_supp i u), ← mul_assoc, I_mul_I]; ring
    rw [← norm_pow, ← norm_mul, e, norm_neg]
    exact lap_norm u h ((dd_supp i _).trans (dd_supp i u))
  rw [add_mul, one_mul, Finset.sum_mul]
  exact add_le_add (lap_norm u h subset_rfl) (Finset.sum_le_sum fun i _ => a i)

/-- **Continuity up to the boundary.** -/
theorem lap_cont {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {S : Set X} {q : X → Fin 4 → ℂ} (c : ∀ i, ContinuousOn (fun z => q z i) S) (h : ∀ z ∈ S, Good u (q z)) :
    ContinuousOn (fun z => lap u (q z)) S := by
  refine continuousOn_of_dominated (bound := fun x => |u x|) (fun z _ => (lap_meas u _).aestronglyMeasurable) (fun z hz => ae_of_all _ fun x => good_le (h z hz) subset_rfl x) u.integrable.norm
    (ae_of_all _ fun x => ?_)
  refine continuousOn_const.mul (ContinuousOn.cexp (continuousOn_const.mul ?_))
  exact continuousOn_finsetSum _ fun i _ => (c i).mul continuousOn_const

/-- **Holomorphy inside.** -/
theorem lap_holo {Ω : Set ℂ} (o : IsOpen Ω) {q : ℂ → Fin 4 → ℂ} (d : ∀ i, DifferentiableOn ℂ (fun z => q z i) Ω) (h : ∀ z ∈ Ω, Good u (q z)) :
    DifferentiableOn ℂ (fun z => lap u (q z)) Ω := by
  intro z0 hz0
  set q' : ℂ → Fin 4 → ℂ := fun z i => deriv (fun z => q z i) z with hq'
  set M : Fin 4 → ℝ := fun i => ‖q' z0 i‖ + 1 with hM
  have c : ∀ i, ContinuousAt (fun z => q' z i) z0 := fun i => (((d i).analyticOnNhd o).deriv z0 hz0).continuousAt
  have ev : ∀ᶠ z in 𝓝 z0, ∀ i, ‖q' z i‖ ≤ M i := eventually_all.2 fun i => ((c i).norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun z hz => hz.le
  have hs := (o.mem_nhds hz0 : Ω ∈ 𝓝 z0)
  have dq : ∀ z ∈ Ω, ∀ x, HasDerivAt (fun z => (u x : ℂ) * cexp (I * dt (q z) x)) ((u x : ℂ) * (cexp (I * dt (q z) x) * (I * dt (q' z) x))) z := fun z hz x => by
    have : HasDerivAt (fun z => dt (q z) x) (dt (q' z) x) z := by
      unfold dt
      exact HasDerivAt.fun_sum fun i _ => (((d i).differentiableAt (o.mem_nhds hz)).hasDerivAt).mul_const _
    exact ((this.const_mul I).cexp).const_mul _
  have bi : Integrable fun x : Fin 4 → ℝ => (∑ i, M i) * (‖x‖ ^ 1 * ‖u x‖) := (u.integrable_pow_mul volume 1).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (F := fun z x => (u x : ℂ) * cexp (I * dt (q z) x))
    (F' := fun z x => (u x : ℂ) * (cexp (I * dt (q z) x) * (I * dt (q' z) x))) (bound := fun x => (∑ i, M i) * (‖x‖ ^ 1 * ‖u x‖)) (inter_mem hs ev)
    (Eventually.of_forall fun z => (lap_meas u _).aestronglyMeasurable) (lap_int u (h z0 hz0) subset_rfl) ?_ (ae_of_all _ fun x z hz => ?_) bi
    (ae_of_all _ fun x z hz => dq z hz.1 x)).2.differentiableAt.differentiableWithinAt
  · have c1 := dt_cont (q z0)
    have c2 := dt_cont (q' z0)
    exact ((continuous_ofReal.comp u.continuous).mul (by fun_prop)).aestronglyMeasurable
  · rw [← mul_assoc, norm_mul, norm_mul I, norm_I, one_mul, pow_one]
    have a := good_le (v := u) (h z hz.1) subset_rfl x
    have b : ‖dt (q' z) x‖ ≤ (∑ i, M i) * ‖x‖ := by
      unfold dt
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_real]
      exact mul_le_mul (hz.2 i) (norm_le_pi_norm x i) (norm_nonneg _) ((norm_nonneg _).trans (hz.2 i))
    refine (mul_le_mul a b (norm_nonneg _) (abs_nonneg _)).trans (le_of_eq ?_)
    rw [Real.norm_eq_abs]; ring

end RealTime.DsM.Th
