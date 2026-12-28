import FixedCoupling.RgStH7c
/-!
# Package STEPOK, part 1: calculus for the clause `fl_QuadV`

* `flA_taylor`: the remainder of second order of a holomorphic function, from a bound on a disc. `flA_cauchy`: its derivative.
* `flA_der10`, `flA_der01`: `st_der` in one direction is the derivative along that line (only differentiability along the line is used).
* `flA_hasDeriv`: the derivative of `t ↦ l(A(t)) - b(A(t),A(t))` for a linear map `l` and a bilinear map `b`, by coefficients.
* `flA_alg`: the remainder of second order of `A ↦ l A - b(A,A)`.
-/
open Finset Metric
open scoped Topology
namespace Rg

section scalar
theorem flA_cauchy {f : ℂ → ℂ} {R r M : ℝ} (hr : 0 < r) (hrR : r < R) (hf : DifferentiableOn ℂ f (ball 0 R)) (hM : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M) :
    ‖deriv f 0‖ ≤ M / r := by
  have h1 : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hf.diffContOnCl_ball h1) fun z hz => hM z (h1 (sphere_subset_closedBall hz))

theorem flA_taylor {f : ℂ → ℂ} {R r M : ℝ} (hr : 1 ≤ r) (hrR : r < R) (hf : DifferentiableOn ℂ f (ball 0 R)) (hM : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M) :
    ‖f 1 - f 0 - deriv f 0‖ ≤ 3 * M / r ^ 2 := by
  have r0 : 0 < r := by linarith
  have h1 : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have n0 : ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (r0.trans hrR)
  have d1 : DifferentiableOn ℂ (dslope f 0) (ball 0 R) := (Complex.differentiableOn_dslope n0).2 hf
  have d2 : DifferentiableOn ℂ (dslope (dslope f 0) 0) (ball 0 R) := (Complex.differentiableOn_dslope n0).2 d1
  have e : ∀ z : ℂ, z ≠ 0 → dslope (dslope f 0) 0 z = z⁻¹ * (z⁻¹ * (f z - f 0) - deriv f 0) := fun z hz => by
    rw [dslope_of_ne _ hz, slope_def_module, dslope_same, dslope_of_ne _ hz, slope_def_module]; simp
  have key : ‖dslope (dslope f 0) 0 1‖ ≤ 3 * M / r ^ 2 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (d2.diffContOnCl_ball h1) (fun z hz => ?_)
      (by rw [closure_ball _ r0.ne']; simpa using hr)
    rw [frontier_ball _ r0.ne'] at hz
    have hz1 : ‖z‖ = r := by simpa using hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz1; linarith
    have b1 := hM z (h1 (sphere_subset_closedBall hz))
    have b2 := hM 0 (mem_ball_self (r0.trans hrR))
    have b3 := flA_cauchy r0 hrR hf hM
    rw [e z hz0, norm_mul, norm_inv, hz1]
    have b4 : ‖z⁻¹ * (f z - f 0) - deriv f 0‖ ≤ 3 * M / r := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_inv, hz1]
      have b5 : r⁻¹ * ‖f z - f 0‖ ≤ r⁻¹ * (M + M) := by gcongr; exact (norm_sub_le _ _).trans (add_le_add b1 b2)
      calc _ ≤ r⁻¹ * (M + M) + M / r := add_le_add b5 b3
        _ = _ := by field_simp; ring
    calc _ ≤ r⁻¹ * (3 * M / r) := by gcongr
      _ = _ := by field_simp
  rw [e 1 one_ne_zero] at key
  simpa using key
end scalar

section der
theorem flA_coord {σ : Type*} [Fintype σ] {f : ℂ → ℂ} {a : ℂ} (h : HasDerivAt f a 0) (i : σ) :
    HasFDerivAt (fun z : σ → ℂ => f (z i)) (a • (ContinuousLinearMap.proj i : (σ → ℂ) →L[ℂ] ℂ)) 0 := by
  have h2 : HasFDerivAt (fun z : σ → ℂ => z i) (ContinuousLinearMap.proj i : (σ → ℂ) →L[ℂ] ℂ) 0 :=
    (ContinuousLinearMap.proj i : (σ → ℂ) →L[ℂ] ℂ).hasFDerivAt
  have h1 : HasDerivAt f a ((fun z : σ → ℂ => z i) 0) := h
  exact h1.comp_hasFDerivAt (0 : σ → ℂ) h2
variable {L N j : ℕ} [NeZero L] {F : st_Pot L N → st_Act L N j → ℂ} {V : st_Pot L N} {K : st_Act L N j}
theorem flA_der10 {dV : Fin 1 → st_Pot L N} {dK : Fin 0 → st_Act L N j} {a : ℂ} (h : HasDerivAt (fun t : ℂ => F (V + t • dV 0) K) a 0) :
    st_der F V K dV dK = a := by
  have h1 : st_der F V K dV dK = fderiv ℂ (st_line F V K dV dK) 0 (Pi.single (.inl 0) 1) := iteratedFDeriv_one_apply _
  have e : st_line F V K dV dK = fun z => F (V + z (.inl 0) • dV 0) K := by funext z; simp [st_line]
  rw [h1, e, (flA_coord h (Sum.inl 0 : Fin 1 ⊕ Fin 0)).fderiv]; simp
theorem flA_der01 {dV : Fin 0 → st_Pot L N} {dK : Fin 1 → st_Act L N j} {a : ℂ} (h : HasDerivAt (fun t : ℂ => F V (K + t • dK 0)) a 0) :
    st_der F V K dV dK = a := by
  have h1 : st_der F V K dV dK = fderiv ℂ (st_line F V K dV dK) 0 (Pi.single (.inr 0) 1) := iteratedFDeriv_one_apply _
  have e : st_line F V K dV dK = fun z => F V (K + z (.inr 0) • dK 0) := by funext z; simp [st_line]
  rw [h1, e, (flA_coord h (Sum.inr 0 : Fin 0 ⊕ Fin 1)).fderiv]; simp
end der

section quad
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
theorem flA_hasDeriv (l : (ι → κ → ℂ) →ₗ[ℂ] ι → κ → ℂ) (b : (ι → κ → ℂ) →ₗ[ℂ] (ι → κ → ℂ) →ₗ[ℂ] ι → κ → ℂ) {A : ℂ → ι → κ → ℂ} {A' : ι → κ → ℂ}
    (h : ∀ x S, HasDerivAt (fun t => A t x S) (A' x S) 0) (x S) :
    HasDerivAt (fun t => (l (A t) - b (A t) (A t)) x S) ((l A' - (b (A 0) A' + b A' (A 0))) x S) 0 := by
  have h1 : HasDerivAt A A' 0 := hasDerivAt_pi.2 fun x => hasDerivAt_pi.2 fun S => h x S
  have h2 : HasDerivAt (fun t => l (A t)) (l A') 0 := l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℂ) h1
  have h3 : HasDerivAt (fun t => b (A t) (A t)) (b (A 0) A' + b A' (A 0)) 0 := by
    have := b.toContinuousBilinearMap.hasFDerivAt_of_bilinear h1.hasFDerivAt h1.hasFDerivAt
    simpa using this.hasDerivAt
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (h2.sub h3) x) S

theorem flA_alg {E : Type*} [AddCommGroup E] [Module ℂ E] (l : E →ₗ[ℂ] E) (b : E →ₗ[ℂ] E →ₗ[ℂ] E) (A A₀ d₁ d₂ : E) :
    (l A - b A A) - (l A₀ - b A₀ A₀) - ((l d₁ - (b A₀ d₁ + b d₁ A₀)) + (l d₂ - (b A₀ d₂ + b d₂ A₀))) =
      l (A - A₀ - (d₁ + d₂)) - (b (A - A₀ - (d₁ + d₂)) A₀ + b A₀ (A - A₀ - (d₁ + d₂)) + b (A - A₀) (A - A₀)) := by
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]; abel
end quad
end Rg
