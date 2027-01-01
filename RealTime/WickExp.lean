import DSTriviality.Fock

/-!
# Derivatives of exponential vectors

Over a Fock space with exponential vectors `e χ`, `Ev e [ψ₁, …, ψₙ] χ = ∂_ψ₁ ⋯ ∂_ψₙ e(χ)`.  At `χ = 0` these are the vectors `a†(ψ₁) ⋯ a†(ψₙ) Ω` with finitely many particles.
They are constructed as Cauchy integrals, and determined by `⟨e ξ, Ev e l χ⟩ = ∏ ⟨ξ, ψᵢ⟩ exp ⟨ξ, χ⟩` (`Ev_ip`).  The Weyl operators act on them by an explicit formula (`Wey_Ev`), which shows that
`t ↦ W(i t ψ) x` is differentiable for these `x`, with a derivative of the same form (`fin_deriv`).
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Real

namespace RealTime.Wick

open DSTriviality.Mink

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `∂_ψ₁ ⋯ ∂_ψₙ e(χ)`, as a Cauchy integral. -/
noncomputable def Ev (e : K → H) : List K → K → H
  | [], χ => e χ
  | ψ :: l, χ => (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(0, 1), ((z - 0) ^ 2)⁻¹ • Ev e l (χ + z • ψ)

/-- `∏ ⟨ξ, ψᵢ⟩`. -/
noncomputable def mat (ξ : K) (l : List K) : ℂ := (l.map fun ψ => inner ℂ ξ ψ).prod

variable {e : K → H} (F : Fock e)
include F

lemma Fock.total {x y : H} (h : ∀ ξ, inner ℂ (e ξ) x = inner ℂ (e ξ) y) : x = y := by
  refine F.dense.eq_of_inner_right ℂ fun z hz => ?_
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨ξ, rfl⟩ := hz; exact h ξ
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_left, inner_add_left, ha, hb]
  | smul c a _ ha => rw [inner_smul_left, inner_smul_left, ha]

variable [CompleteSpace H]

omit [CompleteSpace H] in
lemma Ev_cont (l : List K) : Continuous (Ev e l) := by
  induction l with
  | nil => exact F.cont
  | cons ψ l ih =>
    refine Continuous.const_smul ?_ _
    unfold circleIntegral
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun χ θ => deriv (circleMap 0 1) θ • ((circleMap 0 1 θ - 0) ^ 2)⁻¹ • Ev e l (χ + circleMap 0 1 θ • ψ)) ?_ _ _
    have c : Continuous (circleMap 0 1) := continuous_circleMap 0 1
    have n : ∀ θ, (circleMap 0 1 θ - 0) ^ 2 ≠ 0 := fun θ => by rw [sub_zero]; exact pow_ne_zero _ (circleMap_ne_center one_ne_zero)
    simp only [deriv_circleMap, Function.uncurry_def]
    refine Continuous.smul (by fun_prop) (Continuous.smul (Continuous.inv₀ (by fun_prop) fun x => n _) (by fun_prop))

omit F in
lemma ip_circle {f : ℂ → H} (hf : Continuous f) (x : H) {g : ℂ → ℂ} (hg : ContinuousOn g (Metric.sphere 0 1)) :
    inner ℂ x (∮ z in C(0, 1), g z • f z) = ∮ z in C(0, 1), g z • inner ℂ x (f z) := by
  have c : Continuous (circleMap 0 1) := continuous_circleMap 0 1
  have k1 : Continuous fun θ => g (circleMap 0 1 θ) := hg.comp_continuous c fun θ => circleMap_mem_sphere _ zero_le_one _
  have k2 : Continuous fun θ => circleMap 0 1 θ * Complex.I := by fun_prop
  have k3 : Continuous fun θ => f (circleMap 0 1 θ) := hf.comp c
  have i : IntervalIntegrable (fun θ => (circleMap 0 1 θ * Complex.I) • g (circleMap 0 1 θ) • f (circleMap 0 1 θ)) volume 0 (2 * π) := (k2.smul (k1.smul k3)).intervalIntegrable _ _
  have := (innerSL ℂ x).intervalIntegral_comp_comm i
  unfold circleIntegral
  simp only [deriv_circleMap]
  refine Eq.trans this.symm ?_
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [innerSL_apply_apply, inner_smul_right, smul_eq_mul]

omit F in
lemma sq_contOn : ContinuousOn (fun z : ℂ => ((z - 0) ^ 2)⁻¹) (Metric.sphere 0 1) := by
  have a : ContinuousOn (fun z : ℂ => (z - 0) ^ 2) (Metric.sphere 0 1) := (by fun_prop : Continuous fun z : ℂ => (z - 0) ^ 2).continuousOn
  refine a.inv₀ fun z hz => ?_
  rw [mem_sphere_zero_iff_norm] at hz
  exact pow_ne_zero _ (by rw [sub_zero]; rintro rfl; rw [norm_zero] at hz; exact zero_ne_one hz)

omit F [CompleteSpace H] in
lemma mat_cons (ξ ψ : K) (l : List K) : mat ξ (ψ :: l) = inner ℂ ξ ψ * mat ξ l := by simp [mat]

lemma Ev_ip (l : List K) (ξ χ : K) : inner ℂ (e ξ) (Ev e l χ) = mat ξ l * Complex.exp (inner ℂ ξ χ) := by
  induction l generalizing χ with
  | nil => simp [Ev, mat, F.ip]
  | cons ψ l ih =>
    have c : Continuous fun z : ℂ => Ev e l (χ + z • ψ) := (Ev_cont F l).comp (by fun_prop)
    simp only [Ev]
    rw [inner_smul_right, ip_circle c _ sq_contOn]
    simp only [ih, inner_add_right, inner_smul_right]
    set f : ℂ → ℂ := fun z => mat ξ l * Complex.exp (inner ℂ ξ χ + z * inner ℂ ξ ψ) with hf
    have fd : Differentiable ℂ f := by fun_prop
    have := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable (U := Set.univ) isOpen_univ (Set.subset_univ _) fd.differentiableOn (Metric.mem_ball_self (x := (0 : ℂ)) one_pos)
    rw [smul_eq_mul] at this
    refine this.trans ?_
    have d : HasDerivAt f (mat ξ l * (Complex.exp (inner ℂ ξ χ + 0 * inner ℂ ξ ψ) * (1 * inner ℂ ξ ψ))) 0 :=
      ((((hasDerivAt_id (0 : ℂ)).mul_const _).const_add _).cexp).const_mul _
    rw [d.deriv, mat_cons]; simp only [zero_mul, add_zero, one_mul]; ring

/-- A continuous curve with holomorphic matrix elements is holomorphic. -/
lemma holo {g : ℂ → H} (c : Continuous g) (h : ∀ ξ, Differentiable ℂ fun z => inner ℂ (e ξ) (g z)) : DifferentiableOn ℂ g (Metric.ball 0 1) := by
  have ci : CircleIntegrable g 0 1 := c.continuousOn.circleIntegrable zero_le_one
  have G := hasFPowerSeriesOn_cauchy_integral (R := 1) (by simpa using ci) one_pos
  have eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(0, 1), (z - w)⁻¹ • g z = g w := fun w hw => by
    refine Fock.total F fun ξ => ?_
    have k : ContinuousOn (fun z : ℂ => (z - w)⁻¹) (Metric.sphere 0 1) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun z hz => sub_ne_zero.2 ?_
      rintro rfl
      rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff] at hw; linarith
    rw [inner_smul_right, ip_circle c _ k]
    have := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (s := ∅) (f := fun z => inner ℂ (e ξ) (g z)) Set.countable_empty hw (h ξ).continuous.continuousOn
      fun z _ => (h ξ) z
    rw [smul_eq_mul] at this; exact this
  have d := G.differentiableOn
  rw [show Metric.eball (0 : ℂ) ((1 : NNReal) : ENNReal) = Metric.ball 0 1 from by simpa using Metric.eball_coe (x := (0 : ℂ)) (ε := 1)] at d
  exact d.congr fun w hw => by simpa using (eq w hw).symm

/-- The derivative in the direction `ψ`. -/
lemma Ev_deriv (l : List K) (χ ψ : K) : HasDerivAt (fun z : ℂ => Ev e l (χ + z • ψ)) (Ev e (ψ :: l) χ) 0 := by
  have c : Continuous fun z : ℂ => Ev e l (χ + z • ψ) := (Ev_cont F l).comp (by fun_prop)
  have h := holo F c fun ξ => by
    simp only [Ev_ip F, inner_add_right, inner_smul_right]; fun_prop
  have d := (h 0 (Metric.mem_ball_self one_pos)).differentiableAt (Metric.ball_mem_nhds _ one_pos)
  refine d.hasDerivAt.congr_deriv (Fock.total F fun ξ => ?_)
  have a := (innerSL ℂ (e ξ)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) d.hasDerivAt
  refine (a.unique (f := fun z : ℂ => inner ℂ (e ξ) (Ev e l (χ + z • ψ))) ?_)
  simp only [Ev_ip F, inner_add_right, inner_smul_right, mat_cons]
  have d : HasDerivAt (fun z : ℂ => mat ξ l * Complex.exp (inner ℂ ξ χ + z * inner ℂ ξ ψ)) (mat ξ l * (Complex.exp (inner ℂ ξ χ + 0 * inner ℂ ξ ψ) * (1 * inner ℂ ξ ψ))) 0 :=
    ((((hasDerivAt_id (0 : ℂ)).mul_const _).const_add _).cexp).const_mul _
  refine d.congr_deriv ?_
  simp only [zero_mul, add_zero, one_mul]; ring

end RealTime.Wick
