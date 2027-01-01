import RealTime.WickFock

/-!
# The field operators: algebra

`ph F ψ : fin e → fin e` is the field operator `φ(ψ)`, defined by `d/dt W(i t ψ) x = i φ(ψ) x` at `t = 0`.  It is symmetric, real linear in `ψ`, satisfies the commutation relations, and
transforms covariantly under second quantisation.  `an F ψ = (φ(ψ) + i φ(iψ))/2` is the annihilation operator; it kills the vacuum, and `[an ψ, φ(χ)] = ⟨ψ, χ⟩`.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Real

namespace RealTime.Wick

open DSTriviality.Mink

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : K → H} [CompleteSpace H] (F : Fock e)

/-- The field operator `φ(ψ)` on finite-particle vectors. -/
noncomputable def ph (ψ : K) : fin e →ₗ[ℂ] fin e where
  toFun x := ⟨_, (fin_deriv F ψ x.2).choose_spec.1⟩
  map_add' x y := by
    refine Subtype.ext (smul_right_injective H Complex.I_ne_zero ?_)
    have a := (fin_deriv F ψ x.2).choose_spec.2
    have b := (fin_deriv F ψ y.2).choose_spec.2
    refine (fin_deriv F ψ (x + y).2).choose_spec.2.unique ?_
    simpa [smul_add] using a.fun_add b
  map_smul' c x := by
    refine Subtype.ext (smul_right_injective H Complex.I_ne_zero ?_)
    have a := (fin_deriv F ψ x.2).choose_spec.2
    refine (fin_deriv F ψ (c • x).2).choose_spec.2.unique ?_
    simpa [smul_comm c] using a.fun_const_smul c

/-- **`φ(ψ)` is the generator of the Weyl group.** -/
lemma ph_deriv (ψ : K) (x : fin e) : HasDerivAt (fun t => WG e ψ t (x : H)) (Complex.I • (ph F ψ x : H)) 0 := (fin_deriv F ψ x.2).choose_spec.2

lemma ph_eq {ψ : K} {x y : fin e} (h : HasDerivAt (fun t => WG e ψ t (x : H)) (Complex.I • (y : H)) 0) : ph F ψ x = y :=
  Subtype.ext (smul_right_injective H Complex.I_ne_zero ((ph_deriv F ψ x).unique h))

lemma ph_symm (ψ : K) (x y : fin e) : inner ℂ (ph F ψ x : H) (y : H) = inner ℂ (x : H) (ph F ψ y : H) := (WG_group F ψ).symm (ph_deriv F ψ x) (ph_deriv F ψ y)

/-- The vacuum. -/
noncomputable def vac (e : K → H) : fin e := ⟨e 0, Ev_fin (e := e) []⟩

include F in
lemma fin_dense : Dense (fin e : Set H) := by
  refine (Submodule.dense_iff_topologicalClosure_eq_top).2 (top_le_iff.1 ?_)
  rw [← (Submodule.dense_iff_topologicalClosure_eq_top).1 F.dense]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨χ, rfl⟩
  -- the Taylor series of `z ↦ e (z χ)`
  have D : ∀ n, ∀ z : ℂ, HasDerivAt (fun z : ℂ => Ev e (List.replicate n χ) (z • χ)) (Ev e (List.replicate (n + 1) χ) (z • χ)) z := fun n z => by
    have a := Ev_deriv F (List.replicate n χ) (z • χ) χ
    have b := HasDerivAt.comp_sub_const (x := z) (a := z) (f := fun w => Ev e (List.replicate n χ) (z • χ + w • χ)) (f' := Ev e (χ :: List.replicate n χ) (z • χ)) (by simpa using a)
    refine b.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp only [← add_smul, add_sub_cancel]
  have I : ∀ n, iteratedDeriv n (fun z : ℂ => e (z • χ)) = fun z : ℂ => Ev e (List.replicate n χ) (z • χ) := fun n => by
    induction n with
    | zero => rw [iteratedDeriv_zero]; rfl
    | succ n ih => rw [iteratedDeriv_succ, ih]; exact funext fun z => (D n z).deriv
  have df : Differentiable ℂ fun z : ℂ => e (z • χ) := fun z => (D 0 z).differentiableAt
  have S := Complex.hasSum_taylorSeries_of_entire df 0 1
  rw [one_smul] at S
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto S (Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun n _ => ?_
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ ?_))
  rw [I]; simp only [zero_smul]; exact Ev_fin _

include F in
lemma fin_ext {x y : fin e} (h : ∀ z : fin e, inner ℂ (z : H) (x : H) = inner ℂ (z : H) (y : H)) : x = y :=
  Subtype.ext ((fin_dense F).eq_of_inner_right ℂ fun z hz => h ⟨z, hz⟩)

lemma im_I (ψ χ : K) : inner ℂ (Complex.I • ψ) (Complex.I • χ) = inner ℂ ψ χ := by
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

include F in
lemma WG_neg (ψ : K) (t : ℝ) (x y : H) : inner ℂ (WG e ψ t x) y = inner ℂ x (WG e ψ (-t) y) := (WG_group F ψ).adj t x y

/-- Derivatives of matrix elements of products of two Weyl operators. -/
lemma two_deriv (ψ χ : K) (x y : fin e) : HasDerivAt (fun t => inner ℂ (WG e ψ (-t) (y : H)) (WG e χ t (x : H))) (Complex.I * (inner ℂ (y : H) (ph F ψ x : H) + inner ℂ (y : H) (ph F χ x : H))) 0 := by
  have a := HasDerivAt.scomp_of_eq (0 : ℝ) (ph_deriv F ψ y) (hasDerivAt_neg (0 : ℝ)) (by simp)
  have := a.inner ℂ (ph_deriv F χ x)
  refine this.congr_deriv ?_
  simp only [Function.comp, neg_zero, (WG_group F _).zero, one_ap, neg_smul, one_smul, inner_neg_left, inner_smul_left, inner_smul_right, Complex.conj_I, ph_symm]
  ring

lemma ph_add (ψ χ : K) : ph F (ψ + χ) = ph F ψ + ph F χ := by
  refine LinearMap.ext fun x => ph_eq F ?_
  obtain ⟨y', hy', d⟩ := fin_deriv F (ψ + χ) x.2
  suffices (⟨y', hy'⟩ : fin e) = (ph F ψ + ph F χ) x by rw [← this]; exact d
  refine fin_ext F fun z => ?_
  have a := (hasDerivAt_const (0 : ℝ) (z : H)).inner ℂ d
  have g : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((t ^ 2 * (inner ℂ ψ χ).im : ℝ) : ℂ))) 0 0 := by
    have a : HasDerivAt (fun t : ℝ => t ^ 2 * (inner ℂ ψ χ).im) 0 0 := by simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (inner ℂ ψ χ).im
    simpa using ((a.ofReal_comp).const_mul Complex.I).cexp
  have b := g.mul (two_deriv F ψ χ x z)
  have e1 : ∀ t : ℝ, inner ℂ (z : H) (WG e (ψ + χ) t (x : H)) = Complex.exp (Complex.I * ((t ^ 2 * (inner ℂ ψ χ).im : ℝ) : ℂ)) * inner ℂ (WG e ψ (-t) (z : H)) (WG e χ t (x : H)) := fun t => by
    rw [WG_neg F, neg_neg]
    have := congrArg (fun T : H →L[ℂ] H => T (x : H)) (Wey_mul F ((t : ℂ) • Complex.I • ψ) ((t : ℂ) • Complex.I • χ))
    have this : WG e ψ t (WG e χ t (x : H)) = Complex.exp (-Complex.I * ((inner ℂ ((t : ℂ) • Complex.I • ψ) ((t : ℂ) • Complex.I • χ)).im : ℂ)) • Wey e ((t : ℂ) • Complex.I • ψ + (t : ℂ) • Complex.I • χ) (x : H) := this
    have k : (inner ℂ ((t : ℂ) • Complex.I • ψ) ((t : ℂ) • Complex.I • χ)).im = t ^ 2 * (inner ℂ ψ χ).im := by
      rw [inner_smul_left, inner_smul_right, im_I, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.im_ofReal_mul, sq]
    rw [this, inner_smul_right, ← mul_assoc, ← Complex.exp_add, k, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul, ← smul_add, ← smul_add]; rfl
  have c := a.unique (b.congr_of_eventuallyEq (Eventually.of_forall e1))
  simp only [inner_zero_left, add_zero, zero_mul, zero_add, inner_smul_right] at c
  have c : Complex.I * inner ℂ (z : H) y' = Complex.I * (inner ℂ (z : H) (ph F ψ x : H) + inner ℂ (z : H) (ph F χ x : H)) := by simpa using c
  simpa [inner_add_right] using mul_left_cancel₀ Complex.I_ne_zero c

lemma ph_smul (c : ℝ) (ψ : K) : ph F ((c : ℂ) • ψ) = (c : ℂ) • ph F ψ := by
  refine LinearMap.ext fun x => ph_eq F ?_
  have a := HasDerivAt.scomp_of_eq (0 : ℝ) (ph_deriv F ψ x) ((hasDerivAt_id (0 : ℝ)).const_mul c) (by simp)
  refine (a.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · simp [smul_comm c]
  · simp only [WG, Function.comp, id]; congr 2; push_cast; rw [mul_smul, smul_comm, smul_comm Complex.I]; simp only [smul_smul]; congr 1; ring

/-- **The canonical commutation relations** `[φ(ψ), φ(χ)] = 2i Im ⟨ψ, χ⟩`. -/
theorem ph_comm (ψ χ : K) : ph F ψ * ph F χ - ph F χ * ph F ψ = (2 * Complex.I * ((inner ℂ ψ χ).im : ℂ)) • 1 := by
  refine LinearMap.ext fun x => fin_ext F fun y => ?_
  set c := (inner ℂ ψ χ).im with hc
  -- exchange the Weyl operators
  have ex : ∀ s t : ℝ, inner ℂ (WG e ψ (-s) (y : H)) (WG e χ t (x : H)) = Complex.exp (-(2 * Complex.I * ((s * c : ℝ) : ℂ)) * (t : ℂ)) * inner ℂ (WG e χ (-t) (y : H)) (WG e ψ s (x : H)) := fun s t => by
    rw [WG_neg F, WG_neg F, neg_neg, neg_neg]
    have h1 := congrArg (fun T : H →L[ℂ] H => T (x : H)) (Wey_mul F ((s : ℂ) • Complex.I • ψ) ((t : ℂ) • Complex.I • χ))
    have h1 : WG e ψ s (WG e χ t (x : H)) = Complex.exp (-Complex.I * ((inner ℂ ((s : ℂ) • Complex.I • ψ) ((t : ℂ) • Complex.I • χ)).im : ℂ)) • Wey e ((s : ℂ) • Complex.I • ψ + (t : ℂ) • Complex.I • χ) (x : H) := h1
    have h2 := congrArg (fun T : H →L[ℂ] H => T (x : H)) (Wey_mul F ((t : ℂ) • Complex.I • χ) ((s : ℂ) • Complex.I • ψ))
    have h2 : WG e χ t (WG e ψ s (x : H)) = Complex.exp (-Complex.I * ((inner ℂ ((t : ℂ) • Complex.I • χ) ((s : ℂ) • Complex.I • ψ)).im : ℂ)) • Wey e ((t : ℂ) • Complex.I • χ + (s : ℂ) • Complex.I • ψ) (x : H) := h2
    have k1 : (inner ℂ ((s : ℂ) • Complex.I • ψ) ((t : ℂ) • Complex.I • χ)).im = s * t * c := by
      rw [inner_smul_left, inner_smul_right, im_I, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.im_ofReal_mul]
    have k2 : (inner ℂ ((t : ℂ) • Complex.I • χ) ((s : ℂ) • Complex.I • ψ)).im = -(s * t * c) := by rw [← inner_conj_symm, Complex.conj_im, k1]
    rw [h1, h2, k1, k2, add_comm ((t : ℂ) • Complex.I • χ), inner_smul_right, inner_smul_right, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  -- first derivative
  have d1 : ∀ s : ℝ, inner ℂ (WG e ψ (-s) (y : H)) (Complex.I • (ph F χ x : H)) = -(2 * Complex.I * ((s * c : ℝ) : ℂ)) * inner ℂ (y : H) (WG e ψ s (x : H)) + inner ℂ (-(Complex.I • (ph F χ y : H))) (WG e ψ s (x : H)) := fun s => by
    have a := (hasDerivAt_const (0 : ℝ) (WG e ψ (-s) (y : H))).inner ℂ (ph_deriv F χ x)
    have b1 : HasDerivAt (fun t : ℝ => Complex.exp (-(2 * Complex.I * ((s * c : ℝ) : ℂ)) * (t : ℂ))) (-(2 * Complex.I * ((s * c : ℝ) : ℂ))) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (-(2 * Complex.I * ((s * c : ℝ) : ℂ)))).cexp
      simpa using this
    have b2 := (HasDerivAt.scomp_of_eq (0 : ℝ) (ph_deriv F χ y) (hasDerivAt_neg (0 : ℝ)) (by simp)).inner ℂ (hasDerivAt_const (0 : ℝ) (WG e ψ s (x : H)))
    have b := b1.mul b2
    have := a.unique (b.congr_of_eventuallyEq (Eventually.of_forall fun t => ex s t))
    simpa [(WG_group F χ).zero, one_ap] using this
  -- second derivative
  have a := (HasDerivAt.scomp_of_eq (0 : ℝ) (ph_deriv F ψ y) (hasDerivAt_neg (0 : ℝ)) (by simp)).inner ℂ (hasDerivAt_const (0 : ℝ) (Complex.I • (ph F χ x : H)))
  have b1 : HasDerivAt (fun s : ℝ => -(2 * Complex.I * ((s * c : ℝ) : ℂ))) (-(2 * Complex.I * (c : ℂ))) 0 := by
    have := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (c : ℂ)).const_mul (2 * Complex.I)).neg
    simpa [Pi.neg_def] using this
  have b2 := (hasDerivAt_const (0 : ℝ) (y : H)).inner ℂ (ph_deriv F ψ x)
  have b3 := (hasDerivAt_const (0 : ℝ) (-(Complex.I • (ph F χ y : H)))).inner ℂ (ph_deriv F ψ x)
  have u := a.unique (((b1.mul b2).add b3).congr_of_eventuallyEq (Eventually.of_forall fun s => d1 s))
  simp only [(WG_group F ψ).zero, one_ap, inner_neg_left, inner_smul_left, inner_smul_right, Complex.conj_I, inner_zero_left, inner_zero_right, neg_smul, one_smul, Complex.ofReal_zero, zero_mul, mul_zero,
    neg_zero, add_zero, zero_add, ph_symm] at u
  change inner ℂ (y : H) (((ph F ψ * ph F χ - ph F χ * ph F ψ) x : fin e) : H) = inner ℂ (y : H) ((((2 * Complex.I * (c : ℂ)) • (1 : Module.End ℂ (fin e))) x : fin e) : H)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right]
  have i2 := Complex.I_sq
  linear_combination (-1) * u + (inner ℂ (y : H) (ph F ψ (ph F χ x) : H) - inner ℂ (y : H) (ph F χ (ph F ψ x) : H)) * i2

end RealTime.Wick
