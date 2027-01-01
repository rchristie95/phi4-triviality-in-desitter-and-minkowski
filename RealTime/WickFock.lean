import RealTime.WickExp
import RealTime.WickStone

/-!
# The field operators on finite-particle vectors

Over a Fock space: `fin e` is the span of the vectors `Ev e [ψ₁, …, ψₙ] 0` with finitely many particles, and `ph F ψ : fin e → fin e` is the field operator
`φ(ψ) = a†(ψ) + a(ψ)`, defined by `d/dt W(i t ψ) x = i φ(ψ) x` at `t = 0` (`ph_deriv`).  It is symmetric (`ph_symm`), real linear in `ψ` (`ph_add`, `ph_smul`), and satisfies the
commutation relations (`ph_comm`).  `an F ψ` is the annihilation operator.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Real

namespace RealTime.Wick

open DSTriviality.Mink

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : K → H}

/-- `W(θ) Ev e l 0` without the Gaussian factor: the creation operators in `l` are still to be moved through the Weyl operator. -/
noncomputable def TT (e : K → H) (θ : K) : List K → List K → H
  | [], m => Ev e m θ
  | a :: l, m => TT e θ l (a :: m) - inner ℂ θ a • TT e θ l m

/-- The finite-particle vectors. -/
noncomputable def fin (e : K → H) : Submodule ℂ H := Submodule.span ℂ (Set.range fun l => Ev e l 0)

lemma Ev_fin (l : List K) : Ev e l 0 ∈ fin e := Submodule.subset_span ⟨l, rfl⟩

/-- The group `t ↦ W(i t ψ) = exp(i t φ(ψ))`. -/
noncomputable def WG [CompleteSpace H] (e : K → H) (ψ : K) (t : ℝ) : H →L[ℂ] H := Wey e ((t : ℂ) • Complex.I • ψ)

section
variable [CompleteSpace H] (F : Fock e)
include F

lemma TT_ip (θ : K) (l m : List K) (ξ : K) : inner ℂ (e ξ) (TT e θ l m) = (l.map fun a => inner ℂ ξ a - inner ℂ θ a).prod * mat ξ m * Complex.exp (inner ℂ ξ θ) := by
  induction l generalizing m with
  | nil => simp [TT, Ev_ip F]
  | cons a l ih =>
    simp only [TT, inner_sub_right, inner_smul_right, ih, mat_cons, List.map_cons, List.prod_cons]; ring

lemma Wey_adj (θ : K) (x y : H) : inner ℂ (Wey e θ x) y = inner ℂ x (Wey e (-θ) y) := by
  have h : Wey e θ (Wey e (-θ) y) = y := by
    have := congrArg (fun T : H →L[ℂ] H => T y) (Wey_mul F θ (-θ))
    have z : (inner ℂ θ (-θ)).im = 0 := by rw [inner_neg_right, Complex.neg_im, neg_eq_zero]; exact inner_self_im (𝕜 := ℂ) θ
    rw [z, add_neg_cancel, Wey_zero F] at this
    simpa using this
  conv_lhs => rw [← h]
  exact Wey_iso F _ _ _

/-- **The Weyl operators on finite-particle vectors.** -/
lemma Wey_Ev (θ : K) (l : List K) : Wey e θ (Ev e l 0) = Complex.exp (-(‖θ‖ : ℂ) ^ 2 / 2) • TT e θ l [] := by
  refine Fock.total F fun ξ => ?_
  have a : inner ℂ (e ξ) (Wey e θ (Ev e l 0)) = inner ℂ (Wey e (-θ) (e ξ)) (Ev e l 0) := by rw [Wey_adj F, neg_neg]
  rw [a, Wey_e F, inner_smul_left, Ev_ip F, inner_smul_right, TT_ip F, inner_zero_right, Complex.exp_zero, ← Complex.exp_conj, map_sub, inner_conj_symm, inner_neg_right, norm_neg, sub_neg_eq_add, Complex.exp_add]
  have b : mat (ξ + -θ) l = (l.map fun a => inner ℂ ξ a - inner ℂ θ a).prod := by
    unfold mat; congr 1; refine List.map_congr_left fun a _ => ?_
    rw [inner_add_left, inner_neg_left]; ring
  rw [b]
  simp only [map_div₀, map_neg, map_pow, Complex.conj_ofReal, map_ofNat, mat, List.map_nil, List.prod_nil]; ring

omit F [CompleteSpace H] in
lemma TT_zero (l m : List K) : TT e 0 l m ∈ fin e := by
  induction l generalizing m with
  | nil => exact Ev_fin m
  | cons a l ih => simp only [TT, inner_zero_left, zero_smul, sub_zero]; exact ih _

lemma TT_deriv (η : K) (l m : List K) : ∃ y ∈ fin e, HasDerivAt (fun t : ℝ => TT e ((t : ℂ) • η) l m) y 0 := by
  induction l generalizing m with
  | nil =>
    refine ⟨_, Ev_fin (η :: m), ?_⟩
    have := HasDerivAt.scomp_of_eq (0 : ℝ) (Ev_deriv F m 0 η) (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))) (by simp)
    simpa [TT, Function.comp_def] using this
  | cons a l ih =>
    obtain ⟨y1, h1, d1⟩ := ih (a :: m)
    obtain ⟨y2, h2, d2⟩ := ih m
    have d3 : HasDerivAt (fun t : ℝ => inner ℂ ((t : ℂ) • η) a) (inner ℂ η a) 0 := by
      have : HasDerivAt (fun t : ℝ => (t : ℂ) * inner ℂ η a) (1 * inner ℂ η a) 0 := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const _
      rw [one_mul] at this
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [inner_smul_left, Complex.conj_ofReal]
    refine ⟨_, ?_, d1.sub (d3.smul d2)⟩
    refine sub_mem h1 (add_mem (Submodule.smul_mem _ _ h2) ?_)
    refine Submodule.smul_mem _ _ ?_
    rw [Complex.ofReal_zero, zero_smul]; exact TT_zero _ _

/-- On finite-particle vectors the Weyl group is differentiable, and the derivative is again a finite-particle vector. -/
lemma fin_deriv (ψ : K) {x : H} (hx : x ∈ fin e) : ∃ y ∈ fin e, HasDerivAt (fun t => WG e ψ t x) (Complex.I • y) 0 := by
  suffices ∃ y ∈ fin e, HasDerivAt (fun t => WG e ψ t x) y 0 by
    obtain ⟨y, hy, d⟩ := this
    refine ⟨-Complex.I • y, Submodule.smul_mem _ _ hy, ?_⟩
    rwa [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨y, hy, d⟩ := TT_deriv F (Complex.I • ψ) l []
    refine ⟨y, hy, ?_⟩
    simp only [WG, Wey_Ev F]
    have g : HasDerivAt (fun t : ℝ => Complex.exp (-(‖(t : ℂ) • Complex.I • ψ‖ : ℂ) ^ 2 / 2)) 0 0 := by
      have a : HasDerivAt (fun z : ℂ => Complex.exp (-(z ^ 2 * ‖ψ‖ ^ 2) / 2)) (Complex.exp (-(0 ^ 2 * ‖ψ‖ ^ 2) / 2) * (-(((2 : ℕ) * 0 ^ (2 - 1)) * ‖ψ‖ ^ 2) / 2)) 0 :=
        ((((hasDerivAt_pow 2 (0 : ℂ)).mul_const _).neg).div_const 2).cexp
      have := a.comp_ofReal (z := 0)
      refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [norm_smul, Complex.norm_I, one_mul, Complex.norm_real]
      congr 2; rw [← Complex.ofReal_pow, mul_pow, Real.norm_eq_abs, sq_abs]; push_cast; ring
    refine (g.smul d).congr_deriv ?_
    simp
  | zero => exact ⟨0, zero_mem _, by simpa using hasDerivAt_const (0 : ℝ) (0 : H)⟩
  | add x y _ _ a b =>
    obtain ⟨x', hx, dx⟩ := a; obtain ⟨y', hy, dy⟩ := b
    exact ⟨_, add_mem hx hy, by simpa using dx.fun_add dy⟩
  | smul c x _ a =>
    obtain ⟨x', hx, dx⟩ := a
    exact ⟨_, Submodule.smul_mem _ c hx, by simpa using dx.fun_const_smul c⟩

lemma WG_group (ψ : K) : UGroup (WG e ψ) where
  zero := by unfold WG; rw [Complex.ofReal_zero, zero_smul, Wey_zero F]
  add s t := by
    unfold WG
    rw [Wey_mul F, ← add_smul]
    have : (inner ℂ ((s : ℂ) • Complex.I • ψ) ((t : ℂ) • Complex.I • ψ)).im = 0 := by
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.im_ofReal_mul]
      exact mul_eq_zero_of_right _ (inner_self_im (𝕜 := ℂ) _)
    rw [this]; simp
  iso t x y := Wey_iso F _ x y
  cont x := (Wey_cont F x).comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) • Complex.I • ψ)

end

end RealTime.Wick
