import RealTime.SpecCircle
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The generator of a representation of the circle

`En V` is the unbounded operator `∑ n Pr V n` on its natural domain.  It is self-adjoint (`En_sa`), and it is the generator of `V` in the sense of Stone's theorem: a vector is in the domain
exactly if `t ↦ V t x` is differentiable, and then the derivative is `i V t (En V x)` (`En_deriv`, `En_dom`).
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The domain: the vectors `x` for which `∑ n Pr V n x` exists. -/
def EnD (V : ℝ → H →L[ℂ] H) : Submodule ℂ H where
  carrier := {x | ∃ w, ∀ n : ℤ, Pr V n w = (n : ℂ) • Pr V n x}
  add_mem' := by rintro x y ⟨w, h⟩ ⟨z, k⟩; exact ⟨w + z, fun n => by rw [map_add, map_add, h, k, smul_add]⟩
  zero_mem' := ⟨0, fun n => by rw [map_zero, smul_zero]⟩
  smul_mem' := by rintro c x ⟨w, h⟩; exact ⟨c • w, fun n => by rw [map_smul, map_smul, h, smul_comm]⟩

/-- Its value. -/
noncomputable def EnF (V : ℝ → H →L[ℂ] H) (x : EnD V) : H := x.2.choose

omit [CompleteSpace H] in
lemma EnF_Pr (V : ℝ → H →L[ℂ] H) (x : EnD V) (n : ℤ) : Pr V n (EnF V x) = (n : ℂ) • Pr V n (x : H) := x.2.choose_spec n

open Classical in
/-- **The generator** `∑ n Pr V n`. -/
noncomputable def En (V : ℝ → H →L[ℂ] H) : H →ₗ.[ℂ] H where
  domain := EnD V
  toFun := if h : ∃ L : EnD V →ₗ[ℂ] H, ∀ x, L x = EnF V x then h.choose else 0

variable {V : ℝ → H →L[ℂ] H} (C : Circ V)
include C

lemma Circ.En_ap (x : (En V).domain) : En V x = EnF V x := by
  have ad : ∀ x y, EnF V (x + y) = EnF V x + EnF V y := fun x y => C.ext fun n => by rw [map_add, EnF_Pr, EnF_Pr, EnF_Pr, Submodule.coe_add, map_add, smul_add]
  have sm : ∀ (c : ℂ) x, EnF V (c • x) = c • EnF V x := fun c x => C.ext fun n => by rw [map_smul, EnF_Pr, EnF_Pr, Submodule.coe_smul, map_smul, smul_comm]
  have h : ∃ L : EnD V →ₗ[ℂ] H, ∀ x, L x = EnF V x := ⟨{ toFun := EnF V, map_add' := ad, map_smul' := sm }, fun _ => rfl⟩
  classical
  change (if h : ∃ L : EnD V →ₗ[ℂ] H, ∀ x, L x = EnF V x then h.choose else 0) x = _
  rw [dite_eq_left h]; exact h.choose_spec x

lemma Circ.En_Pr (x : (En V).domain) (n : ℤ) : Pr V n (En V x) = (n : ℂ) • Pr V n (x : H) := by rw [C.En_ap]; exact EnF_Pr V x n

lemma Circ.Pr_mem (n : ℤ) (x : H) : Pr V n x ∈ (En V).domain := ⟨(n : ℂ) • Pr V n x, fun m => by
  rw [map_smul, C.Pr_Pr]; split_ifs with h
  · rw [h]
  · rw [smul_zero, smul_zero]⟩

lemma Circ.En_eig (n : ℤ) (x : H) : En V ⟨Pr V n x, C.Pr_mem n x⟩ = (n : ℂ) • Pr V n x := C.ext fun m => by
  rw [C.En_Pr]; simp only
  rw [map_smul, C.Pr_Pr]; split_ifs with h
  · rw [h]
  · rw [smul_zero, smul_zero]

lemma Circ.En_dense : Dense ((En V).domain : Set H) := by
  refine C.eig_dense.mono (Submodule.span_le.2 ?_)
  rintro _ ⟨n, x, rfl⟩; exact C.Pr_mem n x

/-- **The generator is self-adjoint.** -/
theorem Circ.En_sa : IsSelfAdjoint (En V) := by
  rw [LinearPMap.isSelfAdjoint_def]
  have d := C.En_dense
  -- the formal symmetry
  have sy : (En V).IsFormalAdjoint (En V) := fun x y => by
    have h1 := (C.hasSum (y : H)).mapL (innerSL ℂ (En V x))
    have h2 := (C.hasSum (En V y)).mapL (innerSL ℂ (x : H))
    simp only [innerSL_apply_apply] at h1 h2
    refine h1.unique (h2.congr_fun fun n => ?_)
    have q : ∀ z : H, ∀ u : H, inner ℂ z (Pr V n u) = inner ℂ (Pr V n z) (Pr V n u) := fun z u => by
      have := C.Pr_symm n z (Pr V n u)
      rw [C.Pr_Pr, ite_eq_left rfl] at this; exact this.symm
    rw [q (En V x), q (x : H), C.En_Pr, C.En_Pr, inner_smul_left, inner_smul_right, map_intCast]
  refine le_antisymm ?_ (sy.le_adjoint d)
  refine ⟨fun y hy => ?_, fun y z hyz => ?_⟩
  · obtain ⟨w, hw⟩ := (LinearPMap.mem_adjoint_domain_iff_exists y).1 hy
    refine ⟨w, fun n => ext_inner_right ℂ fun z => ?_⟩
    have := hw ⟨Pr V n z, C.Pr_mem n z⟩
    simp only at this
    rw [C.En_eig, inner_smul_right] at this
    rw [C.Pr_symm, this, inner_smul_left, map_intCast, C.Pr_symm]
  · have a := (LinearPMap.adjoint_isFormalAdjoint d)
    refine C.ext fun n => ext_inner_right ℂ fun u => ?_
    rw [C.Pr_symm, C.Pr_symm]
    exact (a y ⟨Pr V n u, C.Pr_mem n u⟩).trans ((by rw [hyz] : inner ℂ (y : H) (En V ⟨Pr V n u, C.Pr_mem n u⟩) = _).trans (sy z ⟨Pr V n u, C.Pr_mem n u⟩).symm)

/-- **Stone's theorem**, one half: the vectors of the domain have differentiable orbits. -/
theorem Circ.En_deriv (x : (En V).domain) (t : ℝ) : HasDerivAt (fun t => V t x) (Complex.I • V t (En V x)) t := by
  set w := En V x with hw
  have c : Continuous fun s => Complex.I • V s w := (C.cont w).const_smul _
  have e : (fun t => V t (x : H)) = fun t => (x : H) + ∫ s in (0 : ℝ)..t, Complex.I • V s w := by
    funext t
    refine C.ext fun n => ?_
    have a : ∀ s y, Pr V n (V s y) = ex n s • Pr V n y := fun s y => by
      have := C.hasSum (V s y)
      have b := (C.V_hs s y).mapL (Pr V n)
      refine b.unique ((hasSum_ite_eq n (ex n s • Pr V n y)).congr_fun fun m => ?_)
      rw [map_smul, C.Pr_Pr]; split_ifs with h
      · rw [h]
      · rw [smul_zero]
    rw [map_add, a, ← (Pr V n).intervalIntegral_comp_comm (c.intervalIntegrable _ _)]
    simp only [map_smul, a, hw, C.En_Pr, smul_smul]
    rw [intervalIntegral.integral_smul_const]
    have i : ∫ s in (0 : ℝ)..t, Complex.I * (ex n s * n) = ex n t - 1 := by
      have d : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun s : ℝ => ex n s) (Complex.I * (ex n s * n)) s := fun s _ => by
        have h1 : HasDerivAt (fun s : ℝ => Complex.I * n * (s : ℂ)) (Complex.I * n) s := by simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * n)
        have := h1.cexp
        rwa [show Complex.I * (ex n s * n) = Complex.exp (Complex.I * n * s) * (Complex.I * n) by unfold ex; ring]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d ((by have := ex_cont n; fun_prop : Continuous _).intervalIntegrable _ _), ex_zero]
    rw [i, sub_smul, one_smul]; abel
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_add _

/-- **Stone's theorem**, the other half. -/
theorem Circ.En_dom {x d : H} (h : HasDerivAt (fun t => V t x) d 0) : x ∈ (En V).domain := by
  refine ⟨-Complex.I • d, fun n => ?_⟩
  have a := (Pr V n).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt (0 : ℝ) h
  have b : HasDerivAt (fun t : ℝ => ex n t • Pr V n x) ((Complex.I * n) • Pr V n x) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * n * (s : ℂ)) (Complex.I * n) 0 := by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (Complex.I * n)
    have := h1.cexp
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at this
    exact this.smul_const _
  have e : (Pr V n ∘ fun t => V t x) = fun t => ex n t • Pr V n x := by
    funext t
    change Pr V n (V t x) = _
    refine ((C.V_hs t x).mapL (Pr V n)).unique ((hasSum_ite_eq n (ex n t • Pr V n x)).congr_fun fun m => ?_)
    rw [map_smul, C.Pr_Pr]; split_ifs with h
    · rw [h]
    · rw [smul_zero]
  rw [← e] at b
  have := a.unique b
  change Pr V n d = _ at this
  rw [map_smul, this, smul_smul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- A lower bound for the energy. -/
lemma Circ.En_ge {Δ : ℝ} (x : (En V).domain) (h : ∀ n : ℤ, (n : ℝ) < Δ → Pr V n (x : H) = 0) : Δ * ‖(x : H)‖ ^ 2 ≤ (inner ℂ (x : H) (En V x)).re := by
  have h2 := ((C.hasSum (En V x)).mapL (innerSL ℂ (x : H))).mapL Complex.reCLM
  have h1 := (C.hilbert (x : H)).mul_left Δ
  refine hasSum_le (fun n => ?_) h1 h2
  simp only [innerSL_apply_apply, Complex.reCLM_apply]
  have q := C.Pr_symm n (x : H) (Pr V n (En V x))
  rw [C.Pr_Pr, ite_eq_left rfl] at q
  rw [← q, C.En_Pr, inner_smul_right, inner_self_eq_norm_sq_to_K]
  have r : ((n : ℂ) * (‖Pr V n (x : H)‖ : ℂ) ^ 2).re = n * ‖Pr V n (x : H)‖ ^ 2 := by
    rw [show (n : ℂ) * (‖Pr V n (x : H)‖ : ℂ) ^ 2 = ((n * ‖Pr V n (x : H)‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  refine le_of_le_of_eq ?_ r.symm
  by_cases k : (n : ℝ) < Δ
  · rw [h n k]; simp
  · exact mul_le_mul_of_nonneg_right (not_lt.1 k) (sq_nonneg _)

end RealTime.Spec
