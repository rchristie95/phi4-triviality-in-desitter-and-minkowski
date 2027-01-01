import RealTime.KmsCyc
import RealTime.KmsUniq
import RealTime.KmsPass

/-!
# The only equilibrium state

* `thermal_stationary`: in a KMS state the expectations of the observables do not depend on time.
* `Weyl.only`: with return to equilibrium on the von Neumann algebra, a vector that gives a KMS state at some temperature gives the same state as the vacuum.
-/

open Set Filter Topology Complex
open scoped ComplexConjugate

namespace RealTime.Kms

/-- A bounded holomorphic function on a strip that is real on both edges does not exceed the real axis. -/
lemma im_le {β : ℝ} (hβ : 0 < β) {f : ℂ → ℂ} (c : ContinuousOn f (strip β)) (d : DifferentiableOn ℂ f (strip' β)) {C : ℝ} (hC : ∀ z ∈ strip β, ‖f z‖ ≤ C)
    (h0 : ∀ s : ℝ, (f s).im = 0) (h1 : ∀ s : ℝ, (f (s + I * β)).im = 0) {z : ℂ} (hz : z ∈ strip β) : (f z).im ≤ 0 := by
  have n : ∀ z, ‖cexp (-I * f z)‖ = Real.exp (f z).im := fun z => by rw [norm_exp]; congr 1; simp
  have m := strip_max (f := fun z => cexp (-I * f z)) (C := Real.exp C) (M := 1) hβ (continuous_exp.comp_continuousOn (continuousOn_const.mul c)) ((differentiableOn_const _).mul d).cexp
    (fun z hz => by rw [n]; exact Real.exp_le_exp.2 ((le_abs_self _).trans ((abs_im_le_norm _).trans (hC z hz)))) (fun s => by rw [n, h0, Real.exp_zero]) (fun s => by rw [n, h1, Real.exp_zero]) hz
  rw [n] at m
  exact Real.exp_le_one_iff.1 m

/-- A bounded holomorphic function on a strip that is real on both edges is constant. -/
theorem real_const {β : ℝ} (hβ : 0 < β) {f : ℂ → ℂ} (c : ContinuousOn f (strip β)) (d : DifferentiableOn ℂ f (strip' β)) {C : ℝ} (hC : ∀ z ∈ strip β, ‖f z‖ ≤ C)
    (h0 : ∀ s : ℝ, (f s).im = 0) (h1 : ∀ s : ℝ, (f (s + I * β)).im = 0) (s t : ℝ) : f s = f t := by
  have im0 : ∀ z ∈ strip β, (f z).im = 0 := fun z hz => by
    refine le_antisymm (im_le hβ c d hC h0 h1 hz) ?_
    have := im_le hβ (f := fun z => -f z) c.neg d.neg (C := C) (fun z hz => by rw [norm_neg]; exact hC z hz) (fun s => by rw [neg_im, h0, neg_zero]) (fun s => by rw [neg_im, h1, neg_zero]) hz
    rw [neg_im] at this; linarith
  have m0 : I * ((β / 2 : ℝ) : ℂ) ∈ strip' β := ⟨by simp; linarith, by simp; linarith⟩
  have cst : EqOn f (fun _ => f (I * ((β / 2 : ℝ) : ℂ))) (strip' β) := fun z hz => by
    have n : ∀ z ∈ strip' β, ‖cexp (I * f z)‖ = 1 := fun z hz => by
      rw [norm_exp, Real.exp_eq_one_iff]; simp [im0 z (strip'_sub β hz)]
    have dv : ∀ z ∈ strip' β, deriv f z = 0 := fun z hz => by
      have e := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (f := fun z => cexp (I * f z)) (strip'_conv β).isPreconnected (strip'_open β) ((differentiableOn_const _).mul d).cexp hz
        (fun w hw => by change ‖cexp (I * f w)‖ ≤ ‖cexp (I * f z)‖; rw [n w hw, n z hz])
      have da := (d z hz).differentiableAt ((strip'_open β).mem_nhds hz)
      have h := ((da.hasDerivAt.const_mul I).cexp).unique ((hasDerivAt_const z (cexp (I * f z))).congr_of_eventuallyEq (e.eventuallyEq_of_mem ((strip'_open β).mem_nhds hz)))
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (Complex.exp_ne_zero _))).resolve_left I_ne_zero
    exact (strip'_open β).is_const_of_deriv_eq_zero (strip'_conv β).isPreconnected d dv hz m0
  have cl : EqOn f (fun _ => f (I * ((β / 2 : ℝ) : ℂ))) (strip β) := EqOn.of_subset_closure cst c continuousOn_const (strip'_sub β) (strip'_closure hβ).ge
  exact (cl ⟨by simp, by simpa using hβ.le⟩).trans (cl ⟨by simp, by simpa using hβ.le⟩).symm

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A von Neumann algebra contains linear combinations. -/
lemma vN_lin {S : Set (H →L[ℂ] H)} {A B : H →L[ℂ] H} (hA : A ∈ vN S) (hB : B ∈ vN S) (a b : ℂ) : a • A + b • B ∈ vN S := fun C hC => by
  have h1 := hA C hC
  have h2 := hB C hC
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, h1, h2]

/-- **In a KMS state the expectations do not depend on time.** -/
theorem thermal_stationary {S : Set (H →L[ℂ] H)} (st : ∀ a ∈ S, star a ∈ S) {Γ : ℝ → H →L[ℂ] H} (hΓ : UGroup Γ) {x : H} {β : ℝ} (hβ : 0 < β) (T : ThermalState β (vN S) Γ x)
    {B : H →L[ℂ] H} (hB : B ∈ vN S) (s : ℝ) : inner ℂ x (Γ s (B (Γ (-s) x))) = inner ℂ x (B x) := by
  have one : (1 : H →L[ℂ] H) ∈ vN S := fun C _ => by rw [mul_one, one_mul]
  have sa : ∀ B ∈ vN S, star B = B → ∀ s, inner ℂ x (Γ s (B (Γ (-s) x))) = inner ℂ x (B x) := fun B hB e s => by
    obtain ⟨f, c, d, ⟨C, hC⟩, v⟩ := T 1 one B hB
    have re : ∀ s, (inner ℂ x (Γ s (B (Γ (-s) x))) : ℂ).im = 0 := fun s => by
      refine Complex.conj_eq_iff_im.1 ?_
      have a : ∀ u v, inner ℂ (B u) v = inner ℂ u (B v) := fun u v => by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, e]
      have b := hΓ.adj (-s)
      rw [neg_neg] at b
      rw [inner_conj_symm, b, a, ← hΓ.adj s]
    have k := real_const hβ c d hC (fun s => by rw [(v s).1]; exact re s) (fun s => by rw [(v s).2]; exact re s) s 0
    rw [(v s).1, (v 0).1] at k
    refine k.trans ?_
    change inner ℂ x (Γ 0 (B (Γ (-0) x))) = _
    rw [neg_zero, hΓ.zero]; rfl
  have sB := vN_star st B hB
  have ap : ∀ (a b : ℂ) (C D : H →L[ℂ] H) v, (a • C + b • D) v = a • C v + b • D v := fun _ _ _ _ _ => rfl
  have h1 := sa _ (vN_lin hB sB 1 1) (by rw [star_add, star_smul, star_smul, star_star, star_one, add_comm]) s
  have h2 := sa _ (vN_lin hB sB I (-I)) (by
    rw [star_add, star_smul, star_smul, star_star, star_neg, show star I = -I from conj_I, neg_neg, add_comm]) s
  simp only [ap, map_add, map_smul, inner_add_right, inner_smul_right] at h1 h2
  linear_combination (1 / 2 : ℂ) * h1 + (-I / 2) * h2 + (inner ℂ x (Γ s (B (Γ (-s) x))) - inner ℂ x (Γ s (star B (Γ (-s) x))) - inner ℂ x (B x) + inner ℂ x (star B x)) / 2 * I_sq

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {T : Type*} [AddCommGroup T]
variable {w : T → K} {V : ℝ → K →L[ℂ] K} {e : K → H} {Γ : ℝ → H →L[ℂ] H} {Φ : T → H →L[ℂ] H} (F : Weyl w V e Γ Φ)
include F

/-- **The only equilibrium state.** -/
theorem Weyl.only {P : AddSubgroup T} (mv : ∀ s, ∀ f ∈ P, ∃ f' ∈ P, Γ s * Φ f = Φ f' * Γ s)
    (lim : ∀ B ∈ vN (Φ '' P), ∀ x y, Tendsto (fun s => inner ℂ x (Γ s (B (Γ (-s) y)))) atTop (𝓝 (inner ℂ x y * inner ℂ (e 0) (B (e 0)))))
    {x : H} (x0 : x ≠ 0) {β : ℝ} (hβ : 0 < β) (T' : ThermalState β (vN (Φ '' P)) Γ x) :
    ThermalState β (vN (Φ '' P)) Γ (e 0) ∧ ∀ B ∈ vN (Φ '' P), inner ℂ x (B x) = inner ℂ x x * inner ℂ (e 0) (B (e 0)) := by
  have S : ∀ B ∈ vN (Φ '' P), inner ℂ x (B x) = inner ℂ x x * inner ℂ (e 0) (B (e 0)) := fun B hB =>
    stationary (lim B hB x x) (thermal_stationary (F.star_range' P) F.Γ_grp hβ T' hB)
  refine ⟨fun A hA B hB => ?_, S⟩
  have n : (inner ℂ x x : ℂ) ≠ 0 := inner_self_ne_zero.2 x0
  have k := (T' A hA B hB).const_mul (inner ℂ x x)⁻¹
  have m1 : ∀ s, A * (Γ s * B * Γ (-s)) ∈ vN (Φ '' P) := fun s => Set.mul_mem_centralizer hA (F.flow mv s hB)
  have m2 : ∀ s, (Γ s * B * Γ (-s)) * A ∈ vN (Φ '' P) := fun s => Set.mul_mem_centralizer (F.flow mv s hB) hA
  refine k.congr (fun s => ?_) fun s => ?_
  · exact (inv_mul_eq_iff_eq_mul₀ n).2 (S _ (m1 s))
  · exact (inv_mul_eq_iff_eq_mul₀ n).2 (S _ (m2 s))

end

end RealTime.Kms
