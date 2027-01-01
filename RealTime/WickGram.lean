import RealTime.WickAnal

/-!
# Gaussian moments as vacuum expectation values

For a positive symmetric bilinear form `C` on a real vector space `V` there are vectors `ψ f` with inner products `C f g` in a complex Hilbert space (`exists_vec`).  On the Fock space over it
`GF l h = ⟨φ(ψ f₁) ⋯ φ(ψ f_n) Ω, exp(i φ(ψ h)) Ω⟩`, for `l = [f₁, …, f_n]`, is the expectation of `X(f₁) ⋯ X(f_n) exp(i X(h))` in the Gaussian field `X` with covariance `C`: it has the value
`exp(-C h h/2)` for `n = 0`, and the derivative in the direction `a` is `i GF (a :: l) h` (`GF_deriv`).  At `h = 0` it is the sum over pairings (`GF_zero`).
-/

open Filter Topology DSTriviality DSTriviality.Mink DSTriviality.OS
open scoped ComplexConjugate InnerProductSpace ComplexOrder

namespace RealTime.Wick

/-- A positive symmetric bilinear form. -/
structure Form {V : Type} [AddCommGroup V] [Module ℝ V] (C : V → V → ℝ) : Prop where
  symm : ∀ f g, C f g = C g f
  add : ∀ f g h, C (f + g) h = C f h + C g h
  smul : ∀ (c : ℝ) f g, C (c • f) g = c * C f g
  nonneg : ∀ f, 0 ≤ C f f

variable {V : Type} [AddCommGroup V] [Module ℝ V] {C : V → V → ℝ}

lemma Form.psd (hC : Form C) : (Matrix.of fun f g : V => (C f g : ℂ)).PosSemidef := by
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ C hC.add hC.smul (fun f g h => by rw [hC.symm, hC.add, hC.symm g, hC.symm h]) fun c f g => by rw [hC.symm, hC.smul, hC.symm g]; rfl
  refine ⟨?_, fun c => ?_⟩
  · ext f g; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, Complex.conj_ofReal]; rw [hC.symm]
  set u : V := c.sum fun f z => z.re • f with hu
  set v : V := c.sum fun f z => z.im • f with hv
  have B2 : ∀ a b : ℂ → ℝ, B (c.sum fun f z => a z • f) (c.sum fun f z => b z • f) = c.sum fun f z => c.sum fun g w => a z * b w * C f g := fun a b => by
    simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by change b (c g) * (a (c f) * C f g) = _; ring
  have e : (c.sum fun f z => c.sum fun g w => star z * (Matrix.of fun f g : V => (C f g : ℂ)) f g * w) = ((B u u + B v v : ℝ) : ℂ) + Complex.I * ((B u v - B v u : ℝ) : ℂ) := by
    rw [hu, hv, B2, B2, B2, B2]
    simp only [Finsupp.sum]
    push_cast
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.of_apply]
    apply Complex.ext <;> simp <;> ring
  rw [e, show B u v - B v u = 0 from sub_eq_zero.2 (hC.symm u v), Complex.ofReal_zero, mul_zero, add_zero]
  exact_mod_cast add_nonneg (hC.nonneg u) (hC.nonneg v)

/-- **Vectors with the inner products `C f g`.** -/
theorem exists_vec (hC : Form C) : ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (ψ : V → K), (∀ f g, inner ℂ (ψ f) (ψ g) = (C f g : ℂ)) ∧
    (∀ f g, ψ (f + g) = ψ f + ψ g) ∧ ∀ (c : ℝ) f, ψ (c • f) = (c : ℂ) • ψ f := by
  obtain ⟨K, i1, i2, -, ψ, R⟩ := exists_hilbert _ hC.psd
  have ip : ∀ f g, inner ℂ (ψ f) (ψ g) = (C f g : ℂ) := R.ip
  have zr : ∀ x y : K, inner ℂ (x - y) (x - y) = (0 : ℂ) → x = y := fun x y h => sub_eq_zero.1 (inner_self_eq_zero.1 h)
  have ar : ∀ f g h, C f (g + h) = C f g + C f h := fun f g h => by rw [hC.symm, hC.add, hC.symm g, hC.symm h]
  have sr : ∀ (c : ℝ) f g, C f (c • g) = c * C f g := fun c f g => by rw [hC.symm, hC.smul, hC.symm g]
  refine ⟨K, i1, i2, ψ, ip, fun f g => zr _ _ ?_, fun c f => zr _ _ ?_⟩
  · simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, ip, hC.add, ar]; push_cast; ring
  · simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, ip, hC.smul, sr, Complex.conj_ofReal]; push_cast; ring

section
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : K → H} (F : Fock e) (ψ : V → K)

/-- The expectation of `X(f₁) ⋯ X(f_n) exp(i X(h))`. -/
noncomputable def GF (l : List V) (h : V) : ℂ := inner ℂ (prK F (l.map ψ) (vac e) : H) (Wey e (Complex.I • ψ h) (e 0))

variable (ip : ∀ f g, inner ℂ (ψ f) (ψ g) = (C f g : ℂ))
include ip

omit [AddCommGroup V] [Module ℝ V] in
lemma GF_nil (h : V) : GF F ψ [] h = (Real.exp (-(C h h) / 2) : ℂ) := by
  have n : ((‖ψ h‖ ^ 2 : ℝ) : ℂ) = (C h h : ℂ) := by rw [← ip, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  change inner ℂ (e 0) _ = _
  rw [Wey_vac F, norm_smul, Complex.norm_I, one_mul, Complex.ofReal_exp]
  congr 1
  push_cast at n ⊢
  rw [n]

lemma GF_deriv (ad : ∀ f g, ψ (f + g) = ψ f + ψ g) (sm : ∀ (c : ℝ) f, ψ (c • f) = (c : ℂ) • ψ f) (l : List V) (h a : V) :
    HasDerivAt (fun s : ℝ => GF F ψ l (h + s • a)) (Complex.I * GF F ψ (a :: l) h) 0 := by
  set x := prK F (l.map ψ) (vac e) with hx
  have W : ∀ s : ℝ, Wey e (Complex.I • ψ (h + s • a)) = WG e (ψ a) s * Wey e (Complex.I • ψ h) := fun s => by
    unfold WG
    rw [Wey_mul F]
    have z : (inner ℂ ((s : ℂ) • Complex.I • ψ a) (Complex.I • ψ h)).im = 0 := by
      have : inner ℂ ((s : ℂ) • Complex.I • ψ a) (Complex.I • ψ h) = ((s * C a h : ℝ) : ℂ) := by
        rw [inner_smul_left, inner_smul_left, inner_smul_right, ip, Complex.conj_ofReal, Complex.conj_I]; push_cast
        linear_combination (-(s : ℂ) * C a h) * Complex.I_sq
      rw [this, Complex.ofReal_im]
    rw [z, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, ad, sm, smul_add, smul_comm, add_comm]
  have ad' : ∀ s : ℝ, GF F ψ l (h + s • a) = inner ℂ (WG e (ψ a) (-s) (x : H)) (Wey e (Complex.I • ψ h) (e 0)) := fun s => by
    unfold GF
    rw [W]
    have i : WG e (ψ a) (-s) * WG e (ψ a) s = 1 := by rw [← (WG_group F (ψ a)).add, neg_add_cancel, (WG_group F (ψ a)).zero]
    have i' : ∀ y, WG e (ψ a) (-s) (WG e (ψ a) s y) = y := fun y => congrArg (fun A : H →L[ℂ] H => A y) i
    have j := (WG_group F (ψ a)).iso (-s) (x : H) (WG e (ψ a) s (Wey e (Complex.I • ψ h) (e 0)))
    rw [i'] at j
    exact j.symm
  have d0 : HasDerivAt (fun s : ℝ => WG e (ψ a) (-s) (x : H)) (-(Complex.I • (ph F (ψ a) x : H))) 0 := by
    have := (ph_deriv F (ψ a) x)
    rw [← neg_zero] at this
    have := this.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using this
  have d := d0.inner ℂ (hasDerivAt_const (0 : ℝ) (Wey e (Complex.I • ψ h) (e 0)))
  refine (d.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall ad')
  rw [inner_zero_right, zero_add, inner_neg_left, inner_smul_left, Complex.conj_I, neg_mul, neg_neg]
  congr 1

/-- **Wick's theorem** for Gaussian moments. -/
lemma GF_zero (sm : ∀ (c : ℝ) f, ψ (c • f) = (c : ℂ) • ψ f) {ι : Type*} [LinearOrder ι] (f : ι → V) (s : Finset ι) : GF F ψ (s.sort.map f) 0 = pairSum (fun i j => (C (f i) (f j) : ℂ)) s := by
  have z : ψ 0 = 0 := by have := sm 0 0; simpa using this
  have w := wick F (fun i => ψ (f i)) s
  simp only [ip] at w
  have c : conj (pairSum (fun i j => (C (f i) (f j) : ℂ)) s) = pairSum (fun i j => (C (f i) (f j) : ℂ)) s := by
    unfold pairSum pairVal
    simp only [map_sum, map_prod, apply_ite (starRingEnd ℂ), Complex.conj_ofReal, map_zero]
  rw [← c, ← w]
  unfold GF vev
  rw [z, smul_zero, Wey_zero F, inner_conj_symm, List.map_map]
  simp only [prK, pr, List.map_map, Function.comp_def]
  rfl
end

end RealTime.Wick
