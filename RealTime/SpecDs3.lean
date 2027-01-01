import RealTime.SpecDs2
import RealTime.SpecModel
import DSTriviality.Fock

/-!
# The conformal time of de Sitter space on the one-particle space

`rot_rep`: there is a unitary representation `R` of the circle with positive energy on the one-particle space and `R t (k Z) = (D5 q Z)⁻¹ k (dq q Z)` with `q = e^{it}`.  The field with
`wDS` is conformally covariant, so this is a symmetry that is not an isometry of de Sitter space.  `rot_Sm` is the same for `|q| ≤ 1`.
-/

open Filter Topology MeasureTheory Metric
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

open FlatTriviality DSTriviality.Mink

lemma ec_ne (t : ℝ) : ec t ≠ 0 := fun h => by have := ec_norm t; rw [h, norm_zero] at this; exact zero_ne_one this
lemma ec_conj (t : ℝ) : conj (ec t) = (ec t)⁻¹ := by
  rw [ec, ← Complex.exp_conj, ← Complex.exp_neg]; congr 1; simp

/-- The constant in `wDS`. -/
noncomputable def cD : ℂ := 1 / (8 * Real.pi ^ 2) / (∫ z : S4 × S4, green z.1 z.2 ∂area.prod area : ℝ)
lemma wDS_eq (b : ℂ) : wDS b = cD * (1 - b)⁻¹ := by
  unfold wDS cD; generalize ((∫ z : S4 × S4, green z.1 z.2 ∂area.prod area : ℝ) : ℂ) = u
  rw [one_div, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring

lemma quad_diff (a b c : ℂ) : Differentiable ℂ fun q : ℂ => a - q * b + q ^ 2 * c / 2 := by fun_prop
lemma pd_diff (V Z) : Differentiable ℂ (pd V Z) := quad_diff (pu Z * conj (pu V) / 2) _ (pm Z * conj (pm V))
lemma pd_cont (V Z) : Continuous (pd V Z) := (pd_diff V Z).continuous

/-- The matrix elements are holomorphic. -/
lemma pd_hol {V Z : Fin 5 → ℂ} (hV : Tube .dS V) (hZ : Tube .dS Z) (c : ℂ) : Hol fun q => c * (q * (pd V Z q)⁻¹) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have n := pd_ne hV hZ (q := q) (by simpa using (ball_subset_closedBall hq))
    exact (((differentiableAt_id).mul ((pd_diff V Z q).inv n)).const_mul _).differentiableWithinAt
  · have n := pd_ne hV hZ (q := q) (by simpa using hq)
    exact (continuousAt_const.mul (continuousAt_id.mul ((pd_cont V Z).continuousAt.inv₀ n))).continuousWithinAt

lemma ec_lin (a b c : ℂ) : Continuous (fun t => ((ec t)⁻¹ * a - ec t * b) / c) ∧ Continuous (fun t => ((ec t)⁻¹ * a + ec t * b) / c) := by
  have i : Continuous fun t => (ec t)⁻¹ := ec_cont.inv₀ ec_ne
  exact ⟨((i.mul continuous_const).sub (ec_cont.mul continuous_const)).div_const c, ((i.mul continuous_const).add (ec_cont.mul continuous_const)).div_const c⟩

lemma quo_cont {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (h : ∀ t, g t ≠ 0) : Continuous fun t => f t / g t := hf.div₀ hg h

variable {Δ : ℤ} {E : Euclid} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : E.T → K}
  (P : Particle .dS wDS Δ E k w U q)
include P

omit [CompleteSpace K] in
/-- Matrix elements. -/
lemma rot_ip {V Z : Fin 5 → ℂ} (hV : Tube .dS V) (hZ : Tube .dS Z) {q : ℂ} (q0 : q ≠ 0) (q1 : ‖q‖ ≤ 1) : inner ℂ (k V) ((D5 q Z)⁻¹ • k (dq q Z)) = cD * (q * (pd V Z q)⁻¹) := by
  obtain ⟨d, T⟩ := dq_tube q0 q1 hZ
  have n := ker_dS hV T
  rw [inner_smul_right, P.k_inner _ _ hV T, wDS_eq, ← pd_eq V q0 d, mul_inv, mul_inv, mul_inv_cancel_left₀ q0]; ring

omit [CompleteSpace K] in
/-- The rotated vectors have the same inner products. -/
lemma rot_iso {V Z : Fin 5 → ℂ} (hV : Tube .dS V) (hZ : Tube .dS Z) (t : ℝ) : inner ℂ ((D5 (ec t) V)⁻¹ • k (dq (ec t) V)) ((D5 (ec t) Z)⁻¹ • k (dq (ec t) Z)) = inner ℂ (k V) (k Z) := by
  obtain ⟨d, T⟩ := dq_tube (ec_ne t) (ec_norm t).le hZ
  obtain ⟨d', T'⟩ := dq_tube (ec_ne t) (ec_norm t).le hV
  have n := ker_dS hV hZ
  have e := dq_iso (ec_conj t) (ec_ne t) V d' d
  rw [inner_smul_left, inner_smul_right, P.k_inner _ _ T' T, P.k_inner _ _ hV hZ, wDS_eq, wDS_eq, ← e, map_inv₀, mul_inv, mul_inv]; ring

/-- **The representation.** -/
theorem rot_rep : ∃ R : ℝ → K →L[ℂ] K, Circ R ∧ Ge R 0 ∧ ∀ t Z, Tube .dS Z → R t (k Z) = (D5 (ec t) Z)⁻¹ • k (dq (ec t) Z) := by
  have tot : Dense (Submodule.span ℂ (Set.range fun Z : {Z // Tube .dS Z} => k Z.1) : Set K) := P.k_dense.mono (Submodule.span_mono (by rintro _ ⟨Z, hZ, rfl⟩; exact ⟨⟨Z, hZ⟩, rfl⟩))
  have ex : ∀ t, ∃ J : K →ₗᵢ[ℂ] K, ∀ Z : {Z // Tube .dS Z}, J (k Z.1) = (D5 (ec t) Z.1)⁻¹ • k (dq (ec t) Z.1) := fun t => exists_iso tot fun Z V => rot_iso P Z.2 V.2 t
  choose J hJ using ex
  have hk : ∀ t Z, Tube .dS Z → (J t).toContinuousLinearMap (k Z) = (D5 (ec t) Z)⁻¹ • k (dq (ec t) Z) := fun t Z hZ => hJ t ⟨Z, hZ⟩
  have opx : ∀ A B : K →L[ℂ] K, (∀ Z, Tube .dS Z → A (k Z) = B (k Z)) → A = B := fun A B h => ContinuousLinearMap.ext_on tot (by rintro _ ⟨Z, rfl⟩; exact h _ Z.2)
  have one : (J 0).toContinuousLinearMap = 1 := opx _ _ fun Z hZ => by rw [hk 0 Z hZ, ec_zero, (dq_one Z).1, (dq_one Z).2, inv_one, one_smul]; rfl
  have C : Circ fun t => (J t).toContinuousLinearMap :=
  { one := one
    add := fun s t => opx _ _ fun Z hZ => by
      obtain ⟨d, T⟩ := dq_tube (ec_ne t) (ec_norm t).le hZ
      obtain ⟨m1, m2⟩ := dq_mul (ec s) d
      change _ = (J s).toContinuousLinearMap ((J t).toContinuousLinearMap (k Z))
      rw [hk _ Z hZ, hk t Z hZ, map_smul, hk s _ T, m1, m2, smul_smul, ec_add, inv_div]
      congr 1; field_simp
    iso := fun t x y => (J t).inner_map_map x y
    per := by
      rw [← one]; refine opx _ _ fun Z hZ => ?_
      have : ec (2 * Real.pi) = ec 0 := by rw [ec_zero, ec]; rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring]; exact Complex.exp_two_pi_mul_I
      rw [hk _ Z hZ, hk _ Z hZ, this]
    cont := fun x => by
      refine continuous_iff_continuousAt.2 fun t => strong_tot (l := 𝓝 t) tot (fun s x => ((J s).norm_map x).le) (fun x => ((J t).norm_map x).le) ?_ x
      rintro _ ⟨⟨Z, hZ⟩, rfl⟩
      have c5 : Continuous fun s => D5 (ec s) Z := (ec_lin (pu Z) (pm Z) (2 * Complex.I)).1
      have c0 : Continuous fun s => D0 (ec s) Z := (ec_lin (pu Z) (pm Z) 2).2
      have n5 : ∀ s, D5 (ec s) Z ≠ 0 := fun s => (dq_tube (ec_ne s) (ec_norm s).le hZ).1
      have cd : Continuous fun s => dq (ec s) Z := continuous_pi fun i => by
        by_cases h : i = 0
        · have : (fun s => dq (ec s) Z i) = fun s => D0 (ec s) Z / D5 (ec s) Z := funext fun s => by rw [dq, ite_eq_left h]
          rw [this]; exact quo_cont c0 c5 n5
        · have : (fun s => dq (ec s) Z i) = fun s => Z i / D5 (ec s) Z := funext fun s => by rw [dq, ite_eq_right h]
          rw [this]; exact quo_cont continuous_const c5 n5
      have ck : Continuous fun s => k (dq (ec s) Z) := (k_cont P wok_dS).comp_continuous cd fun s => (dq_tube (ec_ne s) (ec_norm s).le hZ).2
      have := ((c5.inv₀ n5).smul ck).tendsto t
      refine (this.congr fun s => (hk s Z hZ).symm).trans_eq ?_
      exact congrArg 𝓝 (hk t Z hZ).symm }
  refine ⟨_, C, fun n hn x => ?_, hk⟩
  have z : Pr (fun t => (J t).toContinuousLinearMap) n = 0 := opx _ _ fun Z hZ => by
    refine vec_ext P.k_dense ?_
    rintro _ ⟨V, hV, rfl⟩
    have hol := pd_hol hV hZ cD
    have f := hol.fourier (Δ := 0) (n := n) hn
    rw [C.inner_Pr, zero_apply, inner_zero_right]
    have e : ∀ t, inner ℂ (k V) ((J t).toContinuousLinearMap (k Z)) = ec t ^ 0 * (cD * (ec t * (pd V Z (ec t))⁻¹)) := fun t => by rw [hk t Z hZ, rot_ip P hV hZ (ec_ne t) (ec_norm t).le, pow_zero, one_mul]
    simp only [e]
    rw [f, mul_zero]
  rw [z]; rfl

/-- **The same for the complex angles.** -/
lemma rot_Sm {R : ℝ → K →L[ℂ] K} (C : Circ R) (g : Ge R 0) (hR : ∀ t Z, Tube .dS Z → R t (k Z) = (D5 (ec t) Z)⁻¹ • k (dq (ec t) Z)) {q : ℂ} (q0 : q ≠ 0) (q1 : ‖q‖ ≤ 1) {Z : Fin 5 → ℂ} (hZ : Tube .dS Z) :
    Sm R q (k Z) = (D5 q Z)⁻¹ • k (dq q Z) := by
  refine vec_ext P.k_dense ?_
  rintro _ ⟨V, hV, rfl⟩
  have hol := pd_hol hV hZ cD
  rw [C.Sm_eq g hol (fun t => by rw [hR t Z hZ, rot_ip P hV hZ (ec_ne t) (ec_norm t).le]) q1, rot_ip P hV hZ q0 q1]

end RealTime.Spec
