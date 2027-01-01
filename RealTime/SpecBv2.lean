import RealTime.SpecBv
import RealTime.SpecDisc

/-!
# Boundary values: semigroups that move the points

`act_w`: if a symmetric operator `A` maps `k V` to a multiple of `k V'` for every complex point `V`, then it maps the vector `w h` of a real test function to an integral of vectors of complex points.
`Sm_symm`: the semigroup `∑ r^n Pr V n` is symmetric for real `r`.  `wok_dS`, `wok_adS`: the two-point functions are continuous where it is needed.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace RealTime.Spec

open FlatTriviality DSTriviality.Mink

lemma Circ.Sm_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : ℝ → H →L[ℂ] H} (C : Circ V) {r : ℝ} (h : ‖(r : ℂ)‖ ≤ 1) (x y : H) :
    inner ℂ (Sm V r x) y = inner ℂ x (Sm V r y) := by
  have a := (C.Sm_hs h x y).map (Complex.conjCLE : ℂ →+ ℂ) Complex.conjCLE.continuous
  have b := C.Sm_hs h y x
  have c : inner ℂ (Sm V r x) y = conj (inner ℂ y (Sm V r x)) := (inner_conj_symm _ _).symm
  rw [c]
  refine a.unique ?_
  convert b using 2 with n
  change conj (ev r n * inner ℂ y (Pr V n x)) = _
  rw [map_mul, inner_conj_symm, C.Pr_symm]; congr 1
  unfold ev; split_ifs
  · rw [map_pow, Complex.conj_ofReal]
  · simp

section
variable {S : Space} {W : ℂ → ℂ} {Δ : ℤ} {E : Euclid} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : E.T → K}

/-- **The vectors of test functions, moved by a symmetric operator.** -/
theorem act_w (P : Particle S W Δ E k w U q) (O : Wok S W) {z : (Fin 5 → ℝ) → Fin 5 → ℂ} (zc : Continuous z) (zt : ∀ X, Pt S X → Tube S (z X)) {A : K →L[ℂ] K} (sym : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y))
    {c : (Fin 5 → ℂ) → ℂ} {z' : (Fin 5 → ℂ) → Fin 5 → ℂ} (hk : ∀ V, Tube S V → Tube S (z' V) ∧ A (k V) = c V • k (z' V)) {φ : (Fin 5 → ℝ) → ℂ} (φc : Continuous φ)
    (alg : ∀ V, Tube S V → ∀ X, Pt S X → conj (c V) * W (formC S (real X) (bar (z' V))) = φ X * W (formC S (z X) (bar V))) (h : TestFn) :
    A (w h) = ∫ X, ((h.1 X : ℂ) * φ X) • k (z X) ∂vol S := by
  have i := smear_int P O zc zt (φ := fun X => (h.1 X : ℂ) * φ X) ((Complex.continuous_ofReal.comp h.2.1.continuous).mul φc) ((h.2.2.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).mul_right)
  refine vec_ext P.k_dense ?_
  rintro _ ⟨V, hV, rfl⟩
  have a := (innerSL ℂ (k V)).integral_comp_comm i
  simp only [innerSL_apply_apply] at a
  rw [← a, ← sym, (hk V hV).2, inner_smul_left, (P.w_inner h _ (hk V hV).1).2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [vol_pt S] with X hX
  rw [inner_smul_right, P.k_inner _ _ hV (zt X hX), mul_assoc, ← alg V hV X hX]; ring
end

lemma cdiv {f g : ℂ → ℂ} {b : ℂ} (hf : Continuous f) (hg : Continuous g) (h : g b ≠ 0) (B : ℂ) : ContinuousAt (fun b => f b / g b / B) b := (hf.continuousAt.div hg.continuousAt h).div_const B

lemma w_pole {c : ℂ} {b : ℂ} (h : c - b ≠ 0) (A B : ℂ) : ContinuousAt (fun b => 1 / (A * (c - b)) / B) b := by
  by_cases A0 : A = 0
  · subst A0; simp only [zero_mul, div_zero, zero_div]; exact continuousAt_const
  · exact cdiv (f := fun _ => 1) (g := fun b => A * (c - b)) continuous_const (by fun_prop) (mul_ne_zero A0 h) B

lemma one_ne' {S : Space} {X : Fin 5 → ℝ} {Z : Fin 5 → ℂ} (hX : Pt S X) (hZ : Tube S Z) : (S.sgn : ℂ) - formC S (real X) Z ≠ 0 := fun h => by
  refine wrr_ne hZ hX ?_
  have := congrArg conj h
  rw [map_sub, map_zero, Complex.conj_ofReal, ← formC_conj, Complex.conj_conj] at this
  exact this

theorem wok_dS : Wok .dS wDS where
  two V Z hV hZ := by
    have h := ker_ne hV hZ
    simp only [Space.sgn, Complex.ofReal_one] at h
    exact w_pole h _ _
  one X Z hX hZ := by
    have h := one_ne' hX hZ
    simp only [Space.sgn, Complex.ofReal_one] at h
    exact w_pole h _ _
  cjg b := by simp only [wDS, map_div₀, map_mul, map_sub, map_one, map_pow, Complex.conj_ofReal, map_ofNat]

lemma tube_neg {Z : Fin 5 → ℂ} (h : Tube .adS Z) : Tube .adS (-Z) := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨by rw [← a]; simp only [formC, Pi.neg_apply]; ring, ?_, ?_⟩
  · refine lt_of_eq_of_lt ?_ b
    simp only [form, Pi.neg_apply, Complex.neg_im]; ring
  · change 0 < ((-Z 0) * conj (-Z 4)).im
    rw [map_neg, neg_mul_neg]; exact c

/-- The two-point functions on anti-de Sitter space are continuous except at `b = ±1`. -/
theorem wok_adS {α β : ℝ} {W : ℂ → ℂ} (hW : ∀ b, W b = α * w1 b + β * w2 b) : Wok .adS W := by
  have c : ∀ b : ℂ, -1 - b ≠ 0 → -1 - -b ≠ 0 → ContinuousAt W b := fun b h1 h2 => by
    have n : b ^ 2 - 1 ≠ 0 := by
      have := mul_ne_zero h1 h2; intro h; apply this; linear_combination -h
    have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have n' : 4 * (Real.pi : ℂ) ^ 2 * (b ^ 2 - 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 pi0)) n
    have gc : Continuous fun b : ℂ => 4 * (Real.pi : ℂ) ^ 2 * (b ^ 2 - 1) := by fun_prop
    have c1 : ContinuousAt w1 b := cdiv continuous_neg gc n' _
    have c2 : ContinuousAt w2 b := cdiv (f := fun _ => 1) continuous_const gc n' _
    rw [show W = fun b => α * w1 b + β * w2 b from funext hW]
    exact (continuousAt_const.mul c1).add (continuousAt_const.mul c2)
  refine ⟨fun V Z hV hZ => ?_, fun X Z hX hZ => ?_, fun b => ?_⟩
  · have h1 := ker_ne hV hZ
    have h2 := ker_ne hV (tube_neg hZ)
    rw [form_neg] at h2
    simp only [Space.sgn, Complex.ofReal_neg, Complex.ofReal_one] at h1 h2
    exact c _ h1 h2
  · have h1 := one_ne' hX hZ
    have h2 := one_ne' hX (tube_neg hZ)
    have e : formC .adS (real X) (-Z) = -formC .adS (real X) Z := by simp only [formC, Pi.neg_apply]; ring
    rw [e] at h2
    simp only [Space.sgn, Complex.ofReal_neg, Complex.ofReal_one] at h1 h2
    exact c _ h1 h2
  · simp only [hW, w1, w2, map_add, map_div₀, map_mul, map_sub, map_one, map_pow, map_neg, Complex.conj_ofReal, map_ofNat]

end RealTime.Spec
