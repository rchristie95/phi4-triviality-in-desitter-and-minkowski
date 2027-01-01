import RealTime.WickFlow

/-!
# The d'Alembert operator of the hyperboloids in the coordinates of `ℝ⁵`

`dAl_eq`: on `X·X = σ`, `σ = S.sgn`, the operator `dAl` is `g^{ij}∂ᵢ∂ⱼ f - σ (XⁱXʲ ∂ᵢ∂ⱼ f + 4 Xⁱ ∂ᵢ f)`, which is the usual formula for the d'Alembert operator of a hyperboloid in flat space.
-/

open FlatTriviality
open scoped Matrix ContDiff

namespace RealTime.Wick

/-- The coordinate vectors of `ℝ⁵`. -/
def ax (i : Fin 5) : Fin 5 → ℝ := Pi.single i 1

lemma vec_sum (v : Fin 5 → ℝ) : v = ∑ i, v i • ax i := by
  funext j; simp [ax, Finset.sum_apply, Pi.single_apply]

lemma lin_sum (L : (Fin 5 → ℝ) →L[ℝ] ℝ) (v : Fin 5 → ℝ) : L v = ∑ i, v i * L (ax i) := by
  conv_lhs => rw [vec_sum v]
  simp only [map_sum, map_smul, smul_eq_mul]

lemma bil_sum (L : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) →L[ℝ] ℝ) (u v : Fin 5 → ℝ) : L u v = ∑ i, ∑ j, u i * v j * L (ax i) (ax j) := by
  conv_lhs => rw [vec_sum u]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lin_sum (L (ax i)) v, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma along_two (M : Matrix (Fin 5) (Fin 5) ℝ) (f : TestFn) (X : Fin 5 → ℝ) :
    (along M (along M f)).1 X = fderiv ℝ (fderiv ℝ f.1) X (M *ᵥ X) (M *ᵥ X) + fderiv ℝ f.1 X (M *ᵥ (M *ᵥ X)) := by
  have a : HasFDerivAt (fderiv ℝ f.1) (fderiv ℝ (fderiv ℝ f.1) X) X :=
    ((f.2.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) X).hasFDerivAt
  have b : HasFDerivAt (fun X : Fin 5 → ℝ => M *ᵥ X) (LinearMap.toContinuousLinearMap (Matrix.toLin' M)) X := (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).hasFDerivAt
  have c := (a.clm_apply b).fderiv
  change fderiv ℝ (fun X => fderiv ℝ f.1 X (M *ᵥ X)) X (M *ᵥ X) = _
  rw [c]
  change fderiv ℝ f.1 X (M *ᵥ (M *ᵥ X)) + fderiv ℝ (fderiv ℝ f.1) X (M *ᵥ X) (M *ᵥ X) = _
  ring

lemma plane_vec (S : Space) (a b : Fin 5) (X : Fin 5 → ℝ) : planeGen S a b *ᵥ X = fun i => (if i = a then gm S b b * X b else 0) - if i = b then gm S a a * X a else 0 := by
  have g : ∀ c, (gm S *ᵥ X) c = gm S c c * X c := fun c => by unfold gm; rw [Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq]
  unfold planeGen
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec]
  funext i
  simp only [Pi.sub_apply, Matrix.single_mulVec, Function.update_apply, g, Pi.zero_apply, one_mul]

/-- One plane. -/
lemma plane_two {S : Space} {a b : Fin 5} (h : a ≠ b) (L : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) →L[ℝ] ℝ) (l : (Fin 5 → ℝ) →L[ℝ] ℝ) (X : Fin 5 → ℝ) :
    (gm S a a * gm S b b) * (L (planeGen S a b *ᵥ X) (planeGen S a b *ᵥ X) + l (planeGen S a b *ᵥ (planeGen S a b *ᵥ X))) =
      gm S a a * (gm S b b * X b * X b) * L (ax a) (ax a) + gm S b b * (gm S a a * X a * X a) * L (ax b) (ax b) - X a * X b * (L (ax a) (ax b) + L (ax b) (ax a)) - X a * l (ax a) - X b * l (ax b) := by
  have g2 : ∀ c, gm S c c * gm S c c = 1 := fun c => by
    have := congrFun (congrFun (gm_sq S) c) c
    unfold gm at this ⊢
    simpa [Matrix.diagonal_mul_diagonal] using this
  have v : planeGen S a b *ᵥ X = (gm S b b * X b) • ax a - (gm S a a * X a) • ax b := by
    rw [plane_vec]; funext i; simp only [ax, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have v2 : planeGen S a b *ᵥ (planeGen S a b *ᵥ X) = (-(gm S a a * gm S b b) * X a) • ax a - (gm S a a * gm S b b * X b) • ax b := by
    rw [plane_vec, v]; funext i
    simp only [ax, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, h, h.symm, ite_true, ite_false]
    split_ifs <;> ring
  rw [v2, v]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
  have ga := g2 a
  have gb := g2 b
  have gab : gm S a a * gm S a a * (gm S b b * gm S b b) = 1 := by rw [ga, gb, one_mul]
  linear_combination (gm S a a * gm S b b * X b ^ 2 * L (ax a) (ax a)) * gb + (gm S a a * gm S b b * X a ^ 2 * L (ax b) (ax b)) * ga
    - (X a * X b * (L (ax a) (ax b) + L (ax b) (ax a)) + X a * l (ax a) + X b * l (ax b)) * gab

/-- **The d'Alembert operator in the coordinates of `ℝ⁵`.** -/
theorem dAl_eq (S : Space) (f : TestFn) {X : Fin 5 → ℝ} (hX : Pt S X) :
    (dAl S f).1 X = ∑ i, gm S i i * fderiv ℝ (fderiv ℝ f.1) X (ax i) (ax i) - S.sgn * (fderiv ℝ (fderiv ℝ f.1) X X X + 4 * fderiv ℝ f.1 X X) := by
  have i0 : Finset.Ioi (0 : Fin 5) = {1, 2, 3, 4} := by decide
  have i1 : Finset.Ioi (1 : Fin 5) = {2, 3, 4} := by decide
  have i2 : Finset.Ioi (2 : Fin 5) = {3, 4} := by decide
  have i3 : Finset.Ioi (3 : Fin 5) = {4} := by decide
  have i4 : Finset.Ioi (4 : Fin 5) = ∅ := by decide
  have e : (dAl S f).1 X = S.sgn * ∑ a : Fin 5, ∑ b ∈ Finset.Ioi a, (gm S a a * gm S b b) * (fderiv ℝ (fderiv ℝ f.1) X (planeGen S a b *ᵥ X) (planeGen S a b *ᵥ X) + fderiv ℝ f.1 X (planeGen S a b *ᵥ (planeGen S a b *ᵥ X))) := by
    unfold dAl
    simp only [Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, along_two]
  have hX' : ∑ i, gm S i i * X i * X i = S.sgn := by
    rw [← show form S X X = S.sgn from hX]; simp [Fin.sum_univ_five, gm, form]; ring
  have s2 : S.sgn * S.sgn = 1 := by cases S <;> simp [Space.sgn]
  rw [e, Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => plane_two (Finset.mem_Ioi.1 hb).ne _ _ X]
  rw [bil_sum _ X X, lin_sum _ X]
  set L := fderiv ℝ (fderiv ℝ f.1) X
  set l := fderiv ℝ f.1 X
  simp only [Fin.sum_univ_five] at hX' ⊢
  rw [i0, i1, i2, i3, i4]
  simp only [Finset.sum_empty, Finset.sum_insert (show (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5)) by decide), Finset.sum_insert (show (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5)) by decide), Finset.sum_insert (show (3 : Fin 5) ∉ ({4} : Finset (Fin 5)) by decide), Finset.sum_singleton]
  have g2 : ∀ c, gm S c c * gm S c c = 1 := fun c => by
    have := congrFun (congrFun (gm_sq S) c) c
    unfold gm at this ⊢
    simpa [Matrix.diagonal_mul_diagonal] using this
  linear_combination S.sgn * (gm S 0 0 * L (ax 0) (ax 0) + gm S 1 1 * L (ax 1) (ax 1) + gm S 2 2 * L (ax 2) (ax 2) + gm S 3 3 * L (ax 3) (ax 3) + gm S 4 4 * L (ax 4) (ax 4)) * hX'
    + (gm S 0 0 * L (ax 0) (ax 0) + gm S 1 1 * L (ax 1) (ax 1) + gm S 2 2 * L (ax 2) (ax 2) + gm S 3 3 * L (ax 3) (ax 3) + gm S 4 4 * L (ax 4) (ax 4)) * s2
    - S.sgn * (X 0 ^ 2 * L (ax 0) (ax 0) * g2 0 + X 1 ^ 2 * L (ax 1) (ax 1) * g2 1 + X 2 ^ 2 * L (ax 2) (ax 2) * g2 2 + X 3 ^ 2 * L (ax 3) (ax 3) * g2 3 + X 4 ^ 2 * L (ax 4) (ax 4) * g2 4)

end RealTime.Wick
