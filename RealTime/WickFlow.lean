import RealTime.WickStatement

/-!
# One-parameter groups of isometries of the hyperboloids

If `Mᵀ g + g M = 0`, the matrices `exp(s M)` are isometries that preserve the direction of time (`flow_isom`).
-/

open Filter Topology FlatTriviality
open scoped Matrix

namespace RealTime.Wick

/-- The flow `exp(s M)`. -/
noncomputable def flow (M : Matrix (Fin 5) (Fin 5) ℝ) (s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ := NormedSpace.exp (s • M)

section
open scoped Matrix.Norms.Operator
variable (M : Matrix (Fin 5) (Fin 5) ℝ)

lemma flow_zero : flow M 0 = 1 := by unfold flow; rw [zero_smul, NormedSpace.exp_zero]

lemma flow_add (s t : ℝ) : flow M (s + t) = flow M s * flow M t := by
  unfold flow; rw [add_smul]; exact Matrix.exp_add_of_commute _ _ ((Commute.refl M).smul_left s |>.smul_right t)

lemma flow_cont : Continuous (flow M) := by
  unfold flow
  exact (NormedSpace.exp_continuous (𝔸 := Matrix (Fin 5) (Fin 5) ℝ)).comp (by fun_prop)

lemma flow_deriv (s : ℝ) : HasDerivAt (flow M) (flow M s * M) s := hasDerivAt_exp_smul_const M s

lemma flow_vec (s : ℝ) (X : Fin 5 → ℝ) : HasDerivAt (fun s => flow M s *ᵥ X) (flow M s *ᵥ (M *ᵥ X)) s := by
  let L : Matrix (Fin 5) (Fin 5) ℝ →L[ℝ] (Fin 5 → ℝ) := LinearMap.toContinuousLinearMap ((Matrix.mulVecBilin ℝ ℝ).flip X)
  have := L.hasFDerivAt.comp_hasDerivAt s (flow_deriv M s)
  rw [Matrix.mulVec_mulVec]; exact this

lemma flow_vec' (s : ℝ) (X : Fin 5 → ℝ) : HasDerivAt (fun s => flow M s *ᵥ X) (M *ᵥ (flow M s *ᵥ X)) s := by
  have c : flow M s * M = M * flow M s := by
    unfold flow; exact (((Commute.refl M).smul_left s).exp_left).eq
  have := flow_vec M s X
  rwa [Matrix.mulVec_mulVec, c, ← Matrix.mulVec_mulVec] at this

lemma flow_joint : Continuous fun z : ℝ × (Fin 5 → ℝ) => flow M z.1 *ᵥ z.2 := ((flow_cont M).comp continuous_fst).matrix_mulVec continuous_snd

lemma flow_inv (s : ℝ) : flow M (-s) * flow M s = 1 := by rw [← flow_add, neg_add_cancel, flow_zero]
end

lemma gm_sq (S : Space) : gm S * gm S = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> cases S <;> simp [gm, Space.sgn]

lemma flow_form {S : Space} {M : Matrix (Fin 5) (Fin 5) ℝ} (h : Mᵀ * gm S + gm S * M = 0) (s : ℝ) : (flow M s)ᵀ * gm S * flow M s = gm S := by
  have u : IsUnit (gm S) := IsUnit.of_mul_eq_one _ (gm_sq S)
  have inv : (gm S)⁻¹ = gm S := Matrix.inv_eq_right_inv (gm_sq S)
  have e : (s • M)ᵀ = gm S * (-s • M) * (gm S)⁻¹ := by
    have : Mᵀ * gm S = -(gm S * M) := eq_neg_of_add_eq_zero_left h
    have k : Mᵀ = -(gm S * M * gm S) := by rw [← neg_mul, ← this, mul_assoc, gm_sq, mul_one]
    rw [inv, Matrix.transpose_smul, k]; simp
  have a : (flow M s)ᵀ = gm S * flow M (-s) * gm S := by
    unfold flow
    rw [← Matrix.exp_transpose, e, Matrix.exp_conj _ _ u, inv]
  rw [a, mul_assoc (gm S * _), gm_sq, mul_one, mul_assoc, flow_inv, mul_one]

/-- The quantity whose sign is the direction of time. -/
def ori (S : Space) (Λ : Matrix (Fin 5) (Fin 5) ℝ) : ℝ := match S with
  | .dS => Λ 0 0
  | .adS => Λ 0 0 * Λ 4 4 - Λ 0 4 * Λ 4 0

lemma ori_ne {S : Space} {Λ : Matrix (Fin 5) (Fin 5) ℝ} (h : Λᵀ * gm S * Λ = gm S) : ori S Λ ≠ 0 := by
  have q : ∀ i j, (Λᵀ * gm S * Λ) i j = gm S i j := fun i j => by rw [h]
  have q0 := q 0 0
  have q4 := q 4 4
  have q04 := q 0 4
  cases S
  · simp [gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn, Matrix.diagonal] at q0
    intro k
    change Λ 0 0 = 0 at k
    rw [k] at q0
    nlinarith [sq_nonneg (Λ 1 0), sq_nonneg (Λ 2 0), sq_nonneg (Λ 3 0), sq_nonneg (Λ 4 0)]
  · simp [gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn, Matrix.diagonal] at q0 q4 q04
    intro k
    change Λ 0 0 * Λ 4 4 - Λ 0 4 * Λ 4 0 = 0 at k
    set a := Λ 1 0; set b := Λ 2 0; set c := Λ 3 0; set a' := Λ 1 4; set b' := Λ 2 4; set c' := Λ 3 4
    have e1 : Λ 0 0 ^ 2 + Λ 4 0 ^ 2 = 1 + a ^ 2 + b ^ 2 + c ^ 2 := by linarith
    have e2 : Λ 0 4 ^ 2 + Λ 4 4 ^ 2 = 1 + a' ^ 2 + b' ^ 2 + c' ^ 2 := by linarith
    have e3 : Λ 0 0 * Λ 0 4 + Λ 4 0 * Λ 4 4 = a * a' + b * b' + c * c' := by linarith
    have l : (Λ 0 0 * Λ 4 4 - Λ 0 4 * Λ 4 0) ^ 2 = (Λ 0 0 ^ 2 + Λ 4 0 ^ 2) * (Λ 0 4 ^ 2 + Λ 4 4 ^ 2) - (Λ 0 0 * Λ 0 4 + Λ 4 0 * Λ 4 4) ^ 2 := by ring
    rw [k, e1, e2, e3] at l
    nlinarith [sq_nonneg (a * b' - b * a'), sq_nonneg (a * c' - c * a'), sq_nonneg (b * c' - c * b'), sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg a', sq_nonneg b', sq_nonneg c']

lemma ori_cont (S : Space) : Continuous (ori S) := by cases S <;> unfold ori <;> fun_prop

/-- **The flow of a generator consists of isometries.** -/
theorem flow_isom {S : Space} {M : Matrix (Fin 5) (Fin 5) ℝ} (h : Mᵀ * gm S + gm S * M = 0) (s : ℝ) : Isom S (flow M s) := by
  have f := flow_form h
  have p : 0 < ori S (flow M s) := by
    have c : Continuous fun s => ori S (flow M s) := (ori_cont S).comp (flow_cont M)
    have one : ori S (flow M 0) = 1 := by rw [flow_zero]; cases S <;> simp [ori]
    by_contra n
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge c ⟨s, not_lt.1 n⟩ ⟨0, by rw [one]; exact zero_le_one⟩
    exact ori_ne (f t) ht
  refine ⟨f s, ?_⟩
  cases S <;> exact p

lemma plane_gen (S : Space) (a b : Fin 5) : (planeGen S a b)ᵀ * gm S + gm S * planeGen S a b = 0 := by
  have t : (gm S)ᵀ = gm S := Matrix.diagonal_transpose _
  unfold planeGen
  rw [Matrix.transpose_mul, t, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

end RealTime.Wick
