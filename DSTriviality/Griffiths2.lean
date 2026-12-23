import DSTriviality.Correlation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Griffiths' second inequality, and the summability condition of the comparison lemma
-/

open MeasureTheory Filter Topology Real

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Two replicas -/

/-- Rotation of two replicas by 45 degrees. -/
noncomputable def rot2 : (Fin 2 → ι → ℝ) →ₗ[ℝ] (Fin 2 → ι → ℝ) where
  toFun Φ r i := (√2)⁻¹ * (Φ 0 i + sgn r * Φ 1 i)
  map_add' _ _ := by ext; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma rot2_apply (Φ : Fin 2 → ι → ℝ) (i : ι) :
    rot2 Φ 0 i = (√2)⁻¹ * (Φ 0 i + Φ 1 i) ∧ rot2 Φ 1 i = (√2)⁻¹ * (Φ 0 i - Φ 1 i) := by
  constructor
  · change (√2)⁻¹ * (Φ 0 i + sgn 0 * Φ 1 i) = _
    simp only [sgn, Matrix.cons_val_zero]; ring
  · change (√2)⁻¹ * (Φ 0 i + sgn 1 * Φ 1 i) = _
    simp only [sgn, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

lemma inv_sqrt_two_sq : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma rot2_rot2 (Φ : Fin 2 → ι → ℝ) : rot2 (rot2 Φ) = Φ := by
  have c := inv_sqrt_two_sq
  ext r i
  obtain ⟨h0, h1⟩ := rot2_apply Φ i
  obtain ⟨k0, k1⟩ := rot2_apply (rot2 Φ) i
  fin_cases r
  · change rot2 (rot2 Φ) 0 i = Φ 0 i; rw [k0, h0, h1]; linear_combination 2 * Φ 0 i * c
  · change rot2 (rot2 Φ) 1 i = Φ 1 i; rw [k1, h0, h1]; linear_combination 2 * Φ 1 i * c

/-- Sign changes of single coordinates of both replicas. -/
def signs2 (ε : Fin 2 × ι → Fin 2) : (Fin 2 → ι → ℝ) →ₗ[ℝ] (Fin 2 → ι → ℝ) where
  toFun Φ r i := sgn (ε (r, i)) * Φ r i
  map_add' _ _ := by ext; simp only [Pi.add_apply, mul_add]
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The single-site part of the rotated two-replica action, even in every variable. -/
noncomputable def even2 (lam b : ι → ℝ) (Φ : Fin 2 → ι → ℝ) : ℝ :=
  ∑ i, (lam i / 4 * (1 / 2 * ((Φ 0 i ^ 2) ^ 2 + (Φ 1 i ^ 2) ^ 2) + 3 * (Φ 0 i ^ 2 * Φ 1 i ^ 2))
    + b i / 2 * (Φ 0 i ^ 2 + Φ 1 i ^ 2))

lemma weight_rot2 (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (Φ : Fin 2 → ι → ℝ) :
    weight lam b J (rot2 Φ 0) * weight lam b J (rot2 Φ 1)
      = exp (pair J (fun i => Φ 0 i) + pair J (fun i => Φ 1 i)) * exp (-even2 lam b Φ) := by
  have c := inv_sqrt_two_sq
  have c4 : (√2)⁻¹ ^ 4 = (1 / 4 : ℝ) := by rw [show (√2)⁻¹ ^ 4 = ((√2)⁻¹ ^ 2) ^ 2 by ring, c]; norm_num
  have r0 := fun i => (rot2_apply Φ i).1
  have r1 := fun i => (rot2_apply Φ i).2
  simp only [weight]
  rw [← exp_add, ← exp_add]
  congr 1
  have hs : site lam b (rot2 Φ 0) + site lam b (rot2 Φ 1) = even2 lam b Φ := by
    simp only [site, even2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [r0, r1]
    simp only [mul_pow, c, c4]; ring
  have hp : pair J (rot2 Φ 0) + pair J (rot2 Φ 1) = pair J (fun i => Φ 0 i) + pair J (fun i => Φ 1 i) := by
    simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [r0, r1, r0, r1]
    linear_combination J i j * (Φ 0 i * Φ 0 j + Φ 1 i * Φ 1 j) * c
  linarith

lemma two_replica {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J : Matrix ι ι ℝ) {g h : (ι → ℝ) → ℝ} (hg : Tame g)
    (hh : Tame h) :
    Integrable (fun Φ : Fin 2 → ι → ℝ => g (Φ 0) * h (Φ 1) * (weight lam b J (Φ 0) * weight lam b J (Φ 1))) ∧
    ∫ Φ : Fin 2 → ι → ℝ, g (Φ 0) * h (Φ 1) * (weight lam b J (Φ 0) * weight lam b J (Φ 1))
      = (∫ φ, weight lam b J φ) ^ 2 * (avg lam b J g * avg lam b J h) := by
  have Z := (part_pos (b := b) hl J).ne'
  set f : Fin 2 → (ι → ℝ) → ℝ := ![fun φ => g φ * weight lam b J φ, fun φ => h φ * weight lam b J φ] with hf
  have e : ∀ Φ : Fin 2 → ι → ℝ, g (Φ 0) * h (Φ 1) * (weight lam b J (Φ 0) * weight lam b J (Φ 1)) = ∏ r, f r (Φ r) :=
    fun Φ => by
      rw [Fin.prod_univ_two]
      simp only [hf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  simp only [e]
  refine ⟨Integrable.fintype_prod (μ := fun _ : Fin 2 => (volume : Measure (ι → ℝ))) (f := f) fun r => ?_, ?_⟩
  · fin_cases r
    · exact tame_int hl J hg
    · exact tame_int hl J hh
  · rw [integral_fintype_prod_volume_eq_prod f, Fin.prod_univ_two]
    simp only [hf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, avg]
    field_simp

/-- **Griffiths' second inequality** for the four-point function. -/
theorem griffiths_two {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) {J : Matrix ι ι ℝ} (hJ : EntryNonneg J) (x y z w : ι) :
    S2 lam b J x y * S2 lam b J z w ≤ S4 lam b J x y z w := by
  have T2 : ∀ x y : ι, Tame (fun φ : ι → ℝ => φ x * φ y) := fun x y => (Tame.coord x).mul (.coord y)
  have T4 : Tame (fun φ : ι → ℝ => φ x * φ y * φ z * φ w) := ((T2 x y).mul (.coord z)).mul (.coord w)
  have Z2 : 0 < (∫ φ, weight lam b J φ) ^ 2 := pow_pos (part_pos hl J) 2
  obtain ⟨i1, v1⟩ := two_replica (b := b) hl J T4 (Tame.const 1)
  obtain ⟨i2, v2⟩ := two_replica (b := b) hl J (Tame.const 1) T4
  obtain ⟨i3, v3⟩ := two_replica (b := b) hl J (T2 x y) (T2 z w)
  obtain ⟨i4, v4⟩ := two_replica (b := b) hl J (T2 z w) (T2 x y)
  set f : (Fin 2 → ι → ℝ) → ℝ := fun Φ => (Φ 0 x * Φ 0 y - Φ 1 x * Φ 1 y) * (Φ 0 z * Φ 0 w - Φ 1 z * Φ 1 w)
    * (weight lam b J (Φ 0) * weight lam b J (Φ 1)) with hf
  have ef : ∀ Φ, f Φ = Φ 0 x * Φ 0 y * Φ 0 z * Φ 0 w * 1 * (weight lam b J (Φ 0) * weight lam b J (Φ 1))
      + 1 * (Φ 1 x * Φ 1 y * Φ 1 z * Φ 1 w) * (weight lam b J (Φ 0) * weight lam b J (Φ 1))
      - (Φ 0 x * Φ 0 y * (Φ 1 z * Φ 1 w) * (weight lam b J (Φ 0) * weight lam b J (Φ 1))
        + Φ 0 z * Φ 0 w * (Φ 1 x * Φ 1 y) * (weight lam b J (Φ 0) * weight lam b J (Φ 1))) := fun Φ => by
    simp only [hf]; ring
  have int_f : Integrable f := ((i1.add i2).sub (i3.add i4)).congr (ae_of_all _ fun Φ => (ef Φ).symm)
  have val : ∫ Φ, f Φ = (∫ φ, weight lam b J φ) ^ 2 * (2 * (S4 lam b J x y z w - S2 lam b J x y * S2 lam b J z w)) := by
    simp only [ef]
    have s1 := integral_sub (i1.add i2) (i3.add i4)
    have s2 := integral_add i1 i2
    have s3 := integral_add i3 i4
    simp only [Pi.add_apply] at s1
    rw [s1, s2, s3, v1, v2, v3, v4, avg_one hl J]
    simp only [S4, S2]; ring
  have c := inv_sqrt_two_sq
  have g1 : ∀ Φ, f (rot2 Φ) = (Φ 0 x * Φ 1 y + Φ 1 x * Φ 0 y) * (Φ 0 z * Φ 1 w + Φ 1 z * Φ 0 w)
      * exp (pair J (fun i => Φ 0 i) + pair J (fun i => Φ 1 i)) * exp (-even2 lam b Φ) := fun Φ => by
    have r0 := fun i => (rot2_apply Φ i).1
    have r1 := fun i => (rot2_apply Φ i).2
    have q : ∀ x y, rot2 Φ 0 x * rot2 Φ 0 y - rot2 Φ 1 x * rot2 Φ 1 y = Φ 0 x * Φ 1 y + Φ 1 x * Φ 0 y := fun x y => by
      rw [r0, r1, r0, r1]
      linear_combination 2 * (Φ 0 x * Φ 1 y + Φ 1 x * Φ 0 y) * c
    simp only [hf]
    rw [weight_rot2, q, q, mul_assoc _ (exp _) (exp _)]
  have i5 := integrable_involution volume rot2 rot2_rot2 int_f
  have nn : 0 ≤ ∫ Φ, f (rot2 Φ) := by
    simp only [g1] at i5 ⊢
    refine integral_nonneg_of_pos (E := Fin 2 → ι → ℝ) (κ := Fin 2 × ι) volume (fun k Φ => Φ k.1 k.2) signs2
      (fun ε Φ => ?_) (fun ε Φ k => rfl) (w := fun Φ => exp (-even2 lam b Φ)) (fun Φ => (exp_pos _).le)
      (fun ε Φ => ?_)
      (q := fun t => (t (0, x) * t (1, y) + t (1, x) * t (0, y)) * (t (0, z) * t (1, w) + t (1, z) * t (0, w)))
      (p := fun t => pair J (fun i => t (0, i)) + pair J (fun i => t (1, i))) ?_ ?_ i5
    · ext r i
      change sgn (ε (r, i)) * (sgn (ε (r, i)) * Φ r i) = Φ r i
      rw [← mul_assoc, sgn_sq, one_mul]
    · have h : ∀ r i, (signs2 ε Φ r i) ^ 2 = Φ r i ^ 2 := fun r i => by
        change (sgn (ε (r, i)) * Φ r i) ^ 2 = _
        rw [mul_pow, pow_two (sgn _), sgn_sq, one_mul]
      simp only [even2, h]
    · exact (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _))).mul
        (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _)))
    · have P : ∀ r : Fin 2, Pos (fun t : Fin 2 × ι → ℝ => pair J (fun i => t (r, i))) := fun r =>
        (Pos.const (by norm_num)).mul (.sum _ fun i => .sum _ fun j =>
          ((Pos.const (hJ i j)).mul (.coord (r, i))).mul (.coord (r, j)))
      exact (P 0).add (P 1)
  rw [integral_involution volume rot2 rot2_rot2 f, val] at nn
  have := nonneg_of_mul_nonneg_right nn Z2
  linarith

/-- The bound `|U₄(1,2,3,4)| ≤ G(1,3) G(2,4) + G(1,4) G(2,3)` used for the tail in Theorem 2. -/
theorem U4_abs_le {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) {J : Matrix ι ι ℝ} (hJ : EntryNonneg J) (x y z w : ι) :
    |U4 lam b J x y z w| ≤ S2 lam b J x z * S2 lam b J y w + S2 lam b J x w * S2 lam b J y z := by
  rw [abs_of_nonpos (lebowitz hl hJ x y z w)]
  have := griffiths_two (b := b) hl hJ x y z w
  unfold U4
  linarith

/-! ## From a norm bound to summability -/

open scoped Matrix.Norms.L2Operator in
/-- For a diagonal `v = diag d²`, the bound `‖v^{1/2} G v^{1/2}‖ < 1` of Theorem 2, step (i), gives the summability that
the comparison lemma needs. -/
theorem summable_of_norm_lt_one (G : Matrix ι ι ℝ) (d : ι → ℝ)
    (h : ‖Matrix.diagonal d * G * Matrix.diagonal d‖ < 1) :
    Summable fun n : ℕ => (G * Matrix.diagonal fun i => d i ^ 2) ^ n := by
  set D := Matrix.diagonal d with hD
  have hDD : (Matrix.diagonal fun i => d i ^ 2) = D * D := by
    rw [hD, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
  have e : ∀ n : ℕ, (G * (D * D)) ^ (n + 1) = G * D * (D * G * D) ^ n * D := by
    intro n
    induction n with
    | zero => simp [mul_assoc]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ (D * G * D)]
      simp only [mul_assoc]
  rw [hDD, ← summable_nat_add_iff 1]
  simp only [e]
  exact ((summable_geometric_of_norm_lt_one h).mul_left (G * D)).mul_right D

open scoped Matrix.Norms.L2Operator in
/-- **Lemma 1 as Theorem 2 uses it:** a site-dependent lowering `v_i = d_i²` of the mass, with the condition
`‖v^{1/2} G₀ v^{1/2}‖ < 1`.  Only `shlosman` (`U₆ ≥ 0`) is assumed, and only for the second bound. -/
theorem comparison_diagonal {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) {J : Matrix ι ι ℝ} (hJ : EntryNonneg J) (d : ι → ℝ)
    (h : ‖Matrix.diagonal d * Gmat lam b J * Matrix.diagonal d‖ < 1) :
    let v := Matrix.diagonal fun i => d i ^ 2
    (∀ x y, Gmat lam b (J + v) x y ≤ ((1 - Gmat lam b J * v)⁻¹ * Gmat lam b J) x y) ∧
    ((∀ s ∈ Set.Icc (0:ℝ) 1, ∀ a c e f u u', 0 ≤ U6 lam b (J + s • v) a c e f u u') →
      ∀ x₁ x₂ x₃ x₄, |U4 lam b (J + v) x₁ x₂ x₃ x₄|
        ≤ Flow.legs (1 - Gmat lam b J * v)⁻¹ (fun a c e f => |U4 lam b J a c e f|) x₁ x₂ x₃ x₄) := by
  refine comparison hl hJ (fun i j => ?_) (Matrix.isSymm_diagonal _) (summable_of_norm_lt_one _ d h)
  rw [Matrix.diagonal_apply]
  split_ifs
  · positivity
  · exact le_rfl

/-- Adding `w` to the diagonal of the pair coupling lowers the mass parameter: `J + diag w` with mass `b` is the same
weight as `J` with mass `b - w`. -/
theorem weight_diagonal (lam b w : ι → ℝ) (J : Matrix ι ι ℝ) :
    weight lam b (J + Matrix.diagonal w) = weight lam (fun i => b i - w i) J := by
  ext φ
  unfold weight
  congr 1
  have h : pair (J + Matrix.diagonal w) φ = pair J φ + 1 / 2 * ∑ i, w i * φ i ^ 2 := by
    have : ∑ i, ∑ j, Matrix.diagonal w i j * φ i * φ j = ∑ i, w i * φ i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj]; ring) (by simp)]
      rw [Matrix.diagonal_apply_eq]; ring
    simp only [pair, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    rw [this]; ring
  rw [h]
  simp only [site, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [add_comm (pair J φ), ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end DSTriviality.PhiFour
