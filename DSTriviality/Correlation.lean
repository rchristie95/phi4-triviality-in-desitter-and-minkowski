import DSTriviality.PhiFour
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.NNReal.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Correlation inequalities for lattice `φ⁴`, and the comparison lemma

Griffiths' first inequality and Lebowitz' inequality are proved for the `φ⁴` weight itself, by the rotation of
four replicas (Ellis and Monroe).  Shlosman's inequality `U₆ ≥ 0` is a hypothesis of the final theorem.
-/

open MeasureTheory Filter Topology Real

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

/-! ## Functions with a power series of non-negative coefficients -/

section pos
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Polynomials with non-negative coefficients, as functions. -/
def Pos (f : (κ → ℝ) → ℝ) : Prop := ∃ p : MvPolynomial κ NNReal, ∀ x, f x = p.eval₂ NNReal.toRealHom x

namespace Pos
omit [Fintype κ] [DecidableEq κ]

lemma const {a : ℝ} (ha : 0 ≤ a) : Pos (fun _ : κ → ℝ => a) :=
  ⟨MvPolynomial.C a.toNNReal, fun x => by rw [MvPolynomial.eval₂_C]; exact (Real.coe_toNNReal a ha).symm⟩

lemma coord (k : κ) : Pos (fun x : κ → ℝ => x k) := ⟨MvPolynomial.X k, fun x => by rw [MvPolynomial.eval₂_X]⟩

lemma add {f g : (κ → ℝ) → ℝ} (hf : Pos f) (hg : Pos g) : Pos (fun x => f x + g x) := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x => by rw [MvPolynomial.eval₂_add, ← hp, ← hq]⟩

lemma mul {f g : (κ → ℝ) → ℝ} (hf : Pos f) (hg : Pos g) : Pos (fun x => f x * g x) := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun x => by rw [MvPolynomial.eval₂_mul, ← hp, ← hq]⟩

lemma pow {f : (κ → ℝ) → ℝ} (hf : Pos f) (n : ℕ) : Pos (fun x => f x ^ n) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ n, fun x => by rw [MvPolynomial.eval₂_pow, ← hp]⟩

lemma sum {α : Type*} (t : Finset α) {f : α → (κ → ℝ) → ℝ} (hf : ∀ a, Pos (f a)) :
    Pos (fun x => ∑ a ∈ t, f a x) := by
  choose p hp using hf
  exact ⟨∑ a ∈ t, p a, fun x => by rw [MvPolynomial.eval₂_sum]; exact Finset.sum_congr rfl fun a _ => hp a x⟩

end Pos

/-- The signs `±1`. -/
def sgn : Fin 2 → ℝ := ![1, -1]

lemma sgn_sq (j : Fin 2) : sgn j * sgn j = 1 := by fin_cases j <;> simp [sgn]

/-- Averaging over all sign changes leaves only even monomials. -/
lemma Pos.symm_nonneg {f : (κ → ℝ) → ℝ} (hf : Pos f) (x : κ → ℝ) :
    0 ≤ ∑ ε : κ → Fin 2, f (fun k => sgn (ε k) * x k) := by
  obtain ⟨p, hp⟩ := hf
  simp only [hp, MvPolynomial.eval₂_eq']
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun m _ => ?_
  rw [← Finset.mul_sum]
  refine mul_nonneg (NNReal.coe_nonneg _) ?_
  have := Finset.prod_univ_sum (fun _ : κ => (Finset.univ : Finset (Fin 2))) (fun k j => (sgn j * x k) ^ (m k))
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  refine Finset.prod_nonneg fun k _ => ?_
  rw [Fin.sum_univ_two]
  simp only [sgn, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul]
  rcases Nat.even_or_odd (m k) with h | h
  · rw [h.neg_pow]; have := h.pow_nonneg (x k); positivity
  · rw [h.neg_pow]; simp

lemma Pos.symm_exp_nonneg {q p : (κ → ℝ) → ℝ} (hq : Pos q) (hp : Pos p) (x : κ → ℝ) :
    0 ≤ ∑ ε : κ → Fin 2, q (fun k => sgn (ε k) * x k) * exp (p (fun k => sgn (ε k) * x k)) := by
  have h : ∀ y : κ → ℝ, HasSum (fun n : ℕ => q y * (p y ^ n / (n.factorial : ℝ))) (q y * exp (p y)) := fun y => by
    have := NormedSpace.expSeries_div_hasSum_exp (p y)
    rw [← Real.exp_eq_exp_ℝ] at this
    exact this.mul_left _
  refine (hasSum_sum fun ε (_ : ε ∈ Finset.univ) => h (fun k => sgn (ε k) * x k)).nonneg fun n => ?_
  have P : Pos (fun y : κ → ℝ => q y * (p y ^ n * (1 / (n.factorial : ℝ)))) :=
    hq.mul ((hp.pow n).mul (.const (by positivity)))
  simpa only [mul_one_div] using P.symm_nonneg x

end pos

/-! ## Linear involutions preserve volume -/

section invol
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]

lemma involution_preserving (T : E →ₗ[ℝ] E) (hT : ∀ e, T (T e) = e) : MeasurePreserving T m m := by
  have d : LinearMap.det T * LinearMap.det T = 1 := by
    rw [← LinearMap.det_comp, show T ∘ₗ T = LinearMap.id from LinearMap.ext hT, LinearMap.det_id]
  have d0 : LinearMap.det T ≠ 0 := fun h => by simp [h] at d
  have d1 : |(LinearMap.det T)⁻¹| = 1 := by
    rw [abs_inv, inv_eq_one]
    have : |LinearMap.det T| * |LinearMap.det T| = 1 := by rw [← abs_mul, d, abs_one]
    nlinarith [abs_nonneg (LinearMap.det T)]
  refine ⟨T.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar m d0, d1, ENNReal.ofReal_one, one_smul]

lemma integral_involution (T : E →ₗ[ℝ] E) (hT : ∀ e, T (T e) = e) (f : E → ℝ) : ∫ e, f (T e) ∂m = ∫ e, f e ∂m := by
  have mT : Measurable T := T.continuous_of_finiteDimensional.measurable
  exact (involution_preserving m T hT).integral_comp' (f := ⟨⟨T, T, hT, hT⟩, mT, mT⟩) f

lemma integrable_involution (T : E →ₗ[ℝ] E) (hT : ∀ e, T (T e) = e) {f : E → ℝ} (hf : Integrable f m) :
    Integrable (fun e => f (T e)) m :=
  (involution_preserving m T hT).integrable_comp_of_integrable hf

/-- Positivity of an integral whose weight is invariant under all sign changes of the coordinates `X k`. -/
theorem integral_nonneg_of_pos {κ : Type*} [Fintype κ] [DecidableEq κ] (X : κ → E → ℝ)
    (S : (κ → Fin 2) → E →ₗ[ℝ] E) (hS : ∀ ε e, S ε (S ε e) = e) (hX : ∀ ε e k, X k (S ε e) = sgn (ε k) * X k e)
    {w : E → ℝ} (w0 : ∀ e, 0 ≤ w e) (hw : ∀ ε e, w (S ε e) = w e) {q p : (κ → ℝ) → ℝ} (hq : Pos q) (hp : Pos p)
    (hi : Integrable (fun e => q (fun k => X k e) * exp (p fun k => X k e) * w e) m) :
    0 ≤ ∫ e, q (fun k => X k e) * exp (p fun k => X k e) * w e ∂m := by
  set F : E → ℝ := fun e => q (fun k => X k e) * exp (p fun k => X k e) * w e with hF
  have h1 : (Fintype.card (κ → Fin 2) : ℝ) * ∫ e, F e ∂m = ∫ e, ∑ ε : κ → Fin 2, F (S ε e) ∂m := by
    rw [integral_finsetSum _ fun ε _ => integrable_involution m (S ε) (hS ε) hi]
    simp only [integral_involution m (S _) (hS _) F, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : 0 ≤ ∫ e, ∑ ε : κ → Fin 2, F (S ε e) ∂m := by
    refine integral_nonneg fun e => ?_
    simp only [hF, hX, hw, ← Finset.sum_mul]
    exact mul_nonneg (hq.symm_exp_nonneg hp _) (w0 e)
  rw [← h1] at h2
  exact nonneg_of_mul_nonneg_right h2 (by exact_mod_cast Fintype.card_pos)

end invol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Griffiths' first inequality -/

/-- Sign changes of single coordinates. -/
def signs (ε : ι → Fin 2) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun φ i := sgn (ε i) * φ i
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp; ring

lemma site_signs (lam b : ι → ℝ) (ε : ι → Fin 2) (φ : ι → ℝ) : site lam b (signs ε φ) = site lam b φ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change lam i / 4 * (sgn (ε i) * φ i) ^ 4 + b i / 2 * (sgn (ε i) * φ i) ^ 2 = _
  have h := sgn_sq (ε i)
  have h2 : (sgn (ε i) * φ i) ^ 2 = φ i ^ 2 := by rw [mul_pow, pow_two (sgn _), h, one_mul]
  have h4 : (sgn (ε i) * φ i) ^ 4 = φ i ^ 4 := by
    rw [show (sgn (ε i) * φ i) ^ 4 = ((sgn (ε i) * φ i) ^ 2) ^ 2 by ring, h2]; ring
  rw [h2, h4]

lemma pos_pair {J : Matrix ι ι ℝ} (hJ : EntryNonneg J) : Pos (pair J) :=
  (Pos.const (by norm_num)).mul (.sum _ fun i => .sum _ fun j => ((Pos.const (hJ i j)).mul (.coord i)).mul (.coord j))

/-- **Griffiths' first inequality.** -/
theorem griffiths {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) {J : Matrix ι ι ℝ} (hJ : EntryNonneg J)
    {q : (ι → ℝ) → ℝ} (hq : Pos q) (tq : Tame q) : 0 ≤ avg lam b J q := by
  refine div_nonneg ?_ (part_pos hl J).le
  have e : ∀ φ, q φ * weight lam b J φ = q φ * exp (pair J φ) * exp (-site lam b φ) := fun φ => by
    rw [weight, exp_add]; ring
  have i := tame_int (b := b) hl J tq
  simp only [e] at i ⊢
  exact integral_nonneg_of_pos (E := ι → ℝ) (κ := ι) volume (fun k φ => φ k) signs
    (fun ε φ => by ext k; change sgn (ε k) * (sgn (ε k) * φ k) = φ k; rw [← mul_assoc, sgn_sq, one_mul])
    (fun ε φ k => rfl) (w := fun φ => exp (-site lam b φ)) (fun φ => (exp_pos _).le)
    (fun ε φ => by rw [site_signs]) (q := q) (p := pair J) hq (pos_pair hJ) i

lemma S2_nonneg {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) {J : Matrix ι ι ℝ} (hJ : EntryNonneg J) (x y : ι) :
    0 ≤ S2 lam b J x y :=
  griffiths hl hJ ((Pos.coord x).mul (.coord y)) ((Tame.coord x).mul (.coord y))

/-! ## Lebowitz' inequality -/

/-- Odd observables have zero expectation. -/
lemma avg_odd (lam b : ι → ℝ) (J : Matrix ι ι ℝ) {p : (ι → ℝ) → ℝ} (hp : ∀ φ, p (-φ) = -p φ) : avg lam b J p = 0 := by
  have w : ∀ φ, weight lam b J (-φ) = weight lam b J φ := fun φ => by
    unfold weight site pair
    simp only [Pi.neg_apply, mul_neg, neg_mul, neg_neg, even_two.neg_pow, (by decide : Even 4).neg_pow]
  have h : ∫ φ, p φ * weight lam b J φ = -∫ φ, p φ * weight lam b J φ := by
    conv_lhs => rw [← integral_neg_eq_self]
    rw [← integral_neg]
    congr 1; ext φ; rw [hp, w]; ring
  unfold avg
  rw [show ∫ φ, p φ * weight lam b J φ = 0 by linarith, zero_div]

/-- The orthogonal matrix, times two, that rotates four replicas. -/
def had : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

/-- Rotation of four replicas. -/
noncomputable def rot : (Fin 4 → ι → ℝ) →ₗ[ℝ] (Fin 4 → ι → ℝ) where
  toFun Φ r i := 1 / 2 * ∑ r', had r r' * Φ r' i
  map_add' _ _ := by ext; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c Φ := by
    ext r i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma rot_apply (Φ : Fin 4 → ι → ℝ) (i : ι) :
    rot Φ 0 i = 1 / 2 * (Φ 0 i + Φ 1 i + Φ 2 i + Φ 3 i) ∧ rot Φ 1 i = 1 / 2 * (Φ 0 i + Φ 1 i - Φ 2 i - Φ 3 i) ∧
    rot Φ 2 i = 1 / 2 * (Φ 0 i - Φ 1 i + Φ 2 i - Φ 3 i) ∧ rot Φ 3 i = 1 / 2 * (Φ 0 i - Φ 1 i - Φ 2 i + Φ 3 i) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · change 1 / 2 * ∑ r', had _ r' * Φ r' i = _
    simp only [Fin.sum_univ_four, had, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring

lemma rot_rot (Φ : Fin 4 → ι → ℝ) : rot (rot Φ) = Φ := by
  ext r i
  obtain ⟨h0, h1, h2, h3⟩ := rot_apply Φ i
  obtain ⟨k0, k1, k2, k3⟩ := rot_apply (rot Φ) i
  fin_cases r
  · change rot (rot Φ) 0 i = Φ 0 i; rw [k0, h0, h1, h2, h3]; ring
  · change rot (rot Φ) 1 i = Φ 1 i; rw [k1, h0, h1, h2, h3]; ring
  · change rot (rot Φ) 2 i = Φ 2 i; rw [k2, h0, h1, h2, h3]; ring
  · change rot (rot Φ) 3 i = Φ 3 i; rw [k3, h0, h1, h2, h3]; ring

/-- Sign change of the first replica. -/
def flip0 : (Fin 4 → ι → ℝ) →ₗ[ℝ] (Fin 4 → ι → ℝ) where
  toFun Φ r i := (if r = 0 then -1 else 1) * Φ r i
  map_add' _ _ := by ext; simp only [Pi.add_apply, mul_add]
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma flip0_flip0 (Φ : Fin 4 → ι → ℝ) : flip0 (flip0 Φ) = Φ := by
  ext r i
  change (if r = 0 then (-1:ℝ) else 1) * ((if r = 0 then -1 else 1) * Φ r i) = Φ r i
  split_ifs <;> ring

/-- Sign changes of single coordinates of all replicas. -/
def signs4 (ε : Fin 4 × ι → Fin 2) : (Fin 4 → ι → ℝ) →ₗ[ℝ] (Fin 4 → ι → ℝ) where
  toFun Φ r i := sgn (ε (r, i)) * Φ r i
  map_add' _ _ := by ext; simp only [Pi.add_apply, mul_add]
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The part of the rotated four-replica action that is even in every variable. -/
noncomputable def evenPart (lam b : ι → ℝ) (Φ : Fin 4 → ι → ℝ) : ℝ :=
  ∑ i, (lam i / 4 * (1 / 4 * ((Φ 0 i ^ 2) ^ 2 + (Φ 1 i ^ 2) ^ 2 + (Φ 2 i ^ 2) ^ 2 + (Φ 3 i ^ 2) ^ 2)
      + 3 / 2 * (Φ 0 i ^ 2 * Φ 1 i ^ 2 + Φ 0 i ^ 2 * Φ 2 i ^ 2 + Φ 0 i ^ 2 * Φ 3 i ^ 2 + Φ 1 i ^ 2 * Φ 2 i ^ 2
        + Φ 1 i ^ 2 * Φ 3 i ^ 2 + Φ 2 i ^ 2 * Φ 3 i ^ 2))
    + b i / 2 * (Φ 0 i ^ 2 + Φ 1 i ^ 2 + Φ 2 i ^ 2 + Φ 3 i ^ 2))

/-- The remaining part, a polynomial with non-negative coefficients once the first replica changes sign. -/
noncomputable def oddPart (lam : ι → ℝ) (J : Matrix ι ι ℝ) (x : Fin 4 × ι → ℝ) : ℝ :=
  ∑ i, 3 / 2 * lam i * (x (0, i) * x (1, i) * x (2, i) * x (3, i)) + ∑ r : Fin 4, pair J (fun i => x (r, i))

lemma prod_weight_rot (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (Φ : Fin 4 → ι → ℝ) :
    ∏ r, weight lam b J (rot (flip0 Φ) r) = exp (oddPart lam J fun k => Φ k.1 k.2) * exp (-evenPart lam b Φ) := by
  have f : ∀ i, flip0 Φ 0 i = -Φ 0 i ∧ flip0 Φ 1 i = Φ 1 i ∧ flip0 Φ 2 i = Φ 2 i ∧ flip0 Φ 3 i = Φ 3 i := fun i => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (if (0 : Fin 4) = 0 then (-1:ℝ) else 1) * Φ 0 i = _; simp
    · change (if (1 : Fin 4) = 0 then (-1:ℝ) else 1) * Φ 1 i = _; simp
    · change (if (2 : Fin 4) = 0 then (-1:ℝ) else 1) * Φ 2 i = _; simp
    · change (if (3 : Fin 4) = 0 then (-1:ℝ) else 1) * Φ 3 i = _; simp
  have r0 := fun i => (rot_apply (flip0 Φ) i).1
  have r1 := fun i => (rot_apply (flip0 Φ) i).2.1
  have r2 := fun i => (rot_apply (flip0 Φ) i).2.2.1
  have r3 := fun i => (rot_apply (flip0 Φ) i).2.2.2
  have f0 := fun i => (f i).1
  have f1 := fun i => (f i).2.1
  have f2 := fun i => (f i).2.2.1
  have f3 := fun i => (f i).2.2.2
  simp only [weight, ← exp_sum]
  rw [← exp_add]
  congr 1
  rw [Finset.sum_add_distrib]
  have hs : ∑ r, -site lam b (rot (flip0 Φ) r)
      = ∑ i, 3 / 2 * lam i * (Φ 0 i * Φ 1 i * Φ 2 i * Φ 3 i) + -evenPart lam b Φ := by
    rw [Fin.sum_univ_four]
    simp only [site, evenPart, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [r0, r1, r2, r3, f0, f1, f2, f3]; ring
  have hp : ∑ r, pair J (rot (flip0 Φ) r) = ∑ r : Fin 4, pair J (Φ r) := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [r0, r1, r2, r3, r0, r1, r2, r3, f0, f1, f2, f3, f0, f1, f2, f3]; ring
  rw [hs, hp]
  unfold oddPart
  ring

/-- Expectation of a product over four independent replicas. -/
lemma replica_integral {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J : Matrix ι ι ℝ) (g : Fin 4 → (ι → ℝ) → ℝ) :
    ∫ Φ : Fin 4 → ι → ℝ, (∏ r, g r (Φ r)) * ∏ r, weight lam b J (Φ r)
      = (∫ φ, weight lam b J φ) ^ 4 * ∏ r, avg lam b J (g r) := by
  have Z := (part_pos (b := b) hl J).ne'
  simp only [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (fun r φ => g r φ * weight lam b J φ), Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [avg]
  field_simp

lemma replica_integrable {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J : Matrix ι ι ℝ) (g : Fin 4 → (ι → ℝ) → ℝ)
    (hg : ∀ r, Tame (g r)) :
    Integrable fun Φ : Fin 4 → ι → ℝ => (∏ r, g r (Φ r)) * ∏ r, weight lam b J (Φ r) := by
  simp only [← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (μ := fun _ : Fin 4 => (volume : Measure (ι → ℝ)))
    (f := fun r φ => g r φ * weight lam b J φ) fun r => tame_int hl J (hg r)

/-- Selects the replica-`r` factor of `Φ r₁ x Φ r₂ y Φ r₃ z Φ r₄ w`. -/
def pick (a b c d : Bool) (x y z w : ι) (φ : ι → ℝ) : ℝ :=
  (if a then φ x else 1) * (if b then φ y else 1) * (if c then φ z else 1) * (if d then φ w else 1)

lemma tame_pick (a b c d : Bool) (x y z w : ι) : Tame (pick a b c d x y z w) := by
  have h : ∀ (a : Bool) (x : ι), Tame (fun φ : ι → ℝ => if a then φ x else 1) := fun a x => by
    cases a
    · simpa using Tame.const (ι := ι) 1
    · simpa using Tame.coord x
  exact (((h a x).mul (h b y)).mul (h c z)).mul (h d w)

/-- Equality of replica labels, as a Boolean. -/
def eqb (r s : Fin 4) : Bool := decide (r = s)

lemma prod_pick (r₁ r₂ r₃ r₄ : Fin 4) (x y z w : ι) (Φ : Fin 4 → ι → ℝ) :
    ∏ r, pick (eqb r₁ r) (eqb r₂ r) (eqb r₃ r) (eqb r₄ r) x y z w (Φ r) = Φ r₁ x * Φ r₂ y * Φ r₃ z * Φ r₄ w := by
  simp only [pick, eqb, decide_eq_true_eq, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, ite_true]

/-- Expanding a product of four sums. -/
lemma four_sums (f g h k : Fin 4 → ℝ) :
    (∑ i, f i) * (∑ i, g i) * (∑ i, h i) * (∑ i, k i) = ∑ i, ∑ j, ∑ l, ∑ n, f i * g j * h l * k n := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

lemma avg_one {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J : Matrix ι ι ℝ) : avg lam b J (fun _ => 1) = 1 := by
  simp only [avg, one_mul]
  exact div_self (part_pos hl J).ne'

/-- The four-replica expectation that produces the connected four-point function. -/
lemma rot_expectation {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J : Matrix ι ι ℝ) (x y z w : ι) :
    Integrable (fun Φ : Fin 4 → ι → ℝ =>
      rot Φ 0 x * rot Φ 1 y * rot Φ 2 z * rot Φ 3 w * ∏ r, weight lam b J (Φ r)) ∧
    ∫ Φ : Fin 4 → ι → ℝ, rot Φ 0 x * rot Φ 1 y * rot Φ 2 z * rot Φ 3 w * ∏ r, weight lam b J (Φ r)
      = (∫ φ, weight lam b J φ) ^ 4 * (1 / 4 * U4 lam b J x y z w) := by
  set P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ι → ℝ) → ℝ := fun r₁ r₂ r₃ r₄ Φ =>
    (∏ r, pick (eqb r₁ r) (eqb r₂ r) (eqb r₃ r) (eqb r₄ r) x y z w (Φ r)) * ∏ r, weight lam b J (Φ r) with hP
  have iP : ∀ r₁ r₂ r₃ r₄, Integrable (P r₁ r₂ r₃ r₄) := fun r₁ r₂ r₃ r₄ =>
    replica_integrable hl J (fun r => pick (eqb r₁ r) (eqb r₂ r) (eqb r₃ r) (eqb r₄ r) x y z w)
      fun r => tame_pick _ _ _ _ _ _ _ _
  set m : Bool → Bool → Bool → Bool → ℝ := fun a b' c d => avg lam b J (pick a b' c d x y z w) with hm
  have vP : ∀ r₁ r₂ r₃ r₄, ∫ Φ, P r₁ r₂ r₃ r₄ Φ
      = (∫ φ, weight lam b J φ) ^ 4 * ∏ r, m (eqb r₁ r) (eqb r₂ r) (eqb r₃ r) (eqb r₄ r) := fun r₁ r₂ r₃ r₄ =>
    replica_integral hl J (fun r => pick (eqb r₁ r) (eqb r₂ r) (eqb r₃ r) (eqb r₄ r) x y z w)
  have expand : ∀ Φ : Fin 4 → ι → ℝ, rot Φ 0 x * rot Φ 1 y * rot Φ 2 z * rot Φ 3 w * ∏ r, weight lam b J (Φ r)
      = ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, 1 / 16 * (had 0 r₁ * had 1 r₂ * had 2 r₃ * had 3 r₄) * P r₁ r₂ r₃ r₄ Φ := by
    intro Φ
    have e := four_sums (fun r => had 0 r * Φ r x) (fun r => had 1 r * Φ r y) (fun r => had 2 r * Φ r z)
      (fun r => had 3 r * Φ r w)
    change (1 / 2 * ∑ r', had 0 r' * Φ r' x) * (1 / 2 * ∑ r', had 1 r' * Φ r' y) * (1 / 2 * ∑ r', had 2 r' * Φ r' z)
      * (1 / 2 * ∑ r', had 3 r' * Φ r' w) * _ = _
    calc _ = 1 / 16 * ((∑ r', had 0 r' * Φ r' x) * (∑ r', had 1 r' * Φ r' y) * (∑ r', had 2 r' * Φ r' z)
          * (∑ r', had 3 r' * Φ r' w)) * ∏ r, weight lam b J (Φ r) := by ring
      _ = _ := by
        rw [e]
        simp only [hP, prod_pick, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
  have i4 := fun r₁ r₂ r₃ r₄ => (iP r₁ r₂ r₃ r₄).const_mul (1 / 16 * (had 0 r₁ * had 1 r₂ * had 2 r₃ * had 3 r₄))
  have i3 := fun r₁ r₂ r₃ => integrable_finsetSum Finset.univ fun r₄ _ => i4 r₁ r₂ r₃ r₄
  have i2 := fun r₁ r₂ => integrable_finsetSum Finset.univ fun r₃ _ => i3 r₁ r₂ r₃
  have i1 := fun r₁ => integrable_finsetSum Finset.univ fun r₂ _ => i2 r₁ r₂
  have total : ∫ Φ : Fin 4 → ι → ℝ, rot Φ 0 x * rot Φ 1 y * rot Φ 2 z * rot Φ 3 w * ∏ r, weight lam b J (Φ r)
      = ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, 1 / 16 * (had 0 r₁ * had 1 r₂ * had 2 r₃ * had 3 r₄)
        * ((∫ φ, weight lam b J φ) ^ 4 * ∏ r, m (eqb r₁ r) (eqb r₂ r) (eqb r₃ r) (eqb r₄ r)) := by
    simp only [expand]
    rw [integral_finsetSum _ fun r₁ _ => i1 r₁]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [integral_finsetSum _ fun r₂ _ => i2 r₁ r₂]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [integral_finsetSum _ fun r₃ _ => i3 r₁ r₂ r₃]
    refine Finset.sum_congr rfl fun r₃ _ => ?_
    rw [integral_finsetSum _ fun r₄ _ => i4 r₁ r₂ r₃ r₄]
    refine Finset.sum_congr rfl fun r₄ _ => ?_
    rw [integral_const_mul, vP]
  have odd : ∀ a b' c d, (xor (xor a b') (xor c d)) = true → m a b' c d = 0 := fun a b' c d h => by
    refine avg_odd lam b J fun φ => ?_
    revert h
    cases a <;> cases b' <;> cases c <;> cases d <;> simp [pick]
  have m0 : m false false false false = 1 := 
    (congrArg (avg lam b J) (funext fun φ => by simp [pick])).trans (avg_one hl J)
  have m12 : m true true false false = S2 lam b J x y := congrArg (avg lam b J) (funext fun φ => by simp [pick])
  have m13 : m true false true false = S2 lam b J x z := congrArg (avg lam b J) (funext fun φ => by simp [pick])
  have m14 : m true false false true = S2 lam b J x w := congrArg (avg lam b J) (funext fun φ => by simp [pick])
  have m23 : m false true true false = S2 lam b J y z := congrArg (avg lam b J) (funext fun φ => by simp [pick])
  have m24 : m false true false true = S2 lam b J y w := congrArg (avg lam b J) (funext fun φ => by simp [pick])
  have m34 : m false false true true = S2 lam b J z w := congrArg (avg lam b J) (funext fun φ => by simp [pick])
  have m4 : m true true true true = S4 lam b J x y z w := congrArg (avg lam b J) (funext fun φ => by simp [pick])
  have o1 := odd true false false false rfl
  have o2 := odd false true false false rfl
  have o3 := odd false false true false rfl
  have o4 := odd false false false true rfl
  have o5 := odd false true true true rfl
  have o6 := odd true false true true rfl
  have o7 := odd true true false true rfl
  have o8 := odd true true true false rfl
  clear_value m
  refine ⟨(integrable_finsetSum Finset.univ fun r₁ _ => i1 r₁).congr (ae_of_all _ fun Φ => (expand Φ).symm), ?_⟩
  rw [total]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, show ∀ r, eqb r r = true from fun r => by simp [eqb],
    show eqb 0 1 = false from rfl, show eqb 0 2 = false from rfl, show eqb 0 3 = false from rfl,
    show eqb 1 0 = false from rfl, show eqb 1 2 = false from rfl, show eqb 1 3 = false from rfl,
    show eqb 2 0 = false from rfl, show eqb 2 1 = false from rfl, show eqb 2 3 = false from rfl,
    show eqb 3 0 = false from rfl, show eqb 3 1 = false from rfl, show eqb 3 2 = false from rfl,
    m0, m12, m13, m14, m23, m24, m34, m4, o1, o2, o3, o4, o5, o6, o7, o8, mul_zero, zero_mul, mul_one, one_mul,
    add_zero, zero_add]
  simp only [had, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  unfold U4
  ring

/-- **Lebowitz' inequality** for lattice `φ⁴` with ferromagnetic couplings. -/
theorem lebowitz {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) {J : Matrix ι ι ℝ} (hJ : EntryNonneg J) (x y z w : ι) :
    U4 lam b J x y z w ≤ 0 := by
  have Z4 : 0 < (∫ φ, weight lam b J φ) ^ 4 := pow_pos (part_pos hl J) 4
  set f : (Fin 4 → ι → ℝ) → ℝ := fun Φ =>
    rot Φ 0 x * rot Φ 1 y * rot Φ 2 z * rot Φ 3 w * ∏ r, weight lam b J (Φ r) with hf
  obtain ⟨int_f, val⟩ := rot_expectation (b := b) hl J x y z w
  have g1 : ∀ Φ, f (rot (flip0 Φ)) = -(Φ 0 x * Φ 1 y * Φ 2 z * Φ 3 w
      * exp (oddPart lam J fun k => Φ k.1 k.2) * exp (-evenPart lam b Φ)) := fun Φ => by
    have e0 : flip0 Φ 0 x = -Φ 0 x := by change (if (0 : Fin 4) = 0 then (-1:ℝ) else 1) * Φ 0 x = _; simp
    have e1 : flip0 Φ 1 y = Φ 1 y := by change (if (1 : Fin 4) = 0 then (-1:ℝ) else 1) * Φ 1 y = _; simp
    have e2 : flip0 Φ 2 z = Φ 2 z := by change (if (2 : Fin 4) = 0 then (-1:ℝ) else 1) * Φ 2 z = _; simp
    have e3 : flip0 Φ 3 w = Φ 3 w := by change (if (3 : Fin 4) = 0 then (-1:ℝ) else 1) * Φ 3 w = _; simp
    simp only [hf]
    rw [prod_weight_rot, rot_rot, e0, e1, e2, e3]
    ring
  have i1 := integrable_involution volume rot rot_rot int_f
  have i2 := (integrable_involution volume flip0 flip0_flip0 i1).neg
  have v : ∫ Φ, f Φ = ∫ Φ, f (rot (flip0 Φ)) := by
    rw [integral_involution volume flip0 flip0_flip0 (fun Φ => f (rot Φ)), integral_involution volume rot rot_rot f]
  have nn : 0 ≤ ∫ Φ : Fin 4 → ι → ℝ, Φ 0 x * Φ 1 y * Φ 2 z * Φ 3 w
      * exp (oddPart lam J fun k => Φ k.1 k.2) * exp (-evenPart lam b Φ) := by
    refine integral_nonneg_of_pos (E := Fin 4 → ι → ℝ) (κ := Fin 4 × ι) volume (fun k Φ => Φ k.1 k.2) signs4
      (fun ε Φ => ?_) (fun ε Φ k => rfl) (w := fun Φ => exp (-evenPart lam b Φ)) (fun Φ => (exp_pos _).le)
      (fun ε Φ => ?_) (q := fun x' => x' (0, x) * x' (1, y) * x' (2, z) * x' (3, w)) (p := oddPart lam J) ?_ ?_ ?_
    · ext r i
      change sgn (ε (r, i)) * (sgn (ε (r, i)) * Φ r i) = Φ r i
      rw [← mul_assoc, sgn_sq, one_mul]
    · have h : ∀ r i, (signs4 ε Φ r i) ^ 2 = Φ r i ^ 2 := fun r i => by
        change (sgn (ε (r, i)) * Φ r i) ^ 2 = _
        rw [mul_pow, pow_two (sgn _), sgn_sq, one_mul]
      simp only [evenPart, h]
    · exact (((Pos.coord _).mul (.coord _)).mul (.coord _)).mul (.coord _)
    · refine (Pos.sum _ fun i => (Pos.const (by have := (hl i).le; positivity)).mul
        ((((Pos.coord _).mul (.coord _)).mul (.coord _)).mul (.coord _))).add (.sum _ fun r => ?_)
      exact (Pos.const (by norm_num)).mul (.sum _ fun i => .sum _ fun j =>
        ((Pos.const (hJ i j)).mul (.coord (r, i))).mul (.coord (r, j)))
    · refine i2.congr (ae_of_all _ fun Φ => ?_)
      change -(f (rot (flip0 Φ))) = _
      rw [g1, neg_neg]
  have : (∫ φ, weight lam b J φ) ^ 4 * (1 / 4 * U4 lam b J x y z w) ≤ 0 := by
    rw [← val]
    change ∫ Φ, f Φ ≤ 0
    rw [v]
    simp only [g1, integral_neg]
    linarith
  nlinarith

/-! ## Lemma 1 for lattice `φ⁴` -/

/-- `G_s` along `J + s v` satisfies the hypotheses of the abstract comparison. -/
theorem flow {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) {J v : Matrix ι ι ℝ} (hJ : EntryNonneg J) (hv : EntryNonneg v)
    (sv : v.IsSymm) (hsum : Summable fun n : ℕ => (Gmat lam b J * v) ^ n) :
    Flow v (fun s => Gmat lam b (J + s • v)) (fun s => Matrix.of (dG lam b (J + s • v) v)) where
  v_nonneg := hv
  G_nonneg s hs x y := S2_nonneg hl (fun i j => add_nonneg (hJ i j) (mul_nonneg hs.1 (hv i j))) x y
  deriv s _ x y := S2_deriv hl J v s x y
  le s hs x y := by
    have hK : EntryNonneg (J + s • v) := fun i j => add_nonneg (hJ i j) (mul_nonneg hs.1 (hv i j))
    have h : ∑ u, ∑ u', v u u' * U4 lam b (J + s • v) x y u u' ≤ 0 :=
      Finset.sum_nonpos fun u _ => Finset.sum_nonpos fun u' _ =>
        mul_nonpos_of_nonneg_of_nonpos (hv u u') (lebowitz hl hK x y u u')
    change dG lam b (J + s • v) v x y ≤ _
    rw [dG_eq lam b _ sv]
    linarith
  summable := by simpa using hsum

/-- **Lemma 1 for lattice `φ⁴`.**  Lower the mass by a symmetric matrix `v ≥ 0` for which the powers of `G₀ v` are
summable.  Then both bounds of the lemma hold entry by entry.  The hypothesis `shlosman` is the inequality `U₆ ≥ 0`
of Shlosman along the way; it is not proved here.  Griffiths' and Lebowitz' inequalities are proved above.
The first bound does not use `shlosman`. -/
theorem comparison {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) {J v : Matrix ι ι ℝ} (hJ : EntryNonneg J) (hv : EntryNonneg v)
    (sv : v.IsSymm) (hsum : Summable fun n : ℕ => (Gmat lam b J * v) ^ n) :
    (∀ x y, Gmat lam b (J + v) x y ≤ ((1 - Gmat lam b J * v)⁻¹ * Gmat lam b J) x y) ∧
    ((∀ s ∈ Set.Icc (0:ℝ) 1, ∀ a c d e u u', 0 ≤ U6 lam b (J + s • v) a c d e u u') →
      ∀ x₁ x₂ x₃ x₄, |U4 lam b (J + v) x₁ x₂ x₃ x₄|
        ≤ Flow.legs (1 - Gmat lam b J * v)⁻¹ (fun a c d e => |U4 lam b J a c d e|) x₁ x₂ x₃ x₄) := by
  have F := flow (b := b) hl hJ hv sv hsum
  have hK : ∀ s ∈ Set.Icc (0:ℝ) 1, EntryNonneg (J + s • v) := fun s hs i j =>
    add_nonneg (hJ i j) (mul_nonneg hs.1 (hv i j))
  refine ⟨fun x y => ?_, fun shlosman x₁ x₂ x₃ x₄ => ?_⟩
  · simpa [res] using F.two_point_le 1 (by simp) x y
  · have key := F.four_point_le (W := fun s a c d e => -U4 lam b (J + s • v) a c d e)
      (W' := fun s x₁ x₂ x₃ x₄ =>
        Flow.oneLeg (Gmat lam b (J + s • v) * v) (fun a c d e => -U4 lam b (J + s • v) a c d e) x₁ x₂ x₃ x₄
          - 1 / 2 * ∑ u, ∑ u', v u u' * U6 lam b (J + s • v) x₁ x₂ x₃ x₄ u u')
      (fun a c d e => neg_nonneg.2 (lebowitz hl (hK 0 (by simp)) a c d e))
      (fun s _ a c d e => U4_deriv hl J sv s a c d e)
      (fun s hs a c d e => by
        have : 0 ≤ ∑ u, ∑ u', v u u' * U6 lam b (J + s • v) a c d e u u' :=
          Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun u' _ => mul_nonneg (hv u u') (shlosman s hs _ _ _ _ _ _)
        linarith) 1 (by simp) x₁ x₂ x₃ x₄
    have hJv : EntryNonneg (J + v) := by simpa using hK 1 (by simp)
    have e1 : ∀ a c d e, |U4 lam b (J + v) a c d e| = -U4 lam b (J + v) a c d e := fun a c d e =>
      abs_of_nonpos (lebowitz hl hJv a c d e)
    have e2 : ∀ a c d e, |U4 lam b J a c d e| = -U4 lam b J a c d e := fun a c d e =>
      abs_of_nonpos (lebowitz hl hJ a c d e)
    simp only [e1, e2]
    simpa [res] using key

/-- **Theorem 2, step (iii), on a finite lattice.**  The fourth cumulant of the smeared field `∑ f φ`, `f ≥ 0`, in the
lowered mass is bounded by the four-point function at `v = 0`, smeared with the propagated function
`g = f (1 - G₀ v)⁻¹`. -/
theorem cumulant_bound {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) {J v : Matrix ι ι ℝ} (hJ : EntryNonneg J)
    (hv : EntryNonneg v) (sv : v.IsSymm) (hsum : Summable fun n : ℕ => (Gmat lam b J * v) ^ n)
    (shlosman : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ a c d e u u', 0 ≤ U6 lam b (J + s • v) a c d e u u')
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ a, ∑ c, ∑ d, ∑ e, f a * f c * f d * f e * |U4 lam b (J + v) a c d e|
      ≤ ∑ a, ∑ c, ∑ d, ∑ e, Matrix.vecMul f (1 - Gmat lam b J * v)⁻¹ a * Matrix.vecMul f (1 - Gmat lam b J * v)⁻¹ c
          * Matrix.vecMul f (1 - Gmat lam b J * v)⁻¹ d * Matrix.vecMul f (1 - Gmat lam b J * v)⁻¹ e
          * |U4 lam b J a c d e| := by
  have key := (comparison (b := b) hl hJ hv sv hsum).2 shlosman
  set A := (1 - Gmat lam b J * v)⁻¹
  set W : ι → ι → ι → ι → ℝ := fun a c d e => |U4 lam b J a c d e|
  have step : ∑ a, ∑ c, ∑ d, ∑ e, f a * f c * f d * f e * |U4 lam b (J + v) a c d e|
      ≤ ∑ a, ∑ c, ∑ d, ∑ e, f a * f c * f d * f e * Flow.legs A W a c d e :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (key a c d e) (mul_nonneg (mul_nonneg (mul_nonneg (hf a) (hf c)) (hf d)) (hf e))
  refine step.trans (le_of_eq ?_)
  -- both sides are the same sum over eight indices
  have L : ∑ a, ∑ c, ∑ d, ∑ e, f a * f c * f d * f e * Flow.legs A W a c d e
      = ∑ x : ι × ι × ι × ι, ∑ y : ι × ι × ι × ι, (f x.1 * A x.1 y.1) * (f x.2.1 * A x.2.1 y.2.1)
          * (f x.2.2.1 * A x.2.2.1 y.2.2.1) * (f x.2.2.2 * A x.2.2.2 y.2.2.2) * W y.1 y.2.1 y.2.2.1 y.2.2.2 := by
    simp only [Fintype.sum_prod_type, Flow.legs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [L, Finset.sum_comm]
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

end DSTriviality.PhiFour
