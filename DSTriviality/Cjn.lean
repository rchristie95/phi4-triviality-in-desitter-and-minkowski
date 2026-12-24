module

public import DSTriviality.BFFin
public import DSTriviality.Growth
public import DSTriviality.WalkPerturb

/-!
# Monotonicity of `|U₄|` with couplings and masses that depend on the site

`cjn`: `-U₄` of a finite `φ⁴` system decreases when the masses increase.  The couplings and the masses may depend on the site.  A change of the unit of the field at
each site leads to one common single-site law, where the difference of the masses is a coupling on the diagonal, and `Dom.mon_phi` applies.
-/

@[expose] public section

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The couplings in other units. -/
def KK (J : Matrix ι ι ℝ) (c : ι → ℝ) : Matrix ι ι ℝ := fun x y => J x y * (c x * c y)

lemma weight_rs (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (c : ι → ℝ) (φ : ι → ℝ) :
    weight lam b J (fun x => c x * φ x) = weight (fun x => lam x * c x ^ 4) (fun x => b x * c x ^ 2) (KK J c) φ := by
  unfold weight site pair
  congr 2
  · congr 1; exact sum_congr rfl fun x _ => by ring
  · congr 1; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by unfold KK; ring

/-- Another unit of the field at each site. -/
lemma avg_rs (lam b : ι → ℝ) (J : Matrix ι ι ℝ) {c : ι → ℝ} (c0 : ∀ x, 0 < c x) (f : (ι → ℝ) → ℝ) :
    avg lam b J f = avg (fun x => lam x * c x ^ 4) (fun x => b x * c x ^ 2) (KK J c) fun φ => f fun x => c x * φ x := by
  have P : (∏ x, c x) ≠ 0 := (prod_pos fun x _ => c0 x).ne'
  unfold avg
  rw [FlatTriviality.scale_int c c0, FlatTriviality.scale_int c c0 (weight lam b J)]
  simp only [weight_rs]
  rw [mul_div_mul_left _ _ P]

/-- A mass is a coupling on the diagonal. -/
lemma avg_sh (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (m : ℝ) (f : (ι → ℝ) → ℝ) : avg lam b J f = avg lam (fun _ => m) (J + Matrix.diagonal fun x => m - b x) f := by
  have w : weight lam b J = weight lam (fun _ => m) (J + Matrix.diagonal fun x => m - b x) := by
    ext φ
    unfold weight site pair
    congr 1
    have e : ∑ x, ∑ y, (J + Matrix.diagonal fun x => m - b x) x y * φ x * φ y = ∑ x, ∑ y, J x y * φ x * φ y + ∑ x, (m - b x) * φ x ^ 2 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [Matrix.add_apply, Matrix.diagonal_apply, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
      ring
    rw [e, mul_add, mul_sum (s := univ) (f := fun x => (m - b x) * φ x ^ 2)]
    have e2 : ∑ x, (lam x / 4 * φ x ^ 4 + m / 2 * φ x ^ 2) = ∑ x, (lam x / 4 * φ x ^ 4 + b x / 2 * φ x ^ 2) + ∑ x, 1 / 2 * ((m - b x) * φ x ^ 2) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [e2]; ring
  unfold avg; rw [w]

lemma U4_rs (lam b : ι → ℝ) (J : Matrix ι ι ℝ) {c : ι → ℝ} (c0 : ∀ x, 0 < c x) (m : ℝ) (x y z w : ι) :
    U4 lam b J x y z w = c x * c y * c z * c w * U4 (fun x => lam x * c x ^ 4) (fun _ => m) (KK J c + Matrix.diagonal fun x => m - b x * c x ^ 2) x y z w := by
  have s2 : ∀ x y, S2 lam b J x y = c x * c y * S2 (fun x => lam x * c x ^ 4) (fun _ => m) (KK J c + Matrix.diagonal fun x => m - b x * c x ^ 2) x y := fun x y => by
    unfold S2
    rw [avg_rs lam b J c0, avg_sh _ _ _ m, ← avg_const_mul]
    congr 1; ext φ; ring
  have s4 : S4 lam b J x y z w = c x * c y * c z * c w * S4 (fun x => lam x * c x ^ 4) (fun _ => m) (KK J c + Matrix.diagonal fun x => m - b x * c x ^ 2) x y z w := by
    unfold S4
    rw [avg_rs lam b J c0, avg_sh _ _ _ m, ← avg_const_mul]
    congr 1; ext φ; ring
  unfold U4
  rw [s4]; simp only [s2]; ring

/-- **Monotonicity in the masses**, for couplings and masses that depend on the site. -/
theorem cjn {lam : ι → ℝ} (hl : ∀ x, 0 < lam x) (b : ι → ℝ) {K : Matrix ι ι ℝ} (hK : EntryNonneg K) (sK : K.IsSymm) : CJN lam b K := by
  intro t t0 x y z w
  have r : ∀ x, 0 < √√(lam x) := fun x => Real.sqrt_pos.2 (Real.sqrt_pos.2 (hl x))
  set c : ι → ℝ := fun x => 1 / √√(lam x) with hc
  have c0 : ∀ x, 0 < c x := fun x => one_div_pos.2 (r x)
  have r4 : ∀ x, √√(lam x) ^ 4 = lam x := fun x => by
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (hl x).le]
  have c4 : (fun x => lam x * c x ^ 4) = fun _ => 4 * (1 / 4 : ℝ) := by
    ext x; rw [hc]; dsimp only; rw [div_pow, r4, one_pow]; field_simp [(hl x).ne']
  set b' := shb lam b t with hb'
  have bb : ∀ x, b x ≤ b' x := fun x => by
    have := mul_nonneg (hl x).le (t0 x)
    simp only [hb', shb]; linarith
  set m := ∑ x, |b' x * c x ^ 2| with hm
  have m0 : ∀ x, b' x * c x ^ 2 ≤ m := fun x => (le_abs_self _).trans (single_le_sum (f := fun x => |b' x * c x ^ 2|) (fun _ _ => abs_nonneg _) (mem_univ x))
  rw [U4_rs lam b' K c0 m, U4_rs lam b K c0 m, c4]
  set A : Matrix ι ι ℝ := KK K c + Matrix.diagonal fun x => m - b' x * c x ^ 2 with hA
  set B : Matrix ι ι ℝ := KK K c + Matrix.diagonal fun x => m - b x * c x ^ 2 with hB
  have l4 : (0 : ℝ) < 1 / 4 := by norm_num
  have sy : ∀ d : ι → ℝ, ∀ x y, (KK K c + Matrix.diagonal d) x y = (KK K c + Matrix.diagonal d) y x := fun d x y => by
    simp only [Matrix.add_apply, Matrix.diagonal_apply, KK]
    rw [show K x y = K y x from sK.apply y x, mul_comm (c x)]
    by_cases h : x = y
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have h1 : ∀ x y, 0 ≤ A x y := fun x y => by
    have h1 : 0 ≤ K x y * (c x * c y) := mul_nonneg (hK x y) (mul_pos (c0 x) (c0 y)).le
    simp only [hA, Matrix.add_apply, Matrix.diagonal_apply, KK]
    split_ifs
    · have := m0 x; linarith
    · linarith
  have h2 : ∀ x y, A x y ≤ B x y := fun x y => by
    simp only [hA, hB, Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs
    · have := mul_le_mul_of_nonneg_right (bb x) (sq_nonneg (c x)); linarith
    · exact le_rfl
  have M := Dom.mon_phi (l := 1 / 4) (mu := m) l4 (A := A) (B := B) h1 h2 (sy _) (sy _) x y z w
  rw [Dom.U4_P l4, Dom.U4_P l4] at M
  have cc : 0 ≤ c x * c y * c z * c w := (mul_pos (mul_pos (mul_pos (c0 x) (c0 y)) (c0 z)) (c0 w)).le
  have := mul_le_mul_of_nonneg_left M cc
  linarith

end DSTriviality.PhiFour
