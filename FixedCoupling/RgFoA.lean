import DSTriviality.FoldFix

/-!
# Folding for several sources, for reflections that may fix sites

`fo_pos`: all moments of `φ_y + φ_θy`, `φ_y - φ_θy` (`y ∈ A`) and of `φ_p` (`p` fixed) are non-negative, for couplings that are stronger on the side `A`.
The site terms (the diagonal of `J`) have any sign and size; only `J (θ x) (θ x) ≤ J x x` for `x ∈ A` is used.
`fo_prod`: `⟨∏ φ(p i)⟩ ≤ ⟨∏ φ(F (p i))⟩`, where `F` folds onto `A`.  `fo_two`: two sources.
-/

open MeasureTheory Filter Topology Real
open DSTriviality.Spin DSTriviality.PhiFour

set_option linter.unusedSectionVars false

namespace Rg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Couplings that are at least as strong on the side `A` as in the mirror image.  The diagonal is the site term. -/
structure fo_Folds (θ : ι → ι) (A : Finset ι) (J : Matrix ι ι ℝ) : Prop where
  cross : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → |J x (θ y) + J (θ x) y| ≤ J x y + J (θ x) (θ y)
  mono : ∀ x ∈ A, ∀ y ∈ A, |J x (θ y) - J (θ x) y| ≤ J x y - J (θ x) (θ y)
  side : ∀ x ∈ A, ∀ p, p ∉ A → θ p ∉ A → |J (θ x) p| ≤ J x p ∧ |J p (θ x)| ≤ J p x
  fixed : ∀ p q, p ∉ A → θ p ∉ A → q ∉ A → θ q ∉ A → p ≠ q → 0 ≤ J p q

/-- The folding map: the reflection on the far side, the identity elsewhere. -/
def fo_F (θ : ι → ι) (A : Finset ι) (y : ι) : ι := if θ y ∈ A then θ y else y

/-- `φ_x` in terms of the `qs`. -/
noncomputable def fo_L (θ : ι → ι) (A : Finset ι) (x : ι) (X : ι → ℝ) : ℝ :=
  if x ∈ A then 1 / 2 * (X x + X (θ x)) else if θ x ∈ A then 1 / 2 * (X (θ x) - X x) else X x

/-- The interaction in terms of the `qs`. -/
noncomputable def fo_p (θ : ι → ι) (A : Finset ι) (K : Matrix ι ι ℝ) (X : ι → ℝ) : ℝ :=
  1 / 2 * ∑ x with (x ∈ A ∨ θ x ∉ A), ∑ y with (y ∈ A ∨ θ y ∉ A),
    ((K x y * fo_L θ A x X * fo_L θ A y X + if y ∈ A then K x (θ y) * fo_L θ A x X * fo_L θ A (θ y) X else 0)
      + if x ∈ A then (K (θ x) y * fo_L θ A (θ x) X * fo_L θ A y X
          + if y ∈ A then K (θ x) (θ y) * fo_L θ A (θ x) X * fo_L θ A (θ y) X else 0) else 0)

lemma fo_pos_congr {κ : Type*} {f g : (κ → ℝ) → ℝ} (h : ∀ X, f X = g X) (hg : Pos g) : Pos f := by
  rw [show f = g from funext h]; exact hg

section
variable {θ : ι → ι} {A : Finset ι} (R : ReflF θ A)
include R

lemma fo_L_qs (x : ι) (φ : ι → ℝ) : fo_L θ A x (fun y => qs θ A y φ) = φ x := by
  have s := sm_qs R x φ
  have d := df_qs R x φ
  unfold sm at s
  unfold df at d
  unfold fo_L
  split_ifs at s d ⊢ <;> linarith

lemma fo_sum (g : ι → ℝ) : ∑ y, g y = ∑ y with (y ∈ A ∨ θ y ∉ A), (g y + if y ∈ A then g (θ y) else 0) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∈ A ∨ θ y ∉ A) g]
  congr 1
  rw [← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_bij' (fun y _ => θ y) (fun y _ => θ y) ?_ ?_ ?_ ?_ ?_
  · intro y h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at h ⊢
    exact ⟨Or.inl h.2, h.2⟩
  · intro y h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at h ⊢
    exact ⟨R.dis y h.2, by rw [R.inv]; exact h.2⟩
  · intro y _; exact R.inv y
  · intro y _; exact R.inv y
  · intro y _; rw [R.inv]

lemma fo_p_eq (K : Matrix ι ι ℝ) (φ : ι → ℝ) : fo_p θ A K (fun y => qs θ A y φ) = pair K φ := by
  unfold fo_p pair
  simp only [fo_L_qs R]
  congr 1
  rw [fo_sum R]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [fo_sum R fun y => K x y * φ x * φ y, Finset.sum_add_distrib (f := fun y => K x y * φ x * φ y + _)]
  congr 1
  split_ifs with h
  · rw [fo_sum R fun y => K (θ x) y * φ (θ x) * φ y]
  · simp

lemma fo_p_pos {K : Matrix ι ι ℝ} (c1 : ∀ x ∈ A, ∀ y ∈ A, |K x (θ y) + K (θ x) y| ≤ K x y + K (θ x) (θ y))
    (c2 : ∀ x ∈ A, ∀ y ∈ A, |K x (θ y) - K (θ x) y| ≤ K x y - K (θ x) (θ y))
    (c3 : ∀ x ∈ A, ∀ p, p ∉ A → θ p ∉ A → |K (θ x) p| ≤ K x p ∧ |K p (θ x)| ≤ K p x)
    (c4 : ∀ p q, p ∉ A → θ p ∉ A → q ∉ A → θ q ∉ A → 0 ≤ K p q) : Pos (fo_p θ A K) := by
  have term : ∀ {c : ℝ} (u v : ι), 0 ≤ c → Pos fun X : ι → ℝ => c * (X u * X v) := fun u v h =>
    (Pos.const h).mul ((Pos.coord u).mul (.coord v))
  refine (Pos.const (by norm_num)).mul (pos_sum _ fun x hx => pos_sum _ fun y hy => ?_)
  replace hx := (Finset.mem_filter.1 hx).2
  replace hy := (Finset.mem_filter.1 hy).2
  by_cases ax : x ∈ A <;> by_cases ay : y ∈ A
  · have a1 := abs_le.1 (c1 x ax y ay)
    have a2 := abs_le.1 (c2 x ax y ay)
    refine fo_pos_congr (g := fun X =>
        (K x y + K (θ x) (θ y) + (K x (θ y) + K (θ x) y)) / 4 * (X x * X y)
        + (K x y + K (θ x) (θ y) - (K x (θ y) + K (θ x) y)) / 4 * (X (θ x) * X (θ y))
        + (K x y - K (θ x) (θ y) - (K x (θ y) - K (θ x) y)) / 4 * (X x * X (θ y))
        + (K x y - K (θ x) (θ y) + (K x (θ y) - K (θ x) y)) / 4 * (X (θ x) * X y)) (fun X => ?_) ?_
    · simp only [fo_L, ax, ay, R.dis x ax, R.dis y ay, R.inv, ite_true, ite_false]; ring
    · exact (((term _ _ (by linarith [a1.1])).add (term _ _ (by linarith [a1.2]))).add (term _ _ (by linarith [a2.2]))).add
        (term _ _ (by linarith [a2.1]))
  · have ty := hy.resolve_left ay
    have a := abs_le.1 (c3 x ax y ay ty).1
    refine fo_pos_congr (g := fun X => (K x y + K (θ x) y) / 2 * (X x * X y) + (K x y - K (θ x) y) / 2 * (X (θ x) * X y)) (fun X => ?_) ?_
    · simp only [fo_L, ax, ay, ty, R.dis x ax, R.inv, ite_true, ite_false]; ring
    · exact (term _ _ (by linarith [a.1])).add (term _ _ (by linarith [a.2]))
  · have tx := hx.resolve_left ax
    have a := abs_le.1 (c3 y ay x ax tx).2
    refine fo_pos_congr (g := fun X => (K x y + K x (θ y)) / 2 * (X x * X y) + (K x y - K x (θ y)) / 2 * (X x * X (θ y))) (fun X => ?_) ?_
    · simp only [fo_L, ax, ay, tx, R.dis y ay, R.inv, ite_true, ite_false]; ring
    · exact (term _ _ (by linarith [a.1])).add (term _ _ (by linarith [a.2]))
  · have tx := hx.resolve_left ax
    have ty := hy.resolve_left ay
    refine fo_pos_congr (g := fun X => K x y * (X x * X y)) (fun X => ?_) (term _ _ (c4 x y ax tx ay ty))
    simp only [fo_L, ax, ay, tx, ty, ite_false]; ring

/-- **Folding**: polynomials in the `qs` with non-negative coefficients have non-negative expectation. -/
theorem fo_pos {ρ : Measure ℝ} (hρ : Law ρ) {J : Matrix ι ι ℝ} (F : fo_Folds θ A J) {q : (ι → ℝ) → ℝ} (hq : Pos q) :
    0 ≤ ev ρ J fun φ => q fun y => qs θ A y φ := by
  refine div_nonneg ?_ (Z_pos hρ J).le
  have tq := Tm.eval nsq_nonneg (tm_qs R) hq
  -- a multiple of `|φ|²` makes the diagonal coefficients non-negative
  set c : ℝ := ∑ x, ∑ y, |J x y| with hc
  have ab : ∀ x y, |J x y| ≤ c := fun x y =>
    (Finset.single_le_sum (f := fun y => |J x y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (f := fun x => ∑ y, |J x y|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ x))
  set K : Matrix ι ι ℝ := J + (2 * c) • (1 : Matrix ι ι ℝ) with hK
  have pK : ∀ φ, pair J φ = pair K φ - c * nsq φ := fun φ => by
    have : pair (1 : Matrix ι ι ℝ) φ = 1 / 2 * nsq φ := by
      simp only [pair, nsq, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        pow_two]
    rw [hK, pair_add_smul, this]; ring
  have off : ∀ {x y}, x ≠ y → K x y = J x y := fun {x y} h => by simp [hK, h]
  have dia : ∀ x, K x x = J x x + 2 * c := fun x => by simp [hK]
  have neA : ∀ {x y}, x ∈ A → y ∈ A → x ≠ θ y := fun {x y} hx hy h => R.dis y hy (h ▸ hx)
  have inj : ∀ {x y}, θ x = θ y → x = y := fun {x y} h => by rw [← R.inv x, h, R.inv]
  have K1 : ∀ x ∈ A, ∀ y ∈ A, K x (θ y) = J x (θ y) ∧ K (θ x) y = J (θ x) y := fun x hx y hy =>
    ⟨off (neA hx hy), off (neA hy hx).symm⟩
  have K2 : ∀ x y, K (θ x) (θ y) - J (θ x) (θ y) = K x y - J x y := fun x y => by
    by_cases h : x = y
    · subst h; rw [dia, dia]; ring
    · rw [off h, off fun k => h (inj k)]; ring
  have co1 : ∀ x ∈ A, ∀ y ∈ A, |K x (θ y) + K (θ x) y| ≤ K x y + K (θ x) (θ y) := fun x hx y hy => by
    rw [(K1 x hx y hy).1, (K1 x hx y hy).2]
    by_cases h : x = y
    · subst h
      have a1 := (abs_le.1 (ab x x)).1
      have a2 := (abs_le.1 (ab (θ x) (θ x))).1
      have := (abs_add_le (J x (θ x)) (J (θ x) x)).trans (add_le_add (ab x (θ x)) (ab (θ x) x))
      rw [dia, dia]; linarith
    · have := F.cross x hx y hy h
      have := K2 x y
      have := off h
      linarith
  have co2 : ∀ x ∈ A, ∀ y ∈ A, |K x (θ y) - K (θ x) y| ≤ K x y - K (θ x) (θ y) := fun x hx y hy => by
    rw [(K1 x hx y hy).1, (K1 x hx y hy).2]
    have := F.mono x hx y hy
    have := K2 x y
    linarith
  have co3 : ∀ x ∈ A, ∀ p, p ∉ A → θ p ∉ A → |K (θ x) p| ≤ K x p ∧ |K p (θ x)| ≤ K p x := fun x hx p hp tp => by
    have n1 : x ≠ p := fun h => hp (h ▸ hx)
    have n2 : θ x ≠ p := fun h => tp (by rw [← h, R.inv]; exact hx)
    rw [off n1, off n2, off n1.symm, off n2.symm]
    exact F.side x hx p hp tp
  have co4 : ∀ p q, p ∉ A → θ p ∉ A → q ∉ A → θ q ∉ A → 0 ≤ K p q := fun p q h1 h2 h3 h4 => by
    by_cases h : p = q
    · subst h
      have := (abs_le.1 (ab p p)).1
      have := (abs_nonneg _).trans (ab p p)
      rw [dia]; linarith
    · rw [off h]; exact F.fixed p q h1 h2 h3 h4 h
  have hp : Pos (fo_p θ A K) := fo_p_pos R co1 co2 co3 co4
  have pe : ∀ φ, fo_p θ A K (fun y => qs θ A y φ) = pair K φ := fo_p_eq R K
  generalize fo_p θ A K = p at hp pe
  -- average over the sign changes
  set f : (ι → ℝ) → ℝ := fun φ => q (fun y => qs θ A y φ) * exp (pair J φ) with hf
  have fi : Integrable f (free ι ρ) := ev_int hρ J tq
  have av : ∀ ε, ∫ φ, f (flip θ A ε φ) ∂free ι ρ = ∫ φ, f φ ∂free ι ρ := fun ε => by
    have m := flip_preservingF R hρ ε
    have := integral_map m.measurable.aemeasurable (f := f) (by rw [m.map_eq]; exact fi.1)
    rw [m.map_eq] at this
    exact this.symm
  have fI : ∀ ε, Integrable (fun φ => f (flip θ A ε φ)) (free ι ρ) := fun ε =>
    (flip_preservingF R hρ ε).integrable_comp_of_integrable fi
  have nf : ∀ (ε : ι → Fin 2) (φ : ι → ℝ), nsq (flip θ A ε φ) = nsq φ := fun ε φ => by
    unfold nsq
    rw [← Equiv.sum_comp (permF R ε) fun y => φ y ^ 2]
    refine Finset.sum_congr rfl fun y _ => ?_
    change (sgn _ * φ _) ^ 2 = φ _ ^ 2
    rw [mul_pow, pow_two (sgn _), sgn_sq, one_mul]
    rfl
  have h1 : (Fintype.card (ι → Fin 2) : ℝ) * ∫ φ, f φ ∂free ι ρ = ∫ φ, ∑ ε : ι → Fin 2, f (flip θ A ε φ) ∂free ι ρ := by
    rw [integral_finsetSum _ fun ε _ => fI ε]
    simp only [av, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : 0 ≤ ∫ φ, ∑ ε : ι → Fin 2, f (flip θ A ε φ) ∂free ι ρ := integral_nonneg fun φ => by
    have e : ∀ ε, f (flip θ A ε φ) = q (fun y => sgn (ε y) * qs θ A y φ)
        * exp (p fun y => sgn (ε y) * qs θ A y φ) * exp (-(c * nsq φ)) := fun ε => by
      have := pe (flip θ A ε φ)
      simp only [qs_flip R] at this
      rw [hf]
      simp only [qs_flip R]
      rw [pK, nf, ← this, sub_eq_add_neg, exp_add, mul_assoc]
    simp only [e, ← Finset.sum_mul]
    exact mul_nonneg (hq.symm_exp_nonneg hp _) (exp_pos _).le
  rw [← h1] at h2
  exact nonneg_of_mul_nonneg_right h2 (by exact_mod_cast Fintype.card_pos)

/-- `φ_Fy + φ_y` and `φ_Fy - φ_y` are polynomials in the `qs` with non-negative coefficients. -/
lemma fo_one (y : ι) : (∃ q : (ι → ℝ) → ℝ, Pos q ∧ ∀ φ, q (fun y => qs θ A y φ) = φ (fo_F θ A y) + φ y) ∧
    ∃ q : (ι → ℝ) → ℝ, Pos q ∧ ∀ φ, q (fun y => qs θ A y φ) = φ (fo_F θ A y) - φ y := by
  by_cases t : θ y ∈ A
  · have hy : y ∉ A := fun h => R.dis y h t
    refine ⟨⟨fun X => X (θ y), .coord _, fun φ => ?_⟩, ⟨fun X => X y, .coord _, fun φ => ?_⟩⟩
    · simp [qs, fo_F, t, R.inv]
    · simp [qs, fo_F, t, hy]
  · have F1 : fo_F θ A y = y := by simp only [fo_F, t, ite_false]
    refine ⟨⟨fun X => 2 * fo_L θ A y X, ?_, fun φ => ?_⟩, ⟨fun _ => 0, .const le_rfl, fun φ => by rw [F1, sub_self]⟩⟩
    · by_cases hy : y ∈ A
      · exact fo_pos_congr (g := fun X => X y + X (θ y)) (fun X => by simp only [fo_L, hy, ite_true]; ring) ((Pos.coord y).add (.coord (θ y)))
      · exact fo_pos_congr (g := fun X => 2 * X y) (fun X => by simp only [fo_L, hy, t, ite_false]) ((Pos.const (by norm_num)).mul (.coord y))
    · have := fo_L_qs R y φ
      dsimp only
      rw [this, F1]; ring

lemma fo_prod_pos {κ : Type*} [DecidableEq κ] (I : Finset κ) (p : κ → ι) :
    (∃ q : (ι → ℝ) → ℝ, Pos q ∧ ∀ φ, q (fun y => qs θ A y φ) = ∏ i ∈ I, φ (fo_F θ A (p i)) + ∏ i ∈ I, φ (p i)) ∧
    ∃ q : (ι → ℝ) → ℝ, Pos q ∧ ∀ φ, q (fun y => qs θ A y φ) = ∏ i ∈ I, φ (fo_F θ A (p i)) - ∏ i ∈ I, φ (p i) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨⟨fun _ => 2, .const (by norm_num), fun φ => by simp; norm_num⟩, ⟨fun _ => 0, .const le_rfl, fun φ => by simp⟩⟩
  | insert i s hi ih =>
    obtain ⟨⟨P, hP, eP⟩, ⟨Q, hQ, eQ⟩⟩ := ih
    obtain ⟨⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩ := fo_one R (p i)
    refine ⟨⟨fun X => 1 / 2 * (u X * P X + v X * Q X), (Pos.const (by norm_num)).mul ((hu.mul hP).add (hv.mul hQ)), fun φ => ?_⟩,
      ⟨fun X => 1 / 2 * (u X * Q X + v X * P X), (Pos.const (by norm_num)).mul ((hu.mul hQ).add (hv.mul hP)), fun φ => ?_⟩⟩ <;>
    · simp only [eP, eQ, eu, ev, Finset.prod_insert hi]; ring

/-- **Folding for any number of sources**: `⟨∏ φ(p i)⟩ ≤ ⟨∏ φ(F (p i))⟩`. -/
theorem fo_prod {ρ : Measure ℝ} (hρ : Law ρ) {J : Matrix ι ι ℝ} (F : fo_Folds θ A J) {κ : Type*} (I : Finset κ) (p : κ → ι) :
    ev ρ J (fun φ => ∏ i ∈ I, φ (p i)) ≤ ev ρ J fun φ => ∏ i ∈ I, φ (fo_F θ A (p i)) := by
  classical
  obtain ⟨q, hq, e⟩ := (fo_prod_pos R I p).2
  have key := fo_pos R hρ F hq
  have T : ∀ p : κ → ι, Tm (nsq (ι := ι)) (fun φ => ∏ i ∈ I, φ (p i)) := fun p => Tm.prod I fun i => tm_coord (p i)
  have := ev_sum hρ J (Finset.univ : Finset (Fin 2))
    (f := ![fun φ => ∏ i ∈ I, φ (fo_F θ A (p i)), fun φ => -1 * ∏ i ∈ I, φ (p i)]) (fun i => by
      fin_cases i
      · exact T fun i => fo_F θ A (p i)
      · exact (Tm.const _).mul (T p))
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [show (fun φ => q fun y => qs θ A y φ) = fun φ : ι → ℝ => ∏ i ∈ I, φ (fo_F θ A (p i)) + -1 * ∏ i ∈ I, φ (p i) from
    funext fun φ => by rw [e]; ring, this, ev_mul] at key
  linarith

/-- **Folding for two sources**, both moved: `⟨φ_u φ_v⟩ ≤ ⟨φ_Fu φ_Fv⟩`, for all `u`, `v`. -/
theorem fo_two {ρ : Measure ℝ} (hρ : Law ρ) {J : Matrix ι ι ℝ} (F : fo_Folds θ A J) (u v : ι) :
    G ρ J u v ≤ G ρ J (fo_F θ A u) (fo_F θ A v) := by
  have := fo_prod R hρ F (Finset.univ : Finset (Fin 2)) ![u, v]
  simpa [G, Fin.prod_univ_two] using this

/-- **The response falls across the plane.** -/
theorem fo_resp {ρ : Measure ℝ} (hρ : Law ρ) {J : Matrix ι ι ℝ} (F : fo_Folds θ A J) {w : ι → ℝ} (w0 : ∀ y, 0 ≤ w y)
    (hw : ∀ y ∈ A, w (θ y) ≤ w y) {z : ι} (hz : z ∈ A) :
    ∑ y, w y * G ρ J (θ z) y ≤ ∑ y, w y * G ρ J z y := by
  let q : (ι → ℝ) → ℝ := fun X => ∑ y with (y ∈ A ∨ θ y ∉ A), if y ∈ A then
    (w y + w (θ y)) / 2 * (X (θ z) * X y) + (w y - w (θ y)) / 2 * (X (θ z) * X (θ y)) else w y * (X (θ z) * X y)
  have hq : Pos q := pos_sum _ fun y _ => by
    split_ifs with h
    · exact ((Pos.const (by have := w0 y; have := w0 (θ y); positivity)).mul ((Pos.coord _).mul (.coord _))).add
        ((Pos.const (by have := hw y h; linarith)).mul ((Pos.coord _).mul (.coord _)))
    · exact (Pos.const (w0 y)).mul ((Pos.coord _).mul (.coord _))
  have key := fo_pos R hρ F hq
  have T : ∀ x y : ι, Tm (nsq (ι := ι)) (fun φ => w y * (φ x * φ y)) := fun x y =>
    (Tm.const _).mul ((tm_coord x).mul (tm_coord y))
  have e : (fun φ => q fun y => qs θ A y φ) = fun φ => ∑ y, (w y * (φ z * φ y) + -1 * (w y * (φ (θ z) * φ y))) := by
    ext φ
    rw [fo_sum R]
    refine Finset.sum_congr rfl fun y hy => ?_
    replace hy := (Finset.mem_filter.1 hy).2
    have a : qs θ A (θ z) φ = φ z - φ (θ z) := by simp [qs, R.dis z hz, hz, R.inv]
    by_cases h : y ∈ A
    · simp only [h, ite_true, a]
      have b1 : qs θ A y φ = φ y + φ (θ y) := by simp [qs, h]
      have b2 : qs θ A (θ y) φ = φ y - φ (θ y) := by simp [qs, R.dis y h, h, R.inv]
      rw [b1, b2]; ring
    · simp only [h, ite_false, a]
      have b1 : qs θ A y φ = φ y := by simp [qs, h, hy.resolve_left h]
      rw [b1]; ring
  have l : ∀ y, ev ρ J (fun φ => w y * (φ z * φ y) + -1 * (w y * (φ (θ z) * φ y)))
      = w y * G ρ J z y - w y * G ρ J (θ z) y := fun y => by
    have := ev_sum hρ J (Finset.univ : Finset (Fin 2))
      (f := ![fun φ => w y * (φ z * φ y), fun φ => -1 * (w y * (φ (θ z) * φ y))])
      (fun i => by
        fin_cases i
        · exact T z y
        · exact (Tm.const _).mul (T (θ z) y))
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this, ev_mul, ev_mul, ev_mul, G, G]
    ring
  rw [e, ev_sum hρ J _ fun y => Tm.add nsq_nonneg (T z y) ((Tm.const _).mul (T (θ z) y))] at key
  simp only [l, Finset.sum_sub_distrib] at key
  linarith

end

/-- Griffiths' first inequality for site terms of any sign: the case without a reflection. -/
theorem fo_nn {ρ : Measure ℝ} (hρ : Law ρ) {J : Matrix ι ι ℝ} (h : ∀ x y, x ≠ y → 0 ≤ J x y) (x y : ι) : 0 ≤ G ρ J x y := by
  have R : ReflF (id : ι → ι) ∅ := ⟨fun _ => rfl, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ _ => rfl⟩
  have F : fo_Folds (id : ι → ι) ∅ J := ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _), fun p q _ _ _ _ n => h p q n⟩
  simpa [G, qs] using fo_pos R hρ F ((Pos.coord x).mul (.coord y))

end Rg
