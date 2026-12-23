import DSTriviality.Spin

/-!
# Folding along a reflection

The lemma of `sphere_paper.tex` that the response does not increase away from the coordinate planes (Messager and
Miracle-Solé, with an offset that decreases outwards), on a finite set `ι` with a reflection `θ` that exchanges the half
`A` with its complement.  The single-site law is any even law, so `φ⁴` and Ising spins are both covered.

`fold_pos`: all moments of `ψ⁺_y = φ_y + φ_θy` and `ψ⁻_y = φ_y - φ_θy`, `y ∈ A`, are non-negative.
`fold_le`: `∑_y w(y) ⟨φ_θz φ_y⟩ ≤ ∑_y w(y) ⟨φ_z φ_y⟩` for `z ∈ A`, if `w(θy) ≤ w(y)` for `y ∈ A`.
-/

open MeasureTheory Filter Topology Real

set_option linter.unusedSectionVars false

namespace DSTriviality.Spin

open PhiFour

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A reflection `θ` that exchanges `A` and its complement. -/
structure Refl (θ : ι → ι) (A : Finset ι) : Prop where
  inv : ∀ x, θ (θ x) = x
  side : ∀ x, θ x ∈ A ↔ x ∉ A

/-- Couplings that are at least as strong inside `A` as in the mirror image, by more than the asymmetry of the couplings
across the plane.  The diagonal entries are the site term; their size and sign do not matter. -/
structure Folds (θ : ι → ι) (A : Finset ι) (J : Matrix ι ι ℝ) : Prop where
  cross : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → |J x (θ y) + J (θ x) y| ≤ J x y + J (θ x) (θ y)
  mono : ∀ x ∈ A, ∀ y ∈ A, |J x (θ y) - J (θ x) y| ≤ J x y - J (θ x) (θ y)

section
variable {θ : ι → ι} {A : Finset ι} (R : Refl θ A)

/-- `ψ⁺_y` at `y ∈ A`, and `ψ⁻_y` at the mirror image of `y`. -/
def psi (θ : ι → ι) (A : Finset ι) (y : ι) (φ : ι → ℝ) : ℝ := if y ∈ A then φ y + φ (θ y) else φ (θ y) - φ y

/-- The representative in `A`. -/
def rep (θ : ι → ι) (A : Finset ι) (y : ι) : ι := if y ∈ A then y else θ y

/-- The transformation that multiplies `ψ_y` by the sign `ε y`. -/
def flip (θ : ι → ι) (A : Finset ι) (ε : ι → Fin 2) (φ : ι → ℝ) (y : ι) : ℝ :=
  sgn (ε (rep θ A y)) * φ (if ε y = ε (θ y) then y else θ y)

/-- A quadratic form in the `ψ`. -/
noncomputable def quad (θ : ι → ι) (A : Finset ι) (a b c d : ι → ι → ℝ) (X : ι → ℝ) : ℝ := 1 / 8 * ∑ x ∈ A, ∑ y ∈ A,
  (a x y * (X x * X y) + b x y * (X (θ x) * X (θ y)) + c x y * (X x * X (θ y)) + d x y * (X (θ x) * X y))

omit [Fintype ι] in
lemma pos_sum {α κ : Type*} (t : Finset α) {f : α → (κ → ℝ) → ℝ} (h : ∀ a ∈ t, Pos (f a)) :
    Pos fun X => ∑ a ∈ t, f a X := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Pos.const (κ := κ) le_rfl
  | insert a t k ih =>
    simpa only [Finset.sum_insert k] using (h a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma pos_quad (θ : ι → ι) {A : Finset ι} {a b c d : ι → ι → ℝ} (ha : ∀ x ∈ A, ∀ y ∈ A, 0 ≤ a x y)
    (hb : ∀ x ∈ A, ∀ y ∈ A, 0 ≤ b x y) (hc : ∀ x ∈ A, ∀ y ∈ A, 0 ≤ c x y) (hd : ∀ x ∈ A, ∀ y ∈ A, 0 ≤ d x y) :
    Pos (quad θ A a b c d) :=
  (Pos.const (by norm_num)).mul <| pos_sum _ fun x hx => pos_sum _ fun y hy =>
    ((((Pos.const (ha x hx y hy)).mul ((Pos.coord _).mul (.coord _))).add
      ((Pos.const (hb x hx y hy)).mul ((Pos.coord _).mul (.coord _)))).add
      ((Pos.const (hc x hx y hy)).mul ((Pos.coord _).mul (.coord _)))).add
      ((Pos.const (hd x hx y hy)).mul ((Pos.coord _).mul (.coord _)))

include R

lemma rep_theta (y : ι) : rep θ A (θ y) = rep θ A y := by
  unfold rep
  by_cases h : y ∈ A
  · have : θ y ∉ A := fun k => (R.side y).1 k h
    simp [h, this, R.inv]
  · simp [h, (R.side y).2 h]

lemma psi_flip (ε : ι → Fin 2) (φ : ι → ℝ) (y : ι) : psi θ A y (flip θ A ε φ) = sgn (ε y) * psi θ A y φ := by
  have r := rep_theta R y
  have i := R.inv y
  have s : ε y ≠ ε (θ y) → sgn (ε (θ y)) = -sgn (ε y) := by
    generalize ε y = a; generalize ε (θ y) = b
    fin_cases a <;> fin_cases b <;> simp [sgn]
  unfold psi flip
  rw [r, i]
  by_cases h : y ∈ A
  · have hr : rep θ A y = y := by simp [rep, h]
    rw [ite_eq_left h, ite_eq_left h, hr]
    by_cases k : ε y = ε (θ y)
    · rw [ite_eq_left k, ite_eq_left k.symm]; ring
    · rw [ite_eq_right k, ite_eq_right (Ne.symm k)]; ring
  · have hr : rep θ A y = θ y := by simp [rep, h]
    rw [ite_eq_right h, ite_eq_right h, hr]
    by_cases k : ε y = ε (θ y)
    · rw [ite_eq_left k, ite_eq_left k.symm, ← k]; ring
    · rw [ite_eq_right k, ite_eq_right (Ne.symm k), s k]; ring

/-- The permutation behind `flip`. -/
def perm (ε : ι → Fin 2) : Equiv.Perm ι :=
  Function.Involutive.toPerm (fun y => if ε y = ε (θ y) then y else θ y) fun y => by
    by_cases k : ε y = ε (θ y)
    · simp [k]
    · have k' : ¬ ε (θ y) = ε y := fun h => k h.symm
      simp [k, k', R.inv]

lemma nsq_flip (ε : ι → Fin 2) (φ : ι → ℝ) : nsq (flip θ A ε φ) = nsq φ := by
  unfold nsq
  rw [← Equiv.sum_comp (perm R ε) fun y => φ y ^ 2]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (sgn _ * φ _) ^ 2 = φ _ ^ 2
  rw [mul_pow, pow_two (sgn _), sgn_sq, one_mul]
  rfl

lemma flip_preserving {ρ : Measure ℝ} (hρ : Law ρ) (ε : ι → Fin 2) :
    MeasurePreserving (flip θ A ε) (free ι ρ) (free ι ρ) := by
  have := hρ.fin
  have m1 : MeasurePreserving (fun (φ : ι → ℝ) y => φ (perm R ε y)) (free ι ρ) (free ι ρ) := by
    have := measurePreserving_piCongrLeft (fun _ : ι => ρ) (perm R ε)
    have h := this.symm
    exact h
  have m2 : MeasurePreserving (fun (φ : ι → ℝ) y => sgn (ε (rep θ A y)) * φ y) (free ι ρ) (free ι ρ) := by
    refine measurePreserving_pi (fun _ => ρ) (fun _ => ρ) (f := fun y t => sgn (ε (rep θ A y)) * t) fun y => ?_
    generalize ε (rep θ A y) = b
    fin_cases b
    · simp only [sgn, Fin.zero_eta, Matrix.cons_val_zero, one_mul]; exact MeasurePreserving.id ρ
    · simpa [sgn] using hρ.even
  exact m2.comp m1

/-- Sums over `ι` as sums over `A`. -/
lemma sum_fold (g : ι → ℝ) : ∑ y, g y = ∑ y ∈ A, (g y + g (θ y)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_add_sum_compl A g]
  congr 1
  refine (Finset.sum_bij' (fun y _ => θ y) (fun y _ => θ y) ?_ ?_ ?_ ?_ ?_).symm
  · intro y h; rw [Finset.mem_compl]; exact fun k => (R.side y).1 k h
  · intro y h; exact (R.side y).2 (Finset.mem_compl.1 h)
  · intro y _; exact R.inv y
  · intro y _; exact R.inv y
  · intro y _; rfl

lemma phi_psi {y : ι} (h : y ∈ A) (φ : ι → ℝ) :
    φ y = (psi θ A y φ + psi θ A (θ y) φ) / 2 ∧ φ (θ y) = (psi θ A y φ - psi θ A (θ y) φ) / 2 := by
  have : θ y ∉ A := fun k => (R.side y).1 k h
  simp only [psi, h, this, ite_true, ite_false, R.inv]
  constructor <;> ring

/-- The interaction in the variables `ψ`. -/
lemma pair_psi (K : Matrix ι ι ℝ) (φ : ι → ℝ) : pair K φ = 1 / 8 * ∑ x ∈ A, ∑ y ∈ A,
    ((K x y + K (θ x) (θ y) + (K x (θ y) + K (θ x) y)) * (psi θ A x φ * psi θ A y φ)
    + (K x y + K (θ x) (θ y) - (K x (θ y) + K (θ x) y)) * (psi θ A (θ x) φ * psi θ A (θ y) φ)
    + (K x y - K (θ x) (θ y) - (K x (θ y) - K (θ x) y)) * (psi θ A x φ * psi θ A (θ y) φ)
    + (K x y - K (θ x) (θ y) + (K x (θ y) - K (θ x) y)) * (psi θ A (θ x) φ * psi θ A y φ)) := by
  unfold pair
  rw [sum_fold R, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [sum_fold R fun y => K x y * φ x * φ y, sum_fold R fun y => K (θ x) y * φ (θ x) * φ y,
    ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨a, b⟩ := phi_psi R hx φ
  obtain ⟨c, d⟩ := phi_psi R hy φ
  rw [b, d, a, c]
  ring

lemma tm_psi (y : ι) : Tm (nsq (ι := ι)) (psi θ A y) := by
  have hN := nsq_nonneg (ι := ι)
  unfold psi
  split_ifs
  · exact Tm.add hN (tm_coord _) (tm_coord _)
  · simpa [sub_eq_add_neg] using Tm.add hN (tm_coord (θ y)) ((Tm.const (-1)).mul (tm_coord y))

/-- **Folding**: polynomials in the `ψ` with non-negative coefficients have non-negative expectation. -/
theorem fold_pos {ρ : Measure ℝ} (hρ : Law ρ) {J : Matrix ι ι ℝ} (F : Folds θ A J) {q : (ι → ℝ) → ℝ} (hq : Pos q) :
    0 ≤ ev ρ J fun φ => q fun y => psi θ A y φ := by
  refine div_nonneg ?_ (Z_pos hρ J).le
  have tq := Tm.eval nsq_nonneg (tm_psi R) hq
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
  have neA : ∀ {x y}, x ∈ A → y ∈ A → x ≠ θ y := fun {x y} hx hy h => (R.side y).1 (h ▸ hx) hy
  have inj : ∀ {x y}, θ x = θ y → x = y := fun {x y} h => by rw [← R.inv x, h, R.inv]
  have K1 : ∀ x ∈ A, ∀ y ∈ A, K x (θ y) = J x (θ y) ∧ K (θ x) y = J (θ x) y := fun x hx y hy => by
    simp [hK, neA hx hy, (neA hy hx).symm]
  have K2 : ∀ x y, K (θ x) (θ y) - J (θ x) (θ y) = K x y - J x y := fun x y => by
    by_cases h : x = y
    · simp [hK, h]
    · have h' : θ x ≠ θ y := fun k => h (inj k)
      simp [hK, h, h']
  have co1 : ∀ x ∈ A, ∀ y ∈ A, |K x (θ y) + K (θ x) y| ≤ K x y + K (θ x) (θ y) := fun x hx y hy => by
    rw [(K1 x hx y hy).1, (K1 x hx y hy).2]
    by_cases h : x = y
    · subst h
      have e1 : K x x = J x x + 2 * c := by simp [hK]
      have e2 : K (θ x) (θ x) = J (θ x) (θ x) + 2 * c := by simp [hK]
      have a1 := (abs_le.1 (ab x x)).1
      have a2 := (abs_le.1 (ab (θ x) (θ x))).1
      have := (abs_add_le (J x (θ x)) (J (θ x) x)).trans (add_le_add (ab x (θ x)) (ab (θ x) x))
      linarith
    · have := F.cross x hx y hy h
      have e1 : K x y = J x y := by simp [hK, h]
      have := K2 x y
      linarith
  have co2 : ∀ x ∈ A, ∀ y ∈ A, |K x (θ y) - K (θ x) y| ≤ K x y - K (θ x) (θ y) := fun x hx y hy => by
    rw [(K1 x hx y hy).1, (K1 x hx y hy).2]
    have := F.mono x hx y hy
    have := K2 x y
    linarith
  -- the interaction as a function of `ψ`
  set p := quad θ A (fun x y => K x y + K (θ x) (θ y) + (K x (θ y) + K (θ x) y))
    (fun x y => K x y + K (θ x) (θ y) - (K x (θ y) + K (θ x) y))
    (fun x y => K x y - K (θ x) (θ y) - (K x (θ y) - K (θ x) y))
    (fun x y => K x y - K (θ x) (θ y) + (K x (θ y) - K (θ x) y)) with hpdef
  have hp : Pos p := pos_quad θ
    (fun x hx y hy => by linarith [(abs_le.1 (co1 x hx y hy)).1])
    (fun x hx y hy => by linarith [(abs_le.1 (co1 x hx y hy)).2])
    (fun x hx y hy => by linarith [(abs_le.1 (co2 x hx y hy)).2])
    (fun x hx y hy => by linarith [(abs_le.1 (co2 x hx y hy)).1])
  have pe : ∀ φ, p (fun y => psi θ A y φ) = pair K φ := fun φ => (pair_psi R K φ).symm
  clear_value p
  -- average over the sign changes
  set f : (ι → ℝ) → ℝ := fun φ => q (fun y => psi θ A y φ) * exp (pair J φ) with hf
  have fi : Integrable f (free ι ρ) := ev_int hρ J tq
  have av : ∀ ε, ∫ φ, f (flip θ A ε φ) ∂free ι ρ = ∫ φ, f φ ∂free ι ρ := fun ε => by
    have m := flip_preserving R hρ ε
    have := integral_map m.measurable.aemeasurable (f := f) (by rw [m.map_eq]; exact fi.1)
    rw [m.map_eq] at this
    exact this.symm
  have fI : ∀ ε, Integrable (fun φ => f (flip θ A ε φ)) (free ι ρ) := fun ε =>
    (flip_preserving R hρ ε).integrable_comp_of_integrable fi
  have h1 : (Fintype.card (ι → Fin 2) : ℝ) * ∫ φ, f φ ∂free ι ρ
      = ∫ φ, ∑ ε : ι → Fin 2, f (flip θ A ε φ) ∂free ι ρ := by
    rw [integral_finsetSum _ fun ε _ => fI ε]
    simp only [av, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : 0 ≤ ∫ φ, ∑ ε : ι → Fin 2, f (flip θ A ε φ) ∂free ι ρ := integral_nonneg fun φ => by
    have e : ∀ ε, f (flip θ A ε φ) = q (fun y => sgn (ε y) * psi θ A y φ)
        * exp (p fun y => sgn (ε y) * psi θ A y φ) * exp (-(c * nsq φ)) := fun ε => by
      have := pe (flip θ A ε φ)
      simp only [psi_flip R] at this
      rw [hf]
      simp only [psi_flip R]
      rw [pK, nsq_flip R, ← this, sub_eq_add_neg, exp_add, mul_assoc]
    simp only [e, ← Finset.sum_mul]
    exact mul_nonneg (hq.symm_exp_nonneg hp _) (exp_pos _).le
  rw [← h1] at h2
  exact nonneg_of_mul_nonneg_right h2 (by exact_mod_cast Fintype.card_pos)

/-- **The response falls across the plane.** -/
theorem fold_le {ρ : Measure ℝ} (hρ : Law ρ) {J : Matrix ι ι ℝ} (F : Folds θ A J) {w : ι → ℝ} (w0 : ∀ y, 0 ≤ w y)
    (hw : ∀ y ∈ A, w (θ y) ≤ w y) {z : ι} (hz : z ∈ A) :
    ∑ y, w y * G ρ J (θ z) y ≤ ∑ y, w y * G ρ J z y := by
  let q : (ι → ℝ) → ℝ := fun X => 1 / 2 * ∑ y ∈ A,
    ((w y + w (θ y)) * (X (θ z) * X y) + (w y - w (θ y)) * (X (θ z) * X (θ y)))
  have hq : Pos q := (Pos.const (by norm_num)).mul <| pos_sum _ fun y hy =>
    ((Pos.const (add_nonneg (w0 _) (w0 _))).mul ((Pos.coord _).mul (.coord _))).add
      ((Pos.const (sub_nonneg.2 (hw y hy))).mul ((Pos.coord _).mul (.coord _)))
  have key := fold_pos R hρ F hq
  have T : ∀ x y : ι, Tm (nsq (ι := ι)) (fun φ => w y * (φ x * φ y)) := fun x y =>
    (Tm.const _).mul ((tm_coord x).mul (tm_coord y))
  have e : (fun φ => q fun y => psi θ A y φ)
      = fun φ => ∑ y, (w y * (φ z * φ y) + -1 * (w y * (φ (θ z) * φ y))) := by
    ext φ
    simp only [q]
    rw [sum_fold R, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨a, b⟩ := phi_psi R hz φ
    obtain ⟨c, d⟩ := phi_psi R hy φ
    rw [b, d, a, c]
    ring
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

end DSTriviality.Spin
