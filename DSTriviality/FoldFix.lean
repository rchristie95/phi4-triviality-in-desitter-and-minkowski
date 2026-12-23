import DSTriviality.Folding
import DSTriviality.SphereFold
import DSTriviality.Griffiths4

/-!
# Reflections with fixed points

The inequality of Messager and Miracle-Solé for a reflection `θ` that may fix sites: planes through sites, and diagonal planes.  `Folding.lean` treats
planes without sites.  `refl_finite` is the inequality in a finite symmetric set, `refl_le` in infinite volume.
-/

open MeasureTheory Filter Topology Real

set_option linter.unusedSectionVars false

namespace DSTriviality.Spin

open PhiFour
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A reflection `θ` that maps `A` to a disjoint set and fixes the other sites. -/
structure ReflF (θ : ι → ι) (A : Finset ι) : Prop where
  inv : ∀ x, θ (θ x) = x
  dis : ∀ x ∈ A, θ x ∉ A
  fix : ∀ x, x ∉ A → θ x ∉ A → θ x = x

section
variable {θ : ι → ι} {A : Finset ι} (R : ReflF θ A)

/-- `φ_y + φ_θy` at `y ∈ A`, the difference at the mirror image, and `φ_y` at a fixed site. -/
def qs (θ : ι → ι) (A : Finset ι) (y : ι) (φ : ι → ℝ) : ℝ := if y ∈ A then φ y + φ (θ y) else if θ y ∈ A then φ (θ y) - φ y else φ y

/-- `φ_x + φ_θx` in terms of the `qs`. -/
def sm (θ : ι → ι) (A : Finset ι) (x : ι) (X : ι → ℝ) : ℝ := if x ∈ A then X x else if θ x ∈ A then X (θ x) else 2 * X x

/-- `φ_x - φ_θx` in terms of the `qs`. -/
def df (θ : ι → ι) (A : Finset ι) (x : ι) (X : ι → ℝ) : ℝ := if x ∈ A then X (θ x) else if θ x ∈ A then -1 * X x else 0

lemma pos_sm (x : ι) : Pos (sm θ A x) := by
  unfold sm
  split_ifs
  · exact Pos.coord _
  · exact Pos.coord _
  · exact (Pos.const (by norm_num)).mul (.coord _)

include R

lemma sm_qs (x : ι) (φ : ι → ℝ) : sm θ A x (fun y => qs θ A y φ) = φ x + φ (θ x) := by
  unfold sm qs
  by_cases h : x ∈ A
  · simp [h]
  · by_cases k : θ x ∈ A
    · simp [h, k, R.inv]; ring
    · simp [h, k, R.fix x h k]; ring

lemma df_qs (x : ι) (φ : ι → ℝ) : df θ A x (fun y => qs θ A y φ) = φ x - φ (θ x) := by
  unfold df qs
  by_cases h : x ∈ A
  · simp [h, R.dis x h, R.inv]
  · by_cases k : θ x ∈ A
    · simp [h, k]
    · simp [h, k, R.fix x h k]

lemma rep_thetaF (y : ι) : rep θ A (θ y) = rep θ A y := by
  unfold rep
  by_cases h : y ∈ A
  · simp [h, R.dis y h, R.inv]
  · by_cases k : θ y ∈ A
    · simp [h, k]
    · simp [h, R.fix y h k]

lemma qs_flip (ε : ι → Fin 2) (φ : ι → ℝ) (y : ι) : qs θ A y (flip θ A ε φ) = sgn (ε y) * qs θ A y φ := by
  have r := rep_thetaF R y
  have i := R.inv y
  have s : ε y ≠ ε (θ y) → sgn (ε (θ y)) = -sgn (ε y) := by
    generalize ε y = a; generalize ε (θ y) = b
    fin_cases a <;> fin_cases b <;> simp [sgn]
  unfold qs flip
  rw [r, i]
  by_cases h : y ∈ A
  · have hr : rep θ A y = y := by simp [rep, h]
    rw [ite_eq_left h, ite_eq_left h, hr]
    by_cases k : ε y = ε (θ y)
    · rw [ite_eq_left k, ite_eq_left k.symm]; ring
    · rw [ite_eq_right k, ite_eq_right (Ne.symm k)]; ring
  · have hr : rep θ A y = θ y := by simp [rep, h]
    rw [ite_eq_right h, ite_eq_right h, hr]
    by_cases g : θ y ∈ A
    · rw [ite_eq_left g, ite_eq_left g]
      by_cases k : ε y = ε (θ y)
      · rw [ite_eq_left k, ite_eq_left k.symm, ← k]; ring
      · rw [ite_eq_right k, ite_eq_right (Ne.symm k), s k]; ring
    · rw [ite_eq_right g, ite_eq_right g, R.fix y h g]; simp

/-- The permutation behind `flip`. -/
def permF (ε : ι → Fin 2) : Equiv.Perm ι :=
  Function.Involutive.toPerm (fun y => if ε y = ε (θ y) then y else θ y) fun y => by
    by_cases k : ε y = ε (θ y)
    · simp [k]
    · have k' : ¬ ε (θ y) = ε y := fun h => k h.symm
      simp [k, k', R.inv]

lemma flip_preservingF {ρ : Measure ℝ} (hρ : Law ρ) (ε : ι → Fin 2) : MeasurePreserving (flip θ A ε) (free ι ρ) (free ι ρ) := by
  have := hρ.fin
  have m1 : MeasurePreserving (fun (φ : ι → ℝ) y => φ (permF R ε y)) (free ι ρ) (free ι ρ) :=
    (measurePreserving_piCongrLeft (fun _ : ι => ρ) (permF R ε)).symm
  have m2 : MeasurePreserving (fun (φ : ι → ℝ) y => sgn (ε (rep θ A y)) * φ y) (free ι ρ) (free ι ρ) := by
    refine measurePreserving_pi (fun _ => ρ) (fun _ => ρ) (f := fun y t => sgn (ε (rep θ A y)) * t) fun y => ?_
    generalize ε (rep θ A y) = b
    fin_cases b
    · simp only [sgn, Fin.zero_eta, Matrix.cons_val_zero, one_mul]; exact MeasurePreserving.id ρ
    · simpa [sgn] using hρ.even
  exact m2.comp m1

lemma tm_qs (y : ι) : Tm (nsq (ι := ι)) (qs θ A y) := by
  have hN := nsq_nonneg (ι := ι)
  unfold qs
  split_ifs
  · exact Tm.add hN (tm_coord _) (tm_coord _)
  · simpa [sub_eq_add_neg] using Tm.add hN (tm_coord (θ y)) ((Tm.const (-1)).mul (tm_coord y))
  · exact tm_coord _

/-- Couplings that are non-negative, invariant under `θ`, and zero across the plane. -/
structure SymJ (θ : ι → ι) (A : Finset ι) (J : Matrix ι ι ℝ) : Prop where
  pos : ∀ x y, 0 ≤ J x y
  inv : ∀ x y, J (θ x) (θ y) = J x y
  cross : ∀ x ∈ A, ∀ y ∈ A, J x (θ y) = 0 ∧ J (θ x) y = 0

/-- **Folding with fixed sites.** -/
theorem fold_posF {ρ : Measure ℝ} (hρ : Law ρ) {J : Matrix ι ι ℝ} (F : SymJ θ A J) {q : (ι → ℝ) → ℝ} (hq : Pos q) :
    0 ≤ ev ρ J fun φ => q fun y => qs θ A y φ := by
  refine div_nonneg ?_ (Z_pos hρ J).le
  have tq := Tm.eval nsq_nonneg (tm_qs R) hq
  set p : (ι → ℝ) → ℝ := fun X => 1 / 8 * ∑ x, ∑ y, J x y * (sm θ A x X * sm θ A y X + df θ A x X * df θ A y X) with hpdef
  have hp : Pos p := by
    refine (Pos.const (by norm_num)).mul (pos_sum _ fun x _ => pos_sum _ fun y _ => ?_)
    have s := (pos_sm (θ := θ) (A := A) x).mul (pos_sm (θ := θ) (A := A) y)
    have j := Pos.const (κ := ι) (F.pos x y)
    have z : J x y = 0 → Pos fun X : ι → ℝ => J x y * (sm θ A x X * sm θ A y X + df θ A x X * df θ A y X) := fun e => by
      simp only [e, zero_mul]; exact Pos.const le_rfl
    have w : (Pos fun X : ι → ℝ => df θ A x X * df θ A y X) → Pos fun X : ι → ℝ => J x y * (sm θ A x X * sm θ A y X + df θ A x X * df θ A y X) :=
      fun h => j.mul (s.add h)
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact w (by simp only [df, hx, hy, ite_true]; exact (Pos.coord _).mul (.coord _))
    · by_cases ky : θ y ∈ A
      · exact z (by have := (F.cross x hx (θ y) ky).1; rwa [R.inv] at this)
      · exact w (by simp only [df, hy, ky, ite_false, mul_zero]; exact Pos.const le_rfl)
    · by_cases kx : θ x ∈ A
      · exact z (by have := (F.cross (θ x) kx y hy).2; rwa [R.inv] at this)
      · exact w (by simp only [df, hx, kx, ite_false, zero_mul]; exact Pos.const le_rfl)
    · by_cases kx : θ x ∈ A
      · by_cases ky : θ y ∈ A
        · refine w ?_
          have e : (fun X : ι → ℝ => df θ A x X * df θ A y X) = fun X => X x * X y := by
            ext X; simp only [df, hx, hy, kx, ky, ite_true, ite_false]; ring
          rw [e]; exact (Pos.coord _).mul (.coord _)
        · exact w (by simp only [df, hy, ky, ite_false, mul_zero]; exact Pos.const le_rfl)
      · exact w (by simp only [df, hx, kx, ite_false, zero_mul]; exact Pos.const le_rfl)
  have pe : ∀ φ, p (fun y => qs θ A y φ) = pair J φ := fun φ => by
    let e : Equiv.Perm ι := Function.Involutive.toPerm θ R.inv
    have h1 : ∑ x, ∑ y, J x y * (φ (θ x) * φ (θ y)) = ∑ x, ∑ y, J x y * (φ x * φ y) := by
      rw [← Equiv.sum_comp e fun x => ∑ y, J x y * (φ x * φ y)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp e fun y => J (e x) y * (φ (e x) * φ y)]
      exact Finset.sum_congr rfl fun y _ => by
        change _ = J (θ x) (θ y) * (φ (θ x) * φ (θ y)); rw [F.inv]
    have h2 : ∑ x, ∑ y, J x y * ((φ x + φ (θ x)) * (φ y + φ (θ y)) + (φ x - φ (θ x)) * (φ y - φ (θ y)))
        = 2 * ∑ x, ∑ y, J x y * (φ x * φ y) + 2 * ∑ x, ∑ y, J x y * (φ (θ x) * φ (θ y)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    simp only [hpdef, sm_qs R, df_qs R]
    rw [h2, h1]
    unfold pair
    have : ∑ x, ∑ y, J x y * φ x * φ y = ∑ x, ∑ y, J x y * (φ x * φ y) := by simp only [mul_assoc]
    rw [this]; ring
  clear_value p
  set f : (ι → ℝ) → ℝ := fun φ => q (fun y => qs θ A y φ) * exp (pair J φ) with hf
  have fi : Integrable f (free ι ρ) := ev_int hρ J tq
  have av : ∀ ε, ∫ φ, f (flip θ A ε φ) ∂free ι ρ = ∫ φ, f φ ∂free ι ρ := fun ε => by
    have m := flip_preservingF R hρ ε
    have := integral_map m.measurable.aemeasurable (f := f) (by rw [m.map_eq]; exact fi.1)
    rw [m.map_eq] at this
    exact this.symm
  have fI : ∀ ε, Integrable (fun φ => f (flip θ A ε φ)) (free ι ρ) := fun ε => (flip_preservingF R hρ ε).integrable_comp_of_integrable fi
  have h1 : (Fintype.card (ι → Fin 2) : ℝ) * ∫ φ, f φ ∂free ι ρ = ∫ φ, ∑ ε : ι → Fin 2, f (flip θ A ε φ) ∂free ι ρ := by
    rw [integral_finsetSum _ fun ε _ => fI ε]
    simp only [av, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : 0 ≤ ∫ φ, ∑ ε : ι → Fin 2, f (flip θ A ε φ) ∂free ι ρ := integral_nonneg fun φ => by
    have e : ∀ ε, f (flip θ A ε φ) = q (fun y => sgn (ε y) * qs θ A y φ) * exp (p fun y => sgn (ε y) * qs θ A y φ) := fun ε => by
      have := pe (flip θ A ε φ)
      simp only [qs_flip R] at this
      rw [hf]
      simp only [qs_flip R]
      rw [← this]
    simp only [e]
    exact hq.symm_exp_nonneg hp _
  rw [← h1] at h2
  exact nonneg_of_mul_nonneg_right h2 (by exact_mod_cast Fintype.card_pos)

/-- **The inequality of Messager and Miracle-Solé** in a finite symmetric set. -/
theorem refl_finite {ρ : Measure ℝ} (hρ : Law ρ) {J : Matrix ι ι ℝ} (F : SymJ θ A J) {z x : ι} (hz : z ∈ A) (hx : x ∈ A ∨ θ x = x) :
    G ρ J (θ z) x ≤ G ρ J z x := by
  have fx : θ x = x → x ∉ A := fun e h => R.dis x h (by rwa [e])
  let q : (ι → ℝ) → ℝ := fun X => X (θ z) * if x ∈ A then 1 / 2 * (X x + X (θ x)) else X x
  have hq : Pos q := by
    refine (Pos.coord _).mul ?_
    by_cases h : x ∈ A
    · simp only [h, ite_true]; exact (Pos.const (by norm_num)).mul ((Pos.coord _).add (.coord _))
    · simp only [h, ite_false]; exact Pos.coord _
  have key := fold_posF R hρ F hq
  have e : (fun φ : ι → ℝ => q fun y => qs θ A y φ) = fun φ => φ z * φ x + -1 * (φ (θ z) * φ x) := by
    ext φ
    simp only [q]
    have a : qs θ A (θ z) φ = φ z - φ (θ z) := by simp [qs, R.dis z hz, hz, R.inv]
    rw [a]
    rcases hx with h | h
    · simp only [h, ite_true, qs, R.dis x h, ite_false, R.inv]; ring
    · have := fx h
      simp only [this, ite_false, qs, h]; ring
  have T : ∀ x y : ι, Tm (nsq (ι := ι)) (fun φ => φ x * φ y) := fun x y => (tm_coord x).mul (tm_coord y)
  have := ev_sum hρ J (Finset.univ : Finset (Fin 2)) (f := ![fun φ => φ z * φ x, fun φ => -1 * (φ (θ z) * φ x)]) (fun i => by
    fin_cases i
    · exact T z x
    · exact (Tm.const _).mul (T (θ z) x))
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [e, this, ev_mul] at key
  unfold G
  linarith

end

/-- **The inequality of Messager and Miracle-Solé** in infinite volume, for a reflection `θ` of the lattice and the side `N` of its plane. -/
theorem refl_le {d : ℕ} {ρ : Measure ℝ} (hρ : Law ρ) {K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (h0 : ∀ x y, 0 ≤ K x y) {θ : (Fin d → ℤ) → (Fin d → ℤ)}
    {N : (Fin d → ℤ) → Prop} (inv : ∀ x, θ (θ x) = x) (dis : ∀ x, N x → ¬ N (θ x)) (fix : ∀ x, ¬ N x → ¬ N (θ x) → θ x = x)
    (Ki : ∀ x y, K (θ x) (θ y) = K x y) (cr : ∀ x y, N x → N y → K x (θ y) = 0 ∧ K (θ x) y = 0) {z x : Fin d → ℤ} (hz : N z) (hx : N x ∨ θ x = x) :
    gInf ρ K (θ z) x ≤ gInf ρ K z x := by
  classical
  refine iSup_le fun V => ?_
  set U := insert z (insert x V) with hU
  set W := U ∪ U.image θ with hWd
  have hW : ∀ y, y ∈ W → θ y ∈ W := fun y hy => by
    rcases Finset.mem_union.1 hy with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
      rw [inv]; exact Finset.mem_union_left _ hu
  have zW : z ∈ W := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have xW : x ∈ W := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have VW : V ⊆ W := fun y hy => Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))
  have R : ReflF (fun y : W => (⟨θ y, hW y y.2⟩ : W)) (Finset.univ.filter fun y : W => N y.1) :=
    ⟨fun y => Subtype.ext (inv y), fun y hy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact dis y hy, fun y h1 h2 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact Subtype.ext (fix y h1 h2)⟩
  have F : SymJ (fun y : W => (⟨θ y, hW y y.2⟩ : W)) (Finset.univ.filter fun y : W => N y.1) (fun a b : W => K a b) :=
    ⟨fun _ _ => h0 _ _, fun _ _ => Ki _ _, fun a ha b hb => cr a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2⟩
  have k := refl_finite R hρ F (z := ⟨z, zW⟩) (x := ⟨x, xW⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩)
    (hx.imp (fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) fun h => Subtype.ext h)
  refine le_trans (ENNReal.ofReal_le_ofReal ((gV_mono hρ h0 VW _ _).trans ?_)) (le_iSup (fun V => ENNReal.ofReal (gV ρ K V z x)) W)
  unfold gV
  rw [dite_eq_left ⟨hW z zW, xW⟩, dite_eq_left ⟨zW, xW⟩]
  exact k

end DSTriviality.Spin
