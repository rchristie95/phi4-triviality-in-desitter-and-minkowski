import DSTriviality.SlideBound
import DSTriviality.ReflPos

/-!
# The two-point function of a lattice model is reflection positive

`fld_of`: for every even single-site law and every coupling `J` with `∑_x ⟨φ_0 φ_x⟩ < ∞` the two-point function satisfies the conditions `Fld`.  Hence the
sliding-scale infrared bound holds (`slide_of`).
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current Hankel
open Spin (Law gInf Mirror)

variable {ρ : Measure ℝ} {J : ℝ≥0}

/-- Symmetries of the lattice are symmetries of the two-point function. -/
lemma gInf_sym (hρ : Law ρ) (σ : Z4 ≃ Z4) (h : ∀ x y, Spin.nn (σ x) (σ y) ↔ Spin.nn x y) (x y : Z4) : gInf ρ (fl J) (σ x) (σ y) = gInf ρ (fl J) x y := by
  refine Spin.gInf_equiv hρ σ (fun x y => ?_) x y
  unfold fl
  by_cases k : Spin.nn x y
  · rw [ite_eq_left k, ite_eq_left ((h x y).2 k)]
  · rw [ite_eq_right k, ite_eq_right (mt (h x y).1 k)]

lemma nn_add (a x y : Z4) : Spin.nn (x + a) (y + a) ↔ Spin.nn x y := by
  unfold Spin.nn; simp only [Pi.add_apply, add_sub_add_right_eq_sub, add_left_inj]

/-- Translation invariance. -/
lemma gInf_trans (hρ : Law ρ) (x y : Z4) : gInf ρ (fl J) x y = SS ρ J (x - y) := by
  have := gInf_sym (J := J) hρ (Equiv.addRight (-y)) (fun a b => nn_add _ a b) x y
  simp only [Equiv.coe_addRight, add_neg_cancel, ← sub_eq_add_neg] at this
  exact this.symm

lemma SS_perm (hρ : Law ρ) (σ : Equiv.Perm (Fin 4)) (x : Z4) : SS ρ J (fun i => x (σ i)) = SS ρ J x := by
  refine gInf_sym (J := J) hρ (Equiv.arrowCongr σ (Equiv.refl ℤ)).symm (fun a b => ?_) x 0
  change Spin.nn (fun i => a (σ i)) (fun i => b (σ i)) ↔ _
  constructor
  · rintro ⟨j, h1, h2⟩
    exact ⟨σ j, h1, fun l hl => by have := h2 (σ.symm l) (fun k => hl (by rw [← k, σ.apply_symm_apply])); simpa using this⟩
  · rintro ⟨j, h1, h2⟩
    exact ⟨σ.symm j, by simpa using h1, fun l hl => h2 _ fun k => hl (by rw [← k, σ.symm_apply_apply])⟩

lemma SS_dg (hρ : Law ρ) (x : Z4) : SS ρ J (dg 0 1 0 x) = SS ρ J x := by
  have hij : (0 : Fin 4) ≠ 1 := by decide
  have z : dg 0 1 0 (0 : Z4) = 0 := by ext l; unfold dg; split_ifs <;> simp
  have := gInf_sym (J := J) hρ ⟨dg 0 1 0, dg 0 1 0, dg_dg hij 0, dg_dg hij 0⟩ (fun a b => ⟨fun k => by
    have := dg_nn hij 0 (dg 0 1 0 a) (dg 0 1 0 b) k; rwa [dg_dg hij, dg_dg hij] at this, dg_nn hij 0 a b⟩) x 0
  change gInf ρ (fl J) (dg 0 1 0 x) (dg 0 1 0 0) = _ at this
  rwa [z] at this

/-- The planes orthogonal to the first axis, through sites (`ε = 0`) or between them (`ε = 1`). -/
lemma mir_ax (ε : ℕ) : Mirror (fl J) (Spin.refl (0 : Fin 4) ε) fun x => (ε : ℤ) < 2 * x 0 where
  inv := Spin.refl_refl 0 _
  dis x h := by rw [Spin.refl_same]; omega
  fix x h k := by
    rw [Spin.refl_same] at k
    ext l
    by_cases hl : l = 0
    · subst hl; rw [Spin.refl_same]; omega
    · rw [Spin.refl_other hl]
  nonneg := fl_nonneg
  symm := fl_symm
  Ki := fl_inv (Spin.nn_refl 0 _) (Spin.refl_refl 0 _)
  cross x y hx hy ne := by
    refine ite_eq_right ?_
    rintro ⟨m, h1, h2⟩
    by_cases hm : m = 0
    · subst hm
      rw [Spin.refl_same] at h1
      refine ne (funext fun l => ?_)
      by_cases hl : l = 0
      · subst hl; omega
      · have := h2 l hl; rwa [Spin.refl_other hl] at this
    · have := h2 0 (Ne.symm hm)
      rw [Spin.refl_same] at this; omega

/-- The diagonal plane. -/
lemma mir_dg : Mirror (fl J) (dg 0 1 0) fun x => (0 : ℤ) < x 0 + x 1 where
  inv := dg_dg (by decide) 0
  dis x h := by rw [dg_i (by decide), dg_j (by decide)]; omega
  fix x h k := by
    rw [dg_i (by decide), dg_j (by decide)] at k
    ext l
    by_cases h0 : l = 0
    · subst h0; rw [dg_i (by decide)]; omega
    · by_cases h1 : l = 1
      · subst h1; rw [dg_j (by decide)]; omega
      · rw [dg_o 0 h0 h1]
  nonneg := fl_nonneg
  symm := fl_symm
  Ki := fl_inv (dg_nn (by decide) 0) (dg_dg (by decide) 0)
  cross x y hx hy _ := by
    refine ite_eq_right fun h => ?_
    have := nn_sum (i := 0) (j := 1) (by decide) h
    rw [dg_i (by decide), dg_j (by decide)] at this; omega

lemma SS_top (hs : ∑' x, SS ρ J x ≠ ∞) (x : Z4) : SS ρ J x ≠ ∞ := ne_top_of_le_ne_top hs (ENNReal.le_tsum x)

/-- Reflection positivity for the planes orthogonal to the first axis. -/
lemma rp_ax (hρ : Law ρ) (fin : ∀ x y, gInf ρ (fl J) x y ≠ ∞) {ι : Type} [Fintype ι] (e : ι → ℕ) (y : ι → Fin 3 → ℤ) (c : ι → ℝ) {ε : ℕ} (_ : ε ≤ 1) :
    0 ≤ ∑ a, ∑ b, c a * c b * (SS ρ J (Fin.cons ((e a + e b + ε : ℕ) : ℤ) (y a - y b))).toReal := by
  have k := Spin.rp_inf hρ (mir_ax (J := J) ε) fin (fun a => (Fin.cons (e a + ε : ℤ) (y a) : Fin 4 → ℤ)) (fun a => ?_) c
  · refine k.trans_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
    rw [gInf_trans hρ]
    congr 3
    ext l
    refine Fin.cases ?_ (fun l => ?_) l
    · rw [Pi.sub_apply, Spin.refl_same]; simp only [Fin.cons_zero]; push_cast; ring
    · rw [Pi.sub_apply, Spin.refl_other (Fin.succ_ne_zero l)]; simp
  · simp only [Fin.cons_zero]
    by_cases h : (ε : ℤ) < 2 * (e a + ε)
    · exact Or.inl h
    · refine Or.inr ?_
      ext l
      refine Fin.cases ?_ (fun l => ?_) l
      · rw [Spin.refl_same]; simp only [Fin.cons_zero]; omega
      · rw [Spin.refl_other (Fin.succ_ne_zero l)]

/-- **The two-point function is reflection positive.** -/
theorem fld_of (hρ : Law ρ) (hs : ∑' x, SS ρ J x ≠ ∞) : Fld fun x => (SS ρ J x).toReal := by
  have sm : Summable fun x => (SS ρ J x).toReal := ENNReal.summable_toReal hs
  have fin : ∀ x y, gInf ρ (fl J) x y ≠ ∞ := fun x y => by rw [gInf_trans hρ]; exact SS_top hs _
  refine ⟨fun x => ENNReal.toReal_nonneg, sm, fun σ x => by rw [SS_perm hρ], ⟨fun _ _ => ENNReal.toReal_nonneg, ?_, fun n y => ?_, fun ι _ e y c ε hε => ?_⟩,
    ⟨fun _ _ => ENNReal.toReal_nonneg, ?_, fun n y => ?_, fun ι _ e y c ε hε => ?_⟩⟩
  · exact sm.comp_injective (i := fun x : ℤ × (Fin 3 → ℤ) => (Fin.cons x.1 x.2 : Fin 4 → ℤ)) (Fin.consEquiv fun _ : Fin 4 => ℤ).injective
  · have : (Fin.cons (-n) y : Fin 4 → ℤ) = Spin.refl 0 0 (Fin.cons n y : Fin 4 → ℤ) := by
      ext l
      refine Fin.cases ?_ (fun l => ?_) l
      · simp
      · rw [Spin.refl_other (Fin.succ_ne_zero l)]; simp
    rw [this, S_flip hρ]
  · exact rp_ax hρ fin e y c hε
  · refine sm.comp_injective (i := fun x : ℤ × (Fin 3 → ℤ) => dpt x.1 x.2) fun x y e => ?_
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    have e3 := congrFun e 3
    simp only [dpt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3
    refine Prod.ext (by omega) (funext fun j => ?_)
    fin_cases j
    · change x.2 0 = y.2 0; omega
    · exact e2
    · exact e3
  · have : dpt (-n) y = dg 0 1 0 (dpt n y) := by
      ext l
      fin_cases l
      · change -n + y 0 = 0 - (n - y 0); ring
      · change -n - y 0 = 0 - (n + y 0); ring
      · rfl
      · rfl
    rw [this, SS_dg hρ]
  · have k := Spin.rp_inf hρ (mir_dg (J := J)) fin (fun a => ![e a + ε + y a 0, e a - y a 0, y a 1, y a 2]) (fun a => ?_) c
    · refine k.trans_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
      rw [gInf_trans hρ]
      congr 3
      ext l
      fin_cases l
      · change (e a + ε + y a 0 : ℤ) - (0 - (e b - y b 0)) = ((e a + e b + ε : ℕ) : ℤ) + (y a 0 - y b 0); push_cast; ring
      · change (e a - y a 0 : ℤ) - (0 - (e b + ε + y b 0)) = ((e a + e b + ε : ℕ) : ℤ) - (y a 0 - y b 0); push_cast; ring
      · rfl
      · rfl
    · change (0 : ℤ) < e a + ε + y a 0 + (e a - y a 0) ∨ _
      by_cases h : (0 : ℤ) < e a + ε + y a 0 + (e a - y a 0)
      · exact Or.inl h
      · refine Or.inr ?_
        ext l
        fin_cases l
        · change 0 - (e a - y a 0 : ℤ) = e a + ε + y a 0; omega
        · change 0 - (e a + ε + y a 0 : ℤ) = e a - y a 0; omega
        · rfl
        · rfl

/-- **(C4) below the critical point.** -/
theorem slide_of (hρ : Law ρ) (hs : ∑' x, SS ρ J x ≠ ∞) : Slide (fun x => (SS ρ J x).toReal) cSl := (fld_of hρ hs).slide

end DSTriviality.Flat
