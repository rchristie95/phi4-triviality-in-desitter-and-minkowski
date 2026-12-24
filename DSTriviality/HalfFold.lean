module

public import DSTriviality.Wick4
public import DSTriviality.CritPoint

/-!
# Reflections of a box with free boundary

`box_fold`: the response `∑_{y ∈ V} w(y) ⟨φ_z φ_y⟩_V` in a finite set `V` with free boundary is not smaller at `z` than at its mirror image, if the part of `V`
beyond the plane is mapped into `V`, and `w` is not larger at the mirror image.  The plane need not be a plane of symmetry of `V`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (Law gV near refl_refl near_refl nn_refl nn_cross G)

variable {ρ : Measure ℝ} {J : ℝ≥0} {V : Finset Z4} {i : Fin 4} {k : ℤ}

open Classical in
/-- The couplings inside `V`. -/
noncomputable def kin (J : ℝ≥0) (V : Finset Z4) (x y : Z4) : ℝ := if x ∈ V ∧ y ∈ V then fl J x y else 0

lemma kin_symm (x y : Z4) : kin J V x y = kin J V y x := by unfold kin; rw [fl_symm]; exact if_congr and_comm rfl rfl

lemma kin_nonneg (x y : Z4) : 0 ≤ kin J V x y := by unfold kin; split_ifs; exacts [fl_nonneg _ _, le_rfl]

lemma kin_folds (hV : ∀ x, near i k x → Spin.refl i k x ∈ V → x ∈ V) {W : Finset Z4} (hW : ∀ x, x ∈ W → Spin.refl i k x ∈ W) :
    Spin.Folds (fun x : W => ⟨Spin.refl i k x, hW x x.2⟩) (univ.filter fun x : W => near i k x.1) (fun x y : W => kin J V x y) := by
  have cr : ∀ {x y : Z4}, near i k x → near i k y → x ≠ y → kin J V x (Spin.refl i k y) = 0 := fun {x y} hx hy h => by
    unfold kin fl
    rw [ite_eq_right (c := Spin.nn x (Spin.refl i k y)) fun n => h (nn_cross hx hy n)]; simp
  have mo : ∀ {x y : Z4}, near i k x → near i k y → kin J V (Spin.refl i k x) (Spin.refl i k y) ≤ kin J V x y := fun {x y} hx hy => by
    have n : Spin.nn (Spin.refl i k x) (Spin.refl i k y) ↔ Spin.nn x y := ⟨fun h => by simpa only [refl_refl] using nn_refl i k _ _ h, nn_refl i k x y⟩
    by_cases h : Spin.refl i k x ∈ V ∧ Spin.refl i k y ∈ V
    · unfold kin fl
      rw [ite_eq_left h, ite_eq_left (show x ∈ V ∧ y ∈ V from ⟨hV x hx h.1, hV y hy h.2⟩)]
      by_cases m : Spin.nn x y
      · rw [ite_eq_left m, ite_eq_left (n.2 m)]
      · rw [ite_eq_right m, ite_eq_right (mt n.1 m)]
    · have : kin J V (Spin.refl i k x) (Spin.refl i k y) = 0 := by unfold kin; rw [ite_eq_right h]
      rw [this]; exact kin_nonneg _ _
  refine ⟨fun x hx y hy h => ?_, fun x hx y hy => ?_⟩ <;> replace hx := (mem_filter.1 hx).2 <;> replace hy := (mem_filter.1 hy).2
  · have h' : x.1 ≠ y.1 := fun e => h (Subtype.ext e)
    rw [cr hx hy h', kin_symm (Spin.refl i k x.1), cr hy hx h'.symm, add_zero, abs_zero]
    exact add_nonneg (kin_nonneg _ _) (kin_nonneg _ _)
  · have e : kin J V x (Spin.refl i k y) = kin J V (Spin.refl i k x) y := by
      by_cases h : x.1 = y.1
      · rw [h, kin_symm]
      · rw [cr hx hy h, kin_symm (Spin.refl i k x.1), cr hy hx (Ne.symm h)]
    rw [e, sub_self, abs_zero]
    exact sub_nonneg.2 (mo hx hy)

/-- Sites without couplings do not matter. -/
lemma kin_G (hρ : Law ρ) {W : Finset Z4} (h : V ⊆ W) {x y : Z4} (hx : x ∈ V) (hy : y ∈ V) :
    G ρ (fun a b : W => kin J V a b) ⟨x, h hx⟩ ⟨y, h hy⟩ = gV ρ (fl J) V x y := by
  let e : V ↪ W := ⟨fun a => ⟨a, h a.2⟩, fun a b q => Subtype.ext (by simpa using q)⟩
  have im : ∀ a : W, a ∈ univ.map e ↔ a.1 ∈ V := fun a => by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨b, _, rfl⟩; exact b.2
    · intro q; exact ⟨⟨a.1, q⟩, mem_univ _, rfl⟩
  have ex : (fun a b : W => kin J V a b) = Spin.ext0 e fun a b : W => fl J a b := by
    ext a b
    unfold kin Spin.ext0
    simp only [im]
  rw [ex]
  refine (Spin.G_ext0 hρ e (fun a b : W => fl J a b) ⟨x, hx⟩ ⟨y, hy⟩).trans ?_
  unfold gV; rw [dite_eq_left ⟨hx, hy⟩]; rfl

/-- **The response falls across a plane.** -/
theorem box_fold (hρ : Law ρ) (hk : Odd k) (hV : ∀ x, near i k x → Spin.refl i k x ∈ V → x ∈ V) {w : Z4 → ℝ} (w0 : ∀ y, 0 ≤ w y)
    (hw : ∀ y, near i k y → Spin.refl i k y ∈ V → w (Spin.refl i k y) ≤ w y) {z : Z4} (nz : near i k z) (hz : Spin.refl i k z ∈ V) :
    ∑ y ∈ V, w y * gV ρ (fl J) V (Spin.refl i k z) y ≤ ∑ y ∈ V, w y * gV ρ (fl J) V z y := by
  classical
  set W := V ∪ V.image (Spin.refl i k) with hWd
  have hW : ∀ y, y ∈ W → Spin.refl i k y ∈ W := fun y hy => by
    rcases mem_union.1 hy with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 h
      rw [refl_refl]; exact mem_union_left _ hu
  have VW : V ⊆ W := subset_union_left
  have R : Spin.Refl (fun x : W => (⟨Spin.refl i k x, hW x x.2⟩ : W)) (univ.filter fun x : W => near i k x.1) :=
    ⟨fun x => Subtype.ext (refl_refl i k x), fun x => by simp only [mem_filter, mem_univ, true_and]; exact near_refl hk x.1⟩
  have zV := hV z nz hz
  have key := Spin.fold_le R hρ (kin_folds (J := J) hV hW) (w := fun y : W => if y.1 ∈ V then w y else 0) (fun y => by split_ifs; exacts [w0 _, le_rfl])
    (fun y hy => by
      have hy := (mem_filter.1 hy).2
      dsimp only
      by_cases h : Spin.refl i k y.1 ∈ V
      · rw [ite_eq_left h, ite_eq_left (hV _ hy h)]; exact hw _ hy h
      · rw [ite_eq_right h]; split_ifs; exacts [w0 _, le_rfl]) (z := ⟨z, VW zV⟩) (mem_filter.2 ⟨mem_univ _, nz⟩)
  have s : ∀ u (hu : u ∈ V), ∑ y : W, (if y.1 ∈ V then w y else 0) * G ρ (fun a b : W => kin J V a b) ⟨u, VW hu⟩ y = ∑ y ∈ V, w y * gV ρ (fl J) V u y := fun u hu => by
    have : ∀ y : W, (if y.1 ∈ V then w y else 0) * G ρ (fun a b : W => kin J V a b) ⟨u, VW hu⟩ y = if y.1 ∈ V then w y * gV ρ (fl J) V u y else 0 := fun y => by
      split_ifs with h
      · rw [← kin_G hρ VW hu h]
      · rw [zero_mul]
    rw [sum_congr rfl fun y _ => this y, sum_coe_sort W fun y => if y ∈ V then w y * gV ρ (fl J) V u y else 0, sum_ite_mem, inter_eq_right.2 VW]
  rw [← s _ hz, ← s _ zV]
  exact key

end DSTriviality.Flat
