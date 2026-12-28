import FixedCoupling.RgFoA

/-!
# Folding along coordinate planes in finite sets of `ℤ^d`

Nearest-neighbour coupling `j`, site term `½ f(x) φ_x²` with `f` of any sign.  The planes are `x_i = k/2`, `k` any integer: planes through sites and planes
midway between two layers.  `e = 1`: fold onto `x_i ≤ k/2`; `e = -1`: onto `x_i ≥ k/2`.  The finite set `V` need not be symmetric: it is enough that
it contains the mirror images of its sites on the far side, as every cube around the origin does.
-/

open MeasureTheory Filter Topology Real
open DSTriviality.Spin DSTriviality.PhiFour

set_option linter.unusedSectionVars false

namespace Rg

variable {d : ℕ}

/-- The strict near side of the plane `x_i = k/2`. -/
def fo_near (i : Fin d) (k e : ℤ) (x : Fin d → ℤ) : Prop := e * (2 * x i) < e * k

instance (i : Fin d) (k e : ℤ) (x : Fin d → ℤ) : Decidable (fo_near i k e x) := by unfold fo_near; infer_instance

/-- The folding map. -/
def fo_fold (i : Fin d) (k e : ℤ) (x : Fin d → ℤ) : Fin d → ℤ := if fo_near i k e x then x else refl i k x

open Classical in
/-- Coupling `j` between neighbours, site term `f`. -/
noncomputable def fo_K (j : ℝ) (f : (Fin d → ℤ) → ℝ) (x y : Fin d → ℤ) : ℝ := (if nn x y then j else 0) + if x = y then f x else 0

lemma fo_K_cpl (j : ℝ) (g f : (Fin d → ℤ) → ℝ) : fo_K j f = cpl j 0 g f := by
  ext x y; unfold fo_K cpl; rw [zero_mul, add_zero, mul_one]

lemma fo_K_nn {j : ℝ} (hj : 0 ≤ j) {f : (Fin d → ℤ) → ℝ} {x y : Fin d → ℤ} (h : x ≠ y) : 0 ≤ fo_K j f x y := by
  unfold fo_K; rw [ite_eq_right h, add_zero]; split_ifs; exacts [hj, le_rfl]

lemma fo_K_off {j : ℝ} {f : (Fin d → ℤ) → ℝ} {x y : Fin d → ℤ} (h : x ≠ y) : fo_K j f x y = fo_K j 0 x y := by
  unfold fo_K; rw [ite_eq_right h, ite_eq_right h]

lemma fo_K_symm (j : ℝ) (f : (Fin d → ℤ) → ℝ) (x y : Fin d → ℤ) : fo_K j f x y = fo_K j f y x := by
  unfold fo_K
  rw [nn_symm (x := x)]
  congr 1
  by_cases h : x = y
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma fo_plane {i : Fin d} {k : ℤ} {x : Fin d → ℤ} (h : 2 * x i = k) : refl i k x = x := by
  ext l
  by_cases e : l = i
  · subst e; rw [refl_same]; omega
  · rw [refl_other e]

lemma fo_side {i : Fin d} {k e : ℤ} (he : e = 1 ∨ e = -1) (x : Fin d → ℤ) :
    (fo_near i k e x → ¬ fo_near i k e (refl i k x)) ∧ (¬ fo_near i k e x → ¬ fo_near i k e (refl i k x) → 2 * x i = k) := by
  unfold fo_near; rw [refl_same]
  rcases he with rfl | rfl <;> omega

/-- Only a site and its own image are neighbours across the plane. -/
lemma fo_cross {i : Fin d} {k e : ℤ} (he : e = 1 ∨ e = -1) {x y : Fin d → ℤ} (hx : fo_near i k e x) (hy : fo_near i k e y)
    (h : nn x (refl i k y)) : x = y := by
  obtain ⟨j, h, r⟩ := h
  unfold fo_near at hx hy
  have ji : j = i := by
    by_contra q
    have := r i (Ne.symm q)
    rw [refl_same] at this
    rcases he with rfl | rfl <;> omega
  subst ji
  rw [refl_same] at h
  ext l
  by_cases q : l = j
  · subst q; rcases he with rfl | rfl <;> omega
  · rw [r l q, refl_other q]

lemma fo_nn_refl (i : Fin d) (k : ℤ) (x y : Fin d → ℤ) : nn (refl i k x) (refl i k y) ↔ nn x y :=
  ⟨fun h => by simpa only [refl_refl] using nn_refl i k _ _ h, nn_refl i k x y⟩

section
variable (i : Fin d) (k e : ℤ) (V : Finset (Fin d → ℤ))

/-- The reflection inside `V`; sites whose image is not in `V` stay where they are. -/
def fo_th (x : V) : V := if h : refl i k x ∈ V then ⟨refl i k x, h⟩ else x

/-- The near side, without the sites whose image is not in `V`. -/
def fo_A : Finset V := Finset.univ.filter fun x : V => fo_near i k e x.1 ∧ refl i k x.1 ∈ V

variable {i k e V}

lemma fo_mem {x : V} : x ∈ fo_A i k e V ↔ fo_near i k e x.1 ∧ refl i k x.1 ∈ V := by simp [fo_A]

lemma fo_th_in {x : V} (h : refl i k x.1 ∈ V) : (fo_th i k V x).1 = refl i k x.1 := by unfold fo_th; rw [dite_eq_left h]
lemma fo_th_out {x : V} (h : refl i k x.1 ∉ V) : fo_th i k V x = x := by unfold fo_th; rw [dite_eq_right h]

lemma fo_reflF (he : e = 1 ∨ e = -1) : ReflF (fo_th i k V) (fo_A i k e V) := by
  refine ⟨fun x => ?_, fun x hx => ?_, fun x h1 h2 => ?_⟩
  · by_cases h : refl i k x.1 ∈ V
    · have a := fo_th_in h
      have b : refl i k (fo_th i k V x).1 ∈ V := by rw [a, refl_refl]; exact x.2
      exact Subtype.ext (by rw [fo_th_in b, a, refl_refl])
    · rw [fo_th_out h, fo_th_out h]
  · have h := fo_mem.1 hx
    rw [fo_mem, fo_th_in h.2]
    exact fun q => (fo_side he x.1).1 h.1 q.1
  · by_cases h : refl i k x.1 ∈ V
    · rw [fo_mem] at h1
      rw [fo_mem, fo_th_in h, refl_refl] at h2
      refine Subtype.ext ?_
      rw [fo_th_in h]
      exact fo_plane ((fo_side he x.1).2 (fun q => h1 ⟨q, h⟩) fun q => h2 ⟨q, x.2⟩)
    · exact fo_th_out h

variable (hV : ∀ x ∈ V, ¬ fo_near i k e x → refl i k x ∈ V)
include hV

lemma fo_lat {j : ℝ} (hj : 0 ≤ j) (he : e = 1 ∨ e = -1) {f : (Fin d → ℤ) → ℝ} (hf : ∀ x, fo_near i k e x → f (refl i k x) ≤ f x) :
    fo_Folds (fo_th i k V) (fo_A i k e V) (fun x y : V => fo_K j f x y) := by
  have ne : ∀ {x y : Fin d → ℤ}, fo_near i k e x → fo_near i k e y → x ≠ refl i k y := fun {x y} hx hy h => by
    subst h; exact (fo_side he y).1 hy hx
  have cr : ∀ {x y : Fin d → ℤ}, fo_near i k e x → fo_near i k e y → x ≠ y → fo_K j f x (refl i k y) = 0 := fun {x y} hx hy h => by
    unfold fo_K; rw [ite_eq_right fun n => h (fo_cross he hx hy n), ite_eq_right (ne hx hy), add_zero]
  have inj : ∀ {x y : Fin d → ℤ}, refl i k x = refl i k y → x = y := fun {x y} h => by rw [← refl_refl i k x, h, refl_refl]
  have inv : ∀ {x y : Fin d → ℤ}, x ≠ y → fo_K j f (refl i k x) (refl i k y) = fo_K j f x y := fun {x y} h => by
    unfold fo_K; rw [ite_eq_right h, ite_eq_right fun q => h (inj q)]
    by_cases n : nn x y
    · rw [ite_eq_left n, ite_eq_left ((fo_nn_refl i k x y).2 n)]
    · rw [ite_eq_right n, ite_eq_right fun q => n ((fo_nn_refl i k x y).1 q)]
  have sd : ∀ x ∈ fo_A i k e V, ∀ p, p ∉ fo_A i k e V → fo_th i k V p ∉ fo_A i k e V → |fo_K j f (fo_th i k V x) p| ≤ fo_K j f x p := by
    intro x hx p hp tp
    have hx' := fo_mem.1 hx
    rw [fo_th_in hx'.2]
    have xp : x.1 ≠ p.1 := fun h => hp (by rwa [Subtype.ext h] at hx)
    by_cases h : refl i k p.1 ∈ V
    · rw [fo_mem] at hp
      rw [fo_mem, fo_th_in h, refl_refl] at tp
      have pl := fo_plane ((fo_side he p.1).2 (fun q => hp ⟨q, h⟩) fun q => tp ⟨q, p.2⟩)
      have := inv xp
      rw [pl] at this
      rw [this, abs_of_nonneg (fo_K_nn hj xp)]
    · have pn : fo_near i k e p.1 := by by_contra q; exact h (hV _ p.2 q)
      rw [fo_K_symm, cr pn hx'.1 xp.symm, abs_zero]
      exact fo_K_nn hj xp
  refine ⟨fun x hx y hy h => ?_, fun x hx y hy => ?_, fun x hx p hp tp => ⟨sd x hx p hp tp, ?_⟩, fun p q _ _ _ _ h => fo_K_nn hj fun g => h (Subtype.ext g)⟩
  · have hx := fo_mem.1 hx
    have hy := fo_mem.1 hy
    have h' : x.1 ≠ y.1 := fun g => h (Subtype.ext g)
    rw [fo_th_in hx.2, fo_th_in hy.2, cr hx.1 hy.1 h', fo_K_symm j f (refl i k x.1), cr hy.1 hx.1 h'.symm, add_zero, abs_zero]
    exact add_nonneg (fo_K_nn hj h') (fo_K_nn hj fun g => h' (inj g))
  · have hx := fo_mem.1 hx
    have hy := fo_mem.1 hy
    rw [fo_th_in hx.2, fo_th_in hy.2]
    by_cases h : x.1 = y.1
    · rw [h, fo_K_symm j f (refl i k y.1) y.1, sub_self, abs_zero]
      have := hf _ hy.1
      unfold fo_K
      rw [ite_eq_right nn_ne, ite_eq_right nn_ne, ite_eq_left rfl, ite_eq_left rfl]
      linarith
    · rw [cr hx.1 hy.1 h, fo_K_symm j f (refl i k x.1), cr hy.1 hx.1 (Ne.symm h), inv h, sub_self, sub_self, abs_zero]
  · rw [fo_K_symm, fo_K_symm j f p]; exact sd x hx p hp tp

omit hV in
lemma fo_gV_nn {ρ : Measure ℝ} (hρ : Law ρ) {j : ℝ} (hj : 0 ≤ j) (f : (Fin d → ℤ) → ℝ) (V : Finset (Fin d → ℤ)) (x y : Fin d → ℤ) :
    0 ≤ gV ρ (fo_K j f) V x y := by
  unfold gV
  split_ifs
  · exact fo_nn hρ (fun a b h => fo_K_nn hj fun g => h (Subtype.ext g)) _ _
  · exact le_rfl

lemma fo_fold_mem {x : Fin d → ℤ} (h : x ∈ V) : fo_fold i k e x ∈ V := by
  unfold fo_fold; split_ifs with g; exacts [h, hV x h g]

lemma fo_F_fold (he : e = 1 ∨ e = -1) (x : V) : fo_F (fo_th i k V) (fo_A i k e V) x = ⟨fo_fold i k e x.1, fo_fold_mem hV x.2⟩ := by
  refine Subtype.ext ?_
  unfold fo_F fo_fold
  by_cases h : fo_near i k e x.1
  · have : fo_th i k V x ∉ fo_A i k e V := fun q => by
      by_cases g : refl i k x.1 ∈ V
      · have := (fo_mem.1 q).1; rw [fo_th_in g] at this; exact (fo_side he x.1).1 h this
      · rw [fo_th_out g] at q; exact g (fo_mem.1 q).2
    rw [ite_eq_right this]; simp only [h, ite_true]
  · have g := hV x x.2 h
    simp only [h, ite_false]
    by_cases q : fo_th i k V x ∈ fo_A i k e V
    · rw [ite_eq_left q, fo_th_in g]
    · rw [ite_eq_right q]
      rw [fo_mem, fo_th_in g, refl_refl] at q
      exact (fo_plane ((fo_side he x.1).2 h fun n => q ⟨n, x.2⟩)).symm

/-- **Folding for two sources on the lattice**, for all `u`, `v`. -/
theorem fo_gV_two {ρ : Measure ℝ} (hρ : Law ρ) {j : ℝ} (hj : 0 ≤ j) (he : e = 1 ∨ e = -1) {f : (Fin d → ℤ) → ℝ}
    (hf : ∀ x, fo_near i k e x → f (refl i k x) ≤ f x) (u v : Fin d → ℤ) :
    gV ρ (fo_K j f) V u v ≤ gV ρ (fo_K j f) V (fo_fold i k e u) (fo_fold i k e v) := by
  by_cases h : u ∈ V ∧ v ∈ V
  · have := fo_two (fo_reflF he) hρ (fo_lat hV hj he hf) ⟨u, h.1⟩ ⟨v, h.2⟩
    rw [fo_F_fold hV he, fo_F_fold hV he] at this
    unfold gV
    rwa [dite_eq_left h, dite_eq_left ⟨fo_fold_mem hV h.1, fo_fold_mem hV h.2⟩]
  · conv_lhs => rw [gV, dite_eq_right h]
    exact fo_gV_nn hρ hj f V _ _

/-- **The response falls across the plane**, for weights that fall. -/
theorem fo_gV_resp {ρ : Measure ℝ} (hρ : Law ρ) {j : ℝ} (hj : 0 ≤ j) (he : e = 1 ∨ e = -1) {f w : (Fin d → ℤ) → ℝ}
    (hf : ∀ x, fo_near i k e x → f (refl i k x) ≤ f x) (w0 : ∀ x, 0 ≤ w x) (hw : ∀ x, fo_near i k e x → w (refl i k x) ≤ w x) (z : Fin d → ℤ) :
    ∑ y ∈ V, w y * gV ρ (fo_K j f) V z y ≤ ∑ y ∈ V, w y * gV ρ (fo_K j f) V (fo_fold i k e z) y := by
  by_cases hz : z ∈ V
  · by_cases n : fo_near i k e z
    · unfold fo_fold; rw [ite_eq_left n]
    have g := hV z hz n
    by_cases n' : fo_near i k e (refl i k z)
    · have ff : fo_fold i k e z = refl i k z := by unfold fo_fold; rw [ite_eq_right n]
      have E : ∀ x (hx : x ∈ V), ∑ y ∈ V, w y * gV ρ (fo_K j f) V x y = ∑ y : V, w y * G (ι := V) ρ (fun a b => fo_K j f a b) ⟨x, hx⟩ y := fun x hx => by
        rw [← Finset.sum_coe_sort V fun y => w y * gV ρ (fo_K j f) V x y]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [gV, dite_eq_left ⟨hx, y.2⟩]
      have m : (⟨refl i k z, g⟩ : V) ∈ fo_A i k e V := fo_mem.2 ⟨n', by rw [refl_refl]; exact hz⟩
      have := fo_resp (fo_reflF he) hρ (fo_lat hV hj he hf) (w := fun y : V => w y) (fun y => w0 _) (fun y hy => by
        rw [fo_th_in (fo_mem.1 hy).2]; exact hw _ (fo_mem.1 hy).1) m
      have t : fo_th i k V ⟨refl i k z, g⟩ = ⟨z, hz⟩ := Subtype.ext (by rw [fo_th_in (by rw [refl_refl]; exact hz), refl_refl])
      rw [t] at this
      rw [ff, E z hz, E _ g]; exact this
    · unfold fo_fold; rw [ite_eq_right n, fo_plane ((fo_side he z).2 n n')]
  · refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (w0 y)
    conv_lhs => rw [gV, dite_eq_right fun h => hz h.1]
    exact fo_gV_nn hρ hj f V _ _

end

end Rg
