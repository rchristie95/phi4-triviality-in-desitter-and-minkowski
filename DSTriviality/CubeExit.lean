module

public import DSTriviality.LatSL
public import DSTriviality.FldGibbs

/-!
# Exit kernels of cubes in `ℤ⁴`

`E r z` is the exit kernel of the cube `{|v| < r}` from its centre, `ph r` its mass.  It lives on `|z| = r` and has the symmetries of the cube.  `step_up`: one step of the Simon-Lieb inequality
in any finite set, with the exit kernel of the full cube.  `one_le_ph`: the mass is at least one at the critical coupling.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Exit

open Current Flat
open Spin (Law gV gInf)
open GS (nphi nphi_law)

variable {l mu : ℝ} {J : ℝ≥0}

/-- The open cube `{|v| < r}`. -/
def bl (r : ℕ) : Finset Z4 := (zb r).filter fun v => nrm v < r

lemma mem_bl {r : ℕ} {v : Z4} : v ∈ bl r ↔ nrm v < r := by unfold bl; rw [mem_filter, mem_zb]; omega

/-- The open cube with centre `x`. -/
def cu (x : Z4) (r : ℕ) : Finset Z4 := (bl r).map (Equiv.addRight x).toEmbedding

lemma mem_cu {x : Z4} {r : ℕ} {v : Z4} : v ∈ cu x r ↔ nrm (v - x) < r := by
  unfold cu
  rw [Finset.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩; simpa [mem_bl] using mem_bl.1 hw
  · intro h; exact ⟨v - x, mem_bl.2 h, by simp⟩

/-- The exit kernel of the cube from its centre. -/
noncomputable def E (l mu : ℝ) (J : ℝ≥0) (r : ℕ) (z : Z4) : ℝ := ex l mu J (bl r) 0 z

/-- The mass of the exit kernel. -/
noncomputable def ph (l mu : ℝ) (J : ℝ≥0) (r : ℕ) : ℝ := ∑ z ∈ zb r, E l mu J r z

lemma ex_near {S : Finset Z4} {x z : Z4} (h : ex l mu J S x z ≠ 0) : z ∉ S ∧ ∃ u ∈ S, Spin.nn u z := by
  unfold ex at h
  split_ifs at h with k
  · exact absurd rfl h
  · refine ⟨k, ?_⟩
    obtain ⟨u, hu, n⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨u, hu, by by_contra c; rw [ite_eq_right c] at n; exact n rfl⟩

lemma E_supp {r : ℕ} {z : Z4} (h : E l mu J r z ≠ 0) : nrm z = r := by
  obtain ⟨a, u, hu, n⟩ := ex_near h
  have := (nn_nrm ((nn_iff _ _).1 n)).1
  have := mem_bl.1 hu
  have := mt mem_bl.2 a
  omega

section
variable (hl : 0 < l)
include hl

lemma E_nn (r : ℕ) (z : Z4) : 0 ≤ E l mu J r z := ex_nn hl _ _ _
lemma ph_nn (r : ℕ) : 0 ≤ ph l mu J r := sum_nonneg fun z _ => E_nn hl r z

/-- A symmetry of the lattice. -/
lemma gg_equiv (σ : Z4 ≃ Z4) (h : ∀ x y, Spin.nn (σ x) (σ y) ↔ Spin.nn x y) (V : Finset Z4) (x y : Z4) : gg l mu J (V.map σ.toEmbedding) (σ x) (σ y) = gg l mu J V x y := by
  unfold gg
  rw [gV_equiv (nphi_law hl) σ fun a b => ?_]
  unfold fl
  by_cases k : Spin.nn a b
  · rw [ite_eq_left k, ite_eq_left ((h a b).2 k)]
  · rw [ite_eq_right k, ite_eq_right (mt (h a b).1 k)]

lemma ex_equiv (σ : Z4 ≃ Z4) (h : ∀ x y, Spin.nn (σ x) (σ y) ↔ Spin.nn x y) (S : Finset Z4) (x z : Z4) : ex l mu J (S.map σ.toEmbedding) (σ x) (σ z) = ex l mu J S x z := by
  unfold ex
  have m : σ z ∈ S.map σ.toEmbedding ↔ z ∈ S := by simp
  by_cases k : z ∈ S
  · rw [ite_eq_left k, ite_eq_left (m.2 k)]
  · rw [ite_eq_right k, ite_eq_right (mt m.1 k), sum_map]
    refine sum_congr rfl fun u _ => ?_
    simp only [Equiv.coe_toEmbedding, gg_equiv hl σ h]
    by_cases n : Spin.nn u z
    · rw [ite_eq_left n, ite_eq_left ((h _ _).2 n)]
    · rw [ite_eq_right n, ite_eq_right (mt (h _ _).1 n)]

lemma ex_cu (x : Z4) (r : ℕ) (z : Z4) : ex l mu J (cu x r) x (z + x) = E l mu J r z := by
  have := ex_equiv (l := l) (mu := mu) (J := J) hl (Equiv.addRight x) (fun a b => nn_add x a b) (bl r) 0 z
  simp only [Equiv.coe_addRight, zero_add] at this
  exact this

lemma gg_cu (x : Z4) (r : ℕ) (y : Z4) : gg l mu J (cu x r) x (y + x) = gg l mu J (bl r) 0 y := by
  have := gg_equiv (l := l) (mu := mu) (J := J) hl (Equiv.addRight x) (fun a b => nn_add x a b) (bl r) 0 y
  simp only [Equiv.coe_addRight, zero_add] at this
  exact this

/-- The exit kernel has the symmetries of the cube. -/
lemma E_sym (σ : Z4 ≃ Z4) (h : ∀ x y, Spin.nn (σ x) (σ y) ↔ Spin.nn x y) (h0 : σ 0 = 0) (hn : ∀ v, nrm (σ v) = nrm v) (r : ℕ) (z : Z4) : E l mu J r (σ z) = E l mu J r z := by
  have b : (bl r).map σ.toEmbedding = bl r := by
    ext v; rw [Finset.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact mem_bl.2 (by have := mem_bl.1 hw; rw [Equiv.coe_toEmbedding, hn]; exact this)
    · intro hv; exact ⟨σ.symm v, mem_bl.2 (by have := mem_bl.1 hv; rwa [← hn, σ.apply_symm_apply]), σ.apply_symm_apply v⟩
  have := ex_equiv (l := l) (mu := mu) (J := J) hl σ h (bl r) 0 z
  rwa [b, h0] at this

lemma sum_sym (σ : Z4 ≃ Z4) (h : ∀ x y, Spin.nn (σ x) (σ y) ↔ Spin.nn x y) (h0 : σ 0 = 0) (hn : ∀ v, nrm (σ v) = nrm v) (r : ℕ) (F : Z4 → ℝ) :
    ∑ z ∈ zb r, E l mu J r z * F (σ z) = ∑ z ∈ zb r, E l mu J r z * F z :=
  sum_bij (fun z _ => σ z) (fun z hz => mem_zb.2 (by rw [hn]; exact mem_zb.1 hz)) (fun _ _ _ _ k => σ.injective k)
    (fun z hz => ⟨σ.symm z, mem_zb.2 (by rw [← hn, σ.apply_symm_apply]; exact mem_zb.1 hz), σ.apply_symm_apply z⟩) fun z _ => by rw [E_sym hl σ h h0 hn]

omit hl in
/-- Change of one sign. -/
def flip (i : Fin 4) : Z4 ≃ Z4 where
  toFun x := Function.update x i (-x i)
  invFun x := Function.update x i (-x i)
  left_inv x := by ext j; by_cases h : j = i <;> simp [Function.update, h]
  right_inv x := by ext j; by_cases h : j = i <;> simp [Function.update, h]

omit hl in
lemma flip_ap (i j : Fin 4) (x : Z4) : flip i x j = if j = i then -x i else x j := by
  change Function.update x i (-x i) j = _
  rw [Function.update_apply]

omit hl in
lemma nn_flip (i : Fin 4) (x y : Z4) : Spin.nn (flip i x) (flip i y) ↔ Spin.nn x y := by
  have one : ∀ x y, Spin.nn x y → Spin.nn (flip i x) (flip i y) := by
    rintro x y ⟨j, h, k⟩
    refine ⟨j, ?_, fun m hm => ?_⟩
    · rw [flip_ap, flip_ap]; split_ifs with e
      · subst e; omega
      · exact h
    · rw [flip_ap, flip_ap]; split_ifs with e
      · subst e; rw [k _ hm]
      · exact k m hm
  refine ⟨fun h => ?_, one x y⟩
  have := one _ _ h
  have e : ∀ x, flip i (flip i x) = x := (flip i).left_inv
  rwa [e, e] at this

omit hl in
lemma nrm_flip (i : Fin 4) (x : Z4) : nrm (flip i x) = nrm x := by
  unfold nrm
  refine sup_congr rfl fun j _ => ?_
  rw [flip_ap]; split_ifs with e
  · subst e; simp
  · rfl

omit hl in
/-- Exchange of coordinates. -/
def prm (σ : Equiv.Perm (Fin 4)) : Z4 ≃ Z4 where
  toFun x i := x (σ i)
  invFun x i := x (σ.symm i)
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp

omit hl in
lemma nn_prm (σ : Equiv.Perm (Fin 4)) (x y : Z4) : Spin.nn (prm σ x) (prm σ y) ↔ Spin.nn x y := by
  constructor
  · rintro ⟨j, h, k⟩
    refine ⟨σ j, h, fun m hm => ?_⟩
    have := k (σ.symm m) fun e => hm (by rw [← e, σ.apply_symm_apply])
    change x (σ (σ.symm m)) = y (σ (σ.symm m)) at this
    rwa [σ.apply_symm_apply] at this
  · rintro ⟨j, h, k⟩
    refine ⟨σ.symm j, ?_, fun m hm => ?_⟩
    · change x (σ (σ.symm j)) - y (σ (σ.symm j)) = 1 ∨ _
      rw [σ.apply_symm_apply]; change x j - y j = 1 ∨ y (σ (σ.symm j)) - x (σ (σ.symm j)) = 1
      rw [σ.apply_symm_apply]; exact h
    · exact k (σ m) fun e => hm (by rw [← e, σ.symm_apply_apply])

omit hl in
lemma nrm_prm (σ : Equiv.Perm (Fin 4)) (x : Z4) : nrm (prm σ x) = nrm x := by
  refine le_antisymm (nrm_le.2 fun i => le_nrm x (σ i)) (nrm_le.2 fun i => ?_)
  have := le_nrm (prm σ x) (σ.symm i)
  change (x (σ (σ.symm i))).natAbs ≤ _ at this
  rwa [σ.apply_symm_apply] at this

lemma sum_flip (i : Fin 4) (r : ℕ) (F : Z4 → ℝ) : ∑ z ∈ zb r, E l mu J r z * F (flip i z) = ∑ z ∈ zb r, E l mu J r z * F z :=
  sum_sym hl (flip i) (nn_flip i) (by ext j; rw [flip_ap]; split_ifs <;> simp) (nrm_flip i) r F

lemma sum_prm (σ : Equiv.Perm (Fin 4)) (r : ℕ) (F : Z4 → ℝ) : ∑ z ∈ zb r, E l mu J r z * F (prm σ z) = ∑ z ∈ zb r, E l mu J r z * F z :=
  sum_sym hl (prm σ) (nn_prm σ) rfl (nrm_prm σ) r F

/-- Functions that are odd in one coordinate have mean zero. -/
lemma sum_odd (i : Fin 4) (r : ℕ) {F : Z4 → ℝ} (h : ∀ z, F (flip i z) = -F z) : ∑ z ∈ zb r, E l mu J r z * F z = 0 := by
  have := sum_flip (l := l) (mu := mu) (J := J) hl i r F
  simp only [h, mul_neg, sum_neg_distrib] at this
  linarith

/-- The second moment of the exit kernel. -/
noncomputable def mo (l mu : ℝ) (J : ℝ≥0) (r : ℕ) : ℝ := ∑ z ∈ zb r, E l mu J r z * ∑ i, (z i : ℝ) ^ 2

lemma mo_one (i : Fin 4) (r : ℕ) : ∑ z ∈ zb r, E l mu J r z * (z i : ℝ) ^ 2 = mo l mu J r / 4 := by
  have h : ∀ i j : Fin 4, ∑ z ∈ zb r, E l mu J r z * (z i : ℝ) ^ 2 = ∑ z ∈ zb r, E l mu J r z * (z j : ℝ) ^ 2 := fun i j => by
    have := sum_prm (l := l) (mu := mu) (J := J) hl (Equiv.swap i j) r fun z => (z j : ℝ) ^ 2
    rw [← this]
    refine sum_congr rfl fun z _ => ?_
    change _ = _ * ((z (Equiv.swap i j j) : ℤ) : ℝ) ^ 2
    rw [Equiv.swap_apply_right]
  unfold mo
  simp only [mul_sum]
  rw [sum_comm, sum_congr rfl fun j _ => h j i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma mo_ge (r : ℕ) : (r : ℝ) ^ 2 * ph l mu J r ≤ mo l mu J r := by
  unfold ph mo
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases h : E l mu J r z = 0
  · rw [h]; simp
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (E_nn hl r z)
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ univ_nonempty fun i => (z i).natAbs
  have e : (z i).natAbs = r := by rw [← hi]; exact E_supp h
  have : (r : ℝ) ^ 2 = (z i : ℝ) ^ 2 := by rw [← e]; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [this]
  exact single_le_sum (f := fun i => (z i : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

/-! ### One step, in any finite set -/

/-- **One step** of the Simon-Lieb inequality with the full cube. -/
theorem step_up (J0 : 0 < J) (V : Finset Z4) {x : Z4} (hx : x ∈ V) {r : ℕ} (hr : 0 < r) (y : Z4) :
    gg l mu J V x y ≤ gg l mu J (cu x r) x y + ∑ z ∈ zb r, E l mu J r z * gg l mu J V (z + x) y := by
  classical
  have xc : x ∈ cu x r := mem_cu.2 (by rw [sub_self, nrm_zero]; exact hr)
  refine (sl_up hl J0 (inter_subset_left : V ∩ cu x r ⊆ V) (mem_inter.2 ⟨hx, xc⟩) y).trans (add_le_add (gg_mono hl inter_subset_right _ _) ?_)
  unfold xx
  have m : ∀ z ∈ V \ (V ∩ cu x r), ex l mu J (V ∩ cu x r) x z ≤ ex l mu J (cu x r) x z := fun z hz => by
    have h1 := (mem_sdiff.1 hz).2
    have h2 : z ∉ cu x r := fun h => h1 (mem_inter.2 ⟨(mem_sdiff.1 hz).1, h⟩)
    unfold ex
    rw [ite_eq_right h1, ite_eq_right h2]
    refine (sum_le_sum fun u _ => ?_).trans (sum_le_sum_of_subset_of_nonneg inter_subset_right fun u _ _ => ?_)
    · split_ifs; exacts [gg_mono hl inter_subset_right _ _, le_rfl]
    · split_ifs; exacts [gg_nn hl _ _ _, le_rfl]
  refine (sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (m z hz) (gg_nn hl _ _ _)).trans ?_
  have e : ∑ z ∈ zb r, E l mu J r z * gg l mu J V (z + x) y = ∑ z ∈ (zb r).map (Equiv.addRight x).toEmbedding, ex l mu J (cu x r) x z * gg l mu J V z y := by
    rw [sum_map]
    exact sum_congr rfl fun z _ => by simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, ex_cu hl]
  rw [e, ← sum_filter_ne_zero]
  refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => mul_nonneg (ex_nn hl _ _ _) (gg_nn hl _ _ _)
  have h := left_ne_zero_of_mul (mem_filter.1 hz).2
  rw [← sub_add_cancel z x, ex_cu hl] at h
  exact Finset.mem_map.2 ⟨z - x, mem_zb.2 (E_supp h).le, by simp⟩

/-- **The mass is at least one at the critical coupling.** -/
theorem one_le_ph {r : ℕ} (hr : 0 < r) : 1 ≤ ph l mu (Jc (nphi l mu)) r := by
  classical
  have h := one_le_set (nphi_law (mu := mu) hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu) (S := bl r) (W := zb r) (mem_bl.2 (by rw [nrm_zero]; exact hr))
    fun x hx y n => mem_zb.2 (by have := (nn_nrm ((nn_iff _ _).1 n)).1; have := mem_bl.1 hx; omega)
  refine h.trans (le_of_eq ?_)
  unfold Ys ph E ex
  have sb : bl r ⊆ zb r := filter_subset _ _
  rw [sum_comm, mul_sum, ← sum_sdiff sb]
  rw [sum_eq_zero (s := bl r) fun z hz => ite_eq_left hz, add_zero]
  refine sum_congr rfl fun z hz => ?_
  rw [ite_eq_right (mem_sdiff.1 hz).2, mul_sum]
  exact sum_congr rfl fun u _ => by unfold gg; split_ifs <;> simp

end

end DSTriviality.Exit
