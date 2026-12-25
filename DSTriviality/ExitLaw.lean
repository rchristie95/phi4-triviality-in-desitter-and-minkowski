module

public import DSTriviality.PhiBound
public import DSTriviality.CritPhi
public import DSTriviality.UnifFacts

/-!
# Exits from cubes, for a general single-spin law

The upper Simon-Lieb inequality with cubes for every law that satisfies Lieb's inequality, in particular for Ising spins.  `CubeExit.lean` treats `φ⁴` only.
The cubes `bl r`, `cu x r` and the symmetries are those of that file.
* `step_out`: one step in any finite set, when the end point is outside the cube;
* `face_ge`: each face of the cube has at least one eighth of the mass;
* `irG`: the infrared bound.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.ExitG

open Current Flat
open Spin (Law gV gInf)
open GS (LiebLaw Jin)
open Exit (bl mem_bl mem_cu prm flip_ap nn_flip nrm_flip nn_prm nrm_prm)

variable {ρ : Measure ℝ} {J : ℝ≥0}

/-- `J ⟨φ_x φ_y⟩_V`. -/
noncomputable def gg (ρ : Measure ℝ) (J : ℝ≥0) (V : Finset Z4) (x y : Z4) : ℝ := J * gV ρ (fl J) V x y

open scoped Classical in
/-- The exit kernel of `S`. -/
noncomputable def ex (ρ : Measure ℝ) (J : ℝ≥0) (S : Finset Z4) (x z : Z4) : ℝ := if z ∈ S then 0 else ∑ u ∈ S, if Spin.nn u z then gg ρ J S x u else 0

/-- The exit kernel of the cube from its centre. -/
noncomputable def E (ρ : Measure ℝ) (J : ℝ≥0) (r : ℕ) (z : Z4) : ℝ := ex ρ J (bl r) 0 z

/-- The mass of the exit kernel. -/
noncomputable def ph (ρ : Measure ℝ) (J : ℝ≥0) (r : ℕ) : ℝ := ∑ z ∈ zb r, E ρ J r z

lemma gg_symm (V : Finset Z4) (x y : Z4) : gg ρ J V x y = gg ρ J V y x := by unfold gg; rw [gV_symm]

lemma gg_out {V : Finset Z4} {x y : Z4} (h : x ∉ V ∨ y ∉ V) : gg ρ J V x y = 0 := by unfold gg gV; rw [dite_eq_right (by tauto), mul_zero]

lemma ex_near {S : Finset Z4} {x z : Z4} (h : ex ρ J S x z ≠ 0) : z ∉ S ∧ ∃ u ∈ S, Spin.nn u z := by
  unfold ex at h
  split_ifs at h with k
  · exact absurd rfl h
  · refine ⟨k, ?_⟩
    obtain ⟨u, hu, n⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨u, hu, by by_contra c; rw [ite_eq_right c] at n; exact n rfl⟩

lemma E_supp {r : ℕ} {z : Z4} (h : E ρ J r z ≠ 0) : nrm z = r := by
  obtain ⟨a, u, hu, n⟩ := ex_near h
  have := (nn_nrm ((nn_iff _ _).1 n)).1
  have := mem_bl.1 hu
  have := mt mem_bl.2 a
  omega


section
variable (hρ : Law ρ)
include hρ

lemma gg_nn (V : Finset Z4) (x y : Z4) : 0 ≤ gg ρ J V x y := mul_nonneg J.2 (Spin.gV_nonneg hρ fl_nonneg _ _ _)

lemma gg_mono {V W : Finset Z4} (h : V ⊆ W) (x y : Z4) : gg ρ J V x y ≤ gg ρ J W x y :=
  mul_le_mul_of_nonneg_left (Spin.gV_mono hρ fl_nonneg h x y) J.2

lemma ex_nn (S : Finset Z4) (x z : Z4) : 0 ≤ ex ρ J S x z := by
  unfold ex; split_ifs
  · exact le_rfl
  · exact sum_nonneg fun u _ => by split_ifs; exacts [gg_nn hρ _ _ _, le_rfl]

lemma E_nn (r : ℕ) (z : Z4) : 0 ≤ E ρ J r z := ex_nn hρ _ _ _
lemma ph_nn (r : ℕ) : 0 ≤ ph ρ J r := sum_nonneg fun z _ => E_nn hρ r z

/-- A symmetry of the lattice. -/
lemma gg_equiv (σ : Z4 ≃ Z4) (h : ∀ x y, Spin.nn (σ x) (σ y) ↔ Spin.nn x y) (V : Finset Z4) (x y : Z4) : gg ρ J (V.map σ.toEmbedding) (σ x) (σ y) = gg ρ J V x y := by
  unfold gg
  rw [gV_equiv hρ σ fun a b => ?_]
  unfold fl
  by_cases k : Spin.nn a b
  · rw [ite_eq_left k, ite_eq_left ((h a b).2 k)]
  · rw [ite_eq_right k, ite_eq_right (mt (h a b).1 k)]

lemma ex_equiv (σ : Z4 ≃ Z4) (h : ∀ x y, Spin.nn (σ x) (σ y) ↔ Spin.nn x y) (S : Finset Z4) (x z : Z4) : ex ρ J (S.map σ.toEmbedding) (σ x) (σ z) = ex ρ J S x z := by
  unfold ex
  have m : σ z ∈ S.map σ.toEmbedding ↔ z ∈ S := by simp
  by_cases k : z ∈ S
  · rw [ite_eq_left k, ite_eq_left (m.2 k)]
  · rw [ite_eq_right k, ite_eq_right (mt m.1 k), sum_map]
    refine sum_congr rfl fun u _ => ?_
    simp only [Equiv.coe_toEmbedding, gg_equiv hρ σ h]
    by_cases n : Spin.nn u z
    · rw [ite_eq_left n, ite_eq_left ((h _ _).2 n)]
    · rw [ite_eq_right n, ite_eq_right (mt (h _ _).1 n)]

lemma ex_cu (x : Z4) (r : ℕ) (z : Z4) : ex ρ J (Exit.cu x r) x (z + x) = E ρ J r z := by
  have := ex_equiv (ρ := ρ) (J := J) hρ (Equiv.addRight x) (fun a b => nn_add x a b) (bl r) 0 z
  simp only [Equiv.coe_addRight, zero_add] at this
  exact this

lemma gg_cu (x : Z4) (r : ℕ) (y : Z4) : gg ρ J (Exit.cu x r) x (y + x) = gg ρ J (bl r) 0 y := by
  have := gg_equiv (ρ := ρ) (J := J) hρ (Equiv.addRight x) (fun a b => nn_add x a b) (bl r) 0 y
  simp only [Equiv.coe_addRight, zero_add] at this
  exact this

/-- The exit kernel has the symmetries of the cube. -/
lemma E_sym (σ : Z4 ≃ Z4) (h : ∀ x y, Spin.nn (σ x) (σ y) ↔ Spin.nn x y) (h0 : σ 0 = 0) (hn : ∀ v, nrm (σ v) = nrm v) (r : ℕ) (z : Z4) : E ρ J r (σ z) = E ρ J r z := by
  have b : (bl r).map σ.toEmbedding = bl r := by
    ext v; rw [Finset.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact mem_bl.2 (by have := mem_bl.1 hw; rw [Equiv.coe_toEmbedding, hn]; exact this)
    · intro hv; exact ⟨σ.symm v, mem_bl.2 (by have := mem_bl.1 hv; rwa [← hn, σ.apply_symm_apply]), σ.apply_symm_apply v⟩
  have := ex_equiv (ρ := ρ) (J := J) hρ σ h (bl r) 0 z
  rwa [b, h0] at this

lemma sum_sym (σ : Z4 ≃ Z4) (h : ∀ x y, Spin.nn (σ x) (σ y) ↔ Spin.nn x y) (h0 : σ 0 = 0) (hn : ∀ v, nrm (σ v) = nrm v) (r : ℕ) (F : Z4 → ℝ) :
    ∑ z ∈ zb r, E ρ J r z * F (σ z) = ∑ z ∈ zb r, E ρ J r z * F z :=
  sum_bij (fun z _ => σ z) (fun z hz => mem_zb.2 (by rw [hn]; exact mem_zb.1 hz)) (fun _ _ _ _ k => σ.injective k)
    (fun z hz => ⟨σ.symm z, mem_zb.2 (by rw [← hn, σ.apply_symm_apply]; exact mem_zb.1 hz), σ.apply_symm_apply z⟩) fun z _ => by rw [E_sym hρ σ h h0 hn]


lemma sum_flip (i : Fin 4) (r : ℕ) (F : Z4 → ℝ) : ∑ z ∈ zb r, E ρ J r z * F (Exit.flip i z) = ∑ z ∈ zb r, E ρ J r z * F z :=
  sum_sym hρ (Exit.flip i) (nn_flip i) (by ext j; rw [flip_ap]; split_ifs <;> simp) (nrm_flip i) r F

lemma sum_prm (σ : Equiv.Perm (Fin 4)) (r : ℕ) (F : Z4 → ℝ) : ∑ z ∈ zb r, E ρ J r z * F (prm σ z) = ∑ z ∈ zb r, E ρ J r z * F z :=
  sum_sym hρ (prm σ) (nn_prm σ) rfl (nrm_prm σ) r F

/-- Functions that are odd in one coordinate have mean zero. -/
lemma sum_odd (i : Fin 4) (r : ℕ) {F : Z4 → ℝ} (h : ∀ z, F (Exit.flip i z) = -F z) : ∑ z ∈ zb r, E ρ J r z * F z = 0 := by
  have := sum_flip (ρ := ρ) (J := J) hρ i r F
  simp only [h, mul_neg, sum_neg_distrib] at this
  linarith


lemma face_ge {r : ℕ} (i : Fin 4) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : ph ρ J r / 8 ≤ ∑ z ∈ zb r, E ρ J r z * (if z i = σ * r then 1 else 0) := by
  set f : Fin 4 → ℤ → ℝ := fun i σ => ∑ z ∈ zb r, E ρ J r z * (if z i = σ * r then 1 else 0) with hf
  have neg : ∀ i σ, f i (-σ) = f i σ := fun i σ => by
    have := sum_flip (ρ := ρ) (J := J) hρ i r fun z => if z i = σ * r then (1 : ℝ) else 0
    simp only [hf]
    rw [← this]
    refine sum_congr rfl fun z _ => ?_
    rw [flip_ap, ite_eq_left rfl]
    congr 1
    exact if_congr ⟨fun h => by rw [h]; ring, fun h => by linarith⟩ rfl rfl
  have prm' : ∀ i j σ, f i σ = f j σ := fun i j σ => by
    have := sum_prm (ρ := ρ) (J := J) hρ (Equiv.swap i j) r fun z => if z j = σ * r then (1 : ℝ) else 0
    simp only [hf]
    rw [← this]
    refine sum_congr rfl fun z _ => ?_
    change _ = _ * if z (Equiv.swap i j j) = σ * r then (1 : ℝ) else 0
    rw [Equiv.swap_apply_right]
  have cov : ph ρ J r ≤ ∑ j, (f j 1 + f j (-1)) := by
    simp only [hf, ← sum_add_distrib]
    rw [sum_comm]
    unfold ph
    refine sum_le_sum fun z _ => ?_
    by_cases e : E ρ J r z = 0
    · simp [e]
    simp only [← mul_add, ← mul_sum]
    refine le_mul_of_one_le_right (E_nn hρ r z) ?_
    obtain ⟨j, _, hj⟩ := exists_mem_eq_sup univ univ_nonempty fun i => (z i).natAbs
    have e' : (z j).natAbs = r := by rw [← hj]; exact E_supp e
    refine le_trans ?_ (single_le_sum (f := fun j => ((if z j = 1 * r then (1 : ℝ) else 0) + if z j = -1 * r then 1 else 0)) (fun _ _ => by positivity) (mem_univ j))
    rcases Int.natAbs_eq (z j) with q | q <;> rw [e'] at q
    · rw [ite_eq_left (show z j = 1 * r by rw [one_mul]; exact q)]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_left (show z j = -1 * r by rw [neg_one_mul]; exact q)]
      exact le_add_of_nonneg_left (by positivity)
  have : ∑ j, (f j 1 + f j (-1)) = 8 * f i 1 := by
    rw [sum_congr rfl fun j _ => by rw [neg j 1, prm' j i 1], sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [this] at cov
  change _ ≤ f i σ
  rcases hσ with rfl | rfl
  · linarith
  · rw [neg i 1]; linarith


/-- **One step** of the Simon-Lieb inequality with a cube, to an end point outside the cube. -/
theorem step_out (hL : LiebLaw ρ) (V : Finset Z4) {x : Z4} (hx : x ∈ V) {r : ℕ} (hr : 0 < r) {y : Z4} (hy : y ∉ Exit.cu x r) :
    gg ρ J V x y ≤ ∑ z ∈ zb r, E ρ J r z * gg ρ J V (z + x) y := by
  classical
  by_cases yV : y ∈ V
  swap
  · rw [gg_out (Or.inr yV)]; exact sum_nonneg fun z _ => mul_nonneg (E_nn hρ _ _) (gg_nn hρ _ _ _)
  set A : Finset V := univ.filter fun a => a.1 ∈ Exit.cu x r with hA
  have mA : ∀ a : V, a ∈ A ↔ a.1 ∈ Exit.cu x r := fun a => by simp [hA]
  set J' : V → V → ℝ≥0 := fun a b => if Spin.nn a.1 b.1 then J else 0 with hJ'
  have eJ : (fun a b : V => (J' a b : ℝ)) = fun a b : V => fl J a b := by ext a b; simp only [hJ', fl]; split_ifs <;> simp
  have e1 : ∀ a b : V, gV ρ (fl J) V a b = Spin.G ρ (fun a b : V => (J' a b : ℝ)) a b := fun a b => by
    unfold gV; rw [dite_eq_left ⟨a.2, b.2⟩, eJ]
  have xA : (⟨x, hx⟩ : V) ∈ A := (mA _).2 (mem_cu.2 (by rw [sub_self, nrm_zero]; exact hr))
  have ins : ∀ u ∈ A, Spin.G ρ (fun u v => (Jin J' A u v : ℝ)) ⟨x, hx⟩ u ≤ gV ρ (fl J) (Exit.cu x r) x u := fun u hu => by
    set U := V ∩ Exit.cu x r with hU
    have UV : ∀ a : U, a.1 ∈ V := fun a => (mem_inter.1 a.2).1
    set e : U ↪ V := ⟨fun a => ⟨a.1, UV a⟩, fun a b h => Subtype.ext (by simpa using h)⟩ with he
    have im : ∀ a : V, a ∈ univ.map e ↔ a ∈ A := fun a => by
      rw [mA, Finset.mem_map]
      constructor
      · rintro ⟨b, _, rfl⟩; exact (mem_inter.1 b.2).2
      · intro h; exact ⟨⟨a.1, mem_inter.2 ⟨a.2, h⟩⟩, mem_univ _, rfl⟩
    have ex : (fun u v => (Jin J' A u v : ℝ)) = Spin.ext0 e fun a b : V => fl J a b := by
      ext a b
      unfold Jin Spin.ext0
      simp only [im]
      split_ifs
      · exact congrFun (congrFun eJ a) b
      · rfl
    have xU : x ∈ U := mem_inter.2 ⟨hx, (mA _).1 xA⟩
    have uU : u.1 ∈ U := mem_inter.2 ⟨u.2, (mA _).1 hu⟩
    have g := Spin.G_ext0 hρ e (fun a b : V => fl J a b) ⟨x, xU⟩ ⟨u.1, uU⟩
    rw [ex]
    refine (le_of_eq g).trans ?_
    have g' : Spin.G ρ (fun a b : U => fl J a b) ⟨x, xU⟩ ⟨u.1, uU⟩ = gV ρ (fl J) U x u := by unfold gV; rw [dite_eq_left ⟨xU, uU⟩]
    exact (le_of_eq g').trans (Spin.gV_mono hρ fl_nonneg inter_subset_right _ _)
  have h := hL J' (fun a b => by simp only [hJ']; rw [Spin.nn_symm (x := a.1)]) (fun a => ite_eq_right Spin.nn_ne) A xA (mt (mA ⟨y, yV⟩).1 hy)
  have h2 : gg ρ J V x y ≤ ∑ v ∈ Aᶜ, ex ρ J (Exit.cu x r) x v * gg ρ J V v y := by
    have := mul_le_mul_of_nonneg_left h J.2
    rw [← e1] at this
    refine this.trans ?_
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun v hv => ?_
    have nv := mt (mA v).2 (mem_compl.1 hv)
    unfold ex
    rw [ite_eq_right nv, sum_mul, mul_sum]
    have inj : ∑ u ∈ A, (if Spin.nn u.1 v.1 then gg ρ J (Exit.cu x r) x u else 0) * gg ρ J V v y ≤ ∑ u ∈ Exit.cu x r, (if Spin.nn u v.1 then gg ρ J (Exit.cu x r) x u else 0) * gg ρ J V v y := by
      have : ∑ u ∈ A, (if Spin.nn u.1 v.1 then gg ρ J (Exit.cu x r) x u else 0) * gg ρ J V v y = ∑ u ∈ A.map ⟨Subtype.val, Subtype.val_injective⟩, (if Spin.nn u v.1 then gg ρ J (Exit.cu x r) x u else 0) * gg ρ J V v y := by
        rw [sum_map]; rfl
      rw [this]
      refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun u _ _ => mul_nonneg (by split_ifs; exacts [gg_nn hρ _ _ _, le_rfl]) (gg_nn hρ _ _ _)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
      exact (mA b).1 hb
    refine le_trans (sum_le_sum fun u hu => ?_) inj
    rw [← e1]
    have k : (J' u v : ℝ) = if Spin.nn u.1 v.1 then (J : ℝ) else 0 := by simp only [hJ']; split_ifs <;> simp
    have m := mul_le_mul_of_nonneg_right (ins u hu) (show 0 ≤ (J' u v : ℝ) * (J * gV ρ (fl J) V v y) from mul_nonneg (J' u v).2 (gg_nn hρ _ _ _))
    unfold gg
    calc _ = Spin.G ρ (fun u v => (Jin J' A u v : ℝ)) ⟨x, hx⟩ u * ((J' u v : ℝ) * (J * gV ρ (fl J) V v y)) := by change (J : ℝ) * _ = _; ring
      _ ≤ _ := m
      _ = _ := by rw [k]; split_ifs <;> ring
  refine h2.trans ?_
  have e : ∑ z ∈ zb r, E ρ J r z * gg ρ J V (z + x) y = ∑ z ∈ (zb r).map (Equiv.addRight x).toEmbedding, ex ρ J (Exit.cu x r) x z * gg ρ J V z y := by
    rw [sum_map]
    exact sum_congr rfl fun z _ => by simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, ex_cu hρ]
  have e2 : ∑ v ∈ Aᶜ, ex ρ J (Exit.cu x r) x v * gg ρ J V v y = ∑ z ∈ Aᶜ.map ⟨Subtype.val, Subtype.val_injective⟩, ex ρ J (Exit.cu x r) x z * gg ρ J V z y := by rw [sum_map]; rfl
  rw [e, e2, ← sum_filter_ne_zero]
  refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => mul_nonneg (ex_nn hρ _ _ _) (gg_nn hρ _ _ _)
  have h := left_ne_zero_of_mul (mem_filter.1 hz).2
  rw [← sub_add_cancel z x, ex_cu hρ] at h
  exact Finset.mem_map.2 ⟨z - x, mem_zb.2 (E_supp h).le, by simp⟩

end

/-- **The infrared bound** in finite sets, up to the critical coupling. -/
theorem irG : ∃ C : ℝ, 1 ≤ C ∧ ∀ {ρ : Measure ℝ}, Law ρ → LiebLaw ρ → (∀ (J : ℝ≥0) x, SS ρ J x ≠ ∞) → BddAbove (Sub ρ) → ∀ J ≤ Jc ρ, ∀ (V : Finset Z4) (x y : Z4),
    gg ρ J V x y ≤ C ∧ (x ≠ y → gg ρ J V x y ≤ C / (nrm (x - y) : ℝ) ^ 2) := by
  obtain ⟨C₁, _, _, _, _, _, _, hC, -, -, -, F⟩ := facts_unif
  refine ⟨max 1 C₁, le_max_left _ _, fun {ρ} hρ hL fin bd J hJ V x y => ?_⟩
  have f := F hρ hL fin bd
  have key : gg ρ J V x y ≤ Jc ρ * (SS ρ (Jc ρ) (x - y)).toReal := by
    unfold gg
    refine mul_le_mul (by exact_mod_cast hJ) ?_ (Spin.gV_nonneg hρ fl_nonneg _ _ _) (NNReal.coe_nonneg _)
    refine (ENNReal.ofReal_le_iff_le_toReal (fin _ _)).1 ?_
    rw [← gInf_trans hρ]
    refine (le_iSup (fun V => ENNReal.ofReal (gV ρ (fl J) V x y)) V).trans ?_
    change gInf ρ (fl J) x y ≤ _
    rw [gInf_trans hρ, gInf_trans hρ]
    exact SS_le hρ hJ _
  have m1 : C₁ ≤ max 1 C₁ := le_max_right _ _
  constructor
  · refine key.trans (le_trans ?_ (f.C1'.trans m1))
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (fin _ _) (S_mono hρ _ _ fun i => by simp)) (NNReal.coe_nonneg _)
  · intro h
    exact key.trans ((f.C1 _ (sub_ne_zero.2 h)).trans (div_le_div_of_nonneg_right m1 (sq_nonneg _)))

end DSTriviality.ExitG
