import FixedCoupling.RgAlg

/-!
# Reapportioning: the map `Rp` does not change `I ∘ K`

Source: `notes/t6_combinatorics.md`, Lemma 3 (Lemma E.5 of [P]), the same statement as (T6)(b) in
`notes/small_coupling_revised.tex`. Main theorems: `alg_circ_Rp` (general form) and
`alg_circ_Rp_univ` (the case of the text, `Λ` = all blocks). `alg_Rp` is formula (2), literally:
sum over `Y`, over `Z`, over all choices `b` of one block in each component of `Z`.

How the formal statement differs from the text:
* blocks are the vertices of an arbitrary simple graph, touching is adjacency, values lie in an
  arbitrary commutative ring;
* "small" is an arbitrary property `sm` of polymers of which only `sm X → X is connected` is used.
  `alg_circ_Rp_small` takes `sm = Small G` (connected, at most 16 blocks);
* `Λ` is an arbitrary finite set of blocks, and small polymers, `b^□` and the condition on `J_b`
  are taken inside `Λ`, as the text allows in brackets. For a finite graph and `Λ = univ` nothing
  is lost (`alg_circ_Rp_univ`);
* `K` and `J` are functions on all finite sets (of blocks); only connected, respectively small,
  arguments enter.
-/

open Finset

namespace Rg

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

open Classical in
/-- `b^□`: the union of the small polymers in `Λ` that contain `b`. -/
noncomputable def alg_hull (sm : Finset α → Prop) (Λ : Finset α) (b : α) : Finset α :=
  (Λ.powerset.filter fun X => sm X ∧ b ∈ X).sup id

open Classical in
/-- `J(X) = ∑_{b ∈ X} I^X J_b(X)` for small `X`, and `0` for all other `X`. -/
noncomputable def alg_J {R : Type*} [CommRing R] (sm : Finset α → Prop) (I : α → R)
    (J : α → Finset α → R) (X : Finset α) : R :=
  if sm X then ∑ b ∈ X, (∏ c ∈ X, I c) * J b X else 0

open Classical in
/-- Formula (2) of the note. `b` runs over the choices of one block in each component of `Z`. -/
noncomputable def alg_Rp {R : Type*} [CommRing R] (G : SimpleGraph α) (sm : Finset α → Prop)
    (Λ : Finset α) (I : α → R) (K : Finset α → R) (J : α → Finset α → R) (X : Finset α) : R :=
  ∑ Y ∈ X.powerset,
    ∑ Z ∈ X.powerset.filter (fun Z => alg_Far G Y Z ∧ ∀ Z' ∈ comps G Z, sm Z'),
      ∑ b ∈ (comps G Z).pi (fun Z' => Z'),
        if Y ∪ (comps G Z).attach.sup (fun z => alg_hull sm Λ (b z.1 z.2)) = X ∧
            ¬ (Y = ∅ ∧ (comps G Z).card ≤ 1) then
          (∏ c ∈ X \ (Y ∪ Z), I c) * ext G (fun W => K W - alg_J sm I J W) Y *
            ∏ z ∈ (comps G Z).attach, ((∏ c ∈ z.1, I c) * J (b z.1 z.2) z.1)
        else 0

/-! ### Marked families -/

/-- A finite set of pairs (small polymer, marked block), the polymers mutually far. -/
def alg_Valid (G : SimpleGraph α) (sm : Finset α → Prop) (S : Finset (Finset α × α)) : Prop :=
  (∀ s ∈ S, sm s.1 ∧ s.2 ∈ s.1) ∧ ∀ s ∈ S, ∀ t ∈ S, s ≠ t → alg_Far G s.1 t.1

open Classical in
noncomputable def alg_M (G : SimpleGraph α) (sm : Finset α → Prop) (X : Finset α) :
    Finset (Finset (Finset α × α)) := (X.powerset ×ˢ X).powerset.filter (alg_Valid G sm)

theorem alg_mem_M {sm : Finset α → Prop} {X : Finset α} {S : Finset (Finset α × α)} :
    S ∈ alg_M G sm X ↔ (∀ s ∈ S, s.1 ⊆ X) ∧ alg_Valid G sm S := by
  classical
  simp only [alg_M, mem_filter, mem_powerset]
  constructor
  · rintro ⟨h, v⟩
    exact ⟨fun s hs => mem_powerset.1 (mem_product.1 (h hs)).1, v⟩
  · rintro ⟨h, v⟩
    exact ⟨fun s hs => mem_product.2 ⟨mem_powerset.2 (h s hs), h s hs (v.1 s hs).2⟩, v⟩

variable {sm : Finset α → Prop}

theorem alg_comps_valid (hsm : ∀ X, sm X → Conn G X) {S : Finset (Finset α × α)}
    (hS : alg_Valid G sm S) : comps G (S.sup Prod.fst) = S.image Prod.fst := by
  have h := alg_comps_sup (G := G) (S := S.image Prod.fst)
    (by simp only [mem_image]; rintro _ ⟨s, hs, rfl⟩; exact hsm _ (hS.1 s hs).1)
    (by
      simp only [mem_image]
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
      exact hS.2 s hs t ht fun e => hne (e ▸ rfl))
  rwa [sup_image, Function.id_comp] at h

theorem alg_valid_inj {S : Finset (Finset α × α)} (hS : alg_Valid G sm S)
    {s t : Finset α × α} (hs : s ∈ S) (ht : t ∈ S) (h : s.1 = t.1) : s = t := by
  by_contra hne
  exact (hS.2 s hs t ht hne s.2 (hS.1 s hs).2 s.2 (h ▸ (hS.1 s hs).2)).1 rfl

/-- The graph of a choice function on the components. -/
def alg_graph (T : Finset (Finset α)) (b : ∀ Z ∈ T, α) : Finset (Finset α × α) :=
  T.attach.image fun z => (z.1, b z.1 z.2)

theorem alg_graph_inj (T : Finset (Finset α)) (b : ∀ Z ∈ T, α) :
    Function.Injective fun z : {x // x ∈ T} => (z.1, b z.1 z.2) :=
  fun _ _ h => Subtype.ext (Prod.mk.inj h).1

theorem alg_graph_fst (T : Finset (Finset α)) (b : ∀ Z ∈ T, α) :
    (alg_graph T b).sup Prod.fst = T.sup id := by
  rw [alg_graph, sup_image, ← sup_attach T id]; rfl

open Classical in
/-- Sums over `Z` and choices of a block in each component of `Z` are sums over marked families. -/
theorem alg_sum_choice {M : Type*} [AddCommMonoid M] (hsm : ∀ X, sm X → Conn G X)
    (X : Finset α) (A : Finset α → Prop) (F : Finset (Finset α × α) → M) :
    ∑ Z ∈ X.powerset.filter (fun Z => A Z ∧ ∀ Z' ∈ comps G Z, sm Z'),
      ∑ b ∈ (comps G Z).pi (fun Z' => Z'), F (alg_graph (comps G Z) b)
    = ∑ S ∈ (alg_M G sm X).filter (fun S => A (S.sup Prod.fst)), F S := by
  rw [← sum_fiberwise_of_maps_to (s := (alg_M G sm X).filter (fun S => A (S.sup Prod.fst)))
    (t := X.powerset.filter (fun Z => A Z ∧ ∀ Z' ∈ comps G Z, sm Z'))
    (g := fun S => S.sup Prod.fst)]
  · refine sum_congr rfl fun Z hZ => ?_
    simp only [mem_filter, mem_powerset] at hZ
    obtain ⟨hZX, hAZ, hZs⟩ := hZ
    refine sum_nbij (fun b => alg_graph (comps G Z) b) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro b hb
      rw [mem_pi] at hb
      have hsup : (alg_graph (comps G Z) b).sup Prod.fst = Z := by
        rw [alg_graph_fst, alg_sup_comps]
      simp only [mem_filter, alg_mem_M, hsup, hAZ, and_true]
      refine ⟨?_, ?_, ?_⟩
      · simp only [alg_graph, mem_image, mem_attach, true_and, Subtype.exists]
        rintro _ ⟨z, hz, rfl⟩
        exact (alg_mem_comps.1 hz).1.trans hZX
      · simp only [alg_graph, mem_image, mem_attach, true_and, Subtype.exists]
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨hZs z hz, hb z hz⟩
      · simp only [alg_graph, mem_image, mem_attach, true_and, Subtype.exists]
        rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hne
        exact alg_comps_far hz hz' fun e => hne (by subst e; rfl)
    · intro b _ b' _ h
      funext z hz
      have h1 : (z, b z hz) ∈ alg_graph (comps G Z) b' := by
        rw [← show alg_graph (comps G Z) b = alg_graph (comps G Z) b' from h]
        exact mem_image.2 ⟨⟨z, hz⟩, mem_attach _ _, rfl⟩
      obtain ⟨z', _, hz'⟩ := mem_image.1 h1
      obtain ⟨z', hzz⟩ := z'
      simp only [Prod.mk.injEq] at hz'
      obtain ⟨rfl, h2⟩ := hz'
      exact h2.symm
    · intro S hS
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, alg_mem_M] at hS
      obtain ⟨⟨⟨hSX, hv⟩, -⟩, hsup⟩ := hS
      have hc : comps G Z = S.image Prod.fst := by rw [← hsup]; exact alg_comps_valid hsm hv
      have hex : ∀ z ∈ comps G Z, ∃ b, (z, b) ∈ S := by
        intro z hz
        rw [hc] at hz
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hz
        exact ⟨s.2, hs⟩
      choose b hb using hex
      refine ⟨b, ?_, ?_⟩
      · rw [mem_coe, mem_pi]
        exact fun z hz => (hv.1 _ (hb z hz)).2
      · ext s
        simp only [alg_graph, mem_image, mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨z, hz, rfl⟩; exact hb z hz
        · intro hs
          have hz : s.1 ∈ comps G Z := by rw [hc]; exact mem_image_of_mem _ hs
          exact ⟨s.1, hz, alg_valid_inj hv (hb _ hz) hs rfl⟩
  · intro S hS
    simp only [mem_filter, alg_mem_M] at hS
    simp only [mem_filter, mem_powerset]
    refine ⟨Finset.sup_le fun s hs => hS.1.1 s hs, hS.2, ?_⟩
    rw [alg_comps_valid hsm hS.1.2]
    simp only [mem_image]
    rintro _ ⟨s, hs, rfl⟩
    exact (hS.1.2.1 s hs).1

/-! ### Sums over far pairs -/

section ring
variable {R : Type*} [CommRing R]

open Classical in
/-- Lemma 2 (c), as a sum over pairs `Y`, `Z` that are far and have union `X`. -/
theorem alg_ext_add_pairs (K₁ K₂ : Finset α → R) (X : Finset α) :
    ext G (fun Y => K₁ Y + K₂ Y) X
      = ∑ p ∈ (X.powerset ×ˢ X.powerset).filter
          (fun p => alg_Far G p.1 p.2 ∧ p.1 ∪ p.2 = X), ext G K₁ p.1 * ext G K₂ p.2 := by
  rw [alg_ext_add]
  refine sum_bij' (fun S _ => (X \ S.sup id, S.sup id)) (fun p _ => comps G p.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [mem_powerset] at hS
    have hSX : S.sup id ⊆ X := Finset.sup_le fun Y hY => (alg_mem_comps.1 (hS hY)).1
    simp only [mem_filter, mem_product, mem_powerset]
    refine ⟨⟨sdiff_subset, hSX⟩, ?_, sdiff_union_of_subset hSX⟩
    intro x hx y hy
    obtain ⟨hxX, hxS⟩ := mem_sdiff.1 hx
    obtain ⟨Y, hY, hyY⟩ := mem_sup.1 hy
    obtain ⟨Y', hY', hxY'⟩ := alg_exists_comp (G := G) hxX
    exact alg_comps_far hY' (hS hY) (fun e => hxS (mem_sup.2 ⟨Y, hY, e ▸ hxY'⟩)) x hxY' y hyY
  · intro p hp
    simp only [mem_filter] at hp
    rw [mem_powerset]
    conv_rhs => rw [← hp.2.2, alg_comps_union hp.2.1]
    exact subset_union_right
  · intro S hS
    rw [mem_powerset] at hS
    exact alg_comps_sup (fun Y hY => (alg_mem_comps.1 (hS hY)).2.1)
      fun Y hY Y' hY' hne => alg_comps_far (hS hY) (hS hY') hne
  · rintro ⟨Y, Z⟩ hp
    simp only [mem_filter] at hp
    simp only [alg_sup_comps, Prod.mk.injEq, and_true]
    rw [← hp.2.2, union_sdiff_right, Finset.sdiff_eq_self_iff_disjoint]
    exact hp.2.1.disjoint
  · intro S _; rfl

open Classical in
theorem alg_circ_pairs (I : α → R) (K₁ K₂ : Finset α → R) (Λ : Finset α) :
    circ G I (fun Y => K₁ Y + K₂ Y) Λ
      = ∑ Y ∈ Λ.powerset, ∑ Z ∈ Λ.powerset.filter (fun Z => alg_Far G Y Z),
          (∏ c ∈ Λ \ (Y ∪ Z), I c) * ext G K₁ Y * ext G K₂ Z := by
  have e : ∑ Y ∈ Λ.powerset, ∑ Z ∈ Λ.powerset.filter (fun Z => alg_Far G Y Z),
          (∏ c ∈ Λ \ (Y ∪ Z), I c) * ext G K₁ Y * ext G K₂ Z
      = ∑ p ∈ (Λ.powerset ×ˢ Λ.powerset).filter (fun p => alg_Far G p.1 p.2),
          (∏ c ∈ Λ \ (p.1 ∪ p.2), I c) * ext G K₁ p.1 * ext G K₂ p.2 := by
    rw [sum_filter, sum_product]
    exact sum_congr rfl fun Y _ => by rw [sum_filter]
  rw [e, ← sum_fiberwise_of_maps_to (t := Λ.powerset) (g := fun p => p.1 ∪ p.2)]
  · refine sum_congr rfl fun W hW => ?_
    rw [mem_powerset] at hW
    rw [alg_ext_add_pairs, mul_sum, filter_filter]
    refine sum_congr ?_ ?_
    · ext p
      simp only [mem_filter, mem_product, mem_powerset]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨h1.trans hW, h2.trans hW⟩, h3, h4⟩
      · rintro ⟨-, h3, h4⟩
        exact ⟨⟨h4 ▸ subset_union_left, h4 ▸ subset_union_right⟩, h3, h4⟩
    · intro p hp
      simp only [mem_filter] at hp
      rw [hp.2.2, mul_assoc]
  · intro p hp
    simp only [mem_filter, mem_product, mem_powerset] at hp
    exact mem_powerset.2 (union_subset hp.1.1 hp.1.2)

/-- The product of the factors `I^{Z_i} J_{b_i}(Z_i)`. -/
noncomputable def alg_val (I : α → R) (J : α → Finset α → R) (S : Finset (Finset α × α)) : R :=
  ∏ s ∈ S, ((∏ c ∈ s.1, I c) * J s.2 s.1)

theorem alg_val_graph (I : α → R) (J : α → Finset α → R) (T : Finset (Finset α))
    (b : ∀ Z ∈ T, α) : alg_val I J (alg_graph T b)
      = ∏ z ∈ T.attach, ((∏ c ∈ z.1, I c) * J (b z.1 z.2) z.1) := by
  rw [alg_val, alg_graph, prod_image fun _ _ _ _ h => alg_graph_inj T b h]

theorem alg_ext_J (I : α → R) (J : α → Finset α → R) (Z : Finset α)
    (h : ∀ Z' ∈ comps G Z, sm Z') :
    ext G (alg_J sm I J) Z
      = ∑ b ∈ (comps G Z).pi (fun Z' => Z'), alg_val I J (alg_graph (comps G Z) b) := by
  classical
  rw [ext, prod_congr rfl fun Z' hZ' => by rw [alg_J, ite_eq_left (h Z' hZ')], prod_sum]
  exact sum_congr rfl fun b _ => (alg_val_graph I J _ b).symm

theorem alg_ext_J_zero (I : α → R) (J : α → Finset α → R) (Z : Finset α)
    (h : ¬ ∀ Z' ∈ comps G Z, sm Z') : ext G (alg_J sm I J) Z = 0 := by
  classical
  push Not at h
  obtain ⟨Z', hZ', hn⟩ := h
  exact prod_eq_zero hZ' (by rw [alg_J, ite_eq_right hn])

/-- The union of the `b_i^□`. -/
noncomputable def alg_H (sm : Finset α → Prop) (Λ : Finset α) (S : Finset (Finset α × α)) :
    Finset α := S.sup fun s => alg_hull sm Λ s.2

theorem alg_subset_hull {Λ Z : Finset α} {b : α} (h : sm Z) (hZ : Z ⊆ Λ) (hb : b ∈ Z) :
    Z ⊆ alg_hull sm Λ b := by
  classical
  exact le_sup (f := id) (mem_filter.2 ⟨mem_powerset.2 hZ, h, hb⟩)

theorem alg_hull_subset (Λ : Finset α) (b : α) : alg_hull sm Λ b ⊆ Λ := by
  classical
  exact Finset.sup_le fun X hX => mem_powerset.1 (mem_filter.1 hX).1

theorem alg_hull_conn (hsm : ∀ X, sm X → Conn G X) {Λ Z : Finset α} {b : α} (h : sm Z)
    (hZ : Z ⊆ Λ) (hb : b ∈ Z) : Conn G (alg_hull sm Λ b) := by
  classical
  refine alg_conn_sup ⟨Z, mem_filter.2 ⟨mem_powerset.2 hZ, h, hb⟩⟩ b fun Y hY => ?_
  exact ⟨hsm _ (mem_filter.1 hY).2.1, (mem_filter.1 hY).2.2⟩

open Classical in
/-- The data `(Y, (Z_i, b_i))` that belong to `X`. -/
noncomputable def alg_D (G : SimpleGraph α) (sm : Finset α → Prop) (Λ X : Finset α) :
    Finset (Finset α × Finset (Finset α × α)) :=
  (X.powerset ×ˢ alg_M G sm X).filter fun q =>
    alg_Far G q.1 (q.2.sup Prod.fst) ∧ q.1 ∪ alg_H sm Λ q.2 = X

theorem alg_mem_D {Λ X : Finset α} {q : Finset α × Finset (Finset α × α)} :
    q ∈ alg_D G sm Λ X ↔ (q.1 ⊆ X ∧ (∀ s ∈ q.2, s.1 ⊆ X) ∧ alg_Valid G sm q.2) ∧
      alg_Far G q.1 (q.2.sup Prod.fst) ∧ q.1 ∪ alg_H sm Λ q.2 = X := by
  classical
  simp only [alg_D, mem_filter, mem_product, mem_powerset, alg_mem_M]

noncomputable def alg_term (G : SimpleGraph α) (I : α → R) (K' : Finset α → R)
    (J : α → Finset α → R) (X : Finset α) (q : Finset α × Finset (Finset α × α)) : R :=
  (∏ c ∈ X \ (q.1 ∪ q.2.sup Prod.fst), I c) * ext G K' q.1 * alg_val I J q.2

/-- The sum (2) without exclusion. -/
noncomputable def alg_R (G : SimpleGraph α) (sm : Finset α → Prop) (Λ : Finset α) (I : α → R)
    (K' : Finset α → R) (J : α → Finset α → R) (X : Finset α) : R :=
  ∑ q ∈ alg_D G sm Λ X, alg_term G I K' J X q

/-- Sorting the expansion of `I ∘ K` by `X`. -/
theorem alg_circ_sort (hsm : ∀ X, sm X → Conn G X) (Λ : Finset α) (I : α → R)
    (K : Finset α → R) (J : α → Finset α → R) :
    circ G I K Λ = ∑ X ∈ Λ.powerset, (∏ c ∈ Λ \ X, I c) *
      alg_R G sm Λ I (fun W => K W - alg_J sm I J W) J X := by
  classical
  set K' : Finset α → R := fun W => K W - alg_J sm I J W with hK'
  have h1 : circ G I K Λ = circ G I (fun Y => K' Y + alg_J sm I J Y) Λ := by
    congr 1; funext Y; simp [hK']
  have h2 : circ G I K Λ = ∑ q ∈ (Λ.powerset ×ˢ alg_M G sm Λ).filter
      (fun q => alg_Far G q.1 (q.2.sup Prod.fst)), alg_term G I K' J Λ q := by
    rw [h1, alg_circ_pairs, sum_filter, sum_product]
    refine sum_congr rfl fun Y _ => ?_
    rw [← sum_filter, ← alg_sum_choice hsm Λ (fun Z => alg_Far G Y Z)
      (fun S => alg_term G I K' J Λ (Y, S)), ← filter_filter,
      sum_filter (fun Z => ∀ Z' ∈ comps G Z, sm Z')]
    refine sum_congr rfl fun Z _ => ?_
    split_ifs with h
    · rw [alg_ext_J I J Z h, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [alg_term, alg_graph_fst, alg_sup_comps]
    · rw [alg_ext_J_zero I J Z h, mul_zero]
  rw [h2, ← sum_fiberwise_of_maps_to (t := Λ.powerset) (g := fun q => q.1 ∪ alg_H sm Λ q.2)]
  · refine sum_congr rfl fun X hX => ?_
    rw [mem_powerset] at hX
    rw [alg_R, mul_sum]
    refine sum_congr ?_ ?_
    · ext q
      simp only [alg_mem_D, mem_filter, mem_product, mem_powerset, alg_mem_M]
      constructor
      · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
        refine ⟨⟨h5 ▸ subset_union_left, fun s hs => ?_, h3⟩, h4, h5⟩
        refine (alg_subset_hull (h3.1 s hs).1 (h2 s hs) (h3.1 s hs).2).trans ?_
        rw [← h5]
        exact (le_sup (f := fun s : Finset α × α => alg_hull sm Λ s.2) hs).trans
          subset_union_right
      · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
        exact ⟨⟨⟨h1.trans hX, fun s hs => (h2 s hs).trans hX, h3⟩, h4⟩, h5⟩
    · intro q hq
      rw [alg_mem_D] at hq
      have hsub : q.1 ∪ q.2.sup Prod.fst ⊆ X :=
        union_subset hq.1.1 (Finset.sup_le fun s hs => hq.1.2.1 s hs)
      have e : Λ \ (q.1 ∪ q.2.sup Prod.fst) = (Λ \ X) ∪ (X \ (q.1 ∪ q.2.sup Prod.fst)) := by
        ext x
        have a := @hsub x
        have b := @hX x
        simp only [mem_sdiff, mem_union] at a ⊢
        tauto
      rw [alg_term, alg_term, e, prod_union]
      · ring
      · rw [Finset.disjoint_left]
        intro x hx hx'
        exact (mem_sdiff.1 hx).2 (mem_sdiff.1 hx').1
  · intro q hq
    simp only [mem_filter, mem_product, mem_powerset, alg_mem_M] at hq
    exact mem_powerset.2 (union_subset hq.1.1 (Finset.sup_le fun s _ => alg_hull_subset _ _))

theorem alg_R_empty (Λ : Finset α) (I : α → R) (K' : Finset α → R)
    (J : α → Finset α → R) : alg_R G sm Λ I K' J ∅ = 1 := by
  have : alg_D G sm Λ ∅ = {(∅, ∅)} := by
    ext q
    rw [alg_mem_D, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, -⟩
      refine Prod.ext (subset_empty.1 h1) (eq_empty_of_forall_notMem fun s hs => ?_)
      have := h2 s hs (h3.1 s hs).2
      simp at this
    · rintro rfl
      simp [alg_Valid, alg_H, alg_far_empty_left]
  rw [alg_R, this, sum_singleton]
  simp [alg_term, alg_ext_empty, alg_val]

/-- `R` is multiplicative over far unions. -/
theorem alg_R_union (hsm : ∀ X, sm X → Conn G X) (Λ : Finset α) (I : α → R)
    (K' : Finset α → R) (J : α → Finset α → R) {X₁ X₂ : Finset α} (hΛ : X₁ ∪ X₂ ⊆ Λ)
    (hf : alg_Far G X₁ X₂) :
    alg_R G sm Λ I K' J (X₁ ∪ X₂) = alg_R G sm Λ I K' J X₁ * alg_R G sm Λ I K' J X₂ := by
  classical
  have hd := hf.disjoint
  rw [Finset.disjoint_left] at hd
  -- the part of the data in one of the two sets
  have part : ∀ (A B : Finset α), A ∪ B = X₁ ∪ X₂ → alg_Far G A B →
      ∀ q ∈ alg_D G sm Λ (X₁ ∪ X₂),
        (q.1 ∩ A, q.2.filter fun s => s.1 ⊆ A) ∈ alg_D G sm Λ A := by
    intro A B hAB hfAB q hq
    rw [← hAB, alg_mem_D] at hq
    rw [← hAB] at hΛ
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hq
    have hin : ∀ s ∈ q.2, Conn G (alg_hull sm Λ s.2) ∧ s.2 ∈ alg_hull sm Λ s.2 := fun s hs =>
      have hsΛ := (h2 s hs).trans hΛ
      ⟨alg_hull_conn hsm (h3.1 s hs).1 hsΛ (h3.1 s hs).2,
        alg_subset_hull (h3.1 s hs).1 hsΛ (h3.1 s hs).2 (h3.1 s hs).2⟩
    have hle : ∀ s ∈ q.2, alg_hull sm Λ s.2 ⊆ A ∪ B := fun s hs => by
      conv_rhs => rw [← h5]
      exact (le_sup (f := fun s : Finset α × α => alg_hull sm Λ s.2) hs).trans subset_union_right
    rw [alg_mem_D]
    refine ⟨⟨inter_subset_right, fun s hs => (mem_filter.1 hs).2,
      fun s hs => h3.1 s (mem_filter.1 hs).1,
      fun s hs t ht => h3.2 s (mem_filter.1 hs).1 t (mem_filter.1 ht).1⟩,
      h4.mono inter_subset_left (sup_mono (filter_subset _ _)), ?_⟩
    ext x
    simp only [mem_union, mem_inter, alg_H, mem_sup, mem_filter]
    constructor
    · rintro (h | ⟨s, ⟨hs, hsA⟩, hx⟩)
      · exact h.2
      · rcases alg_conn_split hfAB (hin s hs).1 (hle s hs) with h | h
        · exact h hx
        · exact absurd rfl (hfAB _ (hsA (h3.1 s hs).2) _ (h (hin s hs).2)).1
    · intro hx
      have : x ∈ q.1 ∪ alg_H sm Λ q.2 := by rw [h5]; exact mem_union_left _ hx
      rcases mem_union.1 this with h | h
      · exact Or.inl ⟨h, hx⟩
      · obtain ⟨s, hs, hxs⟩ := mem_sup.1 h
        refine Or.inr ⟨s, ⟨hs, ?_⟩, hxs⟩
        rcases alg_conn_split hfAB (hin s hs).1 (hle s hs) with h | h
        · exact (alg_subset_hull (h3.1 s hs).1 ((h2 s hs).trans hΛ) (h3.1 s hs).2).trans h
        · exact absurd rfl (hfAB _ hx _ (h hxs)).1
  rw [alg_R, alg_R, alg_R, sum_mul_sum, ← sum_product']
  symm
  refine sum_bij' (fun p _ => (p.1.1 ∪ p.2.1, p.1.2 ∪ p.2.2))
    (fun q _ => ((q.1 ∩ X₁, q.2.filter fun s => s.1 ⊆ X₁),
      (q.1 ∩ X₂, q.2.filter fun s => s.1 ⊆ X₂))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨Y, S⟩, ⟨Y', S'⟩⟩ hp
    simp only [mem_product, alg_mem_D] at hp
    obtain ⟨⟨⟨a1, a2, a3⟩, a4, a5⟩, ⟨⟨b1, b2, b3⟩, b4, b5⟩⟩ := hp
    rw [alg_mem_D]
    refine ⟨⟨union_subset_union a1 b1, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro s hs
      rcases mem_union.1 hs with h | h
      · exact (a2 s h).trans subset_union_left
      · exact (b2 s h).trans subset_union_right
    · intro s hs
      rcases mem_union.1 hs with h | h
      · exact a3.1 s h
      · exact b3.1 s h
    · intro s hs t ht hne
      rcases mem_union.1 hs with h | h <;> rcases mem_union.1 ht with h' | h'
      · exact a3.2 s h t h' hne
      · exact hf.mono (a2 s h) (b2 t h')
      · exact (hf.mono (a2 t h') (b2 s h)).symm
      · exact b3.2 s h t h' hne
    · have e1 : S.sup Prod.fst ⊆ X₁ := Finset.sup_le fun s hs => a2 s hs
      have e2 : S'.sup Prod.fst ⊆ X₂ := Finset.sup_le fun s hs => b2 s hs
      intro x hx y hy
      simp only [sup_union] at hy
      rcases mem_union.1 hx with h | h <;> rcases mem_union.1 hy with h' | h'
      · exact a4 x h y h'
      · exact hf x (a1 h) y (e2 h')
      · exact hf.symm x (b1 h) y (e1 h')
      · exact b4 x h y h'
    · rw [alg_H, sup_union]
      change Y ∪ Y' ∪ (alg_H sm Λ S ∪ alg_H sm Λ S') = _
      rw [union_union_union_comm, a5, b5]
  · intro q hq
    exact mem_product.2 ⟨part X₁ X₂ rfl hf q hq, part X₂ X₁ (union_comm _ _) hf.symm q hq⟩
  · rintro ⟨⟨Y, S⟩, ⟨Y', S'⟩⟩ hp
    simp only [mem_product, alg_mem_D] at hp
    obtain ⟨⟨⟨a1, a2, a3⟩, -⟩, ⟨⟨b1, b2, b3⟩, -⟩⟩ := hp
    simp only [Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · ext x
      have := @a1 x; have := @b1 x; have := @hd x
      simp only [mem_inter, mem_union]; tauto
    · ext s
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd (b2 s h (b3.1 s h).2) (hd (h' (b3.1 s h).2))
      · exact fun h => ⟨Or.inl h, a2 s h⟩
    · ext x
      have := @a1 x; have := @b1 x; have := @hd x
      simp only [mem_inter, mem_union]; tauto
    · ext s
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd (h' (a3.1 s h).2) (hd (a2 s h (a3.1 s h).2))
        · exact h
      · exact fun h => ⟨Or.inr h, b2 s h⟩
  · rintro ⟨Y, S⟩ hq
    rw [alg_mem_D] at hq
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hq
    simp only [Prod.mk.injEq]
    refine ⟨by rw [← inter_union_distrib_left, inter_eq_left.2 h1], ?_⟩
    ext s
    simp only [mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases alg_conn_split hf (hsm _ (h3.1 s h).1) (h2 s h) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  · rintro ⟨⟨Y, S⟩, ⟨Y', S'⟩⟩ hp
    simp only [mem_product, alg_mem_D] at hp
    obtain ⟨⟨⟨a1, a2, a3⟩, -⟩, ⟨⟨b1, b2, b3⟩, -⟩⟩ := hp
    have e1 : S.sup Prod.fst ⊆ X₁ := Finset.sup_le fun s hs => a2 s hs
    have e2 : S'.sup Prod.fst ⊆ X₂ := Finset.sup_le fun s hs => b2 s hs
    have hSS : Disjoint S S' := by
      rw [Finset.disjoint_left]
      intro s hs hs'
      exact hd (a2 s hs (a3.1 s hs).2) (b2 s hs' (b3.1 s hs').2)
    have e : (X₁ ∪ X₂) \ (Y ∪ Y' ∪ (S.sup Prod.fst ∪ S'.sup Prod.fst))
        = (X₁ \ (Y ∪ S.sup Prod.fst)) ∪ (X₂ \ (Y' ∪ S'.sup Prod.fst)) := by
      ext x
      have := @a1 x; have := @b1 x; have := @hd x; have := @e1 x; have := @e2 x
      simp only [mem_sdiff, mem_union]; tauto
    simp only [alg_term, alg_val, sup_union]
    rw [e, prod_union (hf.disjoint.mono sdiff_subset sdiff_subset),
      alg_ext_union K' (hf.mono a1 b1), prod_union hSS]
    ring

open Classical in
/-- Formula (2) in terms of the data. -/
theorem alg_Rp_eq (hsm : ∀ X, sm X → Conn G X) (Λ : Finset α) (I : α → R)
    (K : Finset α → R) (J : α → Finset α → R) (X : Finset α) :
    alg_Rp G sm Λ I K J X = ∑ q ∈ (alg_D G sm Λ X).filter
      (fun q => ¬ (q.1 = ∅ ∧ q.2.card ≤ 1)),
        alg_term G I (fun W => K W - alg_J sm I J W) J X q := by
  have h : (alg_D G sm Λ X).filter (fun q => ¬ (q.1 = ∅ ∧ q.2.card ≤ 1))
      = ((X.powerset ×ˢ alg_M G sm X).filter fun q => alg_Far G q.1 (q.2.sup Prod.fst)).filter
        fun q => q.1 ∪ alg_H sm Λ q.2 = X ∧ ¬ (q.1 = ∅ ∧ q.2.card ≤ 1) := by
    rw [alg_D, filter_filter, filter_filter]
    exact filter_congr fun q _ => by tauto
  rw [h, sum_filter, sum_filter, sum_product, alg_Rp]
  refine sum_congr rfl fun Y _ => ?_
  rw [← sum_filter, ← alg_sum_choice hsm X (fun Z => alg_Far G Y Z)
    (fun S => if Y ∪ alg_H sm Λ S = X ∧ ¬ (Y = ∅ ∧ S.card ≤ 1) then
      alg_term G I (fun W => K W - alg_J sm I J W) J X (Y, S) else 0)]
  refine sum_congr rfl fun Z _ => sum_congr rfl fun b _ => ?_
  have h1 : alg_H sm Λ (alg_graph (comps G Z) b)
      = (comps G Z).attach.sup (fun z => alg_hull sm Λ (b z.1 z.2)) := by
    rw [alg_H, alg_graph, sup_image]; rfl
  have h2 : (alg_graph (comps G Z) b).card = (comps G Z).card := by
    rw [alg_graph, card_image_of_injective _ (alg_graph_inj _ b), card_attach]
  simp only [h1, h2, alg_term, alg_val_graph, alg_graph_fst, alg_sup_comps]

open Classical in
/-- For connected `X` the excluded terms add up to zero. -/
theorem alg_R_eq_Rp (hsm : ∀ X, sm X → Conn G X) (Λ : Finset α) (I : α → R)
    (K : Finset α → R) (J : α → Finset α → R)
    (hJ : ∀ b ∈ Λ, ∑ X ∈ Λ.powerset.filter (fun X => sm X ∧ b ∈ X), J b X = 0)
    {X : Finset α} (hX : X ⊆ Λ) (hne : X.Nonempty) :
    alg_R G sm Λ I (fun W => K W - alg_J sm I J W) J X = alg_Rp G sm Λ I K J X := by
  rw [alg_Rp_eq hsm, alg_R, ← sum_filter_add_sum_filter_not (alg_D G sm Λ X)
    (fun q => q.1 = ∅ ∧ q.2.card ≤ 1), add_eq_right]
  set P := (X ×ˢ X.powerset).filter fun p => alg_hull sm Λ p.1 = X ∧ sm p.2 ∧ p.1 ∈ p.2 with hP
  have himg : (alg_D G sm Λ X).filter (fun q => q.1 = ∅ ∧ q.2.card ≤ 1)
      = P.image fun p => ((∅ : Finset α), {(p.2, p.1)}) := by
    ext ⟨Y, S⟩
    simp only [mem_filter, alg_mem_D, mem_image, hP, mem_product, mem_powerset, Prod.exists,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨-, h2, h3⟩, -, h5⟩, rfl, hc⟩
      rw [empty_union] at h5
      rcases S.eq_empty_or_nonempty with rfl | hS
      · exact absurd h5.symm (by simpa [alg_H] using hne.ne_empty)
      · obtain ⟨⟨Z, b⟩, rfl⟩ := card_eq_one.1 (le_antisymm hc hS.card_pos)
        have a := h3.1 (Z, b) (mem_singleton_self _)
        have a2 := h2 (Z, b) (mem_singleton_self _)
        refine ⟨b, Z, ⟨⟨a2 a.2, a2⟩, ?_, a⟩, rfl, rfl⟩
        simpa [alg_H] using h5
    · rintro ⟨b, Z, ⟨⟨hb, hZ⟩, h1, h2, h3⟩, rfl, rfl⟩
      refine ⟨⟨⟨empty_subset _, by simpa using hZ, by simpa using ⟨h2, h3⟩, by simp⟩,
        alg_far_empty_left _, by simpa [alg_H] using h1⟩, rfl, by simp⟩
  rw [himg, sum_image]
  · have hterm : ∀ p ∈ P, alg_term G I (fun W => K W - alg_J sm I J W) J X
        ((∅ : Finset α), {(p.2, p.1)}) = (∏ c ∈ X, I c) * J p.1 p.2 := by
      intro p hp
      simp only [hP, mem_filter, mem_product, mem_powerset] at hp
      simp only [alg_term, alg_val, sup_singleton, prod_singleton, empty_union, alg_ext_empty,
        mul_one]
      rw [← mul_assoc, prod_sdiff hp.1.2]
    rw [sum_congr rfl hterm, hP, sum_filter, sum_product]
    refine sum_eq_zero fun b hb => ?_
    by_cases hh : alg_hull sm Λ b = X
    · simp only [hh, true_and]
      rw [← sum_filter, ← mul_sum]
      have : X.powerset.filter (fun Z => sm Z ∧ b ∈ Z)
          = Λ.powerset.filter (fun Z => sm Z ∧ b ∈ Z) := by
        ext Z
        simp only [mem_filter, mem_powerset]
        exact ⟨fun h => ⟨h.1.trans hX, h.2⟩,
          fun h => ⟨hh ▸ alg_subset_hull h.2.1 h.1 h.2.2, h.2⟩⟩
      rw [this, hJ b (hX hb), mul_zero]
    · simp [hh]
  · rintro ⟨b, Z⟩ _ ⟨b', Z'⟩ _ h
    simp only [Prod.mk.injEq, singleton_inj, true_and] at h
    exact Prod.ext h.2 h.1

open Classical in
/-- **Lemma 3 (reapportioning).** `(I ∘ K)(Λ) = (I ∘ Rp)(Λ)`. -/
theorem alg_circ_Rp (hsm : ∀ X, sm X → Conn G X) (Λ : Finset α) (I : α → R)
    (K : Finset α → R) (J : α → Finset α → R)
    (hJ : ∀ b ∈ Λ, ∑ X ∈ Λ.powerset.filter (fun X => sm X ∧ b ∈ X), J b X = 0) :
    circ G I K Λ = circ G I (alg_Rp G sm Λ I K J) Λ := by
  rw [alg_circ_sort hsm Λ I K J, circ]
  refine sum_congr rfl fun X hX => ?_
  rw [mem_powerset] at hX
  rw [alg_eq_ext_of_mul (G := G) (alg_R_empty Λ I _ J)
    (fun X₁ X₂ h hf => alg_R_union hsm Λ I _ J h hf) hX]
  congr 1
  exact alg_ext_congr fun Y hY hc =>
    alg_R_eq_Rp hsm Λ I K J hJ (hY.trans hX) (alg_Conn.nonempty hc)

open Classical in
/-- Lemma 3 for small polymers as in the text: connected, at most 16 blocks. -/
theorem alg_circ_Rp_small (Λ : Finset α) (I : α → R) (K : Finset α → R) (J : α → Finset α → R)
    (hJ : ∀ b ∈ Λ, ∑ X ∈ Λ.powerset.filter (fun X => Small G X ∧ b ∈ X), J b X = 0) :
    circ G I K Λ = circ G I (alg_Rp G (Small G) Λ I K J) Λ :=
  alg_circ_Rp (fun _ h => h.1) Λ I K J hJ

open Classical in
/-- Lemma 3 as in the text: a finite graph, `Λ` the set of all its blocks, no restriction. -/
theorem alg_circ_Rp_univ [Fintype α] (I : α → R) (K : Finset α → R) (J : α → Finset α → R)
    (hJ : ∀ b, ∑ X ∈ univ.filter (fun X : Finset α => Small G X ∧ b ∈ X), J b X = 0) :
    circ G I K univ = circ G I (alg_Rp G (Small G) univ I K J) univ :=
  alg_circ_Rp_small univ I K J fun b _ => by rw [powerset_univ]; exact hJ b

end ring

end Rg
