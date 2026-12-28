import FixedCoupling.RgPoly

/-!
# Components of polymers and the algebra of the product `∘`

Source: `notes/t6_combinatorics.md`, Lemma 2 (a), (b), (c) (Lemma E.1 of [P]); the identities are
also in `notes/small_coupling_revised.tex`, Section "Notation, and seven auxiliary results" and
the last sentence of (T6)(b).

* `alg_circ_union`  is Lemma 2 (a);  `alg_circ_eq_ext` is its second sentence;
* `alg_circ_sub`    is Lemma 2 (b);  `alg_circ_sub_restrict` is the remark on the restriction
  to connected polymers;
* `alg_ext_add`     is Lemma 2 (c).

How the formal statements differ from the text:
* blocks are the vertices of an arbitrary simple graph `G` (touching = adjacent), not only blocks
  of a torus or of `ℤ⁴`; polymers are arbitrary finite sets of vertices. The text is the case where
  `G` joins two different blocks at sup distance one;
* "no block of `X₁` touches `X₂`" includes in the text that they have no common block, because a
  block touches itself. A graph has no loops, so `alg_Far` says both things separately;
* values lie in an arbitrary commutative ring (in (a) and (c) a commutative semiring);
* `K` is a function on all finite sets, but only its values on connected ones enter
  (`alg_ext_congr`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Rg

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

/-- No block of `X` equals or touches a block of `Y`. -/
def alg_Far (G : SimpleGraph α) (X Y : Finset α) : Prop := ∀ x ∈ X, ∀ y ∈ Y, x ≠ y ∧ ¬ G.Adj x y

theorem alg_Far.symm {X Y : Finset α} (h : alg_Far G X Y) : alg_Far G Y X :=
  fun y hy x hx => ⟨(h x hx y hy).1.symm, fun e => (h x hx y hy).2 e.symm⟩

theorem alg_Far.mono {X Y X' Y' : Finset α} (h : alg_Far G X Y) (hX : X' ⊆ X) (hY : Y' ⊆ Y) :
    alg_Far G X' Y' := fun x hx y hy => h x (hX hx) y (hY hy)

theorem alg_Far.disjoint {X Y : Finset α} (h : alg_Far G X Y) : Disjoint X Y :=
  Finset.disjoint_left.2 fun x hx hy => (h x hx x hy).1 rfl

theorem alg_far_empty_left (Y : Finset α) : alg_Far G ∅ Y := fun x hx => by simp at hx

theorem alg_far_empty_right (Y : Finset α) : alg_Far G Y ∅ := fun x _ y hy => by simp at hy

/-- Connectedness in terms of subsets only: no proper non-empty part is separated. -/
theorem alg_conn_iff (X : Finset α) :
    Conn G X ↔ X.Nonempty ∧ ∀ S ⊆ X, S.Nonempty → Sep G X S → S = X := by
  classical
  constructor
  · intro h
    have hne : X.Nonempty := by
      obtain ⟨⟨x, hx⟩⟩ := h.nonempty
      exact ⟨x, hx⟩
    refine ⟨hne, fun S hS ⟨s, hs⟩ hsep => Finset.Subset.antisymm hS fun x hx => ?_⟩
    obtain ⟨w⟩ := h.preconnected ⟨s, hS hs⟩ ⟨x, hx⟩
    have key : ∀ (u v : (X : Set α)), (G.induce (X : Set α)).Walk u v → (u : α) ∈ S →
        (v : α) ∈ S := by
      intro u v w
      induction w with
      | nil => exact id
      | cons hadj _ ih =>
        intro hu
        refine ih ?_
        by_contra hn
        exact hsep _ hu _ (Finset.mem_coe.1 (Subtype.property _)) hn hadj
    exact key _ _ w hs
  · rintro ⟨⟨x, hx⟩, h⟩
    have : Nonempty (X : Set α) := ⟨⟨x, hx⟩⟩
    have key : ∀ u v : (X : Set α), (G.induce (X : Set α)).Reachable u v := by
      intro u v
      let S : Finset α := X.filter fun y => ∃ hy : y ∈ (X : Set α),
        (G.induce (X : Set α)).Reachable u ⟨y, hy⟩
      have hS : S = X := by
        refine h S (Finset.filter_subset _ _) ⟨u, ?_⟩ ?_
        · exact Finset.mem_filter.2 ⟨u.2, u.2, SimpleGraph.Reachable.refl _⟩
        · intro a ha b hb hbS hab
          obtain ⟨_, haX, hr⟩ := Finset.mem_filter.1 ha
          refine hbS (Finset.mem_filter.2 ⟨hb, hb, hr.trans ?_⟩)
          exact SimpleGraph.Adj.reachable (by simpa using hab)
      have hv : (v : α) ∈ S := by rw [hS]; exact v.2
      obtain ⟨_, _, hr⟩ := Finset.mem_filter.1 hv
      exact hr
    exact ⟨key⟩

theorem alg_mem_comps {X Y : Finset α} : Y ∈ comps G X ↔ Y ⊆ X ∧ Conn G Y ∧ Sep G X Y := by
  classical
  simp [comps]

theorem alg_Conn.nonempty {X : Finset α} (h : Conn G X) : X.Nonempty := ((alg_conn_iff X).1 h).1

theorem alg_conn_singleton (b : α) : Conn G {b} := by
  rw [alg_conn_iff]
  refine ⟨Finset.singleton_nonempty b, fun S hS hne _ => ?_⟩
  exact (Finset.subset_singleton_iff.1 hS).resolve_left hne.ne_empty

/-- Every block lies in a component. -/
theorem alg_exists_comp {X : Finset α} {x : α} (hx : x ∈ X) : ∃ Y ∈ comps G X, x ∈ Y := by
  classical
  let F := X.powerset.filter fun S => x ∈ S ∧ Sep G X S
  have hF : F.Nonempty := ⟨X, by
    simp only [F, mem_filter, mem_powerset]
    exact ⟨Subset.rfl, hx, fun _ _ y hy hn => absurd hy hn⟩⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image F Finset.card hF
  simp only [F, mem_filter, mem_powerset] at hS hmin
  obtain ⟨hSX, hxS, hsep⟩ := hS
  refine ⟨S, alg_mem_comps.2 ⟨hSX, (alg_conn_iff S).2 ⟨⟨x, hxS⟩, fun T hT hTne hTs => ?_⟩, hsep⟩, hxS⟩
  have h1 : Sep G X T := fun a ha b hb hbT hab => by
    by_cases hbS : b ∈ S
    · exact hTs a ha b hbS hbT hab
    · exact hsep a (hT ha) b hb hbS hab
  have h2 : Sep G X (S \ T) := fun a ha b hb hbT hab => by
    rw [mem_sdiff] at ha hbT
    by_cases hbS : b ∈ S
    · have hbT' : b ∈ T := by by_contra hc; exact hbT ⟨hbS, hc⟩
      exact hTs b hbT' a ha.1 ha.2 hab.symm
    · exact hsep a ha.1 b hb hbS hab
  by_cases hxT : x ∈ T
  · exact Finset.eq_of_subset_of_card_le hT (hmin T ⟨hT.trans hSX, hxT, h1⟩)
  · exfalso
    have h3 := hmin (S \ T) ⟨sdiff_subset.trans hSX, mem_sdiff.2 ⟨hxS, hxT⟩, h2⟩
    have h4 : S \ T = S := Finset.eq_of_subset_of_card_le sdiff_subset h3
    obtain ⟨t, ht⟩ := hTne
    have : t ∈ S \ T := by rw [h4]; exact hT ht
    exact (mem_sdiff.1 this).2 ht

/-- A connected part of `X` that meets a separated part lies in it. -/
theorem alg_conn_subset {X S Y : Finset α} (hY : Conn G Y) (hYX : Y ⊆ X) (hS : Sep G X S)
    (h : (Y ∩ S).Nonempty) : Y ⊆ S := by
  have := ((alg_conn_iff Y).1 hY).2 (Y ∩ S) inter_subset_left h (fun a ha b hb hn hab => by
    rw [mem_inter] at ha hn
    exact hS a ha.2 b (hYX hb) (fun hc => hn ⟨hb, hc⟩) hab)
  rw [← this]; exact inter_subset_right

theorem alg_comps_eq_of_inter {X Y Y' : Finset α} (h : Y ∈ comps G X) (h' : Y' ∈ comps G X)
    (hne : (Y ∩ Y').Nonempty) : Y = Y' := by
  obtain ⟨a, b, c⟩ := alg_mem_comps.1 h
  obtain ⟨a', b', c'⟩ := alg_mem_comps.1 h'
  exact Subset.antisymm (alg_conn_subset b a c' hne)
    (alg_conn_subset b' a' c (by rwa [inter_comm]))

/-- Two different components are far. -/
theorem alg_comps_far {X Y Y' : Finset α} (h : Y ∈ comps G X) (h' : Y' ∈ comps G X)
    (hne : Y ≠ Y') : alg_Far G Y Y' := by
  have hd : ∀ x ∈ Y, x ∉ Y' := fun x hx hx' =>
    hne (alg_comps_eq_of_inter h h' ⟨x, mem_inter.2 ⟨hx, hx'⟩⟩)
  intro x hx y hy
  refine ⟨fun e => hd x hx (e ▸ hy), (alg_mem_comps.1 h).2.2 x hx y ((alg_mem_comps.1 h').1 hy)
    fun hc => hd y hc hy⟩

theorem alg_sup_comps (X : Finset α) : (comps G X).sup id = X := by
  ext x
  simp only [mem_sup, id]
  exact ⟨fun ⟨Y, hY, hx⟩ => (alg_mem_comps.1 hY).1 hx, fun hx => alg_exists_comp hx⟩

theorem alg_comps_empty : comps G (∅ : Finset α) = ∅ := by
  ext Y
  simp only [alg_mem_comps, notMem_empty, iff_false]
  rintro ⟨h, hc, _⟩
  exact (alg_Conn.nonempty hc).ne_empty (subset_empty.1 h)

/-- A family of connected, mutually far polymers is the family of components of its union. -/
theorem alg_comps_sup {S : Finset (Finset α)} (hc : ∀ Y ∈ S, Conn G Y)
    (hf : ∀ Y ∈ S, ∀ Y' ∈ S, Y ≠ Y' → alg_Far G Y Y') : comps G (S.sup id) = S := by
  have hsub : ∀ Y ∈ S, Y ∈ comps G (S.sup id) := fun Y hY =>
    alg_mem_comps.2 ⟨le_sup (f := id) hY, hc Y hY, fun x hx y hy hn => by
      obtain ⟨Y', hY', hy'⟩ := mem_sup.1 hy
      exact (hf Y hY Y' hY' (fun e => hn (e ▸ hy')) x hx y hy').2⟩
  refine Subset.antisymm (fun Y hY => ?_) hsub
  obtain ⟨y, hy⟩ := alg_Conn.nonempty (alg_mem_comps.1 hY).2.1
  obtain ⟨Y', hY', hy'⟩ := mem_sup.1 ((alg_mem_comps.1 hY).1 hy)
  rw [alg_comps_eq_of_inter hY (hsub Y' hY') ⟨y, mem_inter.2 ⟨hy, hy'⟩⟩]
  exact hY'

theorem alg_comps_conn {X : Finset α} (h : Conn G X) : comps G X = {X} := by
  have := alg_comps_sup (G := G) (S := {X}) (by simpa using h)
    (by simp only [mem_singleton]; rintro _ rfl _ rfl h; exact absurd rfl h)
  simpa using this

theorem alg_comps_union {X₁ X₂ : Finset α} (h : alg_Far G X₁ X₂) :
    comps G (X₁ ∪ X₂) = comps G X₁ ∪ comps G X₂ := by
  have := alg_comps_sup (G := G) (S := comps G X₁ ∪ comps G X₂)
    (fun Y hY => (mem_union.1 hY).elim (fun h => (alg_mem_comps.1 h).2.1)
      fun h => (alg_mem_comps.1 h).2.1) (by
    intro Y hY Y' hY' hne
    rcases mem_union.1 hY with h1 | h1 <;> rcases mem_union.1 hY' with h2 | h2
    · exact alg_comps_far h1 h2 hne
    · exact h.mono (alg_mem_comps.1 h1).1 (alg_mem_comps.1 h2).1
    · exact (h.mono (alg_mem_comps.1 h2).1 (alg_mem_comps.1 h1).1).symm
    · exact alg_comps_far h1 h2 hne)
  rwa [sup_union, alg_sup_comps, alg_sup_comps] at this

theorem alg_comps_disjoint {X₁ X₂ : Finset α} (h : alg_Far G X₁ X₂) :
    Disjoint (comps G X₁) (comps G X₂) := by
  rw [Finset.disjoint_left]
  intro Y h1 h2
  obtain ⟨y, hy⟩ := alg_Conn.nonempty (alg_mem_comps.1 h1).2.1
  exact (h y ((alg_mem_comps.1 h1).1 hy) y ((alg_mem_comps.1 h2).1 hy)).1 rfl

/-- A connected polymer inside a union of two far ones lies in one of them. -/
theorem alg_conn_split {X₁ X₂ Y : Finset α} (h : alg_Far G X₁ X₂) (hY : Conn G Y)
    (hsub : Y ⊆ X₁ ∪ X₂) : Y ⊆ X₁ ∨ Y ⊆ X₂ := by
  obtain ⟨y, hy⟩ := alg_Conn.nonempty hY
  rcases mem_union.1 (hsub hy) with h1 | h1
  · refine Or.inl (alg_conn_subset hY hsub (fun a ha b hb hn => ?_) ⟨y, mem_inter.2 ⟨hy, h1⟩⟩)
    exact (h a ha b ((mem_union.1 hb).resolve_left hn)).2
  · refine Or.inr (alg_conn_subset hY hsub (fun a ha b hb hn => ?_) ⟨y, mem_inter.2 ⟨hy, h1⟩⟩)
    exact (h.symm a ha b ((mem_union.1 hb).resolve_right hn)).2

/-- A union of connected polymers with a common block is connected. -/
theorem alg_conn_sup {S : Finset (Finset α)} (hne : S.Nonempty) (b : α)
    (h : ∀ Y ∈ S, Conn G Y ∧ b ∈ Y) : Conn G (S.sup id) := by
  obtain ⟨Y₀, hY₀⟩ := hne
  have hb : b ∈ S.sup id := mem_sup.2 ⟨Y₀, hY₀, (h Y₀ hY₀).2⟩
  refine (alg_conn_iff _).2 ⟨⟨b, hb⟩, fun T hT ⟨t, ht⟩ hs => ?_⟩
  obtain ⟨Y₁, hY₁, ht₁⟩ := mem_sup.1 (hT ht)
  have hbT : b ∈ T := alg_conn_subset (h Y₁ hY₁).1 (le_sup (f := id) hY₁) hs
    ⟨t, mem_inter.2 ⟨ht₁, ht⟩⟩ (h Y₁ hY₁).2
  refine Subset.antisymm hT fun x hx => ?_
  obtain ⟨Y, hY, hxY⟩ := mem_sup.1 hx
  exact alg_conn_subset (h Y hY).1 (le_sup (f := id) hY) hs
    ⟨b, mem_inter.2 ⟨(h Y hY).2, hbT⟩⟩ hxY

/-! ### `K^[X]` -/

section semiring
variable {R : Type*}

theorem alg_ext_congr [CommMonoid R] {K K' : Finset α → R} {X : Finset α}
    (h : ∀ Y ⊆ X, Conn G Y → K Y = K' Y) : ext G K X = ext G K' X :=
  prod_congr rfl fun Y hY => h Y (alg_mem_comps.1 hY).1 (alg_mem_comps.1 hY).2.1

theorem alg_ext_empty [CommMonoid R] (K : Finset α → R) : ext G K ∅ = 1 := by
  simp [ext, alg_comps_empty]

theorem alg_ext_conn [CommMonoid R] (K : Finset α → R) {X : Finset α} (h : Conn G X) :
    ext G K X = K X := by simp [ext, alg_comps_conn h]

theorem alg_ext_union [CommMonoid R] (K : Finset α → R) {X₁ X₂ : Finset α}
    (h : alg_Far G X₁ X₂) : ext G K (X₁ ∪ X₂) = ext G K X₁ * ext G K X₂ := by
  rw [ext, alg_comps_union h, prod_union (alg_comps_disjoint h)]; rfl

/-- A function that is multiplicative over far unions is the product of its values on the
components. -/
theorem alg_eq_ext_of_mul [CommMonoid R] {F : Finset α → R} (h0 : F ∅ = 1) {Λ : Finset α}
    (hm : ∀ X₁ X₂, X₁ ∪ X₂ ⊆ Λ → alg_Far G X₁ X₂ → F (X₁ ∪ X₂) = F X₁ * F X₂)
    {X : Finset α} (hX : X ⊆ Λ) : F X = ext G F X := by
  have key : ∀ S ⊆ comps G X, F (S.sup id) = ∏ Y ∈ S, F Y := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using h0
    | insert Y S hY ih =>
      intro hS
      have hS' : S ⊆ comps G X := (subset_insert _ _).trans hS
      rw [prod_insert hY, sup_insert, ← ih hS']
      refine hm Y (S.sup id) ?_ ?_
      · refine union_subset ((alg_mem_comps.1 (hS (mem_insert_self _ _))).1.trans hX) ?_
        exact (Finset.sup_le fun Z hZ => (alg_mem_comps.1 (hS' hZ)).1).trans hX
      · intro x hx y hy
        obtain ⟨Z, hZ, hyZ⟩ := mem_sup.1 hy
        exact alg_comps_far (hS (mem_insert_self _ _)) (hS' hZ) (fun e => hY (e ▸ hZ)) x hx y hyZ
  have := key _ Subset.rfl
  rwa [alg_sup_comps] at this

/-- **Lemma 2 (a).** -/
theorem alg_circ_union [CommSemiring R] (I : α → R) (K : Finset α → R) {X₁ X₂ : Finset α}
    (h : alg_Far G X₁ X₂) : circ G I K (X₁ ∪ X₂) = circ G I K X₁ * circ G I K X₂ := by
  have hd := h.disjoint
  rw [circ, circ, circ, sum_mul_sum, ← sum_product']
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun Y _ => (Y ∩ X₁, Y ∩ X₂)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, mem_powerset] at hp ⊢
    exact union_subset_union hp.1 hp.2
  · intro Y _
    simp only [mem_product, mem_powerset]
    exact ⟨inter_subset_right, inter_subset_right⟩
  · rintro ⟨A, B⟩ hp
    simp only [mem_product, mem_powerset] at hp
    rw [Finset.disjoint_left] at hd
    simp only [Prod.mk.injEq]
    constructor <;> ext x <;> simp only [mem_inter, mem_union] <;>
      have h1 := @hp.1 x <;> have h2 := @hp.2 x <;> have h3 := @hd x <;> tauto
  · intro Y hY
    rw [mem_powerset] at hY
    rw [← inter_union_distrib_left, inter_eq_left.2 hY]
  · rintro ⟨A, B⟩ hp
    simp only [mem_product, mem_powerset] at hp
    have e : (X₁ ∪ X₂) \ (A ∪ B) = (X₁ \ A) ∪ (X₂ \ B) := by
      rw [Finset.disjoint_left] at hd
      ext x
      simp only [mem_sdiff, mem_union]
      have h1 := @hp.1 x; have h2 := @hp.2 x; have h3 := @hd x; tauto
    simp only
    rw [e, prod_union (hd.mono sdiff_subset sdiff_subset),
      alg_ext_union K (h.mono hp.1 hp.2)]
    ring

theorem alg_circ_empty [CommSemiring R] (I : α → R) (K : Finset α → R) : circ G I K ∅ = 1 := by
  simp [circ, alg_ext_empty]

theorem alg_circ_congr [CommSemiring R] {I I' : α → R} {K K' : Finset α → R} {X : Finset α}
    (hI : ∀ b ∈ X, I b = I' b) (h : ∀ Y ⊆ X, Conn G Y → K Y = K' Y) :
    circ G I K X = circ G I' K' X := by
  refine sum_congr rfl fun Y hY => ?_
  rw [mem_powerset] at hY
  rw [alg_ext_congr fun Z hZ => h Z (hZ.trans hY),
    prod_congr rfl fun b hb => hI b (mem_sdiff.1 hb).1]

/-- **Lemma 2 (a), second sentence.** `I ∘ K` is the product of its values on the components. -/
theorem alg_circ_eq_ext [CommSemiring R] (I : α → R) (K : Finset α → R) (X : Finset α) :
    circ G I K X = ext G (circ G I K) X :=
  alg_eq_ext_of_mul (alg_circ_empty I K) (fun _ _ _ h => alg_circ_union I K h) Subset.rfl

/-- `(I + D) ∘ K = I ∘ (D ∘ K)`, without subtraction. -/
theorem alg_circ_add [CommSemiring R] (I D : α → R) (K : Finset α → R) (X : Finset α) :
    circ G (fun b => I b + D b) K X = circ G I (circ G D K) X := by
  have e : circ G I (circ G D K) X
      = ∑ W ∈ X.powerset, ∑ Y ∈ W.powerset,
          (∏ b ∈ X \ W, I b) * ((∏ b ∈ W \ Y, D b) * ext G K Y) := by
    refine sum_congr rfl fun W _ => ?_
    rw [← alg_circ_eq_ext, circ, mul_sum]
  rw [e, sum_comm' (t' := X.powerset) (s' := fun Y => X.powerset.filter (Y ⊆ ·)), circ]
  · refine sum_congr rfl fun Y hY => ?_
    rw [mem_powerset] at hY
    rw [prod_congr rfl fun b _ => add_comm (I b) (D b), prod_add, sum_mul]
    refine sum_bij' (fun S _ => Y ∪ S) (fun W _ => W \ Y) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_powerset, mem_filter] at hS ⊢
      exact ⟨union_subset hY (hS.trans sdiff_subset), subset_union_left⟩
    · intro W hW
      simp only [mem_powerset, mem_filter] at hW ⊢
      exact sdiff_subset_sdiff hW.1 Subset.rfl
    · intro S hS
      rw [mem_powerset] at hS
      ext x
      have := @hS x
      simp only [mem_sdiff, mem_union] at this ⊢
      tauto
    · intro W hW
      simp only [mem_filter] at hW
      exact union_sdiff_of_subset hW.2
    · intro S hS
      rw [mem_powerset] at hS
      have e1 : (Y ∪ S) \ Y = S := by
        ext x
        have := @hS x
        simp only [mem_sdiff, mem_union] at this ⊢
        tauto
      have e2 : (X \ Y) \ S = X \ (Y ∪ S) := by
        ext x; simp only [mem_sdiff, mem_union]; tauto
      rw [e1, e2]; ring
  · intro W Y
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => h.1⟩

/-- **Lemma 2 (c).** The sum over sets `S` of components of `X`; `Y = ⋃ S`. -/
theorem alg_ext_add [CommSemiring R] (K₁ K₂ : Finset α → R) (X : Finset α) :
    ext G (fun Y => K₁ Y + K₂ Y) X
      = ∑ S ∈ (comps G X).powerset, ext G K₁ (X \ S.sup id) * ext G K₂ (S.sup id) := by
  have hsub : ∀ S ⊆ comps G X, comps G (S.sup id) = S := fun S hS =>
    alg_comps_sup (fun Y hY => (alg_mem_comps.1 (hS hY)).2.1)
      fun Y hY Y' hY' hne => alg_comps_far (hS hY) (hS hY') hne
  rw [ext, prod_congr rfl fun b _ => add_comm (K₁ b) (K₂ b), prod_add]
  refine sum_congr rfl fun S hS => ?_
  rw [mem_powerset] at hS
  have e : X \ S.sup id = (comps G X \ S).sup id := by
    ext x
    simp only [mem_sdiff, mem_sup, id]
    constructor
    · rintro ⟨hx, hn⟩
      obtain ⟨Y, hY, hxY⟩ := alg_exists_comp (G := G) hx
      exact ⟨Y, ⟨hY, fun hc => hn ⟨Y, hc, hxY⟩⟩, hxY⟩
    · rintro ⟨Y, ⟨hY, hYS⟩, hxY⟩
      refine ⟨(alg_mem_comps.1 hY).1 hxY, ?_⟩
      rintro ⟨Y', hY', hxY'⟩
      exact hYS (alg_comps_eq_of_inter hY (hS hY') ⟨x, mem_inter.2 ⟨hxY, hxY'⟩⟩ ▸ hY')
  rw [ext, ext, e, hsub _ sdiff_subset, hsub _ hS, mul_comm]

end semiring

/-- **Lemma 2 (b)**, identity (E.3) of [P]. -/
theorem alg_circ_sub {R : Type*} [CommRing R] (I₁ I₂ : α → R) (K : Finset α → R)
    (X : Finset α) :
    circ G I₁ K X = circ G I₂ (circ G (fun b => I₁ b - I₂ b) K) X := by
  rw [← alg_circ_add]; congr 1; funext b; ring

open Classical in
/-- **Lemma 2 (b)** with the inner product first restricted to connected polymers. -/
theorem alg_circ_sub_restrict {R : Type*} [CommRing R] (I₁ I₂ : α → R) (K : Finset α → R)
    (X : Finset α) :
    circ G I₁ K X = circ G I₂
      (fun W => if Conn G W then circ G (fun b => I₁ b - I₂ b) K W else 0) X := by
  rw [alg_circ_sub I₁ I₂]
  exact alg_circ_congr (fun _ _ => rfl) fun Y _ hY => by simp [hY]

end Rg
