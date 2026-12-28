import FixedCoupling.RgStFinal
/-!
# Transport between two tori, part 2: `circ` and `Rp` under a local isomorphism of graphs
`crT_Rp_mem`, `crT_circ_mem`: for a finite set `Y ⊂ ℤ⁴` that is embedded in two tori, the pair of the values of `Rp` (of `circ`) on the images of
`Y` lies in a subring if the pairs of the arguments do.
-/
open Finset
set_option linter.unusedSectionVars false
namespace Rg

section emb
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {G : SimpleGraph α} {G' : SimpleGraph β} (τ : α ↪ β) (hτ : ∀ a b, G'.Adj (τ a) (τ b) ↔ G.Adj a b)
include hτ
theorem crT_Sep (X Y : Finset α) : Sep G' (X.image τ) (Y.image τ) ↔ Sep G X Y := by
  have m : ∀ (S : Finset α) a, τ a ∈ S.image τ ↔ a ∈ S := fun S a => by simp
  constructor
  · intro h x hx y hy hn
    rw [← hτ]; exact h _ ((m Y x).2 hx) _ ((m X y).2 hy) (fun h => hn ((m Y y).1 h))
  · intro h x hx y hy hn
    obtain ⟨x, hx0, rfl⟩ := mem_image.1 hx
    obtain ⟨y, hy0, rfl⟩ := mem_image.1 hy
    rw [hτ]; exact h _ hx0 _ hy0 (fun h => hn ((m Y y).2 h))
theorem crT_Conn (X : Finset α) : Conn G' (X.image τ) ↔ Conn G X := by
  rw [alg_conn_iff, alg_conn_iff, image_nonempty]
  refine and_congr Iff.rfl ⟨fun h S hS hn hs => ?_, fun h S hS hn hs => ?_⟩
  · exact image_injective τ.injective (h _ (image_subset_image hS) (hn.image _) ((crT_Sep τ hτ X S).2 hs))
  · obtain ⟨S, hS', rfl⟩ := subset_image_iff.1 hS
    rw [h S (by exact_mod_cast hS') (image_nonempty.1 hn) ((crT_Sep τ hτ X S).1 hs)]
theorem crT_Small (X : Finset α) : Small G' (X.image τ) ↔ Small G X := by
  rw [Small, Small, crT_Conn τ hτ, card_image_of_injective _ τ.injective]
theorem crT_comps (X : Finset α) : comps G' (X.image τ) = (comps G X).image fun Y => Y.image τ := by
  ext Z
  simp only [alg_mem_comps, mem_image]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨S, hS, rfl⟩ := subset_image_iff.1 h1
    exact ⟨S, ⟨by exact_mod_cast hS, (crT_Conn τ hτ S).1 h2, (crT_Sep τ hτ X S).1 h3⟩, rfl⟩
  · rintro ⟨S, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨image_subset_image h1, (crT_Conn τ hτ S).2 h2, (crT_Sep τ hτ X S).2 h3⟩
variable {R : Type*} [CommRing R]
theorem crT_ext (K : Finset β → R) (X : Finset α) : ext G' K (X.image τ) = ext G (fun Y => K (Y.image τ)) X := by
  rw [ext, crT_comps τ hτ, prod_image fun _ _ _ _ h => image_injective τ.injective h]; rfl
theorem crT_circ (I : β → R) (K : Finset β → R) (X : Finset α) :
    circ G' I K (X.image τ) = circ G (fun b => I (τ b)) (fun Y => K (Y.image τ)) X := by
  unfold circ
  rw [powerset_image, sum_image fun _ _ _ _ h => image_injective τ.injective h]
  refine sum_congr rfl fun Y _ => ?_
  rw [crT_ext τ hτ, ← image_sdiff _ _ τ.injective, prod_image fun _ _ _ _ h => τ.injective h]
omit hτ in
open Classical in
/-- The data of `Rp` with a general function `h` in place of `b^□`. -/
noncomputable def crT_Dt (G : SimpleGraph α) (h : α → Finset α) (X : Finset α) : Finset (Finset α × Finset (Finset α × α)) :=
  (X.powerset ×ˢ alg_M G (Small G) X).filter fun q =>
    (alg_Far G q.1 (q.2.sup Prod.fst) ∧ q.1 ∪ q.2.sup (fun s => h s.2) = X) ∧ ¬ (q.1 = ∅ ∧ q.2.card ≤ 1)
/-- `Rp` under an embedding. -/
theorem crT_Rp (Λ : Finset β) (h : α → Finset α) (I : β → R) (K : Finset β → R) (J : β → Finset β → R) (X : Finset α)
    (hh : ∀ b ∈ X, alg_hull (Small G') Λ (τ b) ⊆ X.image τ ∨ h b ⊆ X → alg_hull (Small G') Λ (τ b) = (h b).image τ) :
    alg_Rp G' (Small G') Λ I K J (X.image τ) = ∑ q ∈ crT_Dt G h X, alg_term G (fun b => I (τ b))
      (fun W => K (W.image τ) - alg_J (Small G) (fun b => I (τ b)) (fun b Y => J (τ b) (Y.image τ)) W) (fun b Y => J (τ b) (Y.image τ)) X q := by
  classical
  have inj := image_injective τ.injective
  have m : ∀ (S : Finset α) a, τ a ∈ S.image τ ↔ a ∈ S := fun S a => by simp
  have sub : ∀ S T : Finset α, S.image τ ⊆ T.image τ ↔ S ⊆ T := fun S T => image_subset_image_iff τ.injective
  have far : ∀ S T : Finset α, alg_Far G' (S.image τ) (T.image τ) ↔ alg_Far G S T := fun S T => by
    constructor
    · intro h x hx y hy
      have := h _ ((m S x).2 hx) _ ((m T y).2 hy)
      exact ⟨fun e => this.1 (e ▸ rfl), fun e => this.2 ((hτ x y).2 e)⟩
    · intro h x hx y hy
      obtain ⟨x, hx0, rfl⟩ := mem_image.1 hx
      obtain ⟨y, hy0, rfl⟩ := mem_image.1 hy
      have := h _ hx0 _ hy0
      exact ⟨fun e => this.1 (τ.injective e), fun e => this.2 ((hτ x y).1 e)⟩
  let e : Finset α × α → Finset β × β := fun s => (s.1.image τ, τ s.2)
  have ei : Function.Injective e := fun s t h => Prod.ext (inj (congrArg Prod.fst h)) (τ.injective (congrArg Prod.snd h))
  have supf : ∀ S : Finset (Finset α × α), (S.image e).sup Prod.fst = (S.sup Prod.fst).image τ := fun S => by
    ext y; simp only [mem_sup, mem_image, exists_exists_and_eq_and, e]
    constructor
    · rintro ⟨s, h1, x, h2, h3⟩; exact ⟨x, ⟨s, h1, h2⟩, h3⟩
    · rintro ⟨x, ⟨s, h1, h2⟩, h3⟩; exact ⟨s, h1, x, h2, h3⟩
  have cov : ∀ S : Finset (Finset α × α), (∀ s ∈ S, s.2 ∈ X) → ∀ Y ⊆ X,
      (Y.image τ ∪ alg_H (Small G') Λ (S.image e) = X.image τ ↔ Y ∪ S.sup (fun s => h s.2) = X) := fun S hS Y hY => by
    have key : (∀ s ∈ S, alg_hull (Small G') Λ (τ s.2) = (h s.2).image τ) → alg_H (Small G') Λ (S.image e) = (S.sup fun s => h s.2).image τ := fun hs => by
      ext y; simp only [alg_H, mem_sup, mem_image, exists_exists_and_eq_and, e]
      constructor
      · rintro ⟨s, h1, h2⟩; rw [hs s h1] at h2; obtain ⟨x, h3, h4⟩ := mem_image.1 h2; exact ⟨x, ⟨s, h1, h3⟩, h4⟩
      · rintro ⟨x, ⟨s, h1, h2⟩, h3⟩; refine ⟨s, h1, ?_⟩; rw [hs s h1]; exact mem_image.2 ⟨x, h2, h3⟩
    constructor
    · intro hU
      have hs : ∀ s ∈ S, alg_hull (Small G') Λ (τ s.2) = (h s.2).image τ := fun s hs => hh _ (hS s hs) (Or.inl (by
        rw [← hU]
        exact (le_sup (f := fun s : Finset β × β => alg_hull (Small G') Λ s.2) (mem_image_of_mem e hs)).trans subset_union_right))
      rw [key hs, ← image_union] at hU; exact inj hU
    · intro hU
      have hs : ∀ s ∈ S, alg_hull (Small G') Λ (τ s.2) = (h s.2).image τ := fun s hs => hh _ (hS s hs) (Or.inr (by
        rw [← hU]; exact (le_sup (f := fun s : Finset α × α => h s.2) hs).trans subset_union_right))
      rw [key hs, ← image_union, hU]
  have val : ∀ S : Finset (Finset α × α), alg_Valid G' (Small G') (S.image e) ↔ alg_Valid G (Small G) S := fun S => by
    simp only [alg_Valid, forall_mem_image, e, crT_Small τ hτ, m, far, ne_eq]
    refine and_congr Iff.rfl (forall₂_congr fun s _ => forall₂_congr fun t _ => ?_)
    rw [show ((s.1.image τ, τ s.2) = (t.1.image τ, τ t.2)) = (e s = e t) from rfl, ei.eq_iff]
  rw [alg_Rp_eq (fun _ h => h.1)]
  symm
  refine sum_nbij (fun q => (q.1.image τ, q.2.image e)) (fun q hq => ?_) (fun q _ q' _ h => ?_) (fun q hq => ?_) fun q _ => ?_
  · simp only [crT_Dt, mem_filter, mem_product, mem_powerset, alg_mem_M] at hq
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hq
    simp only [mem_filter, alg_mem_D, forall_mem_image, supf, far, sub, val, card_image_of_injective _ ei, image_eq_empty]
    exact ⟨⟨⟨h1, fun s hs => (sub _ _).2 (h2 s hs), h3⟩, h4, (cov _ (fun s hs => h2 s hs (h3.1 s hs).2) _ h1).2 h5⟩, h6⟩
  · exact Prod.ext (inj (congrArg Prod.fst h)) (image_injective ei (congrArg Prod.snd h))
  · obtain ⟨A, B⟩ := q
    simp only [coe_filter, Set.mem_ofPred_eq, alg_mem_D] at hq
    obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, h6⟩ := hq
    obtain ⟨A, hA, rfl⟩ := subset_image_iff.1 h1
    obtain ⟨B, hB, rfl⟩ : ∃ C : Finset (Finset α × α), (∀ s ∈ C, s.1 ⊆ X) ∧ C.image e = B := by
      have : B ⊆ (X.powerset ×ˢ X).image e := fun s hs => by
        obtain ⟨T, hT, hT'⟩ := subset_image_iff.1 (h2 s hs)
        have hb := (h3.1 s hs).2
        rw [← hT'] at hb
        obtain ⟨b, hb, hb'⟩ := mem_image.1 hb
        exact mem_image.2 ⟨(T, b), mem_product.2 ⟨mem_powerset.2 (by exact_mod_cast hT), by exact_mod_cast hT hb⟩, Prod.ext hT' hb'⟩
      obtain ⟨C, hC, hC'⟩ := subset_image_iff.1 this
      exact ⟨C, fun s hs => mem_powerset.1 (mem_product.1 (hC hs)).1, hC'⟩
    have hA' : A ⊆ X := by exact_mod_cast hA
    rw [val] at h3; rw [supf, far] at h4
    rw [cov B (fun s hs => hB s hs (h3.1 s hs).2) A hA'] at h5
    refine ⟨(A, B), ?_, rfl⟩
    simp only [crT_Dt, coe_filter, Set.mem_ofPred_eq, mem_product, mem_powerset, alg_mem_M]
    exact ⟨⟨hA', hB, h3⟩, ⟨h4, h5⟩, by simpa only [card_image_of_injective _ ei, image_eq_empty] using h6⟩
  · have hJ : ∀ W, alg_J (Small G') I J (W.image τ) = alg_J (Small G) (fun b => I (τ b)) (fun b Y => J (τ b) (Y.image τ)) W := fun W => by
      simp only [alg_J, crT_Small τ hτ, sum_image fun _ _ _ _ h => τ.injective h, prod_image fun _ _ _ _ h => τ.injective h]
    simp only [alg_term, supf, ← image_union, ← image_sdiff _ _ τ.injective, prod_image fun _ _ _ _ h => τ.injective h,
      crT_ext τ hτ, hJ, alg_val, prod_image fun _ _ _ _ h => ei h, e]
end emb

/-! ### Values in a subring -/
section mem
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {R : Type*} [CommRing R]
theorem crT_ext_mem (S : Subring R) {K : Finset α → R} {X : Finset α} (hK : ∀ W ⊆ X, Conn G W → K W ∈ S) : ext G K X ∈ S :=
  S.prod_mem fun W hW => hK W (alg_mem_comps.1 hW).1 (alg_mem_comps.1 hW).2.1
theorem crT_circ_mem' (S : Subring R) {I : α → R} {K : Finset α → R} {X : Finset α} (hI : ∀ b ∈ X, I b ∈ S) (hK : ∀ W ⊆ X, Conn G W → K W ∈ S) :
    circ G I K X ∈ S :=
  S.sum_mem fun Y hY => S.mul_mem (S.prod_mem fun b hb => hI b (mem_sdiff.1 hb).1) (crT_ext_mem S fun W hW => hK W (hW.trans (mem_powerset.1 hY)))
theorem crT_S_mem (S : Subring R) (h : α → Finset α) {I : α → R} {K : Finset α → R} {J : α → Finset α → R} {X : Finset α} (hI : ∀ b ∈ X, I b ∈ S)
    (hK : ∀ W ⊆ X, Conn G W → K W ∈ S) (hJ : ∀ W ⊆ X, Small G W → ∀ b ∈ W, J b W ∈ S) :
    ∑ q ∈ crT_Dt G h X, alg_term G I (fun W => K W - alg_J (Small G) I J W) J X q ∈ S := by
  classical
  refine S.sum_mem fun q hq => ?_
  simp only [crT_Dt, mem_filter, mem_product, mem_powerset, alg_mem_M] at hq
  obtain ⟨⟨h1, h2, h3⟩, _⟩ := hq
  refine S.mul_mem (S.mul_mem (S.prod_mem fun b hb => hI b (mem_sdiff.1 hb).1) (crT_ext_mem S fun W hW hc => S.sub_mem (hK W (hW.trans h1) hc) ?_))
    (S.prod_mem fun s hs => S.mul_mem (S.prod_mem fun c hc => hI c (h2 s hs hc)) (hJ _ (h2 s hs) (h3.1 s hs).1 _ (h3.1 s hs).2))
  unfold alg_J; split_ifs with hs
  · exact S.sum_mem fun b hb => S.mul_mem (S.prod_mem fun c hc => hI c (h1 (hW hc))) (hJ W (hW.trans h1) hs b hb)
  · exact S.zero_mem
end mem
theorem crT_circ_prod {α R R' : Type*} [DecidableEq α] [CommRing R] [CommRing R'] (G : SimpleGraph α) (I : α → R) (I' : α → R') (K : Finset α → R)
    (K' : Finset α → R') (X : Finset α) : (circ G I K X, circ G I' K' X) = circ G (fun b => (I b, I' b)) (fun W => (K W, K' W)) X :=
  Prod.ext (st_circ_map (RingHom.fst R R') (fun b => (I b, I' b)) (fun W => (K W, K' W)) X)
    (st_circ_map (RingHom.snd R R') (fun b => (I b, I' b)) (fun W => (K W, K' W)) X)
theorem crT_term_map {α R S : Type*} [DecidableEq α] [CommRing R] [CommRing S] (f : R →+* S) (G : SimpleGraph α) (I : α → R) (K : Finset α → R)
    (J : α → Finset α → R) (X : Finset α) (q) : alg_term G (fun b => f (I b)) (fun W => f (K W) - alg_J (Small G) (fun b => f (I b)) (fun b W => f (J b W)) W)
      (fun b W => f (J b W)) X q = f (alg_term G I (fun W => K W - alg_J (Small G) I J W) J X q) := by
  simp only [alg_term, alg_val, map_mul, map_prod, ← st_ext_map, map_sub, st_J_map]
end Rg
