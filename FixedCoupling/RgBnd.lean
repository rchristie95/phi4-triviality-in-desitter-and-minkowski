import FixedCoupling.RgPoly

/-!
# Bound of the product `∘` (T6 note, Lemma 4; `small_coupling_revised.tex`, (T6)(c))

Main results.
* `Rg.bnd_lemma4_first`: the first claim of Lemma 4.
* `Rg.bnd_lemma4_second`: the second claim, with the power `3/2` of `α`.
* Facts on components, also used in `RgBnd2`, `RgBnd3`: `Rg.bnd_exists_comp`, `Rg.bnd_prod_comps`,
  `Rg.bnd_card_comps`, `Rg.bnd_comps_conn`, `Rg.bnd_comps_eq` ; inequality (1) of the note is
  `Rg.bnd_ineq_one`.

How the formal statements differ from the written ones.
* Blocks are the vertices of an arbitrary simple graph `G` (touching), so `ℤ⁴`, a torus and every
  other lattice are special cases. Nothing on the geometry is used.
* The seminorm is any `RingSeminorm N` on any commutative ring `R` (subadditive, submultiplicative).
  `N 1 ≤ 1` is NOT needed.
* "`G(X) ≥ 0` multiplicative over blocks" is written `∏ b ∈ X, g b` with `g b ≥ 0`.
* `A^a(X)` is `(wt G ρ X) ^ a` with a real exponent `a`.
* `0 ≤ α` is an explicit hypothesis (implicit in the text). `a > 0`, `0 < δ ≤ 1` of the text
  are dropped where they are not used, so the formal statement is slightly more general;
  `α ≤ 1` is only a consequence or a hypothesis of the text, and is not assumed.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Rg

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

/-! ### Components -/

theorem bnd_mem_comps {X Y : Finset α} :
    Y ∈ comps G X ↔ Y ⊆ X ∧ Conn G Y ∧ Sep G X Y := by
  classical
  simp [comps]

theorem bnd_conn_nonempty {X : Finset α} (h : Conn G X) : X.Nonempty := by
  obtain ⟨⟨x, hx⟩⟩ := h.nonempty
  exact ⟨x, by simpa using hx⟩

/-- A connected part of `X` that meets a separated `B` lies in `B`. -/
theorem bnd_sub_of_inter {X A B : Finset α} (hA : Conn G A) (hAX : A ⊆ X) (hB : Sep G X B)
    {x : α} (hxA : x ∈ A) (hxB : x ∈ B) : A ⊆ B := by
  have key : ∀ u v : (A : Set α), (G.induce (A : Set α)).Walk u v → u.1 ∈ B → v.1 ∈ B := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u v w h p ih =>
      intro hu
      apply ih
      by_contra hv
      exact hB _ hu _ (hAX (by simp)) hv (by simpa using h)
  intro y hy
  obtain ⟨p⟩ := hA.preconnected ⟨x, by simpa using hxA⟩ ⟨y, by simpa using hy⟩
  exact key _ _ p hxB

theorem bnd_conn_singleton (x : α) : Conn G {x} := by
  unfold Conn
  rw [coe_singleton]
  exact SimpleGraph.Connected.mk (SimpleGraph.Preconnected.of_subsingleton)

theorem bnd_conn_union' {A B : Finset α} (hA : Conn G A) (hB : Conn G B) {x : α} (hx : x ∈ A)
    (hy : x ∈ B) : Conn G (A ∪ B) := by
  unfold Conn
  rw [coe_union]
  exact SimpleGraph.induce_union_connected hA.preconnected hB.preconnected
    ⟨x, by simpa using hx, by simpa using hy⟩

theorem bnd_conn_pair {x y : α} (h : G.Adj x y) : Conn G {x, y} := by
  unfold Conn
  rw [coe_insert, coe_singleton]
  exact SimpleGraph.induce_pair_connected_of_adj h

theorem bnd_conn_union {A B : Finset α} (hA : Conn G A) (hB : Conn G B) {x y : α} (hx : x ∈ A)
    (hy : y ∈ B) (h : G.Adj x y) : Conn G (A ∪ B) := by
  have h1 := bnd_conn_union' (bnd_conn_union' hA (bnd_conn_pair h) hx (by simp)) hB
    (x := y) (by simp) hy
  convert h1 using 1
  ext z
  simp only [mem_union, mem_insert, mem_singleton]
  constructor
  · tauto
  · rintro ((h | rfl | rfl) | h) <;> tauto

/-- Every block of `X` lies in a component. -/
theorem bnd_exists_comp {X : Finset α} {x : α} (hx : x ∈ X) : ∃ Y ∈ comps G X, x ∈ Y := by
  classical
  obtain ⟨Y, hY, hmax⟩ := exists_max_image (X.powerset.filter fun Y => Conn G Y ∧ x ∈ Y) card
    ⟨{x}, by simp [hx, bnd_conn_singleton]⟩
  simp only [mem_filter, mem_powerset, and_imp] at hY hmax
  refine ⟨Y, bnd_mem_comps.2 ⟨hY.1, hY.2.1, ?_⟩, hY.2.2⟩
  intro u hu v hv hvY hadj
  have h1 := hmax (Y ∪ {v}) (union_subset hY.1 (by simpa using hv))
    (bnd_conn_union hY.2.1 (bnd_conn_singleton v) hu (mem_singleton_self v) hadj)
    (mem_union_left _ hY.2.2)
  rw [card_union_of_disjoint (by simpa using hvY)] at h1
  simp at h1

theorem bnd_comps_unique {X A B : Finset α} (hA : A ∈ comps G X) (hB : B ∈ comps G X) {x : α}
    (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  rw [bnd_mem_comps] at hA hB
  exact Subset.antisymm (bnd_sub_of_inter hA.2.1 hA.1 hB.2.2 hxA hxB)
    (bnd_sub_of_inter hB.2.1 hB.1 hA.2.2 hxB hxA)

theorem bnd_comps_disj (X : Finset α) :
    ((comps G X : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id := by
  intro A hA B hB hne
  refine disjoint_left.2 fun x hxA hxB => hne ?_
  exact bnd_comps_unique (by simpa using hA) (by simpa using hB) hxA hxB

theorem bnd_biUnion_comps (X : Finset α) : (comps G X).biUnion id = X := by
  ext x
  simp only [mem_biUnion, id]
  constructor
  · rintro ⟨Y, hY, hx⟩
    exact (bnd_mem_comps.1 hY).1 hx
  · exact bnd_exists_comp

/-- A product over blocks is a product over components. -/
theorem bnd_prod_comps {M : Type*} [CommMonoid M] (f : α → M) (X : Finset α) :
    ∏ W ∈ comps G X, ∏ b ∈ W, f b = ∏ b ∈ X, f b := by
  conv_rhs => rw [← bnd_biUnion_comps (G := G) X]
  rw [prod_biUnion (bnd_comps_disj X)]
  rfl

theorem bnd_card_comps (X : Finset α) : ∑ W ∈ comps G X, W.card = X.card := by
  conv_rhs => rw [← bnd_biUnion_comps (G := G) X]
  rw [card_biUnion (bnd_comps_disj X)]
  rfl

/-- A family of disjoint, separated connected sets with union `X` is the family of components. -/
theorem bnd_comps_eq {X : Finset α} {C : Finset (Finset α)}
    (h1 : ∀ W ∈ C, Conn G W ∧ Sep G X W) (h2 : C.biUnion id = X) : comps G X = C := by
  have h3 : ∀ W ∈ C, W ∈ comps G X := fun W hW => bnd_mem_comps.2
    ⟨by rw [← h2]; exact subset_biUnion_of_mem id hW, h1 W hW⟩
  refine Subset.antisymm (fun W hW => ?_) h3
  obtain ⟨x, hx⟩ := bnd_conn_nonempty (bnd_mem_comps.1 hW).2.1
  have hxX := (bnd_mem_comps.1 hW).1 hx
  rw [← h2] at hxX
  obtain ⟨V, hV, hxV⟩ := mem_biUnion.1 hxX
  rw [bnd_comps_unique hW (h3 V hV) hx hxV]
  exact hV

theorem bnd_comps_conn {X : Finset α} (h : Conn G X) : comps G X = {X} := by
  apply bnd_comps_eq
  · intro W hW
    rw [mem_singleton] at hW
    subst hW
    exact ⟨h, fun x _ y hy hy' => absurd hy hy'⟩
  · simp

theorem bnd_comps_empty : comps G (∅ : Finset α) = ∅ :=
  bnd_comps_eq (by simp) (by simp)

theorem bnd_comps_nonempty {X : Finset α} (h : X.Nonempty) : (comps G X).Nonempty := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨Y, hY, _⟩ := bnd_exists_comp (G := G) hx
  exact ⟨Y, hY⟩

theorem bnd_ext_conn {R : Type*} [CommMonoid R] (K : Finset α → R) {X : Finset α}
    (h : Conn G X) : ext G K X = K X := by
  simp [ext, bnd_comps_conn h]

/-! ### The weight -/

/-- Inequality (1) of the note, for a finite family of natural numbers. -/
theorem bnd_ineq_one {ι : Type*} (s : Finset ι) (n : ι → ℕ) (hs : s.Nonempty) :
    (∑ i ∈ s, n i) - 16 ≤ 16 * (s.card - 1) + ∑ i ∈ s, (n i - 16) := by
  have h : ∑ i ∈ s, n i ≤ ∑ i ∈ s, (16 + (n i - 16)) := sum_le_sum fun i _ => by omega
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h
  have := hs.card_pos
  omega

theorem bnd_card_le (X : Finset α) :
    X.card ≤ 16 * (comps G X).card + ∑ W ∈ comps G X, (W.card - 16) := by
  have h : ∑ W ∈ comps G X, W.card ≤ ∑ W ∈ comps G X, (16 + (W.card - 16)) :=
    sum_le_sum fun i _ => by omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, bnd_card_comps] at h
  omega

theorem bnd_wt_eq (ρ : ℝ) (X : Finset α) :
    wt G ρ X = ρ ^ ∑ W ∈ comps G X, (W.card - 16) := by
  rw [wt, prod_pow_eq_pow_sum]

theorem bnd_wt_rpow {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) (X : Finset α) :
    wt G ρ X ^ a = wt G (ρ ^ a) X := by
  rw [bnd_wt_eq, bnd_wt_eq, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le,
    mul_comm]

theorem bnd_wt_conn (ρ : ℝ) {X : Finset α} (h : Conn G X) : wt G ρ X = ρ ^ (X.card - 16) := by
  simp [wt, bnd_comps_conn h]

/-! ### Seminorms of products and sums -/

section seminorm
variable {R : Type*} [CommRing R] (N : RingSeminorm R)

theorem bnd_prod_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → R) :
    N (∏ i ∈ s, f i) ≤ ∏ i ∈ s, N (f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [prod_cons, prod_cons]
    exact (map_mul_le_mul N _ _).trans (mul_le_mul_of_nonneg_left ih (apply_nonneg N _))

/-- Two products at once, not both empty: `N 1` does not enter. -/
theorem bnd_prod_mul_le {ι κ : Type*} {s : Finset ι} {t : Finset κ} (h : s.Nonempty ∨ t.Nonempty)
    (f : ι → R) (k : κ → R) :
    N ((∏ i ∈ s, f i) * ∏ i ∈ t, k i) ≤ (∏ i ∈ s, N (f i)) * ∏ i ∈ t, N (k i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using bnd_prod_le N (by simpa using h) k
  · rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using bnd_prod_le N hs f
    · exact (map_mul_le_mul N _ _).trans
        (mul_le_mul (bnd_prod_le N hs f) (bnd_prod_le N ht k) (apply_nonneg N _)
          (prod_nonneg fun _ _ => apply_nonneg N _))

theorem bnd_sum_le {ι : Type*} (s : Finset ι) (f : ι → R) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (map_add_le_add N _ _).trans (by gcongr)

/-! ### Lemma 4 -/

/-- The bound of one term, before the powers are counted. -/
theorem bnd_circ_term {dI : α → R} {K : Finset α → R} {g : α → ℝ} (hg : ∀ b, 0 ≤ g b)
    {A r : ℝ} (hA : 0 ≤ A)
    (hI : ∀ b, N (dI b) ≤ A * g b)
    (hK : ∀ W, Conn G W → N (K W) ≤ A * r ^ (W.card - 16) * ∏ b ∈ W, g b)
    {X Z : Finset α} (hX : X.Nonempty) (hZ : Z ⊆ X) :
    N ((∏ b ∈ X \ Z, dI b) * ext G K Z) ≤
      A ^ ((X \ Z).card + (comps G Z).card) * r ^ (∑ W ∈ comps G Z, (W.card - 16)) *
        ∏ b ∈ X, g b := by
  have hne : (X \ Z).Nonempty ∨ (comps G Z).Nonempty := by
    by_cases h : (X \ Z).Nonempty
    · exact Or.inl h
    · right
      apply bnd_comps_nonempty
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
      exact hX.mono h
  refine (bnd_prod_mul_le N hne dI K).trans ?_
  have h1 : ∏ b ∈ X \ Z, N (dI b) ≤ ∏ b ∈ X \ Z, (A * g b) :=
    prod_le_prod₀ (fun _ _ => apply_nonneg N _) fun b _ => hI b
  have h2 : ∏ W ∈ comps G Z, N (K W) ≤
      ∏ W ∈ comps G Z, (A * r ^ (W.card - 16) * ∏ b ∈ W, g b) :=
    prod_le_prod₀ (fun _ _ => apply_nonneg N _) fun W hW => hK W (bnd_mem_comps.1 hW).2.1
  refine (mul_le_mul h1 h2 (prod_nonneg fun _ _ => apply_nonneg N _)
    (prod_nonneg fun b _ => mul_nonneg hA (hg b))).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_const, prod_const,
    prod_pow_eq_pow_sum, bnd_prod_comps, ← prod_sdiff hZ (f := g), pow_add]
  ring

/-- `2 ^ |X|` terms are paid by the room between `r` and `q`. -/
theorem bnd_absorb {r q C : ℝ} (hr : 0 ≤ r) (hC : 1 ≤ C) (h : C * r ≤ q) (n : ℕ) :
    C ^ n * r ^ (n - 16) ≤ C ^ 16 * q ^ (n - 16) := by
  have hC0 : 0 ≤ C := by linarith
  calc C ^ n * r ^ (n - 16) ≤ C ^ (16 + (n - 16)) * r ^ (n - 16) := by
        gcongr ?_ * _
        exact pow_le_pow_right₀ hC (by omega)
    _ = C ^ 16 * (C * r) ^ (n - 16) := by rw [pow_add, mul_pow]; ring
    _ ≤ C ^ 16 * q ^ (n - 16) := by gcongr

/-- First claim of Lemma 4 with natural powers: `r = ρ ^ a`, `q = ρ ^ (a (1 - δ))`. -/
theorem bnd_circ_first {dI : α → R} {K : Finset α → R} {g : α → ℝ} (hg : ∀ b, 0 ≤ g b)
    {A r q : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hAr : A ≤ r ^ 16) (hq : 2 * r ≤ q)
    (hI : ∀ b, N (dI b) ≤ A * g b)
    (hK : ∀ W, Conn G W → N (K W) ≤ A * r ^ (W.card - 16) * ∏ b ∈ W, g b)
    {X : Finset α} (hX : X.Nonempty) :
    N (circ G dI K X) ≤ 2 ^ 16 * A * q ^ (X.card - 16) * ∏ b ∈ X, g b := by
  have hgX : 0 ≤ ∏ b ∈ X, g b := prod_nonneg fun b _ => hg b
  have hterm : ∀ Z ∈ X.powerset, N ((∏ b ∈ X \ Z, dI b) * ext G K Z) ≤
      A * r ^ (X.card - 16) * ∏ b ∈ X, g b := by
    intro Z hZ
    rw [mem_powerset] at hZ
    refine (bnd_circ_term N hg hA hI hK hX hZ).trans (mul_le_mul_of_nonneg_right ?_ hgX)
    have h1 := bnd_card_le (G := G) Z
    have h2 := card_sdiff_add_card_eq_card hZ
    have h3 := hX.card_pos
    obtain ⟨n, hn⟩ : ∃ n, (X \ Z).card + (comps G Z).card = n + 1 := by
      refine ⟨(X \ Z).card + (comps G Z).card - 1, ?_⟩
      by_cases hc : (comps G Z).card = 0
      · rw [card_eq_zero] at hc
        have : Z.card = 0 := by rw [← bnd_card_comps (G := G) Z, hc]; rfl
        omega
      · omega
    rw [hn]
    calc A ^ (n + 1) * r ^ (∑ W ∈ comps G Z, (W.card - 16))
        = A * (A ^ n * r ^ (∑ W ∈ comps G Z, (W.card - 16))) := by ring
      _ ≤ A * ((r ^ 16) ^ n * r ^ (∑ W ∈ comps G Z, (W.card - 16))) := by gcongr
      _ = A * r ^ (16 * n + ∑ W ∈ comps G Z, (W.card - 16)) := by rw [pow_add, pow_mul]
      _ ≤ A * r ^ (X.card - 16) := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr1 (by omega)) (by positivity)
  calc N (circ G dI K X) ≤ ∑ Z ∈ X.powerset, N ((∏ b ∈ X \ Z, dI b) * ext G K Z) :=
        bnd_sum_le N _ _
    _ ≤ ∑ Z ∈ X.powerset, A * r ^ (X.card - 16) * ∏ b ∈ X, g b := sum_le_sum hterm
    _ = (2 ^ X.card * r ^ (X.card - 16)) * (A * ∏ b ∈ X, g b) := by
        rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2 ^ 16 * q ^ (X.card - 16)) * (A * ∏ b ∈ X, g b) := by
        exact mul_le_mul_of_nonneg_right (bnd_absorb hr one_le_two hq _) (by positivity)
    _ = _ := by ring

/-- Second claim of Lemma 4 with natural powers and `A = t ^ 2`. -/
theorem bnd_circ_second {dI : α → R} {K : Finset α → R} {g : α → ℝ} (hg : ∀ b, 0 ≤ g b)
    {t r q : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hr1 : r ≤ 1) (htr : t ≤ r ^ 16) (hq : 2 * r ≤ q)
    (hI : ∀ b, N (dI b) ≤ t ^ 2 * g b)
    (hK : ∀ W, Conn G W → N (K W) ≤ t ^ 2 * r ^ (W.card - 16) * ∏ b ∈ W, g b)
    {X : Finset α} (hX : Conn G X) :
    N (circ G dI K X - K X - if X.card = 1 then ∏ b ∈ X, dI b else 0) ≤
      2 ^ 16 * t ^ 3 * q ^ (X.card - 16) * ∏ b ∈ X, g b := by
  have hgX : 0 ≤ ∏ b ∈ X, g b := prod_nonneg fun b _ => hg b
  have hXne := bnd_conn_nonempty hX
  have hq0 : 0 ≤ q := by linarith
  have ht1 : t ≤ 1 := htr.trans (pow_le_one₀ hr hr1)
  have hsplit : circ G dI K X - K X =
      ∑ Z ∈ X.powerset.erase X, (∏ b ∈ X \ Z, dI b) * ext G K Z := by
    rw [circ, ← add_sum_erase _ _ (mem_powerset_self X)]
    simp [bnd_ext_conn K hX]
  rw [hsplit]
  split_ifs with h1
  · obtain ⟨b, rfl⟩ := card_eq_one.1 h1
    have : (({b} : Finset α).powerset).erase {b} = {∅} := by
      ext Z
      simp only [mem_erase, mem_powerset, subset_singleton_iff, mem_singleton]
      constructor
      · rintro ⟨h, h' | h'⟩
        · exact h'
        · exact absurd h' h
      · rintro rfl
        exact ⟨(singleton_nonempty b).ne_empty.symm, Or.inl rfl⟩
    rw [this]
    simp only [sum_singleton, sdiff_empty, ext, bnd_comps_empty, prod_empty, mul_one, sub_self,
      map_zero]
    exact mul_nonneg (by positivity) hgX
  rw [sub_zero]
  have hterm : ∀ Z ∈ X.powerset.erase X, N ((∏ b ∈ X \ Z, dI b) * ext G K Z) ≤
      t ^ 3 * r ^ (X.card - 16) * ∏ b ∈ X, g b := by
    intro Z hZ
    rw [mem_erase, mem_powerset] at hZ
    refine (bnd_circ_term N hg (sq_nonneg t) hI hK hXne hZ.2).trans (mul_le_mul_of_nonneg_right ?_ hgX)
    have h2 := bnd_card_le (G := G) Z
    have h3 := card_sdiff_add_card_eq_card hZ.2
    have h4 := hXne.card_pos
    have h5 : Z.card < X.card := card_lt_card (hZ.2.ssubset_of_ne hZ.1)
    obtain ⟨n, hn⟩ : ∃ n, (X \ Z).card + (comps G Z).card = n + 2 := by
      refine ⟨(X \ Z).card + (comps G Z).card - 2, ?_⟩
      by_cases hc : (comps G Z).card = 0
      · rw [card_eq_zero] at hc
        have : Z.card = 0 := by rw [← bnd_card_comps (G := G) Z, hc]; rfl
        omega
      · omega
    rw [hn]
    calc (t ^ 2) ^ (n + 2) * r ^ (∑ W ∈ comps G Z, (W.card - 16))
        = t ^ 3 * (t ^ n * t ^ (n + 1) * r ^ (∑ W ∈ comps G Z, (W.card - 16))) := by ring
      _ ≤ t ^ 3 * (1 * (r ^ 16) ^ (n + 1) * r ^ (∑ W ∈ comps G Z, (W.card - 16))) := by
          gcongr
          exact pow_le_one₀ ht ht1
      _ = t ^ 3 * r ^ (16 * (n + 1) + ∑ W ∈ comps G Z, (W.card - 16)) := by
          rw [pow_add r, pow_mul r, one_mul]
      _ ≤ t ^ 3 * r ^ (X.card - 16) := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr1 (by omega)) (by positivity)
  calc N (∑ Z ∈ X.powerset.erase X, (∏ b ∈ X \ Z, dI b) * ext G K Z)
      ≤ ∑ Z ∈ X.powerset.erase X, N ((∏ b ∈ X \ Z, dI b) * ext G K Z) := bnd_sum_le N _ _
    _ ≤ ∑ Z ∈ X.powerset.erase X, t ^ 3 * r ^ (X.card - 16) * ∏ b ∈ X, g b := sum_le_sum hterm
    _ ≤ ∑ Z ∈ X.powerset, t ^ 3 * r ^ (X.card - 16) * ∏ b ∈ X, g b :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
    _ = (2 ^ X.card * r ^ (X.card - 16)) * (t ^ 3 * ∏ b ∈ X, g b) := by
        rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2 ^ 16 * q ^ (X.card - 16)) * (t ^ 3 * ∏ b ∈ X, g b) := by
        exact mul_le_mul_of_nonneg_right (bnd_absorb hr one_le_two hq _) (by positivity)
    _ = _ := by ring

end seminorm

/-- `C ≤ ρ ^ (-aδ)` in the form used above. -/
theorem bnd_room {ρ : ℝ} (hρ : 0 < ρ) {a δ C : ℝ} (h : C ≤ ρ ^ (-(a * δ))) :
    C * ρ ^ a ≤ ρ ^ (a * (1 - δ)) := by
  calc C * ρ ^ a ≤ ρ ^ (-(a * δ)) * ρ ^ a := by gcongr
    _ = ρ ^ (a * (1 - δ)) := by rw [← Real.rpow_add hρ]; ring_nf

theorem bnd_rpow_mul_nat {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) (n : ℕ) : ρ ^ (n * a) = (ρ ^ a) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, mul_comm]

/-- **Lemma 4, first claim.** -/
theorem bnd_lemma4_first {R : Type*} [CommRing R] (N : RingSeminorm R)
    {dI : α → R} {K : Finset α → R} {g : α → ℝ} (hg : ∀ b, 0 ≤ g b)
    {ρ a δ A : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (h2 : 2 ≤ ρ ^ (-(a * δ))) (hA : 0 ≤ A) (hAρ : A ≤ ρ ^ (16 * a))
    (hI : ∀ b, N (dI b) ≤ A * g b)
    (hK : ∀ W, Conn G W → N (K W) ≤ A * wt G ρ W ^ a * ∏ b ∈ W, g b)
    {X : Finset α} (hX : Conn G X) :
    N (circ G dI K X) ≤ 2 ^ 16 * A * wt G ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b := by
  rw [bnd_wt_rpow hρ, bnd_wt_conn _ hX]
  refine bnd_circ_first N hg hA (by positivity) (Real.rpow_le_one hρ.le hρ1.le ha.le) ?_
    (bnd_room hρ h2) hI (fun W hW => ?_) (bnd_conn_nonempty hX)
  · simpa using hAρ.trans_eq (by exact_mod_cast bnd_rpow_mul_nat hρ a 16)
  · have := hK W hW
    rwa [bnd_wt_rpow hρ, bnd_wt_conn _ hW] at this

/-- **Lemma 4, second claim.** -/
theorem bnd_lemma4_second {R : Type*} [CommRing R] (N : RingSeminorm R)
    {dI : α → R} {K : Finset α → R} {g : α → ℝ} (hg : ∀ b, 0 ≤ g b)
    {ρ a δ A : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (h2 : 2 ≤ ρ ^ (-(a * δ))) (hA : 0 ≤ A) (hAρ : A ≤ ρ ^ (32 * a))
    (hI : ∀ b, N (dI b) ≤ A * g b)
    (hK : ∀ W, Conn G W → N (K W) ≤ A * wt G ρ W ^ a * ∏ b ∈ W, g b)
    {X : Finset α} (hX : Conn G X) :
    N (circ G dI K X - K X - if X.card = 1 then ∏ b ∈ X, dI b else 0) ≤
      2 ^ 16 * A ^ (3 / 2 : ℝ) * wt G ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b := by
  have hs : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
  have h3 : A ^ (3 / 2 : ℝ) = Real.sqrt A ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hA]; norm_num
  rw [bnd_wt_rpow hρ, bnd_wt_conn _ hX, h3]
  have hA32 : A ≤ (ρ ^ a) ^ 32 := hAρ.trans_eq (by exact_mod_cast bnd_rpow_mul_nat hρ a 32)
  refine bnd_circ_second N hg (Real.sqrt_nonneg A) (by positivity)
    (Real.rpow_le_one hρ.le hρ1.le ha.le) ?_ (bnd_room hρ h2) (by simpa [hs] using hI)
    (fun W hW => ?_) hX
  · rw [Real.sqrt_le_left (by positivity)]
    exact hA32.trans_eq (by ring)
  · have := hK W hW
    rwa [bnd_wt_rpow hρ, bnd_wt_conn _ hW, ← hs] at this

end Rg
