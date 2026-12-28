import FixedCoupling.RgPoly

/-!
# Closure of polymers: `notes/t6_combinatorics.md`, inequality (1) and Lemma 1 (abstract part)

This file proves inequality (1) (`clos_ineq_one`) and Lemma 1 (a), (b), (c) for any "line"
(`clos_Line`): a pair of one-dimensional sets of positions, the blocks of scale `j` and those of
the next scale, with the block-up map and a short list of one-dimensional facts. Blocks are the
points of `Fin 4 → A`; two blocks touch if they differ and all four coordinates are near.
The file `RgClos2` shows that `ℤ` and the ring `ZMod (L * M)`, `M ≥ 4`, are lines, and states
Lemma 1 for `ℤ⁴` and for the torus.

Differences from the text: the constant `ξ` is `1/625`, "small" is "connected, at most 16 blocks",
`(n - 16)₊` is truncated subtraction of natural numbers. The proof follows the text, except that
(a) is reduced to the same local coordinates as (b), and that the disjoint sets `D_i*` are chosen
one after the other, not as a maximal set.
-/

open Finset

namespace Rg

/-- Inequality (1): `16 (c - 1) + ∑ (n_i - 16)₊ ≥ (∑ n_i - 16)₊` for `c ≥ 1` numbers. -/
theorem clos_ineq_one {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (n : ι → ℕ) :
    (∑ i ∈ s, n i) - 16 ≤ 16 * (s.card - 1) + ∑ i ∈ s, (n i - 16) := by
  have h : ∑ i ∈ s, n i ≤ ∑ i ∈ s, (16 + (n i - 16)) :=
    Finset.sum_le_sum fun i _ => by omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h
  have := hs.card_pos
  omega

/-- The first form of (1): `(m - 16)₊ + (n - 16)₊ + 16 ≥ m + n - 16`. -/
theorem clos_ineq_two (m n : ℕ) : m + n - 16 ≤ (m - 16) + (n - 16) + 16 := by omega

/-- Along a connected polymer an integer function that changes by at most one between blocks
that touch takes all intermediate values. -/
theorem clos_ivt {α : Type*} (G : SimpleGraph α) (X : Finset α) (hX : Conn G X) (f : α → ℤ)
    (hf : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → |f x - f y| ≤ 1) {a b : α} (ha : a ∈ X) (hb : b ∈ X)
    {t : ℤ} (h1 : f a ≤ t) (h2 : t ≤ f b) : ∃ z ∈ X, f z = t := by
  obtain ⟨p⟩ := hX.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  have key : ∀ (u v : (X : Set α)), (G.induce (X : Set α)).Walk u v →
      f u ≤ t → t ≤ f v → ∃ z ∈ X, f z = t := by
    intro u v p
    induction p with
    | nil => intro h1 h2; exact ⟨_, Subtype.prop _, le_antisymm h1 h2⟩
    | @cons u v w h p ih =>
      intro h1 h2
      by_cases e : f u = t
      · exact ⟨u, u.2, e⟩
      · have := hf u u.2 v v.2 h
        rw [abs_le] at this
        exact ih (by omega) h2
  exact key _ _ p h1 h2

/-- The one-dimensional facts on positions of blocks that Lemma 1 uses. `A`: positions at
scale `j`; `B`: positions at the next scale; `u`: the block of the next scale that contains a
block; `near`: distance at most one; `s D`: the positions at distance at most one from `D`;
`t D`: those at distance at most two; `r D x`: the position of `x` counted from the
start of the three layers `s D`. -/
structure clos_Line (L : ℕ) (A B : Type*) [DecidableEq B] where
  near : A → A → Prop
  near_symm : ∀ x y, near x y → near y x
  nb : A → Finset A
  nb_card : ∀ x, (nb x).card ≤ 3
  mem_nb : ∀ x y, near x y → y ∈ nb x
  self_nb : ∀ x, x ∈ nb x
  u : A → B
  s : B → Finset B
  t : B → Finset B
  r : B → A → ℤ
  self_s : ∀ D, D ∈ s D
  s_card : ∀ D, (s D).card ≤ 3
  t_card : ∀ D, (t D).card ≤ 5
  disj : ∀ D E, E ∉ t D → Disjoint (s D) (s E)
  r_nonneg : ∀ D x, u x ∈ s D → 0 ≤ r D x
  r_lt : ∀ D x, u x ∈ s D → r D x < 3 * L
  r_lip : ∀ D x y, u x ∈ s D → u y ∈ s D → near x y → |r D x - r D y| ≤ 1
  r_inj : ∀ D x y, u x ∈ s D → u y ∈ s D → r D x / L = r D y / L → u x = u y
  r_mid : ∀ D x, u x = D → L ≤ r D x ∧ r D x < 2 * L
  r_exit : ∀ D x y, u x ∈ s D → u y ∉ s D → near x y → r D x = 0 ∨ r D x = 3 * L - 1
  near_u : ∀ x y, near x y → u y ∈ s (u x)

namespace clos_Line

variable {L : ℕ} {A B : Type*} [DecidableEq B] (T : clos_Line L A B)

/-- Blocks touch if they differ and every coordinate is near. -/
def clos_graph : SimpleGraph (Fin 4 → A) where
  Adj x y := x ≠ y ∧ ∀ i, T.near (x i) (y i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i => T.near_symm _ _ (h.2 i)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The block of the next scale that contains `x`. -/
def clos_up (x : Fin 4 → A) : Fin 4 → B := fun i => T.u (x i)

/-- The set `D*` of the text. -/
def clos_star (D : Fin 4 → B) : Finset (Fin 4 → B) := Fintype.piFinset fun i => T.s (D i)

/-- The blocks of the next scale at distance at most two from `D`. -/
def clos_ball (D : Fin 4 → B) : Finset (Fin 4 → B) := Fintype.piFinset fun i => T.t (D i)

theorem clos_star_card (D : Fin 4 → B) : (T.clos_star D).card ≤ 81 := by
  rw [clos_star, Fintype.card_piFinset]
  calc _ ≤ ∏ _i : Fin 4, 3 := Finset.prod_le_prod fun i _ => T.s_card _
    _ = 81 := by simp

theorem clos_ball_card (D : Fin 4 → B) : (T.clos_ball D).card ≤ 625 := by
  rw [clos_ball, Fintype.card_piFinset]
  calc _ ≤ ∏ _i : Fin 4, 5 := Finset.prod_le_prod fun i _ => T.t_card _
    _ = 625 := by simp

theorem clos_self_star (D : Fin 4 → B) : D ∈ T.clos_star D :=
  Fintype.mem_piFinset.2 fun i => T.self_s _

theorem clos_star_disj {D E : Fin 4 → B} (h : E ∉ T.clos_ball D) :
    Disjoint (T.clos_star D) (T.clos_star E) := by
  simp only [clos_ball, Fintype.mem_piFinset, not_forall] at h
  obtain ⟨i, hi⟩ := h
  rw [Finset.disjoint_left]
  intro F h1 h2
  exact Finset.disjoint_left.1 (T.disj _ _ hi) (Fintype.mem_piFinset.1 h1 i)
    (Fintype.mem_piFinset.1 h2 i)

/-- Separated blocks of the next scale. -/
theorem clos_pack (n : ℕ) : ∀ Q : Finset (Fin 4 → B), Q.card ≤ n → ∃ P ⊆ Q,
    (∀ D ∈ P, ∀ E ∈ P, D ≠ E → Disjoint (T.clos_star D) (T.clos_star E)) ∧
      Q.card ≤ 625 * P.card := by
  induction n with
  | zero =>
    intro Q hQ
    exact ⟨∅, by simp, by simp, by simpa using hQ⟩
  | succ n ih =>
    intro Q hQ
    rcases Q.eq_empty_or_nonempty with rfl | ⟨D, hD⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    have hDB : D ∈ T.clos_ball D := by
      by_contra h
      exact Finset.disjoint_left.1 (T.clos_star_disj h) (T.clos_self_star D) (T.clos_self_star D)
    have hlt : (Q \ T.clos_ball D).card < Q.card :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset sdiff_subset |>.2 ⟨D, hD, by simp [hDB]⟩)
    obtain ⟨P, hP, hd, hc⟩ := ih (Q \ T.clos_ball D) (by omega)
    have hDP : D ∉ P := fun h => (Finset.mem_sdiff.1 (hP h)).2 hDB
    refine ⟨insert D P, ?_, ?_, ?_⟩
    · intro E hE
      rcases Finset.mem_insert.1 hE with rfl | hE
      · exact hD
      · exact (Finset.mem_sdiff.1 (hP hE)).1
    · intro E hE F hF hne
      rcases Finset.mem_insert.1 hE with rfl | hE <;> rcases Finset.mem_insert.1 hF with rfl | hF
      · exact absurd rfl hne
      · exact T.clos_star_disj (Finset.mem_sdiff.1 (hP hF)).2
      · exact (T.clos_star_disj (Finset.mem_sdiff.1 (hP (by assumption))).2).symm
      · exact hd E hE F hF hne
    · rw [Finset.card_insert_of_notMem hDP]
      have h1 := T.clos_ball_card D
      have h2 := Finset.card_le_card_sdiff_add_card (s := Q) (t := T.clos_ball D)
      omega

/-- Distance from the block `D`, inside `D*`. -/
noncomputable def clos_d (D : Fin 4 → B) (x : Fin 4 → A) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin 4 =>
    max ((L : ℤ) - T.r (D i) (x i)) (T.r (D i) (x i) - (2 * L - 1))

open Classical in
/-- Distance from `D`, cut off at `L + 1` outside `D*`. -/
noncomputable def clos_d' (D : Fin 4 → B) (x : Fin 4 → A) : ℤ :=
  if T.clos_up x ∈ T.clos_star D then T.clos_d D x else L + 1

theorem clos_star_iff {D : Fin 4 → B} {x : Fin 4 → A} :
    T.clos_up x ∈ T.clos_star D ↔ ∀ i, T.u (x i) ∈ T.s (D i) := by
  simp [clos_star, clos_up, Fintype.mem_piFinset]

theorem clos_d_le (D : Fin 4 → B) (x : Fin 4 → A) (h : T.clos_up x ∈ T.clos_star D) :
    T.clos_d D x ≤ L := by
  rw [clos_star_iff] at h
  refine Finset.sup'_le _ _ fun i _ => ?_
  have h1 := T.r_nonneg _ _ (h i)
  have h2 := T.r_lt _ _ (h i)
  exact max_le (by omega) (by omega)

theorem clos_d_lip (D : Fin 4 → B) (x y : Fin 4 → A) (hx : T.clos_up x ∈ T.clos_star D)
    (hy : T.clos_up y ∈ T.clos_star D) (h : ∀ i, T.near (x i) (y i)) :
    T.clos_d D x ≤ T.clos_d D y + 1 := by
  rw [clos_star_iff] at hx hy
  refine Finset.sup'_le _ _ fun i _ => ?_
  have h1 := T.r_lip _ _ _ (hx i) (hy i) (h i)
  have h2 : _ ≤ T.clos_d D y := Finset.le_sup' (fun i : Fin 4 =>
    max ((L : ℤ) - T.r (D i) (y i)) (T.r (D i) (y i) - (2 * L - 1))) (Finset.mem_univ i)
  rw [abs_le] at h1
  have h3 := max_le_iff.1 h2
  exact max_le (by omega) (by omega)

theorem clos_d_exit (D : Fin 4 → B) (x y : Fin 4 → A) (hx : T.clos_up x ∈ T.clos_star D)
    (hy : T.clos_up y ∉ T.clos_star D) (h : ∀ i, T.near (x i) (y i)) :
    T.clos_d D x = L := by
  refine le_antisymm (T.clos_d_le D x hx) ?_
  rw [clos_star_iff] at hx hy
  push Not at hy
  obtain ⟨i, hi⟩ := hy
  have h1 := T.r_exit _ _ _ (hx i) hi (h i)
  have h2 : _ ≤ T.clos_d D x := Finset.le_sup' (fun i : Fin 4 =>
    max ((L : ℤ) - T.r (D i) (x i)) (T.r (D i) (x i) - (2 * L - 1))) (Finset.mem_univ i)
  have h3 := max_le_iff.1 h2
  omega

theorem clos_d'_lip (D : Fin 4 → B) (x y : Fin 4 → A) (h : T.clos_graph.Adj x y) :
    |T.clos_d' D x - T.clos_d' D y| ≤ 1 := by
  have h1 := h.2
  have h2 : ∀ i, T.near (y i) (x i) := fun i => T.near_symm _ _ (h1 i)
  unfold clos_d'
  rw [abs_le]
  split_ifs with hx hy hy
  · have := T.clos_d_lip D x y hx hy h1
    have := T.clos_d_lip D y x hy hx h2
    omega
  · have := T.clos_d_exit D x y hx hy h1
    omega
  · have := T.clos_d_exit D y x hy hx h2
    omega
  · omega

/-- A connected polymer that meets `D` and leaves `D*` has at least `L + 1` blocks in `D*`. -/
theorem clos_cross [DecidableEq A] (X : Finset (Fin 4 → A)) (hX : Conn T.clos_graph X)
    (D : Fin 4 → B)
    {a b : Fin 4 → A} (ha : a ∈ X) (haD : T.clos_up a = D) (hb : b ∈ X)
    (hbD : T.clos_up b ∉ T.clos_star D) :
    L + 1 ≤ (X.filter fun x => T.clos_up x ∈ T.clos_star D).card := by
  have ha' : T.clos_d' D a ≤ 0 := by
    have : T.clos_up a ∈ T.clos_star D := haD ▸ T.clos_self_star _
    rw [clos_d', ite_eq_left this]
    refine Finset.sup'_le _ _ fun i _ => ?_
    have := T.r_mid (D i) (a i) (congrFun haD i)
    exact max_le (by omega) (by omega)
  have hb' : T.clos_d' D b = L + 1 := by rw [clos_d', ite_eq_right hbD]
  have hsub : (Finset.Icc (0 : ℤ) L) ⊆
      (X.filter fun x => T.clos_up x ∈ T.clos_star D).image (T.clos_d' D) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨z, hz, hzk⟩ := clos_ivt T.clos_graph X hX (T.clos_d' D)
      (fun x _ y _ h => T.clos_d'_lip D x y h) ha hb (t := k) (by omega) (by omega)
    refine Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨hz, ?_⟩, hzk⟩
    by_contra hn
    rw [clos_d', ite_eq_right hn] at hzk
    omega
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Int.card_Icc] at h1
  omega

variable (X : Finset (Fin 4 → A))

/-- The closure of `X`. -/
def clos_cl : Finset (Fin 4 → B) := X.image T.clos_up

/-- Blocks that touch lie in blocks of the next scale at distance at most one. -/
theorem clos_up_adj {x y : Fin 4 → A} (h : T.clos_graph.Adj x y) :
    T.clos_up y ∈ T.clos_star (T.clos_up x) :=
  T.clos_star_iff.2 fun i => T.near_u _ _ (h.2 i)

/-- The closure of a connected polymer is connected, for every graph `H` on the blocks of the next
scale in which distinct blocks with `E ∈ D*` are joined. -/
theorem clos_cl_conn (H : SimpleGraph (Fin 4 → B))
    (hH : ∀ D E, E ∈ T.clos_star D → D ≠ E → H.Adj D E) (hX : Conn T.clos_graph X) :
    Conn H (T.clos_cl X) := by
  obtain ⟨⟨a, ha⟩⟩ := hX.nonempty
  have key : ∀ (v w : (X : Set (Fin 4 → A))), (T.clos_graph.induce (X : Set _)).Walk v w →
      (H.induce (T.clos_cl X : Set (Fin 4 → B))).Reachable
        ⟨T.clos_up v, Finset.mem_image_of_mem _ v.2⟩
        ⟨T.clos_up w, Finset.mem_image_of_mem _ w.2⟩ := by
    intro v w p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons v v' w h p ih =>
      by_cases e : T.clos_up v = T.clos_up v'
      · have : (⟨T.clos_up v, Finset.mem_image_of_mem _ v.2⟩ :
            (T.clos_cl X : Set (Fin 4 → B))) = ⟨T.clos_up v', Finset.mem_image_of_mem _ v'.2⟩ :=
          Subtype.ext e
        rw [this]; exact ih
      · refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
        exact hH _ _ (T.clos_up_adj h) e
  have : Nonempty (T.clos_cl X : Set (Fin 4 → B)) :=
    ⟨⟨T.clos_up a, Finset.mem_image_of_mem _ ha⟩⟩
  refine ⟨?_⟩
  rintro ⟨D, hD⟩ ⟨E, hE⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hD
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hE
  obtain ⟨p⟩ := hX.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  exact key _ _ p

/-- The number of layers that a polymer in `D*` meets in direction `i` bounds the closure. -/
theorem clos_layers {D : Fin 4 → B} (h : T.clos_cl X ⊆ T.clos_star D) :
    (T.clos_cl X).card ≤ ∏ i : Fin 4, (X.image fun x => T.r (D i) (x i) / L).card := by
  rw [← Fintype.card_piFinset]
  have hX : ∀ x ∈ X, ∀ i, T.u (x i) ∈ T.s (D i) := fun x hx =>
    T.clos_star_iff.1 (h (Finset.mem_image_of_mem _ hx))
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨x0, _⟩
  · simp [clos_cl]
  have : Nonempty (Fin 4 → A) := ⟨x0⟩
  have hinv : ∀ E ∈ T.clos_cl X, ∃ x ∈ X, T.clos_up x = E := fun E hE => Finset.mem_image.1 hE
  choose! g hg hgu using hinv
  refine Finset.card_le_card_of_injOn (fun E i => T.r (D i) (g E i) / L) ?_ ?_
  · intro E hE
    exact Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem
      (fun x : Fin 4 → A => T.r (D i) (x i) / (L : ℤ)) (hg E hE)
  · intro E hE F hF hEF
    rw [← hgu E hE, ← hgu F hF]
    funext i
    exact T.r_inj _ _ _ (hX _ (hg E hE) i) (hX _ (hg F hF) i) (congrFun hEF i)

/-- In a direction with three layers `X` has at least `L + 2` blocks. -/
theorem clos_three [DecidableEq A] (hL : 1 ≤ L) (hX : Conn T.clos_graph X) {D : Fin 4 → B}
    (h : T.clos_cl X ⊆ T.clos_star D) (i : Fin 4)
    (hi : 3 ≤ (X.image fun x => T.r (D i) (x i) / L).card) : L + 2 ≤ X.card := by
  have hs : ∀ x ∈ X, T.u (x i) ∈ T.s (D i) := fun x hx =>
    T.clos_star_iff.1 (h (Finset.mem_image_of_mem _ hx)) i
  have hL' : (0 : ℤ) < L := by omega
  have hsub : (X.image fun x => T.r (D i) (x i) / L) ⊆ {0, 1, 2} := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
    have h1 : 0 ≤ T.r (D i) (x i) / L := Int.ediv_nonneg (T.r_nonneg _ _ (hs x hx)) hL'.le
    have h2 : T.r (D i) (x i) / L < 3 :=
      Int.ediv_lt_of_lt_mul hL' (T.r_lt _ _ (hs x hx))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub (le_trans (by simp) hi)
  have h0 : (0 : ℤ) ∈ (X.image fun x => T.r (D i) (x i) / L) := by rw [heq]; simp
  have h2 : (2 : ℤ) ∈ (X.image fun x => T.r (D i) (x i) / L) := by rw [heq]; simp
  obtain ⟨a, ha, ha0⟩ := Finset.mem_image.1 h0
  obtain ⟨b, hb, hb2⟩ := Finset.mem_image.1 h2
  have ha1 : T.r (D i) (a i) < L := by
    have := Int.lt_ediv_add_one_mul_self (T.r (D i) (a i)) hL'
    rw [ha0] at this; simpa using this
  have hb1 : 2 * (L : ℤ) ≤ T.r (D i) (b i) := by
    have := Int.ediv_mul_le (T.r (D i) (b i)) hL'.ne'
    rw [hb2] at this; exact this
  have hsub2 : Finset.Icc ((L : ℤ) - 1) (2 * L) ⊆ X.image fun x => T.r (D i) (x i) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨z, hz, hzk⟩ := clos_ivt T.clos_graph X hX (fun x => T.r (D i) (x i))
      (fun x hx y hy hxy => T.r_lip _ _ _ (hs x hx) (hs y hy) (hxy.2 i)) ha hb (t := k)
      (by omega) (by omega)
    exact Finset.mem_image.2 ⟨z, hz, hzk⟩
  have h1 := (Finset.card_le_card hsub2).trans Finset.card_image_le
  rw [Int.card_Icc] at h1
  omega

/-- If the closure lies in one `D*` and has more than 16 blocks, `X` has at least `L + 2`. -/
theorem clos_inside [DecidableEq A] (hL : 1 ≤ L) (hX : Conn T.clos_graph X) {D : Fin 4 → B}
    (h : T.clos_cl X ⊆ T.clos_star D) (h16 : 16 < (T.clos_cl X).card) : L + 2 ≤ X.card := by
  by_contra hn
  have h2 : ∀ i, (X.image fun x => T.r (D i) (x i) / L).card ≤ 2 := fun i => by
    by_contra hi
    exact hn (T.clos_three X hL hX h i (by omega))
  have h3 : ∏ i : Fin 4, (X.image fun x => T.r (D i) (x i) / L).card ≤ ∏ _i : Fin 4, 2 :=
    Finset.prod_le_prod fun i _ => h2 i
  have h4 := (T.clos_layers X h).trans h3
  simp at h4
  omega

/-- Lemma 1 (a) for a line; `L ≥ 16` is enough. -/
theorem clos_a [DecidableEq A] (hL : 16 ≤ L) (hX : Small T.clos_graph X) :
    (T.clos_cl X).card ≤ 16 := by
  obtain ⟨hc, h16⟩ := hX
  obtain ⟨⟨a, ha⟩⟩ := hc.nonempty
  have ha : a ∈ X := ha
  by_contra hn
  have hin : T.clos_cl X ⊆ T.clos_star (T.clos_up a) := by
    intro E hE
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hE
    by_contra hb'
    have h1 := T.clos_cross X hc _ ha rfl hb hb'
    have h2 := Finset.card_filter_le X fun x => T.clos_up x ∈ T.clos_star (T.clos_up a)
    omega
  have := T.clos_inside X (by omega) hc hin (by omega)
  omega

/-- Lemma 1 (b) for a line, in natural numbers: `626 |X'| ≤ 625 |X|`. -/
theorem clos_b [DecidableEq A] (hL : 81 ≤ L) (hX : Conn T.clos_graph X) (h16 : 16 < X.card) :
    626 * (T.clos_cl X).card ≤ 625 * X.card := by
  obtain ⟨P, hP, hd, hc⟩ := T.clos_pack _ (T.clos_cl X) le_rfl
  by_cases hcase : ∃ D ∈ P, T.clos_cl X ⊆ T.clos_star D
  · obtain ⟨D, -, hD⟩ := hcase
    have h81 := (Finset.card_le_card hD).trans (T.clos_star_card D)
    by_cases h : 16 < (T.clos_cl X).card
    · have := T.clos_inside X (by omega) hX hD h
      omega
    · omega
  · push Not at hcase
    set U := P.biUnion T.clos_star with hU
    have hpd : (P : Set (Fin 4 → B)).PairwiseDisjoint T.clos_star :=
      fun D hD E hE hne => hd D hD E hE hne
    have h1 : ∀ D ∈ P, (T.clos_star D).card + 1 ≤
        (X.filter fun x => T.clos_up x ∈ T.clos_star D).card := by
      intro D hD
      obtain ⟨a, ha, haD⟩ := Finset.mem_image.1 (hP hD)
      obtain ⟨E, hE, hE'⟩ := Finset.not_subset.1 (hcase D hD)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hE
      have h2 := T.clos_cross X hX D ha haD hb hE'
      have h3 := T.clos_star_card D
      omega
    have h2 : U.card + P.card ≤ (X.filter fun x => T.clos_up x ∈ U).card := by
      have e : (X.filter fun x => T.clos_up x ∈ U) =
          P.biUnion fun D => X.filter fun x => T.clos_up x ∈ T.clos_star D := by
        ext x
        simp only [hU, Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨h, D, hD, hx⟩; exact ⟨D, hD, h, hx⟩
        · rintro ⟨D, hD, h, hx⟩; exact ⟨h, D, hD, hx⟩
      rw [e, Finset.card_biUnion hpd, Finset.card_biUnion]
      · calc _ = ∑ D ∈ P, ((T.clos_star D).card + 1) := by
              rw [Finset.sum_add_distrib]; simp
          _ ≤ _ := Finset.sum_le_sum h1
      · intro D hD E hE hne
        refine Finset.disjoint_left.2 fun x hx hx' => ?_
        exact Finset.disjoint_left.1 (hd D hD E hE hne) (Finset.mem_filter.1 hx).2
          (Finset.mem_filter.1 hx').2
    have h3 : ((T.clos_cl X).filter fun E => E ∉ U).card ≤
        (X.filter fun x => T.clos_up x ∉ U).card := by
      rw [clos_cl, Finset.filter_image]
      exact Finset.card_image_le
    have h4 : ((T.clos_cl X).filter fun E => E ∈ U).card ≤ U.card :=
      Finset.card_le_card fun E hE => (Finset.mem_filter.1 hE).2
    have h5 := Finset.card_filter_add_card_filter_not (s := X) fun x => T.clos_up x ∈ U
    have h6 := Finset.card_filter_add_card_filter_not (s := T.clos_cl X) fun E => E ∈ U
    omega

/-- Lemma 1 (b) for a line. -/
theorem clos_b_real [DecidableEq A] (hL : 81 ≤ L) (hX : Conn T.clos_graph X)
    (h16 : 16 < X.card) : (1 + 1 / 625 : ℝ) * ((T.clos_cl X).card : ℝ) ≤ X.card := by
  have h : (626 * (T.clos_cl X).card : ℝ) ≤ 625 * X.card := by
    exact_mod_cast T.clos_b X hL hX h16
  linarith

/-- Lemma 1 (c) for a line. -/
theorem clos_c [DecidableEq A] (hL : 81 ≤ L) (hX : Conn T.clos_graph X) :
    (1 + 1 / 625 : ℝ) * (((T.clos_cl X).card - 16 : ℕ) : ℝ) ≤ ((X.card - 16 : ℕ) : ℝ) := by
  have h : 626 * ((T.clos_cl X).card - 16) ≤ 625 * (X.card - 16) := by
    by_cases h : X.card ≤ 16
    · have := T.clos_a X (by omega) ⟨hX, h⟩
      omega
    · have := T.clos_b X hL hX (by omega)
      omega
  have h' : (626 * ((T.clos_cl X).card - 16 : ℕ) : ℝ) ≤ 625 * (X.card - 16 : ℕ) := by
    exact_mod_cast h
  linarith

end clos_Line

end Rg
