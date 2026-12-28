import FixedCoupling.RgClos2

/-!
# Sums over polymers: Lemma 7 of `notes/t6_combinatorics.md`

`clos_count`: in a graph in which every vertex has at most `Δ` neighbours the number of connected
sets of `n` vertices that contain a given vertex is at most `Δ ^ (2 (n - 1))`; it is formulated as
finiteness of the set together with a bound of its `ncard`. `clos_count_grid` is the case of blocks
of `ℤ⁴` (`Δ = 80`, bound `6400 ^ n`), `clos_count_torus` that of the torus.

`clos_sum`, `clos_tail`: if `12800 ρ^a ≤ 1`, the sum of `A(X)^a` over all connected `X` that
contain `b` converges and is at most `6400^17`, and the part with `|X| ≥ n > 16` is at most
`6400^17 (6400 ρ^a)^(n - 16)`. These are stated for every graph with at most 80 neighbours;
`clos_sum_grid`, `clos_tail_grid`, `clos_sum_torus`, `clos_tail_torus` are the two cases of the text.

Differences from the text: `a` is any real number and only `ρ > 0` is asked (the text has
`0 < ρ < 1`). The walk around `X` is built by adding one block after the other, with a detour of two
steps, instead of from a spanning tree. On the torus the number of blocks in each direction is any
`N ≥ 1`.
-/

open Finset

namespace Rg

variable {α : Type*} [DecidableEq α]

/-- A connected polymer has an edge from any proper non-empty part to the rest. -/
theorem clos_edge (G : SimpleGraph α) (X Y : Finset α) (hX : Conn G X) (hYX : Y ⊆ X)
    (hY : Y.Nonempty) (hne : Y ≠ X) : ∃ y ∈ Y, ∃ v ∈ X, v ∉ Y ∧ G.Adj y v := by
  obtain ⟨a, ha⟩ := hY
  obtain ⟨b, hb, hbY⟩ : ∃ b ∈ X, b ∉ Y := by
    by_contra h
    push Not at h
    exact hne (Finset.Subset.antisymm hYX h)
  obtain ⟨p⟩ := hX.preconnected ⟨a, hYX ha⟩ ⟨b, hb⟩
  have key : ∀ (u v : (X : Set α)), (G.induce (X : Set α)).Walk u v →
      (u : α) ∈ Y → (v : α) ∉ Y → ∃ y ∈ Y, ∃ v ∈ X, v ∉ Y ∧ G.Adj y v := by
    intro u v p
    induction p with
    | nil => intro h1 h2; exact absurd h1 h2
    | @cons u v w h p ih =>
      intro h1 h2
      by_cases e : (v : α) ∈ Y
      · exact ih e h2
      · exact ⟨u, h1, v, v.2, e, h⟩
  exact key _ _ p ha hbY

/-- A connected polymer is its only component. -/
theorem clos_comps (G : SimpleGraph α) (X : Finset α) (hX : Conn G X) : comps G X = {X} := by
  ext Y
  simp only [comps, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
  constructor
  · rintro ⟨hYX, hY, hs⟩
    by_contra hne
    obtain ⟨⟨a, ha⟩⟩ := hY.nonempty
    obtain ⟨y, hy, v, hv, hvY, hadj⟩ := clos_edge G X Y hX hYX ⟨a, ha⟩ hne
    exact hs y hy v hv hvY hadj
  · rintro rfl
    exact ⟨Finset.Subset.refl _, hX, fun _ _ y hy h => absurd hy h⟩

/-- The weight of a connected polymer. -/
theorem clos_wt (G : SimpleGraph α) (ρ : ℝ) (X : Finset α) (hX : Conn G X) :
    wt G ρ X = ρ ^ (X.card - 16) := by
  rw [wt, clos_comps G X hX, Finset.prod_singleton]

/-- A closed walk from `b` with `2 (k - 1)` steps through exactly `k` blocks of `X`. -/
theorem clos_walk (G : SimpleGraph α) (X : Finset α) (hX : Conn G X) (b : α) (hb : b ∈ X)
    (k : ℕ) (hk : k + 1 ≤ X.card) : ∃ Y ⊆ X, Y.card = k + 1 ∧
      ∃ p : G.Walk b b, p.length = 2 * k ∧ p.support.toFinset = Y := by
  induction k with
  | zero =>
    exact ⟨{b}, by simpa using hb, by simp, SimpleGraph.Walk.nil, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨Y, hYX, hYc, p, hp, hpY⟩ := ih (by omega)
    obtain ⟨y, hy, v, hv, hvY, hadj⟩ := clos_edge G X Y hX hYX
      (Finset.card_pos.1 (by omega)) (fun h => by rw [h] at hYc; omega)
    have hyp : y ∈ p.support := by rw [← hpY] at hy; simpa using hy
    refine ⟨insert v Y, Finset.insert_subset hv hYX, by
      rw [Finset.card_insert_of_notMem hvY, hYc],
      (p.takeUntil y hyp).append (SimpleGraph.Walk.cons hadj
        (SimpleGraph.Walk.cons hadj.symm (p.dropUntil y hyp))), ?_, ?_⟩
    · have := congrArg SimpleGraph.Walk.length (p.take_spec hyp)
      rw [SimpleGraph.Walk.length_append] at this
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_cons]
      omega
    · have h1 : ∀ z, z ∈ p.support ↔
          z ∈ (p.takeUntil y hyp).support ∨ z ∈ (p.dropUntil y hyp).support := fun z => by
        rw [← SimpleGraph.Walk.mem_support_append_iff, p.take_spec hyp]
      ext z
      rw [Finset.mem_insert, ← hpY, List.mem_toFinset, List.mem_toFinset,
        SimpleGraph.Walk.mem_support_append_iff, h1 z, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_cons, List.mem_cons, List.mem_cons]
      have h2 : y ∈ (p.dropUntil y hyp).support := SimpleGraph.Walk.start_mem_support _
      constructor
      · rintro (h | rfl | rfl | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h2)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | h | h)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))

/-- The sets of vertices of walks of length `m` that start at `x`, if `N x` contains the neighbours
of `x`. -/
def clos_reach (N : α → Finset α) : ℕ → α → Finset (Finset α)
  | 0, x => {{x}}
  | m + 1, x => (N x).biUnion fun y => (clos_reach N m y).image (insert x)

theorem clos_reach_card (N : α → Finset α) (Δ : ℕ) (hN : ∀ x, (N x).card ≤ Δ) (m : ℕ) :
    ∀ x, (clos_reach N m x).card ≤ Δ ^ m := by
  induction m with
  | zero => intro x; simp [clos_reach]
  | succ m ih =>
    intro x
    rw [clos_reach]
    refine (Finset.card_biUnion_le_card_mul _ _ (Δ ^ m) fun y _ =>
      Finset.card_image_le.trans (ih y)).trans ?_
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (hN x)

theorem clos_mem_reach (G : SimpleGraph α) (N : α → Finset α) (hN : ∀ x y, G.Adj x y → y ∈ N x)
    {x y : α} (p : G.Walk x y) : p.support.toFinset ∈ clos_reach N p.length x := by
  induction p with
  | nil => simp [clos_reach]
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.length_cons, clos_reach, Finset.mem_biUnion]
    refine ⟨v, hN _ _ h, Finset.mem_image.2 ⟨_, ih, ?_⟩⟩
    rw [SimpleGraph.Walk.support_cons, List.toFinset_cons]

theorem clos_subset_reach (G : SimpleGraph α) (N : α → Finset α)
    (hN : ∀ x y, G.Adj x y → y ∈ N x) (b : α) (n : ℕ) (X : Finset α) (hX : Conn G X)
    (hb : b ∈ X) (hn : X.card = n) : X ∈ clos_reach N (2 * (n - 1)) b := by
  have h0 : 0 < X.card := Finset.card_pos.2 ⟨b, hb⟩
  obtain ⟨Y, hYX, hYc, p, hp, hpY⟩ := clos_walk G X hX b hb (n - 1) (by omega)
  have : Y = X := Finset.eq_of_subset_of_card_le hYX (by omega)
  rw [← this, ← hpY, ← hp]
  exact clos_mem_reach G N hN p

/-- **Lemma 7, the count**, for a graph with at most `Δ` neighbours of each vertex. -/
theorem clos_count (G : SimpleGraph α) (N : α → Finset α) (hN : ∀ x y, G.Adj x y → y ∈ N x)
    (Δ : ℕ) (hΔ : ∀ x, (N x).card ≤ Δ) (b : α) (n : ℕ) :
    {X : Finset α | Conn G X ∧ b ∈ X ∧ X.card = n}.Finite ∧
      {X : Finset α | Conn G X ∧ b ∈ X ∧ X.card = n}.ncard ≤ Δ ^ (2 * (n - 1)) := by
  have hsub : {X : Finset α | Conn G X ∧ b ∈ X ∧ X.card = n} ⊆
      (clos_reach N (2 * (n - 1)) b : Set (Finset α)) :=
    fun X hX => clos_subset_reach G N hN b n X hX.1 hX.2.1 hX.2.2
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact clos_reach_card N Δ hΔ _ b

/-- The same for finite families of polymers, with `Δ = 80` and the bound of the text. -/
theorem clos_count_fin (G : SimpleGraph α) (N : α → Finset α) (hN : ∀ x y, G.Adj x y → y ∈ N x)
    (hΔ : ∀ x, (N x).card ≤ 80) (b : α) (n : ℕ) (F : Finset (Finset α))
    (hF : ∀ X ∈ F, Conn G X ∧ b ∈ X ∧ X.card = n) : F.card ≤ 6400 ^ n := by
  have hsub : F ⊆ clos_reach N (2 * (n - 1)) b := fun X hX =>
    clos_subset_reach G N hN b n X (hF X hX).1 (hF X hX).2.1 (hF X hX).2.2
  refine ((Finset.card_le_card hsub).trans (clos_reach_card N 80 hΔ _ b)).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Partial sums of the geometric series. -/
theorem clos_geom {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) (m : ℕ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, m ≤ k) : ∑ k ∈ s, x ^ k ≤ 2 * x ^ m := by
  have hlt : x < 1 := by linarith
  have hsum := summable_geometric_of_lt_one h0 hlt
  have e : ∑ k ∈ s, x ^ k = x ^ m * ∑ k ∈ s, x ^ (k - m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by rw [← pow_add, Nat.add_sub_cancel' (hs k hk)]
  have h2 : ∑ k ∈ s, x ^ (k - m) ≤ 2 := by
    have : ∑ k ∈ s, x ^ (k - m) = ∑ j ∈ s.image (· - m), x ^ j := by
      rw [Finset.sum_image]
      intro a ha b hb hab
      have := hs a ha
      have := hs b hb
      simp only at hab
      omega
    rw [this]
    calc _ ≤ ∑' j, x ^ j := hsum.sum_le_tsum _ fun j _ => pow_nonneg h0 j
      _ = (1 - x)⁻¹ := tsum_geometric_of_lt_one h0 hlt
      _ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
  rw [e]
  nlinarith [pow_nonneg h0 m]

/-- Sorting a finite sum over polymers by the number of blocks. -/
theorem clos_sum_card (G : SimpleGraph α) (N : α → Finset α) (hN : ∀ x y, G.Adj x y → y ∈ N x)
    (hΔ : ∀ x, (N x).card ≤ 80) (b : α) (q : ℝ) (hq : 0 ≤ q) (F : Finset (Finset α))
    (hF : ∀ X ∈ F, Conn G X ∧ b ∈ X) :
    ∑ X ∈ F, q ^ (X.card - 16) ≤ ∑ k ∈ F.image Finset.card, (6400 : ℝ) ^ k * q ^ (k - 16) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image Finset.card) (g := Finset.card)
    (fun X hX => Finset.mem_image_of_mem _ hX)]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : ∑ X ∈ F with X.card = k, q ^ (X.card - 16) =
      ((F.filter fun X => X.card = k).card : ℝ) * q ^ (k - 16) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun X hX => by rw [(Finset.mem_filter.1 hX).2]
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq _)
  exact_mod_cast clos_count_fin G N hN hΔ b k _ fun X hX =>
    ⟨(hF X (Finset.mem_filter.1 hX).1).1, (hF X (Finset.mem_filter.1 hX).1).2,
      (Finset.mem_filter.1 hX).2⟩

/-- The part with at least `n > 16` blocks, finite sums. -/
theorem clos_tail_fin (G : SimpleGraph α) (N : α → Finset α) (hN : ∀ x y, G.Adj x y → y ∈ N x)
    (hΔ : ∀ x, (N x).card ≤ 80) (b : α) (q : ℝ) (hq : 0 ≤ q) (hq1 : 12800 * q ≤ 1) (n : ℕ)
    (hn : 16 ≤ n) (F : Finset (Finset α)) (hF : ∀ X ∈ F, Conn G X ∧ b ∈ X ∧ n ≤ X.card) :
    ∑ X ∈ F, q ^ (X.card - 16) ≤ 2 * 6400 ^ 16 * (6400 * q) ^ (n - 16) := by
  refine (clos_sum_card G N hN hΔ b q hq F fun X hX => ⟨(hF X hX).1, (hF X hX).2.1⟩).trans ?_
  have hk : ∀ k ∈ F.image Finset.card, n ≤ k := by
    intro k hk
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hk
    exact (hF X hX).2.2
  have e : ∑ k ∈ F.image Finset.card, (6400 : ℝ) ^ k * q ^ (k - 16) =
      6400 ^ 16 * ∑ j ∈ (F.image Finset.card).image (· - 16), (6400 * q) ^ j := by
    rw [Finset.sum_image (s := F.image Finset.card) (g := fun k => k - 16), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun k hk' => ?_
      have h := hk k hk'
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (hn.trans h)
      rw [Nat.add_sub_cancel_left, pow_add, mul_pow]
      ring
    · intro x hx y hy hxy
      have := hk x hx
      have := hk y hy
      simp only at hxy
      omega
  rw [e]
  have h := clos_geom (x := 6400 * q) (by positivity) (by linarith) (n - 16)
    ((F.image Finset.card).image (· - 16)) (by
      intro j hj
      obtain ⟨k, hk', rfl⟩ := Finset.mem_image.1 hj
      have := hk k hk'
      change n - 16 ≤ k - 16
      omega)
  calc _ ≤ (6400 : ℝ) ^ 16 * (2 * (6400 * q) ^ (n - 16)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- All polymers that contain `b`, finite sums; the bound `4 · 6400^16` is below `6400^17`. -/
theorem clos_sum_fin (G : SimpleGraph α) (N : α → Finset α) (hN : ∀ x y, G.Adj x y → y ∈ N x)
    (hΔ : ∀ x, (N x).card ≤ 80) (b : α) (q : ℝ) (hq : 0 ≤ q) (hq1 : 12800 * q ≤ 1)
    (F : Finset (Finset α)) (hF : ∀ X ∈ F, Conn G X ∧ b ∈ X) :
    ∑ X ∈ F, q ^ (X.card - 16) ≤ 6400 ^ 17 := by
  rw [← Finset.sum_filter_add_sum_filter_not F fun X => 16 ≤ X.card]
  have h1 := clos_tail_fin G N hN hΔ b q hq hq1 16 le_rfl (F.filter fun X => 16 ≤ X.card)
    fun X hX => ⟨(hF X (Finset.mem_filter.1 hX).1).1, (hF X (Finset.mem_filter.1 hX).1).2,
      (Finset.mem_filter.1 hX).2⟩
  have h2 := clos_sum_card G N hN hΔ b q hq (F.filter fun X => ¬ 16 ≤ X.card)
    fun X hX => hF X (Finset.mem_filter.1 hX).1
  have h3 : ∑ k ∈ (F.filter fun X => ¬ 16 ≤ X.card).image Finset.card,
      (6400 : ℝ) ^ k * q ^ (k - 16) ≤ ∑ k ∈ Finset.range 16, (6400 : ℝ) ^ k := by
    have hs : (F.filter fun X => ¬ 16 ≤ X.card).image Finset.card ⊆ Finset.range 16 := by
      intro k hk
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_range.2 (not_le.1 (Finset.mem_filter.1 hX).2)
    refine le_trans (Finset.sum_le_sum fun k hk => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hs fun k _ _ => by positivity)
    have := Finset.mem_range.1 (hs hk)
    rw [show k - 16 = 0 by omega, pow_zero, mul_one]
  have h4 : ∑ k ∈ Finset.range 16, (6400 : ℝ) ^ k ≤ 6400 ^ 16 := by
    norm_num [Finset.sum_range_succ]
  have h5 : (2 * 6400 ^ 16 * (6400 * q) ^ (16 - 16) : ℝ) = 2 * 6400 ^ 16 := by simp
  rw [h5] at h1
  have h6 : (6400 : ℝ) ^ 17 = 6400 * 6400 ^ 16 := by ring
  have h7 : (0 : ℝ) < 6400 ^ 16 := by positivity
  rw [h6]
  linarith

theorem clos_wt_rpow (G : SimpleGraph α) (ρ a : ℝ) (hρ : 0 < ρ) (X : Finset α) (hX : Conn G X) :
    wt G ρ X ^ a = (ρ ^ a) ^ (X.card - 16) := by
  rw [clos_wt G ρ X hX, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le,
    ← Real.rpow_mul hρ.le, mul_comm]

/-- **Lemma 7, the sum.** -/
theorem clos_sum (G : SimpleGraph α) (N : α → Finset α) (hN : ∀ x y, G.Adj x y → y ∈ N x)
    (hΔ : ∀ x, (N x).card ≤ 80) (b : α) (ρ a : ℝ) (hρ : 0 < ρ) (h : 12800 * ρ ^ a ≤ 1) :
    Summable (fun X : {X : Finset α // Conn G X ∧ b ∈ X} => wt G ρ X ^ a) ∧
      ∑' X : {X : Finset α // Conn G X ∧ b ∈ X}, wt G ρ X ^ a ≤ 6400 ^ 17 := by
  have hq : 0 ≤ ρ ^ a := Real.rpow_nonneg hρ.le a
  have key : ∀ F : Finset {X : Finset α // Conn G X ∧ b ∈ X},
      ∑ X ∈ F, wt G ρ X ^ a ≤ 6400 ^ 17 := by
    intro F
    have := clos_sum_fin G N hN hΔ b (ρ ^ a) hq h (F.map (Function.Embedding.subtype _))
      fun X hX => by
        obtain ⟨Y, -, rfl⟩ := Finset.mem_map.1 hX
        exact Y.2
    rw [Finset.sum_map] at this
    refine le_trans (le_of_eq ?_) this
    exact Finset.sum_congr rfl fun X _ => clos_wt_rpow G ρ a hρ X X.2.1
  have h0 : ∀ X : {X : Finset α // Conn G X ∧ b ∈ X}, 0 ≤ wt G ρ X ^ a := fun X => by
    rw [clos_wt_rpow G ρ a hρ X X.2.1]; positivity
  exact ⟨summable_of_sum_le h0 key, Real.tsum_le_of_sum_le h0 key⟩

/-- **Lemma 7, the tail.** -/
theorem clos_tail (G : SimpleGraph α) (N : α → Finset α) (hN : ∀ x y, G.Adj x y → y ∈ N x)
    (hΔ : ∀ x, (N x).card ≤ 80) (b : α) (ρ a : ℝ) (hρ : 0 < ρ) (h : 12800 * ρ ^ a ≤ 1)
    (n : ℕ) (hn : 16 < n) :
    Summable (fun X : {X : Finset α // Conn G X ∧ b ∈ X ∧ n ≤ X.card} => wt G ρ X ^ a) ∧
      ∑' X : {X : Finset α // Conn G X ∧ b ∈ X ∧ n ≤ X.card}, wt G ρ X ^ a ≤
        6400 ^ 17 * (6400 * ρ ^ a) ^ (n - 16) := by
  have hq : 0 ≤ ρ ^ a := Real.rpow_nonneg hρ.le a
  have key : ∀ F : Finset {X : Finset α // Conn G X ∧ b ∈ X ∧ n ≤ X.card},
      ∑ X ∈ F, wt G ρ X ^ a ≤ 6400 ^ 17 * (6400 * ρ ^ a) ^ (n - 16) := by
    intro F
    have := clos_tail_fin G N hN hΔ b (ρ ^ a) hq h n hn.le (F.map (Function.Embedding.subtype _))
      fun X hX => by
        obtain ⟨Y, -, rfl⟩ := Finset.mem_map.1 hX
        exact Y.2
    rw [Finset.sum_map] at this
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · exact Finset.sum_congr rfl fun X _ => clos_wt_rpow G ρ a hρ X X.2.1
    · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h0 : ∀ X : {X : Finset α // Conn G X ∧ b ∈ X ∧ n ≤ X.card}, 0 ≤ wt G ρ X ^ a := fun X => by
    rw [clos_wt_rpow G ρ a hρ X X.2.1]; positivity
  exact ⟨summable_of_sum_le h0 key, Real.tsum_le_of_sum_le h0 key⟩

/-! ### Blocks of `ℤ⁴` and of the torus have at most 80 neighbours -/

/-- The cube of side three without its centre. -/
def clos_nbhd {A : Type*} [DecidableEq A] (nb : A → Finset A) (x : Fin 4 → A) :
    Finset (Fin 4 → A) := (Fintype.piFinset fun i => nb (x i)).erase x

theorem clos_nbhd_card {A : Type*} [DecidableEq A] (nb : A → Finset A)
    (h3 : ∀ x, (nb x).card ≤ 3) (hs : ∀ x, x ∈ nb x) (x : Fin 4 → A) :
    (clos_nbhd nb x).card ≤ 80 := by
  rw [clos_nbhd, Finset.card_erase_of_mem (Fintype.mem_piFinset.2 fun i => hs (x i)),
    Fintype.card_piFinset]
  have : ∏ i : Fin 4, (nb (x i)).card ≤ ∏ _i : Fin 4, 3 :=
    Finset.prod_le_prod fun i _ => h3 _
  simp at this
  omega

def clos_nbZ (x : ℤ) : Finset ℤ := Finset.Icc (x - 1) (x + 1)

def clos_nbT (N : ℕ) (x : ZMod N) : Finset (ZMod N) := {x - 1, x, x + 1}

theorem clos_nbZ_mem (x y : Fin 4 → ℤ) (h : grid.Adj x y) : y ∈ clos_nbhd clos_nbZ x :=
  Finset.mem_erase.2 ⟨h.1.symm, Fintype.mem_piFinset.2 fun i => by
    have := h.2 i
    rw [abs_le] at this
    rw [clos_nbZ, Finset.mem_Icc]
    omega⟩

theorem clos_nbZ_card (x : Fin 4 → ℤ) : (clos_nbhd clos_nbZ x).card ≤ 80 :=
  clos_nbhd_card _ (fun x => by rw [clos_nbZ, Int.card_Icc]; omega)
    (fun x => by rw [clos_nbZ, Finset.mem_Icc]; omega) x

theorem clos_nbT_mem (N : ℕ) (x y : Fin 4 → ZMod N) (h : (clos_torus N).Adj x y) :
    y ∈ clos_nbhd (clos_nbT N) x :=
  Finset.mem_erase.2 ⟨h.1.symm, Fintype.mem_piFinset.2 fun i => by
    simp only [clos_nbT, Finset.mem_insert, Finset.mem_singleton]
    rcases h.2 i with h | h | h
    · exact Or.inr (Or.inl h.symm)
    · left; rw [h]; ring
    · exact Or.inr (Or.inr h)⟩

theorem clos_nbT_card (N : ℕ) (x : Fin 4 → ZMod N) : (clos_nbhd (clos_nbT N) x).card ≤ 80 :=
  clos_nbhd_card _ (fun _ => Finset.card_le_three) (fun x => by simp [clos_nbT]) x

theorem clos_pow_80 (n : ℕ) : 80 ^ (2 * (n - 1)) ≤ 6400 ^ n := by
  rw [pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Lemma 7** for `ℤ⁴`: a block lies in at most `6400 ^ n` connected polymers of `n` blocks. -/
theorem clos_count_grid (b : Fin 4 → ℤ) (n : ℕ) :
    {X : Finset (Fin 4 → ℤ) | Conn grid X ∧ b ∈ X ∧ X.card = n}.Finite ∧
      {X : Finset (Fin 4 → ℤ) | Conn grid X ∧ b ∈ X ∧ X.card = n}.ncard ≤ 6400 ^ n :=
  have h := clos_count grid _ clos_nbZ_mem 80 clos_nbZ_card b n
  ⟨h.1, h.2.trans (clos_pow_80 n)⟩

/-- **Lemma 7** for `ℤ⁴`: the sum over all connected polymers that contain `b`. -/
theorem clos_sum_grid (b : Fin 4 → ℤ) (ρ a : ℝ) (hρ : 0 < ρ) (h : 12800 * ρ ^ a ≤ 1) :
    Summable (fun X : {X : Finset (Fin 4 → ℤ) // Conn grid X ∧ b ∈ X} => wt grid ρ X ^ a) ∧
      ∑' X : {X : Finset (Fin 4 → ℤ) // Conn grid X ∧ b ∈ X}, wt grid ρ X ^ a ≤ 6400 ^ 17 :=
  clos_sum grid _ clos_nbZ_mem clos_nbZ_card b ρ a hρ h

/-- **Lemma 7** for `ℤ⁴`: the part with `|X| ≥ n > 16`. -/
theorem clos_tail_grid (b : Fin 4 → ℤ) (ρ a : ℝ) (hρ : 0 < ρ) (h : 12800 * ρ ^ a ≤ 1)
    (n : ℕ) (hn : 16 < n) :
    Summable (fun X : {X : Finset (Fin 4 → ℤ) // Conn grid X ∧ b ∈ X ∧ n ≤ X.card} =>
      wt grid ρ X ^ a) ∧
    ∑' X : {X : Finset (Fin 4 → ℤ) // Conn grid X ∧ b ∈ X ∧ n ≤ X.card}, wt grid ρ X ^ a ≤
      6400 ^ 17 * (6400 * ρ ^ a) ^ (n - 16) :=
  clos_tail grid _ clos_nbZ_mem clos_nbZ_card b ρ a hρ h n hn

/-- **Lemma 7** on the torus: the count. -/
theorem clos_count_torus (N : ℕ) (b : Fin 4 → ZMod N) (n : ℕ) :
    {X : Finset (Fin 4 → ZMod N) | Conn (clos_torus N) X ∧ b ∈ X ∧ X.card = n}.Finite ∧
      {X : Finset (Fin 4 → ZMod N) | Conn (clos_torus N) X ∧ b ∈ X ∧ X.card = n}.ncard ≤
        6400 ^ n :=
  have h := clos_count (clos_torus N) _ (clos_nbT_mem N) 80 (clos_nbT_card N) b n
  ⟨h.1, h.2.trans (clos_pow_80 n)⟩

/-- **Lemma 7** on the torus: the sum. -/
theorem clos_sum_torus (N : ℕ) (b : Fin 4 → ZMod N) (ρ a : ℝ) (hρ : 0 < ρ)
    (h : 12800 * ρ ^ a ≤ 1) :
    Summable (fun X : {X : Finset (Fin 4 → ZMod N) // Conn (clos_torus N) X ∧ b ∈ X} =>
      wt (clos_torus N) ρ X ^ a) ∧
    ∑' X : {X : Finset (Fin 4 → ZMod N) // Conn (clos_torus N) X ∧ b ∈ X},
      wt (clos_torus N) ρ X ^ a ≤ 6400 ^ 17 :=
  clos_sum (clos_torus N) _ (clos_nbT_mem N) (clos_nbT_card N) b ρ a hρ h

/-- **Lemma 7** on the torus: the part with `|X| ≥ n > 16`. -/
theorem clos_tail_torus (N : ℕ) (b : Fin 4 → ZMod N) (ρ a : ℝ) (hρ : 0 < ρ)
    (h : 12800 * ρ ^ a ≤ 1) (n : ℕ) (hn : 16 < n) :
    Summable (fun X : {X : Finset (Fin 4 → ZMod N) //
      Conn (clos_torus N) X ∧ b ∈ X ∧ n ≤ X.card} => wt (clos_torus N) ρ X ^ a) ∧
    ∑' X : {X : Finset (Fin 4 → ZMod N) // Conn (clos_torus N) X ∧ b ∈ X ∧ n ≤ X.card},
      wt (clos_torus N) ρ X ^ a ≤ 6400 ^ 17 * (6400 * ρ ^ a) ^ (n - 16) :=
  clos_tail (clos_torus N) _ (clos_nbT_mem N) (clos_nbT_card N) b ρ a hρ h n hn

/-! ### Lemma 1 (c) for the weights -/

/-- `A(X) ≤ A_+(X')^(1 + ξ)` for connected `X`, `0 < ρ ≤ 1`, `L ≥ 81` (Lemma 1 (c) in the form in
which the text uses it). -/
theorem clos_wt_closure (L : ℕ) (hL : 81 ≤ L) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (X : Finset (Fin 4 → ℤ)) (hX : Conn grid X) :
    wt grid ρ X ≤ wt grid ρ (clos L X) ^ (1 + 1 / 625 : ℝ) := by
  rw [clos_wt grid ρ X hX, clos_wt grid ρ _ (clos_conn L (by omega) X hX), ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
  refine Real.rpow_le_rpow_of_exponent_ge hρ hρ1 ?_
  rw [mul_comm]
  exact clos_lemma1c L hL X hX

/-- The same on the torus. -/
theorem clos_wt_closure_torus (L M : ℕ) [NeZero L] [NeZero M] (hM : 4 ≤ M) (hL : 81 ≤ L) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (X : Finset (Fin 4 → ZMod (L * M)))
    (hX : Conn (clos_torus (L * M)) X) :
    wt (clos_torus (L * M)) ρ X ≤
      wt (clos_torus M) ρ (clos_tcl L M X) ^ (1 + 1 / 625 : ℝ) := by
  rw [clos_wt _ ρ X hX, clos_wt _ ρ _ (clos_torus_conn L M hM X hX), ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
  refine Real.rpow_le_rpow_of_exponent_ge hρ hρ1 ?_
  rw [mul_comm]
  exact clos_torus1c L M hM hL X hX

end Rg
