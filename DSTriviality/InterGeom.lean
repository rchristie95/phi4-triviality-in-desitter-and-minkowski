import DSTriviality.MixingThm

/-!
# Intersections: the deterministic part of `lem:inter`

The spins carry a radius `ρ`, and edges of the current change it by at most one.  A current `n` with sources `X`, `Y` has a backbone
from `X`.  Outside four events the crossing cluster of an annulus is unique, and it contains every spin in the middle of the annulus
that is connected to `X`.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

variable {S : Type*} [Fintype S] [DecidableEq S] {nxt : S → Finset (Sym2 S) → Option S}

/-! ## Paths -/

/-- The first exit of a path from `P`. -/
lemma first_exit {U : Finset (Sym2 S)} {P : Finset S} {x y : S} (h : con U x y) (hx : x ∈ P) (hy : y ∉ P) :
    ∃ a ∈ P, ∃ a' ∉ P, s(a, a') ∈ U ∧ con {e ∈ U | ∀ v ∈ e, v ∈ P} x a := by
  obtain ⟨a', ha', a, ha, e, c⟩ := last_exit (T := Pᶜ) (con_symm h) (mem_compl.2 hy) (fun k => mem_compl.1 k hx)
  refine ⟨a, by by_contra k; exact ha (mem_compl.2 k), a', mem_compl.1 ha', by rwa [Sym2.eq_swap], con_symm (con_mono (fun e he => ?_) c)⟩
  obtain ⟨h1, h2⟩ := mem_sdiff.1 he
  refine mem_filter.2 ⟨h1, fun v hv => ?_⟩
  by_contra k
  exact h2 (mem_touch.2 ⟨v, mem_compl.2 k, hv⟩)

variable (ρ : S → ℕ)

/-- The edges with both ends in the annulus. -/
def ring (r s : ℕ) : Finset (Sym2 S) := {e | ∀ v ∈ e, r ≤ ρ v ∧ ρ v ≤ s}

/-- A connection off `R` between the ball of radius `r` and the outside of that of radius `s`. -/
def Off (R : Finset (Sym2 S)) (r s : ℕ) (m : Sym2 S → ℕ) : Prop := ∃ x y, ρ x ≤ r ∧ s < ρ y ∧ con (pos Rᶜ m) x y

/-- Edges change the radius by at most one. -/
def Stp (m : Sym2 S → ℕ) : Prop := ∀ a b, m s(a, b) ≠ 0 → ρ b ≤ ρ a + 1

variable {ρ}

/-- A path that starts between `m₁` and `M₁` and ends inside meets `G`, or makes a connection off `R`. -/
lemma reach {m : Sym2 S → ℕ} (hs : Stp ρ m) {R U : Finset (Sym2 S)} {G : Set S} (hR : ∀ e ∈ R, ∃ v ∈ G, v ∈ e)
    (hU : U ⊆ pos univ m) {n₁ m₁ M₁ N₁ : ℕ} (h1 : n₁ ≤ m₁) (h3 : M₁ ≤ N₁) {v x : S} (hv : m₁ < ρ v) (hv' : ρ v ≤ M₁)
    (hx : ρ x ≤ n₁) (c : con U v x) :
    (∃ z ∈ G, n₁ ≤ ρ z ∧ ρ z ≤ N₁ + 1 ∧ con {e ∈ U | ∀ v ∈ e, n₁ ≤ ρ v ∧ ρ v ≤ N₁ + 1} v z) ∨ Off ρ R n₁ m₁ m ∨ Off ρ R M₁ N₁ m := by
  classical
  by_cases hG : v ∈ G
  · exact Or.inl ⟨v, hG, by omega, by omega, Relation.ReflTransGen.refl⟩
  set P : Finset S := {z | z ∉ G ∧ n₁ < ρ z ∧ ρ z ≤ N₁} with hP
  have mP : ∀ {z}, z ∈ P ↔ z ∉ G ∧ n₁ < ρ z ∧ ρ z ≤ N₁ := by simp [hP]
  obtain ⟨a, ha, a', ha', e, d⟩ := first_exit c (mP.2 ⟨hG, by omega, by omega⟩) fun k => by have := (mP.1 k).2.1; omega
  have ha := mP.1 ha
  have em := (mem_filter.1 (hU e)).2
  have s1 := hs a a' em
  have s2 := hs a' a (by rwa [Sym2.eq_swap])
  by_cases hG' : a' ∈ G
  · refine Or.inl ⟨a', hG', by omega, by omega, (con_mono (fun f hf => ?_) d).tail (mem_filter.2 ⟨e, fun z hz => ?_⟩)⟩
    · obtain ⟨f1, f2⟩ := mem_filter.1 hf
      exact mem_filter.2 ⟨f1, fun z hz => by have := (mP.1 (f2 z hz)).2; omega⟩
    · rcases Sym2.mem_iff.1 hz with rfl | rfl <;> omega
  · -- the path does not touch `G`
    have free : ∀ f, f ∈ U → (∀ z ∈ f, z ∉ G) → f ∈ pos Rᶜ m := fun f hf h => by
      refine mem_filter.2 ⟨mem_compl.2 fun k => ?_, (mem_filter.1 (hU hf)).2⟩
      obtain ⟨z, h1, h2⟩ := hR f k
      exact h z h2 h1
    have c' : con (pos Rᶜ m) v a' := by
      refine (con_mono (fun f hf => ?_) d).tail (free _ e fun z hz => ?_)
      · obtain ⟨f1, f2⟩ := mem_filter.1 hf
        exact free f f1 fun z hz => (mP.1 (f2 z hz)).1
      · rcases Sym2.mem_iff.1 hz with rfl | rfl
        · exact ha.1
        · exact hG'
    by_cases k : ρ a' ≤ n₁
    · exact Or.inr (Or.inl ⟨a', v, k, hv, con_symm c'⟩)
    · refine Or.inr (Or.inr ⟨v, a', hv', ?_, c'⟩)
      by_contra k'
      exact ha' (mP.2 ⟨hG', by omega, by omega⟩)

/-! ## The backbone -/

/-- The backbone leaves `A` and later enters `B`. -/
def Ret (nxt : S → Finset (Sym2 S) → Option S) (A B : Finset S) (X : S) (n : Sym2 S → ℕ) : Prop :=
  ∃ v ∈ A, ∃ v' ∉ A, ∃ u ∉ B, ∃ u' ∈ B, Hit nxt v v' (Hit nxt u u' fun _ _ => True) (X, ∅) n

lemma change {f : ℕ → Prop} {i j : ℕ} (hij : i ≤ j) (hi : f i) (hj : ¬ f j) : ∃ k, i ≤ k ∧ k < j ∧ f k ∧ ¬ f (k + 1) := by
  induction j, hij using Nat.le_induction with
  | base => exact absurd hi hj
  | succ j h ih =>
    by_cases k : f j
    · exact ⟨j, h, j.lt_succ_self, k, hj⟩
    · obtain ⟨l, a, b, c⟩ := ih k
      exact ⟨l, a, by omega, c⟩

/-- A step of the walk either stays or uses an edge with an odd number. -/
lemma run_move (n : Sym2 S → ℕ) (q : S × Finset (Sym2 S)) (t : ℕ) : (run nxt n q (t + 1)).1 = (run nxt n q t).1 ∨
    (nxt (run nxt n q t).1 (run nxt n q t).2 = some (run nxt n q (t + 1)).1
      ∧ ¬ Even (n s((run nxt n q t).1, (run nxt n q (t + 1)).1))) := by
  rw [run_succ']
  set r := run nxt n q t
  rcases h : nxt r.1 r.2 with _ | u
  · left; rw [show r = (r.1, r.2) from rfl, step_none h]
  · have e : step nxt n r = (if Even (n s(r.1, u)) then r.1 else u, insert s(r.1, u) r.2) := step_some h
    by_cases k : Even (n s(r.1, u))
    · left; rw [e, ite_eq_left k]
    · right; rw [e, ite_eq_right k]; exact ⟨rfl, k⟩

lemma run_add (n : Sym2 S → ℕ) (q : S × Finset (Sym2 S)) (i j : ℕ) : run nxt n (run nxt n q i) j = run nxt n q (j + i) :=
  (Function.iterate_add_apply _ j i q).symm

lemma ret_of {A B : Finset S} (hBA : B ⊆ A) {X : S} (hX : X ∈ A) {n : Sym2 S → ℕ} {s t : ℕ} (hst : s ≤ t)
    (hs : (run nxt n (X, ∅) s).1 ∉ A) (ht : (run nxt n (X, ∅) t).1 ∈ B) : Ret nxt A B X n := by
  obtain ⟨i, _, i2, i3, i4⟩ := change (f := fun k => (run nxt n (X, ∅) k).1 ∈ A) (Nat.zero_le s) hX hs
  obtain ⟨j, j1, j2, j3, j4⟩ := change (f := fun k => (run nxt n (X, ∅) k).1 ∉ B) (i := i + 1) (j := t) (by omega)
    (fun k => i4 (hBA k)) (fun k => k ht)
  rw [not_not] at j4
  have mi := (run_move n (X, ∅) i).resolve_left fun k => i4 (k ▸ i3)
  have mj := (run_move n (X, ∅) j).resolve_left fun k => j3 (k ▸ j4)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le j1
  have ad : ∀ d, run nxt n (run nxt n (X, ∅) (i + 1)) d = run nxt n (X, ∅) (i + 1 + d) := fun d => by
    rw [run_add]; congr 1; omega
  refine ⟨_, i3, _, i4, _, j3, _, j4, i, rfl, mi.1, mi.2, d, ?_, ?_, mj.2, trivial⟩
  · rw [ad]
  · rw [ad]; exact mj.1

/-- Two visits in the middle zone are connected within the annulus. -/
lemma run_ring {n m : Sym2 S → ℕ} (hnm : ∀ e, n e ≤ m e) {ℓ ℓ' n₀ N₀ : ℕ} (h1 : ℓ ≤ n₀) (h2 : N₀ ≤ ℓ') {X : S} (hX : ρ X ≤ ℓ)
    (hl : ℓ ≤ ℓ') (f1 : ¬ Ret nxt {v | ρ v ≤ n₀} {v | ρ v ≤ ℓ} X n) (f4 : ¬ Ret nxt {v | ρ v ≤ ℓ'} {v | ρ v ≤ N₀} X n) {s t : ℕ}
    (hst : s ≤ t) (hs : n₀ < ρ (run nxt n (X, ∅) s).1) (ht : ρ (run nxt n (X, ∅) t).1 ≤ N₀) :
    con (pos (ring ρ ℓ ℓ') m) (run nxt n (X, ∅) s).1 (run nxt n (X, ∅) t).1 := by
  have lo : ∀ j, s ≤ j → ℓ < ρ (run nxt n (X, ∅) j).1 := fun j hj => by
    by_contra k
    exact f1 (ret_of (fun v hv => by simp only [mem_filter, mem_univ, true_and] at hv ⊢; omega) (by simp; omega) hj
      (by simpa using hs) (by simpa using k))
  have hi : ∀ j, j ≤ t → ρ (run nxt n (X, ∅) j).1 ≤ ℓ' := fun j hj => by
    by_contra k
    exact f4 (ret_of (fun v hv => by simp only [mem_filter, mem_univ, true_and] at hv ⊢; omega) (by simp; omega) hj
      (by simpa using k) (by simpa using ht))
  clear hs ht
  induction t, hst using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ j h ih =>
    have c := ih fun i hij => hi i (by omega)
    rcases run_move (nxt := nxt) n (X, ∅) j with k | ⟨_, k⟩
    · rw [k]; exact c
    · refine c.tail (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun v hv => ?_⟩, fun h0 => k ?_⟩)
      · rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact ⟨(lo j h).le, hi j (by omega)⟩
        · exact ⟨(lo (j + 1) (by omega)).le, hi _ le_rfl⟩
      · rw [Nat.le_zero.1 ((hnm _).trans_eq h0)]; exact Even.zero

/-! ## Crossing clusters -/

variable (ρ) in
/-- `p` and `q` are joined within the annulus, `p` at the inner and `q` at the outer boundary. -/
def Crs (ℓ ℓ' : ℕ) (m : Sym2 S → ℕ) (p q : S) : Prop := ρ p ≤ ℓ ∧ ℓ' ≤ ρ q ∧ con (pos (ring ρ ℓ ℓ') m) p q

/-- A cluster that reaches from the inside to the outside crosses the annulus. -/
lemma crs_of {m : Sym2 S → ℕ} (hs : Stp ρ m) {ℓ ℓ' : ℕ} (hl : ℓ ≤ ℓ') {X Y : S} (hX : ρ X < ℓ) (hY : ℓ' < ρ Y)
    (c : con (pos univ m) X Y) : ∃ p q, Crs ρ ℓ ℓ' m p q ∧ con (pos univ m) X p := by
  obtain ⟨a, ha, a', ha', e, d⟩ := last_exit (T := {v | ρ v < ℓ}) c (by simpa using hX) (by simp; omega)
  simp only [mem_filter, mem_univ, true_and, not_lt] at ha ha'
  have s1 := hs a a' (mem_filter.1 e).2
  obtain ⟨u, hu, u', hu', e', d'⟩ := first_exit (P := {v | ρ v ≤ ℓ'}) d (by simp; omega) (by simpa using hY)
  simp only [mem_filter, mem_univ, true_and, not_le] at hu hu'
  have s2 := hs u u' (mem_filter.1 (mem_sdiff.1 e').1).2
  refine ⟨a', u, ⟨by omega, by omega, con_mono (fun f hf => ?_) d'⟩, ?_⟩
  · obtain ⟨f1, f2⟩ := mem_filter.1 hf
    obtain ⟨f3, f4⟩ := mem_sdiff.1 f1
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun v hv => ⟨?_, by simpa using f2 v hv⟩⟩, (mem_filter.1 f3).2⟩
    by_contra k
    exact f4 (mem_touch.2 ⟨v, by simpa using k, hv⟩)
  · have back : con (pos univ m) a' Y := con_mono sdiff_subset d
    exact c.trans (con_symm back)

/-- **The deterministic part of `lem:inter`**, for one pair of currents. -/
theorem crossing {n m : Sym2 S → ℕ} (hnm : ∀ e, n e ≤ m e) (hs : Stp ρ m) {ℓ ℓ' n₀ m₀ M₀ N₀ : ℕ} (h1 : ℓ ≤ n₀) (h2 : n₀ + 2 ≤ m₀)
    (h3 : m₀ ≤ M₀) (h4 : M₀ + 2 ≤ N₀) (h5 : N₀ ≤ ℓ') {X : S} (hX : ρ X ≤ ℓ)
    (f1 : ¬ Ret nxt {v | ρ v ≤ n₀} {v | ρ v ≤ ℓ} X n) (f4 : ¬ Ret nxt {v | ρ v ≤ ℓ'} {v | ρ v ≤ N₀} X n)
    (f2 : ¬ Off ρ (fin nxt n (X, ∅)).2 (n₀ + 1) (m₀ - 1) m) (f3 : ¬ Off ρ (fin nxt n (X, ∅)).2 (M₀ + 1) (N₀ - 1) m) :
    (∀ p q p' q', Crs ρ ℓ ℓ' m p q → Crs ρ ℓ ℓ' m p' q' → con (pos (ring ρ ℓ ℓ') m) p p') ∧
    ∀ v, m₀ ≤ ρ v → ρ v ≤ M₀ → con (pos univ m) v X → ∀ p q, Crs ρ ℓ ℓ' m p q → con (pos (ring ρ ℓ ℓ') m) p v := by
  set G : Set S := {v | ∃ t, (run nxt n (X, ∅) t).1 = v} with hG
  have hR : ∀ e ∈ (fin nxt n (X, ∅)).2, ∃ v ∈ G, v ∈ e := fun e he => by
    obtain ⟨j, _, h⟩ := back_touch n X _ e he
    exact ⟨_, ⟨j, rfl⟩, h⟩
  -- visits in the middle zone are connected
  have vis : ∀ z ∈ G, ∀ z' ∈ G, n₀ + 1 ≤ ρ z → ρ z ≤ N₀ - 1 + 1 → n₀ + 1 ≤ ρ z' → ρ z' ≤ N₀ - 1 + 1 →
      con (pos (ring ρ ℓ ℓ') m) z z' := by
    rintro z ⟨s, rfl⟩ z' ⟨t, rfl⟩ a1 a2 a3 a4
    rcases le_total s t with h | h
    · exact run_ring hnm h1 h5 hX (by omega) f1 f4 h (by omega) (by omega)
    · exact con_symm (run_ring hnm h1 h5 hX (by omega) f1 f4 h (by omega) (by omega))
  have sub : ∀ U ⊆ pos univ m, {e ∈ U | ∀ v ∈ e, n₀ + 1 ≤ ρ v ∧ ρ v ≤ N₀ - 1 + 1} ⊆ pos (ring ρ ℓ ℓ') m := fun U hU e he => by
    obtain ⟨e1, e2⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun v hv => by have := e2 v hv; omega⟩, (mem_filter.1 (hU e1)).2⟩
  have go : ∀ U ⊆ pos univ m, ∀ v x, m₀ - 1 < ρ v → ρ v ≤ M₀ + 1 → ρ x ≤ n₀ + 1 → con U v x →
      ∃ z ∈ G, n₀ + 1 ≤ ρ z ∧ ρ z ≤ N₀ - 1 + 1 ∧ con (pos (ring ρ ℓ ℓ') m) v z := fun U hU v x a1 a2 a3 c => by
    rcases reach hs hR hU (n₁ := n₀ + 1) (m₁ := m₀ - 1) (M₁ := M₀ + 1) (N₁ := N₀ - 1) (by omega) (by omega) a1 a2 a3 c with
      ⟨z, z1, z2, z3, z4⟩ | h | h
    · exact ⟨z, z1, z2, z3, con_mono (sub U hU) z4⟩
    · exact absurd h f2
    · exact absurd h f3
  -- a crossing cluster meets the backbone in the middle zone
  have cr : ∀ p q, Crs ρ ℓ ℓ' m p q → ∃ z ∈ G, n₀ + 1 ≤ ρ z ∧ ρ z ≤ N₀ - 1 + 1 ∧ con (pos (ring ρ ℓ ℓ') m) p z := by
    rintro p q ⟨p1, q1, c⟩
    have rs : pos (ring ρ ℓ ℓ') m ⊆ pos univ m := filter_subset_filter _ (subset_univ _)
    obtain ⟨a, ha, a', ha', e, d⟩ := first_exit (P := {v | ρ v ≤ m₀ - 1}) c (by simp; omega) (by simp; omega)
    simp only [mem_filter, mem_univ, true_and, not_le] at ha ha'
    have s1 := hs a a' (mem_filter.1 e).2
    have c' : con (pos (ring ρ ℓ ℓ') m) p a' := (con_mono (filter_subset _ _) d).tail e
    obtain ⟨z, z1, z2, z3, z4⟩ := go _ rs a' p ha' (by omega) (by omega) (con_symm c')
    exact ⟨z, z1, z2, z3, c'.trans z4⟩
  refine ⟨fun p q p' q' c c' => ?_, fun v v1 v2 cv p q c => ?_⟩
  · obtain ⟨z, z1, z2, z3, z4⟩ := cr p q c
    obtain ⟨z', z1', z2', z3', z4'⟩ := cr p' q' c'
    exact (z4.trans (vis z z1 z' z1' z2 z3 z2' z3')).trans (con_symm z4')
  · obtain ⟨z, z1, z2, z3, z4⟩ := cr p q c
    obtain ⟨z', z1', z2', z3', z4'⟩ := go _ Subset.rfl v X (by omega) (by omega) (by omega) cv
    exact (z4.trans (vis z z1 z' z1' z2 z3 z2' z3')).trans (con_symm z4')

end DSTriviality.Current
