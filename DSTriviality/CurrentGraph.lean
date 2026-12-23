import DSTriviality.Currents
import Mathlib.Data.Sym.Sym2

/-!
# Connections in a pair of random currents

The edges are all unordered pairs of spins; a missing edge has coupling zero.

* `switch_con`: `⟨XY⟩ P^{XY,∅}[U ↔ X, H] = ⟨XU⟩⟨UY⟩ P^{XU,UY}[H]`, without the division.
* `coarse`: the bound for a connection of two sets of spins `A`, `B` in `(n+n')|_H`, with `n` on a depleted graph.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The source vector of one spin. -/
abbrev dl (x : S) : S → ZMod 2 := Pi.single x 1

/-- The ends of an edge. -/
def inc (e : Sym2 S) : S → ZMod 2 := Sym2.lift ⟨fun a b => dl a + dl b, fun a b => add_comm _ _⟩ e

@[simp] lemma inc_mk (a b : S) : inc s(a, b) = dl a + dl b := rfl

/-- One unit on the edge `e`. -/
abbrev un (e : Sym2 S) : Sym2 S → ℕ := Pi.single e 1

/-- `x` and `y` are connected by edges in `U`. -/
def con (U : Finset (Sym2 S)) (x y : S) : Prop := Relation.ReflTransGen (fun a b => s(a, b) ∈ U) x y

/-- The edges of `H` on which `m` is not zero. -/
def pos (H : Finset (Sym2 S)) (m : Sym2 S → ℕ) : Finset (Sym2 S) := {e ∈ H | m e ≠ 0}

lemma con_symm {U : Finset (Sym2 S)} {x y : S} (h : con U x y) : con U y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hb ih => exact Relation.ReflTransGen.head (by rwa [Sym2.eq_swap]) ih

lemma con_mono {U U' : Finset (Sym2 S)} (h : U ⊆ U') {x y : S} (c : con U x y) : con U' x y :=
  Relation.ReflTransGen.mono (fun _ _ k => h k) _ _ c

/-- A connection carries a set of edges with sources at its ends. -/
lemma con_edges {U : Finset (Sym2 S)} {x y : S} (h : con U x y) : ∃ T ⊆ U, ∑ e ∈ T, inc e = dl x + dl y := by
  induction h with
  | refl => exact ⟨∅, by simp, by simp [two]⟩
  | @tail b c _ hb ih =>
    obtain ⟨T, h1, h2⟩ := ih
    have e : dl x + dl b + (dl b + dl c) = dl x + dl c := by
      rw [add_assoc, ← add_assoc (dl b), two, zero_add]
    by_cases k : s(b, c) ∈ T
    · refine ⟨T.erase s(b, c), (erase_subset _ _).trans h1, ?_⟩
      exact (mv.1 (sum_erase_add T inc k)).trans (by rw [h2]; exact e)
    · refine ⟨insert s(b, c) T, insert_subset hb h1, ?_⟩
      rw [sum_insert k, h2, add_comm]; exact e

/-- A connection inside `H` gives a subcurrent that vanishes off `H`. -/
lemma con_cut {H R : Finset (Sym2 S)} (hR : ∀ e ∈ R, e ∉ H) {m : Sym2 S → ℕ} {x y : S} (h : con (pos H m) x y) :
    Cut inc R ∅ (dl x + dl y) m := by
  obtain ⟨T, h1, h2⟩ := con_edges h
  refine ⟨fun e => if e ∈ T then 1 else 0, fun e => ?_, ?_, fun e he => ?_, by simp⟩
  · simp only
    split_ifs with k
    · exact Nat.one_le_iff_ne_zero.2 (mem_filter.1 (h1 k)).2
    · exact Nat.zero_le _
  · rw [← h2]; simp [src, ite_smul]
  · exact ite_eq_right fun k => hR e he (mem_filter.1 (h1 k)).1

/-- Conversely, two sources of a subcurrent are connected. -/
lemma cut_con {k m : Sym2 S → ℕ} (hk : ∀ e, k e ≤ m e) {x y : S} (h : src inc k = dl x + dl y) : con (pos univ m) x y := by
  classical
  by_contra hc
  set C : Finset S := {v | con (pos univ m) x v}
  have hx : x ∈ C := mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.refl⟩
  have hy : y ∉ C := fun h => hc (mem_filter.1 h).2
  have one : ∀ v, ∑ u ∈ C, dl v u = if v ∈ C then 1 else 0 := fun v => by
    simp only [dl, Pi.single_apply]
    rw [sum_ite_eq' C v]
  have e1 : ∑ v ∈ C, src inc k v = 0 := by
    simp only [src, Finset.sum_apply, Pi.smul_apply]
    rw [sum_comm]
    refine sum_eq_zero fun e _ => ?_
    rw [← smul_sum]
    by_cases h0 : k e = 0
    · rw [h0, zero_smul]
    · induction e using Sym2.ind with
      | _ a b =>
        have me : s(a, b) ∈ pos univ m := mem_filter.2 ⟨mem_univ _, fun h => h0 (Nat.le_zero.1 (h ▸ hk _))⟩
        have : a ∈ C ↔ b ∈ C := by
          simp only [C, mem_filter, mem_univ, true_and]
          exact ⟨fun h => h.tail me, fun h => h.tail (by rwa [Sym2.eq_swap])⟩
        simp only [inc_mk, Pi.add_apply, sum_add_distrib, one, this]
        rw [CharTwo.add_self_eq_zero, smul_zero]
  rw [h] at e1
  simp only [Pi.add_apply, sum_add_distrib, one, hx, hy, ite_true, ite_false, add_zero] at e1
  exact one_ne_zero e1

variable (K : Sym2 S → ℝ≥0)

open Classical in
/-- **The switching lemma for connections.** -/
theorem switch_con (X Y U : S) (h : (Sym2 S → ℕ) → ℝ≥0∞) :
    pr inc K (dl X + dl Y) 0 (fun n n' => h (n + n') * if con (pos univ (n + n')) U X then 1 else 0)
      = pr inc K (dl X + dl U) (dl U + dl Y) (fun n n' => h (n + n')) := by
  have sw := switch_depleted inc K ∅ (dl X + dl Y) 0 (dl U + dl Y) h
  have a1 : (dl X + dl Y : S → ZMod 2) + (dl U + dl Y) = dl X + dl U := by
    rw [add_comm (dl U), ← add_assoc, add_assoc (dl X), two, add_zero]
  have o : ∀ n : Sym2 S → ℕ, off ∅ n = 1 := fun n => by simp [off]
  simp only [o, one_mul, a1, zero_add] at sw
  have l : ∀ {A C} {Ψ Ψ' : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞},
      (∀ n n', src inc n = A → src inc n' = C → Ψ n n' = Ψ' n n') → pr inc K A C Ψ = pr inc K A C Ψ' :=
    fun {A C Ψ Ψ'} h => by
      unfold pr
      refine tsum_congr fun p => ?_
      by_cases k : src inc p.1 = A ∧ src inc p.2 = C
      · rw [h _ _ k.1 k.2]
      · simp [k]
  rw [l fun n n' hn hn' => ?_, sw, l fun n n' hn hn' => ?_]
  · have : Cut inc ∅ ∅ (dl U + dl Y) (n + n') := ⟨n', fun e => Nat.le_add_left _ _, hn', by simp, by simp⟩
    rw [ite_eq_left this, mul_one]
  · have xy : con (pos univ (n + n')) X Y := cut_con (k := n + n') (fun e => le_rfl) (by rw [src_add, hn, hn', add_zero])
    have : con (pos univ (n + n')) U X ↔ Cut inc ∅ ∅ (dl U + dl Y) (n + n') := by
      constructor
      · intro c; exact con_cut (H := univ) (by simp) (c.trans xy)
      · rintro ⟨k, k1, k2, -, -⟩; exact (cut_con k1 k2).trans (con_symm xy)
    simp only [this]

/-! ## Correlations -/

/-- `⟨σ_A⟩ = Z(A)/Z(∅)`. -/
noncomputable def cr (A : S → ZMod 2) : ℝ≥0∞ := Z inc K ∅ A / Z inc K ∅ 0

lemma Z_le_cr (R : Finset (Sym2 S)) (A : S → ZMod 2) : Z inc K R A ≤ Z inc K R 0 * cr K A := by
  rw [cr, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl (Z_pos inc K ∅)) (Or.inl (Z_ne_top inc K ∅ 0))]
  exact depleted_le inc K R A

/-! ## Removing one unit -/

lemma rm_one (e : Sym2 S) (φ : (Sym2 S → ℕ) → ℝ≥0∞) :
    ∑' n, (if n e ≠ 0 then w K n * φ n else 0) ≤ K e * ∑' n, w K n * φ (n + un e) := by
  have inj : Function.Injective fun n : Sym2 S → ℕ => n + un e := add_left_injective _
  rw [← inj.tsum_eq fun n hn => ?_, ← ENNReal.tsum_mul_left]
  · refine tsum_le_tsum fun n => ?_
    refine (ite_le_sup _ _ _).trans (sup_le ?_ zero_le)
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    unfold w
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, ← mul_prod_erase univ _ (mem_univ e),
      ← mul_prod_erase univ (fun e => K e ^ n e / (n e).factorial) (mem_univ e), ← mul_assoc]
    refine mul_le_mul' ?_ (prod_congr rfl fun f hf => ?_).le
    · simp only [Pi.add_apply, Pi.single_eq_same]
      rw [← mul_div_assoc, ← pow_succ']
      gcongr
      exact (n e).le_succ
    · simp [ne_of_mem_erase hf]
  · have h : n e ≠ 0 := by by_contra h; simp [h] at hn
    refine ⟨n - un e, ?_⟩
    ext f
    by_cases hf : f = e
    · subst hf; simp; omega
    · simp [hf]

/-- The same in the first current of a pair, or in the second. -/
lemma rm_fst (e : Sym2 S) (Ψ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) :
    ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), (if p.1 e ≠ 0 then w K p.1 * w K p.2 * Ψ p.1 p.2 else 0)
      ≤ K e * ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), w K p.1 * w K p.2 * Ψ (p.1 + un e) p.2 := by
  have sw : ∀ F : (Sym2 S → ℕ) × (Sym2 S → ℕ) → ℝ≥0∞, ∑' p, F p = ∑' b, ∑' a, F (a, b) := fun F => by
    rw [tsum_prod', tsum_comm]
  rw [sw, sw, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n' => ?_
  have := rm_one K e fun n => w K n' * Ψ n n'
  simpa only [mul_assoc] using this

lemma rm_snd (e : Sym2 S) (Ψ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) :
    ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), (if p.2 e ≠ 0 then w K p.1 * w K p.2 * Ψ p.1 p.2 else 0)
      ≤ K e * ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), w K p.1 * w K p.2 * Ψ p.1 (p.2 + un e) := by
  rw [tsum_prod', tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  have := rm_one K e fun n' => w K n * Ψ n n'
  simpa only [mul_assoc, mul_left_comm (w K n)] using this

/-- Two units, on different edges, from the two currents in all ways. -/
lemma rm_two {e f : Sym2 S} (hne : e ≠ f) (Ψ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) :
    ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ),
        (if (p.1 + p.2) e ≠ 0 ∧ (p.1 + p.2) f ≠ 0 then w K p.1 * w K p.2 * Ψ p.1 p.2 else 0)
      ≤ K e * (K f * ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), w K p.1 * w K p.2 * Ψ (p.1 + un f + un e) p.2)
      + K e * (K f * ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), w K p.1 * w K p.2 * Ψ p.1 (p.2 + un f + un e))
      + K e * (K f * ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), w K p.1 * w K p.2 * Ψ (p.1 + un e) (p.2 + un f))
      + K e * (K f * ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), w K p.1 * w K p.2 * Ψ (p.1 + un f) (p.2 + un e)) := by
  have ef : ∀ (n : Sym2 S → ℕ), (n + un e) f = n f := fun n => by simp [Ne.symm hne]
  have h1 := (rm_fst K e fun n n' => if n f ≠ 0 then Ψ n n' else 0).trans
    (mul_le_mul_right ((tsum_congr fun p => by rw [ef, mul_ite, mul_zero]).trans_le
      (rm_fst K f fun n n' => Ψ (n + un e) n')) _)
  have h2 := (rm_snd K e fun n n' => if n' f ≠ 0 then Ψ n n' else 0).trans
    (mul_le_mul_right ((tsum_congr fun p => by rw [ef, mul_ite, mul_zero]).trans_le
      (rm_snd K f fun n n' => Ψ n (n' + un e))) _)
  have h3 := (rm_fst K e fun n n' => if n' f ≠ 0 then Ψ n n' else 0).trans
    (mul_le_mul_right ((tsum_congr fun p => by rw [mul_ite, mul_zero]).trans_le
      (rm_snd K f fun n n' => Ψ (n + un e) n')) _)
  have h4 := (rm_snd K e fun n n' => if n f ≠ 0 then Ψ n n' else 0).trans
    (mul_le_mul_right ((tsum_congr fun p => by rw [mul_ite, mul_zero]).trans_le
      (rm_fst K f fun n n' => Ψ n (n' + un e))) _)
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
  rw [← tsum_add, ← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun p => ?_
  simp only [Pi.add_apply]
  by_cases a1 : p.1 e = 0 <;> by_cases a2 : p.2 e = 0 <;> by_cases a3 : p.1 f = 0 <;> by_cases a4 : p.2 f = 0 <;>
    simp [a1, a2, a3, a4, add_assoc]

/-! ## A path between two sets -/

section
variable {A B : Finset S}

/-- The edges of `H` that do not touch `A ∪ B`. -/
def inner (A B : Finset S) (H : Finset (Sym2 S)) : Finset (Sym2 S) := {e ∈ H | ∀ v ∈ e, v ∉ A ∧ v ∉ B}

/-- A path from `A` to `B` has a last edge out of `A` and then a first edge into `B`. -/
lemma path_edges {U : Finset (Sym2 S)} (hAB : ∀ a ∈ A, ∀ b ∈ B, s(a, b) ∉ U) (hd : Disjoint A B) {x y : S} (hx : x ∈ A)
    (hy : y ∈ B) (h : con U x y) : ∃ a ∈ A, ∃ a' ∉ A, ∃ s ∈ B, ∃ s' ∉ B, s(a, a') ∈ U ∧ s(s, s') ∈ U
      ∧ con (inner A B U) a' s' := by
  by_contra hn
  have P : ∀ v, con U x v → v ∈ A ∨ (v ∉ A ∧ v ∉ B ∧ ∃ a ∈ A, ∃ a' ∉ A, s(a, a') ∈ U ∧ con (inner A B U) a' v) := by
    intro v hv
    induction hv with
    | refl => exact Or.inl hx
    | @tail b c _ hbc ih =>
      by_cases cA : c ∈ A
      · exact Or.inl cA
      · refine Or.inr ⟨cA, ?_⟩
        rcases ih with bA | ⟨bA, bB, a, ha, a', ha', e1, c1⟩
        · exact ⟨fun cB => hAB b bA c cB hbc, b, bA, c, cA, hbc, Relation.ReflTransGen.refl⟩
        · have cB : c ∉ B := fun cB => hn ⟨a, ha, a', ha', c, cB, b, bB, e1, by rwa [Sym2.eq_swap], c1⟩
          refine ⟨cB, a, ha, a', ha', e1, c1.tail (mem_filter.2 ⟨hbc, fun v hv => ?_⟩)⟩
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          · exact ⟨bA, bB⟩
          · exact ⟨cA, cB⟩
  rcases P y h with h | h
  · exact disjoint_left.1 hd h hy
  · exact h.2.1 hy

end

/-! ## The coarse bound -/

section
variable (A B : Finset S) (H R : Finset (Sym2 S))

open Classical in
/-- Connection of `u` and `v` in `H` by edges that do not touch `A ∪ B`. -/
noncomputable def ci (m : Sym2 S → ℕ) (u v : S) : ℝ≥0∞ := if con (inner A B (pos H m)) u v then 1 else 0

variable {A B H R}

lemma ci_add {m : Sym2 S → ℕ} {e : Sym2 S} {x : S} (hx : x ∈ e) (h : x ∈ A ∨ x ∈ B) (u v : S) :
    ci A B H (m + un e) u v = ci A B H m u v := by
  have : inner A B (pos H (m + un e)) = inner A B (pos H m) := by
    ext f
    simp only [inner, pos, mem_filter, Pi.add_apply, and_congr_left_iff, and_congr_right_iff]
    intro hf _
    have : f ≠ e := fun k => by
      subst k
      rcases h with h | h
      · exact (hf x hx).1 h
      · exact (hf x hx).2 h
    simp [this]
  unfold ci; rw [this]

/-- After the two units are removed, the sources `u, v` are moved by switching. -/
lemma after (hR : ∀ e ∈ R, e ∉ H) (P Q : S → ZMod 2) (u v : S) :
    pr inc K P Q (fun n n' => off R n * ci A B H (n + n') u v)
      ≤ Z inc K R 0 * Z inc K ∅ 0 * (cr K (P + (dl u + dl v)) * cr K (Q + (dl u + dl v))) := by
  classical
  calc _ ≤ pr inc K P Q (fun n n' => off R n * 1 * if Cut inc R ∅ (dl u + dl v) (n + n') then 1 else 0) := by
        refine pr_mono inc K _ _ fun n n' => ?_
        rw [mul_one]
        refine mul_le_mul_right ?_ _
        unfold ci
        by_cases c : con (inner A B (pos H (n + n'))) u v
        · have := con_cut hR (con_mono (filter_subset _ _) c)
          simp [c, this]
        · simp [c]
    _ = _ := switch_depleted inc K R P Q (dl u + dl v) fun _ => 1
    _ ≤ pr inc K (P + (dl u + dl v)) (Q + (dl u + dl v)) (fun n _ => off R n) :=
        pr_mono inc K _ _ fun n n' => by split_ifs <;> simp
    _ = Z inc K R (P + (dl u + dl v)) * Z inc K ∅ (Q + (dl u + dl v)) := pr_off inc K _ _ _
    _ ≤ (Z inc K R 0 * cr K (P + (dl u + dl v))) * (Z inc K ∅ 0 * cr K (Q + (dl u + dl v))) :=
        mul_le_mul' (Z_le_cr K _ _) (Z_le_cr K _ _)
    _ = _ := by ring

lemma off_add (n : Sym2 S → ℕ) (e : Sym2 S) : off R (n + un e) ≤ off R n := by
  unfold off
  by_cases h : ∀ f ∈ R, (n + un e) f = 0
  · have : ∀ f ∈ R, n f = 0 := fun f hf => (Nat.add_eq_zero_iff.1 (h f hf)).1
    rw [ite_eq_left h, ite_eq_left this]
  · rw [ite_eq_right h]; exact zero_le

lemma src_single (n : Sym2 S → ℕ) (e : Sym2 S) : src inc (n + un e) = src inc n + inc e := by
  rw [src_add]
  congr 1
  unfold src
  rw [sum_eq_single e (fun f _ h => by simp [h]) (by simp), show un e e = 1 from Pi.single_eq_same _ _, one_smul]

/-- One pair of edges: `e₁` leaves `A`, `e₂` enters `B`. -/
lemma two_edges (hR : ∀ e ∈ R, e ∉ H) {a a' s s' : S} (ha : a ∈ A) (hs : s ∈ B) (hne : s(a, a') ≠ s(s, s')) :
    pr inc K 0 0 (fun n n' => off R n * ((if (n + n') s(a, a') ≠ 0 ∧ (n + n') s(s, s') ≠ 0 then 1 else 0)
        * ci A B H (n + n') a' s'))
      ≤ Z inc K R 0 * Z inc K ∅ 0 * (K s(a, a') * K s(s, s') *
        (2 * (cr K (dl a + dl s) * cr K (dl a' + dl s')) + 2 * (cr K (dl a + dl s') * cr K (dl a' + dl s)))) := by
  set e := s(a, a') with he
  set f := s(s, s') with hf
  have mea : a ∈ e := by simp [he]
  have mfs : s ∈ f := by simp [hf]
  set Ψ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞ := fun n n' =>
    (if src inc n = 0 ∧ src inc n' = 0 then 1 else 0) * (off R n * ci A B H (n + n') a' s') with hΨ
  have c1 : ∀ m : Sym2 S → ℕ, ci A B H (m + un e) a' s' = ci A B H m a' s' :=
    fun m => ci_add mea (Or.inl ha) _ _
  have c2 : ∀ m : Sym2 S → ℕ, ci A B H (m + un f) a' s' = ci A B H m a' s' :=
    fun m => ci_add mfs (Or.inr hs) _ _
  -- the four cases
  have q11 : ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), w K p.1 * w K p.2 * Ψ (p.1 + un f + un e) p.2
      ≤ pr inc K (inc e + inc f) 0 fun n n' => off R n * ci A B H (n + n') a' s' := by
    refine tsum_le_tsum fun p => mul_le_mul_right ?_ _
    have t1 : src inc p.1 + inc f + inc e = 0 ↔ src inc p.1 = inc e + inc f := by
      rw [add_assoc, mv, zero_add, add_comm (inc f)]
    have t2 : p.1 + un f + un e + p.2 = p.1 + p.2 + un f + un e := by abel
    simp only [hΨ, src_single, t1, t2, c1, c2]
    exact mul_le_mul_right (mul_le_mul_left ((off_add _ _).trans (off_add _ _)) _) _
  have q22 : ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), w K p.1 * w K p.2 * Ψ p.1 (p.2 + un f + un e)
      ≤ pr inc K 0 (inc e + inc f) fun n n' => off R n * ci A B H (n + n') a' s' := by
    refine tsum_le_tsum fun p => mul_le_mul_right ?_ _
    have t1 : src inc p.2 + inc f + inc e = 0 ↔ src inc p.2 = inc e + inc f := by
      rw [add_assoc, mv, zero_add, add_comm (inc f)]
    have t2 : p.1 + (p.2 + un f + un e) = p.1 + p.2 + un f + un e := by abel
    simp only [hΨ, src_single, t1, t2, c1, c2]
    exact le_rfl
  have q12 : ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), w K p.1 * w K p.2 * Ψ (p.1 + un e) (p.2 + un f)
      ≤ pr inc K (inc e) (inc f) fun n n' => off R n * ci A B H (n + n') a' s' := by
    refine tsum_le_tsum fun p => mul_le_mul_right ?_ _
    have t2 : p.1 + un e + (p.2 + un f) = p.1 + p.2 + un f + un e := by abel
    simp only [hΨ, src_single, mv, zero_add, t2, c1, c2]
    exact mul_le_mul_right (mul_le_mul_left (off_add _ _) _) _
  have q21 : ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ), w K p.1 * w K p.2 * Ψ (p.1 + un f) (p.2 + un e)
      ≤ pr inc K (inc f) (inc e) fun n n' => off R n * ci A B H (n + n') a' s' := by
    refine tsum_le_tsum fun p => mul_le_mul_right ?_ _
    have t2 : p.1 + un f + (p.2 + un e) = p.1 + p.2 + un f + un e := by abel
    simp only [hΨ, src_single, mv, zero_add, t2, c1, c2]
    exact mul_le_mul_right (mul_le_mul_left (off_add _ _) _) _
  -- the sources after switching
  have s1 : (dl a + dl a' : S → ZMod 2) + (dl s + dl s') + (dl a' + dl s') = dl a + dl s := by
    have : (dl a + dl a' : S → ZMod 2) + (dl s + dl s') + (dl a' + dl s')
      = dl a + dl s + (dl a' + dl a') + (dl s' + dl s') := by abel
    rw [this, two, two, add_zero, add_zero]
  have s2 : (dl a + dl a' : S → ZMod 2) + (dl a' + dl s') = dl a + dl s' := by
    have : (dl a + dl a' : S → ZMod 2) + (dl a' + dl s') = dl a + dl s' + (dl a' + dl a') := by abel
    rw [this, two, add_zero]
  have s3 : (dl s + dl s' : S → ZMod 2) + (dl a' + dl s') = dl a' + dl s := by
    have : (dl s + dl s' : S → ZMod 2) + (dl a' + dl s') = dl a' + dl s + (dl s' + dl s') := by abel
    rw [this, two, add_zero]
  have b11 := after K (A := A) (B := B) hR (inc e + inc f) 0 a' s'
  have b22 := after K (A := A) (B := B) hR 0 (inc e + inc f) a' s'
  have b12 := after K (A := A) (B := B) hR (inc e) (inc f) a' s'
  have b21 := after K (A := A) (B := B) hR (inc f) (inc e) a' s'
  rw [show inc e + inc f + (dl a' + dl s') = dl a + dl s from s1, zero_add] at b11 b22
  rw [show inc e + (dl a' + dl s') = dl a + dl s' from s2, show inc f + (dl a' + dl s') = dl a' + dl s from s3] at b12 b21
  have start : pr inc K 0 0 (fun n n' => off R n * ((if (n + n') e ≠ 0 ∧ (n + n') f ≠ 0 then 1 else 0)
      * ci A B H (n + n') a' s')) = ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ),
        (if (p.1 + p.2) e ≠ 0 ∧ (p.1 + p.2) f ≠ 0 then w K p.1 * w K p.2 * Ψ p.1 p.2 else 0) := by
    unfold pr
    refine tsum_congr fun p => ?_
    simp only [hΨ]
    by_cases h : (p.1 + p.2) e ≠ 0 ∧ (p.1 + p.2) f ≠ 0
    · rw [ite_eq_left h, ite_eq_left h, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, mul_zero, mul_zero, mul_zero]
  rw [start]
  have m : ∀ {x y : ℝ≥0∞}, x ≤ y → K e * (K f * x) ≤ K e * (K f * y) := fun h => mul_le_mul_right (mul_le_mul_right h _) _
  refine (rm_two K hne Ψ).trans ((add_le_add (add_le_add (add_le_add (m (q11.trans b11)) (m (q22.trans b22)))
    (m (q12.trans b12))) (m (q21.trans b21))).trans_eq ?_)
  ring

lemma sum4 {A B C D : Finset S} (F : S → S → S → S → ℝ≥0∞) {a b c d : S} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C)
    (hd : d ∈ D) : F a b c d ≤ ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, F a b c d := by
  have h1 := single_le_sum (f := fun d => F a b c d) (fun _ _ => zero_le) hd
  have h2 := single_le_sum (f := fun c => ∑ d ∈ D, F a b c d) (fun _ _ => zero_le) hc
  have h3 := single_le_sum (f := fun b => ∑ c ∈ C, ∑ d ∈ D, F a b c d) (fun _ _ => zero_le) hb
  have h4 := single_le_sum (f := fun a => ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, F a b c d) (fun _ _ => zero_le) ha
  exact h1.trans (h2.trans (h3.trans h4))

open Classical in
/-- **Coarse connections**, for spins.  `n` is a sourceless current that vanishes on `R`, `n'` one on the full graph, `H` a graph
without edges in `R`.  The probability that `A` and `B` are connected in `(n+n')|_H` is at most the sum over an edge
`(a, a')` out of `A` and an edge `(s', s)` into `B`. -/
theorem coarse (hR : ∀ e ∈ R, e ∉ H) (hAB : ∀ a ∈ A, ∀ b ∈ B, s(a, b) ∉ H) (hd : Disjoint A B) :
    pr inc K 0 0 (fun n n' => off R n * if ∃ x ∈ A, ∃ y ∈ B, con (pos H (n + n')) x y then 1 else 0)
        / (Z inc K R 0 * Z inc K ∅ 0)
      ≤ ∑ a ∈ A, ∑ a' ∈ Aᶜ, ∑ s ∈ B, ∑ s' ∈ Bᶜ, K s(a, a') * K s(s, s') *
        (2 * (cr K (dl a + dl s) * cr K (dl a' + dl s')) + 2 * (cr K (dl a + dl s') * cr K (dl a' + dl s))) := by
  refine ENNReal.div_le_of_le_mul' ?_
  simp only [mul_sum]
  have bd : ∀ n n' : Sym2 S → ℕ, (off R n * if ∃ x ∈ A, ∃ y ∈ B, con (pos H (n + n')) x y then 1 else 0)
      ≤ ∑ a ∈ A, ∑ a' ∈ Aᶜ, ∑ s ∈ B, ∑ s' ∈ Bᶜ, if s(a, a') ∈ H ∧ s(s, s') ∈ H then
        off R n * ((if (n + n') s(a, a') ≠ 0 ∧ (n + n') s(s, s') ≠ 0 then 1 else 0) * ci A B H (n + n') a' s') else 0 := by
    intro n n'
    by_cases h : ∃ x ∈ A, ∃ y ∈ B, con (pos H (n + n')) x y
    · obtain ⟨x, hx, y, hy, c⟩ := id h
      obtain ⟨a, ha, a', ha', s, hs, s', hs', e1, e2, c'⟩ :=
        path_edges (fun a ha b hb k => hAB a ha b hb (mem_filter.1 k).1) hd hx hy c
      rw [ite_eq_left h]
      have m1 := mem_filter.1 e1
      have m2 := mem_filter.1 e2
      have t : off R n * 1 = if s(a, a') ∈ H ∧ s(s, s') ∈ H then
          off R n * ((if (n + n') s(a, a') ≠ 0 ∧ (n + n') s(s, s') ≠ 0 then 1 else 0) * ci A B H (n + n') a' s')
          else 0 := by
        have c1 : ci A B H (n + n') a' s' = 1 := ite_eq_left c'
        rw [ite_eq_left ⟨m1.1, m2.1⟩, ite_eq_left ⟨m1.2, m2.2⟩, c1, one_mul]
      rw [t]
      exact sum4 (fun a a' s s' => if s(a, a') ∈ H ∧ s(s, s') ∈ H then
          off R n * ((if (n + n') s(a, a') ≠ 0 ∧ (n + n') s(s, s') ≠ 0 then 1 else 0) * ci A B H (n + n') a' s')
          else 0) ha (mem_compl.2 ha') hs (mem_compl.2 hs')
    · rw [ite_eq_right h, mul_zero]; exact zero_le
  have psum : ∀ {α : Type _} (t : Finset α) (F : α → (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞),
      pr inc K 0 0 (fun n n' => ∑ x ∈ t, F x n n') = ∑ x ∈ t, pr inc K 0 0 (F x) := fun t F => by
    unfold pr
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    exact tsum_congr fun p => by simp only [mul_sum]
  refine (pr_mono inc K 0 0 bd).trans ?_
  rw [psum A fun a n n' => _]
  refine sum_le_sum fun a ha => ?_
  rw [psum Aᶜ fun a' n n' => _]
  refine sum_le_sum fun a' ha' => ?_
  rw [psum B fun s n n' => _]
  refine sum_le_sum fun s hs => ?_
  rw [psum Bᶜ fun s' n n' => _]
  refine sum_le_sum fun s' hs' => ?_
  by_cases hH : s(a, a') ∈ H ∧ s(s, s') ∈ H
  · simp only [hH, and_self, ite_true]
    refine two_edges K hR ha hs fun h => ?_
    rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact disjoint_left.1 hd ha (h1 ▸ hs)
    · exact hAB a ha s hs (h2 ▸ hH.1)
  · simp only [hH, ite_false]
    unfold pr
    simp

end

end DSTriviality.Current
