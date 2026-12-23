import DSTriviality.CurrentGraph

/-!
# The backbone of a random current

At a spin `v`, with a set `R` of explored edges, a rule `nxt` picks an unexplored edge `{v, u}` (for instance the first one in
a fixed order).  The edge is explored; if the current on it is odd, the walk moves to `u`.  The walk started at one source is
the backbone.

* `back_one`, `back_two`: the bounds on the probability that the backbone uses given directed edges (the chain rule).
* `back_end`, `back_rest`: the backbone ends at the other source, and given its explored edges the rest is a sourceless current
  on the unexplored edges.
* `back_touch`: every explored edge touches the backbone.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A rule for the exploration. -/
structure Rule (nxt : S → Finset (Sym2 S) → Option S) : Prop where
  new : ∀ v R u, nxt v R = some u → s(v, u) ∉ R
  stop : ∀ v R, nxt v R = none → ∀ u, s(v, u) ∈ R

variable (nxt : S → Finset (Sym2 S) → Option S)

/-- One step. -/
def step (n : Sym2 S → ℕ) (q : S × Finset (Sym2 S)) : S × Finset (Sym2 S) :=
  match nxt q.1 q.2 with
  | none => q
  | some u => (if Even (n s(q.1, u)) then q.1 else u, insert s(q.1, u) q.2)

/-- The state after `t` steps. -/
def run (n : Sym2 S → ℕ) (q : S × Finset (Sym2 S)) (t : ℕ) : S × Finset (Sym2 S) := (step nxt n)^[t] q

/-- The walk started at `q` goes from `V` to `V'` along their edge, and `ψ` holds afterwards. -/
def Hit (V V' : S) (ψ : S × Finset (Sym2 S) → (Sym2 S → ℕ) → Prop) (q : S × Finset (Sym2 S)) (n : Sym2 S → ℕ) : Prop :=
  ∃ t, (run nxt n q t).1 = V ∧ nxt V (run nxt n q t).2 = some V' ∧ ¬ Even (n s(V, V')) ∧ ψ (run nxt n q (t + 1)) n

/-- `ψ` reads the current on unexplored edges only. -/
def Loc (ψ : S × Finset (Sym2 S) → (Sym2 S → ℕ) → Prop) : Prop :=
  ∀ q n k, (∀ e ∉ q.2, n e = k e) → (ψ q n ↔ ψ q k)

variable {nxt} (hr : Rule nxt)

lemma step_none {n : Sym2 S → ℕ} {v : S} {R : Finset (Sym2 S)} (h : nxt v R = none) : step nxt n (v, R) = (v, R) := by
  simp only [step, h]

lemma step_some {n : Sym2 S → ℕ} {v u : S} {R : Finset (Sym2 S)} (h : nxt v R = some u) :
    step nxt n (v, R) = (if Even (n s(v, u)) then v else u, insert s(v, u) R) := by
  simp only [step, h]

lemma run_succ (n : Sym2 S → ℕ) (q : S × Finset (Sym2 S)) (t : ℕ) : run nxt n q (t + 1) = run nxt n (step nxt n q) t :=
  Function.iterate_succ_apply _ _ _

lemma run_succ' (n : Sym2 S → ℕ) (q : S × Finset (Sym2 S)) (t : ℕ) : run nxt n q (t + 1) = step nxt n (run nxt n q t) :=
  Function.iterate_succ_apply' _ _ _

lemma sub_step (n : Sym2 S → ℕ) (q : S × Finset (Sym2 S)) : q.2 ⊆ (step nxt n q).2 := by
  obtain ⟨v, R⟩ := q
  rcases h : nxt v R with _ | u
  · rw [step_none h]
  · rw [step_some h]; exact subset_insert _ _

lemma sub_run (n : Sym2 S → ℕ) (q : S × Finset (Sym2 S)) (t : ℕ) : q.2 ⊆ (run nxt n q t).2 := by
  induction t with
  | zero => exact Subset.rfl
  | succ t ih => rw [run_succ']; exact ih.trans (sub_step n _)

include hr

lemma step_congr {n k : Sym2 S → ℕ} {q : S × Finset (Sym2 S)} (h : ∀ e ∉ q.2, n e = k e) : step nxt n q = step nxt k q := by
  obtain ⟨v, R⟩ := q
  rcases e : nxt v R with _ | u
  · rw [step_none e, step_none e]
  · rw [step_some e, step_some e, h _ (hr.new v R u e)]

lemma run_congr {n k : Sym2 S → ℕ} {q : S × Finset (Sym2 S)} (h : ∀ e ∉ q.2, n e = k e) (t : ℕ) :
    run nxt n q t = run nxt k q t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ', run_succ', ← ih]
    exact step_congr hr fun e he => h e fun k => he (sub_run n q t k)

lemma hit_loc {V V' : S} {ψ : S × Finset (Sym2 S) → (Sym2 S → ℕ) → Prop} (hψ : Loc ψ) : Loc (Hit nxt V V' ψ) := by
  have one : ∀ q n k, (∀ e ∉ q.2, n e = k e) → Hit nxt V V' ψ q n → Hit nxt V V' ψ q k := by
    rintro q n k h ⟨t, h1, h2, h3, h4⟩
    have r := run_congr hr h
    have ne : s(V, V') ∉ q.2 := fun k => hr.new _ _ _ h2 (sub_run n q t k)
    refine ⟨t, by rw [← r]; exact h1, by rw [← r]; exact h2, by rw [← h _ ne]; exact h3, ?_⟩
    rw [← r]
    exact (hψ _ n k fun e he => h e fun k => he (sub_run n q _ k)).1 h4
  exact fun q n k h => ⟨one q n k h, one q k n fun e he => (h e he).symm⟩

lemma no_hit {V V' : S} {ψ : S × Finset (Sym2 S) → (Sym2 S → ℕ) → Prop} {q : S × Finset (Sym2 S)} (h : s(V, V') ∈ q.2)
    (n : Sym2 S → ℕ) : ¬ Hit nxt V V' ψ q n := by
  rintro ⟨t, _, h2, _⟩
  exact hr.new _ _ _ h2 (sub_run n q t h)

omit hr in
lemma hit_none {V V' : S} {ψ : S × Finset (Sym2 S) → (Sym2 S → ℕ) → Prop} {v : S} {R : Finset (Sym2 S)}
    (h : nxt v R = none) (n : Sym2 S → ℕ) : ¬ Hit nxt V V' ψ (v, R) n := by
  rintro ⟨t, h1, h2, _⟩
  have : ∀ t, run nxt n (v, R) t = (v, R) := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [run_succ', ih, step_none h]
  rw [this] at h1 h2
  simp only at h1 h2
  subst h1
  rw [h] at h2
  cases h2

omit hr in
lemma hit_step {V V' : S} {ψ : S × Finset (Sym2 S) → (Sym2 S → ℕ) → Prop} {v u : S} {R : Finset (Sym2 S)}
    (h : nxt v R = some u) (n : Sym2 S → ℕ) : Hit nxt V V' ψ (v, R) n ↔
      (v = V ∧ u = V' ∧ ¬ Even (n s(V, V')) ∧ ψ (V', insert s(V, V') R) n) ∨ Hit nxt V V' ψ (step nxt n (v, R)) n := by
  constructor
  · rintro ⟨t, h1, h2, h3, h4⟩
    rcases t with _ | t
    · left
      change v = V at h1
      subst h1
      change nxt v R = some V' at h2
      have e : u = V' := by rw [h] at h2; exact Option.some_injective _ h2
      subst e
      refine ⟨rfl, rfl, h3, ?_⟩
      have : run nxt n (v, R) (0 + 1) = (u, insert s(v, u) R) := by
        rw [run_succ']; change step nxt n (v, R) = _; rw [step_some h, ite_eq_right h3]
      rwa [this] at h4
    · right
      exact ⟨t, by rw [← run_succ]; exact h1, by rw [← run_succ]; exact h2, h3, by rw [← run_succ]; exact h4⟩
  · rintro (⟨rfl, rfl, h3, h4⟩ | ⟨t, h1, h2, h3, h4⟩)
    · refine ⟨0, rfl, h, h3, ?_⟩
      have : run nxt n (v, R) (0 + 1) = (u, insert s(v, u) R) := by
        rw [run_succ']; change step nxt n (v, R) = _; rw [step_some h, ite_eq_right h3]
      rwa [this]
    · exact ⟨t + 1, by rw [run_succ]; exact h1, by rw [run_succ]; exact h2, h3, by rw [run_succ]; exact h4⟩

omit hr

lemma card_insert_compl {R : Finset (Sym2 S)} {f : Sym2 S} (hf : f ∉ R) {n : ℕ} (h : Rᶜ.card = n + 1) :
    (insert f R)ᶜ.card = n := by
  have h1 := card_compl_add_card (insert f R)
  have h2 := card_compl_add_card R
  rw [card_insert_of_notMem hf] at h1
  omega

variable (K : Sym2 S → ℝ≥0)

open Classical in
/-- Sum over currents that vanish on `R`, have sources `A` and satisfy `ψ`. -/
noncomputable def ZP (R : Finset (Sym2 S)) (A : S → ZMod 2) (ψ : (Sym2 S → ℕ) → Prop) : ℝ≥0∞ :=
  ∑' n, if (∀ e ∈ R, n e = 0) ∧ src inc n = A then w K n * (if ψ n then 1 else 0) else 0

lemma ZP_congr (R : Finset (Sym2 S)) (A : S → ZMod 2) {ψ ψ' : (Sym2 S → ℕ) → Prop} (h : ∀ n, ψ n ↔ ψ' n) :
    ZP K R A ψ = ZP K R A ψ' := by
  have : ψ = ψ' := funext fun n => propext (h n)
  rw [this]

lemma ZP_true (R : Finset (Sym2 S)) (A : S → ZMod 2) : ZP K R A (fun _ => True) = Z inc K R A := by
  simp only [ZP, Z, ite_true, mul_one]

lemma ZP_false (R : Finset (Sym2 S)) (A : S → ZMod 2) : ZP K R A (fun _ => False) = 0 := by
  simp [ZP]

/-- Exploring one edge under an event. -/
lemma ZP_rec {R : Finset (Sym2 S)} {f : Sym2 S} (hf : f ∉ R) (A : S → ZMod 2) {φ a b : (Sym2 S → ℕ) → Prop}
    (h : ∀ n k, n f = 0 → (φ (Function.update n f k) ↔ if Even k then a n else b n)) :
    ZP K R A φ = ev (K f) * ZP K (insert f R) A a + od (K f) * ZP K (insert f R) (A + inc f) b := by
  classical
  unfold ZP
  refine explore inc K hf A fun n k hn => ?_
  simp only [h n k hn]
  split_ifs <;> rfl

lemma dl_move (v u D : S) : (dl v + dl D : S → ZMod 2) + inc s(v, u) = dl u + dl D := by
  have : (dl v + dl D : S → ZMod 2) + inc s(v, u) = dl u + dl D + (dl v + dl v) := by rw [inc_mk]; abel
  rw [this, two, add_zero]

include hr

/-- The value of `Hit` after one step, in terms of the parity on the edge. -/
lemma hit_split {V V' : S} {ψ : S × Finset (Sym2 S) → (Sym2 S → ℕ) → Prop} (hψ : Loc ψ) {v u : S} {R : Finset (Sym2 S)}
    (h : nxt v R = some u) (n : Sym2 S → ℕ) (k : ℕ) :
    Hit nxt V V' ψ (v, R) (Function.update n s(v, u) k) ↔ if Even k then Hit nxt V V' ψ (v, insert s(v, u) R) n else
      (v = V ∧ u = V' ∧ ψ (u, insert s(v, u) R) n) ∨ Hit nxt V V' ψ (u, insert s(v, u) R) n := by
  have up : ∀ q : S × Finset (Sym2 S), s(v, u) ∈ q.2 → ∀ e ∉ q.2, Function.update n s(v, u) k e = n e := fun q hq e he =>
    Function.update_of_ne (fun h : e = s(v, u) => he (h.symm ▸ hq)) _ _
  rw [hit_step h, step_some h, Function.update_self]
  by_cases hk : Even k
  · rw [ite_eq_left hk, ite_eq_left hk]
    have : ¬ (v = V ∧ u = V' ∧ ¬ Even (Function.update n s(v, u) k s(V, V'))
        ∧ ψ (V', insert s(V, V') R) (Function.update n s(v, u) k)) := by
      rintro ⟨rfl, rfl, h3, _⟩
      rw [Function.update_self] at h3; exact h3 hk
    rw [or_iff_right this]
    exact hit_loc hr hψ (v, insert s(v, u) R) _ _ (up (v, insert s(v, u) R) (mem_insert_self _ _))
  · rw [ite_eq_right hk, ite_eq_right hk]
    refine or_congr ?_ (hit_loc hr hψ (u, insert s(v, u) R) _ _ (up (u, insert s(v, u) R) (mem_insert_self _ _)))
    refine and_congr_right fun e1 => ?_
    subst e1
    refine and_congr_right fun e2 => ?_
    subst e2
    rw [Function.update_self]
    refine (and_iff_right hk).trans ?_
    exact hψ (u, insert s(v, u) R) _ _ (up (u, insert s(v, u) R) (mem_insert_self _ _))

/-- **The chain rule as an inequality.**  If after the step to `V'` the rest contributes at most `β Z_R(∅)`, then the walk from
`v` that uses the edge from `V` to `V'` contributes at most `K β Z_R(v, V)`. -/
theorem chain {V V' D : S} {ψ : S × Finset (Sym2 S) → (Sym2 S → ℕ) → Prop} (hψ : Loc ψ) {β : ℝ≥0∞}
    (hβ : ∀ R, ZP K R (dl V' + dl D) (ψ (V', R)) ≤ β * Z inc K R 0) (R : Finset (Sym2 S)) (v : S) :
    ZP K R (dl v + dl D) (Hit nxt V V' ψ (v, R)) ≤ K s(V, V') * β * Z inc K R (dl v + dl V) := by
  induction h : Rᶜ.card generalizing R v with
  | zero =>
    have : R = univ := by rwa [card_eq_zero, compl_eq_empty_iff] at h
    rw [ZP_congr K R _ fun n => iff_false_intro (no_hit hr (by simp [this]) n), ZP_false]
    exact zero_le
  | succ m ih =>
    rcases hx : nxt v R with _ | u
    · rw [ZP_congr K R _ fun n => iff_false_intro (hit_none hx n), ZP_false]
      exact zero_le
    · have hf := hr.new v R u hx
      have hc := card_insert_compl hf h
      rw [ZP_rec K hf _ fun n k _ => hit_split hr hψ hx n k, dl_move, Z_rec inc K hf, dl_move]
      by_cases hh : v = V ∧ u = V'
      · obtain ⟨rfl, rfl⟩ := hh
        have m1 : s(v, u) ∈ insert s(v, u) R := mem_insert_self _ _
        rw [ZP_congr K _ _ fun n => iff_false_intro (no_hit hr (q := (v, insert s(v, u) R)) m1 n), ZP_false, mul_zero,
          zero_add, ZP_congr K _ _ fun n => (or_iff_left (no_hit hr (q := (u, insert s(v, u) R)) m1 n)).trans
            ((and_iff_right rfl).trans (and_iff_right rfl)), two]
        calc _ ≤ (K s(v, u) * ev (K s(v, u))) * (β * Z inc K (insert s(v, u) R) 0) := mul_le_mul' (od_le _) (hβ _)
          _ = K s(v, u) * β * (ev (K s(v, u)) * Z inc K (insert s(v, u) R) 0) := by ring
          _ ≤ _ := mul_le_mul_right le_self_add _
      · rw [ZP_congr K _ (dl u + dl D) fun n => or_iff_right fun k => hh ⟨k.1, k.2.1⟩]
        refine (add_le_add (mul_le_mul_right (ih _ v hc) _) (mul_le_mul_right (ih _ u hc) _)).trans_eq ?_
        ring

omit hr in
lemma loc_true : Loc (S := S) fun _ _ => True := fun _ _ _ _ => Iff.rfl

/-- **Backbone, one edge**: `∑_{∂n = {X,Y}} w(n) 1[V → V'] ≤ K ⟨XV⟩⟨V'Y⟩ Z(∅)`. -/
theorem back_one (X Y V V' : S) :
    ZP K ∅ (dl X + dl Y) (Hit nxt V V' (fun _ _ => True) (X, ∅))
      ≤ K s(V, V') * cr K (dl X + dl V) * cr K (dl V' + dl Y) * Z inc K ∅ 0 := by
  have h := chain hr K (V := V) (V' := V') (D := Y) loc_true (β := cr K (dl V' + dl Y))
    (fun R => by rw [ZP_true, mul_comm]; exact Z_le_cr K R _) ∅ X
  refine (h.trans (mul_le_mul_right (Z_le_cr K ∅ _) _)).trans_eq ?_
  ring

/-- **Backbone, two edges**: first `V → V'`, later `W → W'`. -/
theorem back_two (X Y V V' W W' : S) :
    ZP K ∅ (dl X + dl Y) (Hit nxt V V' (Hit nxt W W' fun _ _ => True) (X, ∅))
      ≤ K s(V, V') * K s(W, W') * cr K (dl X + dl V) * cr K (dl V' + dl W) * cr K (dl W' + dl Y) * Z inc K ∅ 0 := by
  have h := chain hr K (V := V) (V' := V') (D := Y) (ψ := Hit nxt W W' fun _ _ => True) (hit_loc hr loc_true)
    (β := K s(W, W') * cr K (dl W' + dl Y) * cr K (dl V' + dl W))
    (fun R => by
      have h1 := chain hr K (V := W) (V' := W') (D := Y) loc_true (β := cr K (dl W' + dl Y))
        (fun R => by rw [ZP_true, mul_comm]; exact Z_le_cr K R _) R V'
      refine (h1.trans (mul_le_mul_right (Z_le_cr K R _) _)).trans_eq ?_
      ring) ∅ X
  refine (h.trans (mul_le_mul_right (Z_le_cr K ∅ _) _)).trans_eq ?_
  ring

/-! ## The end of the backbone and the rest of the current -/

omit hr K in
/-- Every explored edge touches the backbone. -/
theorem back_touch (n : Sym2 S → ℕ) (X : S) (t : ℕ) :
    ∀ e ∈ (run nxt n (X, ∅) t).2, ∃ j ≤ t, (run nxt n (X, ∅) j).1 ∈ e := by
  induction t with
  | zero => intro e he; exact absurd he (notMem_empty e)
  | succ t ih =>
    intro e he
    rw [run_succ'] at he
    rcases hx : nxt (run nxt n (X, ∅) t).1 (run nxt n (X, ∅) t).2 with _ | u
    · rw [step_none hx] at he
      obtain ⟨j, hj, h⟩ := ih e he
      exact ⟨j, hj.trans t.le_succ, h⟩
    · rw [step_some hx] at he
      rcases mem_insert.1 he with rfl | he
      · exact ⟨t, t.le_succ, Sym2.mem_mk_left _ _⟩
      · obtain ⟨j, hj, h⟩ := ih e he
        exact ⟨j, hj.trans t.le_succ, h⟩

/-- The state after all steps. -/
def fin (nxt : S → Finset (Sym2 S) → Option S) (n : Sym2 S → ℕ) (q : S × Finset (Sym2 S)) : S × Finset (Sym2 S) :=
  run nxt n q (q.2ᶜ.card)

omit hr K in
lemma run_none {n : Sym2 S → ℕ} {v : S} {R : Finset (Sym2 S)} (h : nxt v R = none) (t : ℕ) :
    run nxt n (v, R) t = (v, R) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ', ih, step_none h]

omit K in
lemma fin_some {n : Sym2 S → ℕ} {v u : S} {R : Finset (Sym2 S)} (h : nxt v R = some u) :
    fin nxt n (v, R) = fin nxt n (if Even (n s(v, u)) then v else u, insert s(v, u) R) := by
  have hf := hr.new v R u h
  have h0 : Rᶜ.card ≠ 0 := fun k => hf (by
    rw [card_eq_zero, compl_eq_empty_iff] at k; rw [k]; exact mem_univ _)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  unfold fin
  simp only
  rw [hm, card_insert_compl hf hm, Nat.succ_eq_add_one, run_succ, step_some h]

/-- The end of the walk has no unexplored edge, and all sources are at the ends. -/
theorem back_end (n : Sym2 S → ℕ) (Y : S) (R : Finset (Sym2 S)) (v : S) (h0 : ∀ e ∈ R, n e = 0)
    (hs : src inc n = dl v + dl Y) :
    (fin nxt n (v, R)).1 = Y ∧ src inc (fun e => if e ∈ (fin nxt n (v, R)).2 then 0 else n e) = 0 := by
  -- the statement for any current outside `R`
  suffices H : ∀ m, ∀ R : Finset (Sym2 S), Rᶜ.card = m → ∀ v,
      src inc (fun e => if e ∈ R then 0 else n e) = dl v + dl Y →
      (fin nxt n (v, R)).1 = Y ∧ src inc (fun e => if e ∈ (fin nxt n (v, R)).2 then 0 else n e) = 0 by
    refine H _ R rfl v ?_
    rw [← hs]; congr 1; ext e; split_ifs with h
    · exact (h0 e h).symm
    · rfl
  have none_case : ∀ R : Finset (Sym2 S), ∀ v, (∀ u, s(v, u) ∈ R) →
      src inc (fun e => if e ∈ R then 0 else n e) = dl v + dl Y → v = Y := fun R v hu hs => by
    by_contra hv
    have e1 := congrFun hs v
    have e2 : src inc (fun e => if e ∈ R then 0 else n e) v = 0 := by
      unfold src
      rw [Finset.sum_apply]
      refine sum_eq_zero fun e _ => ?_
      by_cases he : e ∈ R
      · simp [he]
      · induction e using Sym2.ind with
        | _ a b =>
          have ha : v ≠ a := fun k => he (k ▸ hu b)
          have hb : v ≠ b := fun k => he (by rw [Sym2.eq_swap]; exact k ▸ hu a)
          simp [inc_mk, dl, ha, hb]
    rw [e2] at e1
    simp [dl, hv] at e1
  intro m
  induction m with
  | zero =>
    intro R hR v hs
    have : R = univ := by rwa [card_eq_zero, compl_eq_empty_iff] at hR
    have hv := none_case R v (fun u => by rw [this]; exact mem_univ _) hs
    have : fin nxt n (v, R) = (v, R) := by unfold fin; simp only [hR]; rfl
    rw [this]
    exact ⟨hv, by rw [hs, hv, two]⟩
  | succ m ih =>
    intro R hR v hs
    rcases hx : nxt v R with _ | u
    · have hv := none_case R v (hr.stop v R hx) hs
      have : fin nxt n (v, R) = (v, R) := run_none hx _
      rw [this]
      exact ⟨hv, by rw [hs, hv, two]⟩
    · have hf := hr.new v R u hx
      rw [fin_some hr hx]
      refine ih _ (card_insert_compl hf hR) _ ?_
      have e : (fun e => if e ∈ R then 0 else n e)
          = Function.update (fun e => if e ∈ insert s(v, u) R then 0 else n e) s(v, u) (n s(v, u)) := by
        ext e
        by_cases h : e = s(v, u)
        · subst h; simp [hf]
        · simp [h]
      rw [e, src_update inc _ _ (by simp)] at hs
      split_ifs with hk
      · rw [ite_eq_left hk, add_zero] at hs; exact hs
      · rw [ite_eq_right hk, mv, dl_move] at hs; exact hs

/-- **The rest of the current**, given the backbone: for each final state `q` and each `φ` that reads the current off the
explored edges only, `E[1(fin = q) φ] Z_{q}(∅) = E[1(fin = q)] ∑_{∂k = ∅, k off q} w(k) φ(k)`. -/
theorem back_rest (Y : S) (q : S × Finset (Sym2 S)) {φ : (Sym2 S → ℕ) → Prop}
    (hφ : ∀ n k, (∀ e ∉ q.2, n e = k e) → (φ n ↔ φ k)) (R : Finset (Sym2 S)) (v : S) :
    ZP K R (dl v + dl Y) (fun n => fin nxt n (v, R) = q ∧ φ n) * Z inc K q.2 0
      = ZP K R (dl v + dl Y) (fun n => fin nxt n (v, R) = q) * ZP K q.2 0 φ := by
  -- a state without unexplored edges
  have stop : ∀ R v, (∀ n, fin nxt n (v, R) = (v, R)) → (∀ u, s(v, u) ∈ R) →
      ZP K R (dl v + dl Y) (fun n => fin nxt n (v, R) = q ∧ φ n) * Z inc K q.2 0
        = ZP K R (dl v + dl Y) (fun n => fin nxt n (v, R) = q) * ZP K q.2 0 φ := fun R v hfin hu => by
    simp only [hfin]
    by_cases hq : (v, R) = q
    · subst hq
      simp only [true_and, ZP_true]
      by_cases hv : v = Y
      · subst hv; rw [two, mul_comm]
      · -- no current has a source at `v`
        have : ∀ ψ, ZP K R (dl v + dl Y) ψ = 0 := fun ψ => by
          refine tsum_eq_zero_iff.2 fun n => ite_eq_right fun ⟨h0, hs⟩ => hv ?_
          have := (back_end hr n Y R v h0 hs).1
          have e : fin nxt n (v, R) = (v, R) := hfin n
          rwa [e] at this
        rw [← ZP_true K R (dl v + dl Y), this, this, zero_mul, zero_mul]
    · simp only [hq, false_and, ZP_false, zero_mul]
  induction h : Rᶜ.card generalizing R v with
  | zero =>
    have hu : R = univ := by rwa [card_eq_zero, compl_eq_empty_iff] at h
    exact stop R v (fun n => by unfold fin; simp only [h]; rfl) fun u => by rw [hu]; exact mem_univ _
  | succ m ih =>
    rcases hx : nxt v R with _ | u
    · exact stop R v (fun n => run_none hx _) (hr.stop v R hx)
    · have hf := hr.new v R u hx
      have hc := card_insert_compl hf h
      have up : ∀ (n : Sym2 S → ℕ) k, ∀ e ∉ insert s(v, u) R, Function.update n s(v, u) k e = n e := fun n k e he =>
        Function.update_of_ne (fun h : e = s(v, u) => he (h.symm ▸ mem_insert_self _ _)) _ _
      have f1 : ∀ (n : Sym2 S → ℕ) k, fin nxt (Function.update n s(v, u) k) (v, R)
          = if Even k then fin nxt n (v, insert s(v, u) R) else fin nxt n (u, insert s(v, u) R) := fun n k => by
        rw [fin_some hr hx, Function.update_self]
        split_ifs
        · exact run_congr hr (q := (v, insert s(v, u) R)) (up n k) _
        · exact run_congr hr (q := (u, insert s(v, u) R)) (up n k) _
      have mono : ∀ (n : Sym2 S → ℕ) x, fin nxt n (x, insert s(v, u) R) = q → s(v, u) ∈ q.2 := fun n x hq => by
        rw [← hq]; exact sub_run n (x, insert s(v, u) R) _ (mem_insert_self _ _)
      have f2 : ∀ (n : Sym2 S → ℕ) k, n s(v, u) = 0 → ((fin nxt (Function.update n s(v, u) k) (v, R) = q
          ∧ φ (Function.update n s(v, u) k)) ↔ if Even k then fin nxt n (v, insert s(v, u) R) = q ∧ φ n
            else fin nxt n (u, insert s(v, u) R) = q ∧ φ n) := fun n k _ => by
        have p : s(v, u) ∈ q.2 → (φ (Function.update n s(v, u) k) ↔ φ n) := fun hq =>
          hφ _ _ fun e he => Function.update_of_ne (fun h : e = s(v, u) => he (h.symm ▸ hq)) _ _
        rw [f1]
        split_ifs
        · exact and_congr_right fun hq => p (mono n v hq)
        · exact and_congr_right fun hq => p (mono n u hq)
      have f3 : ∀ (n : Sym2 S → ℕ) k, n s(v, u) = 0 → (fin nxt (Function.update n s(v, u) k) (v, R) = q
          ↔ if Even k then fin nxt n (v, insert s(v, u) R) = q else fin nxt n (u, insert s(v, u) R) = q) := fun n k _ => by
        rw [f1]; split_ifs <;> rfl
      rw [ZP_rec K hf _ f2, ZP_rec K hf _ f3, dl_move, add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
        ih _ v hc, ih _ u hc]

end DSTriviality.Current
