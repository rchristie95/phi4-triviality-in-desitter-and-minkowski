import DSTriviality.CurrentJoint

/-!
# Step 2 of the mixing proposition, on finite graphs

* `cut_of_good`: the event `𝒢` occurs if no cluster of `n` joins the middle box to the outside of the outer box, and no cluster
  of `n'` joins the inner box to the outside of the box `Λ_m`.
* `one_current`: a connection far from the backbone: the probability is at most that the backbone leaves a set `T`, plus the bound
  of coarse connections off `T`.
* `err_le`: the error of Step 1 is at most the sum of these bounds.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

section
variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ## The surgery -/

/-- A set that no edge of the current leaves. -/
def Closed (P : Finset S) (n : Sym2 S → ℕ) : Prop := ∀ a b, n s(a, b) ≠ 0 → a ∈ P → b ∈ P

lemma src_closed {P : Finset S} {n : Sym2 S → ℕ} (hP : Closed P n) (x : S) :
    src inc (res (touch P) n) x = if x ∈ P then src inc n x else 0 := by
  rw [src_apply, src_apply]
  split_ifs with hx
  · refine sum_congr rfl fun e _ => ?_
    unfold res
    split_ifs with he
    · rfl
    · rw [inc_off fun k => he (mem_touch.2 ⟨x, hx, k⟩), smul_zero, smul_zero]
  · refine sum_eq_zero fun e _ => ?_
    unfold res
    split_ifs with he
    · by_cases h0 : n e = 0
      · rw [h0, zero_smul]
      · rw [inc_off fun k => hx ?_, smul_zero]
        obtain ⟨v, hv, hve⟩ := mem_touch.1 he
        by_cases hvx : v = x
        · exact hvx ▸ hv
        · rw [(Sym2.mem_and_mem_iff hvx).1 ⟨hve, k⟩] at h0
          exact hP _ _ h0 hv
    · rw [zero_smul]

open Classical in
/-- The spins whose cluster meets `B`. -/
noncomputable def meet (B : Finset S) (n : Sym2 S → ℕ) : Finset S := {v | ∃ y ∈ B, con (pos univ n) v y}

lemma mem_meet {B : Finset S} {n : Sym2 S → ℕ} {v : S} : v ∈ meet B n ↔ ∃ y ∈ B, con (pos univ n) v y := by simp [meet]

lemma meet_closed (B : Finset S) (n : Sym2 S → ℕ) : Closed (meet B n) n := fun a b h ha => by
  obtain ⟨y, hy, c⟩ := mem_meet.1 ha
  exact mem_meet.2 ⟨y, hy, Relation.ReflTransGen.head
    (show s(b, a) ∈ pos univ n from mem_filter.2 ⟨mem_univ _, by rwa [Sym2.eq_swap]⟩) c⟩

lemma meet_self {B : Finset S} (n : Sym2 S → ℕ) {v : S} (h : v ∈ B) : v ∈ meet B n :=
  mem_meet.2 ⟨v, h, Relation.ReflTransGen.refl⟩

/-- If an edge of the current touches a closed set, both ends are in it. -/
lemma closed_mem {P : Finset S} {n : Sym2 S → ℕ} (hP : Closed P n) {e : Sym2 S} (h0 : n e ≠ 0) (he : e ∈ touch P) {v : S}
    (hv : v ∈ e) : v ∈ P := by
  obtain ⟨u, hu, hue⟩ := mem_touch.1 he
  by_cases h : u = v
  · exact h ▸ hu
  · rw [(Sym2.mem_and_mem_iff h).1 ⟨hue, hv⟩] at h0
    exact hP _ _ h0 hu

/-- **The surgery is possible** outside two rare events. `I ⊆ Mo` and `Mi ⊆ O` are boxes; the sources of `n` are in `Mo`, those of
`n'` outside `Mi`. -/
theorem cut_of_good {I Mi Mo O : Finset S} (h1 : I ⊆ Mo) (h2 : Mi ⊆ O) {n n' : Sym2 S → ℕ}
    (hn : ∀ v, src inc n v ≠ 0 → v ∈ Mo) (hn' : ∀ v, src inc n' v ≠ 0 → v ∉ Mi)
    (g1 : ¬ ∃ v ∈ Mo, ∃ y ∈ Oᶜ, con (pos univ n) v y) (g2 : ¬ ∃ v ∈ I, ∃ y ∈ Miᶜ, con (pos univ n') v y) :
    Cut inc (touch I) (touch Oᶜ) (src inc n') (n + n') := by
  have c1 := meet_closed Oᶜ n
  have c2 := meet_closed Miᶜ n'
  refine ⟨res (touch (meet Oᶜ n)) n + res (touch (meet Miᶜ n')) n', fun e => ?_, ?_, fun e he => ?_, fun e he => ?_⟩
  · refine add_le_add ?_ ?_ <;> (unfold res; split_ifs <;> simp)
  · rw [src_add]
    ext x
    rw [Pi.add_apply, src_closed c1, src_closed c2]
    have a1 : (if x ∈ meet Oᶜ n then src inc n x else 0) = 0 := by
      split_ifs with h
      · by_contra k
        exact g1 ⟨x, hn x k, mem_meet.1 h⟩
      · rfl
    have a2 : (if x ∈ meet Miᶜ n' then src inc n' x else 0) = src inc n' x := by
      split_ifs with h
      · rfl
      · by_contra k
        exact h (meet_self n' (mem_compl.2 (hn' x (Ne.symm k))))
    rw [a1, a2, zero_add]
  · obtain ⟨v, hv, hve⟩ := mem_touch.1 he
    have a1 : res (touch (meet Oᶜ n)) n e = 0 := by
      unfold res
      split_ifs with h
      · by_contra k
        exact g1 ⟨v, h1 hv, mem_meet.1 (closed_mem c1 k h hve)⟩
      · rfl
    have a2 : res (touch (meet Miᶜ n')) n' e = 0 := by
      unfold res
      split_ifs with h
      · by_contra k
        exact g2 ⟨v, hv, mem_meet.1 (closed_mem c2 k h hve)⟩
      · rfl
    rw [Pi.add_apply, a1, a2]
  · obtain ⟨v, hv, hve⟩ := mem_touch.1 he
    have a1 : e ∈ touch (meet Oᶜ n) := mem_touch.2 ⟨v, meet_self n hv, hve⟩
    have a2 : e ∈ touch (meet Miᶜ n') :=
      mem_touch.2 ⟨v, meet_self n' (mem_compl.2 fun k => mem_compl.1 hv (h2 k)), hve⟩
    simp only [Pi.add_apply, res, a1, a2, ite_true]

/-! ## Paths that leave a set -/

/-- The last exit of a path from `T`. -/
lemma last_exit {U : Finset (Sym2 S)} {T : Finset S} {x y : S} (h : con U x y) (hx : x ∈ T) (hy : y ∉ T) :
    ∃ a ∈ T, ∃ a' ∉ T, s(a, a') ∈ U ∧ con (U \ touch T) a' y := by
  have key : (x ∉ T ∧ con (U \ touch T) x y) ∨ ∃ a ∈ T, ∃ a' ∉ T, s(a, a') ∈ U ∧ con (U \ touch T) a' y := by
    clear hx
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl ⟨hy, Relation.ReflTransGen.refl⟩
    | @head p q hpq _ ih =>
      rcases ih with ⟨hq, c⟩ | r
      · by_cases hp : p ∈ T
        · exact Or.inr ⟨p, hp, q, hq, hpq, c⟩
        · refine Or.inl ⟨hp, Relation.ReflTransGen.head (mem_sdiff.2 ⟨hpq, fun k => ?_⟩) c⟩
          obtain ⟨v, hv, hve⟩ := mem_touch.1 k
          rcases Sym2.mem_iff.1 hve with rfl | rfl
          · exact hp hv
          · exact hq hv
      · exact Or.inr r
  exact key.resolve_left fun k => k.1 hx

/-! ## A connection off the backbone -/

/-- There is a rule for the exploration. -/
lemma exists_rule : ∃ nxt : S → Finset (Sym2 S) → Option S, Rule nxt := by
  classical
  refine ⟨fun v R => if h : ∃ u, s(v, u) ∉ R then some h.choose else none, ⟨fun v R u h => ?_, fun v R h => ?_⟩⟩
  · by_cases k : ∃ u, s(v, u) ∉ R
    · rw [dite_eq_left k] at h
      rw [← Option.some_injective _ h]
      exact k.choose_spec
    · rw [dite_eq_right k] at h; cases h
  · by_cases k : ∃ u, s(v, u) ∉ R
    · rw [dite_eq_left k] at h; cases h
    · push Not at k; exact k

variable (K : Sym2 S → ℝ≥0)

lemma w_pos {n : Sym2 S → ℕ} (h : w K n ≠ 0) {e : Sym2 S} (he : n e ≠ 0) : K e ≠ 0 := fun k => h (by
  unfold w
  rw [prod_eq_zero (mem_univ e) (by rw [k, zero_pow he, zero_div])]; rfl)

lemma ZP_mono_w (R : Finset (Sym2 S)) (A : S → ZMod 2) {ψ ψ' : (Sym2 S → ℕ) → Prop}
    (h : ∀ n, w K n ≠ 0 → ψ n → ψ' n) : ZP K R A ψ ≤ ZP K R A ψ' := by
  classical
  refine tsum_le_tsum fun n => ?_
  by_cases h0 : w K n = 0
  · simp [h0]
  · by_cases h1 : ψ n
    · simp [h1, h n h0 h1]
    · simp [h1]

lemma ZP_or (R : Finset (Sym2 S)) (A : S → ZMod 2) (ψ ψ' : (Sym2 S → ℕ) → Prop) :
    ZP K R A (fun n => ψ n ∨ ψ' n) ≤ ZP K R A ψ + ZP K R A ψ' := by
  classical
  unfold ZP
  rw [← tsum_add]
  refine tsum_le_tsum fun n => ?_
  by_cases h1 : ψ n <;> by_cases h2 : ψ' n <;> by_cases h3 : (∀ e ∈ R, n e = 0) ∧ src inc n = A <;> simp [h1, h2, h3]

lemma ZP_ex {α : Type*} (𝒬 : Finset α) (R : Finset (Sym2 S)) (A : S → ZMod 2) (ψ : α → (Sym2 S → ℕ) → Prop) :
    ZP K R A (fun n => ∃ q ∈ 𝒬, ψ q n) ≤ ∑ q ∈ 𝒬, ZP K R A (ψ q) := by
  classical
  unfold ZP
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun n => ?_
  by_cases h3 : (∀ e ∈ R, n e = 0) ∧ src inc n = A
  · simp only [ite_eq_left h3]
    rw [← mul_sum]
    refine mul_le_mul_right ?_ _
    by_cases h : ∃ q ∈ 𝒬, ψ q n
    · obtain ⟨q, hq, hq'⟩ := id h
      rw [ite_eq_left h]
      exact (ite_eq_left hq').symm.le.trans
        (single_le_sum (f := fun q => if ψ q n then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) hq)
    · rw [ite_eq_right h]; exact zero_le
  · simp only [ite_eq_right h3, sum_const_zero, le_refl]

lemma ZP_part {α : Type*} (𝒬 : Finset α) (R : Finset (Sym2 S)) (A : S → ZMod 2) (f : (Sym2 S → ℕ) → α) :
    ∑ q ∈ 𝒬, ZP K R A (fun n => f n = q) ≤ Z inc K R A := by
  classical
  unfold ZP Z
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun n => ?_
  by_cases h3 : (∀ e ∈ R, n e = 0) ∧ src inc n = A
  · simp only [ite_eq_left h3]
    rw [← mul_sum]
    refine (mul_le_mul_right ?_ _).trans_eq (mul_one _)
    by_cases h : f n ∈ 𝒬
    · rw [sum_eq_single (f n) (fun q _ hq => ite_eq_right (Ne.symm hq)) fun k => absurd h k, ite_eq_left rfl]
    · rw [sum_eq_zero fun q hq => ite_eq_right fun k => h (by rw [k]; exact hq)]; exact zero_le
  · simp only [ite_eq_right h3, sum_const_zero, le_refl]

variable {nxt : S → Finset (Sym2 S) → Option S} (hr : Rule nxt)

/-- The backbone goes from `T` to its complement. -/
def Leave (nxt : S → Finset (Sym2 S) → Option S) (T : Finset S) (X : S) (n : Sym2 S → ℕ) : Prop :=
  ∃ v ∈ T, ∃ v' ∉ T, Hit nxt v v' (fun _ _ => True) (X, ∅) n

lemma run_stay {T : Finset S} {X : S} (hX : X ∈ T) {n : Sym2 S → ℕ} (h : ¬ Leave nxt T X n) (t : ℕ) :
    (run nxt n (X, ∅) t).1 ∈ T := by
  induction t with
  | zero => exact hX
  | succ t ih =>
    rw [run_succ']
    rcases hq : run nxt n (X, ∅) t with ⟨v, R⟩
    rw [hq] at ih
    rcases hx : nxt v R with _ | u
    · rw [step_none hx]; exact ih
    · rw [step_some hx]
      by_cases he : Even (n s(v, u))
      · simpa only [ite_eq_left he] using ih
      · simp only [ite_eq_right he]
        by_contra hu
        exact h ⟨v, ih, u, hu, t, by rw [hq], by rw [hq]; exact hx, he, trivial⟩

include hr in
/-- **A connection off the backbone**: `g` reads edges that do not touch `T`. -/
theorem ZP_stay {T : Finset S} {X : S} (hX : X ∈ T) (Y : S) {g : (Sym2 S → ℕ) → Prop}
    (hg : ∀ n k, (∀ e ∉ touch T, n e = k e) → (g n ↔ g k)) {β : ℝ≥0∞}
    (hβ : ∀ R ⊆ touch T, ZP K R 0 g ≤ β * Z inc K R 0) :
    ZP K ∅ (dl X + dl Y) g ≤ ZP K ∅ (dl X + dl Y) (Leave nxt T X) + β * Z inc K ∅ (dl X + dl Y) := by
  classical
  set A : S → ZMod 2 := dl X + dl Y
  let 𝒬 : Finset (S × Finset (Sym2 S)) := {q | q.2 ⊆ touch T}
  have s1 : ZP K ∅ A g ≤ ZP K ∅ A (fun n => Leave nxt T X n ∨ ∃ q ∈ 𝒬, fin nxt n (X, ∅) = q ∧ g n) := by
    refine ZP_mono_w K _ _ fun n _ hn => ?_
    by_cases hl : Leave nxt T X n
    · exact Or.inl hl
    · refine Or.inr ⟨_, mem_filter.2 ⟨mem_univ _, fun e he => ?_⟩, rfl, hn⟩
      obtain ⟨j, _, hj⟩ := back_touch n X _ e he
      exact mem_touch.2 ⟨_, run_stay hX hl j, hj⟩
  refine s1.trans ((ZP_or K _ _ _ _).trans (add_le_add le_rfl ?_))
  refine (ZP_ex K 𝒬 _ _ fun q n => fin nxt n (X, ∅) = q ∧ g n).trans ?_
  have s3 : ∀ q ∈ 𝒬, ZP K ∅ A (fun n => fin nxt n (X, ∅) = q ∧ g n) ≤ β * ZP K ∅ A (fun n => fin nxt n (X, ∅) = q) :=
    fun q hq => by
      have hq := (mem_filter.1 hq).2
      have b := back_rest hr K Y q (φ := g) (fun n k h => hg n k fun e he => h e fun k => he (hq k)) ∅ X
      have z0 := Z_pos inc K q.2
      have zt := Z_ne_top inc K q.2 0
      refine (ENNReal.mul_le_mul_iff_left z0 zt).1 ?_
      rw [b]
      calc _ ≤ ZP K ∅ A (fun n => fin nxt n (X, ∅) = q) * (β * Z inc K q.2 0) := mul_le_mul_right (hβ q.2 hq) _
        _ = _ := by ring
  refine (sum_le_sum s3).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_right (ZP_part K 𝒬 ∅ A fun n => fin nxt n (X, ∅)) _

end

/-! ## Blocks -/

section
variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0)
  (nb : V → V → Prop) [DecidableRel nb] (J : ℝ≥0)

/-- The bound of `lem:coarse`. -/
noncomputable def coB (A B : Finset V) : ℝ≥0∞ :=
  8 * J ^ 2 * ∑ a ∈ A, ∑ a' ∈ Aᶜ, ∑ s ∈ B, ∑ s' ∈ Bᶜ,
    if nb a a' ∧ nb s s' then GG K Q a s * GG K Q a' s' + GG K Q a s' * GG K Q a' s else 0

/-- The bound of `lem:back` (a) for the event that the backbone leaves `T`. -/
noncomputable def leB (T : Finset V) (h : V → ℝ≥0∞) (x : V) : ℝ≥0∞ :=
  ∑ v ∈ T, ∑ v' ∈ Tᶜ, (if nb v v' then 2 * (J : ℝ≥0∞) * GG K Q x v * h v' else 0) / h x

/-- The edges with a coupling that do not touch `T`. -/
noncomputable def offT (T : Finset V) : Finset (Sym2 (V × Fin b)) := {e | e ∉ touch (bk b T) ∧ K e ≠ 0}

/-- `A` and `B` are connected off `T`. -/
def conT (T A B : Finset V) (n : Sym2 (V × Fin b) → ℕ) : Prop :=
  ∃ x ∈ bk b A, ∃ y ∈ bk b B, con (pos (offT K T) n) x y

variable {K Q nb J}

lemma near_nb (hK : Near K Q nb J) {p q : V × Fin b} (h : p.1 ≠ q.1) (hk : K s(p, q) ≠ 0) : nb p.1 q.1 := by
  by_contra k
  exact hk ((hK p.1 q.1 p.2 q.2 h).2 k)

lemma coarse_one (hK : Near K Q nb J) {T A B : Finset V} (hd : Disjoint A B) (hAB : ∀ x ∈ A, ∀ y ∈ B, ¬ nb x y)
    {R : Finset (Sym2 (V × Fin b))} (hR : R ⊆ touch (bk b T)) :
    ZP K R 0 (conT K T A B) ≤ coB K Q nb J A B * Z inc K R 0 := by
  classical
  have h := coarse_sites hK (A := A) (B := B) (H := offT K T) (R := R)
    (fun e he k => (mem_filter.1 k).2.1 (hR he)) (fun x hx y hy i j k => ?_) hd
  · rw [ENNReal.div_le_iff (mul_ne_zero (Z_pos inc K R) (Z_pos inc K ∅))
      (ENNReal.mul_ne_top (Z_ne_top inc K R 0) (Z_ne_top inc K ∅ 0))] at h
    have e : ZP K R 0 (conT K T A B) * Z inc K ∅ 0
        = pr inc K 0 0 (fun n _ => off R n * if conT K T A B n then 1 else 0) := by
      unfold ZP Z pr off
      rw [tsum_prod', ← ENNReal.tsum_mul_right]
      refine tsum_congr fun n => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun n' => ?_
      by_cases h1 : ∀ e ∈ R, n e = 0 <;> by_cases h2 : src inc n = 0 <;> by_cases h3 : src inc n' = 0 <;>
        by_cases h4 : conT K T A B n <;> simp [h1, h2, h3, h4]
    refine (ENNReal.mul_le_mul_iff_left (Z_pos inc K ∅) (Z_ne_top inc K ∅ 0)).1 ?_
    rw [e, mul_assoc]
    refine le_trans (pr_mono inc K _ _ fun n n' => mul_le_mul_right ?_ _) h
    by_cases h4 : conT K T A B n
    · rw [ite_eq_left h4, ite_eq_left]
      obtain ⟨x, hx, y, hy, c⟩ := h4
      refine ⟨x, hx, y, hy, con_mono (fun e he => ?_) c⟩
      have he := mem_filter.1 he
      exact mem_filter.2 ⟨he.1, fun k => he.2 (Nat.eq_zero_of_add_eq_zero_right k)⟩
    · rw [ite_eq_right h4]; exact zero_le
  · have hne : x ≠ y := fun k => disjoint_left.1 hd hx (k ▸ hy)
    exact hAB x hx y hy (near_nb hK (p := (x, i)) (q := (y, j)) hne (mem_filter.1 k).2.2)

variable (K Q)

lemma Pav_mono_add (D : Finset V) (wt : V → ℝ≥0) (x : V) {ψ ψ' : Fin b → (Sym2 (V × Fin b) → ℕ) → Prop} {β : ℝ≥0∞}
    (h : ∀ i Y, ZP K ∅ (dl (x, i) + dl Y) (ψ i) ≤ ZP K ∅ (dl (x, i) + dl Y) (ψ' i) + β * Z inc K ∅ (dl (x, i) + dl Y)) :
    Pav K Q D wt x ψ ≤ Pav K Q D wt x ψ' + β := by
  have one : ∀ i Y, ZP K ∅ (dl (x, i) + dl Y) (ψ i) / Z inc K ∅ (dl (x, i) + dl Y)
      ≤ ZP K ∅ (dl (x, i) + dl Y) (ψ' i) / Z inc K ∅ (dl (x, i) + dl Y) + β := fun i Y => by
    refine (ENNReal.div_le_div_right (h i Y) _).trans ?_
    rw [ENNReal.add_div]
    refine add_le_add le_rfl ?_
    rw [mul_div_assoc]
    exact (mul_le_mul_right ENNReal.div_self_le_one _).trans_eq (mul_one _)
  have : β * (hh K Q D wt x / hh K Q D wt x) ≤ β := (mul_le_mul_right ENNReal.div_self_le_one _).trans_eq (mul_one _)
  refine le_trans ?_ (add_le_add (le_refl (Pav K Q D wt x ψ')) this)
  unfold Pav
  rw [← mul_div_assoc, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  have e : β * hh K Q D wt x = ∑ y ∈ D, (wt y : ℝ≥0∞) * ∑ i, ∑ j, (Q : ℝ≥0∞) ^ 2 * cr K (dl (x, i) + dl (y, j)) * β := by
    unfold hh GG
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [← sum_mul]
    ring
  rw [e, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_add, ← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun i _ => ?_) _
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (one i (y, j)) _

lemma Pav_union {α : Type*} [Fintype α] (D : Finset V) (wt : V → ℝ≥0) (x : V)
    (ψ : α → Fin b → (Sym2 (V × Fin b) → ℕ) → Prop) :
    Pav K Q D wt x (fun i n => ∃ k, ψ k i n) ≤ ∑ k, Pav K Q D wt x (ψ k) := by
  have e : ∀ (F : α → V → Fin b → Fin b → ℝ≥0∞), ∑ k, ∑ y ∈ D, (wt y : ℝ≥0∞) * ∑ i, ∑ j, F k y i j
      = ∑ y ∈ D, (wt y : ℝ≥0∞) * ∑ i, ∑ j, ∑ k, F k y i j := fun F => by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum, sum_comm]
    congr 1
    exact sum_congr rfl fun i _ => sum_comm
  unfold Pav
  simp only [div_eq_mul_inv]
  rw [← sum_mul, e]
  refine mul_le_mul_left (sum_le_sum fun y _ => mul_le_mul_right (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) _) _
  rw [← mul_sum, ← sum_mul]
  exact mul_le_mul_right (mul_le_mul_left (ZP_union ∅ _ _) _) _

lemma Pav_false (D : Finset V) (wt : V → ℝ≥0) (x : V) {ψ : Fin b → (Sym2 (V × Fin b) → ℕ) → Prop} (h : ∀ i n, ¬ ψ i n) :
    Pav K Q D wt x ψ = 0 := by
  have : ψ = fun _ _ => False := by ext i n; exact iff_false_intro (h i n)
  subst this
  unfold Pav
  simp [ZP_false]

variable {K Q}

/-- **One current with a backbone**: a connection of `A` and `B` off `T`, for a backbone that starts in `T`. -/
theorem one_current (hK : Near K Q nb J) (D : Finset V) (wt : V → ℝ≥0) {T A B : Finset V} (hd : Disjoint A B)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, ¬ nb x y) {x : V} (hx : x ∈ T) :
    Pav K Q D wt x (fun _ n => conT K T A B n) ≤ leB K Q nb J T (hh K Q D wt) x + coB K Q nb J A B := by
  classical
  obtain ⟨nxt, hr⟩ := exists_rule (S := V × Fin b)
  have s1 : Pav K Q D wt x (fun _ n => conT K T A B n)
      ≤ Pav K Q D wt x (fun i n => Leave nxt (bk b T) (x, i) n) + coB K Q nb J A B := by
    refine Pav_mono_add K Q D wt x fun i Y => ZP_stay K hr (mem_product.2 ⟨hx, mem_univ _⟩) Y (fun n k h => ?_)
      fun R hR => coarse_one hK hd hAB hR
    have : pos (offT K T) n = pos (offT K T) k := filter_congr fun e he => by rw [h e (mem_filter.1 he).2.1]
    unfold conT; rw [this]
  refine s1.trans (add_le_add ?_ le_rfl)
  have s2 : Pav K Q D wt x (fun i n => Leave nxt (bk b T) (x, i) n)
      ≤ Pav K Q D wt x (fun i n => ∃ p : V × V, (p.1 ∈ T ∧ p.2 ∉ T) ∧
        ∃ k : Fin b × Fin b, Hit nxt (p.1, k.1) (p.2, k.2) (fun _ _ => True) ((x, i), ∅) n) + 0 := by
    refine Pav_mono_add K Q D wt x fun i Y => ?_
    rw [zero_mul, add_zero]
    refine ZP_mono_w K _ _ fun n _ hn => ?_
    obtain ⟨⟨v, k⟩, hv, ⟨v', k'⟩, hv', h⟩ := hn
    exact ⟨(v, v'), ⟨(mem_product.1 hv).1, fun h => hv' (mem_product.2 ⟨h, mem_univ _⟩)⟩, (k, k'), h⟩
  rw [add_zero] at s2
  refine s2.trans ((Pav_union K Q D wt x _).trans ?_)
  rw [Fintype.sum_prod_type]
  unfold leB
  rw [← sum_subset (subset_univ T) fun v _ hv => sum_eq_zero fun v' _ => Pav_false K Q D wt x fun i n h => hv h.1.1]
  refine sum_le_sum fun v hv => ?_
  rw [← sum_subset (subset_univ Tᶜ) fun v' _ hv' => Pav_false K Q D wt x fun i n h => hv' (mem_compl.2 h.1.2)]
  refine sum_le_sum fun v' hv' => ?_
  have hv' := mem_compl.1 hv'
  simp only [hv, hv', not_false_eq_true, and_self, true_and]
  exact back_sites_one hr hK x fun k => hv' (k ▸ hv)

/-- The first event: from `Mo` to the outside of `O`. -/
lemma far_path (hK : Near K Q nb J) {T A Mo O : Finset V} (h1 : Mo ⊆ T) (h2 : T ⊆ O)
    (h3 : ∀ a ∈ T, ∀ a' ∉ T, nb a a' → a' ∈ A) {n : Sym2 (V × Fin b) → ℕ} (hw : w K n ≠ 0)
    (h : ∃ v ∈ bk b Mo, ∃ y ∈ (bk b O)ᶜ, con (pos univ n) v y) : conT K T A Oᶜ n := by
  obtain ⟨v, hv, y, hy, c⟩ := h
  rw [compl_bk] at hy
  have hyT : y ∉ bk b T := fun k => mem_compl.1 (mem_product.1 hy).1 (h2 (mem_product.1 k).1)
  obtain ⟨a, ha, a', ha', e, c'⟩ := last_exit c (mem_product.2 ⟨h1 (mem_product.1 hv).1, mem_univ _⟩) hyT
  have haT := (mem_product.1 ha).1
  have haT' : a'.1 ∉ T := fun k => ha' (mem_product.2 ⟨k, mem_univ _⟩)
  have hk := w_pos K hw (mem_filter.1 e).2
  refine ⟨a', mem_product.2 ⟨h3 _ haT _ haT' (near_nb hK (fun k => haT' (k ▸ haT)) hk), mem_univ _⟩, y, hy,
    con_mono (fun f hf => ?_) c'⟩
  have hf := mem_sdiff.1 hf
  have hf0 := (mem_filter.1 hf.1).2
  exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hf.2, w_pos K hw hf0⟩, hf0⟩

/-- The second event: from `I` to the outside of `Mi`, seen inside the complement of `T`. -/
lemma near_path (hK : Near K Q nb J) {T W I Mi : Finset V} (h1 : I ⊆ W) (h2 : W ⊆ Mi) (h3 : ∀ v ∈ W, v ∉ T)
    (h4 : ∀ a ∉ W, ∀ a' ∈ W, nb a a' → a ∉ T) {n : Sym2 (V × Fin b) → ℕ} (hw : w K n ≠ 0)
    (h : ∃ v ∈ bk b I, ∃ y ∈ (bk b Mi)ᶜ, con (pos univ n) v y) : conT K T I Wᶜ n := by
  obtain ⟨v, hv, y, hy, c⟩ := h
  rw [compl_bk] at hy
  have hyW : y ∈ bk b Wᶜ := mem_product.2 ⟨mem_compl.2 fun k => mem_compl.1 (mem_product.1 hy).1 (h2 k), mem_univ _⟩
  have hvW : v ∉ bk b Wᶜ := fun k => mem_compl.1 (mem_product.1 k).1 (h1 (mem_product.1 hv).1)
  obtain ⟨a, ha, a', ha', e, c'⟩ := last_exit (con_symm c) hyW hvW
  have haW := mem_compl.1 (mem_product.1 ha).1
  have haW' : a'.1 ∈ W := by
    by_contra k; exact ha' (mem_product.2 ⟨mem_compl.2 k, mem_univ _⟩)
  have he0 := (mem_filter.1 e).2
  have haT : a.1 ∉ T := h4 _ haW _ haW' (near_nb hK (fun k => haW (k ▸ haW')) (w_pos K hw he0))
  have sub : ∀ f ∈ pos univ n \ touch (bk b Wᶜ), f ∈ pos (offT K T) n := fun f hf => by
    have hf := mem_sdiff.1 hf
    have hf0 := (mem_filter.1 hf.1).2
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun k => hf.2 ?_, w_pos K hw hf0⟩, hf0⟩
    obtain ⟨u, hu, huf⟩ := mem_touch.1 k
    exact mem_touch.2 ⟨u, mem_product.2 ⟨mem_compl.2 fun k => h3 _ k (mem_product.1 hu).1, mem_univ _⟩, huf⟩
  refine ⟨v, hv, a, ha, (con_symm (con_mono sub c')).tail ?_⟩
  rw [Sym2.eq_swap]
  refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun k => ?_, w_pos K hw he0⟩, he0⟩
  obtain ⟨u, hu, huf⟩ := mem_touch.1 k
  rcases Sym2.mem_iff.1 huf with rfl | rfl
  · exact haT (mem_product.1 hu).1
  · exact h3 _ haW' (mem_product.1 hu).1

end

end DSTriviality.Current
