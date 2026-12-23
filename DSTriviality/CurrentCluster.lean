import DSTriviality.CurrentBlocks

/-!
# Two connections at once: the three-spin bound

* `cluster_split`: given the cluster of `V` in `n + n'`, the currents off the cluster are independent currents on the depleted
  graph, with all the sources.
* `conn_le`: `P^{A,B}[V ↔ U] ≤ P^{A,∅}[V ↔ U] + P^{∅,B}[V ↔ U]` for `A = {X,U}`, `B = {U,Y}`.
* `two_conn`: `⟨XY⟩ P^{XY,∅}[U, V ↔ X] ≤ ⟨XU⟩⟨UV⟩⟨VY⟩ + ⟨XV⟩⟨VU⟩⟨UY⟩`, inequality (A.11) of Aizenman and Duminil-Copin.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

variable {S : Type*} [Fintype S] [DecidableEq S]

open Classical in
/-- The cluster of `V`. -/
noncomputable def cl (V : S) (m : Sym2 S → ℕ) : Finset S := {x | con (pos univ m) V x}

lemma mem_cl {V x : S} {m : Sym2 S → ℕ} : x ∈ cl V m ↔ con (pos univ m) V x := by simp [cl]

lemma mem_touch {T : Finset S} {e : Sym2 S} : e ∈ touch T ↔ ∃ v ∈ T, v ∈ e := by simp [touch]

lemma cl_closed {V a b : S} {m : Sym2 S → ℕ} (h : m s(a, b) ≠ 0) (ha : a ∈ cl V m) : b ∈ cl V m :=
  mem_cl.2 ((mem_cl.1 ha).tail (mem_filter.2 ⟨mem_univ _, h⟩))

lemma cl_self (V : S) (m : Sym2 S → ℕ) : V ∈ cl V m := mem_cl.2 Relation.ReflTransGen.refl

/-- That the cluster is `T` can be read off the edges that touch `T`. -/
lemma cl_loc {V : S} {T : Finset S} {m k : Sym2 S → ℕ} (h : ∀ e ∈ touch T, m e = k e) (hm : cl V m = T) : cl V k = T := by
  have hV : V ∈ T := hm ▸ cl_self V m
  ext x
  constructor
  · intro hx
    induction mem_cl.1 hx with
    | refl => exact hV
    | @tail b c hb hc ih =>
      have hbT := ih (mem_cl.2 hb)
      have t : s(b, c) ∈ touch T := mem_touch.2 ⟨b, hbT, Sym2.mem_mk_left _ _⟩
      have := (mem_filter.1 hc).2
      rw [← h _ t] at this
      rw [← hm] at hbT ⊢
      exact cl_closed this hbT
  · intro hx
    rw [← hm] at hx
    induction mem_cl.1 hx with
    | refl => exact cl_self V k
    | @tail b c hb hc ih =>
      have hbT : b ∈ T := hm ▸ mem_cl.2 hb
      have t : s(b, c) ∈ touch T := mem_touch.2 ⟨b, hbT, Sym2.mem_mk_left _ _⟩
      have := (mem_filter.1 hc).2
      rw [h _ t] at this
      exact cl_closed this (ih (mem_cl.2 hb))

/-- The part of a current on the edges `P`. -/
def res (P : Finset (Sym2 S)) (n : Sym2 S → ℕ) : Sym2 S → ℕ := fun e => if e ∈ P then n e else 0

lemma inc_off {e : Sym2 S} {x : S} (h : x ∉ e) : inc e x = 0 := by
  induction e using Sym2.ind with
  | _ a b =>
    have ha : x ≠ a := fun k => h (k ▸ Sym2.mem_mk_left _ _)
    have hb : x ≠ b := fun k => h (k ▸ Sym2.mem_mk_right _ _)
    simp [inc_mk, dl, ha, hb]

lemma src_apply (n : Sym2 S → ℕ) (x : S) : src inc n x = ∑ e, n e • inc e x := by
  simp only [src, Finset.sum_apply, Pi.smul_apply]

/-- The sources of the part of `n` that touches the cluster are the sources in the cluster. -/
lemma src_res {V : S} {T : Finset S} {n m : Sym2 S → ℕ} (hn : ∀ e, n e ≤ m e) (hm : cl V m = T) (x : S) :
    src inc (res (touch T) n) x = if x ∈ T then src inc n x else 0 := by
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
        have hme : m e ≠ 0 := fun k => h0 (Nat.le_zero.1 (k ▸ hn e))
        by_cases hvx : v = x
        · exact hvx ▸ hv
        · rw [(Sym2.mem_and_mem_iff hvx).1 ⟨hve, k⟩] at hme
          rw [← hm] at hv ⊢
          exact cl_closed hme hv
    · rw [zero_smul]

/-- The number of sources is even. -/
lemma src_even (n : Sym2 S → ℕ) : ∑ x, src inc n x = 0 := by
  simp only [src_apply]
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  rw [← smul_sum]
  induction e using Sym2.ind with
  | _ a b =>
    simp only [inc_mk, Pi.add_apply, sum_add_distrib, dl, sum_pi_single', mem_univ, ite_true]
    rw [CharTwo.add_self_eq_zero, smul_zero]

/-- The number of sources in a cluster is even. -/
lemma src_cl {V : S} {T : Finset S} {n m : Sym2 S → ℕ} (hn : ∀ e, n e ≤ m e) (hm : cl V m = T) :
    ∑ x ∈ T, src inc n x = 0 := by
  have h := src_even (res (touch T) n)
  simp only [src_res hn hm] at h
  rwa [sum_ite_mem, univ_inter] at h

/-- The two sources of a current are connected. -/
lemma src_con {X Y : S} {n n' : Sym2 S → ℕ} (h : src inc n = dl X + dl Y) : con (pos univ (n + n')) X Y :=
  cut_con (k := n) (fun e => Nat.le_add_right _ _) h

variable (K : Sym2 S → ℝ≥0)

open Classical in
/-- Sum over currents with sources `A`. -/
noncomputable def ZS (A : S → ZMod 2) (φ : (Sym2 S → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n, w K n * ((if src inc n = A then 1 else 0) * φ n)

/-- Exchange the parts of two currents off `P`. -/
def ex (P : Finset (Sym2 S)) : ((Sym2 S → ℕ) × (Sym2 S → ℕ)) ≃ ((Sym2 S → ℕ) × (Sym2 S → ℕ)) :=
  Function.Involutive.toPerm
    (fun p => (fun e => if e ∈ P then p.1 e else p.2 e, fun e => if e ∈ P then p.2 e else p.1 e)) fun p => by
      ext e <;> by_cases h : e ∈ P <;> simp [h]

lemma w_ex (P : Finset (Sym2 S)) (p : (Sym2 S → ℕ) × (Sym2 S → ℕ)) :
    w K (ex P p).1 * w K (ex P p).2 = w K p.1 * w K p.2 := by
  obtain ⟨n, m⟩ := p
  have h : ∀ n' m' : Sym2 S → ℕ, (∀ e, (n' e = n e ∧ m' e = m e) ∨ (n' e = m e ∧ m' e = n e)) →
      w K n' * w K m' = w K n * w K m := fun n' m' h => by
    unfold w
    rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← prod_mul_distrib, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun e _ => ?_
    rcases h e with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b, mul_comm]
  refine h _ _ fun e => ?_
  by_cases he : e ∈ P
  · exact Or.inl ⟨ite_eq_left he, ite_eq_left he⟩
  · exact Or.inr ⟨ite_eq_right he, ite_eq_right he⟩

lemma ZS_swap (P : Finset (Sym2 S)) {A D : S → ZMod 2} {φ : (Sym2 S → ℕ) → ℝ≥0∞} (hφ : On P φ)
    (hA : ∀ n, φ n ≠ 0 → src inc n = A → src inc (res P n) = 0)
    (hD : ∀ n, φ n ≠ 0 → src inc n = D → src inc (res P n) = 0) :
    ZS K A φ * Z inc K P D = ZS K D φ * Z inc K P A := by
  classical
  have ex2 : ∀ B B' : S → ZMod 2, ZS K B φ * Z inc K P B' = ∑' p : (Sym2 S → ℕ) × (Sym2 S → ℕ),
      w K p.1 * w K p.2 * (((if src inc p.1 = B then 1 else 0) * φ p.1)
        * if (∀ e ∈ P, p.2 e = 0) ∧ src inc p.2 = B' then 1 else 0) := fun B B' => by
    unfold ZS Z
    rw [tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun m => ?_
    split_ifs <;> ring
  rw [ex2, ex2, ← (ex P).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [w_ex]
  congr 1
  obtain ⟨n, m⟩ := p
  set n' := (ex P (n, m)).1 with hn'
  set m' := (ex P (n, m)).2 with hm'
  have en : ∀ e, n' e = if e ∈ P then n e else m e := fun e => rfl
  have em : ∀ e, m' e = if e ∈ P then m e else n e := fun e => rfl
  have f1 : φ n' = φ n := hφ _ _ fun e he => by rw [en, ite_eq_left he]
  have o1 : (∀ e ∈ P, m' e = 0) ↔ ∀ e ∈ P, m e = 0 :=
    forall₂_congr fun e he => by rw [em, ite_eq_left he]
  simp only
  rw [f1]
  by_cases h0 : φ n = 0
  · simp [h0]
  by_cases hm0 : ∀ e ∈ P, m e = 0
  · have r1 : res P n' = res P n := by
      ext e; unfold res; split_ifs with h
      · rw [en, ite_eq_left h]
      · rfl
    have s1 : src inc n' = src inc (res P n) + src inc m := by
      rw [← src_add]; congr 1; ext e
      by_cases h : e ∈ P
      · rw [en, ite_eq_left h, Pi.add_apply, hm0 e h, res, ite_eq_left h, add_zero]
      · rw [en, ite_eq_right h, Pi.add_apply, res, ite_eq_right h, zero_add]
    have s2 : src inc n = src inc (res P n) + src inc m' := by
      rw [← src_add]; congr 1; ext e
      by_cases h : e ∈ P
      · rw [Pi.add_apply, em, ite_eq_left h, hm0 e h, res, ite_eq_left h, add_zero]
      · rw [Pi.add_apply, em, ite_eq_right h, res, ite_eq_right h, zero_add]
    by_cases hr : src inc (res P n) = 0
    · rw [hr, zero_add] at s1 s2
      simp only [o1, eq_true hm0, true_and, s1, s2]
      split_ifs <;> simp
    · have a1 : src inc n ≠ D := fun k => hr (hD n h0 k)
      have a2 : src inc n' ≠ A := fun k => hr (r1 ▸ hA n' (f1.symm ▸ h0) k)
      simp [a1, a2]
  · have : ¬ ∀ e ∈ P, m' e = 0 := fun k => hm0 (o1.1 k)
    simp [hm0, this]

/-! ## Pairs of currents with a given cluster -/

lemma pr_comm (A C : S → ZMod 2) (Ψ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) :
    pr inc K A C Ψ = pr inc K C A fun n n' => Ψ n' n := by
  unfold pr
  rw [← (Equiv.prodComm _ _).tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, and_comm, mul_comm (w K p.1)]

lemma pr_fst (A C : S → ZMod 2) (Ψ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) :
    pr inc K A C Ψ = ZS K C fun n' => ZS K A fun n => Ψ n n' := by
  classical
  unfold pr ZS
  rw [tsum_prod', tsum_comm]
  refine tsum_congr fun n' => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases h1 : src inc n = A <;> by_cases h2 : src inc n' = C <;> simp [h1, h2] <;> ring

lemma ZS_mul (A : S → ZMod 2) (φ : (Sym2 S → ℕ) → ℝ≥0∞) (c : ℝ≥0∞) : ZS K A φ * c = ZS K A fun n => φ n * c := by
  unfold ZS
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun n => by ring

open Classical in
/-- Pairs of currents for which the cluster of `V` is `T`. -/
noncomputable def LT (V : S) (T : Finset S) (A B : S → ZMod 2) : ℝ≥0∞ :=
  pr inc K A B fun n n' => if cl V (n + n') = T then 1 else 0

/-- Either no source in `T`, or an odd number. -/
def Good (T : Finset S) (A : S → ZMod 2) : Prop := (∀ x ∈ T, A x = 0) ∨ ∑ x ∈ T, A x ≠ 0

lemma good_zero (T : Finset S) : Good T (0 : S → ZMod 2) := Or.inl fun _ _ => rfl

lemma good_pair {T : Finset S} {U : S} (hU : U ∉ T) (X : S) : Good T (dl X + dl U) := by
  by_cases hX : X ∈ T
  · right
    simp only [Pi.add_apply, sum_add_distrib, dl, sum_pi_single', hX, hU, ite_true, ite_false, add_zero]
    exact one_ne_zero
  · left
    intro x hx
    have h1 : x ≠ X := fun k => hX (k ▸ hx)
    have h2 : x ≠ U := fun k => hU (k ▸ hx)
    simp [dl, h1, h2]

lemma LT_comm (V : S) (T : Finset S) (A B : S → ZMod 2) : LT K V T A B = LT K V T B A := by
  unfold LT
  rw [pr_comm]
  simp only [add_comm]

/-- The sources of the first current, moved to a current off the cluster. -/
lemma LT_move (V : S) {T : Finset S} {A : S → ZMod 2} (hA : Good T A) (B : S → ZMod 2) :
    LT K V T A B * Z inc K (touch T) 0 = LT K V T 0 B * Z inc K (touch T) A := by
  classical
  rcases hA with hA | hA
  · unfold LT
    rw [pr_fst, pr_fst, ZS_mul, ZS_mul]
    congr 1
    ext n'
    have key : ∀ {C : S → ZMod 2}, (∀ x ∈ T, C x = 0) → ∀ n, (if cl V (n + n') = T then (1:ℝ≥0∞) else 0) ≠ 0 →
        src inc n = C → src inc (res (touch T) n) = 0 := fun {C} hC n h1 h2 => by
      have h3 : cl V (n + n') = T := by by_contra k; exact h1 (ite_eq_right k)
      ext x
      rw [src_res (fun e => Nat.le_add_right _ _) h3, h2]
      split_ifs with hx
      · exact hC x hx
      · rfl
    refine ZS_swap K (touch T) (fun n k h => ?_) (key hA) (key fun _ _ => rfl)
    have h' : ∀ e ∈ touch T, (n + n') e = (k + n') e := fun e he => by simp only [Pi.add_apply, h e he]
    have : cl V (n + n') = T ↔ cl V (k + n') = T := ⟨cl_loc h', cl_loc fun e he => (h' e he).symm⟩
    simp only [this]
  · have z1 : LT K V T A B = 0 := by
      refine tsum_eq_zero_iff.2 fun p => ?_
      by_cases h1 : src inc p.1 = A
      · have : cl V (p.1 + p.2) ≠ T := fun k => hA (h1 ▸ src_cl (fun e => Nat.le_add_right _ _) k)
        simp [this]
      · simp [h1]
    have z2 : Z inc K (touch T) A = 0 := by
      obtain ⟨x, hx, hx'⟩ := exists_ne_zero_of_sum_ne_zero hA
      refine tsum_eq_zero_iff.2 fun n => ite_eq_right fun ⟨h0, hs⟩ => hx' ?_
      rw [← hs, src_apply]
      refine sum_eq_zero fun e _ => ?_
      by_cases he : x ∈ e
      · rw [h0 e (mem_touch.2 ⟨x, hx, he⟩), zero_smul]
      · rw [inc_off he, smul_zero]
    rw [z1, z2, zero_mul, mul_zero]

/-- The correlation on the graph without the edges that touch `T`. -/
noncomputable def cT (T : Finset S) (A : S → ZMod 2) : ℝ≥0∞ := Z inc K (touch T) A / Z inc K (touch T) 0

lemma cT_le (T : Finset S) (A : S → ZMod 2) : cT K T A ≤ cr K A :=
  ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact Z_le_cr K _ A)

lemma cT_zero (T : Finset S) : cT K T 0 = 1 := ENNReal.div_self (Z_pos inc K _) (Z_ne_top inc K _ 0)

/-- **Given the cluster**, the sources are carried by independent currents on the rest of the graph. -/
theorem cluster_split (V : S) {T : Finset S} {A B : S → ZMod 2} (hA : Good T A) (hB : Good T B) :
    LT K V T A B = LT K V T 0 0 * (cT K T A * cT K T B) := by
  have z0 := Z_pos inc K (touch T)
  have zt := Z_ne_top inc K (touch T) 0
  have mv1 : ∀ {A : S → ZMod 2}, Good T A → ∀ B, LT K V T A B = LT K V T 0 B * cT K T A := fun {A} hA B => by
    rw [cT, ← mul_div_assoc, ← LT_move K V hA B, mul_div_assoc, ENNReal.div_self z0 zt, mul_one]
  rw [mv1 hA B, LT_comm, mv1 hB 0]
  ring

lemma pr_fsum {α : Type*} (s : Finset α) (A C : S → ZMod 2) (Ψ : α → (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) :
    pr inc K A C (fun n n' => ∑ i ∈ s, Ψ i n n') = ∑ i ∈ s, pr inc K A C (Ψ i) := by
  unfold pr
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  exact tsum_congr fun p => by rw [mul_sum, mul_sum]

lemma pr_mulc (A C : S → ZMod 2) (c : ℝ≥0∞) (Ψ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) :
    pr inc K A C (fun n n' => c * Ψ n n') = c * pr inc K A C Ψ := by
  unfold pr
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun p => by ring

lemma pr_one (A C : S → ZMod 2) : pr inc K A C (fun _ _ => 1) = Z inc K ∅ 0 * Z inc K ∅ 0 * (cr K A * cr K C) := by
  have e : ∀ A, Z inc K ∅ A = Z inc K ∅ 0 * cr K A := fun A => by
    rw [cr, ← mul_div_assoc, mul_comm, mul_div_assoc, ENNReal.div_self (Z_pos inc K ∅) (Z_ne_top inc K ∅ 0), mul_one]
  have h : pr inc K A C (fun _ _ => 1) = Z inc K ∅ A * Z inc K ∅ C := by
    rw [← pr_off]; simp [off]
  rw [h, e A, e C]; ring

open Classical in
/-- **A connection needs one of the two currents to have its sources**, for the pair `{X,U}`, `{U,Y}`. -/
theorem conn_le (X Y U V : S) :
    pr inc K (dl X + dl U) (dl Y + dl U) (fun n n' => if con (pos univ (n + n')) V U then 1 else 0)
      ≤ cr K (dl Y + dl U) * pr inc K (dl X + dl U) 0 (fun n n' => if con (pos univ (n + n')) V U then 1 else 0)
      + cr K (dl X + dl U) * pr inc K 0 (dl Y + dl U) (fun n n' => if con (pos univ (n + n')) V U then 1 else 0) := by
  set A : S → ZMod 2 := dl X + dl U
  set B : S → ZMod 2 := dl Y + dl U
  set z := Z inc K ∅ 0 * Z inc K ∅ 0
  have ct : ∀ A, cr K A ≠ ∞ := fun A => ENNReal.div_ne_top (Z_ne_top inc K ∅ A) (Z_pos inc K ∅)
  have zt : z ≠ ∞ := ENNReal.mul_ne_top (Z_ne_top inc K ∅ 0) (Z_ne_top inc K ∅ 0)
  let 𝒯 : Finset (Finset S) := {T | U ∉ T}
  let C := fun A B => pr inc K A B (fun n n' => if con (pos univ (n + n')) V U then 1 else 0)
  let N := fun A B => ∑ T ∈ 𝒯, LT K V T A B
  -- connected or not
  have tot : ∀ A B, C A B + N A B = z * (cr K A * cr K B) := fun A B => by
    rw [← pr_one]
    have e : N A B = pr inc K A B fun n n' => if con (pos univ (n + n')) V U then 0 else 1 := by
      simp only [N, LT]
      rw [← pr_fsum]
      congr 1; ext n n'
      rw [sum_ite_eq]
      by_cases h : con (pos univ (n + n')) V U
      · rw [ite_eq_left h, ite_eq_right]; simp [𝒯, mem_cl, h]
      · rw [ite_eq_right h, ite_eq_left]; simp [𝒯, mem_cl, h]
    rw [e]
    simp only [C, pr]
    rw [← tsum_add]
    refine tsum_congr fun p => ?_
    rw [← mul_add, ← mul_add]
    split_ifs <;> simp
  have gA : ∀ T ∈ 𝒯, Good T A := fun T hT => good_pair (mem_filter.1 hT).2 X
  have gB : ∀ T ∈ 𝒯, Good T B := fun T hT => good_pair (mem_filter.1 hT).2 Y
  have nAB : N A B = ∑ T ∈ 𝒯, LT K V T 0 0 * (cT K T A * cT K T B) :=
    sum_congr rfl fun T hT => cluster_split K V (gA T hT) (gB T hT)
  have nA : N A 0 = ∑ T ∈ 𝒯, LT K V T 0 0 * cT K T A := sum_congr rfl fun T hT => by
    rw [cluster_split K V (gA T hT) (good_zero T), cT_zero, mul_one]
  have nB : N 0 B = ∑ T ∈ 𝒯, LT K V T 0 0 * cT K T B := sum_congr rfl fun T hT => by
    rw [cluster_split K V (good_zero T) (gB T hT), cT_zero, one_mul]
  have n0 : N 0 0 ≤ z := by
    have := tot 0 0
    rw [cr_zero, mul_one, mul_one] at this
    exact le_add_self.trans_eq this
  have key : cr K B * N A 0 + cr K A * N 0 B ≤ z * (cr K A * cr K B) + N A B := by
    calc _ = ∑ T ∈ 𝒯, LT K V T 0 0 * (cr K B * cT K T A + cr K A * cT K T B) := by
          rw [nA, nB, mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun T _ => by ring
      _ ≤ ∑ T ∈ 𝒯, LT K V T 0 0 * (cr K A * cr K B + cT K T A * cT K T B) := by
          refine sum_le_sum fun T _ => mul_le_mul_right ?_ _
          obtain ⟨r, hr⟩ := exists_add_of_le (cT_le K T A)
          obtain ⟨s, hs⟩ := exists_add_of_le (cT_le K T B)
          rw [hr, hs]
          calc _ ≤ (cT K T B + s) * cT K T A + (cT K T A + r) * cT K T B + r * s := le_self_add
            _ = _ := by ring
      _ = N 0 0 * (cr K A * cr K B) + N A B := by
          rw [nAB, sum_mul, ← sum_add_distrib]
          exact sum_congr rfl fun T _ => by ring
      _ ≤ _ := add_le_add (mul_le_mul_left n0 _) le_rfl
  have fin : ∀ A B, N A B ≠ ∞ := fun A B =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top zt (ENNReal.mul_ne_top (ct A) (ct B))) (le_add_self.trans_eq (tot A B))
  have tA := tot A 0
  have tB := tot 0 B
  rw [cr_zero, mul_one] at tA
  rw [cr_zero, one_mul] at tB
  change C A B ≤ cr K B * C A 0 + cr K A * C 0 B
  have f1 : N A B + (cr K B * N A 0 + cr K A * N 0 B) ≠ ∞ := ENNReal.add_ne_top.2 ⟨fin A B, ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (ct B) (fin A 0), ENNReal.mul_ne_top (ct A) (fin 0 B)⟩⟩
  refine (ENNReal.add_le_add_iff_right f1).1 ?_
  calc _ = C A B + N A B + (cr K B * N A 0 + cr K A * N 0 B) := by ring
    _ ≤ z * (cr K A * cr K B) + (z * (cr K A * cr K B) + N A B) := add_le_add (tot A B).le key
    _ = cr K B * (z * cr K A) + cr K A * (z * cr K B) + N A B := by ring
    _ = _ := by rw [← tA, ← tB]; ring

open Classical in
/-- **Two connections** (inequality (A.11) of Aizenman and Duminil-Copin):
`⟨XY⟩ P^{XY,∅}[U ↔ X, V ↔ X] ≤ ⟨XU⟩⟨UV⟩⟨VY⟩ + ⟨XV⟩⟨VU⟩⟨UY⟩`. -/
theorem two_conn (X Y U V : S) :
    cr K (dl X + dl Y) * P2 K (dl X + dl Y) 0
        (fun n n' => if con (pos univ (n + n')) U X ∧ con (pos univ (n + n')) V X then 1 else 0)
      ≤ cr K (dl X + dl U) * cr K (dl U + dl V) * cr K (dl V + dl Y)
        + cr K (dl X + dl V) * cr K (dl V + dl U) * cr K (dl U + dl Y) := by
  have a := cr_P2 K (dl X + dl Y) 0
    (Ψ := fun n n' => if con (pos univ (n + n')) U X ∧ con (pos univ (n + n')) V X then 1 else 0)
    fun n n' => by split_ifs <;> simp
  rw [cr_zero, mul_one] at a
  rw [a]
  refine ENNReal.div_le_of_le_mul ?_
  -- move the source to `U`
  have e1 : (fun n n' : Sym2 S → ℕ => if con (pos univ (n + n')) U X ∧ con (pos univ (n + n')) V X then (1:ℝ≥0∞) else 0)
      = fun n n' => (fun m => if con (pos univ m) V U then (1:ℝ≥0∞) else 0) (n + n')
        * if con (pos univ (n + n')) U X then 1 else 0 := by
    ext n n'
    by_cases h : con (pos univ (n + n')) U X
    · have : con (pos univ (n + n')) V X ↔ con (pos univ (n + n')) V U :=
        ⟨fun k => k.trans (con_symm h), fun k => k.trans h⟩
      simp [h, this]
    · simp [h]
  rw [e1, switch_con K X Y U fun m => if con (pos univ m) V U then (1:ℝ≥0∞) else 0, add_comm (dl U) (dl Y)]
  refine (conn_le K X Y U V).trans (le_of_eq ?_)
  -- each connection alone, by switching
  have one : ∀ W, pr inc K (dl W + dl U) 0 (fun n n' => if con (pos univ (n + n')) V U then 1 else 0)
      = Z inc K ∅ 0 * Z inc K ∅ 0 * (cr K (dl U + dl V) * cr K (dl V + dl W)) := fun W => by
    have := switch_con K U W V fun _ => 1
    simp only [one_mul] at this
    rw [add_comm (dl W), this, pr_one]
  have two' : pr inc K 0 (dl Y + dl U) (fun n n' => if con (pos univ (n + n')) V U then 1 else 0)
      = Z inc K ∅ 0 * Z inc K ∅ 0 * (cr K (dl U + dl V) * cr K (dl V + dl Y)) := by
    rw [pr_comm, ← one Y]
    simp only [add_comm]
  rw [one X, two', add_comm (dl Y) (dl U), add_comm (dl V) (dl X), add_comm (dl V) (dl U)]
  ring

end DSTriviality.Current
