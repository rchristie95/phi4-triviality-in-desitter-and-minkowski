import DSTriviality.InterGeom

/-!
# Intersections: the probability of the four exceptional events of `lem:inter`

* `rest_le`: `lem:coarse` for a pair of currents off the whole backbone of the first one.
* `ret_le`: `lem:back` (a) for a backbone that leaves a set and later enters another.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

section
variable {S : Type*} [Fintype S] [DecidableEq S] (K : Sym2 S → ℝ≥0)

lemma P2_mono_w {A B : S → ZMod 2} {Ψ Ψ' : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞}
    (h : ∀ n n', src inc n = A → src inc n' = B → w K n ≠ 0 → w K n' ≠ 0 → Ψ n n' ≤ Ψ' n n') : P2 K A B Ψ ≤ P2 K A B Ψ' := by
  refine ENNReal.div_le_div_right (tsum_le_tsum fun q => ?_) _
  by_cases h1 : w K q.1 = 0
  · simp [h1]
  by_cases h2 : w K q.2 = 0
  · simp [h2]
  refine mul_le_mul_right ?_ _
  split_ifs with h3
  · rw [one_mul, one_mul]; exact h _ _ h3.1 h3.2 h1 h2
  · simp

end

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0)
  {nb : V → V → Prop} [DecidableRel nb] {J : ℝ≥0}

lemma g2_sum_le (wt : V → ℝ≥0) (x : V) :
    ∑ i : Fin b, ∑ Y : V × Fin b, g2 K Q (x, i) Y * wt Y.1 / hh K Q univ wt x ≤ 1 := by
  have h := hh_eq (K := K) (Q := Q) (wt := fun _ : Unit => wt) () x
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [h]; exact ENNReal.mul_inv_le_one _

/-- A bound for all pairs of source spins is a bound for the averaged law. -/
lemma Eav_le (wt : V → ℝ≥0) (x : V) {Ψ : Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞} {β : ℝ≥0∞}
    (h : ∀ i Y, P2 K (dl (x, i) + dl Y) 0 (Ψ i) ≤ β) : Eav K Q univ wt x Ψ ≤ β := by
  rw [Eav_eq]
  calc _ ≤ ∑ i : Fin b, ∑ Y : V × Fin b, g2 K Q (x, i) Y * wt Y.1 / hh K Q univ wt x * β :=
        sum_le_sum fun i _ => sum_le_sum fun Y _ => mul_le_mul_right (h i Y) _
    _ = (∑ i : Fin b, ∑ Y : V × Fin b, g2 K Q (x, i) Y * wt Y.1 / hh K Q univ wt x) * β := by simp only [sum_mul]
    _ ≤ 1 * β := mul_le_mul_left (g2_sum_le K Q wt x) _
    _ = β := one_mul β

open Classical in
/-- An event of the first current. -/
lemma Eav_fst (wt : V → ℝ≥0) (x : V) (ψ : Fin b → (Sym2 (V × Fin b) → ℕ) → Prop) :
    Eav K Q univ wt x (fun i n _ => if ψ i n then 1 else 0) ≤ Pav K Q univ wt x ψ := by
  unfold Eav Pav
  refine ENNReal.div_le_div_right (sum_le_sum fun y _ => mul_le_mul_right (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) _) _
  rw [mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (P2_fst K _ _ _) _) _

variable {K Q} {nxt : V × Fin b → Finset (Sym2 (V × Fin b)) → Option (V × Fin b)}

/-- The edges with a coupling that are not in `R`. -/
noncomputable def rst (K : Sym2 (V × Fin b) → ℝ≥0) (R : Finset (Sym2 (V × Fin b))) : Finset (Sym2 (V × Fin b)) := {e | e ∉ R ∧ K e ≠ 0}

/-- `A` and `B` are connected by edges in `H`. -/
def conn (H : Finset (Sym2 (V × Fin b))) (A B : Finset V) (m : Sym2 (V × Fin b) → ℕ) : Prop :=
  ∃ x ∈ bk b A, ∃ y ∈ bk b B, con (pos H m) x y

open Classical in
/-- **Coarse connections off the backbone**: given the backbone, the first current is sourceless on the unexplored edges. -/
theorem rest_le (hr : Rule nxt) (hK : Near K Q nb J) {A B : Finset V} (hd : Disjoint A B) (hAB : ∀ x ∈ A, ∀ y ∈ B, ¬ nb x y)
    (X Y : V × Fin b) :
    P2 K (dl X + dl Y) 0 (fun n n' => if conn (rst K (fin nxt n (X, ∅)).2) A B (n + n') then 1 else 0) ≤ coB K Q nb J A B := by
  set β := coB K Q nb J A B with hβ
  set D := dl X + dl Y with hD
  -- the bound on the unexplored graph
  have co : ∀ R : Finset (Sym2 (V × Fin b)),
      pr inc K 0 0 (fun n n' => off R n * if conn (rst K R) A B (n + n') then 1 else 0) ≤ β * (Z inc K R 0 * Z inc K ∅ 0) := fun R => by
    have h := coarse_sites hK (A := A) (B := B) (H := rst K R) (R := R)
      (fun e he k => (mem_filter.1 k).2.1 he) (fun x hx y hy i j k => ?_) hd
    · rw [ENNReal.div_le_iff (mul_ne_zero (Z_pos inc K R) (Z_pos inc K ∅))
        (ENNReal.mul_ne_top (Z_ne_top inc K R 0) (Z_ne_top inc K ∅ 0))] at h
      convert h using 6
      · exact Iff.rfl
      · rfl
    · have hne : x ≠ y := fun k => disjoint_left.1 hd hx (k ▸ hy)
      exact hAB x hx y hy (near_nb hK (p := (x, i)) (q := (y, j)) hne (mem_filter.1 k).2.2)
  -- decomposition by the final state
  have dec : pr inc K D 0 (fun n n' => if conn (rst K (fin nxt n (X, ∅)).2) A B (n + n') then 1 else 0)
      = ∑ q : (V × Fin b) × Finset (Sym2 (V × Fin b)), ∑' n', (if src inc n' = 0 then w K n' else 0)
        * ZP K ∅ D (fun n => fin nxt n (X, ∅) = q ∧ conn (rst K q.2) A B (n + n')) := by
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    unfold pr
    rw [tsum_prod', tsum_comm]
    refine tsum_congr fun n' => ?_
    rw [← mul_sum]
    unfold ZP
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [sum_eq_single (fin nxt n (X, ∅)) (fun q _ hq => by simp [Ne.symm hq]) (by simp)]
    by_cases h1 : src inc n = D <;> by_cases h2 : src inc n' = 0 <;>
      by_cases h3 : conn (rst K (fin nxt n (X, ∅)).2) A B (n + n') <;> simp [h1, h2, h3, mul_comm]
  have one : ∀ q : (V × Fin b) × Finset (Sym2 (V × Fin b)), ∑' n', (if src inc n' = 0 then w K n' else 0)
        * ZP K ∅ D (fun n => fin nxt n (X, ∅) = q ∧ conn (rst K q.2) A B (n + n'))
      ≤ ZP K ∅ D (fun n => fin nxt n (X, ∅) = q) * (β * Z inc K ∅ 0) := fun q => by
    refine (ENNReal.mul_le_mul_iff_left (Z_pos inc K q.2) (Z_ne_top inc K q.2 0)).1 ?_
    rw [← ENNReal.tsum_mul_right]
    have e : ∀ n', (if src inc n' = 0 then w K n' else 0) * ZP K ∅ D (fun n => fin nxt n (X, ∅) = q ∧ conn (rst K q.2) A B (n + n'))
          * Z inc K q.2 0
        = ZP K ∅ D (fun n => fin nxt n (X, ∅) = q) * ((if src inc n' = 0 then w K n' else 0)
          * ZP K q.2 0 (fun n => conn (rst K q.2) A B (n + n'))) := fun n' => by
      rw [mul_assoc, back_rest hr K Y q (φ := fun n => conn (rst K q.2) A B (n + n')) (fun n k h => ?_) ∅ X]
      · ring
      · have : pos (rst K q.2) (n + n') = pos (rst K q.2) (k + n') := filter_congr fun e he => by
          rw [Pi.add_apply, Pi.add_apply, h e (mem_filter.1 he).2.1]
        unfold conn; rw [this]
    simp only [e]
    rw [ENNReal.tsum_mul_left]
    calc _ ≤ ZP K ∅ D (fun n => fin nxt n (X, ∅) = q) * (β * (Z inc K q.2 0 * Z inc K ∅ 0)) := by
          refine mul_le_mul_right (le_trans (le_of_eq ?_) (co q.2)) _
          unfold pr ZP off
          rw [tsum_prod', tsum_comm]
          refine tsum_congr fun n' => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun n => ?_
          by_cases h1 : ∀ e ∈ q.2, n e = 0 <;> by_cases h2 : src inc n = 0 <;> by_cases h3 : src inc n' = 0 <;>
            by_cases h4 : conn (rst K q.2) A B (n + n') <;> simp [h1, h2, h3, h4, mul_comm]
      _ = _ := by ring
  unfold P2
  refine ENNReal.div_le_of_le_mul ?_
  rw [dec]
  calc _ ≤ ∑ q : (V × Fin b) × Finset (Sym2 (V × Fin b)), ZP K ∅ D (fun n => fin nxt n (X, ∅) = q) * (β * Z inc K ∅ 0) :=
        sum_le_sum fun q _ => one q
    _ = (∑ q : (V × Fin b) × Finset (Sym2 (V × Fin b)), ZP K ∅ D (fun n => fin nxt n (X, ∅) = q)) * (β * Z inc K ∅ 0) := by
        rw [sum_mul]
    _ ≤ Z inc K ∅ D * (β * Z inc K ∅ 0) := mul_le_mul_left (ZP_part K univ ∅ D fun n => fin nxt n (X, ∅)) _
    _ = _ := by ring

/-! ## The backbone returns -/

variable (K Q nb J) in
/-- The bound of `lem:back` (a) for a backbone that leaves `A` and later enters `B`. -/
noncomputable def reB (A B : Finset V) (h : V → ℝ≥0∞) (x : V) : ℝ≥0∞ :=
  ∑ v ∈ A, ∑ v' ∈ Aᶜ, ∑ u ∈ Bᶜ, ∑ u' ∈ B,
    (if nb v v' ∧ nb u u' then 4 * (J : ℝ≥0∞) ^ 2 * GG K Q x v * GG K Q v' u * h u' else 0) / h x

theorem ret_le (hr : Rule nxt) (hK : Near K Q nb J) (D : Finset V) (wt : V → ℝ≥0) (A B : Finset V) (x : V) :
    Pav K Q D wt x (fun i n => Ret nxt (bk b A) (bk b B) (x, i) n) ≤ reB K Q nb J A B (hh K Q D wt) x := by
  have s2 : Pav K Q D wt x (fun i n => Ret nxt (bk b A) (bk b B) (x, i) n)
      ≤ Pav K Q D wt x (fun i n => ∃ q : (V × V) × (V × V), (q.1.1 ∈ A ∧ q.1.2 ∉ A ∧ q.2.1 ∉ B ∧ q.2.2 ∈ B) ∧
        ∃ k : (Fin b × Fin b) × (Fin b × Fin b), Hit nxt (q.1.1, k.1.1) (q.1.2, k.1.2)
          (Hit nxt (q.2.1, k.2.1) (q.2.2, k.2.2) fun _ _ => True) ((x, i), ∅) n) + 0 := by
    refine Pav_mono_add K Q D wt x fun i Y => ?_
    rw [zero_mul, add_zero]
    refine ZP_mono_w K _ _ fun n _ hn => ?_
    obtain ⟨⟨v, k⟩, hv, ⟨v', k'⟩, hv', ⟨u, l⟩, hu, ⟨u', l'⟩, hu', h⟩ := hn
    exact ⟨((v, v'), (u, u')), ⟨(mem_product.1 hv).1, fun h => hv' (mem_product.2 ⟨h, mem_univ _⟩),
      fun h => hu (mem_product.2 ⟨h, mem_univ _⟩), (mem_product.1 hu').1⟩, ((k, k'), (l, l')), h⟩
  rw [add_zero] at s2
  refine s2.trans ((Pav_union K Q D wt x _).trans ?_)
  simp only [Fintype.sum_prod_type]
  unfold reB
  rw [← sum_subset (subset_univ A) fun v _ hv => sum_eq_zero fun v' _ => sum_eq_zero fun u _ => sum_eq_zero fun u' _ =>
    Pav_false K Q D wt x fun i n h => hv h.1.1]
  refine sum_le_sum fun v hv => ?_
  rw [← sum_subset (subset_univ Aᶜ) fun v' _ hv' => sum_eq_zero fun u _ => sum_eq_zero fun u' _ =>
    Pav_false K Q D wt x fun i n h => hv' (mem_compl.2 h.1.2.1)]
  refine sum_le_sum fun v' hv' => ?_
  rw [← sum_subset (subset_univ Bᶜ) fun u _ hu => sum_eq_zero fun u' _ =>
    Pav_false K Q D wt x fun i n h => hu (mem_compl.2 h.1.2.2.1)]
  refine sum_le_sum fun u hu => ?_
  rw [← sum_subset (subset_univ B) fun u' _ hu' => Pav_false K Q D wt x fun i n h => hu' h.1.2.2.2]
  refine sum_le_sum fun u' hu' => ?_
  have hv' := mem_compl.1 hv'
  have hu := mem_compl.1 hu
  simp only [hv, hv', hu, hu', not_false_eq_true, and_self, true_and]
  exact back_sites_two hr hK x (fun k => hv' (k ▸ hv)) fun k => hu (k ▸ hu')

end DSTriviality.Current
