import DSTriviality.FourPoint

/-!
# Coarse switching

`csw`: if the cluster of `X` in `m = n + n'` meets the block of `u`, one unit on an edge between this block and a neighbouring block is
removed and the sources are switched (Lemma A.7 of Aizenman and Duminil-Copin).  The constant is `4 J Q²` instead of `2 J Q²`.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

section
variable {S : Type*} [Fintype S] [DecidableEq S] (K : Sym2 S → ℝ≥0)

open Classical in
/-- Switching for a connection between any two sites. -/
lemma swB (A C : S → ZMod 2) (P R : S) (h : (Sym2 S → ℕ) → ℝ≥0∞) :
    ep K A C (fun n n' => h (n + n') * if con (pos univ (n + n')) P R then 1 else 0)
      = ep K (A + (dl P + dl R)) (C + (dl P + dl R)) (fun n n' => h (n + n') * if con (pos univ (n + n')) P R then 1 else 0) := by
  have sw := switch_depleted inc K ∅ A C (dl P + dl R) h
  have o : ∀ n : Sym2 S → ℕ, off ∅ n = 1 := fun n => by simp [off]
  simp only [o, one_mul] at sw
  have eq : ∀ m : Sym2 S → ℕ, con (pos univ m) P R ↔ Cut inc ∅ ∅ (dl P + dl R) m := fun m =>
    ⟨fun c => con_cut (H := univ) (by simp) c, fun ⟨k, k1, k2, _, _⟩ => cut_con k1 k2⟩
  unfold ep
  simp only [eq, sw]

open Classical in
/-- One unit is removed from the first or from the second current. -/
lemma ep_rm (A : S → ZMod 2) (a a' : S) (g : (Sym2 S → ℕ) → ℝ≥0∞) :
    ep K A 0 (fun n n' => if (n + n') s(a, a') ≠ 0 then g (n + n') else 0)
      ≤ K s(a, a') * (ep K (A + (dl a + dl a')) 0 (fun n n' => g (n + n' + un s(a, a')))
        + ep K A (dl a + dl a') fun n n' => g (n + n' + un s(a, a'))) := by
  set e := s(a, a') with he
  have ie : inc e = dl a + dl a' := by rw [he, inc_mk]
  have h1 := rm_fst K e fun n n' => (if src inc n = A ∧ src inc n' = 0 then 1 else 0) * g (n + n')
  have h2 := rm_snd K e fun n n' => (if src inc n = A ∧ src inc n' = 0 then 1 else 0) * g (n + n')
  have key : pr inc K A 0 (fun n n' => if (n + n') e ≠ 0 then g (n + n') else 0)
      ≤ K e * pr inc K (A + (dl a + dl a')) 0 (fun n n' => g (n + n' + un e)) + K e * pr inc K A (dl a + dl a') (fun n n' => g (n + n' + un e)) := by
    refine le_trans ?_ ((add_le_add h1 h2).trans (le_of_eq ?_))
    · unfold pr
      rw [← tsum_add]
      refine tsum_le_tsum fun q => ?_
      by_cases k1 : q.1 e = 0
      · by_cases k2 : q.2 e = 0
        · simp [k1, k2]
        · refine le_trans ?_ (le_add_of_nonneg_left zero_le)
          rw [ite_eq_left k2]
          refine mul_le_mul_right (mul_le_mul_right ?_ _) _
          dsimp only; split_ifs <;> simp
      · refine le_trans ?_ (le_add_of_nonneg_right zero_le)
        rw [ite_eq_left k1]
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        dsimp only; split_ifs <;> simp
    · congr 2
      · unfold pr
        refine tsum_congr fun q => ?_
        have : src inc (q.1 + un e) = A ↔ src inc q.1 = A + (dl a + dl a') := by rw [src_single, ie, mv]
        simp only [this, add_right_comm q.1 (un e) q.2]
      · unfold pr
        refine tsum_congr fun q => ?_
        have : src inc (q.2 + un e) = 0 ↔ src inc q.2 = dl a + dl a' := by rw [src_single, ie, mv, zero_add]
        simp only [this, ← add_assoc q.1 q.2 (un e)]
  unfold ep
  refine (ENNReal.div_le_div_right key _).trans_eq ?_
  rw [mul_add, ENNReal.add_div, mul_div_assoc, mul_div_assoc]

end

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} (K : Sym2 (V × Fin b) → ℝ≥0) {Q : ℝ≥0} {nb : V → V → Prop} [DecidableRel nb]
  {J : ℝ≥0}

open Classical in
/-- **Coarse switching**, `eq. (csw)`. -/
theorem csw (hK : Near K Q nb J) (X Y : V × Fin b) {u : V} (hY : Y.1 ≠ u) (E : (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) :
    ep K (dl X + dl Y) 0 (fun n n' => (if ∃ j, con (pos univ (n + n')) X (u, j) then 1 else 0) * E (n + n'))
      ≤ ∑ i : Fin b, ∑ a' : V × Fin b, (if nb u a'.1 then 4 * (J : ℝ≥0∞) * Q ^ 2 else 0)
          * ep K (dl X + dl (u, i)) (dl a' + dl Y) fun n n' => E (n + n' + un s((u, i), a')) := by
  set B : Finset (V × Fin b) := bk b {u} with hB
  set g : V × Fin b → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞ := fun a' m => (if con (pos univ m \ touch B) a' Y then 1 else 0) * E m with hg
  have mB : ∀ z : V × Fin b, z ∈ B ↔ z.1 = u := fun z => by rw [hB, bk, mem_product, mem_singleton]; simp
  have YB : Y ∉ B := fun h => hY ((mB Y).1 h)
  -- the last exit from the block
  have pt : ∀ n n', src inc n = dl X + dl Y → src inc n' = 0 → (if ∃ j, con (pos univ (n + n')) X (u, j) then 1 else 0) * E (n + n')
      ≤ ∑ i : Fin b, ∑ a' : V × Fin b, if a'.1 ≠ u then (if (n + n') s((u, i), a') ≠ 0 then g a' (n + n') else 0) else 0 := fun n n' h1 _ => by
    split_ifs with k
    · obtain ⟨j, hj⟩ := k
      have c : con (pos univ (n + n')) (u, j) Y := (con_symm hj).trans (src_con h1)
      obtain ⟨a, ha, a', ha', e, d⟩ := last_exit (T := B) c ((mB _).2 rfl) YB
      have a1 : a = (u, a.2) := by
        have : a.1 = u := (mB a).1 ha
        rw [← this]
      have a2 : a'.1 ≠ u := fun q => ha' ((mB _).2 q)
      rw [a1] at e
      refine le_trans ?_ (single_le_sum (f := fun i => ∑ a' : V × Fin b, if a'.1 ≠ u then
        (if (n + n') s((u, i), a') ≠ 0 then g a' (n + n') else 0) else 0) (fun _ _ => zero_le) (mem_univ a.2))
      refine le_trans ?_ (single_le_sum (f := fun a' : V × Fin b => if a'.1 ≠ u then
        (if (n + n') s((u, a.2), a') ≠ 0 then g a' (n + n') else 0) else 0) (fun _ _ => zero_le) (mem_univ a'))
      rw [ite_eq_left a2, ite_eq_left (mem_filter.1 e).2]
      simp only [hg]
      rw [ite_eq_left d]
    · rw [zero_mul]; exact zero_le
  refine (ep_mono K pt).trans ?_
  rw [ep_sum]
  refine sum_le_sum fun i _ => ?_
  rw [ep_sum]
  refine sum_le_sum fun a' _ => ?_
  by_cases k : a'.1 = u
  · simp only [k, ne_eq, not_true_eq_false, ite_false]
    refine le_trans (le_of_eq ?_) zero_le
    have : (fun _ _ : Sym2 (V × Fin b) → ℕ => (0 : ℝ≥0∞)) = fun _ _ => 0 * 1 := by simp
    rw [this, ep_mulc, zero_mul]
  simp only [ne_eq, k, not_false_eq_true, ite_true]
  set a : V × Fin b := (u, i) with ha
  refine (ep_rm K (dl X + dl Y) a a' (g a')).trans ?_
  have aB : a ∈ B := (mB a).2 rfl
  have tch : ∀ m : Sym2 (V × Fin b) → ℕ, pos univ (m + un s(a, a')) \ touch B = pos univ m \ touch B := fun m => by
    ext f
    simp only [mem_sdiff, pos, mem_filter, mem_univ, true_and]
    refine and_congr_left fun hf => ?_
    have : f ≠ s(a, a') := fun q => hf (q ▸ mem_touch.2 ⟨a, aB, Sym2.mem_mk_left _ _⟩)
    simp [this]
  have ge : ∀ m, g a' (m + un s(a, a')) ≤ E (m + un s(a, a')) * if con (pos univ m) a' Y then 1 else 0 := fun m => by
    simp only [hg, tch]
    rw [mul_comm]
    refine mul_le_mul_right ?_ _
    by_cases q : con (pos univ m \ touch B) a' Y
    · rw [ite_eq_left q, ite_eq_left (con_mono sdiff_subset q)]
    · rw [ite_eq_right q]; exact zero_le
  have drop : ∀ A C (P R : V × Fin b), ep K A C (fun n n' => E (n + n' + un s(a, a')) * if con (pos univ (n + n')) P R then 1 else 0)
      ≤ ep K A C fun n n' => E (n + n' + un s(a, a')) := fun A C P R => ep_mono K fun n n' _ _ => by split_ifs <;> simp
  have e1 : ep K (dl X + dl Y + (dl a + dl a')) 0 (fun n n' => g a' (n + n' + un s(a, a')))
      ≤ ep K (dl X + dl a) (dl a' + dl Y) fun n n' => E (n + n' + un s(a, a')) := by
    refine (ep_mono K fun n n' _ _ => ge (n + n')).trans ?_
    rw [swB K _ _ a' Y fun m => E (m + un s(a, a'))]
    have s1 : (dl X + dl Y + (dl a + dl a') + (dl a' + dl Y) : V × Fin b → ZMod 2) = dl X + dl a := by
      calc _ = dl X + dl a + (dl Y + dl Y) + (dl a' + dl a') := by abel
        _ = _ := by rw [two, two, add_zero, add_zero]
    rw [s1, zero_add]
    exact drop _ _ _ _
  have e2 : ep K (dl X + dl Y) (dl a + dl a') (fun n n' => g a' (n + n' + un s(a, a')))
      ≤ ep K (dl X + dl a) (dl a' + dl Y) fun n n' => E (n + n' + un s(a, a')) := by
    refine (ep_mono K (Ψ' := fun n n' => E (n + n' + un s(a, a')) * if con (pos univ (n + n')) a Y then 1 else 0) fun n n' _ h2 =>
      (ge (n + n')).trans (mul_le_mul_right ?_ _)).trans ?_
    · by_cases q : con (pos univ (n + n')) a' Y
      · have : con (pos univ (n + n')) a a' := by rw [add_comm]; exact src_con h2
        have q' : con (pos univ (n + n')) a Y := this.trans q
        rw [ite_eq_left q, ite_eq_left q']
      · rw [ite_eq_right q]; exact zero_le
    rw [swB K _ _ a Y fun m => E (m + un s(a, a'))]
    have s1 : (dl X + dl Y + (dl a + dl Y) : V × Fin b → ZMod 2) = dl X + dl a := by
      calc _ = dl X + dl a + (dl Y + dl Y) := by abel
        _ = _ := by rw [two, add_zero]
    have s2 : (dl a + dl a' + (dl a + dl Y) : V × Fin b → ZMod 2) = dl a' + dl Y := by
      calc _ = dl a' + dl Y + (dl a + dl a) := by abel
        _ = _ := by rw [two, add_zero]
    rw [s1, s2]
    exact drop _ _ _ _
  have nr := hK u a'.1 i a'.2 (Ne.symm k)
  by_cases q : nb u a'.1
  · rw [ite_eq_left q]
    have : (K s(a, a') : ℝ≥0∞) ≤ 2 * J * Q ^ 2 := by exact_mod_cast nr.1 q
    refine (mul_le_mul' this (add_le_add e1 e2)).trans_eq (by ring)
  · have : K s(a, a') = 0 := nr.2 q
    rw [this]; simp

end DSTriviality.Current
