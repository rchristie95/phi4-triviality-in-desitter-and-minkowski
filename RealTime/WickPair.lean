import RealTime.WickDefs

/-!
# Pairings: recursion, and the connected functions
-/

open Finset

namespace RealTime.Wick

variable {ι : Type*} [LinearOrder ι] {c : ι → ι → ℂ}

lemma pairVal_pair {i j : ι} (h : i < j) : pairVal c {i, j} = c i j := by
  unfold pairVal
  rw [sum_pair h.ne, sum_pair h.ne, sum_pair h.ne]
  simp [h, h.not_gt]

lemma pairSum_empty : pairSum c ∅ = 1 := by
  unfold pairSum
  have : ∀ π : Finpartition (∅ : Finset ι), π.parts = ∅ := fun π => by rw [Finpartition.parts_eq_empty_iff]; rfl
  have u : Unique (Finpartition (∅ : Finset ι)) := inferInstanceAs (Unique (Finpartition (⊥ : Finset ι)))
  have k : ∀ π : Finpartition (∅ : Finset ι), ∀ b ∈ π.parts, b.card = 2 := fun π b hb => by rw [this π] at hb; simp at hb
  rw [filter_true_of_mem fun π _ => k π, Fintype.sum_unique, this, prod_empty]

/-- There are no pairings of a set with an odd number of elements. -/
lemma pairSum_odd {s : Finset ι} (h : Odd s.card) : pairSum c s = 0 := by
  unfold pairSum
  rw [filter_false_of_mem, sum_empty]
  intro π _ hπ
  have := π.sum_card_parts
  rw [sum_congr rfl hπ, sum_const, smul_eq_mul] at this
  rw [← this] at h
  exact (Nat.not_odd_iff_even.2 (even_two.mul_left _)) h

/-- The pairings of `s` in which `m` and `j` are a pair. -/
lemma pair_fix {s : Finset ι} {m j : ι} (hm : m ∈ s) (hj : j ∈ s) (hmj : m < j) :
    ∑ π : Finpartition s with (∀ b ∈ π.parts, b.card = 2) ∧ {m, j} ∈ π.parts, ∏ b ∈ π.parts, pairVal c b = c m j * pairSum c ((s.erase m).erase j) := by
  have d : Disjoint ((s.erase m).erase j) {m, j} := by rw [disjoint_left]; simp only [mem_erase, mem_insert, mem_singleton]; tauto
  have u : (s.erase m).erase j ⊔ {m, j} = s := by
    ext x
    simp only [mem_union, mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro (h | rfl | rfl)
      · exact h.2.2
      · exact hm
      · exact hj
    · intro h; by_cases a : x = m <;> by_cases b : x = j <;> simp [a, b, h]
  have ne : ({m, j} : Finset ι) ≠ ⊥ := (insert_nonempty _ _).ne_empty
  have nm : ∀ π : Finpartition ((s.erase m).erase j), ({m, j} : Finset ι) ∉ π.parts := fun π h => ne (d.symm.eq_bot_of_le (π.le h))
  unfold pairSum
  rw [mul_sum]
  refine (sum_bij (fun π _ => π.extend ne d u) (fun π h => ?_) (fun π _ ρ _ h => ?_) (fun π h => ?_) fun π h => ?_).symm
  · rw [mem_filter] at h ⊢
    refine ⟨mem_univ _, fun b hb => ?_, by simp⟩
    rw [Finpartition.extend_parts, mem_insert] at hb
    rcases hb with rfl | hb
    · exact card_pair hmj.ne
    · exact h.2 b hb
  · have h := congrArg Finpartition.parts h
    simp only [Finpartition.extend_parts] at h
    refine Finpartition.ext ?_
    rw [← erase_insert (nm π), h, erase_insert (nm ρ)]
  · rw [mem_filter] at h
    have sp : (π.parts.erase {m, j}).sup id = (s.erase m).erase j := by
      have dj : Disjoint ((π.parts.erase {m, j}).sup id) ({m, j} : Finset ι) := by
        rw [Finset.disjoint_sup_left]
        intro b hb
        rw [mem_erase] at hb
        exact π.disjoint hb.2 h.2.2 hb.1
      have su : (π.parts.erase {m, j}).sup id ⊔ {m, j} = s := by
        conv_rhs => rw [← π.sup_parts, ← insert_erase h.2.2, sup_insert]
        rw [sup_comm]; rfl
      have r : ∀ {A B C : Finset ι}, Disjoint A C → Disjoint B C → A ∪ C = B ∪ C → A = B := fun {A B C} h1 h2 h => by
        rw [← h1.sdiff_eq_left, ← h2.sdiff_eq_left, ← union_sdiff_right, h, union_sdiff_right]
      exact r dj d (su.trans u.symm)
    refine ⟨π.ofSubset (erase_subset _ _) sp, ?_, ?_⟩
    · rw [mem_filter]
      exact ⟨mem_univ _, fun b hb => h.2.1 b (mem_of_mem_erase hb)⟩
    · refine Finpartition.ext ?_
      rw [Finpartition.extend_parts, Finpartition.ofSubset_parts, insert_erase h.2.2]
  · rw [Finpartition.extend_parts, prod_insert (nm π), pairVal_pair hmj]

/-- **The recursion for the sum over pairings**: the smallest element `m` is paired with one of the others. -/
theorem pairSum_rec {s : Finset ι} {m : ι} (hm : m ∈ s) (hs : ∀ j ∈ s, m ≤ j) : pairSum c s = ∑ j ∈ s.erase m, c m j * pairSum c ((s.erase m).erase j) := by
  have lt : ∀ j ∈ s.erase m, m < j := fun j hj => lt_of_le_of_ne (hs j (mem_of_mem_erase hj)) (ne_of_mem_erase hj).symm
  rw [← sum_congr rfl fun j hj => pair_fix (c := c) hm (mem_of_mem_erase hj) (lt j hj)]
  have d : ∀ π : Finpartition s, (∀ b ∈ π.parts, b.card = 2) → ∃ j ∈ s.erase m, {m, j} ∈ π.parts ∧ ∀ i ∈ s.erase m, {m, i} ∈ π.parts → i = j := fun π hπ => by
    have a := hπ _ (π.part_mem.2 hm)
    have mm := π.mem_part_self.2 hm
    obtain ⟨x, y, xy, e⟩ := card_eq_two.1 a
    have : ∃ j, j ≠ m ∧ π.part m = {m, j} := by
      rw [e, mem_insert, mem_singleton] at mm
      rcases mm with rfl | rfl
      · exact ⟨y, xy.symm, e⟩
      · exact ⟨x, xy, by rw [e, pair_comm]⟩
    obtain ⟨j, jm, e⟩ := this
    refine ⟨j, mem_erase.2 ⟨jm, π.part_subset m (by rw [e]; simp)⟩, e ▸ π.part_mem.2 hm, fun i hi h => ?_⟩
    have := π.part_eq_of_mem h (mem_insert_self _ _)
    rw [e] at this
    have k : i ∈ ({m, j} : Finset ι) := by rw [this]; simp
    rw [mem_insert, mem_singleton] at k
    exact k.resolve_left (ne_of_mem_erase hi)
  unfold pairSum
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  by_cases hπ : ∀ b ∈ π.parts, b.card = 2
  · rw [ite_eq_left hπ]
    obtain ⟨j, hj, h1, h2⟩ := d π hπ
    rw [sum_eq_single_of_mem j hj fun i hi ij => ite_eq_right fun h => ij (h2 i hi h.2), ite_eq_left ⟨hπ, h1⟩]
  · rw [ite_eq_right hπ]
    exact (sum_eq_zero fun i _ => ite_eq_right fun h => hπ h.1).symm

/-- A function of finite sets with this recursion is the sum over pairings. -/
theorem eq_pairSum {W : Finset ι → ℂ} (h0 : W ∅ = 1) (hr : ∀ s m, m ∈ s → (∀ j ∈ s, m ≤ j) → W s = ∑ j ∈ s.erase m, c m j * W ((s.erase m).erase j)) (s : Finset ι) : W s = pairSum c s := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [h0, pairSum_empty]
    · have hm := s.min'_mem hs
      rw [hr s _ hm fun j hj => s.min'_le j hj, pairSum_rec hm fun j hj => s.min'_le j hj]
      refine sum_congr rfl fun j hj => ?_
      rw [ih _ (lt_of_le_of_lt (card_erase_le) (card_erase_lt_of_mem hm)) _ rfl]

/-! ### Connected functions -/

/-- The connected functions of a sum over pairings: only those of two points are nonzero, and these are the functions of two points. -/
theorem connected_pairSum (T : Finset ι → ℂ) : Connected (pairSum c) T ↔ ∀ s, s.Nonempty → T s = if s.card = 2 then pairVal c s else 0 := by
  have ex : Connected (pairSum c) fun s => if s.card = 2 then pairVal c s else 0 := fun s => by
    unfold pairSum
    rw [sum_filter]
    refine sum_congr rfl fun π _ => ?_
    split_ifs with h
    · exact prod_congr rfl fun b hb => (ite_eq_left (h b hb)).symm
    · push Not at h
      obtain ⟨b, hb, hb2⟩ := h
      exact (prod_eq_zero hb (ite_eq_right hb2)).symm
  constructor
  · intro hT s hs
    induction hn : s.card using Nat.strong_induction_on generalizing s with
    | _ n ih =>
      subst hn
      have a := (hT s).symm.trans (ex s)
      let top : Finpartition s := Finpartition.indiscrete hs.ne_empty
      have tp : top.parts = {s} := rfl
      rw [← add_sum_erase _ _ (mem_univ top), ← add_sum_erase _ _ (mem_univ top), tp, prod_singleton, prod_singleton] at a
      refine add_right_cancel (a.trans (congrArg _ (sum_congr rfl fun π hπ => prod_congr rfl fun b hb => ?_)).symm)
      have bs : b ⊂ s := by
        refine (π.subset hb).ssubset_of_ne ?_
        rintro rfl
        refine ne_of_mem_erase hπ (Finpartition.ext ?_)
        rw [tp]
        refine eq_singleton_iff_unique_mem.2 ⟨hb, fun d hd => ?_⟩
        obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hd
        exact π.eq_of_mem_parts hd hb hx (π.subset hd hx)
      exact ih _ (card_lt_card bs) b (π.nonempty_of_mem_parts hb) rfl
  · intro hT s
    rw [ex s]
    exact sum_congr rfl fun π _ => prod_congr rfl fun b hb => (hT b (π.nonempty_of_mem_parts hb)).symm

end RealTime.Wick
