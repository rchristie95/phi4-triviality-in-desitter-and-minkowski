import Mathlib
/-!
# The other modes, part C57: polarisation
`∑_A (-1)^|A| (∑_A x)^k = (-1)^k k! ∏ x` and its derivative.
-/
open Finset
namespace Rg
/-- `∑_{A} (-1)^|A| ∏ of a function of the restriction` : a sum over functions `Fin k → ι` survives only for surjections. -/
theorem smc_pol {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) : ∑ A ∈ (univ : Finset ι).powerset, (-1 : ℝ) ^ #A * (∑ i ∈ A, x i) ^ Fintype.card ι = (-1) ^ Fintype.card ι * (Fintype.card ι).factorial * ∏ i, x i := by
  set k := Fintype.card ι with hk
  have e1 : ∀ A : Finset ι, (∑ i ∈ A, x i) ^ k = ∑ p : Fin k → ι, (if ∀ j, p j ∈ A then 1 else 0) * ∏ j, x (p j) := fun A => by
    have h : (∑ i ∈ A, x i) ^ k = ∏ _j : Fin k, ∑ i, (if i ∈ A then x i else 0) := by
      rw [prod_const, card_univ, Fintype.card_fin, sum_ite_mem, univ_inter]
    rw [h, Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rw [one_mul]; exact prod_congr rfl fun j _ => by rw [ite_eq_left (h j)]
    · push Not at h; obtain ⟨j, hj⟩ := h
      rw [zero_mul]; exact prod_eq_zero (mem_univ j) (by rw [ite_eq_right hj])
  have e2 : ∀ p : Fin k → ι, ∑ A ∈ (univ : Finset ι).powerset, (-1 : ℝ) ^ #A * (if ∀ j, p j ∈ A then 1 else 0) = if Function.Surjective p then (-1) ^ k else 0 := fun p => by
    set I := univ.image p with hI
    have c : ∀ A : Finset ι, (∀ j, p j ∈ A) ↔ I ⊆ A := fun A => by
      constructor
      · intro h i hi; obtain ⟨j, _, rfl⟩ := mem_image.1 hi; exact h j
      · intro h j; exact h (mem_image_of_mem p (mem_univ j))
    split_ifs with h
    · have Iu : I = univ := by ext i; simp [hI]; obtain ⟨j, hj⟩ := h i; exact ⟨j, hj⟩
      rw [sum_eq_single univ]
      · simp [hk]
      · intro A _ hA; rw [ite_eq_right, mul_zero]; intro h'; exact hA (univ_subset_iff.1 (Iu ▸ (c A).1 h'))
      · intro h'; exact absurd (mem_powerset.2 (subset_univ _)) h'
    · obtain ⟨i, hi⟩ : ∃ i, i ∉ I := by
        by_contra h'; push Not at h'; exact h fun i => by obtain ⟨j, _, hj⟩ := mem_image.1 (h' i); exact ⟨j, hj⟩
      refine sum_involution (fun A _ => if i ∈ A then A.erase i else insert i A) ?_ ?_ ?_ ?_
      · intro A _
        have q : (∀ j, p j ∈ (if i ∈ A then A.erase i else insert i A)) ↔ ∀ j, p j ∈ A := by
          rw [c, c]
          split_ifs with hA
          · exact ⟨fun h => h.trans (erase_subset _ _), fun h z hz => mem_erase.2 ⟨fun e => hi (e ▸ hz), h hz⟩⟩
          · exact ⟨fun h z hz => (mem_insert.1 (h hz)).resolve_left fun e => hi (e ▸ hz), fun h => h.trans (subset_insert _ _)⟩
        simp only [q]
        split_ifs with h1 hA
        · have := card_erase_add_one hA
          rw [← this, pow_succ]; ring
        · rw [card_insert_of_notMem hA, pow_succ]; ring
        · simp
        · simp
      · intro A _ _ h'
        split_ifs at h' with hA
        · exact (erase_ne_self.2 hA) h'
        · exact (insert_ne_self.2 hA) h'
      · intro A _; exact mem_powerset.2 (subset_univ _)
      · intro A _
        by_cases hA : i ∈ A
        · simp [hA, insert_erase]
        · simp [hA, erase_insert]
  simp only [e1, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, e2]
  have e3 : ∀ p : Fin k → ι, (if Function.Surjective p then ((-1 : ℝ) ^ k) else 0) * ∏ j, x (p j) = if Function.Bijective p then (-1) ^ k * ∏ i, x i else 0 := fun p => by
    have q : Function.Surjective p ↔ Function.Bijective p := by
      rw [Fintype.bijective_iff_surjective_and_card]; simp [hk]
    by_cases h : Function.Bijective p
    · rw [ite_eq_left (q.2 h), ite_eq_left h]; congr 1; exact Function.Bijective.prod_comp h x
    · rw [ite_eq_right fun h' => h (q.1 h'), ite_eq_right h, zero_mul]
  simp only [e3]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have cb : #(univ.filter fun p : Fin k → ι => Function.Bijective p) = k.factorial := by
    have h1 : #(univ.filter fun p : Fin k → ι => Function.Bijective p) = Fintype.card (Fin k ≃ ι) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr ⟨fun f => Equiv.ofBijective f.1 f.2, fun e => ⟨e, e.bijective⟩, fun f => rfl, fun e => by ext; rfl⟩
    rw [h1, Fintype.card_equiv (Fintype.equivFinOfCardEq hk.symm).symm, Fintype.card_fin]
  rw [cb]; ring

/-- The derivative in direction `c`. -/
theorem smc_pol' {ι : Type*} [Fintype ι] [DecidableEq ι] (x c : ι → ℝ) : ∑ A ∈ (univ : Finset ι).powerset, (-1 : ℝ) ^ #A * (Fintype.card ι * (∑ i ∈ A, x i) ^ (Fintype.card ι - 1) * ∑ i ∈ A, c i) =
    (-1) ^ Fintype.card ι * (Fintype.card ι).factorial * ∑ j, c j * ∏ i ∈ univ.erase j, x i := by
  set k := Fintype.card ι
  have h := fun s : ℝ => smc_pol fun i => x i + s * c i
  have d1 : HasDerivAt (fun s : ℝ => ∑ A ∈ (univ : Finset ι).powerset, (-1 : ℝ) ^ #A * (∑ i ∈ A, (x i + s * c i)) ^ k) (∑ A ∈ (univ : Finset ι).powerset, (-1 : ℝ) ^ #A * (k * (∑ i ∈ A, (x i + 0 * c i)) ^ (k - 1) * ∑ i ∈ A, c i)) 0 := by
    refine HasDerivAt.fun_sum fun A _ => HasDerivAt.const_mul _ (HasDerivAt.fun_pow (HasDerivAt.fun_sum fun i _ => ?_) k)
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c i)).const_add (x i)
  have d2 : HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ k * k.factorial * ∏ i, (x i + s * c i)) ((-1) ^ k * k.factorial * ∑ j, (∏ i ∈ univ.erase j, (x i + 0 * c i)) • c j) 0 := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_finsetProd fun i _ => ?_)
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c i)).const_add (x i)
  have e : (fun s : ℝ => ∑ A ∈ (univ : Finset ι).powerset, (-1 : ℝ) ^ #A * (∑ i ∈ A, (x i + s * c i)) ^ k) = fun s => (-1 : ℝ) ^ k * k.factorial * ∏ i, (x i + s * c i) := funext h
  rw [e] at d1
  have := d1.unique d2
  simp only [zero_mul, add_zero, smul_eq_mul] at this
  rw [this]; congr 1; exact sum_congr rfl fun j _ => mul_comm _ _
end Rg
