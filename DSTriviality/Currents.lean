import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-!
# Random currents on a finite graph, and switching with a surgery

A current is a function `n : Ed → ℕ` on a finite set of edges, with weight `∏ K_e^{n_e}/n_e!`.  Its sources form the vector
`src n = ∑ n_e inc(e)` over `ℤ/2`, so that the symmetric difference of source sets is a sum.

* `switch`: the switching lemma for a pair of currents.  A subcurrent `k` of the sum moves the sources; it vanishes on the
  edges `P₁` and is everything on the edges `P₂`.  Functions of `n` on `P₁` stay with the first current, functions of `n` on
  `P₂` go to the second one.  With `P₁` the edges missing in a depleted graph this is also the switching lemma for two
  different graphs.
* `depleted_le`: correlations on a depleted graph are smaller.
* `ising_eq`: `⟨σ_A⟩ = Z(A)/Z(∅)` for the Ising model.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

variable {S Ed : Type*} [Fintype S] [DecidableEq S] [Fintype Ed] [DecidableEq Ed]

/-! ## Sources -/

/-- The sources of a current. -/
def src (inc : Ed → S → ZMod 2) (n : Ed → ℕ) : S → ZMod 2 := ∑ e, n e • inc e

lemma two (a : S → ZMod 2) : a + a = 0 := by ext x; exact CharTwo.add_self_eq_zero _

lemma mv {a b c : S → ZMod 2} : a + b = c ↔ a = c + b :=
  ⟨fun h => by rw [← h, add_assoc, two, add_zero], fun h => by rw [h, add_assoc, two, add_zero]⟩

lemma smul_par (a : S → ZMod 2) {i j : ℕ} (h : i % 2 = j % 2) : i • a = j • a := by
  have : ∀ i : ℕ, i • a = (i % 2) • a := fun i => by
    conv_lhs => rw [← Nat.div_add_mod i 2, add_smul, mul_comm, mul_smul, two_smul, two, smul_zero, zero_add]
  rw [this i, this j, h]

variable (inc : Ed → S → ZMod 2)

lemma src_add (n k : Ed → ℕ) : src inc (n + k) = src inc n + src inc k := by
  simp only [src, Pi.add_apply, add_smul, sum_add_distrib]

lemma src_par {n k : Ed → ℕ} (h : ∀ e, n e % 2 = k e % 2) : src inc n = src inc k :=
  sum_congr rfl fun e _ => smul_par _ (h e)

/-! ## Weights and pairs of currents -/

variable (K : Ed → ℝ≥0)

/-- The weight of a current. -/
noncomputable def w (n : Ed → ℕ) : ℝ≥0∞ := ((∏ e, K e ^ n e / (n e).factorial : ℝ≥0) : ℝ≥0∞)

lemma w_mul (n k : Ed → ℕ) : w K n * w K k = w K (n + k) * ((∏ e, ((n + k) e).choose (n e) : ℕ) : ℝ≥0∞) := by
  unfold w
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_mul, Nat.cast_prod, ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun e _ => ?_
  have h := Nat.add_choose_mul_factorial_mul_factorial (n e) (k e)
  have h' : (((n e + k e).choose (n e) : ℝ≥0)) * (n e).factorial * (k e).factorial = (n e + k e).factorial := by
    rw [Nat.choose_symm_add]; exact_mod_cast h
  have a : ((n e).factorial : ℝ≥0) ≠ 0 := by positivity
  have b : ((k e).factorial : ℝ≥0) ≠ 0 := by positivity
  have c : ((n e + k e).factorial : ℝ≥0) ≠ 0 := by positivity
  rw [Pi.add_apply, pow_add, div_mul_div_comm, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero a b) c, ← h']
  ring

/-- Subgraphs of the multigraph `m`. -/
abbrev Sub (m : Ed → ℕ) := ∀ e, Finset (Fin (m e))

/-- The number of edges of a subgraph. -/
def cnt {m : Ed → ℕ} (T : Sub m) (e : Ed) : ℕ := #(T e)

lemma cnt_le {m : Ed → ℕ} (T : Sub m) (e : Ed) : cnt T e ≤ m e := (card_le_univ _).trans_eq (Fintype.card_fin _)

lemma card_sub (m n : Ed → ℕ) : #{T : Sub m | cnt T = n} = ∏ e, (m e).choose (n e) := by
  have : ({T : Sub m | cnt T = n} : Finset (Sub m)) = Fintype.piFinset fun e => powersetCard (n e) univ := by
    ext T
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_powersetCard, subset_univ]
    exact funext_iff
  rw [this, Fintype.card_piFinset]
  exact prod_congr rfl fun e _ => by rw [card_powersetCard, card_univ, Fintype.card_fin]

/-- Pairs of currents with a given sum are subgraphs of the sum. -/
lemma pairs (m : Ed → ℕ) (Ψ : (Ed → ℕ) → (Ed → ℕ) → ℝ≥0∞) :
    ∑' p : (Ed → ℕ) × (Ed → ℕ), (if p.1 + p.2 = m then w K p.1 * w K p.2 * Ψ p.1 p.2 else 0)
      = w K m * ∑ T : Sub m, Ψ (cnt T) (m - cnt T) := by
  have h : ∀ T : Sub m, Ψ (cnt T) (m - cnt T)
      = ∑' p : (Ed → ℕ) × (Ed → ℕ), if p = (cnt T, m - cnt T) then Ψ p.1 p.2 else 0 := fun T => by
    rw [tsum_ite_eq (cnt T, m - cnt T) fun p : (Ed → ℕ) × (Ed → ℕ) => Ψ p.1 p.2]
  rw [sum_congr rfl fun T _ => h T, ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  by_cases hp : p.1 + p.2 = m
  · have e : ∀ T : Sub m, p = (cnt T, m - cnt T) ↔ cnt T = p.1 := fun T => by
      constructor
      · intro h; rw [h]
      · intro h
        refine Prod.ext h.symm ?_
        rw [h, ← hp]
        ext e; simp
    rw [ite_eq_left hp]
    simp only [e]
    rw [← sum_filter, sum_const, card_sub, nsmul_eq_mul, w_mul, hp, mul_assoc]
  · rw [ite_eq_right hp, sum_eq_zero fun T _ => ?_, mul_zero]
    refine ite_eq_right fun h => hp ?_
    rw [h]
    ext e
    exact Nat.add_sub_cancel' (cnt_le T e)

/-! ## The switching lemma -/

/-- There is a subcurrent `k` of `m` with sources `B` that vanishes on `P₁` and is all of `m` on `P₂`. -/
def Cut (P₁ P₂ : Finset Ed) (B : S → ZMod 2) (m : Ed → ℕ) : Prop :=
  ∃ k : Ed → ℕ, (∀ e, k e ≤ m e) ∧ src inc k = B ∧ (∀ e ∈ P₁, k e = 0) ∧ ∀ e ∈ P₂, k e = m e

/-- `φ` depends only on the current on the edges `P`. -/
def On (P : Finset Ed) (φ : (Ed → ℕ) → ℝ≥0∞) : Prop := ∀ n k : Ed → ℕ, (∀ e ∈ P, n e = k e) → φ n = φ k

/-- Sum over pairs of currents with sources `A` and `C`. -/
noncomputable def pr (A C : S → ZMod 2) (Ψ : (Ed → ℕ) → (Ed → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' p : (Ed → ℕ) × (Ed → ℕ), w K p.1 * w K p.2 * ((if src inc p.1 = A ∧ src inc p.2 = C then 1 else 0) * Ψ p.1 p.2)

lemma pr_sum (A C : S → ZMod 2) (Ψ : (Ed → ℕ) → (Ed → ℕ) → ℝ≥0∞) :
    pr inc K A C Ψ = ∑' m : Ed → ℕ, w K m * ∑ T : Sub m,
      ((if src inc (cnt T) = A ∧ src inc (m - cnt T) = C then 1 else 0) * Ψ (cnt T) (m - cnt T)) := by
  have h : ∀ m : Ed → ℕ, _ = _ := fun m =>
    pairs K m fun a b => (if src inc a = A ∧ src inc b = C then 1 else 0) * Ψ a b
  rw [← tsum_congr h, tsum_comm]
  refine tsum_congr fun p => ?_
  rw [tsum_eq_single (p.1 + p.2) fun m hm => ite_eq_right (Ne.symm hm), ite_eq_left rfl]

lemma card_symmDiff_par {α : Type*} [DecidableEq α] (s t : Finset α) : #(symmDiff s t) % 2 = (#s + #t) % 2 := by
  have h1 := card_sdiff_add_card_inter s t
  have h2 := card_sdiff_add_card_inter t s
  have h3 : #(symmDiff s t) = #(s \ t) + #(t \ s) := card_union_of_disjoint disjoint_sdiff_sdiff
  rw [inter_comm t s] at h2
  omega

/-- **Switching with a surgery.** -/
theorem switch (P₁ P₂ : Finset Ed) (A C B : S → ZMod 2) {f g : (Ed → ℕ) → ℝ≥0∞} (hf : On P₁ f) (hg : On P₂ g)
    (h : (Ed → ℕ) → ℝ≥0∞) [DecidablePred (Cut inc P₁ P₂ B)] :
    pr inc K A C (fun n n' => f n * g n * h (n + n') * if Cut inc P₁ P₂ B (n + n') then 1 else 0)
      = pr inc K (A + B) (C + B) (fun n n' => f n * g n' * h (n + n') * if Cut inc P₁ P₂ B (n + n') then 1 else 0) := by
  rw [pr_sum, pr_sum]
  refine tsum_congr fun m => ?_
  congr 1
  have am : ∀ T : Sub m, cnt T + (m - cnt T) = m := fun T => by ext e; exact Nat.add_sub_cancel' (cnt_le T e)
  simp only [am]
  by_cases hm : Cut inc P₁ P₂ B m
  · obtain ⟨k, k1, k2, k3, k4⟩ := id hm
    -- a subgraph with the edge numbers `k`
    have : ∀ e, ∃ U : Finset (Fin (m e)), #U = k e := fun e => by
      obtain ⟨U, -, h⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (m e)))) (n := k e) (by simpa using k1 e)
      exact ⟨U, h⟩
    choose U hU using this
    let σ : Equiv.Perm (Sub m) := Function.Involutive.toPerm (fun T e => symmDiff (T e) (U e)) fun T => by
      ext1 e; exact symmDiff_symmDiff_cancel_right _ _
    rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun T _ => ?_
    have c : ∀ e, cnt (σ T) e % 2 = (cnt T e + k e) % 2 := fun e => by
      rw [← hU e]; exact card_symmDiff_par _ _
    have s1 : src inc (cnt (σ T)) = src inc (cnt T) + B := by
      rw [← k2, ← src_add]; exact src_par inc fun e => c e
    have s2 : src inc (m - cnt (σ T)) = src inc (m - cnt T) + B := by
      rw [← k2, ← src_add]
      refine src_par inc fun e => ?_
      have a1 := c e
      have a2 := cnt_le T e
      have a3 := cnt_le (σ T) e
      simp only [Pi.sub_apply, Pi.add_apply]
      omega
    have f1 : f (cnt (σ T)) = f (cnt T) := hf _ _ fun e he => by
      have : U e = ∅ := card_eq_zero.1 ((hU e).trans (k3 e he))
      change #(symmDiff (T e) (U e)) = #(T e)
      rw [this, ← bot_eq_empty, symmDiff_bot]
    have g1 : g (cnt (σ T)) = g (m - cnt T) := hg _ _ fun e he => by
      have : U e = univ := by
        rw [← card_eq_iff_eq_univ, hU e, k4 e he, Fintype.card_fin]
      change #(symmDiff (T e) (U e)) = m e - #(T e)
      rw [this, ← top_eq_univ, symmDiff_top, hnot_eq_compl, card_compl, Fintype.card_fin]
    rw [s1, s2, f1, g1]
    simp only [mv]
  · simp only [hm, ite_false, mul_zero]

/-! ## Partition functions, also on depleted graphs -/

/-- Sum over currents that vanish on `R` and have sources `A`. -/
noncomputable def Z (R : Finset Ed) (A : S → ZMod 2) : ℝ≥0∞ :=
  ∑' n : Ed → ℕ, if (∀ e ∈ R, n e = 0) ∧ src inc n = A then w K n else 0

/-- The indicator that a current vanishes on `R`. -/
noncomputable def off (R : Finset Ed) (n : Ed → ℕ) : ℝ≥0∞ := if ∀ e ∈ R, n e = 0 then 1 else 0

lemma off_on (R : Finset Ed) : On R (off R) := fun n k h => by
  have : (∀ e ∈ R, n e = 0) ↔ ∀ e ∈ R, k e = 0 := forall₂_congr fun e he => by rw [h e he]
  simp only [off, this]

lemma pr_off (R : Finset Ed) (A C : S → ZMod 2) : pr inc K A C (fun n _ => off R n) = Z inc K R A * Z inc K ∅ C := by
  unfold pr Z
  rw [tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n' => ?_
  unfold off
  by_cases h1 : ∀ e ∈ R, n e = 0 <;> by_cases h2 : src inc n = A <;> by_cases h3 : src inc n' = C <;> simp [h1, h2, h3]

lemma pr_mono (A C : S → ZMod 2) {Ψ Ψ' : (Ed → ℕ) → (Ed → ℕ) → ℝ≥0∞} (h : ∀ n n', Ψ n n' ≤ Ψ' n n') :
    pr inc K A C Ψ ≤ pr inc K A C Ψ' := by
  unfold pr; gcongr; exact h _ _

/-- The part of a pair sum on which `A` can be moved, for a first current that vanishes on `R`. -/
theorem switch_depleted (R : Finset Ed) (A C B : S → ZMod 2) (h : (Ed → ℕ) → ℝ≥0∞) [DecidablePred (Cut inc R ∅ B)] :
    pr inc K A C (fun n n' => off R n * h (n + n') * if Cut inc R ∅ B (n + n') then 1 else 0)
      = pr inc K (A + B) (C + B) (fun n n' => off R n * h (n + n') * if Cut inc R ∅ B (n + n') then 1 else 0) := by
  have := switch inc K R ∅ A C B (off_on R) (g := fun _ => 1) (fun _ _ _ => rfl) h
  simpa only [mul_one] using this

/-- **Griffiths' inequality for a depleted graph**, `⟨σ_A⟩_R ≤ ⟨σ_A⟩`, without division. -/
theorem depleted_le (R : Finset Ed) (A : S → ZMod 2) : Z inc K R A * Z inc K ∅ 0 ≤ Z inc K R 0 * Z inc K ∅ A := by
  classical
  rw [← pr_off, ← pr_off]
  have h := switch_depleted inc K R A 0 A fun _ => 1
  simp only [mul_one, two, zero_add] at h
  calc _ ≤ pr inc K A 0 (fun n n' => off R n * if Cut inc R ∅ A (n + n') then 1 else 0) := by
        unfold pr
        refine tsum_le_tsum fun p => mul_le_mul_right ?_ _
        by_cases hs : src inc p.1 = A ∧ src inc p.2 = 0
        · by_cases hr : ∀ e ∈ R, p.1 e = 0
          · have : Cut inc R ∅ A (p.1 + p.2) := ⟨p.1, fun e => Nat.le_add_right _ _, hs.1, hr, by simp⟩
            simp [this]
          · simp [off, hr]
        · simp [hs]
    _ = _ := h
    _ ≤ _ := pr_mono inc K _ _ fun n n' => by split_ifs <;> simp

/-! ## Splitting off one edge -/

/-- Sums over even and over odd numbers. -/
noncomputable def ev (a : ℝ≥0) : ℝ≥0∞ := ∑' k : ℕ, if Even k then ((a ^ k / k.factorial : ℝ≥0) : ℝ≥0∞) else 0
noncomputable def od (a : ℝ≥0) : ℝ≥0∞ := ∑' k : ℕ, if Even k then 0 else ((a ^ k / k.factorial : ℝ≥0) : ℝ≥0∞)

lemma od_le (a : ℝ≥0) : od a ≤ a * ev a := by
  unfold od ev
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [Even.zero, ite_true, zero_add]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  by_cases h : Even k
  · have h' : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using h
    rw [ite_eq_right h', ite_eq_left h, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← mul_div_assoc, ← pow_succ']
    gcongr
    exact k.le_succ
  · have h' : Even (k + 1) := by simpa [Nat.even_add_one] using h
    rw [ite_eq_left h']; exact zero_le

lemma w_split (f : Ed) (k : ℕ) {n : Ed → ℕ} (hn : n f = 0) :
    w K (Function.update n f k) = ((K f ^ k / k.factorial : ℝ≥0) : ℝ≥0∞) * w K n := by
  unfold w
  rw [← ENNReal.coe_mul]
  congr 1
  rw [← mul_prod_erase univ _ (mem_univ f), ← mul_prod_erase univ (fun e => K e ^ n e / (n e).factorial) (mem_univ f)]
  rw [Function.update_self, hn]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  congr 1
  exact prod_congr rfl fun e he => by rw [Function.update_of_ne (ne_of_mem_erase he)]

/-- Sum over the number on one edge first. -/
lemma tsum_split (f : Ed) (Φ : (Ed → ℕ) → ℝ≥0∞) :
    ∑' n, Φ n = ∑' k : ℕ, ∑' n : Ed → ℕ, if n f = 0 then Φ (Function.update n f k) else 0 := by
  have h : ∀ n : Ed → ℕ, Φ n
      = ∑' k : ℕ, ∑' n' : Ed → ℕ, if n' f = 0 ∧ Function.update n' f k = n then Φ n else 0 := fun n => by
    rw [tsum_eq_single (n f), tsum_eq_single (Function.update n f 0), ite_eq_left]
    · simp
    · intro n' h
      refine ite_eq_right fun ⟨h1, h2⟩ => h ?_
      rw [← h2, Function.update_idem, ← h1, Function.update_eq_self]
    · intro k hk
      refine tsum_eq_zero_iff.2 fun n' => ite_eq_right fun ⟨_, h2⟩ => hk ?_
      rw [← h2, Function.update_self]
  rw [tsum_congr h, tsum_comm]
  refine tsum_congr fun k => ?_
  rw [tsum_comm]
  refine tsum_congr fun n' => ?_
  by_cases h1 : n' f = 0
  · simp only [h1, true_and, ite_true]
    exact tsum_eq_single (Function.update n' f k) (fun n hn => ite_eq_right (Ne.symm hn)) |>.trans (ite_eq_left rfl)
  · simp [h1]

lemma src_update (f : Ed) (k : ℕ) {n : Ed → ℕ} (hn : n f = 0) :
    src inc (Function.update n f k) = src inc n + if Even k then 0 else inc f := by
  have : Function.update n f k = n + Pi.single f k := by
    ext e
    by_cases h : e = f
    · subst h; simp [hn]
    · simp [h]
  rw [this, src_add]
  congr 1
  unfold src
  rw [sum_eq_single f (fun e _ h => by simp [h]) (by simp), Pi.single_eq_same]
  by_cases h : Even k
  · rw [ite_eq_left h, smul_par (inc f) (j := 0) (by rw [Nat.even_iff.1 h]), zero_smul]
  · rw [ite_eq_right h, smul_par (inc f) (j := 1) (by have := Nat.not_even_iff.1 h; omega), one_smul]

/-- **Exploring one edge**: sums of `φ` over currents that vanish on `R`, for an edge `f ∉ R`, where `φ` is `a` or `b` of the
rest, according to the parity on `f`. -/
lemma explore {R : Finset Ed} {f : Ed} (hf : f ∉ R) (A : S → ZMod 2) {φ a b : (Ed → ℕ) → ℝ≥0∞}
    (hφ : ∀ n k, n f = 0 → φ (Function.update n f k) = if Even k then a n else b n) :
    ∑' n, (if (∀ e ∈ R, n e = 0) ∧ src inc n = A then w K n * φ n else 0)
      = ev (K f) * ∑' n, (if (∀ e ∈ insert f R, n e = 0) ∧ src inc n = A then w K n * a n else 0)
      + od (K f) * ∑' n, (if (∀ e ∈ insert f R, n e = 0) ∧ src inc n = A + inc f then w K n * b n else 0) := by
  rw [tsum_split f, ev, od, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← tsum_add]
  refine tsum_congr fun k => ?_
  have r : ∀ n : Ed → ℕ, n f = 0 → ((∀ e ∈ R, Function.update n f k e = 0) ↔ ∀ e ∈ insert f R, n e = 0) :=
    fun n hn => by
      constructor
      · intro h e he
        rcases mem_insert.1 he with rfl | he
        · exact hn
        · have := h e he
          rwa [Function.update_of_ne (ne_of_mem_of_not_mem he hf)] at this
      · intro h e he
        rw [Function.update_of_ne (ne_of_mem_of_not_mem he hf)]
        exact h e (mem_insert_of_mem he)
  have r' : ∀ n : Ed → ℕ, (∀ e ∈ insert f R, n e = 0) → n f = 0 := fun n h => h f (mem_insert_self _ _)
  by_cases hk : Even k
  · simp only [hk, ite_true, zero_mul, add_zero]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    by_cases hn : n f = 0
    · rw [ite_eq_left hn, w_split K f k hn, hφ n k hn, src_update inc f k hn, ite_eq_left hk, ite_eq_left hk, add_zero]
      simp only [r n hn, mul_ite, mul_zero, mul_assoc]
    · rw [ite_eq_right hn, ite_eq_right fun h => hn (r' n h.1), mul_zero]
  · simp only [hk, ite_false, zero_mul, zero_add]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    by_cases hn : n f = 0
    · have s : src inc n + inc f = A ↔ src inc n = A + inc f :=
        ⟨fun h => by rw [← h, add_assoc, two, add_zero], fun h => by rw [h, add_assoc, two, add_zero]⟩
      rw [ite_eq_left hn, w_split K f k hn, hφ n k hn, src_update inc f k hn, ite_eq_right hk, ite_eq_right hk]
      simp only [r n hn, s, mul_ite, mul_zero, mul_assoc]
    · rw [ite_eq_right hn, ite_eq_right fun h => hn (r' n h.1), mul_zero]

lemma Z_rec {R : Finset Ed} {f : Ed} (hf : f ∉ R) (A : S → ZMod 2) :
    Z inc K R A = ev (K f) * Z inc K (insert f R) A + od (K f) * Z inc K (insert f R) (A + inc f) := by
  have := explore inc K hf A (φ := fun _ => 1) (a := fun _ => 1) (b := fun _ => 1) (fun _ _ _ => by simp)
  simp only [mul_one] at this
  unfold Z
  exact this

lemma Z_univ (A : S → ZMod 2) : Z inc K univ A = if A = 0 then 1 else 0 := by
  unfold Z
  rw [tsum_eq_single (0 : Ed → ℕ) fun n hn => ite_eq_right fun h => hn (funext fun e => h.1 e (mem_univ e))]
  simp [src, w, eq_comm]

/-! ## The Ising model -/

/-- The sign `(-1)^a`. -/
def sg (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have t : (1 + 1 : ZMod 2) = 0 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [sg, t]

/-- `σ_A = ∏_{x ∈ A} σ_x` for the spins `σ_x = (-1)^{s_x}`. -/
def chi (A s : S → ZMod 2) : ℝ := sg (∑ x, A x * s x)

lemma chi_add (A B s : S → ZMod 2) : chi (A + B) s = chi A s * chi B s := by
  unfold chi; rw [← sg_add, ← sum_add_distrib]; simp only [Pi.add_apply, add_mul]

lemma chi_sum (A : S → ZMod 2) : ∑ s, chi A s = if A = 0 then 2 ^ Fintype.card S else 0 := by
  by_cases h : A = 0
  · subst h; simp [chi, sg]
  · rw [ite_eq_right h]
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    have h1 : A x = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hx
    have e := Equiv.sum_comp (Equiv.addRight (Pi.single x 1 : S → ZMod 2)) (chi A)
    have : ∀ s, chi A (s + Pi.single x 1) = -chi A s := fun s => by
      unfold chi
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
      have q : ∑ y, A y * (Pi.single x 1 : S → ZMod 2) y = 1 := by
        rw [sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, mul_zero]) (by simp), Pi.single_eq_same, h1,
          mul_one]
      rw [sg_add, q]
      simp [sg]
    simp only [Equiv.coe_addRight, this, sum_neg_distrib] at e
    linarith

/-- `∑_σ σ_A exp(∑_{e ∉ R} K_e σ_e)`, `σ_e` the product of the spins at the ends of `e`. -/
noncomputable def isum (R : Finset Ed) (A : S → ZMod 2) : ℝ := ∑ s, chi A s * ∏ e ∈ Rᶜ, Real.exp (K e * chi (inc e) s)

lemma ev_eq (a : ℝ≥0) : ev a = ENNReal.ofReal (Real.cosh a) ∧ od a = ENNReal.ofReal (Real.sinh a) := by
  have co : ∀ k : ℕ, ((a ^ k / k.factorial : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((a:ℝ) ^ k / k.factorial) := fun k => by
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  have inj1 : Function.Injective fun k : ℕ => 2 * k := fun a b h => by simpa using h
  have inj2 : Function.Injective fun k : ℕ => 2 * k + 1 := fun a b h => by simpa using h
  constructor
  · rw [← (Real.hasSum_cosh a).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (Real.hasSum_cosh a).summable]
    unfold ev
    rw [← inj1.tsum_eq (fun k hk => by
      have : Even k := by by_contra h; simp [h] at hk
      obtain ⟨j, hj⟩ := this; exact ⟨j, by simp only; omega⟩)]
    exact tsum_congr fun k => by rw [ite_eq_left (even_two_mul k), co]
  · rw [← (Real.hasSum_sinh a).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (Real.hasSum_sinh a).summable]
    unfold od
    rw [← inj2.tsum_eq (fun k hk => by
      have : ¬ Even k := by intro h; simp [h] at hk
      obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 this; exact ⟨j, by simp only; omega⟩)]
    exact tsum_congr fun k => by rw [ite_eq_right (by simp), co]

lemma isum_rec {R : Finset Ed} {f : Ed} (hf : f ∉ R) (A : S → ZMod 2) :
    isum inc K R A = Real.cosh (K f) * isum inc K (insert f R) A + Real.sinh (K f) * isum inc K (insert f R) (A + inc f) := by
  unfold isum
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have : Rᶜ = insert f (insert f R)ᶜ := by
    ext e; by_cases h : e = f
    · subst h; simp [hf]
    · simp [h]
  rw [this, prod_insert (by simp), chi_add]
  have : Real.exp (K f * chi (inc f) s) = Real.cosh (K f) + chi (inc f) s * Real.sinh (K f) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    unfold chi sg
    split_ifs
    · rw [mul_one]; ring
    · rw [mul_neg_one]; ring
  rw [this]; ring

/-- **Random current representation**: `∑_σ σ_A e^{∑ K σσ} = 2^{|S|} Z(A)`, also on depleted graphs. -/
theorem ising_eq (R : Finset Ed) (A : S → ZMod 2) :
    0 ≤ isum inc K R A ∧ Z inc K R A = ENNReal.ofReal (isum inc K R A / 2 ^ Fintype.card S) := by
  induction h : Rᶜ.card generalizing R A with
  | zero =>
    have : R = univ := by rwa [card_eq_zero, compl_eq_empty_iff] at h
    subst this
    have e : isum inc K univ A = if A = 0 then 2 ^ Fintype.card S else 0 := by simp [isum, chi_sum]
    rw [e, Z_univ]
    split_ifs <;> simp
  | succ n ih =>
    obtain ⟨f, hf⟩ : (Rᶜ).Nonempty := card_pos.1 (by omega)
    rw [mem_compl] at hf
    have hn : (insert f R)ᶜ.card = n := by
      have h1 := card_compl_add_card (insert f R)
      have h2 := card_compl_add_card R
      rw [card_insert_of_notMem hf] at h1
      omega
    obtain ⟨a0, a1⟩ := ih (insert f R) A hn
    obtain ⟨b0, b1⟩ := ih (insert f R) (A + inc f) hn
    have c0 := (Real.cosh_pos (K f)).le
    have s0 : 0 ≤ Real.sinh (K f) := Real.sinh_nonneg_iff.2 (K f).2
    rw [isum_rec inc K hf, Z_rec inc K hf, a1, b1, (ev_eq _).1, (ev_eq _).2, ← ENNReal.ofReal_mul c0,
      ← ENNReal.ofReal_mul s0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ⟨by positivity, ?_⟩
    congr 1; ring

lemma Z_ne_top (R : Finset Ed) (A : S → ZMod 2) : Z inc K R A ≠ ∞ := by
  rw [(ising_eq inc K R A).2]; exact ENNReal.ofReal_ne_top

lemma Z_pos (R : Finset Ed) : Z inc K R 0 ≠ 0 := by
  refine (tsum_eq_zero_iff.not).2 ?_
  push Not
  exact ⟨0, by simp [src, w]⟩

end DSTriviality.Current
