import DSTriviality.InterProb

/-!
# Intersections: `lem:inter` on a finite graph

Pairs of currents `n_i + n_{i'}`, `i ∈ ι`: the first current of each pair has a source in the block of `x_i` and an averaged far
source, the second has no sources.  The event `𝓘` says that in the annulus each pair has exactly one crossing cluster, and that some
site is met by all of these.  `inter_le` bounds its probability from below by the first two moments of `𝓜 = ∑_v ∏_i I_v^{(i)}`
and the bounds on the four exceptional events.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

/-! ## Pairs within one family -/

section
variable {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι] (K : Sym2 S → ℝ≥0)

lemma M_split (A : ι ⊕ ι → S → ZMod 2) (Φ : (ι ⊕ ι → Sym2 S → ℕ) → ℝ≥0∞) :
    M K A Φ = M2 K (fun i => A (Sum.inl i)) (fun i => A (Sum.inr i)) fun n n' => Φ (Sum.elim n n') := by
  classical
  unfold M M2
  rw [← (Equiv.sumArrowEquivProdArrow ι ι (Sym2 S → ℕ)).symm.tsum_eq]
  refine tsum_congr fun q => ?_
  have e : (Equiv.sumArrowEquivProdArrow ι ι (Sym2 S → ℕ)).symm q = Sum.elim q.1 q.2 := rfl
  rw [e, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall]

lemma PJ_fst {C : Type*} [Fintype C] [DecidableEq C] (A : C → S → ZMod 2) (E : (C → Sym2 S → ℕ) → ℝ≥0∞) :
    PJ K A 0 (fun n _ => E n) = P1 K A E := by
  have h := M2_mul K A 0 E fun _ => 1
  simp only [mul_one] at h
  unfold PJ P1
  rw [h, M_one]
  refine ENNReal.mul_div_mul_right _ _ ?_ ?_
  · exact prod_ne_zero_iff.2 fun c _ => Z_pos inc K ∅
  · exact ENNReal.prod_ne_top fun c _ => Z_ne_top inc K ∅ _

end

variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {b : ℕ}
  (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0) (wt : ι → V → ℝ≥0)

/-- **The pairs `(n_i, n_{i'})` are independent.** -/
theorem EJ_pair (x : ι → V) (Ψ : ι → Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) :
    EJ K Q wt (κ := ι) x (fun a n _ => ∏ i, Ψ i (a i) (n (Sum.inl i)) (n (Sum.inr i))) = ∏ i, Eav K Q univ (wt i) (x i) (Ψ i) := by
  have q : ∀ (a : ι → Fin b) (Y : ι → V × Fin b), PJ K (srcs ι (sp x a) Y) 0
      (fun n _ => ∏ i, Ψ i (a i) (n (Sum.inl i)) (n (Sum.inr i))) = ∏ i, P2 K (dl (x i, a i) + dl (Y i)) 0 (Ψ i (a i)) := fun a Y => by
    rw [PJ_fst K (srcs ι (sp x a) Y) fun n => ∏ i, Ψ i (a i) (n (Sum.inl i)) (n (Sum.inr i))]
    have h := PJ_prod K (fun i => srcs ι (sp x a) Y (Sum.inl i)) (fun i => srcs ι (sp x a) Y (Sum.inr i)) fun i => Ψ i (a i)
    unfold P1
    rw [M_split, Fintype.prod_sum_type]
    exact h
  unfold EJ
  simp only [q, ← prod_mul_distrib, Eav_eq]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_univ_sum, Fintype.piFinset_univ]

lemma EJ_mono_w (x : ι → V) {Ψ Ψ' : (ι → Fin b) → Fam V ι κ b → Fam V ι κ b → ℝ≥0∞}
    (h : ∀ a (Y : ι → V × Fin b) n n', (∀ i, wt i (Y i).1 ≠ 0) → (∀ c, src inc (n c) = srcs κ (sp x a) Y c) → (∀ c, w K (n c) ≠ 0) →
      Ψ a n n' ≤ Ψ' a n n') : EJ K Q wt x Ψ ≤ EJ K Q wt x Ψ' := by
  refine sum_le_sum fun a _ => sum_le_sum fun Y _ => ?_
  by_cases k : ∀ i, wt i (Y i).1 ≠ 0
  · exact mul_le_mul_right (PJ_mono_w K fun n n' h1 _ h3 _ => h a Y n n' k h1 h3) _
  · push Not at k
    obtain ⟨i, hi⟩ := k
    rw [prod_eq_zero (mem_univ i) (by simp [hi])]; simp

lemma EJ_sum {α : Type*} (s : Finset α) (x : ι → V) (Ψ : α → (ι → Fin b) → Fam V ι κ b → Fam V ι κ b → ℝ≥0∞) :
    EJ K Q wt x (fun a n n' => ∑ k ∈ s, Ψ k a n n') = ∑ k ∈ s, EJ K Q wt x (Ψ k) := by
  unfold EJ
  simp only [PJ_sum, mul_sum]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]

/-- A function of one pair. -/
lemma EJ_one_pair (x : ι → V) (i : ι) (Ψ : Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) :
    EJ K Q wt (κ := ι) x (fun a n _ => Ψ (a i) (n (Sum.inl i)) (n (Sum.inr i))) ≤ Eav K Q univ (wt i) (x i) Ψ := by
  have h := EJ_pair K Q wt x (Function.update (fun _ _ _ _ => 1) i Ψ)
  have e : ∀ (a : ι → Fin b) (n : Fam V ι ι b), ∏ k, Function.update (fun _ _ _ _ => (1 : ℝ≥0∞)) i Ψ k (a k) (n (Sum.inl k)) (n (Sum.inr k))
      = Ψ (a i) (n (Sum.inl i)) (n (Sum.inr i)) := fun a n => by
    rw [prod_eq_single i (fun k _ hk => by rw [Function.update_of_ne hk]) (by simp), Function.update_self]
  simp only [e] at h
  rw [h, ← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  refine (mul_le_mul_right (prod_le_one fun k hk => ?_) _).trans_eq (mul_one _)
  rw [Function.update_of_ne (mem_erase.1 hk).1]
  exact Eav_le K Q _ _ fun _ _ => P2_one_le K _ _

/-! ## The event -/

variable {K Q wt} {p : V → Z4}

/-- The radius of a spin. -/
abbrev rad (p : V → Z4) (b : ℕ) (s : V × Fin b) : ℕ := nrm (p s.1)

/-- **The event `𝓘`** on the annulus from `ℓ` to `ℓ'`: every pair has exactly one crossing cluster, and some site is met by all of
these. -/
def IK (p : V → Z4) (ℓ ℓ' : ℕ) (n : Fam V ι ι b) : Prop :=
  (∀ i, (∃ q r, Crs (rad p b) ℓ ℓ' (n (Sum.inl i) + n (Sum.inr i)) q r) ∧
    ∀ q r q' r', Crs (rad p b) ℓ ℓ' (n (Sum.inl i) + n (Sum.inr i)) q r → Crs (rad p b) ℓ ℓ' (n (Sum.inl i) + n (Sum.inr i)) q' r' →
      con (pos (ring (rad p b) ℓ ℓ') (n (Sum.inl i) + n (Sum.inr i))) q q') ∧
  ∃ v : V, ∀ i, ∃ q r, Crs (rad p b) ℓ ℓ' (n (Sum.inl i) + n (Sum.inr i)) q r ∧
    ∃ j, con (pos (ring (rad p b) ℓ ℓ') (n (Sum.inl i) + n (Sum.inr i))) q (v, j)

/-- `𝓘` depends on the edges within the annulus only. -/
lemma IK_loc (ℓ ℓ' : ℕ) {n k : Fam V ι ι b} (h : ∀ c, ∀ e ∈ ring (rad p b) ℓ ℓ', n c e = k c e) : IK p ℓ ℓ' n ↔ IK p ℓ ℓ' k := by
  have : ∀ i, pos (ring (rad p b) ℓ ℓ') (n (Sum.inl i) + n (Sum.inr i)) = pos (ring (rad p b) ℓ ℓ') (k (Sum.inl i) + k (Sum.inr i)) :=
    fun i => filter_congr fun e he => by rw [Pi.add_apply, Pi.add_apply, h _ e he, h _ e he]
  unfold IK Crs
  simp only [this]

lemma stp_of {J : ℝ≥0} (hK : Near K Q (fun v w => nn (p v) (p w)) J) {n n' : Sym2 (V × Fin b) → ℕ} (h : w K n ≠ 0) (h' : w K n' ≠ 0) :
    Stp (rad p b) (n + n') := fun a c hac => by
  classical
  have k0 : K s(a, c) ≠ 0 := by
    by_cases k : n s(a, c) = 0
    · refine w_pos K h' fun k' => hac ?_
      rw [Pi.add_apply, k, k']
    · exact w_pos K h k
  by_cases e : a.1 = c.1
  · simp only [rad, e]; omega
  · exact (nn_nrm (near_nb hK e k0)).1

lemma two_mul_le (y : ℝ≥0∞) : 2 * y ≤ 1 + y ^ 2 := by
  by_cases h : y = ∞
  · subst h; simp
  · lift y to ℝ≥0 using h
    exact_mod_cast (by
      rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((y : ℝ) - 1)] : 2 * y ≤ 1 + y ^ 2)

variable (K Q wt p) in
open Classical in
/-- The bounds on the four exceptional events, for one pair. -/
noncomputable def exB (J : ℝ≥0) (ℓ ℓ' n₀ m₀ M₀ N₀ : ℕ) (x : ι → V) (i : ι) : ℝ≥0∞ :=
  reB K Q (fun v w => nn (p v) (p w)) J (bx p n₀) (bx p ℓ) (hh K Q univ (wt i)) (x i)
    + reB K Q (fun v w => nn (p v) (p w)) J (bx p ℓ') (bx p N₀) (hh K Q univ (wt i)) (x i)
    + coB K Q (fun v w => nn (p v) (p w)) J (bx p (n₀ + 1)) (bx p (m₀ - 1))ᶜ
    + coB K Q (fun v w => nn (p v) (p w)) J (bx p (M₀ + 1)) (bx p (N₀ - 1))ᶜ

variable (p) in
/-- The middle zone. -/
def mid (m₀ M₀ : ℕ) : Finset V := {v | m₀ ≤ nrm (p v) ∧ nrm (p v) ≤ M₀}

open Classical in
/-- **`lem:inter` on a finite graph.** -/
theorem inter_le {J : ℝ≥0} (hK : Exch K) (hN : Near K Q (fun v w => nn (p v) (p w)) J) {ℓ ℓ' n₀ m₀ M₀ N₀ : ℕ}
    (h1 : ℓ ≤ n₀) (h2 : n₀ + 3 ≤ m₀) (h3 : m₀ ≤ M₀) (h4 : M₀ + 3 ≤ N₀) (h5 : N₀ ≤ ℓ') {x : ι → V} (hx : ∀ i, nrm (p (x i)) < ℓ)
    (hw : ∀ i y, wt i y ≠ 0 → ℓ' < nrm (p y)) (t : ℝ≥0) :
    2 * t * ∑ v ∈ mid p m₀ M₀, ∏ i, GG K Q (x i) v * hh K Q univ (wt i) v / hh K Q univ (wt i) (x i)
      ≤ Puh K Q wt ι x (fun n => if IK p ℓ ℓ' n then 1 else 0) + ∑ i, exB K Q wt p J ℓ ℓ' n₀ m₀ M₀ N₀ x i
        + t ^ 2 * ∑ v ∈ mid p m₀ M₀, ∑ u ∈ mid p m₀ M₀, ∏ i, (GG K Q (x i) v * GG K Q v u * hh K Q univ (wt i) u
          + GG K Q (x i) u * GG K Q u v * hh K Q univ (wt i) v) / hh K Q univ (wt i) (x i) := by
  obtain ⟨nxt, hr⟩ := exists_rule (S := V × Fin b)
  -- the variable `𝓜` and the exceptional events
  set 𝓜 : (ι → Fin b) → Fam V ι ι b → ℝ≥0∞ := fun a n =>
    ∑ v ∈ mid p m₀ M₀, ∏ i, II Q (x i) v (a i) (n (Sum.inl i)) (n (Sum.inr i)) with h𝓜
  set B1 : ι → Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞ := fun i a n _ =>
    if Ret nxt (bk b (bx p n₀)) (bk b (bx p ℓ)) (x i, a) n then 1 else 0 with hB1
  set B4 : ι → Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞ := fun i a n _ =>
    if Ret nxt (bk b (bx p ℓ')) (bk b (bx p N₀)) (x i, a) n then 1 else 0 with hB4
  set B2 : ι → Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞ := fun i a n n' =>
    if conn (rst K (fin nxt n ((x i, a), ∅)).2) (bx p (n₀ + 1)) (bx p (m₀ - 1))ᶜ (n + n') then 1 else 0 with hB2
  set B3 : ι → Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞ := fun i a n n' =>
    if conn (rst K (fin nxt n ((x i, a), ∅)).2) (bx p (M₀ + 1)) (bx p (N₀ - 1))ᶜ (n + n') then 1 else 0 with hB3
  -- pointwise
  have key : ∀ a (Y : ι → V × Fin b) (n n' : Fam V ι ι b), (∀ i, wt i (Y i).1 ≠ 0) → (∀ c, src inc (n c) = srcs ι (sp x a) Y c) →
      (∀ c, w K (n c) ≠ 0) → 2 * (t * 𝓜 a n) ≤ (if IK p ℓ ℓ' n then 1 else 0)
        + ∑ i, (B1 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B4 i (a i) (n (Sum.inl i)) (n (Sum.inr i))
          + B2 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B3 i (a i) (n (Sum.inl i)) (n (Sum.inr i))) + (t * 𝓜 a n) ^ 2 := by
    intro a Y n n' hY hs h0
    by_cases hI : IK p ℓ ℓ' n
    · rw [ite_eq_left hI]
      exact (two_mul_le _).trans (add_le_add (le_add_of_nonneg_right zero_le) le_rfl)
    by_cases hB : ∃ i, 1 ≤ B1 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B4 i (a i) (n (Sum.inl i)) (n (Sum.inr i))
          + B2 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B3 i (a i) (n (Sum.inl i)) (n (Sum.inr i))
    · obtain ⟨i, hi⟩ := hB
      refine (two_mul_le _).trans (add_le_add ?_ le_rfl)
      refine (hi.trans (single_le_sum (f := fun i => B1 i (a i) (n (Sum.inl i)) (n (Sum.inr i))
        + B4 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B2 i (a i) (n (Sum.inl i)) (n (Sum.inr i))
        + B3 i (a i) (n (Sum.inl i)) (n (Sum.inr i))) (fun _ _ => zero_le) (mem_univ i))).trans (le_add_of_nonneg_left zero_le)
    · suffices h : 𝓜 a n = 0 by rw [h]; simp
      refine sum_eq_zero fun v hv => ?_
      by_contra hne
      refine hI ?_
      have hv := (mem_filter.1 hv).2
      push Not at hB
      have fails : ∀ i, ¬ Ret nxt (bk b (bx p n₀)) (bk b (bx p ℓ)) (x i, a i) (n (Sum.inl i)) ∧
          ¬ Ret nxt (bk b (bx p ℓ')) (bk b (bx p N₀)) (x i, a i) (n (Sum.inl i)) ∧
          ¬ conn (rst K (fin nxt (n (Sum.inl i)) ((x i, a i), ∅)).2) (bx p (n₀ + 1)) (bx p (m₀ - 1))ᶜ (n (Sum.inl i) + n (Sum.inr i)) ∧
          ¬ conn (rst K (fin nxt (n (Sum.inl i)) ((x i, a i), ∅)).2) (bx p (M₀ + 1)) (bx p (N₀ - 1))ᶜ (n (Sum.inl i) + n (Sum.inr i)) :=
        fun i => by
          have hi := hB i
          simp only [hB1, hB2, hB3, hB4] at hi
          refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩ <;> refine absurd hi (not_lt.2 ?_) <;> rw [ite_eq_left k]
          · exact le_add_right (le_add_right (le_add_right le_rfl))
          · exact le_add_right (le_add_right (le_add_left le_rfl))
          · exact le_add_right (le_add_left le_rfl)
          · exact le_add_left le_rfl
      have bkr : ∀ r, bk b (bx p r) = ({v | rad p b v ≤ r} : Finset (V × Fin b)) := fun r => by
        ext z; simp [bx, rad]
      have pt : ∀ i, (∃ q r, Crs (rad p b) ℓ ℓ' (n (Sum.inl i) + n (Sum.inr i)) q r) ∧
          (∀ q r q' r', Crs (rad p b) ℓ ℓ' (n (Sum.inl i) + n (Sum.inr i)) q r → Crs (rad p b) ℓ ℓ' (n (Sum.inl i) + n (Sum.inr i)) q' r' →
            con (pos (ring (rad p b) ℓ ℓ') (n (Sum.inl i) + n (Sum.inr i))) q q') ∧
          ∃ j, ∀ q r, Crs (rad p b) ℓ ℓ' (n (Sum.inl i) + n (Sum.inr i)) q r →
            con (pos (ring (rad p b) ℓ ℓ') (n (Sum.inl i) + n (Sum.inr i))) q (v, j) := fun i => by
        obtain ⟨g1, g4, g2, g3⟩ := fails i
        rw [bkr, bkr] at g1 g4
        have st := stp_of hN (h0 (Sum.inl i)) (h0 (Sum.inr i))
        have off : ∀ r s R, Off (rad p b) R r s (n (Sum.inl i) + n (Sum.inr i)) →
            conn (rst K R) (bx p r) (bx p s)ᶜ (n (Sum.inl i) + n (Sum.inr i)) := by
          rintro r s R ⟨y, z, hy, hz, c⟩
          refine ⟨y, mem_product.2 ⟨mem_bx.2 hy, mem_univ _⟩, z, mem_product.2 ⟨mem_compl.2 fun k => ?_, mem_univ _⟩, con_mono (fun e he => ?_) c⟩
          · exact absurd (mem_bx.1 k) (not_le.2 hz)
          · obtain ⟨e1, e2⟩ := mem_filter.1 he
            refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, mem_compl.1 e1, ?_⟩, e2⟩
            by_cases k : n (Sum.inl i) e = 0
            · refine w_pos K (h0 (Sum.inr i)) fun k' => e2 ?_
              rw [Pi.add_apply, k, k']
            · exact w_pos K (h0 (Sum.inl i)) k
        have hII : II Q (x i) v (a i) (n (Sum.inl i)) (n (Sum.inr i)) ≠ 0 := fun k => hne (prod_eq_zero (mem_univ i) k)
        obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hII
        have cj : con (pos univ (n (Sum.inl i) + n (Sum.inr i))) (v, j) (x i, a i) := by
          by_contra k; exact hj (by rw [ite_eq_right k, mul_zero])
        obtain ⟨c1, c2⟩ := crossing (ρ := rad p b) (X := (x i, a i)) (fun e => Nat.le_add_right (n (Sum.inl i) e) (n (Sum.inr i) e)) st h1
          (by omega) h3 (by omega) h5 (hx i).le g1 g4 (fun k => g2 (off _ _ _ k)) (fun k => g3 (off _ _ _ k))
        have cY : con (pos univ (n (Sum.inl i) + n (Sum.inr i))) (x i, a i) (Y i) := src_con (hs (Sum.inl i))
        obtain ⟨q, r, c3, _⟩ := crs_of (ρ := rad p b) st (by omega) (hx i) (hw i _ (hY i)) cY
        exact ⟨⟨q, r, c3⟩, c1, j, fun q r c => c2 (v, j) hv.1 hv.2 cj q r c⟩
      refine ⟨fun i => ⟨(pt i).1, (pt i).2.1⟩, v, fun i => ?_⟩
      obtain ⟨q, r, c⟩ := (pt i).1
      obtain ⟨j, hj⟩ := (pt i).2.2
      exact ⟨q, r, c, j, hj q r c⟩
  -- expectations
  have E := EJ_mono_w K Q wt (κ := ι) x (Ψ := fun a n _ => 2 * (t * 𝓜 a n)) (Ψ' := fun a n _ => (if IK p ℓ ℓ' n then 1 else 0)
        + ∑ i, (B1 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B4 i (a i) (n (Sum.inl i)) (n (Sum.inr i))
          + B2 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B3 i (a i) (n (Sum.inl i)) (n (Sum.inr i))) + (t * 𝓜 a n) ^ 2) key
  have m1 : EJ K Q wt (κ := ι) x (fun a n _ => 2 * (t * 𝓜 a n))
      = 2 * t * ∑ v ∈ mid p m₀ M₀, ∏ i, GG K Q (x i) v * hh K Q univ (wt i) v / hh K Q univ (wt i) (x i) := by
    rw [EJ_mulc K Q wt x 2 fun a n _ => t * 𝓜 a n, EJ_mulc K Q wt x t fun a n _ => 𝓜 a n, mul_assoc]
    congr 2
    rw [EJ_sum K Q wt (mid p m₀ M₀) x fun v a n _ => ∏ i, II Q (x i) v (a i) (n (Sum.inl i)) (n (Sum.inr i))]
    refine sum_congr rfl fun v _ => ?_
    rw [EJ_pair K Q wt x fun i => II Q (x i) v]
    exact prod_congr rfl fun i _ => mean_I Q univ (wt i) hK (x i) v
  have m2 : EJ K Q wt (κ := ι) x (fun a n _ => (t * 𝓜 a n) ^ 2)
      ≤ t ^ 2 * ∑ v ∈ mid p m₀ M₀, ∑ u ∈ mid p m₀ M₀, ∏ i, (GG K Q (x i) v * GG K Q v u * hh K Q univ (wt i) u
          + GG K Q (x i) u * GG K Q u v * hh K Q univ (wt i) v) / hh K Q univ (wt i) (x i) := by
    have e : ∀ (a : ι → Fin b) (n : Fam V ι ι b), (t * 𝓜 a n) ^ 2 = t ^ 2 * ∑ v ∈ mid p m₀ M₀, ∑ u ∈ mid p m₀ M₀,
        ∏ i, (II Q (x i) v (a i) (n (Sum.inl i)) (n (Sum.inr i)) * II Q (x i) u (a i) (n (Sum.inl i)) (n (Sum.inr i))) := fun a n => by
      rw [mul_pow, sq (𝓜 a n), h𝓜, sum_mul_sum]
      simp only [prod_mul_distrib]
    simp only [e]
    rw [EJ_mulc K Q wt x (t ^ 2) fun a n _ => ∑ v ∈ mid p m₀ M₀, ∑ u ∈ mid p m₀ M₀,
        ∏ i, (II Q (x i) v (a i) (n (Sum.inl i)) (n (Sum.inr i)) * II Q (x i) u (a i) (n (Sum.inl i)) (n (Sum.inr i))),
      EJ_sum K Q wt (mid p m₀ M₀) x fun v a n _ => ∑ u ∈ mid p m₀ M₀,
        ∏ i, (II Q (x i) v (a i) (n (Sum.inl i)) (n (Sum.inr i)) * II Q (x i) u (a i) (n (Sum.inl i)) (n (Sum.inr i)))]
    refine mul_le_mul_right (sum_le_sum fun v _ => ?_) _
    rw [EJ_sum K Q wt (mid p m₀ M₀) x fun u a n _ =>
        ∏ i, (II Q (x i) v (a i) (n (Sum.inl i)) (n (Sum.inr i)) * II Q (x i) u (a i) (n (Sum.inl i)) (n (Sum.inr i)))]
    refine sum_le_sum fun u _ => ?_
    rw [EJ_pair K Q wt x fun i a n n' => II Q (x i) v a n n' * II Q (x i) u a n n']
    exact prod_le_prod fun i _ => second_I Q univ (wt i) hK (x i) v u
  have ex : ∀ i, EJ K Q wt (κ := ι) x (fun a n _ => B1 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B4 i (a i) (n (Sum.inl i)) (n (Sum.inr i))
          + B2 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B3 i (a i) (n (Sum.inl i)) (n (Sum.inr i))) ≤ exB K Q wt p J ℓ ℓ' n₀ m₀ M₀ N₀ x i := fun i => by
    rw [EJ_add K Q wt x (fun a n _ => B1 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B4 i (a i) (n (Sum.inl i)) (n (Sum.inr i))
          + B2 i (a i) (n (Sum.inl i)) (n (Sum.inr i))) fun a n _ => B3 i (a i) (n (Sum.inl i)) (n (Sum.inr i)),
      EJ_add K Q wt x (fun a n _ => B1 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B4 i (a i) (n (Sum.inl i)) (n (Sum.inr i)))
          fun a n _ => B2 i (a i) (n (Sum.inl i)) (n (Sum.inr i)),
      EJ_add K Q wt x (fun a n _ => B1 i (a i) (n (Sum.inl i)) (n (Sum.inr i))) fun a n _ => B4 i (a i) (n (Sum.inl i)) (n (Sum.inr i))]
    unfold exB
    have far : ∀ r s : ℕ, r + 1 ≤ s → Disjoint (bx p r) (bx p s)ᶜ ∧ ∀ y ∈ bx p r, ∀ z ∈ (bx p s)ᶜ, ¬ nn (p y) (p z) := fun r s h =>
      ⟨disjoint_compl_right.mono_left (bx_mono (by omega)), fun y hy z hz k => mem_compl.1 hz (mem_bx.2 (by
        have := (nn_nrm k).1; have := mem_bx.1 hy; omega))⟩
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · exact (EJ_one_pair K Q wt x i (B1 i)).trans ((Eav_fst K Q _ _ _).trans (ret_le hr hN univ (wt i) _ _ (x i)))
    · exact (EJ_one_pair K Q wt x i (B4 i)).trans ((Eav_fst K Q _ _ _).trans (ret_le hr hN univ (wt i) _ _ (x i)))
    · exact (EJ_one_pair K Q wt x i (B2 i)).trans (Eav_le K Q _ _ fun a Y =>
        rest_le hr hN (far (n₀ + 1) (m₀ - 1) (by omega)).1 (far (n₀ + 1) (m₀ - 1) (by omega)).2 (x i, a) Y)
    · exact (EJ_one_pair K Q wt x i (B3 i)).trans (Eav_le K Q _ _ fun a Y =>
        rest_le hr hN (far (M₀ + 1) (N₀ - 1) (by omega)).1 (far (M₀ + 1) (N₀ - 1) (by omega)).2 (x i, a) Y)
  rw [m1, EJ_add K Q wt x (fun a n _ => (if IK p ℓ ℓ' n then 1 else 0)
        + ∑ i, (B1 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B4 i (a i) (n (Sum.inl i)) (n (Sum.inr i))
          + B2 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B3 i (a i) (n (Sum.inl i)) (n (Sum.inr i)))) fun a n _ => (t * 𝓜 a n) ^ 2,
    EJ_add K Q wt x (fun _ n _ => if IK p ℓ ℓ' n then 1 else 0) fun a n _ =>
        ∑ i, (B1 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B4 i (a i) (n (Sum.inl i)) (n (Sum.inr i))
          + B2 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B3 i (a i) (n (Sum.inl i)) (n (Sum.inr i))),
    EJ_sum K Q wt univ x fun i a n _ => (B1 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B4 i (a i) (n (Sum.inl i)) (n (Sum.inr i))
          + B2 i (a i) (n (Sum.inl i)) (n (Sum.inr i)) + B3 i (a i) (n (Sum.inl i)) (n (Sum.inr i))),
    EJ_fst K Q wt x fun n => if IK p ℓ ℓ' n then 1 else 0] at E
  exact E.trans (add_le_add (add_le_add le_rfl (sum_le_sum fun i _ => ex i)) m2)

end DSTriviality.Current
