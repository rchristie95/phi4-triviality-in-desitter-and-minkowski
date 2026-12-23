import DSTriviality.CurrentStepTwo

/-!
# The mixing proposition on finite graphs

* `EJ_prod`: the pairs are independent under the joint law with averaged sources.
* `err_le`: the error of Step 1 is at most a sum of backbone bounds and coarse-connection bounds.
* `var_joint`: the second moment of `N - 1` from those of the factors.
* `mixing_finite`: `P^{x,h}[E ∩ F]` against `∑_u δ(u) P^{x,u}[E] P^{u,h}[F]`, on a finite graph.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

/-! ## Independence -/

section
variable {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C] (K : Sym2 S → ℝ≥0)

lemma M2_prod (A B : C → S → ZMod 2) (Ψ : C → (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) :
    M2 K A B (fun n n' => ∏ c, Ψ c (n c) (n' c)) = ∏ c, pr inc K (A c) (B c) (Ψ c) := by
  classical
  unfold M2 pr
  rw [← tsum_prod_family, ← (Equiv.arrowProdEquivProdArrow C (fun _ => Sym2 S → ℕ) fun _ => Sym2 S → ℕ).tsum_eq]
  refine tsum_congr fun p => ?_
  change (∏ c, w K (p c).1) * (∏ c, w K (p c).2) * ((if (∀ c, src inc (p c).1 = A c) ∧ ∀ c, src inc (p c).2 = B c
    then 1 else 0) * ∏ c, Ψ c (p c).1 (p c).2) = _
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib]
  congr 2
  by_cases h : ∀ c, src inc (p c).1 = A c ∧ src inc (p c).2 = B c
  · rw [ite_eq_left ⟨fun c => (h c).1, fun c => (h c).2⟩]
    exact (prod_eq_one fun c _ => ite_eq_left (h c)).symm
  · rw [ite_eq_right fun k => h fun c => ⟨k.1 c, k.2 c⟩]
    push Not at h
    obtain ⟨c, hc⟩ := h
    exact (prod_eq_zero (mem_univ c) (ite_eq_right fun k => hc k.1 k.2)).symm

lemma PJ_prod (A B : C → S → ZMod 2) (Ψ : C → (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) :
    PJ K A B (fun n n' => ∏ c, Ψ c (n c) (n' c)) = ∏ c, P2 K (A c) (B c) (Ψ c) := by
  unfold PJ P2
  have fin : ∀ c, Z inc K ∅ (A c) * Z inc K ∅ (B c) ≠ ∞ := fun c =>
    ENNReal.mul_ne_top (Z_ne_top inc K ∅ _) (Z_ne_top inc K ∅ _)
  have e : ∏ c, (Z inc K ∅ (A c) * Z inc K ∅ (B c))⁻¹ = ((∏ c, Z inc K ∅ (A c)) * ∏ c, Z inc K ∅ (B c))⁻¹ := by
    rw [← prod_mul_distrib, ENNReal.prod_inv_distrib]
    intro i _ j _ _
    first | exact Or.inr (fin _) | exact Or.inl (fin _)
  simp only [div_eq_mul_inv]
  rw [M2_prod, prod_mul_distrib, e]

lemma P2_mono {A B : S → ZMod 2} {Ψ Ψ' : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞} (h : ∀ n n', Ψ n n' ≤ Ψ' n n') :
    P2 K A B Ψ ≤ P2 K A B Ψ' := ENNReal.div_le_div_right (pr_mono inc K _ _ h) _

lemma pr_tot (A B : S → ZMod 2) : pr inc K A B (fun _ _ => 1) = Z inc K ∅ A * Z inc K ∅ B := by
  rw [← pr_off]; simp [off]

lemma P2_one_le (A B : S → ZMod 2) : P2 K A B (fun _ _ => 1) ≤ 1 := by
  unfold P2; rw [pr_tot]; exact ENNReal.div_self_le_one

open Classical in
/-- The marginal of the first current. -/
lemma P2_fst (A B : S → ZMod 2) (ψ : (Sym2 S → ℕ) → Prop) :
    P2 K A B (fun n _ => if ψ n then 1 else 0) ≤ ZP K ∅ A ψ / Z inc K ∅ A := by
  have e : pr inc K A B (fun n _ => if ψ n then 1 else 0) = ZP K ∅ A ψ * Z inc K ∅ B := by
    unfold ZP Z pr
    rw [tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n' => ?_
    by_cases h2 : src inc n = A <;> by_cases h3 : src inc n' = B <;> by_cases h4 : ψ n <;> simp [h2, h3, h4]
  unfold P2
  rw [e]
  by_cases h : Z inc K ∅ B = 0
  · rw [h]; simp
  · rw [ENNReal.mul_div_mul_right _ _ h (Z_ne_top inc K ∅ B)]

open Classical in
/-- The marginal of the second current. -/
lemma P2_snd (A B : S → ZMod 2) (ψ : (Sym2 S → ℕ) → Prop) :
    P2 K A B (fun _ n' => if ψ n' then 1 else 0) ≤ ZP K ∅ B ψ / Z inc K ∅ B := by
  have : P2 K A B (fun _ n' => if ψ n' then 1 else 0) = P2 K B A (fun n _ => if ψ n then 1 else 0) := by
    unfold P2; rw [pr_comm, mul_comm (Z inc K ∅ A)]
  rw [this]; exact P2_fst K B A ψ

lemma PJ_mono_w {A B : C → S → ZMod 2} {Ψ Ψ' : (C → Sym2 S → ℕ) → (C → Sym2 S → ℕ) → ℝ≥0∞}
    (h : ∀ n n', (∀ c, src inc (n c) = A c) → (∀ c, src inc (n' c) = B c) → (∀ c, w K (n c) ≠ 0) →
      (∀ c, w K (n' c) ≠ 0) → Ψ n n' ≤ Ψ' n n') : PJ K A B Ψ ≤ PJ K A B Ψ' := by
  classical
  refine ENNReal.div_le_div_right (tsum_le_tsum fun p => ?_) _
  by_cases k : (∀ c, src inc (p.1 c) = A c) ∧ ∀ c, src inc (p.2 c) = B c
  · by_cases k1 : ∀ c, w K (p.1 c) ≠ 0
    · by_cases k2 : ∀ c, w K (p.2 c) ≠ 0
      · exact mul_le_mul_right (mul_le_mul_right (h _ _ k.1 k.2 k1 k2) _) _
      · push Not at k2
        obtain ⟨c, hc⟩ := k2
        rw [prod_eq_zero (f := fun c => w K (p.2 c)) (mem_univ c) hc]; simp
    · push Not at k1
      obtain ⟨c, hc⟩ := k1
      rw [prod_eq_zero (f := fun c => w K (p.1 c)) (mem_univ c) hc]; simp
  · rw [ite_eq_right k, zero_mul, zero_mul]

lemma PJ_sum {α : Type*} (s : Finset α) (A B : C → S → ZMod 2)
    (Ψ : α → (C → Sym2 S → ℕ) → (C → Sym2 S → ℕ) → ℝ≥0∞) :
    PJ K A B (fun n n' => ∑ k ∈ s, Ψ k n n') = ∑ k ∈ s, PJ K A B (Ψ k) := by
  have := M2_sum K s (fun _ => 1) A B Ψ
  simp only [one_mul] at this
  unfold PJ
  rw [this]
  simp only [div_eq_mul_inv, sum_mul]

lemma PJ_add (A B : C → S → ZMod 2) (Ψ Ψ' : (C → Sym2 S → ℕ) → (C → Sym2 S → ℕ) → ℝ≥0∞) :
    PJ K A B (fun n n' => Ψ n n' + Ψ' n n') = PJ K A B Ψ + PJ K A B Ψ' := by
  unfold PJ; rw [M2_add, ENNReal.add_div]

lemma PJ_mulc (A B : C → S → ZMod 2) (r : ℝ≥0∞) (Ψ : (C → Sym2 S → ℕ) → (C → Sym2 S → ℕ) → ℝ≥0∞) :
    PJ K A B (fun n n' => r * Ψ n n') = r * PJ K A B Ψ := by
  have := M2_sum K (univ : Finset Unit) (fun _ => r) A B fun _ => Ψ
  simp only [univ_unique, sum_singleton] at this
  unfold PJ; rw [this, mul_div_assoc]

end

/-! ## The joint law -/

section
variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {b : ℕ}
  (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0) (wt : ι → V → ℝ≥0)

abbrev Fam (V ι κ : Type*) (b : ℕ) := ι ⊕ κ → Sym2 (V × Fin b) → ℕ

lemma EJ_add (x : ι → V) (Ψ Ψ' : (ι → Fin b) → Fam V ι κ b → Fam V ι κ b → ℝ≥0∞) :
    EJ K Q wt x (fun a n n' => Ψ a n n' + Ψ' a n n') = EJ K Q wt x Ψ + EJ K Q wt x Ψ' := by
  unfold EJ
  simp only [PJ_add, mul_add, sum_add_distrib]

lemma EJ_mulc (x : ι → V) (r : ℝ≥0∞) (Ψ : (ι → Fin b) → Fam V ι κ b → Fam V ι κ b → ℝ≥0∞) :
    EJ K Q wt x (fun a n n' => r * Ψ a n n') = r * EJ K Q wt x Ψ := by
  unfold EJ
  simp only [PJ_mulc, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun Y _ => by ring

lemma EJ_mono (x : ι → V) {Ψ Ψ' : (ι → Fin b) → Fam V ι κ b → Fam V ι κ b → ℝ≥0∞} (h : ∀ a n n', Ψ a n n' ≤ Ψ' a n n') :
    EJ K Q wt x Ψ ≤ EJ K Q wt x Ψ' :=
  sum_le_sum fun a _ => sum_le_sum fun Y _ => mul_le_mul_right (PJ_mono_w K fun n n' _ _ _ _ => h a n n') _

lemma Eav_eq (w : V → ℝ≥0) (x : V) (Ψ : Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) :
    Eav K Q univ w x Ψ = ∑ i, ∑ Y : V × Fin b, g2 K Q (x, i) Y * w Y.1 / hh K Q univ w x * P2 K (dl (x, i) + dl Y) 0 (Ψ i) := by
  unfold Eav g2
  rw [sum_congr rfl fun i _ => Fintype.sum_prod_type _, sum_comm]
  simp only [div_eq_mul_inv, sum_mul, mul_sum]
  exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- **The pairs are independent** under the joint law. -/
theorem EJ_prod (x : ι → V) (Ψ : ι → Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) :
    EJ K Q wt (κ := κ) x (fun a n n' => ∏ i, Ψ i (a i) (n (Sum.inl i)) (n' (Sum.inl i)))
      = ∏ i, Eav K Q univ (wt i) (x i) (Ψ i) := by
  have p : ∀ (a : ι → Fin b) (Y : ι → V × Fin b), PJ K (srcs κ (sp x a) Y) 0
      (fun n n' => ∏ i, Ψ i (a i) (n (Sum.inl i)) (n' (Sum.inl i)))
      = ∏ i, P2 K (dl (x i, a i) + dl (Y i)) 0 (Ψ i (a i)) := fun a Y => by
    have h := PJ_prod K (srcs κ (sp x a) Y) 0 (Sum.elim (fun i => Ψ i (a i)) fun _ _ _ => 1)
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_const_one, mul_one] at h
    rw [h]
    have : ∀ k : κ, P2 K (srcs κ (sp x a) Y (Sum.inr k)) ((0 : ι ⊕ κ → V × Fin b → ZMod 2) (Sum.inr k)) (fun _ _ => 1) = 1 :=
      fun k => by
        change P2 K 0 0 _ = 1
        unfold P2
        rw [pr_tot, ENNReal.div_self (mul_ne_zero (Z_pos inc K ∅) (Z_pos inc K ∅))
          (ENNReal.mul_ne_top (Z_ne_top inc K ∅ 0) (Z_ne_top inc K ∅ 0))]
    rw [prod_congr rfl fun k _ => this k, prod_const_one, mul_one]
    rfl
  unfold EJ
  simp only [p, ← prod_mul_distrib, Eav_eq]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-! ## The error of Step 1 -/

/-- The law of the `i`-th pair in the error term. -/
noncomputable def EU (w : V → ℝ≥0) (x u : V) (Ψ : (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ j, ∑ a, ∑ Y : V × Fin b, b * (g2 K Q (x, a) (u, j) / GG K Q x u) * (g2 K Q (u, j) Y * w Y.1 / hh K Q univ w u)
    * P2 K (dl (x, a) + dl (u, j)) (dl (u, j) + dl Y) Ψ

lemma err_prod (x u : ι → V) (Ψ : ι ⊕ κ → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) :
    ∑ j : ι → Fin b, ∑ a : ι → Fin b, ∑ Y : ι → V × Fin b,
      (∏ i, b * (g2 K Q (x i, a i) (u i, j i) / GG K Q (x i) (u i))
        * (g2 K Q (u i, j i) (Y i) * wt i (Y i).1 / hi K Q wt i (u i)))
      * PJ K (srcs κ (sp x a) (sp u j)) (srcs κ (sp u j) Y) (fun n n' => ∏ c, Ψ c (n c) (n' c))
    = (∏ i, EU K Q (wt i) (x i) (u i) (Ψ (Sum.inl i))) * ∏ k, P2 K 0 0 (Ψ (Sum.inr k)) := by
  unfold EU
  rw [prod_univ_sum, Fintype.piFinset_univ, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [prod_univ_sum, Fintype.piFinset_univ, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_univ_sum, Fintype.piFinset_univ, sum_mul]
  refine sum_congr rfl fun Y _ => ?_
  rw [PJ_prod, Fintype.prod_sum_type, ← mul_assoc, ← prod_mul_distrib]
  rfl

variable {K}

lemma sum_far (hK : Exch K) (w : V → ℝ≥0) (u : V) (j : Fin b) :
    ∑ Y : V × Fin b, (b : ℝ≥0∞) * (g2 K Q (u, j) Y * w Y.1 / hh K Q univ w u) ≤ 1 := by
  have h := far_row Q univ w hK u j
  have : ∑ Y : V × Fin b, (b : ℝ≥0∞) * (g2 K Q (u, j) Y * w Y.1 / hh K Q univ w u) = hh K Q univ w u / hh K Q univ w u := by
    have : hh K Q univ w u / hh K Q univ w u = (b * Q ^ 2 : ℝ≥0∞) * far K univ w (u, j) / hh K Q univ w u := by rw [h]
    rw [this]
    unfold far g2
    rw [Fintype.sum_prod_type]
    simp only [div_eq_mul_inv, sum_mul, mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring
  rw [this]; exact ENNReal.div_self_le_one

lemma sum_near (hK : Exch K) (x u : V) (j : Fin b) : ∑ a, (b : ℝ≥0∞) * (g2 K Q (x, a) (u, j) / GG K Q x u) ≤ 1 := by
  have h := row Q hK x u j
  have : ∑ a, (b : ℝ≥0∞) * (g2 K Q (x, a) (u, j) / GG K Q x u) = GG K Q x u / GG K Q x u := by
    have : GG K Q x u / GG K Q x u = (b * Q ^ 2 : ℝ≥0∞) * (∑ i, cr K (dl (x, i) + dl (u, j))) / GG K Q x u := by rw [h]
    rw [this]
    unfold g2
    simp only [div_eq_mul_inv, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [this]; exact ENNReal.div_self_le_one

open Classical in
lemma EU_fst (hK : Exch K) (w : V → ℝ≥0) (x u : V) (ψ : (Sym2 (V × Fin b) → ℕ) → Prop) :
    EU K Q w x u (fun n _ => if ψ n then 1 else 0) ≤ Pav K Q {u} (fun _ => 1) x (fun _ => ψ) := by
  have e : Pav K Q {u} (fun _ => 1) x (fun _ => ψ) = ∑ j, ∑ a, g2 K Q (x, a) (u, j) / GG K Q x u
      * (ZP K ∅ (dl (x, a) + dl (u, j)) ψ / Z inc K ∅ (dl (x, a) + dl (u, j))) := by
    unfold Pav hh g2
    simp only [sum_singleton, ENNReal.coe_one, mul_one, one_mul]
    rw [sum_comm]
    simp only [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring
  rw [e]
  unfold EU
  refine sum_le_sum fun j _ => sum_le_sum fun a _ => ?_
  calc _ ≤ ∑ Y : V × Fin b, (b : ℝ≥0∞) * (g2 K Q (u, j) Y * w Y.1 / hh K Q univ w u) * (g2 K Q (x, a) (u, j) / GG K Q x u
        * (ZP K ∅ (dl (x, a) + dl (u, j)) ψ / Z inc K ∅ (dl (x, a) + dl (u, j)))) := by
        refine sum_le_sum fun Y _ => ?_
        refine (mul_le_mul_right (P2_fst K _ _ ψ) _).trans_eq ?_
        ring
    _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_left (sum_far Q hK w u j) _).trans_eq (one_mul _)

open Classical in
lemma EU_snd (hK : Exch K) (w : V → ℝ≥0) (x u : V) (ψ : (Sym2 (V × Fin b) → ℕ) → Prop) :
    EU K Q w x u (fun _ n' => if ψ n' then 1 else 0) ≤ Pav K Q univ w u (fun _ => ψ) := by
  have e : Pav K Q univ w u (fun _ => ψ) = ∑ j, ∑ Y : V × Fin b, g2 K Q (u, j) Y * w Y.1 / hh K Q univ w u
      * (ZP K ∅ (dl (u, j) + dl Y) ψ / Z inc K ∅ (dl (u, j) + dl Y)) := by
    unfold Pav g2
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    simp only [div_eq_mul_inv, sum_mul, mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  unfold EU
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun Y _ => ?_
  calc _ ≤ ∑ a, (b : ℝ≥0∞) * (g2 K Q (x, a) (u, j) / GG K Q x u) * (g2 K Q (u, j) Y * w Y.1 / hh K Q univ w u
        * (ZP K ∅ (dl (u, j) + dl Y) ψ / Z inc K ∅ (dl (u, j) + dl Y))) := by
        refine sum_le_sum fun a _ => ?_
        refine (mul_le_mul_right (P2_snd K _ _ ψ) _).trans_eq ?_
        ring
    _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_left (sum_near Q hK x u j) _).trans_eq (one_mul _)

lemma Pav_le_one (D : Finset V) (w : V → ℝ≥0) (x : V) (ψ : Fin b → (Sym2 (V × Fin b) → ℕ) → Prop) : Pav K Q D w x ψ ≤ 1 := by
  have h := Pav_mono_add K Q D w x (ψ := ψ) (ψ' := fun _ _ => False) (β := 1) fun i Y => by
    rw [one_mul]; exact (ZP_le K ∅ _ _).trans le_add_self
  rwa [Pav_false K Q D w x fun _ _ h => h, zero_add] at h

lemma EU_one (hK : Exch K) (w : V → ℝ≥0) (x u : V) : EU K Q w x u (fun _ _ => 1) ≤ 1 := by
  classical
  have h := EU_fst Q hK w x u fun _ => True
  simp only [ite_true] at h
  exact h.trans (Pav_le_one Q _ _ _ _)

variable {nb : V → V → Prop} [DecidableRel nb] {J : ℝ≥0}

/-- The boxes of Step 2: `I = Λ_n`, `Mi = Λ_{m-1}`, `Mo = Λ_M`, `O = Λ_N`; `T₁ = Λ_{M₁}`, `A₁ = Λ_{M₁+1}`; `T₂` is the complement of
`Λ_{m₁}`, and `W = Λ_{m₁-1}`. -/
structure Boxes (nb : V → V → Prop) (I Mi Mo O T₁ A₁ T₂ W : Finset V) : Prop where
  h1 : I ⊆ Mo
  h2 : Mi ⊆ O
  h3 : Mo ⊆ T₁
  h4 : T₁ ⊆ O
  h5 : ∀ a ∈ T₁, ∀ a' ∉ T₁, nb a a' → a' ∈ A₁
  h6 : Disjoint A₁ Oᶜ
  h7 : ∀ x ∈ A₁, ∀ y ∈ Oᶜ, ¬ nb x y
  k1 : I ⊆ W
  k2 : W ⊆ Mi
  k3 : ∀ v ∈ W, v ∉ T₂
  k4 : ∀ a ∉ W, ∀ a' ∈ W, nb a a' → a ∉ T₂
  k5 : ∀ v ∉ Mi, v ∈ T₂
  k6 : ∀ x ∈ I, ∀ y ∈ Wᶜ, ¬ nb x y

lemma Boxes.dis {I Mi Mo O T₁ A₁ T₂ W : Finset V} (B : Boxes nb I Mi Mo O T₁ A₁ T₂ W) : Disjoint I Wᶜ :=
  disjoint_left.2 fun _ h k => mem_compl.1 k (B.k1 h)

/-- A sourceless current: coarse connections only. -/
lemma sourceless (hN : Near K Q nb J) {T A B : Finset V} (hd : Disjoint A B) (hAB : ∀ x ∈ A, ∀ y ∈ B, ¬ nb x y) :
    ZP K ∅ 0 (conT K T A B) / Z inc K ∅ 0 ≤ coB K Q nb J A B :=
  ENNReal.div_le_of_le_mul (coarse_one hN hd hAB (empty_subset _))

/-- **Step 2 on a finite graph.** -/
theorem err_le (hK : Exch K) (hN : Near K Q nb J) {I Mi Mo O T₁ A₁ T₂ W : Finset V} (B : Boxes nb I Mi Mo O T₁ A₁ T₂ W)
    {x u : ι → V} (hx : ∀ i, x i ∈ I) (hu : ∀ i, u i ∈ Mo ∧ u i ∉ Mi) (hw : ∀ i y, wt i y ≠ 0 → y ∉ O) :
    Err K Q wt κ I O x u ≤ ∑ i, (leB K Q nb J T₁ (fun v => GG K Q v (u i)) (x i) + leB K Q nb J T₂ (hi K Q wt i) (u i))
      + (Fintype.card (ι ⊕ κ)) * (coB K Q nb J A₁ Oᶜ + coB K Q nb J I Wᶜ) := by
  classical
  let pA : (Sym2 (V × Fin b) → ℕ) → Prop := conT K T₁ A₁ Oᶜ
  let pB : (Sym2 (V × Fin b) → ℕ) → Prop := conT K T₂ I Wᶜ
  -- the two kinds of bad events, for each pair
  let ΨA : ι ⊕ κ → ι ⊕ κ → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞ :=
    fun c c' n _ => if c' = c then (if pA n then 1 else 0) else 1
  let ΨB : ι ⊕ κ → ι ⊕ κ → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞ :=
    fun c c' _ n' => if c' = c then (if pB n' then 1 else 0) else 1
  have pw : ∀ (a j : ι → Fin b) (Y : ι → V × Fin b), (∃ i, wt i (Y i).1 = 0) ∨
      PJ K (srcs κ (sp x a) (sp u j)) (srcs κ (sp u j) Y) (bad (bk b I) (bk b O) (sp u j) Y)
      ≤ ∑ c, (PJ K (srcs κ (sp x a) (sp u j)) (srcs κ (sp u j) Y) (fun n n' => ∏ c', ΨA c c' (n c') (n' c'))
        + PJ K (srcs κ (sp x a) (sp u j)) (srcs κ (sp u j) Y) (fun n n' => ∏ c', ΨB c c' (n c') (n' c'))) := fun a j Y => by
    by_cases hY : ∃ i, wt i (Y i).1 = 0
    · exact Or.inl hY
    push Not at hY
    right
    simp only [← PJ_add]
    rw [← PJ_sum]
    refine PJ_mono_w K fun n n' hn hn' hwn hwn' => ?_
    unfold bad
    by_cases h : JCut (touch (bk b I)) (touch (bk b O)ᶜ) (srcs κ (sp u j) Y) (n + n')
    · rw [ite_eq_left h]; exact zero_le
    rw [ite_eq_right h]
    unfold JCut at h
    push Not at h
    obtain ⟨c, hc⟩ := h
    have eA : ∏ c', ΨA c c' (n c') (n' c') = if pA (n c) then 1 else 0 := by
      rw [prod_eq_single c (fun c' _ k => ite_eq_right k) fun k => absurd (mem_univ c) k]; exact ite_eq_left rfl
    have eB : ∏ c', ΨB c c' (n c') (n' c') = if pB (n' c) then 1 else 0 := by
      rw [prod_eq_single c (fun c' _ k => ite_eq_right k) fun k => absurd (mem_univ c) k]; exact ite_eq_left rfl
    refine le_trans ?_ (single_le_sum (f := fun c => (∏ c', ΨA c c' (n c') (n' c')) + ∏ c', ΨB c c' (n c') (n' c'))
      (fun _ _ => zero_le) (mem_univ c))
    rw [eA, eB]
    by_cases qA : pA (n c)
    · rw [ite_eq_left qA]; exact le_self_add
    by_cases qB : pB (n' c)
    · rw [ite_eq_left qB]; exact le_add_self
    refine absurd ?_ hc
    rw [← hn' c]
    have sub : ∀ {P P' : Finset V}, P ⊆ P' → bk b P ⊆ bk b P' := fun h => product_subset_product h Subset.rfl
    refine cut_of_good (Mi := bk b Mi) (Mo := bk b Mo) (sub B.h1) (sub B.h2) (fun v hv => ?_) (fun v hv => ?_)
      (fun k => qA (far_path hN B.h3 B.h4 B.h5 (hwn c) k)) fun k => qB (near_path hN B.k1 B.k2 B.k3 B.k4 (hwn' c) k)
    · rw [hn c] at hv
      rcases c with i | k
      · by_contra hm
        have m1 : v ≠ (x i, a i) := fun k => hm (k ▸ mem_product.2 ⟨B.h1 (hx i), mem_univ _⟩)
        have m2 : v ≠ (u i, j i) := fun k => hm (k ▸ mem_product.2 ⟨(hu i).1, mem_univ _⟩)
        exact hv (by simp [srcs, dl, m1, m2])
      · exact absurd rfl hv
    · rw [hn' c] at hv
      rcases c with i | k
      · intro hm
        have m1 : v ≠ (u i, j i) := fun k => (hu i).2 (by rw [k] at hm; exact (mem_product.1 hm).1)
        have m2 : v ≠ Y i := fun k => hw i _ (hY i) (B.h2 (by rw [k] at hm; exact (mem_product.1 hm).1))
        exact hv (by simp [srcs, dl, m1, m2])
      · exact absurd rfl hv
  -- sum with the weights
  have tot : Err K Q wt κ I O x u ≤ ∑ c, ((∏ i, EU K Q (wt i) (x i) (u i) (ΨA c (Sum.inl i))) * (∏ k, P2 K 0 0 (ΨA c (Sum.inr k)))
      + (∏ i, EU K Q (wt i) (x i) (u i) (ΨB c (Sum.inl i))) * ∏ k, P2 K 0 0 (ΨB c (Sum.inr k))) := by
    rw [sum_congr rfl fun c _ => congrArg₂ (· + ·) (err_prod K Q wt x u (ΨA c)).symm (err_prod K Q wt x u (ΨB c)).symm]
    have ex : ∀ F : ι ⊕ κ → (ι → Fin b) → (ι → Fin b) → (ι → V × Fin b) → ℝ≥0∞,
        ∑ c, ∑ j, ∑ a, ∑ Y, F c j a Y = ∑ j, ∑ a, ∑ Y, ∑ c, F c j a Y := fun F => by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_comm
    have add3 : ∀ f g : (ι → Fin b) → (ι → Fin b) → (ι → V × Fin b) → ℝ≥0∞,
        (∑ j, ∑ a, ∑ Y, f j a Y) + ∑ j, ∑ a, ∑ Y, g j a Y = ∑ j, ∑ a, ∑ Y, (f j a Y + g j a Y) := fun f g => by
      simp only [sum_add_distrib]
    rw [sum_congr rfl fun c _ => add3 _ _, ex]
    unfold Err
    refine sum_le_sum fun j _ => sum_le_sum fun a _ => sum_le_sum fun Y _ => ?_
    rcases pw a j Y with ⟨i, h0⟩ | h
    · rw [prod_eq_zero (mem_univ i) (by rw [h0]; simp), zero_mul]; exact zero_le
    · refine (mul_le_mul_right h _).trans_eq ?_
      rw [mul_sum]
      exact sum_congr rfl fun c _ => mul_add _ _ _
  refine tot.trans ?_
  -- bounds for one pair
  have hh1 : ∀ i, hh K Q {u i} (fun _ => 1) = fun v => GG K Q v (u i) := fun i => by
    ext v; simp [hh]
  have bA : ∀ i, Pav K Q {u i} (fun _ => 1) (x i) (fun _ => pA)
      ≤ leB K Q nb J T₁ (fun v => GG K Q v (u i)) (x i) + coB K Q nb J A₁ Oᶜ := fun i => by
    rw [← hh1]; exact one_current hN _ _ B.h6 B.h7 (B.h3 (B.h1 (hx i)))
  have bB : ∀ i, Pav K Q univ (wt i) (u i) (fun _ => pB) ≤ leB K Q nb J T₂ (hi K Q wt i) (u i) + coB K Q nb J I Wᶜ :=
    fun i => one_current hN _ _ B.dis B.k6 (B.k5 _ (hu i).2)
  have one1 : ∀ i, EU K Q (wt i) (x i) (u i) (fun _ _ => 1) ≤ 1 := fun i => EU_one Q hK _ _ _
  have single : ∀ (i : ι) (Ψ : ι ⊕ κ → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) (r : ℝ≥0∞),
      EU K Q (wt i) (x i) (u i) (Ψ (Sum.inl i)) ≤ r → (∀ c, c ≠ Sum.inl i → Ψ c = fun _ _ => 1) →
      (∏ i, EU K Q (wt i) (x i) (u i) (Ψ (Sum.inl i))) * ∏ k, P2 K 0 0 (Ψ (Sum.inr k)) ≤ r := fun i Ψ r h1 h2 => by
    refine (mul_le_mul' ?_ (prod_le_one fun k _ => ?_)).trans_eq (mul_one r)
    · rw [← mul_prod_erase univ _ (mem_univ i)]
      refine (mul_le_mul' h1 (prod_le_one fun i' hi' => ?_)).trans_eq (mul_one r)
      rw [h2 (Sum.inl i') fun k => ne_of_mem_erase hi' (Sum.inl_injective k)]
      exact one1 i'
    · rw [h2 (Sum.inr k) (by simp)]; exact P2_one_le K 0 0
  have single' : ∀ (k : κ) (Ψ : ι ⊕ κ → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) (r : ℝ≥0∞),
      P2 K 0 0 (Ψ (Sum.inr k)) ≤ r → (∀ c, c ≠ Sum.inr k → Ψ c = fun _ _ => 1) →
      (∏ i, EU K Q (wt i) (x i) (u i) (Ψ (Sum.inl i))) * ∏ k, P2 K 0 0 (Ψ (Sum.inr k)) ≤ r := fun k Ψ r h1 h2 => by
    refine (mul_le_mul' (prod_le_one fun i _ => ?_) ?_).trans_eq (one_mul r)
    · rw [h2 (Sum.inl i) (by simp)]; exact one1 i
    · rw [← mul_prod_erase univ _ (mem_univ k)]
      refine (mul_le_mul' h1 (prod_le_one fun k' hk' => ?_)).trans_eq (mul_one r)
      rw [h2 (Sum.inr k') fun h => ne_of_mem_erase hk' (Sum.inr_injective h)]
      exact P2_one_le K 0 0
  have oA : ∀ c c', c' ≠ c → ΨA c c' = fun _ _ => 1 := fun c c' h => by
    funext n n'; exact ite_eq_right h
  have oB : ∀ c c', c' ≠ c → ΨB c c' = fun _ _ => 1 := fun c c' h => by
    funext n n'; exact ite_eq_right h
  have sA : ∀ c, ΨA c c = fun n _ => if pA n then 1 else 0 := fun c => by funext n n'; exact ite_eq_left rfl
  have sB : ∀ c, ΨB c c = fun _ n' => if pB n' then 1 else 0 := fun c => by funext n n'; exact ite_eq_left rfl
  rw [Fintype.sum_sum_type]
  have t1 : ∀ i, (∏ i', EU K Q (wt i') (x i') (u i') (ΨA (Sum.inl i) (Sum.inl i'))) * (∏ k, P2 K 0 0 (ΨA (Sum.inl i) (Sum.inr k)))
      + (∏ i', EU K Q (wt i') (x i') (u i') (ΨB (Sum.inl i) (Sum.inl i'))) * (∏ k, P2 K 0 0 (ΨB (Sum.inl i) (Sum.inr k)))
      ≤ (leB K Q nb J T₁ (fun v => GG K Q v (u i)) (x i) + leB K Q nb J T₂ (hi K Q wt i) (u i))
        + (coB K Q nb J A₁ Oᶜ + coB K Q nb J I Wᶜ) := fun i => by
    refine (add_le_add
      (single i (ΨA (Sum.inl i)) (leB K Q nb J T₁ (fun v => GG K Q v (u i)) (x i) + coB K Q nb J A₁ Oᶜ) (by rw [sA]; exact (EU_fst Q hK _ _ _ pA).trans (bA i)) fun c h => oA _ c h)
      (single i (ΨB (Sum.inl i)) (leB K Q nb J T₂ (hi K Q wt i) (u i) + coB K Q nb J I Wᶜ) (by rw [sB]; exact (EU_snd Q hK _ _ _ pB).trans (bB i)) fun c h => oB _ c h)).trans_eq ?_
    ring
  have t2 : ∀ k, (∏ i', EU K Q (wt i') (x i') (u i') (ΨA (Sum.inr k) (Sum.inl i'))) * (∏ k', P2 K 0 0 (ΨA (Sum.inr k) (Sum.inr k')))
      + (∏ i', EU K Q (wt i') (x i') (u i') (ΨB (Sum.inr k) (Sum.inl i'))) * (∏ k', P2 K 0 0 (ΨB (Sum.inr k) (Sum.inr k')))
      ≤ coB K Q nb J A₁ Oᶜ + coB K Q nb J I Wᶜ := fun k =>
    add_le_add
      (single' k (ΨA (Sum.inr k)) (coB K Q nb J A₁ Oᶜ) (by rw [sA]; exact (P2_fst K _ _ pA).trans (sourceless Q hN B.h6 B.h7)) fun c h => oA _ c h)
      (single' k (ΨB (Sum.inr k)) (coB K Q nb J I Wᶜ) (by rw [sB]; exact (P2_snd K _ _ pB).trans (sourceless Q hN B.dis B.k6)) fun c h => oB _ c h)
  refine (add_le_add (sum_le_sum fun i _ => t1 i) (sum_le_sum fun k _ => t2 k)).trans_eq ?_
  rw [sum_add_distrib, sum_const, sum_const, card_univ, card_univ, Fintype.card_sum, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-! ## Replacing 1 by `N` -/

/-- `N_i = ∑_u c(u) I_u` for one pair. -/
noncomputable def N1 (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0) (c : V → ℝ≥0∞) (x : V) (i : Fin b) (n n' : Sym2 (V × Fin b) → ℕ) :
    ℝ≥0∞ := ∑ u, c u * II Q x u i n n'

/-- `(t - 1)²`, for `t ≥ 0`. -/
noncomputable def sqd (t : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal ((t.toReal - 1) ^ 2)

lemma II_ne_top (x u : V) (i : Fin b) (n n' : Sym2 (V × Fin b) → ℕ) : II Q x u i n n' ≠ ∞ := by
  classical
  refine ENNReal.sum_ne_top.2 fun j _ => ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top b) (ENNReal.pow_ne_top ENNReal.coe_ne_top)) ?_
  split_ifs <;> simp

lemma sq_sqd {t : ℝ≥0∞} (ht : t ≠ ∞) : t ^ 2 + 1 = sqd t + 2 * t := by
  unfold sqd
  lift t to ℝ≥0 using ht with r
  rw [ENNReal.coe_toReal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow r.coe_nonneg, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by positivity) zero_le_one, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

lemma Eav_add (w : V → ℝ≥0) (x : V) (Ψ Ψ' : Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) :
    Eav K Q univ w x (fun i n n' => Ψ i n n' + Ψ' i n n') = Eav K Q univ w x Ψ + Eav K Q univ w x Ψ' := by
  have h := Eav_sum K Q univ w (univ : Finset Bool) (fun _ => 1) x fun k => if k then Ψ else Ψ'
  simpa using h

lemma Eav_mulc (w : V → ℝ≥0) (x : V) (r : ℝ≥0∞) (Ψ : Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) :
    Eav K Q univ w x (fun i n n' => r * Ψ i n n') = r * Eav K Q univ w x Ψ := by
  have h := Eav_sum K Q univ w (univ : Finset Unit) (fun _ => r) x fun _ => Ψ
  simpa using h

lemma Eav_one (w : V → ℝ≥0) (x : V) (h0 : hh K Q univ w x ≠ 0) : Eav K Q univ w x (fun _ _ _ => 1) = 1 := by
  have h := EJ_prod K Q (fun _ : Unit => w) (κ := Empty) (fun _ => x) fun _ _ _ _ => 1
  simp only [univ_unique, prod_singleton] at h
  rw [← h]
  exact EJ_one (κ := Empty) fun _ => h0

/-- The mean of `N_i`. -/
lemma mean_one (hK : Exch K) (w : V → ℝ≥0) (x : V) {c : V → ℝ≥0∞}
    (h : ∑ u, c u * (GG K Q x u * hh K Q univ w u / hh K Q univ w x) = 1) : Eav K Q univ w x (N1 K Q c x) = 1 := by
  unfold N1
  rw [Eav_sum K Q univ w univ c x fun u => II Q x u, ← h]
  exact sum_congr rfl fun u _ => by rw [mean_I Q univ w hK x u]

/-- **The variance of the product** `N = ∏_i N_i` from the variances of the factors. -/
theorem var_joint (hK : Exch K) {c : ι → V → ℝ≥0∞} (hc : ∀ i u, c i u ≠ ∞) {x : ι → V} (h0 : ∀ i, hi K Q wt i (x i) ≠ 0)
    (hm : ∀ i, ∑ u, c i u * (GG K Q (x i) u * hi K Q wt i u / hi K Q wt i (x i)) = 1) {v : ℝ≥0∞}
    (hv : ∀ i, Eav K Q univ (wt i) (x i) (fun a n n' => sqd (N1 K Q (c i) (x i) a n n')) ≤ v) :
    EJ K Q wt (κ := κ) x (fun a n n' => sqd (NN Q c x a n n')) + 1 ≤ (1 + v) ^ Fintype.card ι := by
  have ft : ∀ i a n n', N1 K Q (c i) (x i) a n n' ≠ ∞ := fun i a n n' =>
    ENNReal.sum_ne_top.2 fun u _ => ENNReal.mul_ne_top (hc i u) (II_ne_top Q _ _ _ _ _)
  have m1 : EJ K Q wt (κ := κ) x (fun a n n' => NN Q c x a n n') = 1 := by
    have := EJ_prod K Q wt (κ := κ) x fun i => N1 K Q (c i) (x i)
    rw [prod_eq_one fun i _ => mean_one Q hK (wt i) (x i) (hm i)] at this
    exact this
  have m2 : EJ K Q wt (κ := κ) x (fun a n n' => NN Q c x a n n' ^ 2) ≤ (1 + v) ^ Fintype.card ι := by
    have := EJ_prod K Q wt (κ := κ) x fun i a n n' => N1 K Q (c i) (x i) a n n' ^ 2
    have e : (fun (a : ι → Fin b) (n n' : Fam V ι κ b) => NN Q c x a n n' ^ 2)
        = fun a n n' => ∏ i, N1 K Q (c i) (x i) (a i) (n (Sum.inl i)) (n' (Sum.inl i)) ^ 2 := by
      funext a n n'; exact (prod_pow _ _ _).symm
    rw [e, this]
    refine (prod_le_prod fun i _ => ?_).trans_eq (by rw [prod_const, card_univ])
    have h1 : Eav K Q univ (wt i) (x i) (fun a n n' => N1 K Q (c i) (x i) a n n' ^ 2 + 1)
        = Eav K Q univ (wt i) (x i) (fun a n n' => sqd (N1 K Q (c i) (x i) a n n') + 2 * N1 K Q (c i) (x i) a n n') := by
      congr 1; funext a n n'; exact sq_sqd (ft i a n n')
    rw [Eav_add, Eav_add, Eav_mulc, Eav_one Q (wt i) (x i) (h0 i)] at h1
    have h2 : Eav K Q univ (wt i) (x i) (fun a n n' => N1 K Q (c i) (x i) a n n') = 1 := mean_one Q hK (wt i) (x i) (hm i)
    rw [h2, mul_one] at h1
    refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 ?_
    rw [h1]
    calc _ ≤ v + 2 := add_le_add (hv i) le_rfl
      _ = _ := by rw [← one_add_one_eq_two]; ring
  have nt : ∀ (a : ι → Fin b) (n n' : Fam V ι κ b), NN Q c x a n n' ≠ ∞ := fun a n n' =>
    ENNReal.prod_ne_top (s := univ) (f := fun i => N1 K Q (c i) (x i) (a i) (n (Sum.inl i)) (n' (Sum.inl i)))
      fun i _ => ft i (a i) (n (Sum.inl i)) (n' (Sum.inl i))
  have h1 : EJ K Q wt (κ := κ) x (fun a n n' => NN Q c x a n n' ^ 2 + 1)
      = EJ K Q wt (κ := κ) x (fun a n n' => sqd (NN Q c x a n n') + 2 * NN Q c x a n n') := by
    congr 1; funext a n n'; exact sq_sqd (nt a n n')
  rw [EJ_add, EJ_add, EJ_mulc, EJ_one (κ := κ) (Q := Q) h0, m1, mul_one] at h1
  replace h1 := h1.trans (show _ = EJ K Q wt (κ := κ) x (fun a n n' => sqd (NN Q c x a n n')) + 1 + 1 by
    rw [add_assoc, one_add_one_eq_two])
  rw [← (ENNReal.add_left_inj ENNReal.one_ne_top).1 h1]
  exact m2

/-- `|t - 1| ≤ s/2 + (t-1)²/(2s)`, and what it gives for a product with a number in `[0,1]`. -/
lemma young {t e : ℝ≥0∞} (ht : t ≠ ∞) (he : e ≤ 1) {s : ℝ} (hs : 0 < s) :
    e ≤ t * e + (ENNReal.ofReal (s / 2) + ENNReal.ofReal (1 / (2 * s)) * sqd t) ∧
      t * e ≤ e + (ENNReal.ofReal (s / 2) + ENNReal.ofReal (1 / (2 * s)) * sqd t) := by
  have het : e ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top he
  lift t to ℝ≥0 using ht with r
  lift e to ℝ≥0 using het with q
  have hq : (q : ℝ) ≤ 1 := by exact_mod_cast he
  have y : |(r : ℝ) - 1| ≤ s / 2 + 1 / (2 * s) * ((r : ℝ) - 1) ^ 2 := by
    have : s / 2 + 1 / (2 * s) * ((r : ℝ) - 1) ^ 2 - |(r : ℝ) - 1| = (|(r : ℝ) - 1| - s) ^ 2 / (2 * s) := by
      rw [← sq_abs ((r : ℝ) - 1)]; field_simp; ring
    have h2 : 0 ≤ (|(r : ℝ) - 1| - s) ^ 2 / (2 * s) := by positivity
    linarith
  obtain ⟨y1, y2⟩ := abs_le.1 y
  have q0 := q.coe_nonneg
  have p0 : 0 ≤ s / 2 + 1 / (2 * s) * ((r : ℝ) - 1) ^ 2 := by positivity
  unfold sqd
  rw [ENNReal.coe_toReal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul r.coe_nonneg,
    ← ENNReal.ofReal_add (by positivity) p0, ← ENNReal.ofReal_add q0 p0]
  constructor <;> refine ENNReal.ofReal_le_ofReal ?_ <;> nlinarith

/-- **The mixing proposition on a finite graph**: `P^{x,h}[E ∩ F]` against `∑_u δ(u) P^{x,u}[E] P^{u,h}[F]`.  The error is the
Cauchy–Schwarz term, for each `s > 0`, and the bound of Step 2. -/
theorem mixing_finite (hK : Exch K) (hN : Near K Q nb J) {I Mi Mo O T₁ A₁ T₂ W : Finset V}
    (B : Boxes nb I Mi Mo O T₁ A₁ T₂ W) {E F : Fam V ι κ b → ℝ≥0∞}
    (hE : JOn (within (bk b I)) E) (hF : JOn (within (bk b Oᶜ)) F) (E1 : ∀ n, E n ≤ 1) (F1 : ∀ n, F n ≤ 1)
    {c : ι → V → ℝ≥0∞} (hc : ∀ i u, c i u ≠ ∞) (hcs : ∀ i u, c i u ≠ 0 → u ∈ Mo ∧ u ∉ Mi)
    {x : ι → V} (hx : ∀ i, x i ∈ I) (h0 : ∀ i, hi K Q wt i (x i) ≠ 0)
    (hm : ∀ i, ∑ u, c i u * (GG K Q (x i) u * hi K Q wt i u / hi K Q wt i (x i)) = 1)
    (hw : ∀ i y, wt i y ≠ 0 → y ∉ O) {v ε : ℝ≥0∞}
    (hv : EJ K Q wt (κ := κ) x (fun a n n' => sqd (NN Q c x a n n')) ≤ v)
    (hε : ∀ u : ι → V, (∀ i, u i ∈ Mo ∧ u i ∉ Mi) →
      ∑ i, (leB K Q nb J T₁ (fun v => GG K Q v (u i)) (x i) + leB K Q nb J T₂ (hi K Q wt i) (u i))
        + (Fintype.card (ι ⊕ κ)) * (coB K Q nb J A₁ Oᶜ + coB K Q nb J I Wᶜ) ≤ ε) {s : ℝ} (hs : 0 < s) :
    EJ K Q wt x (fun _ n _ => E n * F n) ≤ ∑ u : ι → V, del K Q wt c x u * (Pxu K Q κ x u E * Puh K Q wt κ u F)
        + (ENNReal.ofReal (s / 2) + ENNReal.ofReal (1 / (2 * s)) * v + ε) ∧
      ∑ u : ι → V, del K Q wt c x u * (Pxu K Q κ x u E * Puh K Q wt κ u F)
        ≤ EJ K Q wt x (fun _ n _ => E n * F n) + (ENNReal.ofReal (s / 2) + ENNReal.ofReal (1 / (2 * s)) * v + ε) := by
  have nt : ∀ (a : ι → Fin b) (n n' : Fam V ι κ b), NN Q c x a n n' ≠ ∞ := fun a n n' =>
    ENNReal.prod_ne_top fun i _ => ENNReal.sum_ne_top.2 fun u _ => ENNReal.mul_ne_top (hc i u) (II_ne_top Q _ _ _ _ _)
  have hcO : ∀ i u, c i u ≠ 0 → u ∈ O ∧ u ∉ I := fun i u h =>
    ⟨B.h4 (B.h3 (hcs i u h).1), fun k => (hcs i u h).2 (B.k2 (B.k1 k))⟩
  have a1 := step_one_le (κ := κ) (Q := Q) hK hE hF E1 F1 hx hcO hw
  have a2 := step_one_ge (κ := κ) (Q := Q) hK hE hF E1 F1 hx hcO hw
  -- the error of Step 1
  have err : ∑ u : ι → V, del K Q wt c x u * Err K Q wt κ I O x u ≤ ε := by
    calc _ ≤ ∑ u : ι → V, del K Q wt c x u * ε := sum_le_sum fun u _ => by
          by_cases h : ∀ i, c i (u i) ≠ 0
          · exact mul_le_mul_right ((err_le Q wt hK hN B hx (fun i => hcs i _ (h i)) hw).trans
              (hε u fun i => hcs i _ (h i))) _
          · push Not at h
            obtain ⟨i, hi0⟩ := h
            have : del K Q wt c x u = 0 := prod_eq_zero (mem_univ i) (by rw [hi0, zero_mul])
            rw [this, zero_mul, zero_mul]
      _ = ε := by rw [← sum_mul, del_sum hm, one_mul]
  -- the Cauchy–Schwarz term
  have cs : EJ K Q wt (κ := κ) x (fun a n n' => ENNReal.ofReal (s / 2) + ENNReal.ofReal (1 / (2 * s)) * sqd (NN Q c x a n n'))
      ≤ ENNReal.ofReal (s / 2) + ENNReal.ofReal (1 / (2 * s)) * v := by
    rw [EJ_add K Q wt x (fun _ _ _ => ENNReal.ofReal (s / 2)), EJ_mulc]
    refine add_le_add ?_ (mul_le_mul_right hv _)
    have := EJ_mulc K Q wt (κ := κ) x (ENNReal.ofReal (s / 2)) fun _ _ _ => 1
    simp only [mul_one, EJ_one (κ := κ) (Q := Q) h0] at this
    exact this.le
  have b1 : EJ K Q wt x (fun _ n (_ : Fam V ι κ b) => E n * F n) ≤ EJ K Q wt x (fun a n n' => NN Q c x a n n' * (E n * F n))
      + (ENNReal.ofReal (s / 2) + ENNReal.ofReal (1 / (2 * s)) * v) := by
    refine (EJ_mono K Q wt x fun a n n' => (young (nt a n n') (mul_le_one (E1 n) (F1 n)) hs).1).trans ?_
    rw [EJ_add]; exact add_le_add le_rfl cs
  have b2 : EJ K Q wt x (fun a n n' => NN Q c x a n n' * (E n * F n)) ≤ EJ K Q wt x (fun _ n (_ : Fam V ι κ b) => E n * F n)
      + (ENNReal.ofReal (s / 2) + ENNReal.ofReal (1 / (2 * s)) * v) := by
    refine (EJ_mono K Q wt x fun a n n' => (young (nt a n n') (mul_le_one (E1 n) (F1 n)) hs).2).trans ?_
    rw [EJ_add]; exact add_le_add le_rfl cs
  simp only [mul_add, sum_add_distrib] at a1
  constructor
  · refine (b1.trans (add_le_add (a1.trans (add_le_add le_rfl err)) le_rfl)).trans_eq ?_
    ring
  · refine (a2.trans (add_le_add b2 err)).trans_eq ?_
    ring

end

end DSTriviality.Current
