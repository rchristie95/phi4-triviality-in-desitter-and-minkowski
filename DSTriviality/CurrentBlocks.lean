import DSTriviality.Backbone

/-!
# From spins to sites: the factors `2J`, `4J²` and `8J²`

A site `x ∈ V` carries a block of `b` spins `(x, i)`, and `φ_x = Q ∑_i σ_{x,i}`.  Spins of different sites have a coupling of at
most `2 J Q²`, and none unless the sites are neighbours.  Couplings inside a block are arbitrary.

* `switch_surgery`: the lemma "Switching with a surgery" of `sphere_paper.tex`.
* `coarse_sites`: the lemma "Coarse connections", with `8 J²`.
* `back_sites_one`, `back_sites_two`: part (a) of the lemma "Backbone", with `2J` and `4J²`, for averaged far sources.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

/-! ## Switching with a surgery, normalised -/

section
variable {S : Type*} [Fintype S] [DecidableEq S] (K : Sym2 S → ℝ≥0)

/-- The probability law of two independent currents with sources `A` and `C`: expectation of `Ψ`. -/
noncomputable def P2 (A C : S → ZMod 2) (Ψ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  pr inc K A C Ψ / (Z inc K ∅ A * Z inc K ∅ C)

lemma cr_P2 (A C : S → ZMod 2) {Ψ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞} (h : ∀ n n', Ψ n n' ≤ 1) :
    cr K A * cr K C * P2 K A C Ψ = pr inc K A C Ψ / (Z inc K ∅ 0 * Z inc K ∅ 0) := by
  have z0 := Z_pos inc K ∅
  have zt := Z_ne_top inc K ∅
  have tot : pr inc K A C Ψ ≤ Z inc K ∅ A * Z inc K ∅ C := by
    rw [← pr_off]
    exact pr_mono inc K _ _ fun n n' => (h n n').trans_eq (by simp [off])
  unfold cr P2
  by_cases ha : Z inc K ∅ A * Z inc K ∅ C = 0
  · have h0 : pr inc K A C Ψ = 0 := nonpos_iff_eq_zero.1 (ha ▸ tot)
    rw [h0, ENNReal.zero_div, ENNReal.zero_div, mul_zero]
  · have hb : Z inc K ∅ A * Z inc K ∅ C ≠ ∞ := ENNReal.mul_ne_top (zt A) (zt C)
    rw [← ENNReal.mul_div_mul_comm (Or.inl z0) (Or.inl (zt 0))]
    set x := Z inc K ∅ A * Z inc K ∅ C
    simp only [div_eq_mul_inv]
    calc _ = pr inc K A C Ψ * (Z inc K ∅ 0 * Z inc K ∅ 0)⁻¹ * (x * x⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel ha hb, mul_one]

lemma cr_zero : cr K 0 = 1 := ENNReal.div_self (Z_pos inc K ∅) (Z_ne_top inc K ∅ 0)

lemma add_mid (X U Y : S) : (dl X + dl Y : S → ZMod 2) + (dl U + dl Y) = dl X + dl U := by
  rw [add_comm (dl U), ← add_assoc, add_assoc (dl X), two, add_zero]

/-- Edges that touch `T`, and edges with both ends in `T`. -/
def touch (T : Finset S) : Finset (Sym2 S) := {e | ∃ v ∈ T, v ∈ e}
def within (T : Finset S) : Finset (Sym2 S) := {e | ∀ v ∈ e, v ∈ T}

lemma within_touch (T : Finset S) : within T ⊆ touch T := fun e he => by
  have h := (mem_filter.1 he).2
  induction e using Sym2.ind with
  | _ a b => exact mem_filter.2 ⟨mem_univ _, a, h a (Sym2.mem_mk_left _ _), Sym2.mem_mk_left _ _⟩

lemma On.mono {P P' : Finset (Sym2 S)} (h : P ⊆ P') {φ : (Sym2 S → ℕ) → ℝ≥0∞} (hφ : On P φ) : On P' φ :=
  fun n k hk => hφ n k fun e he => hk e (h he)

open Classical in
/-- **Switching with a surgery** (`lem:switch`, first identity).  `I` is the inner box, `O` the outer one, `E` reads edges within
`I`, `F` edges with both ends outside `O`.  The event `𝒢_{UY}` is `Cut`. -/
theorem switch_surgery (I O : Finset S) (X Y U : S) {E F : (Sym2 S → ℕ) → ℝ≥0∞} (hE : On (within I) E)
    (hF : On (within Oᶜ) F) (E1 : ∀ n, E n ≤ 1) (F1 : ∀ n, F n ≤ 1) :
    cr K (dl X + dl Y) * P2 K (dl X + dl Y) 0
        (fun n n' => E n * F n * if Cut inc (touch I) (touch Oᶜ) (dl U + dl Y) (n + n') then 1 else 0)
      = cr K (dl X + dl U) * cr K (dl U + dl Y) * P2 K (dl X + dl U) (dl U + dl Y)
        (fun n n' => E n * F n' * if Cut inc (touch I) (touch Oᶜ) (dl U + dl Y) (n + n') then 1 else 0) := by
  have i1 : ∀ m, (if Cut inc (touch I) (touch Oᶜ) (dl U + dl Y) m then (1:ℝ≥0∞) else 0) ≤ 1 := fun m => by
    split_ifs <;> simp
  have h := switch inc K (touch I) (touch Oᶜ) (dl X + dl Y) 0 (dl U + dl Y) (hE.mono (within_touch _))
    (hF.mono (within_touch _)) fun _ => 1
  simp only [mul_one, zero_add, add_mid] at h
  have h1 := cr_P2 K (dl X + dl Y) 0
    (Ψ := fun n n' => E n * F n * if Cut inc (touch I) (touch Oᶜ) (dl U + dl Y) (n + n') then 1 else 0)
    fun n n' => mul_le_one (mul_le_one (E1 _) (F1 _)) (i1 _)
  rw [cr_zero, mul_one] at h1
  rw [h1, h, cr_P2 K _ _ fun n n' => mul_le_one (mul_le_one (E1 _) (F1 _)) (i1 _)]

open Classical in
/-- The same for a pair of sourceless currents. -/
theorem switch_surgery_zero (I O : Finset S) {E F : (Sym2 S → ℕ) → ℝ≥0∞} (hE : On (within I) E)
    (hF : On (within Oᶜ) F) :
    P2 K 0 0 (fun n n' => E n * F n * if Cut inc (touch I) (touch Oᶜ) 0 (n + n') then 1 else 0)
      = P2 K 0 0 (fun n n' => E n * F n' * if Cut inc (touch I) (touch Oᶜ) 0 (n + n') then 1 else 0) := by
  have h := switch inc K (touch I) (touch Oᶜ) 0 0 0 (hE.mono (within_touch _)) (hF.mono (within_touch _)) fun _ => 1
  simp only [mul_one, add_zero] at h
  unfold P2; rw [h]

open Classical in
/-- `lem:switch`, second identity. -/
theorem switch_connected (X Y U : S) {h : (Sym2 S → ℕ) → ℝ≥0∞} (h1 : ∀ m, h m ≤ 1) :
    cr K (dl X + dl Y) * P2 K (dl X + dl Y) 0
        (fun n n' => h (n + n') * if con (pos univ (n + n')) U X then 1 else 0)
      = cr K (dl X + dl U) * cr K (dl U + dl Y) * P2 K (dl X + dl U) (dl U + dl Y) (fun n n' => h (n + n')) := by
  have a := cr_P2 K (dl X + dl Y) 0 (Ψ := fun n n' => h (n + n') * if con (pos univ (n + n')) U X then 1 else 0)
    fun n n' => mul_le_one (h1 _) (by split_ifs <;> simp)
  rw [cr_zero, mul_one] at a
  rw [a, switch_con, cr_P2 K _ _ fun n n' => h1 _]

end

/-! ## Blocks -/

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0)

/-- `G(x, y) = ⟨φ_x φ_y⟩ = Q² ∑_{i,j} ⟨σ_{x,i} σ_{y,j}⟩`. -/
noncomputable def GG (x y : V) : ℝ≥0∞ := ∑ i, ∑ j, (Q : ℝ≥0∞) ^ 2 * cr K (dl (x, i) + dl (y, j))

/-- The spins of a set of sites. -/
abbrev bk (b : ℕ) (T : Finset V) : Finset (V × Fin b) := T ×ˢ univ

/-- Couplings between different sites: at most `2 J Q²` for neighbours, zero otherwise. -/
def Near (nb : V → V → Prop) (J : ℝ≥0) : Prop :=
  ∀ x y i j, x ≠ y → (nb x y → K s((x, i), (y, j)) ≤ 2 * J * Q ^ 2) ∧ (¬ nb x y → K s((x, i), (y, j)) = 0)

lemma mul4 (f g : Fin b → Fin b → ℝ≥0∞) :
    (∑ i, ∑ k, f i k) * (∑ k', ∑ j, g k' j) = ∑ i, ∑ k, ∑ k', ∑ j, f i k * g k' j := by
  simp only [sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by simp only [mul_sum]

lemma mul4' (f : Fin b → Fin b → ℝ≥0∞) (F : Fin b → Fin b → Fin b → Fin b → ℝ≥0∞) :
    (∑ i, ∑ k, f i k) * (∑ i, ∑ k, ∑ k', ∑ j, F i k k' j)
      = ∑ i, ∑ k, ∑ i', ∑ k', ∑ l, ∑ j, f i k * F i' k' l j := by
  simp only [sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by simp only [mul_sum]

variable {K Q} {nb : V → V → Prop} [DecidableRel nb] {J : ℝ≥0}

lemma compl_bk (T : Finset V) : (bk b T)ᶜ = bk b Tᶜ := by ext ⟨x, i⟩; simp

lemma near_le (hK : Near K Q nb J) {x y : V} (h : x ≠ y) (i j : Fin b) :
    (K s((x, i), (y, j)) : ℝ≥0∞) ≤ if nb x y then 2 * (J : ℝ≥0∞) * (Q : ℝ≥0∞) ^ 2 else 0 := by
  split_ifs with k
  · exact_mod_cast (hK x y i j h).1 k
  · rw [(hK x y i j h).2 k]; simp

open Classical in
/-- **Coarse connections** (`lem:coarse`): the probability that the blocks of `A` and `B` are connected in `(n+n')|_H` is at most
`8 J² ∑ [G(a,s) G(a',s') + G(a,s') G(a',s)]` over neighbours `a ∈ A`, `a' ∉ A` and `s ∈ B`, `s' ∉ B`. -/
theorem coarse_sites (hK : Near K Q nb J) {A B : Finset V} {H R : Finset (Sym2 (V × Fin b))} (hR : ∀ e ∈ R, e ∉ H)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, ∀ i j, s((x, i), (y, j)) ∉ H) (hd : Disjoint A B) :
    pr inc K 0 0 (fun n n' => off R n *
        if ∃ x ∈ bk b A, ∃ y ∈ bk b B, con (pos H (n + n')) x y then 1 else 0) / (Z inc K R 0 * Z inc K ∅ 0)
      ≤ 8 * J ^ 2 * ∑ a ∈ A, ∑ a' ∈ Aᶜ, ∑ s ∈ B, ∑ s' ∈ Bᶜ,
        if nb a a' ∧ nb s s' then GG K Q a s * GG K Q a' s' + GG K Q a s' * GG K Q a' s else 0 := by
  have h := coarse K (A := bk b A) (B := bk b B) hR
    (fun x hx y hy => hAB x.1 (mem_product.1 hx).1 y.1 (mem_product.1 hy).1 x.2 y.2)
    (disjoint_product.2 (Or.inl hd))
  refine h.trans ?_
  rw [compl_bk, compl_bk]
  simp only [sum_product]
  -- bring the sums over the spins inside
  have sw : ∀ (F : V → Fin b → V → Fin b → V → Fin b → V → Fin b → ℝ≥0∞),
      ∑ a ∈ A, ∑ i, ∑ a' ∈ Aᶜ, ∑ i', ∑ s ∈ B, ∑ j, ∑ s' ∈ Bᶜ, ∑ j', F a i a' i' s j s' j'
        = ∑ a ∈ A, ∑ a' ∈ Aᶜ, ∑ s ∈ B, ∑ s' ∈ Bᶜ, ∑ i, ∑ i', ∑ j, ∑ j', F a i a' i' s j s' j' := fun F => by
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a' _ => ?_
    have e1 : ∀ i, ∑ i', ∑ s ∈ B, ∑ j, ∑ s' ∈ Bᶜ, ∑ j', F a i a' i' s j s' j'
        = ∑ s ∈ B, ∑ s' ∈ Bᶜ, ∑ i', ∑ j, ∑ j', F a i a' i' s j s' j' := fun i => by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_congr rfl fun i' _ => sum_comm]
      rw [sum_comm]
    simp only [e1]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
  rw [sw fun a i a' i' s j s' j' => _, mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum]
  refine sum_le_sum fun a' ha' => ?_
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [mul_sum]
  refine sum_le_sum fun s' hs' => ?_
  have aa : a ≠ a' := fun k => mem_compl.1 ha' (k ▸ ha)
  have ss : s ≠ s' := fun k => mem_compl.1 hs' (k ▸ hs)
  by_cases hn : nb a a' ∧ nb s s'
  · rw [ite_eq_left hn]
    have g : ∀ x y x' y' : V, GG K Q x y * GG K Q x' y' = ∑ i, ∑ i', ∑ j, ∑ j',
        (Q:ℝ≥0∞) ^ 4 * (cr K (dl (x, i) + dl (y, j)) * cr K (dl (x', i') + dl (y', j'))) := fun x y x' y' => by
      unfold GG
      rw [sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
      rw [sum_mul_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun j' _ => by ring
    have g' : GG K Q a s' * GG K Q a' s = ∑ i, ∑ i', ∑ j, ∑ j',
        (Q:ℝ≥0∞) ^ 4 * (cr K (dl (a, i) + dl (s', j')) * cr K (dl (a', i') + dl (s, j))) := by
      rw [g]
      exact sum_congr rfl fun i _ => sum_congr rfl fun i' _ => sum_comm
    rw [g, g', ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i' _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun j' _ => ?_
    have k1 := near_le hK aa i i'
    have k2 := near_le hK ss j j'
    rw [ite_eq_left hn.1] at k1
    rw [ite_eq_left hn.2] at k2
    refine (mul_le_mul_left (mul_le_mul' k1 k2) _).trans_eq ?_
    ring
  · rw [ite_eq_right hn, mul_zero]
    refine (sum_eq_zero fun i _ => sum_eq_zero fun i' _ => sum_eq_zero fun j _ => sum_eq_zero fun j' _ => ?_).le
    rcases not_and_or.1 hn with k | k
    · rw [(hK a a' i i' aa).2 k]; simp
    · rw [(hK s s' j j' ss).2 k]; simp

/-! ## Averaged far sources -/

section
variable (K Q) (D : Finset V) (wt : V → ℝ≥0)

/-- `h(x) = ∑_{y ∈ D} G(x, y) w(y)`. -/
noncomputable def hh (x : V) : ℝ≥0∞ := ∑ y ∈ D, GG K Q x y * wt y

/-- The law `P^{x,D}` of a current whose far source is averaged over `D` with the weight `w`: probability of `ψ`, which may
depend on the source in the block of `x`. -/
noncomputable def Pav (x : V) (ψ : Fin b → (Sym2 (V × Fin b) → ℕ) → Prop) : ℝ≥0∞ :=
  (∑ y ∈ D, (wt y : ℝ≥0∞) * ∑ i, ∑ j, (Q : ℝ≥0∞) ^ 2 * cr K (dl (x, i) + dl (y, j))
    * (ZP K ∅ (dl (x, i) + dl (y, j)) (ψ i) / Z inc K ∅ (dl (x, i) + dl (y, j)))) / hh K Q D wt x

lemma ZP_le (R : Finset (Sym2 (V × Fin b))) (A : V × Fin b → ZMod 2) (ψ : (Sym2 (V × Fin b) → ℕ) → Prop) :
    ZP K R A ψ ≤ Z inc K R A := by
  classical
  unfold ZP Z
  refine tsum_le_tsum fun n => ?_
  split_ifs <;> simp

lemma cr_cond (A : V × Fin b → ZMod 2) (ψ : (Sym2 (V × Fin b) → ℕ) → Prop) :
    cr K A * (ZP K ∅ A ψ / Z inc K ∅ A) = ZP K ∅ A ψ / Z inc K ∅ 0 := by
  unfold cr
  by_cases h : Z inc K ∅ A = 0
  · have : ZP K ∅ A ψ = 0 := nonpos_iff_eq_zero.1 (h ▸ ZP_le K ∅ A ψ)
    rw [this, ENNReal.zero_div, ENNReal.zero_div, mul_zero]
  · simp only [div_eq_mul_inv]
    calc _ = ZP K ∅ A ψ * (Z inc K ∅ 0)⁻¹ * (Z inc K ∅ A * (Z inc K ∅ A)⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel h (Z_ne_top inc K ∅ A), mul_one]

/-- The law is normalised. -/
lemma Pav_one (x : V) (h0 : hh K Q D wt x ≠ 0) (h1 : hh K Q D wt x ≠ ∞) : Pav K Q D wt x (fun _ _ => True) = 1 := by
  unfold Pav
  have : (∑ y ∈ D, (wt y : ℝ≥0∞) * ∑ i, ∑ j, (Q : ℝ≥0∞) ^ 2 * cr K (dl (x, i) + dl (y, j))
      * (ZP K ∅ (dl (x, i) + dl (y, j)) (fun _ => True) / Z inc K ∅ (dl (x, i) + dl (y, j)))) = hh K Q D wt x := by
    unfold hh GG
    refine sum_congr rfl fun y _ => ?_
    rw [mul_comm]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_assoc, cr_cond, ZP_true]
    rfl
  rw [this, ENNReal.div_self h0 h1]

variable {K Q D wt} {nxt : V × Fin b → Finset (Sym2 (V × Fin b)) → Option (V × Fin b)} (hr : Rule nxt)

lemma ZP_union {α : Type*} [Fintype α] (R : Finset (Sym2 (V × Fin b))) (A : V × Fin b → ZMod 2)
    (ψ : α → (Sym2 (V × Fin b) → ℕ) → Prop) : ZP K R A (fun n => ∃ k, ψ k n) ≤ ∑ k, ZP K R A (ψ k) := by
  classical
  unfold ZP
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun n => ?_
  by_cases h : (∀ e ∈ R, n e = 0) ∧ src inc n = A
  · simp only [ite_eq_left h]
    rw [← mul_sum]
    refine mul_le_mul_right ?_ _
    by_cases k : ∃ k, ψ k n
    · obtain ⟨k0, hk⟩ := id k
      rw [ite_eq_left k]
      exact (ite_eq_left hk).symm.le.trans (single_le_sum (f := fun k => if ψ k n then (1:ℝ≥0∞) else 0)
        (fun _ _ => zero_le) (mem_univ k0))
    · rw [ite_eq_right k]; exact zero_le
  · simp only [ite_eq_right h, sum_const_zero, le_refl]

include hr

/-- **Backbone, part (a), one edge** (`lem:back`): the probability that the backbone uses an edge from the block of `v` to the
block of `v'`, in this direction, is at most `2 J G(x,v) h(v') / h(x)`. -/
theorem back_sites_one (hK : Near K Q nb J) (x : V) {v v' : V} (hv : v ≠ v') :
    Pav K Q D wt x (fun i n => ∃ k : Fin b × Fin b, Hit nxt (v, k.1) (v', k.2) (fun _ _ => True) ((x, i), ∅) n)
      ≤ (if nb v v' then 2 * (J : ℝ≥0∞) * GG K Q x v * hh K Q D wt v' else 0) / hh K Q D wt x := by
  unfold Pav
  refine ENNReal.div_le_div_right ?_ _
  have z0 := Z_pos inc K ∅
  have zt := Z_ne_top inc K ∅ 0
  have one : ∀ (y : V) (i j : Fin b), (Q : ℝ≥0∞) ^ 2 * cr K (dl (x, i) + dl (y, j)) * (ZP K ∅ (dl (x, i) + dl (y, j))
      (fun n => ∃ k : Fin b × Fin b, Hit nxt (v, k.1) (v', k.2) (fun _ _ => True) ((x, i), ∅) n)
        / Z inc K ∅ (dl (x, i) + dl (y, j)))
      ≤ ∑ k : Fin b × Fin b, (Q : ℝ≥0∞) ^ 2 * ((if nb v v' then 2 * (J : ℝ≥0∞) * (Q : ℝ≥0∞) ^ 2 else 0)
        * cr K (dl (x, i) + dl (v, k.1)) * cr K (dl (v', k.2) + dl (y, j))) := fun y i j => by
    rw [mul_assoc, cr_cond, ← mul_sum]
    refine mul_le_mul_right (ENNReal.div_le_of_le_mul ?_) _
    rw [sum_mul]
    refine (ZP_union ∅ _ _).trans (sum_le_sum fun k _ => (back_one hr K _ _ _ _).trans ?_)
    exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (near_le hK hv k.1 k.2) _) _) _
  by_cases hn : nb v v'
  · simp only [hn, ite_true] at one ⊢
    calc _ ≤ ∑ y ∈ D, (wt y : ℝ≥0∞) * ∑ i, ∑ j, ∑ k : Fin b × Fin b, (Q : ℝ≥0∞) ^ 2 * (2 * (J : ℝ≥0∞) * (Q : ℝ≥0∞) ^ 2
          * cr K (dl (x, i) + dl (v, k.1)) * cr K (dl (v', k.2) + dl (y, j))) :=
          sum_le_sum fun y _ => mul_le_mul_right (sum_le_sum fun i _ => sum_le_sum fun j _ => one y i j) _
      _ = ∑ y ∈ D, 2 * J * GG K Q x v * (GG K Q v' y * wt y) := by
          refine sum_congr rfl fun y _ => ?_
          have : ∑ i, ∑ j, ∑ k : Fin b × Fin b, (Q : ℝ≥0∞) ^ 2 * (2 * (J : ℝ≥0∞) * (Q : ℝ≥0∞) ^ 2
              * cr K (dl (x, i) + dl (v, k.1)) * cr K (dl (v', k.2) + dl (y, j)))
              = 2 * J * (GG K Q x v * GG K Q v' y) := by
            unfold GG
            rw [mul4]
            simp only [Fintype.sum_prod_type]
            rw [mul_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [sum_comm, mul_sum]
            refine sum_congr rfl fun k _ => ?_
            rw [sum_comm, mul_sum]
            refine sum_congr rfl fun k' _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun j _ => by ring
          rw [this]; ring
      _ = _ := by rw [← mul_sum]; rfl
  · simp only [hn, ite_false, zero_mul, mul_zero, sum_const_zero] at one ⊢
    exact (sum_eq_zero fun y _ => by
      rw [sum_eq_zero fun i _ => sum_eq_zero fun j _ => nonpos_iff_eq_zero.1 (one y i j), mul_zero]).le

/-- **Backbone, part (a), two edges**: first from `v` to `v'`, later from `u` to `u'`; at most
`4 J² G(x,v) G(v',u) h(u') / h(x)`. -/
theorem back_sites_two (hK : Near K Q nb J) (x : V) {v v' u u' : V} (hv : v ≠ v') (hu : u ≠ u') :
    Pav K Q D wt x (fun i n => ∃ k : (Fin b × Fin b) × (Fin b × Fin b),
        Hit nxt (v, k.1.1) (v', k.1.2) (Hit nxt (u, k.2.1) (u', k.2.2) fun _ _ => True) ((x, i), ∅) n)
      ≤ (if nb v v' ∧ nb u u' then 4 * (J : ℝ≥0∞) ^ 2 * GG K Q x v * GG K Q v' u * hh K Q D wt u' else 0) / hh K Q D wt x := by
  unfold Pav
  refine ENNReal.div_le_div_right ?_ _
  have one : ∀ (y : V) (i j : Fin b), (Q : ℝ≥0∞) ^ 2 * cr K (dl (x, i) + dl (y, j)) * (ZP K ∅ (dl (x, i) + dl (y, j))
      (fun n => ∃ k : (Fin b × Fin b) × (Fin b × Fin b),
        Hit nxt (v, k.1.1) (v', k.1.2) (Hit nxt (u, k.2.1) (u', k.2.2) fun _ _ => True) ((x, i), ∅) n)
        / Z inc K ∅ (dl (x, i) + dl (y, j)))
      ≤ ∑ k : (Fin b × Fin b) × (Fin b × Fin b), (Q : ℝ≥0∞) ^ 2 * ((if nb v v' then 2 * (J : ℝ≥0∞) * (Q : ℝ≥0∞) ^ 2 else 0)
        * (if nb u u' then 2 * (J : ℝ≥0∞) * (Q : ℝ≥0∞) ^ 2 else 0) * cr K (dl (x, i) + dl (v, k.1.1))
        * cr K (dl (v', k.1.2) + dl (u, k.2.1)) * cr K (dl (u', k.2.2) + dl (y, j))) := fun y i j => by
    rw [mul_assoc, cr_cond, ← mul_sum]
    refine mul_le_mul_right (ENNReal.div_le_of_le_mul ?_) _
    rw [sum_mul]
    refine (ZP_union ∅ _ _).trans (sum_le_sum fun k _ => (back_two hr K _ _ _ _ _ _).trans ?_)
    exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
      (mul_le_mul' (near_le hK hv k.1.1 k.1.2) (near_le hK hu k.2.1 k.2.2)) _) _) _) _
  by_cases hn : nb v v' ∧ nb u u'
  · simp only [hn.1, hn.2, and_self, ite_true] at one ⊢
    calc _ ≤ ∑ y ∈ D, (wt y : ℝ≥0∞) * ∑ i, ∑ j, ∑ k : (Fin b × Fin b) × (Fin b × Fin b), (Q : ℝ≥0∞) ^ 2 * (2 * (J : ℝ≥0∞) * (Q : ℝ≥0∞) ^ 2
          * (2 * (J : ℝ≥0∞) * (Q : ℝ≥0∞) ^ 2) * cr K (dl (x, i) + dl (v, k.1.1))
          * cr K (dl (v', k.1.2) + dl (u, k.2.1)) * cr K (dl (u', k.2.2) + dl (y, j))) :=
          sum_le_sum fun y _ => mul_le_mul_right (sum_le_sum fun i _ => sum_le_sum fun j _ => one y i j) _
      _ = ∑ y ∈ D, 4 * J ^ 2 * GG K Q x v * GG K Q v' u * (GG K Q u' y * wt y) := by
          refine sum_congr rfl fun y _ => ?_
          have : ∑ i, ∑ j, ∑ k : (Fin b × Fin b) × (Fin b × Fin b), (Q : ℝ≥0∞) ^ 2 * (2 * (J : ℝ≥0∞) * (Q : ℝ≥0∞) ^ 2
              * (2 * (J : ℝ≥0∞) * (Q : ℝ≥0∞) ^ 2) * cr K (dl (x, i) + dl (v, k.1.1))
              * cr K (dl (v', k.1.2) + dl (u, k.2.1)) * cr K (dl (u', k.2.2) + dl (y, j)))
              = 4 * J ^ 2 * (GG K Q x v * (GG K Q v' u * GG K Q u' y)) := by
            unfold GG
            rw [mul4, mul4' ]
            simp only [Fintype.sum_prod_type]
            rw [mul_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [sum_comm, mul_sum]
            refine sum_congr rfl fun k1 _ => ?_
            rw [sum_comm, mul_sum]
            refine sum_congr rfl fun k2 _ => ?_
            rw [sum_comm, mul_sum]
            refine sum_congr rfl fun k3 _ => ?_
            rw [sum_comm, mul_sum]
            refine sum_congr rfl fun k4 _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun j _ => by ring
          rw [this]; ring
      _ = _ := by rw [← mul_sum]; rfl
  · have : (if nb v v' then 2 * (J : ℝ≥0∞) * (Q : ℝ≥0∞) ^ 2 else 0) * (if nb u u' then 2 * (J : ℝ≥0∞) * (Q : ℝ≥0∞) ^ 2 else 0) = 0 := by
      rcases not_and_or.1 hn with k | k <;> simp [k]
    simp only [this, zero_mul, mul_zero, sum_const_zero] at one
    rw [ite_eq_right hn]
    exact (sum_eq_zero fun y _ => by
      rw [sum_eq_zero fun i _ => sum_eq_zero fun j _ => nonpos_iff_eq_zero.1 (one y i j), mul_zero]).le

end

end DSTriviality.Current
