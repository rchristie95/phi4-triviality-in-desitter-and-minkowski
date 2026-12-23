import DSTriviality.CurrentCluster

/-!
# The weighted number of connected sites: mean and second moment

Under the law `P^{x,h} ⊗ P^∅` with an averaged far source, let `I_u = ∑_j b Q² 1[(u,j) ↔ x]`.

* `mean_I`: `E[I_u] = G(x,u) h(u) / h(x)`.
* `mean_N`: a weighted average of the `I_u`, normalised as in `sphere_paper.tex`, has mean 1.
* `second_I`: `E[I_u I_v] ≤ (G(x,u) G(u,v) h(v) + G(x,v) G(v,u) h(u)) / h(x)`.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

/-! ## Relabelling the spins -/

section
variable {S : Type*} [Fintype S] [DecidableEq S] (K : Sym2 S → ℝ≥0)

/-- A permutation of the spins acts on the edges. -/
def pe (e : Equiv.Perm S) : Equiv.Perm (Sym2 S) where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv x := by rw [Sym2.map_map]; simp
  right_inv x := by rw [Sym2.map_map]; simp

lemma inc_pe (e : Equiv.Perm S) (f : Sym2 S) (x : S) : inc (pe e f) (e x) = inc f x := by
  induction f using Sym2.ind with
  | _ a b =>
    change inc s(e a, e b) (e x) = _
    simp [inc_mk, dl, Pi.single_apply]

lemma Z_pe (e : Equiv.Perm S) (hK : ∀ f, K (pe e f) = K f) (A : S → ZMod 2) :
    Z inc K ∅ A = Z inc K ∅ (fun x => A (e x)) := by
  unfold Z
  rw [← (Equiv.arrowCongr (pe e) (Equiv.refl ℕ)).tsum_eq]
  refine tsum_congr fun n => ?_
  set n' := Equiv.arrowCongr (pe e) (Equiv.refl ℕ) n
  have h : ∀ f, n' (pe e f) = n f := fun f => by simp [n', Equiv.arrowCongr]
  have hw : w K n' = w K n := by
    unfold w
    congr 1
    rw [← Equiv.prod_comp (pe e)]
    exact prod_congr rfl fun f _ => by rw [h, hK]
  have hs : ∀ x, src inc n' (e x) = src inc n x := fun x => by
    rw [src_apply, src_apply, ← Equiv.sum_comp (pe e)]
    exact sum_congr rfl fun f _ => by rw [h, inc_pe]
  have : src inc n' = A ↔ src inc n = fun x => A (e x) := by
    constructor
    · intro k; ext x; rw [← hs, k]
    · intro k; ext x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [hs, k]
  simp only [notMem_empty, false_implies, implies_true, true_and, this, hw]

lemma cr_pe (e : Equiv.Perm S) (hK : ∀ f, K (pe e f) = K f) (x y : S) :
    cr K (dl (e x) + dl (e y)) = cr K (dl x + dl y) := by
  unfold cr
  rw [Z_pe K e hK]
  congr 2
  ext z
  simp [dl, Pi.single_apply]

end

/-! ## Exchangeable blocks -/

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0)

/-- Permuting the spins of the blocks is a symmetry. -/
def Exch : Prop := ∀ (π : V → Equiv.Perm (Fin b)) x i y j, K s((x, π x i), (y, π y j)) = K s((x, i), (y, j))

/-- The permutation of all spins given by one of each block. -/
def bp (π : V → Equiv.Perm (Fin b)) : Equiv.Perm (V × Fin b) := Equiv.prodShear (Equiv.refl V) π

variable {K}

lemma cr_exch (hK : Exch K) (π : V → Equiv.Perm (Fin b)) (x y : V) (i j : Fin b) :
    cr K (dl (x, π x i) + dl (y, π y j)) = cr K (dl (x, i) + dl (y, j)) := by
  refine cr_pe K (bp π) (fun f => ?_) (x, i) (y, j)
  induction f using Sym2.ind with
  | _ a c => exact hK π a.1 a.2 c.1 c.2

variable (K) in
lemma GG_symm (x y : V) : GG K Q x y = GG K Q y x := by
  unfold GG
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [add_comm (dl (x, i))]

/-- `b Q² ∑_i ⟨σ_{x,i} σ_{u,j}⟩ = G(x,u)` for each `j`. -/
lemma row (hK : Exch K) (x u : V) (j : Fin b) :
    (b * Q ^ 2 : ℝ≥0∞) * ∑ i, cr K (dl (x, i) + dl (u, j)) = GG K Q x u := by
  have h : ∀ j', ∑ i, cr K (dl (x, i) + dl (u, j')) = ∑ i, cr K (dl (x, i) + dl (u, j)) := fun j' => by
    rw [← Equiv.sum_comp (Equiv.swap j j') fun i => cr K (dl (x, i) + dl (u, j'))]
    refine sum_congr rfl fun i _ => ?_
    have := cr_exch hK (fun _ => Equiv.swap j j') x u i j
    rwa [Equiv.swap_apply_left] at this
  unfold GG
  rw [sum_comm]
  simp only [← mul_sum, h]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

variable (K) (D : Finset V) (wt : V → ℝ≥0)

/-- `∑_Y w(y) ⟨σ_U σ_Y⟩`. -/
noncomputable def far (U : V × Fin b) : ℝ≥0∞ := ∑ y ∈ D, (wt y : ℝ≥0∞) * ∑ j, cr K (dl U + dl (y, j))

variable {K}

lemma far_row (hK : Exch K) (u : V) (j : Fin b) : (b * Q ^ 2 : ℝ≥0∞) * far K D wt (u, j) = hh K Q D wt u := by
  unfold far hh
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [GG_symm, ← row Q hK y u j]
  simp only [add_comm (dl (u, j))]
  ring

variable (K)

lemma far_sum (u : V) : ∑ j, (Q : ℝ≥0∞) ^ 2 * far K D wt (u, j) = hh K Q D wt u := by
  unfold far hh GG
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma out_sum {α : Type*} [Fintype α] (F : V → Fin b → Fin b → α → ℝ≥0∞) :
    ∑ y ∈ D, ∑ i, ∑ j', ∑ j, F y i j' j = ∑ j, ∑ y ∈ D, ∑ i, ∑ j', F y i j' j := by
  rw [sum_comm (s := univ) (t := D)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm (s := (univ : Finset α))]
  exact sum_congr rfl fun i _ => sum_comm

/-! ## Expectations -/

lemma P2_sum {α : Type*} (s : Finset α) (c : α → ℝ≥0∞) (A C : V × Fin b → ZMod 2)
    (Ψ : α → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) :
    P2 K A C (fun n n' => ∑ k ∈ s, c k * Ψ k n n') = ∑ k ∈ s, c k * P2 K A C (Ψ k) := by
  unfold P2
  rw [pr_fsum K s A C fun k n n' => c k * Ψ k n n']
  simp only [pr_mulc, div_eq_mul_inv, sum_mul, mul_assoc]

/-- The expectation under `P^{x,h} ⊗ P^∅`.  The function may depend on the source in the block of `x`. -/
noncomputable def Eav (x : V) (Ψ : Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ y ∈ D, (wt y : ℝ≥0∞) * ∑ i, ∑ j, (Q : ℝ≥0∞) ^ 2 * (cr K (dl (x, i) + dl (y, j))
    * P2 K (dl (x, i) + dl (y, j)) 0 (Ψ i))) / hh K Q D wt x

lemma Eav_sum {α : Type*} (s : Finset α) (c : α → ℝ≥0∞) (x : V)
    (Ψ : α → Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞) :
    Eav K Q D wt x (fun i n n' => ∑ k ∈ s, c k * Ψ k i n n') = ∑ k ∈ s, c k * Eav K Q D wt x (Ψ k) := by
  have e : ∀ (F : α → V → Fin b → Fin b → ℝ≥0∞), ∑ k ∈ s, ∑ y ∈ D, ∑ i, ∑ j, F k y i j
      = ∑ y ∈ D, ∑ i, ∑ j, ∑ k ∈ s, F k y i j := fun F => by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  unfold Eav
  simp only [P2_sum K s c, div_eq_mul_inv, mul_sum, sum_mul]
  rw [e]
  exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

open Classical in
/-- `I_u = ∑_j b Q² 1[(u,j) ↔ ∂n]`; the sources of `n` are connected (`src_con`), so the source in the block of `x` serves. -/
noncomputable def II (x u : V) (i : Fin b) (n n' : Sym2 (V × Fin b) → ℕ) : ℝ≥0∞ :=
  ∑ j, (b * Q ^ 2 : ℝ≥0∞) * if con (pos univ (n + n')) (u, j) (x, i) then 1 else 0

variable {K}

/-- **The mean**: `E[I_u] = G(x,u) h(u) / h(x)`. -/
theorem mean_I (hK : Exch K) (x u : V) :
    Eav K Q D wt x (II Q x u) = GG K Q x u * hh K Q D wt u / hh K Q D wt x := by
  classical
  unfold Eav
  congr 1
  have one : ∀ (y : V) (i j' : Fin b), cr K (dl (x, i) + dl (y, j')) * P2 K (dl (x, i) + dl (y, j')) 0 (II Q x u i)
      = ∑ j, (b * Q ^ 2 : ℝ≥0∞) * (cr K (dl (x, i) + dl (u, j)) * cr K (dl (u, j) + dl (y, j'))) := fun y i j' => by
    unfold II
    rw [P2_sum K univ (fun _ => (b * Q ^ 2 : ℝ≥0∞)) _ _ fun j n n' =>
      if con (pos univ (n + n')) (u, j) (x, i) then 1 else 0, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h := switch_connected K (x, i) (y, j') (u, j) (h := fun _ => 1) fun _ => le_rfl
    simp only [one_mul] at h
    rw [mul_left_comm, h]
    congr 1
    have h1 := cr_P2 K (dl (x, i) + dl (u, j)) (dl (u, j) + dl (y, j')) (Ψ := fun _ _ => 1) fun _ _ => le_rfl
    rw [h1, pr_one, mul_comm, mul_div_assoc, ENNReal.div_self, mul_one]
    · exact mul_ne_zero (Z_pos inc K ∅) (Z_pos inc K ∅)
    · exact ENNReal.mul_ne_top (Z_ne_top inc K ∅ 0) (Z_ne_top inc K ∅ 0)
  simp only [one]
  calc _ = ∑ j, ((b * Q ^ 2 : ℝ≥0∞) * ∑ i, cr K (dl (x, i) + dl (u, j))) * (Q ^ 2 * far K D wt (u, j)) := by
        unfold far
        simp only [mul_sum, sum_mul]
        rw [out_sum D fun y i j' j => _]
        refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun j' _ => sum_congr rfl fun i _ => by ring
    _ = _ := by simp only [row Q hK]; rw [← mul_sum, far_sum]

/-- **The mean of `N`**: weighted averages over the sets `𝒜 k`, `k ∈ 𝒦`, with `A_k = ∑_{u ∈ 𝒜 k} E[I_u]`, have mean 1. -/
theorem mean_N (hK : Exch K) (x : V) {ι : Type*} (𝒦 : Finset ι) (hne : 𝒦.Nonempty) (𝒜 : ι → Finset V) (A : ι → ℝ≥0∞)
    (hA : ∀ k, A k = ∑ u ∈ 𝒜 k, GG K Q x u * hh K Q D wt u / hh K Q D wt x) (h0 : ∀ k ∈ 𝒦, A k ≠ 0)
    (h1 : ∀ k ∈ 𝒦, A k ≠ ∞) :
    Eav K Q D wt x (fun i n n' => ∑ k ∈ 𝒦, ((𝒦.card : ℝ≥0∞)⁻¹ * (A k)⁻¹) * ∑ u ∈ 𝒜 k, 1 * II Q x u i n n') = 1 := by
  rw [Eav_sum K Q D wt 𝒦 (fun k => (𝒦.card : ℝ≥0∞)⁻¹ * (A k)⁻¹) x fun k i n n' => ∑ u ∈ 𝒜 k, 1 * II Q x u i n n']
  have : ∀ k ∈ 𝒦, ((𝒦.card : ℝ≥0∞)⁻¹ * (A k)⁻¹) * Eav K Q D wt x (fun i n n' => ∑ u ∈ 𝒜 k, 1 * II Q x u i n n')
      = (𝒦.card : ℝ≥0∞)⁻¹ := fun k hk => by
    rw [Eav_sum K Q D wt (𝒜 k) (fun _ => 1) x fun u i n n' => II Q x u i n n']
    simp only [one_mul]
    rw [sum_congr rfl fun u _ => mean_I Q D wt hK x u, ← hA, mul_assoc, ENNReal.inv_mul_cancel (h0 k hk) (h1 k hk), mul_one]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel]
  · exact_mod_cast hne.card_pos.ne'
  · exact ENNReal.natCast_ne_top _

/-- **The second moment**: `E[I_u I_v] ≤ (G(x,u) G(u,v) h(v) + G(x,v) G(v,u) h(u)) / h(x)`. -/
theorem second_I (hK : Exch K) (x u v : V) :
    Eav K Q D wt x (fun i n n' => II Q x u i n n' * II Q x v i n n')
      ≤ (GG K Q x u * GG K Q u v * hh K Q D wt v + GG K Q x v * GG K Q v u * hh K Q D wt u) / hh K Q D wt x := by
  classical
  unfold Eav
  refine ENNReal.div_le_div_right ?_ _
  set c : ℝ≥0∞ := b * Q ^ 2 with hc
  have one : ∀ (y : V) (i j' : Fin b), cr K (dl (x, i) + dl (y, j'))
        * P2 K (dl (x, i) + dl (y, j')) 0 (fun n n' => II Q x u i n n' * II Q x v i n n')
      ≤ ∑ k : Fin b × Fin b, c ^ 2 * (cr K (dl (x, i) + dl (u, k.1)) * cr K (dl (u, k.1) + dl (v, k.2))
          * cr K (dl (v, k.2) + dl (y, j')) + cr K (dl (x, i) + dl (v, k.2)) * cr K (dl (v, k.2) + dl (u, k.1))
          * cr K (dl (u, k.1) + dl (y, j'))) := fun y i j' => by
    have e : (fun n n' => II Q x u i n n' * II Q x v i n n') = fun n n' => ∑ k : Fin b × Fin b, c ^ 2 *
        if con (pos univ (n + n')) (u, k.1) (x, i) ∧ con (pos univ (n + n')) (v, k.2) (x, i) then 1 else 0 := by
      ext n n'
      unfold II
      rw [sum_mul_sum, ← sum_product', univ_product_univ]
      refine sum_congr rfl fun k _ => ?_
      by_cases h1 : con (pos univ (n + n')) (u, k.1) (x, i) <;>
        by_cases h2 : con (pos univ (n + n')) (v, k.2) (x, i) <;> simp [h1, h2, sq, hc]
    rw [e, P2_sum K univ (fun _ => c ^ 2) _ _ fun (k : Fin b × Fin b) n n' =>
      if con (pos univ (n + n')) (u, k.1) (x, i) ∧ con (pos univ (n + n')) (v, k.2) (x, i) then 1 else 0, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (two_conn K _ _ _ _) _
  refine (sum_le_sum fun y _ => mul_le_mul_right (sum_le_sum fun i _ => sum_le_sum fun j' _ =>
    mul_le_mul_right (one y i j') _) _).trans (le_of_eq ?_)
  -- each of the two terms factorises
  have term : ∀ (u v : V), ∑ j, ∑ l, (c * ∑ i, cr K (dl (x, i) + dl (u, j)))
        * (Q ^ 2 * cr K (dl (u, j) + dl (v, l))) * (c * far K D wt (v, l))
      = GG K Q x u * GG K Q u v * hh K Q D wt v := fun u v => by
    simp only [hc, row Q hK, far_row Q D wt hK]
    simp only [← sum_mul, ← mul_sum]
    congr 2
    unfold GG
    simp only [mul_sum]
  have ex : ∀ (u v : V), ∑ y ∈ D, ∑ i, ∑ j', ∑ k : Fin b × Fin b, (wt y : ℝ≥0∞) * (Q ^ 2 * (c ^ 2 *
        (cr K (dl (x, i) + dl (u, k.1)) * cr K (dl (u, k.1) + dl (v, k.2)) * cr K (dl (v, k.2) + dl (y, j')))))
      = GG K Q x u * GG K Q u v * hh K Q D wt v := fun u v => by
    rw [← term, out_sum D fun y i j' (k : Fin b × Fin b) => _, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    unfold far
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j' _ => sum_congr rfl fun i _ => by ring
  rw [← ex u v, ← ex v u]
  simp only [mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j' _ => ?_
  rw [← (Equiv.prodComm (Fin b) (Fin b)).sum_comp fun k : Fin b × Fin b => (wt y : ℝ≥0∞) * (Q ^ 2 * (c ^ 2 *
        (cr K (dl (x, i) + dl (v, k.1)) * cr K (dl (v, k.1) + dl (u, k.2)) * cr K (dl (u, k.2) + dl (y, j'))))),
    ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  ring

end DSTriviality.Current
