import FixedCoupling.RgBnd4
import FixedCoupling.RgClos2

/-!
# Reblocking on `ℤ⁴` and on the torus (T6 note, Lemma 6; `small_coupling_revised.tex`, (T6)(e))

`RgBnd4` proves Lemma 6 with the conclusion of Lemma 1 (c) as a hypothesis. Here this hypothesis is
discharged by `clos_lemma1c` and `clos_torus1c` (`RgClos2`), for `L ≥ 81` and `ξ = 1/625`.
* `Rg.bnd_lemma6_grid`, `Rg.bnd_lemma6_torus`: the four bounds;
* `Rg.bnd_lemma6_count_grid`, `Rg.bnd_lemma6_count_torus`: at most `3^(L⁴ |X|)` pairs `(Y, Z)`;
* `Rg.bnd_lemma6_sum_grid`, `Rg.bnd_lemma6_sum_torus`: the resulting bound of a sum over pairs.

Differences from the text: `0 ≤ ε`, `0 ≤ λ` are written out. The torus has `L M` blocks of side
`L^j` in each direction, with `M ≥ 4` (the text: `M ≥ L`, which is more). The sum bound is not a claim
of the lemma but the way it is used (Section 5 of the note).
-/

open Finset

namespace Rg

/-- The four bounds of Lemma 6 together. -/
theorem bnd_lemma6_all {α β' : Type*} [DecidableEq α] [DecidableEq β'] {G : SimpleGraph α}
    {H : SimpleGraph β'} {cl : α → β'} {ρ a ξ ε l : ℝ}
    (hc : bnd_Closure G cl ξ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (hε : 0 ≤ ε) (hl : 0 ≤ l) (hξ : 0 ≤ ξ) (hερ : ε ≤ ρ ^ (a * (1 + ξ)))
    (hlρ : l ≤ ρ ^ (32 * (a * (1 + ξ)))) {X : Finset β'} (hX : Conn H X) {Y Z : Finset α}
    (hZ : Z ⊆ Y) (hY : Y.image cl = X) :
    ((comps G (Y \ Z)).card = 0 → ∀ k ≤ 16, k ≤ Z.card →
      bnd_F G ρ a ε l Y Z ≤ ε ^ k * wt H ρ X ^ (a * (1 + ξ))) ∧
    (1 ≤ (comps G (Y \ Z)).card → bnd_F G ρ a ε l Y Z ≤ l * wt H ρ X ^ (a * (1 + ξ))) ∧
    (1 ≤ (comps G (Y \ Z)).card → 1 ≤ Z.card →
      bnd_F G ρ a ε l Y Z ≤ ρ ^ (-(a * (1 + ξ))) * ε * l * wt H ρ X ^ (a * (1 + ξ))) ∧
    (2 ≤ (comps G (Y \ Z)).card →
      bnd_F G ρ a ε l Y Z ≤ l ^ (3 / 2 : ℝ) * wt H ρ X ^ (a * (1 + ξ))) := by
  subst hY
  exact ⟨fun h k hk hk' => bnd_lemma6_none hc hρ hρ1 ha hε hl hξ hερ hZ hX h hk' hk,
    fun h => bnd_lemma6_one hc hρ hρ1 ha hε hl hξ hερ hlρ hZ hX h,
    fun h h' => bnd_lemma6_one_Z hc hρ hρ1 ha hε hl hξ hερ hlρ hZ hX h h',
    fun h => bnd_lemma6_two hc hρ hρ1 ha hε hl hξ hερ hlρ hZ hX h⟩

/-! ### `ℤ⁴` -/

theorem bnd_closure_grid {L : ℕ} (hL : 81 ≤ L) : bnd_Closure grid (up L) (1 / 625) :=
  fun S hS => clos_lemma1c L hL S hS

/-- **Lemma 6 on `ℤ⁴`.** -/
theorem bnd_lemma6_grid {L : ℕ} (hL : 81 ≤ L) {ρ a ε l : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (ha : 0 < a) (hε : 0 ≤ ε) (hl : 0 ≤ l) (hερ : ε ≤ ρ ^ (a * (1 + 1 / 625)))
    (hlρ : l ≤ ρ ^ (32 * (a * (1 + 1 / 625)))) {X Y Z : Finset (Fin 4 → ℤ)} (hX : Conn grid X)
    (hZ : Z ⊆ Y) (hY : clos L Y = X) :
    ((comps grid (Y \ Z)).card = 0 → ∀ k ≤ 16, k ≤ Z.card →
      bnd_F grid ρ a ε l Y Z ≤ ε ^ k * wt grid ρ X ^ (a * (1 + 1 / 625))) ∧
    (1 ≤ (comps grid (Y \ Z)).card →
      bnd_F grid ρ a ε l Y Z ≤ l * wt grid ρ X ^ (a * (1 + 1 / 625))) ∧
    (1 ≤ (comps grid (Y \ Z)).card → 1 ≤ Z.card → bnd_F grid ρ a ε l Y Z ≤
      ρ ^ (-(a * (1 + 1 / 625))) * ε * l * wt grid ρ X ^ (a * (1 + 1 / 625))) ∧
    (2 ≤ (comps grid (Y \ Z)).card →
      bnd_F grid ρ a ε l Y Z ≤ l ^ (3 / 2 : ℝ) * wt grid ρ X ^ (a * (1 + 1 / 625))) :=
  bnd_lemma6_all (bnd_closure_grid hL) hρ hρ1 ha hε hl (by norm_num) hερ hlρ hX hZ hY

/-- The blocks of `ℤ⁴` whose block of the next scale lies in `X`. -/
def bnd_pre (L : ℕ) (X : Finset (Fin 4 → ℤ)) : Finset (Fin 4 → ℤ) :=
  X.biUnion fun y => Fintype.piFinset fun i => Ico ((L : ℤ) * y i) (L * y i + L)

theorem bnd_mem_pre {L : ℕ} (hL : 0 < L) {X : Finset (Fin 4 → ℤ)} {x : Fin 4 → ℤ}
    (h : up L x ∈ X) : x ∈ bnd_pre L X := by
  refine mem_biUnion.2 ⟨_, h, Fintype.mem_piFinset.2 fun i => mem_Ico.2 ?_⟩
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have h1 := Int.emod_add_mul_ediv (x i) L
  have h2 := Int.emod_nonneg (x i) hL'.ne'
  have h3 := Int.emod_lt_of_pos (x i) hL'
  simp only [up]
  constructor <;> linarith

theorem bnd_card_pre (L : ℕ) (X : Finset (Fin 4 → ℤ)) : (bnd_pre L X).card ≤ L ^ 4 * X.card := by
  rw [mul_comm]
  refine card_biUnion_le_card_mul _ _ _ fun y _ => le_of_eq ?_
  rw [Fintype.card_piFinset]
  simp

/-- **Lemma 6 on `ℤ⁴`, number of pairs.** -/
theorem bnd_lemma6_count_grid {L : ℕ} (hL : 0 < L) (X : Finset (Fin 4 → ℤ)) :
    {p : Finset (Fin 4 → ℤ) × Finset (Fin 4 → ℤ) | p.2 ⊆ p.1 ∧ clos L p.1 = X}.Finite ∧
    {p : Finset (Fin 4 → ℤ) × Finset (Fin 4 → ℤ) | p.2 ⊆ p.1 ∧ clos L p.1 = X}.ncard ≤
      3 ^ (L ^ 4 * X.card) :=
  bnd_lemma6_count (up L) (fun _ h => bnd_mem_pre hL h) (bnd_card_pre L X)

/-- The sum over a family of pairs on `ℤ⁴`; see `bnd_lemma6_sum`. -/
theorem bnd_lemma6_sum_grid {L : ℕ} (hL : 0 < L) {ρ a b c ε l C E M : ℝ} (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hE : 1 ≤ E) (hCE : 3 ^ (L ^ 4) * C ≤ E) (hEρ : E ≤ ρ ^ (-c)) (hM : 0 ≤ M)
    {X : Finset (Fin 4 → ℤ)} (hX : Conn grid X)
    (T : Finset (Finset (Fin 4 → ℤ) × Finset (Fin 4 → ℤ)))
    (hT : ∀ p ∈ T, p.2 ⊆ p.1 ∧ clos L p.1 = X)
    (hF : ∀ p ∈ T, bnd_F grid ρ a ε l p.1 p.2 ≤ M * wt grid ρ X ^ b) :
    ∑ p ∈ T, C ^ X.card * bnd_F grid ρ a ε l p.1 p.2 ≤ E ^ 16 * M * wt grid ρ X ^ (b - c) :=
  bnd_lemma6_sum (up L) (fun _ h => bnd_mem_pre hL h) (bnd_card_pre L X) hρ hC hE hCE hEρ hM hX T
    hT hF

/-! ### The torus -/

section torus
variable {L M : ℕ} [NeZero L] [NeZero M]

theorem bnd_closure_torus (hM : 4 ≤ M) (hL : 81 ≤ L) :
    bnd_Closure (clos_torus (L * M)) (fun x i => clos_tu L M (x i)) (1 / 625) :=
  fun S hS => clos_torus1c L M hM hL S hS

/-- **Lemma 6 on the torus.** -/
theorem bnd_lemma6_torus (hM : 4 ≤ M) (hL : 81 ≤ L) {ρ a ε l : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (ha : 0 < a) (hε : 0 ≤ ε) (hl : 0 ≤ l) (hερ : ε ≤ ρ ^ (a * (1 + 1 / 625)))
    (hlρ : l ≤ ρ ^ (32 * (a * (1 + 1 / 625)))) {X : Finset (Fin 4 → ZMod M)}
    {Y Z : Finset (Fin 4 → ZMod (L * M))} (hX : Conn (clos_torus M) X)
    (hZ : Z ⊆ Y) (hY : clos_tcl L M Y = X) :
    ((comps (clos_torus (L * M)) (Y \ Z)).card = 0 → ∀ k ≤ 16, k ≤ Z.card →
      bnd_F (clos_torus (L * M)) ρ a ε l Y Z ≤
        ε ^ k * wt (clos_torus M) ρ X ^ (a * (1 + 1 / 625))) ∧
    (1 ≤ (comps (clos_torus (L * M)) (Y \ Z)).card →
      bnd_F (clos_torus (L * M)) ρ a ε l Y Z ≤
        l * wt (clos_torus M) ρ X ^ (a * (1 + 1 / 625))) ∧
    (1 ≤ (comps (clos_torus (L * M)) (Y \ Z)).card → 1 ≤ Z.card →
      bnd_F (clos_torus (L * M)) ρ a ε l Y Z ≤
        ρ ^ (-(a * (1 + 1 / 625))) * ε * l * wt (clos_torus M) ρ X ^ (a * (1 + 1 / 625))) ∧
    (2 ≤ (comps (clos_torus (L * M)) (Y \ Z)).card →
      bnd_F (clos_torus (L * M)) ρ a ε l Y Z ≤
        l ^ (3 / 2 : ℝ) * wt (clos_torus M) ρ X ^ (a * (1 + 1 / 625))) :=
  bnd_lemma6_all (bnd_closure_torus hM hL) hρ hρ1 ha hε hl (by norm_num) hερ hlρ hX hZ hY

theorem bnd_fibre_torus (e : ZMod M) :
    (univ.filter fun x : ZMod (L * M) => clos_tu L M x = e).card ≤ L := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  calc _ ≤ (range L).card := by
        refine card_le_card_of_injOn (fun x => x.val % L)
          (fun x _ => by simpa using Nat.mod_lt _ hL) ?_
        intro x hx y hy hxy
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
        have hlt : ∀ z : ZMod (L * M), z.val / L < M := fun z =>
          Nat.div_lt_of_lt_mul (ZMod.val_lt z)
        have h1 : x.val / L = y.val / L := by
          have h2 := congrArg ZMod.val (hx.trans hy.symm)
          simpa [clos_tu, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt _)] using h2
        apply ZMod.val_injective
        rw [← Nat.mod_add_div x.val L, ← Nat.mod_add_div y.val L, h1]
        simp only at hxy
        rw [hxy]
    _ = L := card_range L

/-- The block of the next scale that contains `x`, on the torus. -/
def bnd_tup (L M : ℕ) (x : Fin 4 → ZMod (L * M)) : Fin 4 → ZMod M := fun i => clos_tu L M (x i)

omit [NeZero L] [NeZero M] in
theorem bnd_tcl_eq (Y : Finset (Fin 4 → ZMod (L * M))) :
    clos_tcl L M Y = Y.image (bnd_tup L M) := rfl

/-- The blocks of the torus whose block of the next scale lies in `X`. -/
def bnd_tpre (L M : ℕ) [NeZero L] [NeZero M] (X : Finset (Fin 4 → ZMod M)) :
    Finset (Fin 4 → ZMod (L * M)) :=
  X.biUnion fun y => Fintype.piFinset fun i => univ.filter fun x => clos_tu L M x = y i

theorem bnd_card_tpre (X : Finset (Fin 4 → ZMod M)) :
    (bnd_tpre L M X).card ≤ L ^ 4 * X.card := by
  rw [mul_comm (L ^ 4)]
  refine card_biUnion_le_card_mul _ _ _ fun y _ => ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_prod fun i _ => bnd_fibre_torus (y i)).trans (le_of_eq ?_)
  simp

theorem bnd_mem_tpre {X : Finset (Fin 4 → ZMod M)} {x : Fin 4 → ZMod (L * M)}
    (h : bnd_tup L M x ∈ X) : x ∈ bnd_tpre L M X :=
  mem_biUnion.2 ⟨_, h, Fintype.mem_piFinset.2 fun _ =>
    mem_filter.2 ⟨mem_univ _, rfl⟩⟩

/-- **Lemma 6 on the torus, number of pairs.** -/
theorem bnd_lemma6_count_torus (X : Finset (Fin 4 → ZMod M)) :
    {p : Finset (Fin 4 → ZMod (L * M)) × Finset (Fin 4 → ZMod (L * M)) |
      p.2 ⊆ p.1 ∧ clos_tcl L M p.1 = X}.ncard ≤ 3 ^ (L ^ 4 * X.card) := by
  simp only [bnd_tcl_eq]
  exact (bnd_lemma6_count (bnd_tup L M) (P := bnd_tpre L M X) (fun _ h => bnd_mem_tpre h)
    (bnd_card_tpre X)).2

/-- The sum over a family of pairs on the torus; see `bnd_lemma6_sum`. -/
theorem bnd_lemma6_sum_torus {ρ a b c ε l C E B : ℝ} (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hE : 1 ≤ E) (hCE : 3 ^ (L ^ 4) * C ≤ E) (hEρ : E ≤ ρ ^ (-c)) (hB : 0 ≤ B)
    {X : Finset (Fin 4 → ZMod M)} (hX : Conn (clos_torus M) X)
    (T : Finset (Finset (Fin 4 → ZMod (L * M)) × Finset (Fin 4 → ZMod (L * M))))
    (hT : ∀ p ∈ T, p.2 ⊆ p.1 ∧ clos_tcl L M p.1 = X)
    (hF : ∀ p ∈ T, bnd_F (clos_torus (L * M)) ρ a ε l p.1 p.2 ≤
      B * wt (clos_torus M) ρ X ^ b) :
    ∑ p ∈ T, C ^ X.card * bnd_F (clos_torus (L * M)) ρ a ε l p.1 p.2 ≤
      E ^ 16 * B * wt (clos_torus M) ρ X ^ (b - c) := by
  simp only [bnd_tcl_eq] at hT
  exact bnd_lemma6_sum (bnd_tup L M) (P := bnd_tpre L M X) (fun _ h => bnd_mem_tpre h)
    (bnd_card_tpre X) hρ hC hE hCE hEρ hB hX T hT hF

end torus

end Rg
