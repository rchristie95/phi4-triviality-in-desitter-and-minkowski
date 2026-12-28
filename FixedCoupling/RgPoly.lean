import Mathlib

/-!
Polymers, as in `notes/t6_combinatorics.md`, Section 2. Blocks are the vertices of a graph `G`,
two blocks are joined if they touch. A polymer is a finite set of blocks.
-/

open Finset

namespace Rg

variable {α : Type*} [DecidableEq α]

/-- `X` is connected for touching (and not empty). -/
def Conn (G : SimpleGraph α) (X : Finset α) : Prop := (G.induce (X : Set α)).Connected

/-- No block of `Y` touches a block of `X` outside `Y`. -/
def Sep (G : SimpleGraph α) (X Y : Finset α) : Prop := ∀ x ∈ Y, ∀ y ∈ X, y ∉ Y → ¬ G.Adj x y

open Classical in
/-- The connected components of `X`. -/
noncomputable def comps (G : SimpleGraph α) (X : Finset α) : Finset (Finset α) :=
  X.powerset.filter fun Y => Conn G Y ∧ Sep G X Y

/-- Small: connected, with at most 16 blocks. -/
def Small (G : SimpleGraph α) (X : Finset α) : Prop := Conn G X ∧ X.card ≤ 16

/-- The weight `A(X)`: a factor `ρ ^ (|Y| - 16)₊` for each component `Y`. -/
noncomputable def wt (G : SimpleGraph α) (ρ : ℝ) (X : Finset α) : ℝ :=
  ∏ Y ∈ comps G X, ρ ^ (Y.card - 16)

/-- `K^[X]`: the product of `K` over the components of `X`. -/
noncomputable def ext (G : SimpleGraph α) {R : Type*} [CommMonoid R] (K : Finset α → R)
    (X : Finset α) : R := ∏ Y ∈ comps G X, K Y

/-- `(I ∘ K)(X) = ∑_{Y ⊆ X} I^{X \ Y} K^[Y]`. -/
noncomputable def circ (G : SimpleGraph α) {R : Type*} [CommSemiring R] (I : α → R)
    (K : Finset α → R) (X : Finset α) : R :=
  ∑ Y ∈ X.powerset, (∏ b ∈ X \ Y, I b) * ext G K Y

/-- Blocks of `ℤ⁴`: two blocks touch if their sup distance is one. -/
def grid : SimpleGraph (Fin 4 → ℤ) where
  Adj x y := x ≠ y ∧ ∀ i, |x i - y i| ≤ 1
  symm := ⟨fun x y h => ⟨h.1.symm, fun i => by rw [abs_sub_comm]; exact h.2 i⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- The block of the next scale that contains `x`. -/
def up (L : ℕ) (x : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => x i / (L : ℤ)

/-- The closure `X'`, counted in blocks of the next scale. -/
def clos (L : ℕ) (X : Finset (Fin 4 → ℤ)) : Finset (Fin 4 → ℤ) := X.image (up L)

end Rg
