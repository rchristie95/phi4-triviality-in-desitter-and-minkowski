module

public import Mathlib

/-!
# Statement: the wall formula for Ising spins, with random currents

Proposition `prop:wall` of the paper.  The lattice is `S ⊕ S`: the upper half `inl` and its mirror image `inr`.  The couplings `k` of the bonds are not negative and the same in both halves, and the only bonds
between the halves are the wall bonds `{inl u, inr u}`.  `WallIsing` says that the two-point function of the upper half alone is the one of the whole lattice, minus its mirror image, plus two terms
`A ≥ 0` and `B ≥ 0`, which are given explicitly.  The proof is in `WallIsing.lean`.  Only Mathlib is used here.
-/

@[expose] public section

open Finset

namespace FlatTriviality.IsingWall

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- An Ising configuration is a function `V → {0,1}`; the spin is `1` or `-1`. -/
def spin (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

/-- The sum over configurations with the weight of the graph without the bonds `R`. -/
noncomputable def isingSum (k : Sym2 V → NNReal) (R : Finset (Sym2 V)) (f : (V → ZMod 2) → ℝ) : ℝ :=
  ∑ s : V → ZMod 2, f s * Real.exp (1 / 2 * ∑ u, ∑ v, if s(u, v) ∈ R then 0 else (k s(u, v) : ℝ) * spin (s u) * spin (s v))

/-- `⟨σ_x σ_y⟩` on the graph without the bonds `R`. -/
noncomputable def twoI (k : Sym2 V → NNReal) (R : Finset (Sym2 V)) (x y : V) : ℝ := isingSum k R (fun s => spin (s x) * spin (s y)) / isingSum k R fun _ => 1

/-- The order in which the bonds at a site are examined: `nx v R` is the other end of the next bond at `v` if the bonds `R` have been examined.  A fixed order of the bonds at each site is an example. -/
structure Order (nx : V → Finset (Sym2 V) → Option V) : Prop where
  new : ∀ v R u, nx v R = some u → s(v, u) ∉ R
  stop : ∀ v R, nx v R = none → ∀ u, s(v, u) ∈ R

/-- A current with odd degree exactly at the sites of `T`. -/
def Sources (n : Sym2 V → ℕ) (T : Finset V) : Prop := ∀ v, Odd (∑ u with u ≠ v, n s(v, u)) ↔ v ∈ T

/-- The weight of a current. -/
noncomputable def wtI (k : Sym2 V → NNReal) (n : Sym2 V → ℕ) : ℝ := ∏ e, (k e : ℝ) ^ n e / (n e).factorial

end

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The bonds that are not inside the upper half. -/
def outer (S : Type) [Fintype S] [DecidableEq S] : Finset (Sym2 (S ⊕ S)) := univ.filter fun e => ∃ v : S, Sum.inr v ∈ e

/-- The sum over all pieces `γ` of backbones that start at `v`, stay in the upper half and end with their first wall bond, of `∏ cosh ∏ sinh · g`.  The products are over the examined bonds with even and with
odd current; `g` gets the last site, all examined bonds, and whether the piece has visited `y`.  `m` is the number of steps, and `R` the bonds examined before. -/
noncomputable def pieces (nx : S ⊕ S → Finset (Sym2 (S ⊕ S)) → Option (S ⊕ S)) (k : Sym2 (S ⊕ S) → NNReal) (y : S) (g : S ⊕ S → Finset (Sym2 (S ⊕ S)) → Bool → ℝ) :
    ℕ → S ⊕ S → Finset (Sym2 (S ⊕ S)) → Bool → ℝ
  | 0, _, _, _ => 0
  | m + 1, v, R, seen => match nx v R with
    | none => 0
    | some u => Real.cosh (k s(v, u)) * pieces nx k y g m v (insert s(v, u) R) seen
        + Real.sinh (k s(v, u)) * if u.isRight then g u (insert s(v, u) R) seen else pieces nx k y g m u (insert s(v, u) R) (seen || decide (u = .inl y))

/-- `A(x,y) = ∑_γ ρ(γ) (⟨σ_v' σ_θy⟩ - 1{y ∉ γ} ⟨σ_v' σ_y⟩)`, the averages on the graph without the examined bonds.  `ρ(γ)` is the product above times the ratio of the partition functions without and with these bonds. -/
noncomputable def termA (nx : S ⊕ S → Finset (Sym2 (S ⊕ S)) → Option (S ⊕ S)) (k : Sym2 (S ⊕ S) → NNReal) (x y : S) : ℝ :=
  pieces nx k y (fun v' R seen => isingSum k R (fun _ => 1) / isingSum k ∅ (fun _ => 1) * (twoI k R v' (.inr y) - if seen then 0 else twoI k R v' (.inl y)))
    (Fintype.card (Sym2 (S ⊕ S))) (.inl x) ∅ false

/-- The backbone of `n`, started at `v` and stopped at `y`, uses a bond that leads to the lower half. -/
def crosses (nx : S ⊕ S → Finset (Sym2 (S ⊕ S)) → Option (S ⊕ S)) (y : S) (n : Sym2 (S ⊕ S) → ℕ) : ℕ → S ⊕ S → Finset (Sym2 (S ⊕ S)) → Prop
  | 0, _, _ => False
  | m + 1, v, R => v ≠ .inl y ∧ match nx v R with
    | none => False
    | some u => if Even (n s(v, u)) then crosses nx y n m v (insert s(v, u) R) else u.isRight = true ∨ crosses nx y n m u (insert s(v, u) R)

/-- `x` and `y` are connected inside the upper half by bonds with `m ≠ 0`. -/
def joined (m : Sym2 (S ⊕ S) → ℕ) (x y : S) : Prop := Relation.ReflTransGen (fun a b : S => m s(.inl a, .inl b) ≠ 0) x y

open Classical in
/-- `B(x,y) = G(x,y) P[the backbone of n₁ has a wall bond, and x, y are connected in n₁ + n₂ inside the upper half]`: `n₁` has the sources `x, y`, and `n₂` is a current on the upper half without sources.
`G(x,y)` times the probability is the sum over pairs with these sources, divided by the two sums over currents without sources. -/
noncomputable def termB (nx : S ⊕ S → Finset (Sym2 (S ⊕ S)) → Option (S ⊕ S)) (k : Sym2 (S ⊕ S) → NNReal) (x y : S) : ℝ :=
  (∑' p : (Sym2 (S ⊕ S) → ℕ) × (Sym2 (S ⊕ S) → ℕ), if Sources p.1 {.inl x, .inl y} ∧ Sources p.2 ∅ ∧ (∀ e ∈ outer S, p.2 e = 0) ∧
      crosses nx y p.1 (Fintype.card (Sym2 (S ⊕ S))) (.inl x) ∅ ∧ joined (p.1 + p.2) x y then wtI k p.1 * wtI k p.2 else 0) /
    ((∑' n, if Sources n ∅ then wtI k n else 0) * ∑' n, if Sources n ∅ ∧ ∀ e ∈ outer S, n e = 0 then wtI k n else 0)

/-- **The wall formula for Ising spins.** -/
def WallIsing : Prop := ∀ (S : Type) [Fintype S] [DecidableEq S] (k : Sym2 (S ⊕ S) → NNReal), (∀ v, k s(v, v) = 0) → (∀ u v : S, k s(.inl u, .inl v) = k s(.inr u, .inr v)) →
  (∀ u v : S, u ≠ v → k s(.inl u, .inr v) = 0) → ∀ nx, Order nx → ∀ x y : S, x ≠ y →
    twoI k (outer S) (.inl x) (.inl y) = twoI k ∅ (.inl x) (.inl y) - twoI k ∅ (.inl x) (.inr y) + termA nx k x y + termB nx k x y ∧ 0 ≤ termA nx k x y ∧ 0 ≤ termB nx k x y

end FlatTriviality.IsingWall
