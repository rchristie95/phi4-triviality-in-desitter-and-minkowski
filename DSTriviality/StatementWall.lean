module

public import Mathlib

/-!
# Statement: the effect of the wall, exactly

Equation `wallphi` of the paper.  Two copies `inl`, `inr` of a finite lattice `S`, mirror images of each other, both with the couplings `K`.  The wall bonds join `inl u` and `inr u` with strength `ε W u`.
At `ε = 0` the copies are independent, so `inl` is the model on one side with nothing on the other side; at `ε = 1` it is the model on the whole lattice.
`Wall` is the formula for the difference between the two-point function on one side and the two-point function of the whole lattice minus its mirror image.
It holds for every even single-spin measure with all Gaussian moments, so for Ising spins and for `φ⁴`, and for all couplings of any sign.  The proof is in `WallPhi.lean`.
Only Mathlib is used here.
-/

@[expose] public section

open MeasureTheory

namespace FlatTriviality

variable {V S : Type} [Fintype V] [Fintype S] [DecidableEq S]

/-- The average with the weight `exp(½ ∑ M_uv φ_u φ_v) ∏ ρ(dφ_u)`, the sum over ordered pairs. -/
noncomputable def meanW (ρ : Measure ℝ) (M : V → V → ℝ) (f : (V → ℝ) → ℝ) : ℝ :=
  (∫ φ, f φ * Real.exp (1 / 2 * ∑ u, ∑ v, M u v * φ u * φ v) ∂Measure.pi fun _ => ρ) / ∫ φ, Real.exp (1 / 2 * ∑ u, ∑ v, M u v * φ u * φ v) ∂Measure.pi fun _ => ρ

noncomputable def twoW (ρ : Measure ℝ) (M : V → V → ℝ) (x y : V) : ℝ := meanW ρ M fun φ => φ x * φ y

/-- `-U₄(x,y,u,v)`. -/
noncomputable def ursW (ρ : Measure ℝ) (M : V → V → ℝ) (x y u v : V) : ℝ :=
  twoW ρ M x y * twoW ρ M u v + twoW ρ M x u * twoW ρ M y v + twoW ρ M x v * twoW ρ M y u - meanW ρ M fun φ => φ x * φ y * φ u * φ v

/-- The couplings on the two copies, with wall bonds of strength `ε W u`. -/
def dbl (K : S → S → ℝ) (W : S → ℝ) (ε : ℝ) : S ⊕ S → S ⊕ S → ℝ
  | .inl u, .inl v => K u v
  | .inr u, .inr v => K u v
  | .inl u, .inr v => if u = v then ε * W u else 0
  | .inr u, .inl v => if u = v then ε * W u else 0

/-- `⟨φ_x (φ_u - φ_θu)⟩_ε`. -/
noncomputable def oddW (ρ : Measure ℝ) (K : S → S → ℝ) (W : S → ℝ) (ε : ℝ) (x u : S) : ℝ :=
  twoW ρ (dbl K W ε) (.inl x) (.inl u) - twoW ρ (dbl K W ε) (.inl x) (.inr u)

/-- The sum over the wall bonds in the formula. -/
noncomputable def wallSum (ρ : Measure ℝ) (K : S → S → ℝ) (W : S → ℝ) (x y : S) (ε : ℝ) : ℝ :=
  ∑ u, W u * (oddW ρ K W ε x u * oddW ρ K W ε y u + ursW ρ (dbl K W ε) (.inl x) (.inl y) (.inl u) (.inr u) - ursW ρ (dbl K W ε) (.inl x) (.inr y) (.inl u) (.inr u))

/-- **The effect of the wall.**  The integrand is continuous, so the integral is an ordinary one. -/
def Wall : Prop := ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], ρ ≠ 0 → MeasurePreserving (fun x : ℝ => -x) ρ ρ → (∀ c : ℝ, Integrable (fun x : ℝ => Real.exp (c * x ^ 2)) ρ) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (K : S → S → ℝ) (W : S → ℝ) (x y : S), Continuous (wallSum ρ K W x y) ∧
    twoW ρ K x y - (twoW ρ (dbl K W 1) (.inl x) (.inl y) - twoW ρ (dbl K W 1) (.inl x) (.inr y)) = ∫ ε in (0 : ℝ)..1, wallSum ρ K W x y ε

end FlatTriviality
