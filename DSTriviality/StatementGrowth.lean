module

public import Mathlib

/-!
# Statement: a lower bound for the growth of the two-point function in the mass

Proposition `prop:growth` of the paper, for finite sets, with coefficients `λ_x > 0` and masses `μ_x` that depend on the site.  Only Mathlib is used here.
The proof is `FlatTriviality.growth` in `Growth.lean`.
-/

@[expose] public section

open MeasureTheory Finset

namespace FlatTriviality

variable {V : Type} [Fintype V]

/-- The weight `exp(-∑ (λ_x φ_x⁴ + ½ μ_x φ_x²) + ½ ∑ J_xy φ_x φ_y)`, the last sum over ordered pairs. -/
noncomputable def wt (lam mu : V → ℝ) (J : V → V → ℝ) (φ : V → ℝ) : ℝ :=
  Real.exp (-∑ x, (lam x * φ x ^ 4 + 1 / 2 * mu x * φ x ^ 2) + 1 / 2 * ∑ x, ∑ y, J x y * φ x * φ y)

/-- The average with this weight. -/
noncomputable def mean (lam mu : V → ℝ) (J : V → V → ℝ) (f : (V → ℝ) → ℝ) : ℝ := (∫ φ, f φ * wt lam mu J φ) / ∫ φ, wt lam mu J φ

/-- `G(x,y) = ⟨φ_x φ_y⟩`. -/
noncomputable def two (lam mu : V → ℝ) (J : V → V → ℝ) (x y : V) : ℝ := mean lam mu J fun φ => φ x * φ y

/-- `T_u(x,y) = ½ ⟨φ_x φ_y; φ_u²⟩`. -/
noncomputable def resp (lam mu : V → ℝ) (J : V → V → ℝ) (u x y : V) : ℝ :=
  (mean lam mu J (fun φ => φ x * φ y * φ u ^ 2) - two lam mu J x y * two lam mu J u u) / 2

/-- **The growth inequality**: `G(x,u) G(u,y) ≤ T_u(x,y) + 12 ∑_k λ_k G(k,u)² T_k(x,y)`.  The couplings are symmetric and not negative. -/
def Growth : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (lam mu : V → ℝ) (J : V → V → ℝ), (∀ x, 0 < lam x) → (∀ x y, 0 ≤ J x y) → (∀ x y, J x y = J y x) →
  ∀ x y u, two lam mu J x u * two lam mu J u y ≤ resp lam mu J u x y + 12 * ∑ k, lam k * two lam mu J k u ^ 2 * resp lam mu J k x y

end FlatTriviality
