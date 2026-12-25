module

public import DSTriviality.Statement
public import DSTriviality.StatementRight

/-!
# The critical two-point function is the free one at weak coupling

The φ⁴ model on `ℤ⁴` has the density `exp(-l s⁴ - b s²)` for each spin, and `J` is its critical coupling, so the bare coupling, in units in which the free propagator is `1/(4π²|x|²)`, is `l/J²`.
This page uses only Mathlib and the earlier statement files.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- **The free two-point function for `λ log^(3/2) → 0`.**  For every `η > 0` there are `r₀, κ₀ > 0`, common to all critical `φ⁴` models, such that `|4π² |x|² J ⟨φ_0 φ_x⟩ - 1| ≤ η` for all `x` with `r₀ ≤ max_i |x_i| ≤ H`,
if the bare coupling `λ = l/J²` satisfies `λ² (1 + log(1 + H))³ ≤ κ₀`.  Nothing is said about shorter distances. -/
def FlatFree : Prop := ∀ η : ℝ, 0 < η → ∃ r₀ κ₀ : ℝ, 0 < r₀ ∧ 0 < κ₀ ∧ ∀ l b J H : ℝ, 0 < l → Critical (phiSpin l b) J →
  (l / J ^ 2) ^ 2 * (1 + Real.log (1 + H)) ^ 3 ≤ κ₀ → ∀ g : Site → ℝ, TwoPoint (phiSpin l b) J g →
  ∀ x : Site, (∃ i, r₀ ≤ |(x i : ℝ)|) → (∀ i, |(x i : ℝ)| ≤ H) → |4 * Real.pi ^ 2 * (∑ i, (x i : ℝ) ^ 2) * (J * g x) - 1| ≤ η

end FlatTriviality
