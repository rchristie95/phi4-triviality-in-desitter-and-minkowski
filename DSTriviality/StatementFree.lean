module

public import DSTriviality.Statement

/-!
# Statement: free boxes above the critical coupling

For the nearest-neighbour model on `ℤ⁴` with the single-spin measure `ρ`, at a fixed coupling above the critical one: the second moment of the sum of the field over the cube `{-n, …, n}⁴`, in the Gibbs
measure of this cube with free boundary, divided by `n⁶`, tends to infinity.  So the second moment per site grows faster than the square of the side.  `BridgeFree.lean` proves it for Ising spins and
for `φ⁴` spins with any `l > 0` and any real `b`.

**What is not said.**  This is not long-range order, for which the second moment would be at least a multiple of `n⁸`.  Nothing is said about the rate, or about other boundary conditions.  The coupling is fixed as `n → ∞`.
-/

@[expose] public section

open Filter MeasureTheory

namespace FlatTriviality

/-- **Free boxes above the critical coupling**: `⟨(∑ φ_x)²⟩ / n⁶ → ∞`. -/
def FreeGrowth (ρ : Measure ℝ) : Prop := ∀ Jc J : ℝ, Critical ρ Jc → Jc < J →
  Tendsto (fun n : ℕ => gibbs ρ J (cube n) (fun φ => (∑ x ∈ cube n, φ x) ^ 2) / (n : ℝ) ^ 6) atTop atTop

end FlatTriviality
