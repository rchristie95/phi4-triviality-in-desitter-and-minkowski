module

public import DSTriviality.Statement

/-!
# Statement: the critical coupling of `φ⁴` increases strictly with the mass parameter

Lemma `lem:strict` of the paper, for the nearest-neighbour `φ⁴` models on `ℤ⁴` with density `exp(-l s⁴ - b s²)`.  With `μ = 2 b` this is the paper's `μ`, and `J > β_c(μ_c - ε)` is
the statement below with `b' = μ_c/2` and `b = (μ_c - ε)/2`.  The critical coupling is that of the part "The critical coupling" of `Statement.lean`; `BridgeCrit.lean` proves that it exists and is unique.

* `StrictMass l`: a larger mass parameter has a strictly larger critical coupling.
* `CritInfinite ρ`: at the critical coupling the susceptibility is infinite.

**What is not said.**  Nothing about how much larger, and nothing about continuity of the critical coupling in `b` or in `l`.
-/

@[expose] public section

open MeasureTheory

namespace FlatTriviality

/-- **The critical coupling increases strictly with the mass parameter.** -/
def StrictMass (l : ℝ) : Prop := ∀ b b' J J' : ℝ, b < b' → Critical (phiSpin l b) J → Critical (phiSpin l b') J' → J < J'

/-- At the critical coupling the susceptibility is infinite. -/
def CritInfinite (ρ : Measure ℝ) : Prop := ∀ J, Critical ρ J → ¬ Subcrit ρ J

end FlatTriviality
