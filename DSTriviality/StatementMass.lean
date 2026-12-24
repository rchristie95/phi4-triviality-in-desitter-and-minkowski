module

public import DSTriviality.Statement

/-!
# Statement: the critical mass of `φ⁴`, and continuity of the critical coupling

For the nearest-neighbour `φ⁴` models on `ℤ⁴` with density `exp(-l s⁴ - b s²)`; with `μ = 2 b` this is the paper's `μ`.  The critical coupling is that of the part "The critical coupling" of `Statement.lean`.

* `CritMass l J`: there is a critical mass for the coupling `J`.  The susceptibility is finite exactly above it, and `J` is the critical coupling for this mass and for no other
  (lemma `lem:same` of the paper).
* `CouplingCont`: the critical coupling is a continuous function of both parameters of the law (first part of lemma `lem:cont`).
* `MassLim`: if the parameters `l_n` and `J_n` converge to positive limits, then the critical masses converge to the critical mass of the limit.  This contains the second part of
  lemma `lem:cont`, where the critical coupling is one for every `n`.

**What is not said.**  Nothing about how the two-point function behaves above the critical coupling, and no rate of convergence.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- **There is exactly one critical mass, and the susceptibility is finite exactly above it.** -/
def CritMass (l J : ℝ) : Prop :=
  ∃ b, Critical (phiSpin l b) J ∧ (∀ b', Critical (phiSpin l b') J → b' = b) ∧ ∀ b', Subcrit (phiSpin l b') J ↔ b < b'

/-- **The critical coupling is continuous in both parameters.** -/
def CouplingCont : Prop := ∀ (l b J : ℕ → ℝ) (l₀ b₀ J₀ : ℝ), (∀ n, 0 < l n) → 0 < l₀ → Tendsto l atTop (𝓝 l₀) → Tendsto b atTop (𝓝 b₀) →
  (∀ n, Critical (phiSpin (l n) (b n)) (J n)) → Critical (phiSpin l₀ b₀) J₀ → Tendsto J atTop (𝓝 J₀)

/-- **The critical mass is continuous.** -/
def MassLim : Prop := ∀ (l b J : ℕ → ℝ) (l₀ b₀ J₀ : ℝ), (∀ n, 0 < l n) → 0 < l₀ → Tendsto l atTop (𝓝 l₀) → Tendsto J atTop (𝓝 J₀) →
  (∀ n, Critical (phiSpin (l n) (b n)) (J n)) → Critical (phiSpin l₀ b₀) J₀ → Tendsto b atTop (𝓝 b₀)

end FlatTriviality
