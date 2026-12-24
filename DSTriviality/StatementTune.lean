module

public import DSTriviality.StatementSphere3

/-!
# (R) is a normalisation

The models are those of `StatementSphere3.lean`: bare mass `M² = 2 - t`, `t ≥ 0`, a fixed single-spin law `ρ`, and `J` its critical coupling on `ℤ⁴`.

`respS J a σ x` is the response of the field on the sphere at `x` to a uniform source, `⟨Φ(x) Φ(1)⟩`, in the state `σ`.  For the free field of mass `M` in the continuum it is `1/M²` at every point.

`Tunable`: at each spacing the supremum over `x` of the response, divided by `unitS`, takes every value from a constant `S₀(ρ)` on, for a suitable bare parameter `t ≥ 0`.

**What is not said.**  Nothing about the size of `t`, or that `t a² → 0`.  The constant depends on the law `ρ`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- `⟨Φ(x) Φ(1)⟩` for the field `Φ = √J φ/(a Ω)` on the sphere. -/
noncomputable def respS (J a : ℝ) (σ : ProbabilityMeasure (Site → ℝ)) (x : Site) : ℝ := J * a ^ 2 * (∫ φ, φ x * sphField a 1 φ ∂(σ : Measure (Site → ℝ))) / cf a x

/-- **Every large enough value of the response is reached.** -/
def Tunable (ρ : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop :=
  ∃ Sig₀ : ℝ, 0 < Sig₀ ∧ ∀ J a, Critical ρ J → 0 < a → a ≤ 1 → ∀ Sig, Sig₀ ≤ Sig → ∃ t, 0 ≤ t ∧ (∃ σ, StateK ρ (K J a (2 - t)) σ) ∧
    ∀ μ σ, State ρ J μ → StateK ρ (K J a (2 - t)) σ → IsLUB (Set.range (respS J a σ)) (Sig * unitS J a μ)

end FlatTriviality
