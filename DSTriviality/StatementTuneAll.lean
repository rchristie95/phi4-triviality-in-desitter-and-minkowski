module

public import DSTriviality.StatementTune

/-!
# (R) is a normalisation, with one constant for all `φ⁴` models

`Tunable` of `StatementTune.lean` has a constant that may depend on the law.  Here one constant serves for all `φ⁴` models, with density `exp(-l s⁴ - b s²)` for any `l > 0` and any `b`, each at its
critical coupling.  This is Theorem `thm:tune` of the paper with a universal `Σ₀`, for all `a ≤ 1`; the paper states it for `a ≤ 1/4`.

**What is not said.**  Nothing about the size of `t`, or that `t a² → 0`, and no value for the constant.
-/

@[expose] public section

open MeasureTheory

namespace FlatTriviality

/-- **Every value of the response from `Σ₀` on is reached, in all `φ⁴` models, with one `Σ₀`.** -/
def TunableAll (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop :=
  ∃ Sig₀ : ℝ, 0 < Sig₀ ∧ ∀ l b, 0 < l → ∀ J a, Critical (phiSpin l b) J → 0 < a → a ≤ 1 → ∀ Sig, Sig₀ ≤ Sig →
    ∃ t, 0 ≤ t ∧ (∃ σ, StateK (phiSpin l b) (K J a (2 - t)) σ) ∧
      ∀ μ σ, State (phiSpin l b) J μ → StateK (phiSpin l b) (K J a (2 - t)) σ → IsLUB (Set.range (respS J a σ)) (Sig * unitS J a μ)

end FlatTriviality
