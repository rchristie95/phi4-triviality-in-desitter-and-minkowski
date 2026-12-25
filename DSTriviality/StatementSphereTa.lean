module

public import DSTriviality.StatementSphereR3

/-!
# The offset of the site model for laws that change with the spacing: Lemma `lem:ta`

The models and the condition (R) are those of `StatementSphereR3.lean`: the single-spin law is `exp(-l s⁴ - b s²) ds`, `J` is its critical coupling, the bare mass is `M² = 2 - t` with `t ≥ 0`, here with the
mass in the site term.  `l/J²` is the bare coupling that does not depend on the units of the field (`κ = λ₀/J²` in the paper).

`OffsetBetween`: for given `Σ`, `ε > 0` and `0 < κ₀ ≤ κ₁` there is one `a₀ > 0` such that `t a² ≤ ε` for all `a ≤ a₀` and all critical `φ⁴` laws with `κ₀ ≤ l/J² ≤ κ₁` for which (R) holds.
`OffsetSeq` is the form of the paper: if `a_n → 0`, `l_n/J_n² → κ ∈ (0, ∞)`, and (R) holds with one `Σ`, then `t_n a_n² → 0`.

**What is not said.**  Nothing for couplings that tend to zero or to infinity.  (R) is an assumption.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- One bound for all couplings between two positive numbers. -/
def OffsetBetween : Prop :=
  ∀ Sig ε κ₀ κ₁ : ℝ, 0 < ε → 0 < κ₀ → ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ l b J a t μ σ, a ≤ a₀ → κ₀ ≤ l / J ^ 2 → l / J ^ 2 ≤ κ₁ → RegPhi siteK Sig l b J a t μ σ → t * a ^ 2 ≤ ε

/-- **Lemma `lem:ta`, site model.** -/
def OffsetSeq : Prop :=
  ∀ (Sig κ : ℝ) (l b J a t : ℕ → ℝ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)), Tendsto a atTop (𝓝 0) → 0 < κ → Tendsto (fun n => l n / J n ^ 2) atTop (𝓝 κ) →
    (∀ n, RegPhi siteK Sig (l n) (b n) (J n) (a n) (t n) (μ n) (σ n)) → Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0)

end FlatTriviality
