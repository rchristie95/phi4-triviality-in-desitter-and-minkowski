module

public import DSTriviality.StatementRight

/-!
# Statement: bounds on the critical two-point function with constants common to all models

`UnifBounds`: there are `C` and `c > 0` such that for the critical Ising model and for **every** critical `φ⁴` model on `ℤ⁴`, with density `exp(-l s⁴ - b s²)` for any `l > 0` and any `b`,
the infinite-volume two-point function `g` at the critical coupling `J` satisfies `1/8 ≤ J g(0) ≤ C` and `c/|x|³ ≤ J g(x) ≤ C/|x|²` for `x ≠ 0`.  Here `|x|` is the largest `|x_i|`.

The upper bounds are the infrared bound of Fröhlich, Simon and Spencer; the lower bound is that of Aizenman and Duminil-Copin (2021, Corollary 5.8).  Both are known, with universal constants.

**What is not said.**  The lower bound has the exponent 3, not 2, and nothing is said about the values of `C` and `c`.
-/

@[expose] public section

open MeasureTheory

namespace FlatTriviality

/-- **Bounds with common constants.** -/
def UnifBounds : Prop := ∃ C c : ℝ, 0 < c ∧ ∀ ρ : Measure ℝ, (ρ = isingSpin ∨ ∃ l b : ℝ, 0 < l ∧ ρ = phiSpin l b) → (∃ J, Critical ρ J) ∧ ∀ J g, Critical ρ J → TwoPoint ρ J g →
  1 / 8 ≤ J * g 0 ∧ J * g 0 ≤ C ∧ ∀ x : Site, x ≠ 0 → c / ‖x‖ ^ 3 ≤ J * g x ∧ J * g x ≤ C / ‖x‖ ^ 2

end FlatTriviality
