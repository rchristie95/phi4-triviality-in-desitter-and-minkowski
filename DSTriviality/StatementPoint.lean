module

public import DSTriviality.StatementRight

/-!
# Statement: the critical two-point function at large distances, point by point

Part (a) of Theorem `thm:crit` of the paper, on the scales of part (b), for a fixed single-spin law.

* `PointLimit ρ`: there is a set `E` of natural numbers of density zero such that for all scales `L_n → ∞` with `⌊log₂ L_n⌋ ∉ E` the critical two-point function `g` satisfies
  `g(x_n)/g(L_n e₀) → 1/|u|²` whenever `x_n/L_n → u ≠ 0`, with the Euclidean norm of `u`.  Since the sites `x_n` are arbitrary, the convergence is uniform for `u` in compact sets without the origin.
  In particular `g(x_n)/g(y_n) → 1` for two sequences of sites in different directions with `|x_n|/|y_n| → 1`, `|x_n|/L_n → r > 0`.

The part "The critical coupling" of `Statement.lean` has the averages against test functions only.

**What is not said.**  Nothing about the scales in `E`.  Nothing about `g(L e₀)` itself: that `L² g(L e₀)` has a positive limit is open, as far as we know.  The function `ζ` of the paper does not
appear; the two-point function is divided by its own value at distance `L_n` on an axis.  There is no rate.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace FlatTriviality

/-- The site at distance `L` on the first axis. -/
def onAxis (L : ℕ) : Site := fun i => if i = 0 then (L : ℤ) else 0

/-- **The critical two-point function is `1/|x|²` at most scales, point by point.** -/
def PointLimit (ρ : Measure ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∃ E : Set ℕ, DensityZero E ∧
  ∀ J, Critical ρ J → ∀ g : Site → ℝ, TwoPoint ρ J g → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E) →
    (∀ n, 0 < g (onAxis (L n))) ∧ ∀ (x : ℕ → Site) (u : Fin 4 → ℝ), u ≠ 0 → (∀ j, Tendsto (fun n => (x n j : ℝ) / L n) atTop (𝓝 (u j))) →
      Tendsto (fun n => g (x n) / g (onAxis (L n))) atTop (𝓝 (1 / ∑ j, u j ^ 2))

end FlatTriviality
