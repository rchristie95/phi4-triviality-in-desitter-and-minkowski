module

public import DSTriviality.StatementSphereModes

/-!
# The lowest mode of a light field tends to one

The setting is that of `StatementSphereModes.lean`.  `LowUnif` says that every sequence of lowest modes `u_n` (`IsLow`) converges to `1` on the sphere without its south pole, uniformly on compact sets of the stereographic chart, and also
in `L²` of the sphere.  Together with `LightModes` this is what the paper says about `u`.

**What is not said.**  There is no rate, and nothing is said about `u` near the south pole, where the lattice becomes coarse, except in `L²`.  In `ψ` one may still not replace `u` by `1`.
-/

@[expose] public section

open Filter Topology

namespace FlatTriviality

/-- **The lowest mode tends to one, uniformly on compact sets of the chart and in `L²`.** -/
def LowUnif : Prop :=
  ∀ l b J a N Λ, SeqLight l b J a N Λ → ∀ (u : ℕ → Site → ℝ) (τ : ℕ → ℝ), (∀ᶠ n in atTop, IsLow (l n) (b n) (J n) (a n) (Λ n) (u n) (τ n)) →
    (∀ r ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |a n * x i| ≤ r) → |u n x - 1| ≤ ε) ∧
    Tendsto (fun n => ∑ x ∈ Λ n, vS (a n) x * (u n x - 1) ^ 2) atTop (𝓝 0) ∧ Tendsto τ atTop (𝓝 (1 / 2))

end FlatTriviality
