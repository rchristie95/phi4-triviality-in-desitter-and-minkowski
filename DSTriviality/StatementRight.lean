module

public import DSTriviality.Statement

/-!
# Continuity of the two-point function at the critical point, on one page

This file states, with Mathlib and the files `Statement*.lean` only, what is proved in `BridgeRight.lean` for the nearest-neighbour models on `ℤ⁴` at zero field, with free boundary conditions.

* `TwoPoint ρ J g`: the two-point functions `⟨φ_0 φ_x⟩` in the cubes converge to `g x`.
* `ContCoupling ρ`: the infinite-volume two-point function exists at all couplings `J ≥ 0`, and at the critical coupling it is a continuous function of the coupling, from both sides, for each `x`.
* `ContMass l`: for `φ⁴` with density `exp(-l s⁴ - b s²)` and the coupling fixed at the critical value for `b`, it is a continuous function of `b` there.

Continuity from the side of high temperature is elementary.  From the other side it follows from the theorem of Aizenman and Fernández (1986) that the magnetization vanishes continuously in
dimension four, for Ising spins; the proof here is a variant of theirs, and it includes `φ⁴`.

**What is not said.**  There is no rate, no uniformity in `x`, in `l` or in `b`, nothing about other states than the limits along cubes with free boundary conditions, and nothing about couplings above
the critical one that do not tend to it.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- `g` is the infinite-volume two-point function. -/
def TwoPoint (ρ : Measure ℝ) (J : ℝ) (g : Site → ℝ) : Prop := ∀ x, Tendsto (fun n => gibbs ρ J (cube n) fun φ => φ 0 * φ x) atTop (𝓝 (g x))

/-- **Continuity in the coupling at the critical coupling.** -/
def ContCoupling (ρ : Measure ℝ) : Prop := ∃ G : ℝ → Site → ℝ, (∀ J, 0 ≤ J → TwoPoint ρ J (G J)) ∧
  (∃ J, Critical ρ J) ∧ ∀ J, Critical ρ J → ∀ x, ContinuousAt (fun J' => G J' x) J

/-- **Continuity in the mass parameter at the critical point.** -/
def ContMass (l : ℝ) : Prop := ∃ G : ℝ → ℝ → Site → ℝ, (∀ b J, 0 ≤ J → TwoPoint (phiSpin l b) J (G b J)) ∧
  ∀ b J, Critical (phiSpin l b) J → ∀ x, ContinuousAt (fun b' => G b' J x) b

end FlatTriviality
