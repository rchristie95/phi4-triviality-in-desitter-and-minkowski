module

public import DSTriviality.StatementAdSBF

/-!
# Decay near a wall, and a condition for `BD`

`BD` (in `StatementAdSBF.lean`) is the bound near the boundary of anti-de Sitter space on which the theorem for bare masses below `-2` depends.  It is open at a fixed coupling.
This file states a condition under which it holds, at any coupling, for `φ⁴` and for Ising spins.  The condition is about the numbers `exitW ρ J j`: `J` times the two-point function in the cube `{|x| < j}` between its centre and
a site at the surface, summed over the bonds that leave the cube.

* `WallDecay`: Lemma `lem:walldecay` of the paper.  If `exitW j (6 + 2^α)/8 ≤ 1 - η` for `1 ≤ j ≤ I`, then the two-point function in a set of sites `V` with a wall is at most
  `C R⁻² min(1, h/R)^α min(1, h'/R)^α` at distances `R ≤ 8 I`, where `h` and `h'` are the heights of the two points above the wall.  The heights may be measured from different walls.  `C` depends on `α` and `η` only.
* `WallCond`: Proposition `prop:wallcond`.  If `exitW j ≤ θ < 8/(6 + √2) = 1.079…` for all large `j`, uniformly along the sequence of models, and the size `s` of the flat field stays away from zero, then `BD` holds.

**What is not said.**  Neither condition is proved at a fixed coupling, for any model.  At the critical coupling `exitW j ≥ 1` always.  So this does not remove the open hypothesis; it replaces it by one about cubes without a wall.
In `WallDecay` the set `V` is finite and otherwise arbitrary; the bound for an infinite set follows by taking the limit, as the two-point function increases with the set.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- The single-spin laws: Ising, and `φ⁴` with any `l > 0` and any `b`. -/
def SpinLaw (ρ : Measure ℝ) : Prop := ρ = isingSpin ∨ ∃ l b : ℝ, 0 < l ∧ ρ = phiSpin l b

open Classical in
/-- The exit weight of the cube `{|x| < j}`, `j ≥ 1`: the sum over the bonds `{u, v}` with `|u| < j` and `|v| = j` of `J ⟨φ_0 φ_u⟩`, with the average in the cube with free boundary. -/
noncomputable def exitW (ρ : Measure ℝ) (J : ℝ) (j : ℕ) : ℝ :=
  ∑ u ∈ cube (j - 1), ∑ v ∈ cube j \ cube (j - 1), if nbr u v then J * gibbs ρ J (cube (j - 1)) (fun φ => φ 0 * φ u) else 0

/-- **Decay near a wall.**  The walls are `{c + σ x_i = 0}` and `{c' + σ' x_{i'} = 0}`, with `σ, σ' = ±1`; the set `V` lies above both.  `‖x‖` is the largest `|x_i|`. -/
def WallDecay : Prop := ∀ α η : ℝ, 0 < α → α ≤ 1 → 0 < η → ∃ C : ℝ, ∀ (ρ : Measure ℝ) (J : ℝ), SpinLaw ρ → AtMostCritical ρ J →
  ∀ I : ℕ, (∀ j, 1 ≤ j → j ≤ I → exitW ρ J j * ((6 + 2 ^ α) / 8) ≤ 1 - η) →
  ∀ (V : Finset Site) (i i' : Fin 4) (σ σ' c c' : ℤ), (σ = 1 ∨ σ = -1) → (σ' = 1 ∨ σ' = -1) → (∀ x ∈ V, 1 ≤ c + σ * x i) → (∀ x ∈ V, 1 ≤ c' + σ' * x i') →
  ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ‖x - y‖ ≤ 8 * I →
    J * gibbs ρ J V (fun φ => φ x * φ y) ≤ C / ‖x - y‖ ^ 2 * (min 1 (((c + σ * x i : ℤ) : ℝ) / ‖x - y‖)) ^ α * (min 1 (((c' + σ' * y i' : ℤ) : ℝ) / ‖x - y‖)) ^ α

/-- **A condition for `BD`.**  `τ_n` is a state on the half-space with `M² = -2`: for this mass `phiK` is the coupling `J` between neighbours and nothing else, for Ising spins too. -/
def WallCond : Prop := ∀ (ρ : ℕ → Measure ℝ) (J : ℕ → ℝ) (L : ℕ → ℕ) (μ τ : ℕ → ProbabilityMeasure (Site → ℝ)),
  (∀ n, SpinLaw (ρ n)) → (∀ n, AtMostCritical (ρ n) (J n)) → Tendsto L atTop atTop → (∀ n, State (ρ n) (J n) (μ n)) → (∀ n, AdsState (ρ n) (phiK (J n) (-2)) (τ n)) →
  ∀ (θ : ℝ) (j₀ : ℕ), θ < 8 / (6 + √2) → (∀ᶠ n in atTop, ∀ j, j₀ < j → exitW (ρ n) (J n) j ≤ θ) →
  ∀ c₁ : ℝ, 0 < c₁ → (∀ᶠ n in atTop, c₁ ≤ sizeS (J n) (μ n) (L n)) →
  ∃ K q : ℝ, 3 / 2 < q ∧ q < 2 ∧ BD J L μ τ K q

end FlatTriviality
