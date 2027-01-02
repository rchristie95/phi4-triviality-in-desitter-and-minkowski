import RealTime.SoftStatement
/-!
# Soft walls at a small fixed bare coupling: the statement

Model and conventions as in `RealTime/SoftStatement.lean`: the critical lattice `φ⁴` model on `ℤ⁴` with a small **fixed** bare coupling `g`, nearest neighbour coupling `1`, spacing `a → 0`.  To the action one adds the position-dependent mass term
`½ a² Zs(a) ∑_x V(a x) φ_x²` (`potK a (Zs a) V`), for a smooth `V ≥ 0` with compact support in `ℝ⁴`, of **any strength**.

`SoftLaw` says: with one renormalisation `Zs(a)`, of the order `log^{1/3}(1/a)` and the same for all `V`, the scaling limit is `√r` times the free field with the covariance `(-Δ + V)⁻¹`, where `r` is the field strength of the critical model without
potential.  `(-Δ + V)⁻¹ J` is the solution `u` of `u = (-Δ)⁻¹ (J - V u)` (`Solves`); it exists and is unique, and for `F` smooth with compact support `u = F` solves the equation for `J = -ΔF + V F` (`solves_classical`), so this is the Green function
of `-Δ + V`.

*What is not said*: nothing about `V` of either sign, nor about `V` without compact support; the bare potential `V` with a factor different from `Zs(a)`; any rate.
-/
open MeasureTheory Filter Topology
namespace RealTime.Soft
open FlatTriviality

/-- `u = (-Δ)⁻¹ (J - V u)` on `ℝ⁴`, that is `(-Δ + V) u = J` with `u` vanishing at infinity. -/
def Solves (V J u : (Fin 4 → ℝ) → ℝ) : Prop := Continuous u ∧ ∀ x, u x = ∫ y, greenFlat x y * (J y - V y * u y)

/-- **The law for all smooth potentials `V ≥ 0` with compact support**, at the coupling `g` and the critical `b`. -/
structure SoftLawAt (g b r : ℝ) (Zs : ℝ → ℝ) : Prop where
  /-- The order of the renormalisation. -/
  third : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), c * Real.log (1 / a) ^ (1 / 3 : ℝ) ≤ Zs a ∧ Zs a ≤ C * Real.log (1 / a) ^ (1 / 3 : ℝ)
  /-- The equation has exactly one solution. -/
  solvable : ∀ V J : (Fin 4 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) V → HasCompactSupport V → (∀ y, 0 ≤ V y) → Continuous J → HasCompactSupport J → ∃! u, Solves V J u
  /-- Every smooth `F` with compact support is the solution for `J = -ΔF + V F`.  (For general `J` it is not stated that `u` solves the differential equation.) -/
  classical : ∀ V F : (Fin 4 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) V → ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F → Solves V (fun x => -lap F x + V x * F x) F
  /-- The models exist. -/
  exist : ∀ (a m : ℝ) (V : (Fin 4 → ℝ) → ℝ), 0 ≤ m → (∀ y, 0 ≤ V y) → ∃ σ, StateK (phiSpin (g / 4) b) (potK a m V) σ
  /-- The two-point function. -/
  two : ∀ V : (Fin 4 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) V → HasCompactSupport V → (∀ y, 0 ≤ V y) →
    ∀ (a : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, StateK (phiSpin (g / 4) b) (potK (a n) (Zs (a n)) V) (σ n)) →
    ∀ J h u : (Fin 4 → ℝ) → ℝ, Continuous J → HasCompactSupport J → Continuous h → HasCompactSupport h → Solves V J u →
      Tendsto (fun n => ∫ φ, aver (a n) J φ * aver (a n) h φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * ∫ x, h x * u x))
  /-- The field: the smeared field converges in law to a centred Gaussian variable.  Since `J` is any test function, this contains the joint laws. -/
  field : ∀ V : (Fin 4 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) V → HasCompactSupport V → (∀ y, 0 ≤ V y) →
    ∀ (a : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, StateK (phiSpin (g / 4) b) (potK (a n) (Zs (a n)) V) (σ n)) →
    ∀ J u : (Fin 4 → ℝ) → ℝ, Continuous J → HasCompactSupport J → Solves V J u →
      Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (aver (a n) J φ : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(r * ∫ x, J x * u x) / 2)))

/-- **Soft walls at every small fixed bare coupling**, for smooth `V ≥ 0` with compact support, with the field strength `r = 1 + O(g)` of the model without potential (`FlatLimit`); `g₀` does not depend on `V`. -/
def SoftLaw : Prop := ∃ g₀ C : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g < g₀ → ∀ b, Critical (phiSpin (g / 4) b) 1 → ∃ (r : ℝ) (Zs : ℝ → ℝ), 0 < r ∧ |r - 1| ≤ C * g ∧ FlatLimit g b r ∧ SoftLawAt g b r Zs

end RealTime.Soft
