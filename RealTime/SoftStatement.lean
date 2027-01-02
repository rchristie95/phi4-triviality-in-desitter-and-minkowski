import RealTime.MassStatement
import DSTriviality.StatementAdS3
/-!
# Soft walls, and the half-space with zero field at the boundary, at a small fixed bare coupling: the statements

The model is the lattice `φ⁴` model on `ℤ⁴` with the single-spin measure `exp(-(g/4) s⁴ - b s²) ds` and nearest neighbour coupling `1`, at the critical value of `b`; `g` is small and **fixed** while the spacing `a` goes to zero.
The field is smeared as `a³ ∑_x f(ax) φ_x` (`aver a f φ`).  Conventions: `-Δ` on `ℝ⁴` has the Green function `1/(4π²|x-y|²)`, and the field strength is `r`, so the full critical model has the limit covariance
`r/(4π²|x-y|²)` (`FlatLimit`).

* `HalfUpperAt`, `HalfUpper`: the critical model on the half-space `x₃ > 0` with zero field at the boundary (only spins with `x₃ ≥ 1`; this is `AdsState` with `phiK 1 (-2)`) has a limit covariance of at most `r` times the Dirichlet
  Green function, with the **same** `r` as the full model.
* `potK`, `lap`: the couplings with a potential `½ m a² V(ax) φ_x²` in the action, used for `SoftLaw` in `RealTime/SoftLawStatement.lean`.
-/
open MeasureTheory Filter Topology
namespace RealTime.Soft
open FlatTriviality

/-- The smeared field `a³ ∑_x f(ax) φ_x`. -/
noncomputable def aver (a : ℝ) (f : (Fin 4 → ℝ) → ℝ) (φ : Site → ℝ) : ℝ := a ^ 3 * ∑' x : Site, f (fun i => a * x i) * φ x

/-- The reflection in the boundary of the half-space `x₃ > 0`. -/
def refl3 (x : Fin 4 → ℝ) : Fin 4 → ℝ := Function.update x 3 (-x 3)

/-- The Green function of `-Δ` on `ℝ⁴`. -/
noncomputable def greenFlat (x y : Fin 4 → ℝ) : ℝ := 1 / (4 * Real.pi ^ 2 * ∑ i, (x i - y i) ^ 2)

/-- The Dirichlet Green function of `-Δ` on the half-space `x₃ > 0`: `(1/(4π²)) (1/|x-y|² - 1/|x-θy|²)`.  For `x₃, y₃ > 0` it is `green2 (coshD x y) / (x₃ y₃)`. -/
noncomputable def greenDir (x y : Fin 4 → ℝ) : ℝ := greenFlat x y - greenFlat x (refl3 y)

/-- The covariance form of a kernel. -/
noncomputable def form (G : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) (f h : (Fin 4 → ℝ) → ℝ) : ℝ := ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), f z.1 * h z.2 * G z.1 z.2

/-- The full critical model: the smeared two-point function converges to `r/(4π²|x-y|²)`. -/
def FlatLimit (g b r : ℝ) : Prop := ∀ (a : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, State (phiSpin (g / 4) b) 1 (μ n)) →
  ∀ f h : (Fin 4 → ℝ) → ℝ, Continuous f → HasCompactSupport f → Continuous h → HasCompactSupport h →
    Tendsto (fun n => ∫ φ, aver (a n) f φ * aver (a n) h φ ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (r * form greenFlat f h))

/-- **The upper bound for the half-space**: for nonnegative test functions with support in the open half-space the limit superior of the smeared two-point function of the half-space model is at most `r` times the Dirichlet Green function. -/
def HalfUpperAt (g b r : ℝ) : Prop := ∀ (a : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, AdsState (phiSpin (g / 4) b) (phiK 1 (-2)) (σ n)) →
  ∀ f h : (Fin 4 → ℝ) → ℝ, Inside f → Inside h → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ h x) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∫ φ, aver (a n) f φ * aver (a n) h φ ∂(σ n : Measure (Site → ℝ)) ≤ r * form greenDir f h + ε

/-- The bound for every small fixed bare coupling, with the field strength `r = 1 + O(g)` of the full model.

*What is not said*: the matching lower bound is not part of this statement. -/
def HalfUpper : Prop := ∃ g₀ C : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g < g₀ → ∀ b, Critical (phiSpin (g / 4) b) 1 → ∃ r : ℝ, 0 < r ∧ |r - 1| ≤ C * g ∧ FlatLimit g b r ∧ HalfUpperAt g b r

open Classical in
/-- Coupling `1` between neighbours, and the term `-½ a² m V(ax) φ_x²` in the exponent: a soft wall with potential `m V`. -/
noncomputable def potK (a m : ℝ) (V : (Fin 4 → ℝ) → ℝ) (x y : Site) : ℝ := if nbr x y then 1 else if x = y then -(a ^ 2 * m * V fun i => a * x i) else 0

/-- **The equation with a potential**, in weak form: for a smooth `F` with compact support, the two-point function of the model with the potential `m V` smeared with `-ΔF + V F` and `h` converges to `r ∫ F h`.  So the limit covariance
is `r (-Δ + V)⁻¹`.  `lap` is the Laplacian. -/
noncomputable def lap (F : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ := ∑ i, iteratedDeriv 2 (fun s => F (Function.update x i s)) (x i)

end RealTime.Soft
