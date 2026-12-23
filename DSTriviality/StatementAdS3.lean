module

public import DSTriviality.StatementAdS
public import DSTriviality.Statement

/-!
# Anti-de Sitter space at bare mass `M² = -2`: the free fields

For free fields `M² = -2` is the conformally coupled mass.  There are two free fields in anti-de Sitter space with `M² = Δ(Δ - 3) = -2`, with `Δ = 1` and `Δ = 2`: their covariances are
functions of the hyperbolic distance `d` that fall off like `exp(-Δ d)`, with no part that falls off like `exp(-(3 - Δ) d)`.  In terms of `c = cosh d` they are `green1 c = c/(4π²(c² - 1))` and
`green2 c = 1/(4π²(c² - 1))`.  `IsGreen` lists the properties that identify them, and `Greens` states that they do: no other function of the distance has them.

This file states, at the critical coupling and along most scales counted logarithmically, as in `Statement.lean`:

* (a) the critical model on the whole lattice `ℤ⁴`, observed at `x₃ > 0` only, becomes the Gaussian field with covariance `½(green1 + green2)`;
* (b) in the same model the fields `(φ_x + φ_{θx})/√2` and `(φ_x - φ_{θx})/√2`, `θ` the reflection `x₃ ↦ -x₃`, become independent free fields with `Δ = 1` and `Δ = 2`;
* (c) in the model on the half-space with zero field at the boundary and bare mass `M² = -2`, the covariances of the smeared fields for test functions `f, h ≥ 0` lie, up to errors that tend to zero,
  between those for `green2` and for `½(green1 + green2)`.

The fields in (a) and (b) come from the whole lattice, where the two sides of the plane are coupled; they are not models of one field with a local action on anti-de Sitter space.  The model in (c) is one.
**That its limit is the free field with `Δ = 2` is not proved.**
As in the other files the fields are divided by `√(Sig μ L)`, which gives the factor `1/unit` in the covariances.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace FlatTriviality

/-- `cosh` of the hyperbolic distance of two points of the half-space. -/
noncomputable def coshD (x y : Fin 4 → ℝ) : ℝ := 1 + (∑ i, (x i - y i) ^ 2) / (2 * x 3 * y 3)

/-- The covariance of the free field with `M² = -2` and `Δ = 1`, as a function of `cosh d`. -/
noncomputable def green1 (c : ℝ) : ℝ := c / (4 * Real.pi ^ 2 * (c ^ 2 - 1))

/-- The covariance of the free field with `M² = -2` and `Δ = 2`, as a function of `cosh d`. -/
noncomputable def green2 (c : ℝ) : ℝ := 1 / (4 * Real.pi ^ 2 * (c ^ 2 - 1))

/-- `G(d) = g (cosh d)` solves `(-∇² + M²) G = 0` for `d > 0` with `M² = Δ(Δ - 3)`, where `∇² G = G'' + 3 coth(d) G'` on functions of the distance in four dimensions;
it is `1/(4π² d²)` at short distance, as in flat space; and it falls off like `exp(-Δ d)`, with no part that falls off like `exp(-(3 - Δ) d)`, the other solution of the equation.
The last condition is needed: without it `½(green1 + green2)` would have all the properties for `Δ = 1`. -/
def IsGreen (Δ : ℝ) (g : ℝ → ℝ) : Prop :=
  (∃ G' G'' : ℝ → ℝ, ∀ d, 0 < d → HasDerivAt (fun r => g (Real.cosh r)) (G' d) d ∧ HasDerivAt G' (G'' d) d ∧
    G'' d + 3 * (Real.cosh d / Real.sinh d) * G' d = Δ * (Δ - 3) * g (Real.cosh d)) ∧
  Tendsto (fun d => d ^ 2 * g (Real.cosh d)) (𝓝[>] 0) (𝓝 (1 / (4 * Real.pi ^ 2))) ∧
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun d => Real.exp (Δ * d) * g (Real.cosh d)) atTop (𝓝 c) ∧
    Tendsto (fun d => Real.exp ((3 - Δ) * d) * (g (Real.cosh d) - c * Real.exp (-(Δ * d)))) atTop (𝓝 0)

/-- The variance of the massless free field on `ℝ⁴`, smeared with the cube `[-1, 1]⁴`. -/
noncomputable def unit : ℝ := 1 / (4 * Real.pi ^ 2) * ∫ z in boxes 1, invSq z

/-- The integrand of `covH`. -/
noncomputable def dens (g : ℝ → ℝ) (f h : (Fin 4 → ℝ) → ℝ) (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ := f z.1 * h z.2 * g (coshD z.1 z.2) * ((z.1 3 ^ 4)⁻¹ * (z.2 3 ^ 4)⁻¹)

/-- The covariance `∬ f(x) h(y) g(cosh d(x,y))` with the volume `d⁴x/x₃⁴` of anti-de Sitter space, divided by `unit`. -/
noncomputable def covH (g : ℝ → ℝ) (f h : (Fin 4 → ℝ) → ℝ) : ℝ := (∫ z, dens g f h z) / unit

/-- `½(green1 + green2)`. -/
noncomputable def greenHalf (c : ℝ) : ℝ := (green1 c + green2 c) / 2

/-- The reflection `x₃ ↦ -x₃` of the lattice. -/
def flp (x : Site) : Site := Function.update x 3 (-x 3)

/-- The covariances of the two free fields, their uniqueness, and the integrals exist. -/
def Greens : Prop := (IsGreen 1 green1 ∧ ∀ g, IsGreen 1 g → ∀ d, 0 < d → g (Real.cosh d) = green1 (Real.cosh d)) ∧
  (IsGreen 2 green2 ∧ ∀ g, IsGreen 2 g → ∀ d, 0 < d → g (Real.cosh d) = green2 (Real.cosh d)) ∧ 0 < unit ∧
  ∀ f h, Inside f → Inside h → Integrable (dens green1 f h) ∧ Integrable (dens green2 f h)

/-- **The statements (a), (b), (c)** for the single-spin measure `ρ` and the couplings `K` of the model on the half-space. -/
def AdsConf (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∃ E : Set ℕ, DensityZero E ∧
  ∀ J, Critical ρ J → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E) → ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) →
    -- (a)
    (∀ f, Inside f → Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * TA (Sig (μ n) (L n)) (L n) f φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(covH greenHalf f f) / 2)))) ∧
    -- (b)
    (∀ f h, Inside f → Inside h → Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (TA (Sig (μ n) (L n)) (L n) f (fun x => (φ x + φ (flp x)) / √2)
        + TA (Sig (μ n) (L n)) (L n) h (fun x => (φ x - φ (flp x)) / √2) : ℝ)) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(covH green1 f f) / 2) * Real.exp (-(covH green2 h h) / 2)))) ∧
    -- (c)
    (∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, AdsState ρ (K J (-2)) (σ n)) → ∀ f h, Inside f → Inside h → (∀ y, 0 ≤ f y) → (∀ y, 0 ≤ h y) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      covH green2 f h - ε ≤ ∫ φ, TA (Sig (μ n) (L n)) (L n) f φ * TA (Sig (μ n) (L n)) (L n) h φ ∂(σ n : Measure (Site → ℝ)) ∧
      ∫ φ, TA (Sig (μ n) (L n)) (L n) f φ * TA (Sig (μ n) (L n)) (L n) h φ ∂(σ n : Measure (Site → ℝ)) ≤ covH greenHalf f h + ε)

end FlatTriviality
