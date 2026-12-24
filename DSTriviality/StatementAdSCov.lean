module

public import DSTriviality.StatementAdSSmall
public import DSTriviality.StatementAdS3

/-!
# Anti-de Sitter space with bare masses at and below `-2`, at vanishing coupling: the covariance

`AdsCov` completes `AdsSmall` for sequences with `(l/J²) (1 + log (1 + H))² → 0`.  For such models with bare mass² `M² = -2 - t_n`, `t_n → α(1-α)`, the scaling limit is **the free field on anti-de Sitter space** with
`M² = Δ(Δ - 3)`, `Δ = α + 1`, the larger of the two roots: `-2 - α(1-α) = (α+1)(α-2)`.  The coefficient is one: `χ = √J L φ`, in units of the scale `L`, is normalised so that the covariance is `1/(4π² d²)` at short distance.

`AdsCov` holds for `1/2 < α ≤ 1` with `α(1-α) K ≤ 1`, where `K` is a universal constant.  For `α = 1`, `M² → -2`, the condition holds and `Δ = 2`; then the covariance is `green2` of `StatementAdS3.lean`, as is proved there from `IsGreen`.

**What is not said.**  Nothing at a fixed coupling.  The mass is the bare one; it is not renormalised, because at these couplings its shift goes to zero after `J` has been set to the critical value.  `φ⁴` only.  `K` is far from optimal: the masses are close to `-2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace FlatTriviality

/-- The covariance of the fields `χ(f) = ∫ f χ d⁴y` and `χ(h)`, where `χ = Φ/z` and `Φ` has covariance `g(cosh d)`. -/
noncomputable def covF (g : ℝ → ℝ) (f h : (Fin 4 → ℝ) → ℝ) : ℝ := ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), f z.1 * h z.2 * ((z.1 3)⁻¹ * (z.2 3)⁻¹ * g (coshD z.1 z.2))

/-- **The scaling limit at vanishing coupling is the free field with `Δ = α + 1`**: the covariances converge, and the characteristic functions of `(χ(f_1), …, χ(f_k))` converge at every point, which is convergence in law. -/
def AdsCov : Prop := ∃ K : ℝ, 0 < K ∧ ∀ α : ℝ, 1 / 2 < α → α ≤ 1 → α * (1 - α) * K ≤ 1 → ∃ g : ℝ → ℝ, IsGreen (α + 1) g ∧
  ∀ c₀ l b J t L H V μ σ, SeqSmall c₀ l b J t L H V μ σ → Tendsto (fun n => l n / J n ^ 2 * (1 + Real.log (1 + H n)) ^ 2) atTop (𝓝 0) → Tendsto t atTop (𝓝 (α * (1 - α))) →
    (∀ f h, Inside f → Inside h → Tendsto (fun n => ∫ φ, chiS (J n) 1 (L n) f φ * chiS (J n) 1 (L n) h φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (covF g f h))) ∧
    ∀ (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ), (∀ i, Inside (f i)) → ∀ c : Fin k → ℝ,
      Tendsto (fun n => ∫ φ, Complex.exp ((∑ i, c i * chiS (J n) 1 (L n) (f i) φ : ℝ) * Complex.I) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(∑ i, ∑ j, c i * c j * covF g (f i) (f j)) / 2) : ℂ))

/-- Such sequences exist, for all scales and all offsets. -/
def CovExist : Prop := ∀ (L : ℕ → ℕ) (t : ℕ → ℝ), Tendsto L atTop atTop → (∀ n, 0 ≤ t n) → ∃ l b J H V μ σ, SeqSmall 1 l b J t L H V μ σ ∧ Tendsto (fun n => l n / J n ^ 2 * (1 + Real.log (1 + H n)) ^ 2) atTop (𝓝 0)

end FlatTriviality
