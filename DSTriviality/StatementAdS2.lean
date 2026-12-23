module

public import DSTriviality.StatementAdS

/-!
# Anti-de Sitter space: the limits are not zero

`StatementAdS.lean` says that every scaling limit of the smeared field in anti-de Sitter space is Gaussian; it allows the limit `0`.  This file states, with the same definitions, that
the limits are not zero if the bare masses are bounded, `-2 ≤ M² ≤ B`.

* `ReflIneq`: the reflection inequality in finite volume, `⟨φ_x φ_y⟩_V ≤ ⟨φ_x φ_y⟩_{V₊} + ⟨φ_x φ_{θy}⟩_V`, where `θ` changes the sign of `x₃` and `V₊` is the part of `V` with `x₃ > 0`.
  For free fields this is the method of images, with equality.  It is the main tool.  It is not new: it is contained in Section 2.2 of Duminil-Copin and Panis, arXiv:2404.05700.
* `AdsLow`: for a test function `f ≥ 0` inside anti-de Sitter space that is not zero everywhere, the variance of the field smeared with `f` and divided by the size `√(Sig μ L)` of the
  flat field stays above a positive constant.  The constant depends on `ρ`, `f` and `B` only.
* `AdsNormal`: the smeared field divided by its own standard deviation converges to a standard normal variable.
* `AdsNonzero`: in every scaling limit, the field smeared with such a function is Gaussian with positive variance.

The couplings may be anything in `(0, J_c]` and may change along the sequence, and the parameters of the single-spin measure are fixed, as before.

**What is not said.**  Nothing is said for unbounded bare masses, for functions that change sign, about the form of the covariance of the limits, or about their mass.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace FlatTriviality

/-- The reflection `x₃ ↦ -x₃`. -/
def flip (x : Site) : Site := Function.update x 3 (-x 3)

/-- **The reflection inequality** for finite sets that are symmetric under the reflection. -/
def ReflIneq (ρ : Measure ℝ) : Prop := ∀ (J : ℝ) (V : Finset Site), 0 ≤ J → (∀ x ∈ V, flip x ∈ V) → ∀ x ∈ V, ∀ y ∈ V, 0 < x 3 → 0 < y 3 →
  gibbs ρ J V (fun φ => φ x * φ y) ≤ gibbs ρ J (V.filter fun x => 0 < x 3) (fun φ => φ x * φ y) + gibbs ρ J V (fun φ => φ x * φ (flip y))

/-- **The variance stays above a positive constant**, uniformly in the coupling and in the bare mass. -/
def AdsLow (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ B : ℝ, ∀ f, Inside f → (∀ y, 0 ≤ f y) → (∃ y, f y ≠ 0) →
  ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ J M2 L μ σ, AtMostCritical ρ J → -2 ≤ M2 → M2 ≤ B → L₀ ≤ L → State ρ J μ → AdsState ρ (K J M2) σ →
    c ≤ ∫ φ, TA (Sig μ L) L f φ ^ 2 ∂(σ : Measure (Site → ℝ))

/-- **The field divided by its own standard deviation converges to a standard normal variable** (characteristic functions). -/
def AdsNormal (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J M2 L μ σ, Seq ρ K J M2 L μ σ → ∀ B : ℝ, (∀ n, M2 n ≤ B) → ∀ f, Inside f → (∀ y, 0 ≤ f y) → (∃ y, f y ≠ 0) →
  ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (u * (TA (Sig (μ n) (L n)) (L n) f φ / √(∫ φ, TA (Sig (μ n) (L n)) (L n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ)))) : ℝ))
    ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-u ^ 2 / 2)))

/-- **Every scaling limit is a Gaussian field that is not zero**: if the combination `∑ c_i f_i` is nonnegative and not zero everywhere, the variance of `∑ c_i x_i` is positive. -/
def AdsNonzero (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J M2 L μ σ, Seq ρ K J M2 L μ σ → ∀ B : ℝ, (∀ n, M2 n ≤ B) →
  ∀ (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ), (∀ i, Inside (f i)) → ∀ ν, ToLaw L μ σ f ν → ∀ c : Fin k → ℝ, (∀ y, 0 ≤ ∑ i, c i * f i y) → (∃ y, ∑ i, c i * f i y ≠ 0) →
    ∃ v : ℝ≥0, 0 < v ∧ (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v

/-- Triviality in anti-de Sitter space with limits that are not zero, for bounded bare masses `M² ≥ -2` and the field zero at the boundary. -/
def Ads2 (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ReflIneq ρ ∧ AdsLow ρ K ∧ AdsNormal ρ K ∧ AdsNonzero ρ K

end FlatTriviality
