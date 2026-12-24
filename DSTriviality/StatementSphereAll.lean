module

public import DSTriviality.StatementSphere2

/-!
# The sphere with a heavier field, for `φ⁴` models that change with the spacing

`StatementSphere2.lean` treats one single-spin law.  Here the parameters `l_n > 0` and `b_n` of the density `exp(-l_n s⁴ - b_n s²)` may change with the spacing `a_n` in any way, and `J_n` is the
critical coupling of the model with these parameters.  This is Theorem `thm:dSheavy` of the paper for `φ⁴`.

* `SeqA`: the sequences of models.
* `HeavySeq`: the averages against continuous functions on the sphere have bounded variances and characteristic functions that approach those of normal laws, limits along subsequences exist, and
  every limit is Gaussian.  If the bare masses are bounded, the average of a function `h ≥ 0`, `h ≠ 0`, divided by its standard deviation converges to a standard normal variable, and the limits are not zero.
* `HeavyLowAll`: the lower bound for the variance, with one constant for all these models.

**What is not said.**  Nothing about `M² < 2`, about nonzero limits if `M²_n` is unbounded, or about the covariance of the limits.  `M²` is the parameter in the lattice action, not the mass of a limit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace FlatTriviality

/-- A sequence of critical `φ⁴` models with parameters `l_n`, `b_n`, spacings, bare masses, flat states `μ_n`, which only give the unit, and states `σ_n` of the models with a mass. -/
structure SeqA (K : ℝ → ℝ → ℝ → Site → Site → ℝ) (l b J a M2 : ℕ → ℝ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop where
  quartic : ∀ n, 0 < l n
  crit : ∀ n, Critical (phiSpin (l n) (b n)) (J n)
  pos : ∀ n, 0 < a n
  lim : Tendsto a atTop (𝓝 0)
  mass : ∀ n, 2 ≤ M2 n
  flat : ∀ n, State (phiSpin (l n) (b n)) (J n) (μ n)
  heavy : ∀ n, StateK (phiSpin (l n) (b n)) (K (J n) (a n) (M2 n)) (σ n)

/-- **Gaussian limits for `φ⁴` models that change with the spacing**, and limits that are not zero for bounded bare masses. -/
def HeavySeq (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ l b J a M2 μ σ, SeqA K l b J a M2 μ σ →
  (∀ h : C(S4, ℝ), (∃ C : ℝ, ∀ᶠ n in atTop, ∫ φ, sphT (μ n) (a n) h φ ^ 2 ∂(σ n : Measure (Site → ℝ)) ≤ C) ∧
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * sphT (μ n) (a n) h φ) ∂(σ n : Measure (Site → ℝ))
      - Real.exp (-(∫ φ, sphT (μ n) (a n) h φ ^ 2 ∂(σ n : Measure (Site → ℝ))) / 2)) atTop (𝓝 0)) ∧
  (∀ (k : ℕ) (h : Fin k → C(S4, ℝ)),
    (∃ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono s ∧ ToLawS (fun n => a (s n)) (fun n => μ (s n)) (fun n => σ (s n)) h ν) ∧
    ∀ ν, ToLawS a μ σ h ν → ∀ c : Fin k → ℝ, ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v) ∧
  ∀ T : ℝ, (∀ n, M2 n ≤ 2 + T) →
    (∀ h : C(S4, ℝ), (∀ p, 0 ≤ h p) → (∃ p, h p ≠ 0) → ∀ u : ℝ,
      Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (u * (sphT (μ n) (a n) h φ / √(∫ φ, sphT (μ n) (a n) h φ ^ 2 ∂(σ n : Measure (Site → ℝ)))) : ℝ)) ∂(σ n : Measure (Site → ℝ))) atTop
        (𝓝 (Real.exp (-u ^ 2 / 2)))) ∧
    ∀ (k : ℕ) (h : Fin k → C(S4, ℝ)), ∀ ν, ToLawS a μ σ h ν → ∀ c : Fin k → ℝ, (∀ p, 0 ≤ ∑ i, c i * h i p) → (∃ p, ∑ i, c i * h i p ≠ 0) →
      ∃ v : ℝ≥0, 0 < v ∧ (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v

/-- **The variance stays above a positive constant, the same for all critical `φ⁴` models.** -/
def HeavyLowAll (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ T : ℝ, ∀ h : C(S4, ℝ), (∀ p, 0 ≤ h p) → (∃ p, h p ≠ 0) →
  ∃ c : ℝ, 0 < c ∧ ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ l b J a M2 μ σ, 0 < l → Critical (phiSpin l b) J → 0 < a → a ≤ a₀ → 2 ≤ M2 → M2 ≤ 2 + T → State (phiSpin l b) J μ → StateK (phiSpin l b) (K J a M2) σ →
    c ≤ ∫ φ, sphT μ a h φ ^ 2 ∂(σ : Measure (Site → ℝ))

end FlatTriviality
