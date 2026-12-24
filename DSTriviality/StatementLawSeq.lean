module

public import DSTriviality.StatementAdS2

/-!
# Flat space and anti-de Sitter space, for `φ⁴` models that change with the spacing

`Statement.lean`, `StatementAdS.lean` and `StatementAdS2.lean` treat one single-spin law.  Here the parameters `l_n > 0` and `b_n` of the density `exp(-l_n s⁴ - b_n s²)` may change with the scale
`L_n → ∞` in any way.  The coupling `J_n` is at most the critical coupling of the model with these parameters.

* `FlatSeq`: on `ℤ⁴` every scaling limit is Gaussian (Theorem `thm:flat` of the paper), and not zero.
* `AdsSeq`: the same inside anti-de Sitter space, with the field zero at the boundary and bare masses `M²_n ≥ -2`, for the field divided by the size of the field on `ℤ⁴`.  A limit may be zero; if the bare
  masses are bounded it is not.
  The mass is in a site term (`K = phiK`) or in the couplings (`K = isingK`).
* `AdsLowAll`: the lower bound for the variance inside anti-de Sitter space, with one constant for all these models.

**What is not said.**  Nothing about the covariance of the limits, their symmetries or their mass, about `M² < -2`, or about other boundary conditions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace FlatTriviality

/-- **Flat space.** -/
def FlatSeq : Prop := ∀ (l b J : ℕ → ℝ) (_ : ∀ n, 0 < l n) (_ : ∀ n, AtMostCritical (phiSpin (l n) (b n)) (J n)) (L : ℕ → ℕ) (_ : Tendsto L atTop atTop)
  (μ : ℕ → ProbabilityMeasure (Site → ℝ)) (_ : ∀ n, State (phiSpin (l n) (b n)) (J n) (μ n)) (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ)
  (_ : ∀ i, Continuous (f i)) (_ : ∀ i, HasCompactSupport (f i)) (ν : ProbabilityMeasure (Fin k → ℝ))
  (_ : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (fun i => T (μ n) (L n) (f i) φ) ∂(μ n : Measure (Site → ℝ))) atTop
      (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) (c : Fin k → ℝ),
  (∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v) ∧
  ((∀ y, 0 ≤ ∑ i, c i * f i y) → (∀ y, (∀ i, |y i| ≤ 1) → 1 ≤ ∑ i, c i * f i y) →
    ∃ v : ℝ≥0, 1 ≤ v ∧ (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v)

/-- A sequence of `φ⁴` models with parameters `l_n`, `b_n`, couplings, bare masses, scales, states `μ_n` on `ℤ⁴`, which only give the size of the field, and states `σ_n` on the half-space. -/
structure SeqB (K : ℝ → ℝ → Site → Site → ℝ) (l b J M2 : ℕ → ℝ) (L : ℕ → ℕ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop where
  quartic : ∀ n, 0 < l n
  crit : ∀ n, AtMostCritical (phiSpin (l n) (b n)) (J n)
  mass : ∀ n, -2 ≤ M2 n
  scale : Tendsto L atTop atTop
  flat : ∀ n, State (phiSpin (l n) (b n)) (J n) (μ n)
  ads : ∀ n, AdsState (phiSpin (l n) (b n)) (K (J n) (M2 n)) (σ n)

/-- **Anti-de Sitter space.** -/
def AdsSeq (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ l b J M2 L μ σ, SeqB K l b J M2 L μ σ →
  (∀ f, Inside f → (∃ C : ℝ, ∀ᶠ n in atTop, ∫ φ, TA (Sig (μ n) (L n)) (L n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ)) ≤ C) ∧
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * TA (Sig (μ n) (L n)) (L n) f φ) ∂(σ n : Measure (Site → ℝ))
      - Real.exp (-(∫ φ, TA (Sig (μ n) (L n)) (L n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ))) / 2)) atTop (𝓝 0)) ∧
  (∀ (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ), (∀ i, Inside (f i)) →
    (∃ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono s ∧ ToLaw (fun n => L (s n)) (fun n => μ (s n)) (fun n => σ (s n)) f ν) ∧
    ∀ ν, ToLaw L μ σ f ν → ∀ c : Fin k → ℝ, ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v) ∧
  ∀ B : ℝ, (∀ n, M2 n ≤ B) →
    (∀ f, Inside f → (∀ y, 0 ≤ f y) → (∃ y, f y ≠ 0) → ∀ u : ℝ,
      Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (u * (TA (Sig (μ n) (L n)) (L n) f φ / √(∫ φ, TA (Sig (μ n) (L n)) (L n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ)))) : ℝ))
        ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-u ^ 2 / 2)))) ∧
    ∀ (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ), (∀ i, Inside (f i)) → ∀ ν, ToLaw L μ σ f ν → ∀ c : Fin k → ℝ, (∀ y, 0 ≤ ∑ i, c i * f i y) → (∃ y, ∑ i, c i * f i y ≠ 0) →
      ∃ v : ℝ≥0, 0 < v ∧ (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v

/-- **The variance stays above a positive constant, the same for all `φ⁴` models up to their critical couplings.** -/
def AdsLowAll (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ B : ℝ, ∀ f, Inside f → (∀ y, 0 ≤ f y) → (∃ y, f y ≠ 0) →
  ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ l b J M2 L μ σ, 0 < l → AtMostCritical (phiSpin l b) J → -2 ≤ M2 → M2 ≤ B → L₀ ≤ L → State (phiSpin l b) J μ → AdsState (phiSpin l b) (K J M2) σ →
    c ≤ ∫ φ, TA (Sig μ L) L f φ ^ 2 ∂(σ : Measure (Site → ℝ))

end FlatTriviality
