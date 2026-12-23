import Mathlib

/-!
# The flat theorem on one page

A restatement of the theorem on flat space with Mathlib only, written by another AI session and not by the author of the proofs.
`ADC ρ` is the theorem for the single-spin measure `ρ`.  `ADCNonzero ρ`, added later, says that the limits are not zero.  Both are proved in `Bridge.lean`,
for Ising spins and for `φ⁴` spins with any `l > 0` and any real `b`.
Two differences from the published theorem: the infinite-volume limit is taken before `L → ∞`, and `l`, `b` are fixed along the sequence.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Check

abbrev Site := Fin 4 → ℤ

/-- Nearest neighbours: ℓ¹ distance one. -/
def nbr (x y : Site) : Prop := ∑ i, (x i - y i).natAbs = 1

def cube (n : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

open Classical in
/-- Boltzmann factor: each unordered pair of neighbours in `V` once (ordered pairs with a factor 1/2). -/
noncomputable def boltz (J : ℝ) (V : Finset Site) (φ : V → ℝ) : ℝ :=
  Real.exp (J * ((1 / 2) * ∑ x : V, ∑ y : V, if nbr x y then φ x * φ y else 0))

/-- Gibbs average on `V`, free boundary, single-spin measure `ρ`. -/
noncomputable def gibbs (ρ : Measure ℝ) (J : ℝ) (V : Finset Site) (F : (Site → ℝ) → ℝ) : ℝ :=
  (∫ φ : V → ℝ, F (fun x => if h : x ∈ V then φ ⟨x, h⟩ else 0) * boltz J V φ ∂Measure.pi fun _ => ρ) /
    ∫ φ : V → ℝ, boltz J V φ ∂Measure.pi fun _ => ρ

noncomputable def isingSpin : Measure ℝ := Measure.dirac 1 + Measure.dirac (-1)

/-- `exp(-l s⁴ - b s²) ds`, not normalised. -/
noncomputable def phiSpin (l b : ℝ) : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (Real.exp (-(l * s ^ 4) - b * s ^ 2))

/-- Infinite-volume state: limit in law along cubes. -/
def State (ρ : Measure ℝ) (J : ℝ) (μ : ProbabilityMeasure (Site → ℝ)) : Prop :=
  ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ F : BoundedContinuousFunction (Site → ℝ) ℝ,
    Tendsto (fun k => gibbs ρ J (cube (m k)) F) atTop (𝓝 (∫ φ, F φ ∂(μ : Measure (Site → ℝ))))

/-- The finite-volume susceptibilities at the origin are bounded. -/
def Subcrit (ρ : Measure ℝ) (J : ℝ) : Prop := ∃ C : ℝ, ∀ n, ∑ x ∈ cube n, gibbs ρ J (cube n) (fun φ => φ 0 * φ x) ≤ C

/-- `J` is at most the critical coupling: no smaller coupling has infinite susceptibility. -/
def AtMostCritical (ρ : Measure ℝ) (J : ℝ) : Prop := 0 < J ∧ ∀ J', 0 ≤ J' → J' < J → Subcrit ρ J'

noncomputable def Sig (μ : ProbabilityMeasure (Site → ℝ)) (L : ℕ) : ℝ := ∫ φ, (∑ x ∈ cube L, φ x) ^ 2 ∂(μ : Measure (Site → ℝ))

noncomputable def T (μ : ProbabilityMeasure (Site → ℝ)) (L : ℕ) (f : (Fin 4 → ℝ) → ℝ) (φ : Site → ℝ) : ℝ :=
  (∑' x : Site, f (fun i => x i / L) * φ x) / √(Sig μ L)

/-- Theorem of Aizenman and Duminil-Copin for the single-spin measure `ρ`. -/
def ADC (ρ : Measure ℝ) : Prop := ∀ (J : ℕ → ℝ) (_ : ∀ n, AtMostCritical ρ (J n)) (L : ℕ → ℕ) (_ : Tendsto L atTop atTop)
  (μ : ℕ → ProbabilityMeasure (Site → ℝ)) (_ : ∀ n, State ρ (J n) (μ n)) (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ)
  (_ : ∀ i, Continuous (f i)) (_ : ∀ i, HasCompactSupport (f i)) (ν : ProbabilityMeasure (Fin k → ℝ))
  (_ : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (fun i => T (μ n) (L n) (f i) φ) ∂(μ n : Measure (Site → ℝ))) atTop
      (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) (c : Fin k → ℝ),
  ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v

/-- The limits are not zero: in the direction of a combination `g = ∑ c_i f_i ≥ 0` with `g ≥ 1` on `[-1,1]⁴` the variance is at least `1`. -/
def ADCNonzero (ρ : Measure ℝ) : Prop := ∀ (J : ℕ → ℝ) (_ : ∀ n, AtMostCritical ρ (J n)) (L : ℕ → ℕ) (_ : Tendsto L atTop atTop)
  (μ : ℕ → ProbabilityMeasure (Site → ℝ)) (_ : ∀ n, State ρ (J n) (μ n)) (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ)
  (_ : ∀ i, Continuous (f i)) (_ : ∀ i, HasCompactSupport (f i)) (ν : ProbabilityMeasure (Fin k → ℝ))
  (_ : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (fun i => T (μ n) (L n) (f i) φ) ∂(μ n : Measure (Site → ℝ))) atTop
      (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) (c : Fin k → ℝ)
  (_ : ∀ y, 0 ≤ ∑ i, c i * f i y) (_ : ∀ y, (∀ i, |y i| ≤ 1) → 1 ≤ ∑ i, c i * f i y),
  ∃ v : ℝ≥0, 1 ≤ v ∧ (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v

end Check
