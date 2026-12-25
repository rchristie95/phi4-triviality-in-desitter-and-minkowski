module

public import DSTriviality.StatementAdS

/-!
# Fields that are heavier than conformally coupled, in arbitrary regions: Theorem `thm:gauss`

The lattice has spacing `a = 1/L`; the site `x ∈ ℤ⁴` is the point `x/L` of `ℝ⁴`.  `D` is **any** set of sites.  The model on `D` has the formal weight
`exp(∑ c(x,y) φ_x φ_y - ½ J a² ∑ v(x) φ_x²) ∏ ρ(dφ_x)`, where the first sum is over pairs of neighbours, `0 ≤ c(x,y) ≤ J` and `v ≥ 0`.  Spins outside `D` are absent.  `J` is at most the critical coupling of `ρ`
on `ℤ⁴`.  This covers every region of a conformally flat space whose bare mass is at or above the conformally coupled one, in the site form (`c = J`) and in the bond form (`v = 0`).

`RegionGauss ρ` says, for `L_n → ∞`, with `D_n`, `J_n`, `c_n`, `v_n` that may change with `n` in any way, for the field smeared with continuous functions of compact support in `ℝ⁴` and divided by the size of
the field on `ℤ⁴`:
* the variances are bounded, and the characteristic functions approach those of normal laws with the same variances;
* for several test functions, limits in law exist along subsequences, and every limit in law is a centred Gaussian vector;
* if the variance for `f` is at least `δ > 0` for large `n`, then the smeared field divided by its standard deviation converges in law to a standard normal variable.

`Region`: this holds for `φ⁴` laws `exp(-l_n s⁴ - b_n s²)` that may change with `n`, and for Ising spins; and infinite-volume states exist.

**What is not said.**  Which Gaussian field a limit is.  A limit may be zero.  Nothing about bare masses below the conformally coupled one, or about test functions that do not vanish near infinity in the chart.
Sequences that contain both Ising spins and `φ⁴` spins are not covered, but each of the two parts is.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace FlatTriviality

open Classical in
/-- The couplings `c` between neighbours, and the term `-½ J a² v(x) φ_x²` in the exponent, `a = 1/L`. -/
noncomputable def regK (J : ℝ) (L : ℕ) (c : Site → Site → ℝ) (v : Site → ℝ) (x y : Site) : ℝ := if nbr x y then c x y else if x = y then -(J * (1 / (L : ℝ)) ^ 2 * v x) else 0

/-- Infinite-volume state on `D`: limit in law along finite sets that exhaust `D`. -/
def RegState (ρ : Measure ℝ) (K : Site → Site → ℝ) (D : Set Site) (σ : ProbabilityMeasure (Site → ℝ)) : Prop :=
  ∃ V : ℕ → Finset Site, (∀ i, ∀ x ∈ V i, x ∈ D) ∧ (∀ x ∈ D, ∀ᶠ i in atTop, x ∈ V i) ∧
    ∀ F : BoundedContinuousFunction (Site → ℝ) ℝ, Tendsto (fun i => gibbsK ρ K (V i) F) atTop (𝓝 (∫ φ, F φ ∂(σ : Measure (Site → ℝ))))

open Classical in
/-- The field in `D` smeared with `f`, divided by `√S`. -/
noncomputable def TR (S : ℝ) (L : ℕ) (D : Set Site) (f : (Fin 4 → ℝ) → ℝ) (φ : Site → ℝ) : ℝ := (∑' x : Site, if x ∈ D then f (fun i => x i / L) * φ x else 0) / √S

/-- A sequence of models: the states `μ_n` on `ℤ⁴` only give the size of the field, `σ_n` are the states on `D_n`. -/
structure SeqReg (ρ : ℕ → Measure ℝ) (J : ℕ → ℝ) (L : ℕ → ℕ) (D : ℕ → Set Site) (c : ℕ → Site → Site → ℝ) (v : ℕ → Site → ℝ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop where
  crit : ∀ n, AtMostCritical (ρ n) (J n)
  scale : Tendsto L atTop atTop
  bond : ∀ n x y, 0 ≤ c n x y ∧ c n x y ≤ J n ∧ c n x y = c n y x
  mass : ∀ n x, 0 ≤ v n x
  flat : ∀ n, State (ρ n) (J n) (μ n)
  reg : ∀ n, RegState (ρ n) (regK (J n) (L n) (c n) (v n)) (D n) (σ n)

/-- **Theorem `thm:gauss`.** -/
def RegionGauss (ρ : ℕ → Measure ℝ) : Prop := ∀ J L D c v μ σ, SeqReg ρ J L D c v μ σ →
  -- one test function
  (∀ f : (Fin 4 → ℝ) → ℝ, Continuous f → HasCompactSupport f →
    (∃ C : ℝ, ∀ᶠ n in atTop, ∫ φ, TR (Sig (μ n) (L n)) (L n) (D n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ)) ≤ C) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * TR (Sig (μ n) (L n)) (L n) (D n) f φ : ℝ) * Complex.I) ∂(σ n : Measure (Site → ℝ))
      - (Real.exp (-(∫ φ, TR (Sig (μ n) (L n)) (L n) (D n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ))) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0)) ∧
  -- several test functions
  (∀ (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ), (∀ i, Continuous (f i)) → (∀ i, HasCompactSupport (f i)) →
    (∃ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono s ∧ ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun n => ∫ φ, F (fun i => TR (Sig (μ (s n)) (L (s n))) (L (s n)) (D (s n)) (f i) φ) ∂(σ (s n) : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) ∧
    ∀ ν : ProbabilityMeasure (Fin k → ℝ), (∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun n => ∫ φ, F (fun i => TR (Sig (μ n) (L n)) (L n) (D n) (f i) φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) →
      ∀ c : Fin k → ℝ, ∃ w : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 w) ∧
  -- division by the standard deviation
  ∀ f : (Fin 4 → ℝ) → ℝ, Continuous f → HasCompactSupport f → ∀ δ : ℝ, 0 < δ → (∀ᶠ n in atTop, δ ≤ ∫ φ, TR (Sig (μ n) (L n)) (L n) (D n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ))) →
    ∀ F : BoundedContinuousFunction ℝ ℝ, Tendsto (fun n => ∫ φ, F (TR (Sig (μ n) (L n)) (L n) (D n) f φ / √(∫ φ, TR (Sig (μ n) (L n)) (L n) (D n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ)))) ∂(σ n : Measure (Site → ℝ)))
      atTop (𝓝 (∫ x, F x ∂gaussianReal 0 1))

/-- The states exist. -/
def RegionExist (ρ : Measure ℝ) : Prop := ∀ (J : ℝ) (L : ℕ) (D : Set Site) (c : Site → Site → ℝ) (v : Site → ℝ), 0 ≤ J → (∀ x y, 0 ≤ c x y ∧ c x y ≤ J ∧ c x y = c y x) → (∀ x, 0 ≤ v x) →
  ∃ σ, RegState ρ (regK J L c v) D σ

/-- The theorem for `φ⁴` laws that may change with the spacing, and for Ising spins. -/
def Region : Prop := (∀ l b : ℕ → ℝ, (∀ n, 0 < l n) → RegionGauss fun n => phiSpin (l n) (b n)) ∧ (RegionGauss fun _ => isingSpin) ∧ (∀ l b : ℝ, 0 < l → RegionExist (phiSpin l b)) ∧ RegionExist isingSpin

end FlatTriviality
