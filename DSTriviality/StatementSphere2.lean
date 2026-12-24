module

public import DSTriviality.StatementSphere
public import DSTriviality.StatementAdS

/-!
# The sphere with a field that is heavier than the conformally coupled one

The lattice is `aℤ⁴` in stereographic coordinates, as in `StatementSphere.lean`, and the lattice field `φ_x` is the field of the sphere times `conf(ax)`.  In this variable the action
of a field with bare mass `M²` (in units of the radius of the sphere) is the nearest-neighbour action of flat space plus the term `½ J a² (M² - 2) conf(ax)² φ_x²`; the `2` comes from the curvature.

This file states, with Mathlib and the files `Statement*.lean` only, what is proved in `BridgeSphere2.lean`, for `ρ` a fixed single-spin law, `J` its critical coupling on `ℤ⁴`, every sequence of
spacings `a_n → 0`, every sequence of bare masses `M²_n ≥ 2`, and every infinite-volume state of the lattice model.

* `siteK`: the mass is in a site term, for `φ⁴`.  `bondK`: the mass is in the couplings, for `φ⁴` and for Ising spins.
* `HeavyGauss`, `HeavyNear`, `HeavyExist`: the averages of the field against continuous functions on the sphere are finite almost surely, their joint laws are tight, and every limit is Gaussian.
* `HeavyLow`, `HeavyNormal`, `HeavyNonzero`: if `M²_n ≤ 2 + T`, then for `h ≥ 0`, `h ≠ 0`, the variance stays above a positive constant, the average divided by its standard deviation
  converges to a standard normal variable, and the limits are not zero.

The unit is the standard deviation of the average over the whole sphere in the critical flat model `μ_n`, which is the case `M² = 2`.

**What is not said.**  The law `ρ` is fixed: nothing is said about parameters that change with `a`.  Nothing is said about `M² < 2`, about nonzero limits if `M²_n` is unbounded, or about the
form of the covariance of the limits, their symmetries or their mass.  `M²` is the parameter in the lattice action, not the mass of a limit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace FlatTriviality

/-- The conformal factor at a site. -/
noncomputable def cf (a : ℝ) (x : Site) : ℝ := conf fun i => a * x i

open Classical in
/-- `J` between neighbours, and the term `-½ J a² (M² - 2) conf² φ_x²` in the exponent. -/
noncomputable def siteK (J a M2 : ℝ) (x y : Site) : ℝ := if nbr x y then J else if x = y then -(J * (a ^ 2 * (M2 - 2) * cf a x ^ 2)) else 0

open Classical in
/-- The mass in the couplings: `J (1 - a² (M² - 2) conf conf / 8)`, or `0` if this is negative. -/
noncomputable def bondK (J a M2 : ℝ) (x y : Site) : ℝ := if nbr x y then J * max 0 (1 - a ^ 2 * (M2 - 2) * (cf a x * cf a y) / 8) else 0

/-- Infinite-volume state for the couplings `K`: limit in law along cubes. -/
def StateK (ρ : Measure ℝ) (K : Site → Site → ℝ) (σ : ProbabilityMeasure (Site → ℝ)) : Prop :=
  ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ F : BoundedContinuousFunction (Site → ℝ) ℝ,
    Tendsto (fun k => gibbsK ρ K (cube (m k)) F) atTop (𝓝 (∫ φ, F φ ∂(σ : Measure (Site → ℝ))))

/-- A sequence of models: spacings, bare masses, critical states `μ_n` on `ℤ⁴`, which only give the unit, and states `σ_n` of the models with a mass. -/
structure SeqS (ρ : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) (J : ℝ) (a M2 : ℕ → ℝ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop where
  crit : Critical ρ J
  pos : ∀ n, 0 < a n
  lim : Tendsto a atTop (𝓝 0)
  mass : ∀ n, 2 ≤ M2 n
  flat : ∀ n, State ρ J (μ n)
  heavy : ∀ n, StateK ρ (K J (a n) (M2 n)) (σ n)

/-- The vector of averages of `h_1, …, h_k` converges in law to `ν`. -/
def ToLawS {k : ℕ} (a : ℕ → ℝ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) (h : Fin k → C(S4, ℝ)) (ν : ProbabilityMeasure (Fin k → ℝ)) : Prop :=
  ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (fun i => sphT (μ n) (a n) (h i) φ) ∂(σ n : Measure (Site → ℝ))) atTop
    (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))

/-- **Every limit is Gaussian** (possibly zero). -/
def HeavyGauss (ρ : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J a M2 μ σ, SeqS ρ K J a M2 μ σ → ∀ (k : ℕ) (h : Fin k → C(S4, ℝ)), ∀ ν, ToLawS a μ σ h ν →
  ∀ c : Fin k → ℝ, ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v

/-- The same without a limit: the variances are bounded, and the characteristic functions approach those of normal laws. -/
def HeavyNear (ρ : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J a M2 μ σ, SeqS ρ K J a M2 μ σ → ∀ h : C(S4, ℝ),
  (∃ C : ℝ, ∀ᶠ n in atTop, ∫ φ, sphT (μ n) (a n) h φ ^ 2 ∂(σ n : Measure (Site → ℝ)) ≤ C) ∧
  Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * sphT (μ n) (a n) h φ) ∂(σ n : Measure (Site → ℝ))
    - Real.exp (-(∫ φ, sphT (μ n) (a n) h φ ^ 2 ∂(σ n : Measure (Site → ℝ))) / 2)) atTop (𝓝 0)

/-- The objects exist: the states, the infinite sums in the averages and their second moments, and limits along subsequences. -/
def HeavyExist (ρ : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop :=
  (∀ J a M2, Critical ρ J → 2 ≤ M2 → (∃ μ, State ρ J μ) ∧ ∃ σ, StateK ρ (K J a M2) σ) ∧
  (∀ J a M2 σ, Critical ρ J → 0 < a → a ≤ 1 → 2 ≤ M2 → StateK ρ (K J a M2) σ → ∀ h : C(S4, ℝ),
    (∀ᵐ φ ∂(σ : Measure (Site → ℝ)), Summable fun x : Site => conf (fun i => a * x i) ^ 3 * h (stereo fun i => a * x i) * φ x) ∧
    Integrable (fun φ => sphField a h φ ^ 2) (σ : Measure (Site → ℝ))) ∧
  ∀ J a M2 μ σ, SeqS ρ K J a M2 μ σ → ∀ (k : ℕ) (h : Fin k → C(S4, ℝ)),
    ∃ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono s ∧ ToLawS (fun n => a (s n)) (fun n => μ (s n)) (fun n => σ (s n)) h ν

/-- **The variance stays above a positive constant**, uniformly in the bare mass. -/
def HeavyLow (ρ : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ T : ℝ, ∀ h : C(S4, ℝ), (∀ p, 0 ≤ h p) → (∃ p, h p ≠ 0) →
  ∃ c : ℝ, 0 < c ∧ ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ J a M2 μ σ, Critical ρ J → 0 < a → a ≤ a₀ → 2 ≤ M2 → M2 ≤ 2 + T → State ρ J μ → StateK ρ (K J a M2) σ →
    c ≤ ∫ φ, sphT μ a h φ ^ 2 ∂(σ : Measure (Site → ℝ))

/-- **The average divided by its own standard deviation converges to a standard normal variable** (characteristic functions). -/
def HeavyNormal (ρ : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J a M2 μ σ, SeqS ρ K J a M2 μ σ → ∀ T : ℝ, (∀ n, M2 n ≤ 2 + T) → ∀ h : C(S4, ℝ), (∀ p, 0 ≤ h p) → (∃ p, h p ≠ 0) →
  ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (u * (sphT (μ n) (a n) h φ / √(∫ φ, sphT (μ n) (a n) h φ ^ 2 ∂(σ n : Measure (Site → ℝ)))) : ℝ)) ∂(σ n : Measure (Site → ℝ))) atTop
    (𝓝 (Real.exp (-u ^ 2 / 2)))

/-- **The limits are not zero**: if `∑ c_i h_i` is nonnegative and not zero everywhere, the variance of `∑ c_i x_i` is positive. -/
def HeavyNonzero (ρ : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J a M2 μ σ, SeqS ρ K J a M2 μ σ → ∀ T : ℝ, (∀ n, M2 n ≤ 2 + T) →
  ∀ (k : ℕ) (h : Fin k → C(S4, ℝ)), ∀ ν, ToLawS a μ σ h ν → ∀ c : Fin k → ℝ, (∀ p, 0 ≤ ∑ i, c i * h i p) → (∃ p, ∑ i, c i * h i p ≠ 0) →
    ∃ v : ℝ≥0, 0 < v ∧ (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v

/-- Triviality on the sphere for bare masses `M² ≥ 2`, and limits that are not zero for bounded bare masses. -/
def Heavy (ρ : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop :=
  (HeavyGauss ρ K ∧ HeavyNear ρ K ∧ HeavyExist ρ K) ∧ HeavyLow ρ K ∧ HeavyNormal ρ K ∧ HeavyNonzero ρ K

end FlatTriviality
