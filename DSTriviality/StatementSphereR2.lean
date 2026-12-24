module

public import DSTriviality.StatementSphereR
public import DSTriviality.StatementSphere2

/-!
# The sphere: bounded response, several averages at once, and bounds that hold for all offsets together

The models and the condition (R) are those of `StatementSphereR.lean`: a fixed single-spin law `ρ`, its critical coupling `J` on `ℤ⁴`, bare mass `M² = 2 - t` with `t ≥ 0`, and a response
`⟨Φ(x) Φ(1)⟩` that is at most `Σ unitS` at every point `x` of the lattice.

* `RegVec`: let `a_n → 0`, let `t_n ≥ 0` be arbitrary, and assume (R) with one `Σ`.  Take averages of the field against continuous functions `h_1, …, h_k` on the sphere, of any sign, divided by
  the standard deviation of the average over the whole sphere, in the same model.  Then the joint laws have limits along subsequences; every limit is a centred Gaussian vector, possibly
  degenerate; and a linear combination with `∑ c_i h_i = 1` has variance one in the limit.
* `RegUnif`: for given `Σ` and `ε > 0` there is one `a₀ > 0` such that for all `a ≤ a₀` and **all** `t ≥ 0` for which (R) holds: `t a² ≤ ε`; the fourth cumulant of the average against `h`,
  `0 ≤ h ≤ 1`, is at least `-ε` times the square of the variance for `h = 1`; and for each `h ≥ 0`, not zero everywhere, and each bounded continuous `F`, the average of `F` at the normalised field
  differs by at most `ε` from its value for a standard normal variable (here `a₀` depends on `h` and `F` too).

**What is not said.**  The law `ρ` is fixed, and `a₀` depends on it.  For `h` of both signs the limits in `RegVec` may be zero.  Nothing is said about the covariance of the limits, or about `t` for which (R) fails.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace FlatTriviality

/-- Condition (R) for one model with spacing `a` and bare mass `2 - t`; `μ` is a critical state on `ℤ⁴`, which gives the unit, and `σ` is a state of the model on the sphere. -/
structure Reg (ρ : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) (Sig J a t : ℝ) (μ σ : ProbabilityMeasure (Site → ℝ)) : Prop where
  pos : 0 < a
  offset : 0 ≤ t
  flat : State ρ J μ
  state : StateK ρ (K J a (2 - t)) σ
  resp : ∀ x, respS J a σ x ≤ Sig * unitS J a μ

/-- **Several averages at once.** -/
def RegVec (ρ : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop :=
  ∀ J, Critical ρ J → ∀ (Sig : ℝ) (a t : ℕ → ℝ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)), Tendsto a atTop (𝓝 0) → (∀ n, Reg ρ K Sig J (a n) (t n) (μ n) (σ n)) →
    ∀ (k : ℕ) (h : Fin k → C(S4, ℝ)),
      (∃ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono s ∧ ToLawS (fun n => a (s n)) (fun n => σ (s n)) (fun n => σ (s n)) h ν) ∧
      ∀ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), Tendsto s atTop atTop → ToLawS (fun n => a (s n)) (fun n => σ (s n)) (fun n => σ (s n)) h ν → ∀ c : Fin k → ℝ,
        (∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v) ∧
        ((∀ p, ∑ i, c i * h i p = 1) → (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 1)

/-- **Bounds that hold for all offsets with (R) together.** -/
def RegUnif (ρ : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop :=
  ∀ J, Critical ρ J → ∀ Sig ε : ℝ, 0 < ε →
    (∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a t μ σ, a ≤ a₀ → Reg ρ K Sig J a t μ σ → t * a ^ 2 ≤ ε ∧
      ∀ h : C(S4, ℝ), (∀ p, 0 ≤ h p) → (∀ p, h p ≤ 1) → 3 * (∫ φ, sphField a h φ ^ 2 ∂(σ : Measure (Site → ℝ))) ^ 2 - ∫ φ, sphField a h φ ^ 4 ∂(σ : Measure (Site → ℝ))
        ≤ ε * (∫ φ, sphField a 1 φ ^ 2 ∂(σ : Measure (Site → ℝ))) ^ 2) ∧
    ∀ h : C(S4, ℝ), (∀ p, 0 ≤ h p) → (∃ p, h p ≠ 0) → ∀ F : BoundedContinuousFunction ℝ ℝ, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a t μ σ, a ≤ a₀ → Reg ρ K Sig J a t μ σ →
      |∫ φ, F (sphField a h φ / √(∫ ψ, sphField a h ψ ^ 2 ∂(σ : Measure (Site → ℝ)))) ∂(σ : Measure (Site → ℝ)) - ∫ x, F x ∂gaussianReal 0 1| ≤ ε

end FlatTriviality
