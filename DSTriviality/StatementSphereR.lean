module

public import DSTriviality.StatementTune

/-!
# The sphere: bounded response implies Gaussian averages

The models are those of `StatementSphere3.lean`: bare mass `M² = 2 - t` with `t ≥ 0`, so that the couplings are stronger than in the critical flat model; `ρ` is a fixed single-spin law and `J` its critical
coupling on `ℤ⁴`.  `respS` and `unitS` are those of `StatementTune.lean`.

`SphereReg`: take spacings `a_n → 0` and any `t_n ≥ 0`, and assume the regularity condition (R): the response `⟨Φ(x) Φ(1)⟩` is at most `Σ unitS` at every point `x` of the lattice, with `Σ` independent of `n`.  Then

* `t_n a_n² → 0`: the couplings tend to those of the critical flat model;
* for every continuous `h ≥ 0` on the sphere, not zero everywhere, the average of the field against `h`, divided by its own standard deviation, converges in law to a standard normal variable.

Nothing else is assumed about the models.  By `Tunable` in `StatementTune.lean` there are, for each large enough `Σ`, such sequences for which the supremum of the response is equal to `Σ unitS`.

**What is not said.**  The law `ρ` is fixed: nothing is said about parameters that change with `a`.  Nothing is said about sequences for which (R) fails, such as the broken phase, or about the mass or the covariance of the limits.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace FlatTriviality

/-- **(R) implies `t a² → 0` and Gaussian averages.** -/
def SphereReg (ρ : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop :=
  ∀ J, Critical ρ J → ∀ a t : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) →
    ∀ μ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) → (∀ n, StateK ρ (K J (a n) (2 - t n)) (σ n)) →
      ∀ Sig : ℝ, (∀ n x, respS J (a n) (σ n) x ≤ Sig * unitS J (a n) (μ n)) →
        Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0) ∧
        ∀ h : C(S4, ℝ), (∀ p, 0 ≤ h p) → (∃ p, h p ≠ 0) → ∀ F : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun n => ∫ φ, F (sphField (a n) h φ / √(∫ ψ, sphField (a n) h ψ ^ 2 ∂(σ n : Measure (Site → ℝ)))) ∂(σ n : Measure (Site → ℝ))) atTop
            (𝓝 (∫ x, F x ∂gaussianReal 0 1))

end FlatTriviality
