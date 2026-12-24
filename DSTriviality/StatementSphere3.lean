module

public import DSTriviality.StatementSphere2

/-!
# The sphere with a bare mass that tends to the conformally coupled one from below

The models are those of `StatementSphere2.lean` with bare mass `M² = 2 - t`, now with `t ≥ 0`: the mass term is negative, so that the couplings are *stronger* than in the critical flat model.  `ρ` is a fixed single-spin law and `J` its
critical coupling on `ℤ⁴`.

`unitS J a μ` is the second moment of the average of the field over the whole sphere in the critical flat model `μ`, for the field in physical units `√J φ/a`.  It is bounded (`SphereNear`, second part).  It may tend to zero with `a`, since the
fields are not renormalised; so the condition `t_n unitS → 0` holds if `t_n → 0`, and possibly also for some sequences `t_n` that do not tend to zero.

`SphereNear`: if `t_n unitS → 0`, the averages, in units of the standard deviation of the average over the whole sphere, converge in law to the free field with `M² = 2` of `StatementSphere.lean`, on the same kind of scales as at `t = 0`.

**What is not said.**  Nothing is said about a fixed `t > 0`, about light fields, about the broken phase, or about the scales in `E`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- `⟨(∑ a⁴ Ω³ χ)²⟩` for `χ = √J φ/a` in the state `μ`. -/
noncomputable def unitS (J a : ℝ) (μ : ProbabilityMeasure (Site → ℝ)) : ℝ := J * a ^ 6 * ∫ ψ, sphField a 1 ψ ^ 2 ∂(μ : Measure (Site → ℝ))

/-- **The limit on the sphere for `M² = 2 - t_n` with `t_n unitS → 0`.** -/
def SphereNear (ρ : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop :=
  -- the models exist
  (∀ J a t, Critical ρ J → 0 ≤ t → ∃ σ, StateK ρ (K J a (2 - t)) σ) ∧
  -- the unit is positive and bounded
  (∃ C : ℝ, ∀ J a μ, Critical ρ J → 0 < a → a ≤ 1 → State ρ J μ → 0 < unitS J a μ ∧ unitS J a μ ≤ C) ∧
  ∃ E : Set ℕ, DensityZero E ∧ ∀ J, Critical ρ J → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, Nat.log 2 ⌊1 / a n⌋₊ ∉ E) →
    ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n) → ∀ μ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) → (∀ n, StateK ρ (K J (a n) (2 - t n)) (σ n)) →
      Tendsto (fun n => t n * unitS J (a n) (μ n)) atTop (𝓝 0) →
        -- the unit is, up to a factor that tends to one, that of the critical flat model
        Tendsto (fun n => (∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(σ n : Measure (Site → ℝ))) / ∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 1) ∧
        -- the averages converge in law
        ∀ h : C(S4, ℝ), Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * sphT (σ n) (a n) h φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(sphCov h h) / 2)))

end FlatTriviality
