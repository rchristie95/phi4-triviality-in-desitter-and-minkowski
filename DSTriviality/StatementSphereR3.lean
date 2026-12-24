module

public import DSTriviality.StatementSphereR2

/-!
# The sphere: all critical `φ⁴` models at once, under bounded response

The models and the condition (R) are those of `StatementSphereR.lean` and `StatementSphereR2.lean`, for the single-spin law `exp(-l s⁴ - b s²) ds` with `l > 0` and real `b`.  Here the law may change
with the lattice spacing `a`.  For each law, `J` is its critical coupling on `ℤ⁴`, the bare mass is `M² = 2 - t` with `t ≥ 0`, and (R) says that the response is at most `Σ unitS` at every point.

* `AllGauss`: let `a_n → 0`, and let `l_n > 0`, `b_n` and `t_n ≥ 0` be arbitrary.  If (R) holds with one `Σ`, then for every continuous `h ≥ 0` on the sphere, not zero everywhere, the average of the
  field against `h`, divided by its own standard deviation, converges in law to a standard normal variable.
* `AllVec`: in the same setting, for averages against `h_1, …, h_k` of any sign, divided by the standard deviation of the average over the whole sphere: the joint laws have limits along subsequences, every
  limit is a centred Gaussian vector, possibly degenerate, and a linear combination with `∑ c_i h_i = 1` has variance one in the limit.
* `AllUnif`: for given `Σ` and `ε > 0` there is one `a₀ > 0` for all `a ≤ a₀`, **all** `l > 0` and `b`, and **all** `t ≥ 0` for which (R) holds: the fourth cumulant of the average against `h`,
  `0 ≤ h ≤ 1`, is at least `-ε` times the square of the variance for `h = 1`; and for each `h ≥ 0`, not zero everywhere, and each bounded continuous `F`, the average of `F` at the normalised field differs
  by at most `ε` from its value for a standard normal variable (here `a₀` depends on `h` and `F` too).
* `AllOffset`: under the same conditions `t a² ≤ ε`.  This is proved for the model with the mass in the bonds only.

**What is not said.**  Every law is taken at its own critical coupling.  Nothing is said about `t` for which (R) fails, such as the broken phase, or about the covariance of the limits.  For the model with the
mass in a site term nothing is said here about the size of `t a²` when the law changes with `a`; for a fixed law `t a² → 0` is in `StatementSphereR.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace FlatTriviality

/-- A critical `φ⁴` model with spacing `a`, bare mass `2 - t`, and (R). -/
structure RegPhi (K : ℝ → ℝ → ℝ → Site → Site → ℝ) (Sig l b J a t : ℝ) (μ σ : ProbabilityMeasure (Site → ℝ)) : Prop where
  lpos : 0 < l
  crit : Critical (phiSpin l b) J
  reg : Reg (phiSpin l b) K Sig J a t μ σ

/-- **Gaussian averages**, for laws that change with `a`. -/
def AllGauss (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop :=
  ∀ (Sig : ℝ) (l b J a t : ℕ → ℝ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)), Tendsto a atTop (𝓝 0) → (∀ n, RegPhi K Sig (l n) (b n) (J n) (a n) (t n) (μ n) (σ n)) →
    ∀ h : C(S4, ℝ), (∀ p, 0 ≤ h p) → (∃ p, h p ≠ 0) → ∀ F : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n => ∫ φ, F (sphField (a n) h φ / √(∫ ψ, sphField (a n) h ψ ^ 2 ∂(σ n : Measure (Site → ℝ)))) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂gaussianReal 0 1))

/-- **Several averages at once**, for laws that change with `a`. -/
def AllVec (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop :=
  ∀ (Sig : ℝ) (l b J a t : ℕ → ℝ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)), Tendsto a atTop (𝓝 0) → (∀ n, RegPhi K Sig (l n) (b n) (J n) (a n) (t n) (μ n) (σ n)) →
    ∀ (k : ℕ) (h : Fin k → C(S4, ℝ)),
      (∃ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono s ∧ ToLawS (fun n => a (s n)) (fun n => σ (s n)) (fun n => σ (s n)) h ν) ∧
      ∀ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), Tendsto s atTop atTop → ToLawS (fun n => a (s n)) (fun n => σ (s n)) (fun n => σ (s n)) h ν → ∀ c : Fin k → ℝ,
        (∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v) ∧
        ((∀ p, ∑ i, c i * h i p = 1) → (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 1)

/-- **Bounds for all laws and all offsets with (R) together.** -/
def AllUnif (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop :=
  ∀ Sig ε : ℝ, 0 < ε →
    (∃ a₀ : ℝ, 0 < a₀ ∧ ∀ l b J a t μ σ, a ≤ a₀ → RegPhi K Sig l b J a t μ σ →
      ∀ h : C(S4, ℝ), (∀ p, 0 ≤ h p) → (∀ p, h p ≤ 1) → 3 * (∫ φ, sphField a h φ ^ 2 ∂(σ : Measure (Site → ℝ))) ^ 2 - ∫ φ, sphField a h φ ^ 4 ∂(σ : Measure (Site → ℝ))
        ≤ ε * (∫ φ, sphField a 1 φ ^ 2 ∂(σ : Measure (Site → ℝ))) ^ 2) ∧
    ∀ h : C(S4, ℝ), (∀ p, 0 ≤ h p) → (∃ p, h p ≠ 0) → ∀ F : BoundedContinuousFunction ℝ ℝ, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ l b J a t μ σ, a ≤ a₀ → RegPhi K Sig l b J a t μ σ →
      |∫ φ, F (sphField a h φ / √(∫ ψ, sphField a h ψ ^ 2 ∂(σ : Measure (Site → ℝ)))) ∂(σ : Measure (Site → ℝ)) - ∫ x, F x ∂gaussianReal 0 1| ≤ ε

/-- **(R) bounds the offset**, with one bound for all laws. -/
def AllOffset (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop :=
  ∀ Sig ε : ℝ, 0 < ε → ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ l b J a t μ σ, a ≤ a₀ → RegPhi K Sig l b J a t μ σ → t * a ^ 2 ≤ ε

end FlatTriviality
