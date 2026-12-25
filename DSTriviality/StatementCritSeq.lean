module

public import DSTriviality.StatementPoint
public import DSTriviality.StatementSphere3

/-!
# The scaling limit at the critical coupling for `φ⁴` models that change with the spacing

`Statement.lean`, `StatementPoint.lean` and `StatementSphere3.lean` treat one single-spin law.  Here the parameters `l_n > 0` and `b_n` of the density `exp(-l_n s⁴ - b_n s²)` may change with the scale in any way, and `J_n` is
the critical coupling of the model with these parameters.

`CritFreeSeq`: each model `(l, b)` has a set `E l b` of exceptional scales, counted by `⌊log₂⌋`, such that
* `E l b` has at most `C (1 + log N)³` elements below `N`, with one `C` for all models;
* close to every spacing `a` there is a smaller spacing `a'` outside the set, with `log(a/a') ≤ C (1 + log(1 + log(1/a)))³`;
* `CritFlat`: if the scale number `n` is not in the set of the model number `n`, then the smeared fields converge in law to the massless free field, and the two-point functions converge to `1/|x|²` point by point;
* `CritSphere`: the same for the averages on the sphere and the free field with `M² = 2`, for the bare masses `2 - t_n`, `t_n ≥ 0`, with `t_n unitS → 0`, in both lattice forms of the mass.

**What is not said.**
* The set depends on the model.  For a given sequence of models and scales it is possible that all scales are exceptional; then only the second item applies.
* Nothing about the scales in the sets, about offsets for which `t_n unitS` does not tend to zero, or about a rate.
* Ising spins are one law; they are covered by the older files.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- A sequence of critical `φ⁴` models. -/
structure CritSeq (l b J : ℕ → ℝ) : Prop where
  quartic : ∀ n, 0 < l n
  crit : ∀ n, Critical (phiSpin (l n) (b n)) (J n)

/-- The limits in flat space at the scales `L_n`. -/
def CritFlat (E : ℝ → ℝ → Set ℕ) : Prop := ∀ l b J, CritSeq l b J → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E (l n) (b n)) →
  -- the smeared fields
  (∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State (phiSpin (l n) (b n)) (J n) (μ n)) →
    ∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ n) (L n) f φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(freeCov f f) / 2)))) ∧
  -- the two-point functions
  ∀ g : ℕ → Site → ℝ, (∀ n, TwoPoint (phiSpin (l n) (b n)) (J n) (g n)) → (∀ n, 0 < g n (onAxis (L n))) ∧
    ∀ (x : ℕ → Site) (u : Fin 4 → ℝ), u ≠ 0 → (∀ j, Tendsto (fun n => (x n j : ℝ) / L n) atTop (𝓝 (u j))) →
      Tendsto (fun n => g n (x n) / g n (onAxis (L n))) atTop (𝓝 (1 / ∑ j, u j ^ 2))

/-- The limits on the sphere at the spacings `a_n`, with bare masses `2 - t_n`. -/
def CritSphere (E : ℝ → ℝ → Set ℕ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ l b J, CritSeq l b J → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
  (∀ n, Nat.log 2 ⌊1 / a n⌋₊ ∉ E (l n) (b n)) → ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n) → ∀ μ σ : ℕ → ProbabilityMeasure (Site → ℝ),
    (∀ n, State (phiSpin (l n) (b n)) (J n) (μ n)) → (∀ n, StateK (phiSpin (l n) (b n)) (K (J n) (a n) (2 - t n)) (σ n)) → Tendsto (fun n => t n * unitS (J n) (a n) (μ n)) atTop (𝓝 0) →
      -- the unit is, up to a factor that tends to one, that of the critical flat model
      Tendsto (fun n => (∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(σ n : Measure (Site → ℝ))) / ∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 1) ∧
      -- the averages converge in law
      ∀ h : C(S4, ℝ), Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * sphT (σ n) (a n) h φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(sphCov h h) / 2)))

/-- **The critical limits for `φ⁴` models that change with the scale.** -/
def CritFreeSeq : Prop := ∃ (C : ℝ) (E : ℝ → ℝ → Set ℕ),
  -- the exceptional sets are small, uniformly in the model
  (∀ l b, 0 < l → ∀ N : ℕ, 1 ≤ N → ((E l b ∩ Set.Iio N).ncard : ℝ) ≤ C * (1 + Real.log N) ^ 3) ∧
  -- a good spacing close to `a`
  (∀ l b, 0 < l → ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ a' : ℝ, 0 < a' ∧ a' ≤ a ∧ Nat.log 2 ⌊1 / a'⌋₊ ∉ E l b ∧ Real.log (a / a') ≤ C * (1 + Real.log (1 + Real.log (1 / a))) ^ 3) ∧
  -- the unit of the sphere is positive and bounded, uniformly in the model, so that `t_n → 0` is enough in `CritSphere`
  (∀ l b J a μ, 0 < l → Critical (phiSpin l b) J → 0 < a → a ≤ 1 → State (phiSpin l b) J μ → 0 < unitS J a μ ∧ unitS J a μ ≤ C) ∧
  CritFlat E ∧ CritSphere E siteK ∧ CritSphere E bondK

end FlatTriviality
