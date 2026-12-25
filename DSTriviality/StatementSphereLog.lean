module

public import DSTriviality.StatementSphereLight

/-!
# Light fields on the sphere: the law of the average, with one logarithm

As `StatementSphereLight.lean`, with a weaker condition on the couplings: `λ log(1/a) → 0` instead of `λ log^{3/2} → 0`.

`LightLog` says: for each sequence of critical `φ⁴` models with `a_n → 0` and `(l_n/J_n²) log(1/a_n) → 0` there are radii `T_n → ∞` such that for all finite regions `Λ_n` that lie in the ball `|ax| ≤ T_n` of the chart and exhaust the sphere,
the average `Y = λ^{1/4} V⁻¹∫χ` has, at suitable bare masses `M²_n`, the limit law with the density `exp(-V (y⁴/4 + κ y²/2))`, for each real `κ`.  A shift of `M²_n` by `θ√λ` is a shift of `κ` by `θ`.

**What is not said.**
* The coupling still tends to zero.  Nothing at a fixed coupling.
* The radii `T_n` come from a diagonal argument.  They depend on the sequence of models and are not computed.  Regions that grow faster, and the infinite lattice, are not covered.
* It is not said that `M²_n → 0`.
* Only the average.  The other modes are not in this file.
* No rate.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- A sequence of critical lattice models: `φ⁴` spins with the density `exp(-l s⁴ - b s²)`, critical couplings `J`, spacings `a → 0`, and `(l/J²) log(1/a) → 0`. -/
structure SeqLog (l b J a : ℕ → ℝ) : Prop where
  quartic : ∀ n, 0 < l n
  crit : ∀ n, Critical (phiSpin (l n) (b n)) (J n)
  pos : ∀ n, 0 < a n
  lim : Tendsto a atTop (𝓝 0)
  small : Tendsto (fun n => l n / J n ^ 2 * (1 + Real.log (1 + 1 / a n))) atTop (𝓝 0)

/-- **The law of the average of a light field, with one logarithm.** -/
def LightLog : Prop :=
  ∀ l b J a, SeqLog l b J a → ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ ∀ Λ : ℕ → Finset Site,
    -- the regions lie in the ball of radius `T_n` and exhaust the sphere
    (∀ n, ∀ x ∈ Λ n, ∀ i, |a n * x i| ≤ T n) → (∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |a n * x i| ≤ r) → x ∈ Λ n) →
    ∀ κ : ℝ, ∃ M2 : ℕ → ℝ,
      (∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n)) (Λ n) (fun φ => avgL (l n) (J n) (a n) (Λ n) φ ^ 2) = meanL κ fun y => y ^ 2) ∧
      ∀ θ : ℝ, ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
        Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n + θ * √(lamL (l n) (J n)))) (Λ n) fun φ => f (avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL (κ + θ) f))

/-- Such sequences exist, for all spacings `a_n → 0` and all values `q_n = l_n/J_n²` with `q_n log(1/a_n) → 0`; among them are sequences with `q_n log²(1/a_n) → ∞`. -/
def LogExist : Prop := ∀ a q : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 < q n) → Tendsto (fun n => q n * (1 + Real.log (1 + 1 / a n))) atTop (𝓝 0) → ∃ l b J, SeqLog l b J a ∧ ∀ n, l n / J n ^ 2 = q n

end FlatTriviality
