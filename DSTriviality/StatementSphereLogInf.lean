module

public import DSTriviality.StatementSphereLog
public import DSTriviality.StatementSphereExact

/-!
# Light fields with one logarithm, in all large regions and on the infinite lattice

As `StatementSphereLog.lean`, for the couplings `λ log(1/a) → 0`, without a bound on the size of the regions.

`LightLogInf` says: for each sequence of critical `φ⁴` models with `a_n → 0` and `(l_n/J_n²) log(1/a_n) → 0` there are cubes, whose size `a_n N_n` in the chart tends to infinity, and for each real `κ` there are bare masses `M²_n`, such that
* on the **infinite lattice** the second moment of the average `Y` is, for all large `n`, exactly the one of the quartic law `exp(-V (y⁴/4 + κ y²/2))`;
* a shift of `M²_n` by `θ√λ` is a shift of `κ` by `θ`, and with this shift the law of `Y` converges to the quartic law, **uniformly in all finite regions that contain the cube**;
* on the infinite lattice the characteristic functions of `Y` exist for all large `n` and converge to the ones of the quartic law.

**What is not said.**
* The coupling still tends to zero.  Nothing at a fixed coupling.
* It is not said that `M²_n → 0`.
* Only the average.  The other modes are not in this file.
* On the infinite lattice only the second moment and the characteristic functions, as limits of finite regions ordered by inclusion.
* No rate.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- **The law of the average of a light field, with one logarithm, in all large regions and on the infinite lattice.** -/
def LightLogInf : Prop :=
  ∀ l b J a, SeqLog l b J a → ∃ N : ℕ → ℕ, Tendsto (fun n => a n * N n) atTop atTop ∧ ∀ κ : ℝ, ∃ M2 : ℕ → ℝ,
    -- the second moment of the infinite lattice
    (∀ᶠ n in atTop, Tendsto (sqL (l n) (b n) (J n) (a n) (M2 n)) atTop (𝓝 (meanL κ fun y => y ^ 2))) ∧
    ∀ θ : ℝ,
    -- all regions that contain the cube
    (∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ →
      |gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n + θ * √(lamL (l n) (J n)))) Λ (fun φ => f (avgL (l n) (J n) (a n) Λ φ)) - meanL (κ + θ) f| < ε) ∧
    -- the characteristic functions of the infinite lattice
    ∀ s : ℝ, ∃ L : ℕ → ℝ,
      (∀ᶠ n in atTop, Tendsto (fun Λ : Finset Site => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n + θ * √(lamL (l n) (J n)))) Λ fun φ => Real.cos (s * avgL (l n) (J n) (a n) Λ φ)) atTop (𝓝 (L n))) ∧
      Tendsto L atTop (𝓝 (meanL (κ + θ) fun y => Real.cos (s * y)))

end FlatTriviality
