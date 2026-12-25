module

public import DSTriviality.StatementSphereModes

/-!
# Light fields on the sphere: regions of any size, and the infinite lattice

`StatementSphereLight.lean` and `StatementSphereModes.lean` are about finite regions whose size enters the hypothesis `λ log^{3/2} → 0`.  Here the hypothesis is only on the spacing, `λ log^{3/2}(1 + 1/a) → 0` (`SeqInf`), and the regions may be of any size.

`LightInf`: there are cubes of `N_n` sites such that the statements hold **for all finite regions that contain the cube, uniformly in the region**: the average has the quartic law, for all continuous test functions of exponential growth,
and the average and the other modes have the joint law of `LightModes`.

The last part of `LightInf`: for all large `n`, the characteristic functions converge as the region grows to the whole lattice `ℤ⁴`, along all finite regions ordered by inclusion.  So they are the ones of the **infinite lattice**, and they have the same limit as `n → ∞`.

**What is not said.**
* `u_n` is the lowest mode of the cube, extended by zero, and not of the infinite lattice.  `∫(u_n - 1)² → 0` over the cube.
* The volume outside the cube tends to zero, so the cube is the whole sphere in the limit.  The size of the cube is not given in the statement.
* As before there is nothing at a fixed coupling, the masses `M²_n` are not computed, and there is no rate.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- A sequence of lattice models with critical couplings, spacings `a → 0`, and couplings that tend to zero faster than `1/log^{3/2}` of the spacing.  There is no region. -/
structure SeqInf (l b J a : ℕ → ℝ) : Prop where
  quartic : ∀ n, 0 < l n
  crit : ∀ n, Critical (phiSpin (l n) (b n)) (J n)
  pos : ∀ n, 0 < a n
  lim : Tendsto a atTop (𝓝 0)
  small : Tendsto (fun n => l n / J n ^ 2 * (1 + Real.log (1 + 1 / a n)) ^ (3 / 2 : ℝ)) atTop (𝓝 0)

/-- Such sequences exist for all spacings `a_n → 0`. -/
def InfExist : Prop := ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∃ l b J, SeqInf l b J a

/-- The lowest modes `u` of the cubes of size `N`, extended by zero, tend to one. -/
structure LowCube (l b J a : ℕ → ℝ) (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ : ℕ → ℝ) : Prop where
  size : Tendsto (fun n => a n * N n) atTop atTop
  low : ∀ᶠ n in atTop, IsLow (l n) (b n) (J n) (a n) (cube (N n)) (u n) (τ n)
  out : ∀ n, ∀ x ∉ cube (N n), u n x = 0
  one : Tendsto (fun n => ∑ x ∈ cube (N n), vS (a n) x * (u n x - 1) ^ 2) atTop (𝓝 0)

/-- `⟨cos(sY + ψ(f))⟩` and `⟨sin(sY + ψ(f))⟩` in the region `Λ`. -/
noncomputable def cosL (l b J a m : ℝ) (u : Site → ℝ) (s : ℝ) (f : S4 → ℝ) (Λ : Finset Site) : ℝ := gibbsK (phiSpin l b) (siteK J a m) Λ fun φ => Real.cos (s * avgL l J a Λ φ + psiL J a Λ u f φ)

noncomputable def sinL (l b J a m : ℝ) (u : Site → ℝ) (s : ℝ) (f : S4 → ℝ) (Λ : Finset Site) : ℝ := gibbsK (phiSpin l b) (siteK J a m) Λ fun φ => Real.sin (s * avgL l J a Λ φ + psiL J a Λ u f φ)

/-- **Light fields in all regions that contain a large cube, and in the infinite lattice.** -/
def LightInf : Prop :=
  ∀ l b J a, SeqInf l b J a → ∃ (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ : ℕ → ℝ), LowCube l b J a N u τ ∧
    ∀ κ : ℝ, ∃ M2 : ℕ → ℝ, Tendsto M2 atTop (𝓝 0) ∧ ∀ θ : ℝ,
      -- the average
      (∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ →
        |gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n + θ * √(lamL (l n) (J n)))) Λ (fun φ => f (avgL (l n) (J n) (a n) Λ φ)) - meanL (κ + θ) f| < ε) ∧
      -- the average and the other modes
      ∀ F : R5 → ℝ, ContDiff ℝ 3 F → ∀ c s : ℝ,
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ →
          |cosL (l n) (b n) (J n) (a n) (M2 n + θ * √(lamL (l n) (J n))) (u n) s (fun p => -sphLap F p + c) Λ
            - Real.exp (-(∫ p : S4, F p * -sphLap F p ∂area) / 2) * meanL (κ + θ) fun y => Real.cos (s * y)| < ε ∧
          sinL (l n) (b n) (J n) (a n) (M2 n + θ * √(lamL (l n) (J n))) (u n) s (fun p => -sphLap F p + c) Λ = 0) ∧
        -- the infinite lattice
        ∃ L : ℕ → ℝ, (∀ᶠ n in atTop, Tendsto (cosL (l n) (b n) (J n) (a n) (M2 n + θ * √(lamL (l n) (J n))) (u n) s fun p => -sphLap F p + c) atTop (𝓝 (L n))) ∧
          Tendsto L atTop (𝓝 (Real.exp (-(∫ p : S4, F p * -sphLap F p ∂area) / 2) * meanL (κ + θ) fun y => Real.cos (s * y)))

end FlatTriviality
