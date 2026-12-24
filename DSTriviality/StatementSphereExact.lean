module

public import DSTriviality.StatementSphereInf

/-!
# Light fields on the infinite lattice, with the exact second moment

As `LightInf` in `StatementSphereInf.lean`, and in addition the masses `M²_n` can be chosen such that on the **infinite lattice** the second moment of the average is **exactly** the one of the quartic law, for all large `n`.
The second moment of the infinite lattice is the limit of the second moments in finite regions, along all finite regions ordered by inclusion.

What is not said in `LightInf` is not said here either, apart from this equality.  In particular `u_n` is the lowest mode of a cube.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- `⟨Y²⟩` in the region `Λ`. -/
noncomputable def sqL (l b J a m : ℝ) (Λ : Finset Site) : ℝ := gibbsK (phiSpin l b) (siteK J a m) Λ fun φ => avgL l J a Λ φ ^ 2

/-- **Light fields in the infinite lattice, with the exact second moment.** -/
def LightExact : Prop :=
  ∀ l b J a, SeqInf l b J a → ∃ (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ : ℕ → ℝ), LowCube l b J a N u τ ∧
    ∀ κ : ℝ, ∃ M2 : ℕ → ℝ, Tendsto M2 atTop (𝓝 0) ∧
      -- the second moment of the infinite lattice
      (∀ᶠ n in atTop, Tendsto (sqL (l n) (b n) (J n) (a n) (M2 n)) atTop (𝓝 (meanL κ fun y => y ^ 2))) ∧
      ∀ θ : ℝ,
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
