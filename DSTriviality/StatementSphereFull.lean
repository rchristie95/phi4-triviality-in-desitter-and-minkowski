module

public import DSTriviality.StatementSphereExact

/-!
# Light fields on the infinite lattice, with the lowest mode of the infinite lattice

`LightFull` is the statement of `LightExact`, but `u_n` is a lowest mode of the **infinite lattice** `ℤ⁴`, and not of a cube:

* `lowI` is the two-point function of the critical flat model on `ℤ⁴`, the limit of the ones in finite regions along all finite regions ordered by inclusion;
* `IsLowInf`: `u ≥ 0` is an eigenfunction for `τ`, `∫u² = V` over the whole lattice, and `τ` is the supremum of the quadratic form on functions with finite support.

`∫(u_n - 1)² → 0` over the whole lattice.

**What is not said.**
* That there is only one lowest mode for each `n`.  The theorem says that there is one with these properties.
* Nothing at a fixed coupling; the masses `M²_n` are not computed; no rate.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- The two-point function of `χ` in the critical flat model on the infinite lattice. -/
noncomputable def lowI (l b J a : ℝ) (x y : Site) : ℝ := limUnder atTop fun Λ : Finset Site => lowK l b J a Λ x y

/-- `u` is a lowest mode of the infinite lattice, with the eigenvalue `τ`. -/
structure IsLowInf (l b J a : ℝ) (u : Site → ℝ) (τ : ℝ) : Prop where
  -- the limit in the definition of `lowI` exists
  conv : ∀ x y : Site, Tendsto (fun Λ : Finset Site => lowK l b J a Λ x y) atTop (𝓝 (lowI l b J a x y))
  -- the volume of the sphere is finite
  vol : Summable (vS a)
  nonneg : ∀ x, 0 ≤ u x
  norm : HasSum (fun x => vS a x * u x ^ 2) (∑' x, vS a x)
  eigen : ∀ x, HasSum (fun z => vS a z * (lowI l b J a x z * u z)) (τ * u x)
  largest : ∀ (S : Finset Site) (f : Site → ℝ), ∑ x ∈ S, vS a x * (f x * ∑ z ∈ S, vS a z * (lowI l b J a x z * f z)) ≤ τ * ∑ x ∈ S, vS a x * f x ^ 2

/-- **Light fields on the infinite lattice.** -/
def LightFull : Prop :=
  ∀ l b J a, SeqInf l b J a → ∃ (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ : ℕ → ℝ),
    -- the size of the cubes, and the lowest modes of the infinite lattice
    Tendsto (fun n => a n * N n) atTop atTop ∧ (∀ᶠ n in atTop, IsLowInf (l n) (b n) (J n) (a n) (u n) (τ n)) ∧ Tendsto τ atTop (𝓝 (1 / 2)) ∧
    (∀ᶠ n in atTop, Summable fun x => vS (a n) x * (u n x - 1) ^ 2) ∧ Tendsto (fun n => ∑' x, vS (a n) x * (u n x - 1) ^ 2) atTop (𝓝 0) ∧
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
