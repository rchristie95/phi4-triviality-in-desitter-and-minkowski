module

public import DSTriviality.StatementSphereLight

/-!
# Light fields on the sphere, at vanishing coupling: the average together with the other modes

The setting is that of `StatementSphereLight.lean`: `φ⁴` spins on `aℤ⁴` in stereographic coordinates, `χ_x = √J φ_x/(a conf(ax))` the field on the sphere in units with kinetic coefficient one, `(a conf(ax))⁴` the volume of a site,
coupling `λ → 0` with `λ log^{3/2}` of the range tending to zero, and bare masses `M²_n → 0` for which the average `Y = λ^{1/4} V⁻¹∫χ` converges to the quartic law `meanL κ`.

*The lowest mode.*  Let `G₀` be the two-point function of `χ` in the critical flat model (`M² = 2`).  `u` is a non-negative eigenfunction of the operator with kernel `G₀` for its largest eigenvalue, normalised by `∫u² = V`.
It exists for all large `n`, and `∫(u - 1)² → 0`.

*The other modes.*  `χ - Φ̃ u`, with `Φ̃ = V⁻¹∫uχ`, is the field without its lowest mode, and `psiL f` is its integral against `f`.

`LightModes` says: for all smooth `F` on the sphere, with `f = -Δ F + c`, and all real `s`,

  `⟨exp(i s Y + i ψ(f))⟩ → meanL (κ + θ) (exp(i s ·)) · exp(-½ ∫ F (-Δ F))`.

Real and imaginary part are stated separately; the imaginary part tends to zero.  Since `f` runs through a linear space, this gives the joint characteristic function of `Y` and of `ψ(f_1), …, ψ(f_k)`.  So in the limit
**the average has the quartic law, the other modes are Gaussian with covariance `(-Δ)⁻¹`, and the two are independent**: with `f = -Δ F + c`, the number `∫ F (-Δ F)` is the quadratic form of `(-Δ)⁻¹` on the functions of mean zero, at `-Δ F`.
Each smooth function on the sphere is of the form `-Δ F + c`.  This is standard, and it is not proved here.

**What is not said.**
* `Φ̃` is formed with `u`, not with the constant function `1`.  `Φ̃` is multiplied by a number that grows with `n`, so the convergence `∫(u - 1)² → 0` does not allow one to replace `u` by `1` here.
* Nothing at a fixed coupling, and nothing for couplings that vanish like `1/log^{3/2}` or more slowly.
* The regions `Λ_n` are finite, with free boundary conditions; the infinite lattice is not covered.
* The masses `M²_n` are not computed, and there is no rate.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- The volume of a site. -/
noncomputable def vS (a : ℝ) (x : Site) : ℝ := (a * cf a x) ^ 4

/-- The field on the sphere, `χ_x = √J φ_x/(a conf(ax))`. -/
noncomputable def chiL (J a : ℝ) (φ : Site → ℝ) (x : Site) : ℝ := √J * φ x / (a * cf a x)

/-- The two-point function of `χ` in the critical flat model. -/
noncomputable def lowK (l b J a : ℝ) (Λ : Finset Site) (x y : Site) : ℝ := gibbsK (phiSpin l b) (siteK J a 2) Λ fun φ => chiL J a φ x * chiL J a φ y

/-- `u` is a lowest mode: a non-negative eigenfunction for the largest eigenvalue `τ`, with `∫u² = V`. -/
structure IsLow (l b J a : ℝ) (Λ : Finset Site) (u : Site → ℝ) (τ : ℝ) : Prop where
  nonneg : ∀ x ∈ Λ, 0 ≤ u x
  norm : ∑ x ∈ Λ, vS a x * u x ^ 2 = volL a Λ
  eigen : ∀ x ∈ Λ, ∑ z ∈ Λ, vS a z * (lowK l b J a Λ x z * u z) = τ * u x
  largest : ∀ f : Site → ℝ, ∑ x ∈ Λ, vS a x * (f x * ∑ z ∈ Λ, vS a z * (lowK l b J a Λ x z * f z)) ≤ τ * ∑ x ∈ Λ, vS a x * f x ^ 2

/-- The amplitude `Φ̃ = V⁻¹∫uχ` of the lowest mode. -/
noncomputable def ampL (J a : ℝ) (Λ : Finset Site) (u φ : Site → ℝ) : ℝ := (∑ x ∈ Λ, vS a x * (u x * chiL J a φ x)) / volL a Λ

/-- `ψ(f) = ∫ f (χ - Φ̃ u)`. -/
noncomputable def psiL (J a : ℝ) (Λ : Finset Site) (u : Site → ℝ) (f : S4 → ℝ) (φ : Site → ℝ) : ℝ :=
  ∑ x ∈ Λ, vS a x * (f (stereo fun i => a * x i) * (chiL J a φ x - ampL J a Λ u φ * u x))

/-- **The average and the other modes of a light field.** -/
def LightModes : Prop :=
  ∀ l b J a N Λ, SeqLight l b J a N Λ → ∃ (u : ℕ → Site → ℝ) (τ : ℕ → ℝ),
    (∀ᶠ n in atTop, IsLow (l n) (b n) (J n) (a n) (Λ n) (u n) (τ n)) ∧ Tendsto (fun n => ∑ x ∈ Λ n, vS (a n) x * (u n x - 1) ^ 2) atTop (𝓝 0) ∧
    ∀ κ : ℝ, ∃ M2 : ℕ → ℝ, Tendsto M2 atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n)) (Λ n) (fun φ => avgL (l n) (J n) (a n) (Λ n) φ ^ 2) = meanL κ fun y => y ^ 2) ∧
      ∀ θ : ℝ, ∀ F : R5 → ℝ, ContDiff ℝ 3 F → ∀ c s : ℝ,
        Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n + θ * √(lamL (l n) (J n)))) (Λ n) fun φ =>
          Real.cos (s * avgL (l n) (J n) (a n) (Λ n) φ + psiL (J n) (a n) (Λ n) (u n) (fun p => -sphLap F p + c) φ)) atTop
            (𝓝 (Real.exp (-(∫ p : S4, F p * -sphLap F p ∂area) / 2) * meanL (κ + θ) fun y => Real.cos (s * y))) ∧
        Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n + θ * √(lamL (l n) (J n)))) (Λ n) fun φ =>
          Real.sin (s * avgL (l n) (J n) (a n) (Λ n) φ + psiL (J n) (a n) (Λ n) (u n) (fun p => -sphLap F p + c) φ)) atTop (𝓝 0)

end FlatTriviality
