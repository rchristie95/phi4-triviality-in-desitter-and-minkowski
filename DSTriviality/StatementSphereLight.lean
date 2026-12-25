module

public import DSTriviality.StatementSphere2

/-!
# Light fields on the sphere, at vanishing coupling: the law of the average

The lattice and the action are those of `StatementSphere2.lean`: `aℤ⁴` in stereographic coordinates, and `φ⁴` spins with couplings `siteK`, where `M²` is the bare mass of the field on the sphere of radius one.
In units with kinetic coefficient one the field on the sphere is `χ_x = √J φ_x/(a conf(ax))`, the volume of a site is `(a conf(ax))⁴`, and the interaction is `(λ/4) χ⁴` with `λ = 4l/J²`.  The nearest-neighbour coupling `J` is the critical one
of flat space, so `M² = 2` is the critical flat model, and a light field has `M²` near `0`.

`LightMean` says: if `λ log^{3/2}` of the range tends to zero, then for each real `κ` there are bare masses `M²_n → 0` for which the average `Y = λ^{1/4} V⁻¹∫χ` converges in law to the density
`exp(-V (y⁴/4 + κ y²/2))`, `V = 8π²/3` the volume of the sphere, up to its normalisation.  A shift of `M²_n` by `θ√λ` is a shift of `κ` by `θ`.  So **the average of a light field is not Gaussian**, although the coupling tends to zero.
This is the law of Starobinsky and Yokoyama for the zero mode.

**What is not said.**
* Nothing at a fixed coupling, and nothing for couplings that vanish like `1/log^{3/2}` or more slowly.
* The regions `Λ_n` are finite, with free boundary conditions.  In the coordinates of the sphere they exhaust it as `n → ∞`; the infinite lattice is not covered.
* The masses `M²_n` are not computed: `M²_n → 0` is all that is said, not that `M²_n/√λ_n → κ`.
* Only the average over the whole sphere.  The other modes are not in this file.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- The volume of the part of the sphere that belongs to the sites in `Λ`. -/
noncomputable def volL (a : ℝ) (Λ : Finset Site) : ℝ := ∑ x ∈ Λ, (a * cf a x) ^ 4

/-- The coupling on the sphere: the interaction is `(λ/4) χ⁴`. -/
noncomputable def lamL (l J : ℝ) : ℝ := 4 * l / J ^ 2

/-- `Y = λ^{1/4} V⁻¹∫χ`, with `χ_x = √J φ_x/(a conf(ax))`. -/
noncomputable def avgL (l J a : ℝ) (Λ : Finset Site) (φ : Site → ℝ) : ℝ := √√(lamL l J) * ((∑ x ∈ Λ, (a * cf a x) ^ 4 * (√J * φ x / (a * cf a x))) / volL a Λ)

/-- The density `exp(-V (y⁴/4 + κ y²/2))`, `V = 8π²/3`, not normalised. -/
noncomputable def quartL (κ y : ℝ) : ℝ := Real.exp (-(8 * Real.pi ^ 2 / 3 * (y ^ 4 / 4 + κ * y ^ 2 / 2)))

/-- Expectation under this density. -/
noncomputable def meanL (κ : ℝ) (f : ℝ → ℝ) : ℝ := (∫ y, f y * quartL κ y) / ∫ y, quartL κ y

/-- A sequence of lattice models: `φ⁴` spins with the density `exp(-l s⁴ - b s²)`, critical couplings `J`, spacings `a → 0`, and finite regions `Λ` that exhaust the sphere. -/
structure SeqLight (l b J a : ℕ → ℝ) (N : ℕ → ℕ) (Λ : ℕ → Finset Site) : Prop where
  quartic : ∀ n, 0 < l n
  crit : ∀ n, Critical (phiSpin (l n) (b n)) (J n)
  pos : ∀ n, 0 < a n
  lim : Tendsto a atTop (𝓝 0)
  inside : ∀ n, Λ n ⊆ cube (N n)
  grow : ∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |a n * x i| ≤ r) → x ∈ Λ n
  -- the coupling tends to zero faster than `1/log^{3/2}`
  small : Tendsto (fun n => l n / J n ^ 2 * (1 + Real.log (1 + N n)) ^ (3 / 2 : ℝ)) atTop (𝓝 0)

/-- **The law of the average of a light field.** -/
def LightMean : Prop :=
  -- the second moment determines `κ`, and every positive value occurs
  (∀ s : ℝ, 0 < s → ∃! κ : ℝ, meanL κ (fun y => y ^ 2) = s) ∧
  ∀ l b J a N Λ, SeqLight l b J a N Λ → ∀ κ : ℝ, ∃ M2 : ℕ → ℝ, Tendsto M2 atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n)) (Λ n) (fun φ => avgL (l n) (J n) (a n) (Λ n) φ ^ 2) = meanL κ fun y => y ^ 2) ∧
    ∀ θ : ℝ, ∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (M2 n + θ * √(lamL (l n) (J n)))) (Λ n) fun φ => f (avgL (l n) (J n) (a n) (Λ n) φ)) atTop (𝓝 (meanL (κ + θ) f))

/-- Such sequences exist, for all spacings `a_n → 0` and cubes that grow faster than `1/a_n`. -/
def LightExist : Prop := ∀ (a : ℕ → ℝ) (N : ℕ → ℕ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → Tendsto (fun n => a n * N n) atTop atTop → ∃ l b J, SeqLight l b J a N fun n => cube (N n)

end FlatTriviality
