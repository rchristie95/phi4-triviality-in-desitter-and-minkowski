module

public import DSTriviality.StatementLightGap
public import DSTriviality.StatementTune

/-!
# Bounded bare masses at a small fixed coupling: a **conditional** theorem

The model is `φ⁴` with one component on `ℤ⁴` in the units of the hypothesis: nearest neighbour coupling `J = 1` and the single-spin weight `exp(-(g/4) s⁴ - b s²)`, where the bare coupling `g > 0` is small **and fixed**.

**The hypothesis.**  `RGInput L g` collects what is taken from

> R. Bauerschmidt, G. Slade, A. Tomberg, B. C. Wallace, *Finite-order correlation length for 4-dimensional weakly self-avoiding walk and |φ|⁴ spins*, arXiv:1511.02790,

for one component (`n = 1`).  With their notation, `Λ_N = ℤ⁴/L^N ℤ⁴`, `U(φ) = ∑ (¼ g φ⁴ + ½ ν φ² + ½ φ(-Δφ))` (1.1), `G_{x,N}(g,ν) = ⟨φ₀ φ_x⟩` (1.3):

* `twoPt`, `susc`: the limits (1.3) and (1.6) along `Λ_N` exist for `ν = ν_c + ε` and small `ε > 0`;
* `div`: (1.7), `χ(g, ν_c + ε) ∼ A ε⁻¹ (log ε⁻¹)^{1/3}` with `A > 0`;
* `crit`, `decay`: (1.8), `lim_{ε ↓ 0} lim_N G_{x,N}(g, ν_c + ε)` exists and is `∼ (1 + z) (-Δ)⁻¹_{0x}` as `|x| → ∞`, with `1 + z > 0`;
* `length`: their Theorem 1.1, (1.13), for `p = 2`, squared: `ξ₂² = ∑ |x|² G_x / χ ∼ c₂² (A/(1 + z)) ε⁻¹ (log ε⁻¹)^{1/3}`.  The constant (1.12) is `c₂² = ∫ |x|² (-Δ + 1)⁻¹_{0x} dx = 8`.

(1.7) and (1.8) are quoted there from Bauerschmidt, Brydges and Slade, J. Stat. Phys. 157 (2014) 692, and from Slade and Tomberg, arXiv:1412.2668.  `PublishedRG` says that `RGInput L g` holds for all large `L` and all `0 < g < g₀(L)`, as in their
theorem.  **These theorems are published, but they are not proved in Lean.**  Everything below is proved in Lean from `RGInput L g` for one `L ≥ 2`.

**The conclusion** `BoundedMass g`.  There is exactly one `b` for which the model is critical on `ℤ⁴`, and there is one `Z > 0` (it is `1 + z`) such that:

* `exist`: the states exist, at the critical point and on the sphere for every bare mass, so the other statements are not empty;
* `flat`: at the critical point, `a³ ∑ f(a x) φ_x` converges in law, along **every** sequence `a → 0`, to the massless free field with covariance `Z/(4π²|x - y|²)`;
* `resp`: on the sphere, with the bare mass `M² = 2 - t` in a site term, condition (R) holds for all `|t| ≤ T` and all small `a`, with one constant;
* `sphere`: for all `a_n → 0` and all bounded `t_n`, of either sign, `a³ ∑ Ω³ h φ` converges in law to the Gaussian field with covariance `Z/(4π²|p - q|²)`.  This is `Z` times the inverse of `-Δ + 2` (`ConformalField`).  The bare mass is invisible in the limit.

**What is not said.**
* The theorem is conditional on `RGInput`.  No statement here is proved without it.
* No rate, and nothing about `t_n → ±∞`.
* Nothing about Ising spins, the mass in the couplings (bond form), or larger `g`; no uniformity as `g → 0`.
* Nothing about light fields at fixed coupling: only the mass `M² = 2` of the limit occurs for bounded bare masses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace FlatTriviality

/-! ### The model on the torus -/

/-- The torus `ℤ⁴/nℤ⁴`. -/
abbrev Tor (n : ℕ) := Fin 4 → ZMod n

/-- The energy (1.1): `∑ (¼ g φ⁴ + ½ ν φ² + ½ φ(-Δφ))`, with `(-Δφ)_x = ∑_i (2 φ_x - φ_{x+e_i} - φ_{x-e_i})`. -/
noncomputable def torU (n : ℕ) [NeZero n] (g ν : ℝ) (φ : Tor n → ℝ) : ℝ :=
  ∑ x, (1 / 4 * g * φ x ^ 4 + 1 / 2 * ν * φ x ^ 2 + 1 / 2 * (φ x * ∑ i, (2 * φ x - φ (x + Pi.single i 1) - φ (x - Pi.single i 1))))

/-- The two-point function (1.3) on the torus, `⟨φ_0 φ_x⟩`. -/
noncomputable def torG (n : ℕ) [NeZero n] (g ν : ℝ) (x : Tor n) : ℝ :=
  (∫ φ : Tor n → ℝ, φ 0 * φ x * Real.exp (-torU n g ν φ)) / ∫ φ : Tor n → ℝ, Real.exp (-torU n g ν φ)

/-- The point of the torus below a point of `ℤ⁴`. -/
def toTor (n : ℕ) (x : Site) : Tor n := fun i => (x i : ZMod n)

/-- `ε⁻¹ (log ε⁻¹)^{1/3}`. -/
noncomputable def logLaw (ε : ℝ) : ℝ := ε⁻¹ * Real.log ε⁻¹ ^ (1 / 3 : ℝ)

/-! ### The hypothesis -/

/-- The published theorems for the constants `ν_c`, `z`, `A`, on the tori of side `L^N`.  `G ε`, `χ ε` are the two-point function and the susceptibility at `ν_c + ε`, and `Gc` is the critical two-point function. -/
structure RGLimits (L : ℕ) [NeZero L] (g νc z A : ℝ) (G : ℝ → Site → ℝ) (χ : ℝ → ℝ) (Gc : Site → ℝ) : Prop where
  z_pos : 0 < 1 + z
  A_pos : 0 < A
  /-- (1.3) -/
  twoPt : ∀ᶠ ε in 𝓝[>] 0, ∀ x, Tendsto (fun N : ℕ => torG (L ^ N) g (νc + ε) (toTor (L ^ N) x)) atTop (𝓝 (G ε x))
  /-- (1.6) -/
  susc : ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun N : ℕ => ∑ x, torG (L ^ N) g (νc + ε) x) atTop (𝓝 (χ ε))
  /-- (1.7) -/
  div : Tendsto (fun ε => χ ε / (A * logLaw ε)) (𝓝[>] 0) (𝓝 1)
  /-- (1.8), existence of the critical two-point function -/
  crit : ∀ x, Tendsto (fun ε => G ε x) (𝓝[>] 0) (𝓝 (Gc x))
  /-- (1.8), its decay; `h` is `(-Δ)⁻¹` -/
  decay : ∀ h, IsFree h → Tendsto (fun x => Gc x / ((1 + z) * h x)) cofinite (𝓝 1)
  /-- Theorem 1.1, (1.13), for `p = 2` -/
  length : Tendsto (fun ε => ((∑' x, (∑ i, (x i : ℝ) ^ 2) * G ε x) / χ ε) / (8 * (A / (1 + z)) * logLaw ε)) (𝓝[>] 0) (𝓝 1)

/-- **The hypothesis**, for one `L` and one `g`. -/
def RGInput (L : ℕ) (g : ℝ) : Prop := ∃ _ : NeZero L, ∃ νc z A G χ Gc, RGLimits L g νc z A G χ Gc

/-- The published theorem: `L` large, and `g` small depending on `L`. -/
def PublishedRG : Prop := ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g < g₀ → RGInput L g

/-! ### The conclusion -/

/-- `∬ f(p) h(q)/(4π²|p - q|²)` on the sphere. -/
noncomputable def greenCov (f h : C(S4, ℝ)) : ℝ := ∫ z : S4 × S4, f z.1 * h z.2 * green z.1 z.2 ∂area.prod area

/-- `∬ f(x) h(y)/(4π²|x - y|²)` on `ℝ⁴`. -/
noncomputable def masslessCov (f h : Test) : ℝ := ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), f z.1 * h z.2 * (1 / (4 * Real.pi ^ 2) * invSq z)

/-- The limits at the coupling `g` and the critical `b`, with the field strength `Z`. -/
structure BoundedMassAt (g b Z : ℝ) : Prop where
  Z_pos : 0 < Z
  /-- States exist, for bare masses of either sign. -/
  exist : (∃ μ, State (phiSpin (g / 4) b) 1 μ) ∧ ∀ a t : ℝ, ∃ σ, StateK (phiSpin (g / 4) b) (siteK 1 a (2 - t)) σ
  flat : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State (phiSpin (g / 4) b) 1 (μ n)) →
    ∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * ∑' x : Site, f (fun i => a n * x i) * φ x : ℝ) : ℂ)) ∂(μ n : Measure (Site → ℝ))) atTop
      (𝓝 (Real.exp (-(Z * masslessCov f f) / 2)))
  resp : ∀ T : ℝ, ∃ Sig a₀ : ℝ, 0 < a₀ ∧ ∀ a t : ℝ, 0 < a → a ≤ a₀ → |t| ≤ T → ∀ σ, StateK (phiSpin (g / 4) b) (siteK 1 a (2 - t)) σ → ∀ x, respS 1 a σ x ≤ Sig
  sphere : ∀ a t : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∃ T, ∀ n, |t n| ≤ T) → ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ),
    (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) →
    ∀ h : C(S4, ℝ), Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop
      (𝓝 (Real.exp (-(Z * greenCov h h) / 2)))

/-- **Bounded bare masses at the coupling `g`.** -/
def BoundedMass (g : ℝ) : Prop := (∃! b, Critical (phiSpin (g / 4) b) 1) ∧ ∃ Z, ∀ b, Critical (phiSpin (g / 4) b) 1 → BoundedMassAt g b Z

/-- The theorem for one coupling: `∀ L g, 2 ≤ L → 0 < g → RGInput L g → BoundedMass g`. -/
def SmallCoupling : Prop := ∀ (L : ℕ) (g : ℝ), 2 ≤ L → 0 < g → RGInput L g → BoundedMass g

/-- The theorem in the form of the paper: if the published theorem holds, then there is `g₀ > 0` such that `BoundedMass g` for all `0 < g < g₀`. -/
def SmallCoupling' : Prop := PublishedRG → ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g < g₀ → BoundedMass g

end FlatTriviality
