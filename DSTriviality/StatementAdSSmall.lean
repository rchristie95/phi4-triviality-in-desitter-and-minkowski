module

public import DSTriviality.StatementAdSBF
public import DSTriviality.Statement

/-!
# Anti-de Sitter space with bare masses below `-2`, at small coupling and in a growing region

`AdsSmall` is Theorem `thm:BF` of the paper **without the hypothesis `BD`**, in a restricted setting:

* the coupling is small on the scale of the region: `(l/J²) (1 + log (1 + H))² ≤ c₀`, where `H` is the largest height of the region in lattice units.  So `l` goes to zero as the lattice spacing goes to zero, at least like `1/log²`;
* the model lives in a finite region `V n` of the lattice half-space with heights at most `H n`.  In units of the scale `L n` the regions exhaust the half-space.  Their extent along the boundary is not restricted;
* the coupling `J n` is the critical one.

There are universal constants `c₀, K > 0` such that for bare masses `M² = -2 - t` with `t K ≤ θ < 1`, the variances are bounded, and all limits in law are Gaussian.  They are not zero: the variance of the field smeared with a nonnegative function
that is not zero stays above a positive constant.  The size `s` of the flat field is between two universal constants, so that it does not matter whether one divides by `√s`.

**What is not said.**  Nothing at a fixed coupling, where `BD` remains open.  No covariance of the limits.  The mass is the bare one.  The value of `K` is far from optimal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace FlatTriviality

/-- Models at small coupling in growing regions `V n` of the half-space: `φ⁴` parameters `l_n`, `b_n`, critical couplings `J_n`, offsets `t_n ≥ 0`, scales `L_n → ∞`, heights at most `H_n`; states `μ_n` on `ℤ⁴`, which only give the
size of the field, and the Gibbs measures `σ_n` on `V n` with `M² = -2 - t_n`. -/
structure SeqSmall (c₀ : ℝ) (l b J t : ℕ → ℝ) (L H : ℕ → ℕ) (V : ℕ → Finset Site) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop where
  quartic : ∀ n, 0 < l n
  crit : ∀ n, Critical (phiSpin (l n) (b n)) (J n)
  offset : ∀ n, 0 ≤ t n
  scale : Tendsto L atTop atTop
  slab : ∀ n, ∀ x ∈ V n, 0 < x 3 ∧ x 3 ≤ H n
  grow : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |(x i : ℝ)| ≤ r * L n) → (L n : ℝ) ≤ r * x 3 → x ∈ V n
  small : ∀ᶠ n in atTop, l n / J n ^ 2 * (1 + Real.log (1 + H n)) ^ 2 ≤ c₀
  flat : ∀ n, State (phiSpin (l n) (b n)) (J n) (μ n)
  gibbs : ∀ n, ∀ F : BoundedContinuousFunction (Site → ℝ) ℝ, ∫ φ, F φ ∂(σ n : Measure (Site → ℝ)) = gibbsK (phiSpin (l n) (b n)) (phiK (J n) (-2 - t n)) (V n) F

/-- **Anti-de Sitter space below the conformally coupled mass, at small coupling**, with no hypothesis on the two-point function.  `chiS J 1 L f` is `L⁻⁴ ∑ f χ` with `χ = √J L φ`. -/
def AdsSmall : Prop := ∃ c₀ K c C : ℝ, 0 < c₀ ∧ 0 < K ∧ 0 < c ∧ ∀ l b J t L H V μ σ, SeqSmall c₀ l b J t L H V μ σ → ∀ θ : ℝ, θ < 1 → (∀ᶠ n in atTop, t n * K ≤ θ) →
  -- the size of the flat field
  (∀ᶠ n in atTop, c ≤ sizeS (J n) (μ n) (L n) ∧ sizeS (J n) (μ n) (L n) ≤ C) ∧
  -- bounded variances, and characteristic functions close to those of normal laws
  (∀ f, Inside f → (∃ B : ℝ, ∀ᶠ n in atTop, ∫ φ, chiS (J n) 1 (L n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ)) ≤ B) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (u * chiS (J n) 1 (L n) f φ : ℝ)) ∂(σ n : Measure (Site → ℝ))
      - Real.exp (-u ^ 2 / 2 * ∫ φ, chiS (J n) 1 (L n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ)))) atTop (𝓝 0)) ∧
  -- the variances do not go to zero
  (∀ f, Inside f → (∀ y, 0 ≤ f y) → (∃ y, f y ≠ 0) → ∃ v : ℝ, 0 < v ∧ ∀ᶠ n in atTop, v ≤ ∫ φ, chiS (J n) 1 (L n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ))) ∧
  ∀ (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ), (∀ i, Inside (f i)) →
    -- limits in law exist along subsequences
    (∃ (r : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono r ∧ ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun n => ∫ φ, F (fun i => chiS (J (r n)) 1 (L (r n)) (f i) φ) ∂(σ (r n) : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) ∧
    -- and every limit in law is Gaussian
    ∀ ν : ProbabilityMeasure (Fin k → ℝ), (∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun n => ∫ φ, F (fun i => chiS (J n) 1 (L n) (f i) φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) →
      ∀ c : Fin k → ℝ, ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v

/-- Such sequences exist, for every `c₀ > 0`, all scales, and all offsets. -/
def SmallExist : Prop := ∀ c₀ : ℝ, 0 < c₀ → ∀ (L : ℕ → ℕ) (t : ℕ → ℝ), Tendsto L atTop atTop → (∀ n, 0 ≤ t n) → ∃ l b J H V μ σ, SeqSmall c₀ l b J t L H V μ σ

/-- **The bound `BD` below a height, at small coupling.**  For every `q` with `1 < q < 2` there are constants `c₀, K` such that for finite sets `V` of sites with heights between `1` and `H`, and scales `L ≥ K`,
`L⁻⁴ ∑_{y ∈ V} J L² ⟨φ_x φ_y⟩_V (y₃/L)⁻³ ω(y/L)^q ≤ K (x₃/L)⁻¹ ω(x/L)^q` at `M² = -2`. -/
def BDSmall : Prop := ∀ q : ℝ, 1 < q → q < 2 → ∃ c₀ K : ℝ, 0 < c₀ ∧ 0 < K ∧ ∀ (l b J : ℝ) (L H : ℕ) (V : Finset Site), 0 < l → Critical (phiSpin l b) J → l / J ^ 2 * (1 + Real.log (1 + H)) ^ 2 ≤ c₀ → K ≤ L →
  (∀ x ∈ V, 0 < x 3 ∧ x 3 ≤ H) → ∀ x ∈ V,
    (1 / (L : ℝ)) ^ 4 * ∑ y ∈ V, (J * (L : ℝ) ^ 2 * gibbsK (phiSpin l b) (phiK J (-2)) V fun φ => φ x * φ y) * ((y 3 / L : ℝ) ^ 3)⁻¹ * omg (fun i => y i / L) ^ q
      ≤ K * (x 3 / L : ℝ)⁻¹ * omg (fun i => x i / L) ^ q

end FlatTriviality
