module

public import DSTriviality.StatementLawSeq

/-!
# Anti-de Sitter space with bare masses below `-2`: a conditional theorem, and the sign of the six-point function

`AdsBelow` is Theorem `thm:BF` of the paper.  The half-space `z > 0` in the lattice `(1/L) ℤ⁴`, `φ⁴` spins, the field zero at the boundary, bare mass `M² = -2 - t` with `t ≥ 0`.

**It has one hypothesis that is not proved: `BD`**, a bound for the two-point function at `M² = -2` near the boundary.  Whether it holds is open.  The theorem says: if `BD` holds with the constant `K`, and
`t K s ≤ θ < 1`, where `s` is the size of the flat field, then the variances are bounded and all limits in law are Gaussian (possibly zero).
The second input of the paper, the sign `U₆ ≥ 0` of the six-point Ursell function (Shlosman), is not a hypothesis here: it is proved (`UrsellSix`, and for `φ⁴` in `SixPoint.lean`).

**What is not said.**  That `BD` holds; that the limits are not zero; their covariance.  The offset `t` is the bare one.  At a fixed coupling `s` is expected to stay between positive constants, and then a bounded `t` is expected to give the
renormalised mass `-2` again.  So the masses `-9/4 < M² < -2` at fixed coupling remain open.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace FlatTriviality

/-- `ω(y) = 2 y₃ / (1 + |y|²)`, that is `1 / cosh` of the hyperbolic distance from `(0,0,0,1)`. -/
noncomputable def omg (y : Fin 4 → ℝ) : ℝ := 2 * y 3 / (1 + ∑ i, y i ^ 2)

/-- The size `s = ∫_{|v| ≤ 1} g(0,v) dv` of the flat field, where `g = J L² ⟨φ φ⟩` and `∫ dv` is `L⁻⁴ ∑`. -/
noncomputable def sizeS (J : ℝ) (μ : ProbabilityMeasure (Site → ℝ)) (L : ℕ) : ℝ :=
  (1 / (L : ℝ)) ^ 4 * ∑ v ∈ (cube L).filter fun v => ∑ i, (v i : ℝ) ^ 2 ≤ (L : ℝ) ^ 2, J * (L : ℝ) ^ 2 * ∫ φ, φ 0 * φ v ∂(μ : Measure (Site → ℝ))

/-- The smeared field `s^{-1/2} χ(f)`, with `χ = √J L φ` and `χ(f) = L⁻⁴ ∑ f χ`. -/
noncomputable def chiS (J s : ℝ) (L : ℕ) (f : (Fin 4 → ℝ) → ℝ) (φ : Site → ℝ) : ℝ :=
  ((1 / (L : ℝ)) ^ 4 * ∑' x : Site, f (fun i => x i / L) * (√J * L * φ x)) / √s

/-- A sequence of `φ⁴` models: parameters `l_n`, `b_n` of the density `exp(-l s⁴ - b s²)`, couplings `J_n` up to the critical one, offsets `t_n ≥ 0`, scales `L_n → ∞`, states `μ_n` on `ℤ⁴`, and states on the
half-space, `τ_n` with `M² = -2` and `σ_n` with `M² = -2 - t_n`. -/
structure SeqBelow (l b J t : ℕ → ℝ) (L : ℕ → ℕ) (μ τ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop where
  quartic : ∀ n, 0 < l n
  crit : ∀ n, AtMostCritical (phiSpin (l n) (b n)) (J n)
  offset : ∀ n, 0 ≤ t n
  scale : Tendsto L atTop atTop
  flat : ∀ n, State (phiSpin (l n) (b n)) (J n) (μ n)
  conf : ∀ n, AdsState (phiSpin (l n) (b n)) (phiK (J n) (-2)) (τ n)
  below : ∀ n, AdsState (phiSpin (l n) (b n)) (phiK (J n) (-2 - t n)) (σ n)

/-- **(BD), boundary decay: an open hypothesis.**  `∫ g_D(x,y) y₃⁻³ ω(y)^q dy ≤ K s x₃⁻¹ ω(x)^q` for all points `x` of the half-space and all small spacings, where `g_D = J L² ⟨φ φ⟩` is the two-point function at `M² = -2`.
The integral is the supremum of the finite sums `L⁻⁴ ∑_{y ∈ V}`. -/
def BD (J : ℕ → ℝ) (L : ℕ → ℕ) (μ τ : ℕ → ProbabilityMeasure (Site → ℝ)) (K q : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ x : Site, 0 < x 3 → ∀ V : Finset Site, (∀ y ∈ V, 0 < y 3) →
    (1 / (L n : ℝ)) ^ 4 * ∑ y ∈ V, (J n * (L n : ℝ) ^ 2 * ∫ φ, φ x * φ y ∂(τ n : Measure (Site → ℝ))) * ((y 3 / L n : ℝ) ^ 3)⁻¹ * omg (fun i => y i / L n) ^ q
      ≤ K * sizeS (J n) (μ n) (L n) * (x 3 / L n : ℝ)⁻¹ * omg (fun i => x i / L n) ^ q

/-- **Anti-de Sitter space below the conformally coupled mass**, under the hypothesis `BD`.  (The paper takes `3/2 < q < 2`; the upper bound is not needed.) -/
def AdsBelow : Prop := ∀ l b J t L μ τ σ, SeqBelow l b J t L μ τ σ → ∀ K q θ : ℝ, 3 / 2 < q → BD J L μ τ K q → θ < 1 → (∀ᶠ n in atTop, t n * (K * sizeS (J n) (μ n) (L n)) ≤ θ) →
  -- bounded variances, and characteristic functions close to those of normal laws
  (∀ f, Inside f → (∃ C : ℝ, ∀ᶠ n in atTop, ∫ φ, chiS (J n) (sizeS (J n) (μ n) (L n)) (L n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ)) ≤ C) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (u * chiS (J n) (sizeS (J n) (μ n) (L n)) (L n) f φ : ℝ)) ∂(σ n : Measure (Site → ℝ))
      - Real.exp (-u ^ 2 / 2 * ∫ φ, chiS (J n) (sizeS (J n) (μ n) (L n)) (L n) f φ ^ 2 ∂(σ n : Measure (Site → ℝ)))) atTop (𝓝 0)) ∧
  ∀ (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ), (∀ i, Inside (f i)) →
    -- limits in law exist along subsequences
    (∃ (r : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono r ∧ ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun n => ∫ φ, F (fun i => chiS (J (r n)) (sizeS (J (r n)) (μ (r n)) (L (r n))) (L (r n)) (f i) φ) ∂(σ (r n) : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) ∧
    -- and every limit in law is Gaussian
    ∀ ν : ProbabilityMeasure (Fin k → ℝ), (∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun n => ∫ φ, F (fun i => chiS (J n) (sizeS (J n) (μ n) (L n)) (L n) (f i) φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) →
      ∀ c : Fin k → ℝ, ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v

/-- The states exist, for all masses, with no hypothesis. -/
def BelowExist : Prop := ∀ l b J M2 : ℝ, 0 < l → 0 < J → ∃ σ, AdsState (phiSpin l b) (phiK J M2) σ

/-! ### The sign of the six-point function -/

/-- The Ursell function of six spins, which need not be different: `m₆ - ∑ m₂ m₄ + 2 ∑ m₂ m₂ m₂` over the 15 ways to choose a pair and the 15 pairings. -/
noncomputable def ursell6 {ι : Type} [Fintype ι] [DecidableEq ι] (J : ι → ι → ℝ) (a b c d e f : ι) : ℝ :=
  let m2 := fun x y => isAv J fun s => s x * s y
  let m4 := fun x y z t => isAv J fun s => s x * s y * s z * s t
  isAv J (fun s => s a * s b * s c * s d * s e * s f)
    - (m2 a b * m4 c d e f + m2 a c * m4 b d e f + m2 a d * m4 b c e f + m2 a e * m4 b c d f + m2 a f * m4 b c d e + m2 b c * m4 a d e f + m2 b d * m4 a c e f + m2 b e * m4 a c d f
      + m2 b f * m4 a c d e + m2 c d * m4 a b e f + m2 c e * m4 a b d f + m2 c f * m4 a b d e + m2 d e * m4 a b c f + m2 d f * m4 a b c e + m2 e f * m4 a b c d)
    + 2 * (m2 a b * (m2 c d * m2 e f + m2 c e * m2 d f + m2 c f * m2 d e) + m2 a c * (m2 b d * m2 e f + m2 b e * m2 d f + m2 b f * m2 d e) + m2 a d * (m2 b c * m2 e f + m2 b e * m2 c f + m2 b f * m2 c e)
      + m2 a e * (m2 b c * m2 d f + m2 b d * m2 c f + m2 b f * m2 c d) + m2 a f * (m2 b c * m2 d e + m2 b d * m2 c e + m2 b e * m2 c d))

/-- **`U₆ ≥ 0` for ferromagnetic Ising models.** -/
def UrsellSix : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J : ι → ι → ℝ), (∀ x y, 0 ≤ J x y) → ∀ a b c d e f, 0 ≤ ursell6 J a b c d e f

end FlatTriviality
