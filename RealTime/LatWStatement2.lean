import RealTime.LatWConc3
import RealTime.LatWStatement

/-!
# The limits in the free theory on anti-de Sitter space: statements

`FreeTheory .adS` (`StatementCurved.lean`) is the free quantum field on anti-de Sitter space, with its unitary representation `Γ` of the isometries.  The translations `x₀ ↦ x₀ + b₀`, `x₁ ↦ x₁ + b₁`, `x₂ ↦ x₂ + b₂` of the Poincaré coordinates are
isometries, `para b`, and `Γ (para (b₀, 0, 0))` is the evolution in Poincaré time.

* `PoincareAll`: this theory is the theory in real Poincaré time (`AdsT.Theory`) of the Euclidean field on the half-space, for all three fields of the library.
* `WordsFree`: for `φ⁴` at small fixed coupling at `M² = -2` the real-time correlation functions of the lattice fields converge, along every sequence of spacings, to those of the free field with `Δ = 2`, with the evolution given by the isometries.

The space-time seen here is the Poincaré patch; `Γ (clock t)`, the evolution in global time, acts on the same space, but is not obtained as a limit of an evolution on the lattice.
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace RealTime.Lat

open FlatTriviality
open RealTime.AdsT (HTest PosT tvec)
open DSTriviality.Mink (hp quart)

/-- **The free field on anti-de Sitter space is the theory in Poincaré time of the Euclidean field with covariance `covH g`.**  The theory exists (`Continues`), and in every realisation of it there are `kk, E₁, v, E` such that
* they form the theory `AdsT.Theory`, where the translations of space are the isometries `para a`, with the exponential vectors `e` of the free theory;
* the vectors `kk f` are the vectors `q f` of the free theory (for supports strictly at positive times; nothing is said here about the others);
* `E₁ z = exp(-zH)` shifts the time of the complex points: `E₁ z (k (y₀, y₁, y₂, y₃)) = k (y₀ + z, y₁, y₂, y₃)`, Euclidean times;
* at real times, `z = i s`, the evolution is the isometry `x₀ ↦ x₀ - s`, on one particle and on the Fock space;
* the one-particle vector `ψ` of the field at the sharp time zero, smeared with `h`, if it exists (for `Δ = 2` it does, by `WordsSmall`), has inner products with the vectors `k V` given by the two-point function at the real points `pt0 y` of anti-de Sitter space with `x₀ = 0`, with `dy₀ dy₁ dy₂/y₂⁴`.
This is the 4-volume without the differential of the time, not the induced volume `dy₀ dy₁ dy₂/y₂³` of the slice. -/
def PoincareTime (W : ℂ → ℂ) (Δ : ℤ) (g : ℝ → ℝ) : Prop := Continues .adS W Δ (halfE g) ∧
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : (halfE g).T → K), Particle .adS W Δ (halfE g) k w U q →
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H), FreeTheory .adS (halfE g) w U q e Γ Φ →
  ∃ (kk : HTest → K) (E₁ : ℂ → K →L[ℂ] K) (v : HTest → H) (E : ℂ → H →L[ℂ] H),
    AdsT.Theory (fun f h => covH g f.1 h.1) v E (fun a => Γ (para a)) kk E₁ (fun a => U (para a)) ∧ Coherent (fun f h => covH g f.1 h.1) v E kk E₁ e ∧
    (∀ f, Str f → kk f = q ⇑f.1) ∧ (∀ z : ℂ, 0 ≤ z.re → ∀ y ∈ quart, E₁ z (k (hp y)) = k (hpc y (y 0 + z))) ∧
    (∀ s : ℝ, E₁ (Complex.I * s) = U (para (tvec (-s))) ∧ E (Complex.I * s) = Γ (para (tvec (-s)))) ∧
    ∀ (h : SpaceTest) (ψ : K), IsAdsSharp kk h ψ → ∀ V, Tube .adS V → inner ℂ (k V) ψ = ∫ y : Fin 3 → ℝ, (h.1 y : ℂ) * (((y 2 ^ 4)⁻¹ : ℝ) * W (formC .adS (real (pt0 y)) (bar V)))

/-- The three fields of the library: `Δ = 1` and `Δ = 2`, and their mean. -/
def PoincareAll : Prop := (∀ b, Isom .adS (para b)) ∧ (∀ a b, para a * para b = para (a + b)) ∧ PoincareTime wHalf 1 greenHalf ∧ PoincareTime w1 1 green1 ∧ PoincareTime w2 2 green2

/-- A word with the real times `s_j`: the arguments of the evolutions are `i s_j`. -/
noncomputable def realWord (l : List (ℝ × SpaceTest)) : List (ℂ × SpaceTest) := l.map fun p => (Complex.I * p.1, p.2)

/-- **Convergence to the free theory with `Δ = 2` at real times**, for states `σ_n` at spacings `a_n`.  For all realisations of the lattice theories and every realisation of the free theory on anti-de Sitter space there are the one-particle vectors `ψ h` of
the field at time zero, which are determined by their inner products with the total set `k V`, and the operators `A h = exp(i φ(h))`, such that for all real times `s_j`, positive or negative, and all test functions `h_j` on space:
`⟨Ω_n, exp(i φ_n(h₁)) exp(-i s₁ H_n/a_n) exp(i φ_n(h₂)) exp(-i s₂ H_n/a_n) ⋯ Ω_n⟩ → ⟨Ω, exp(i φ(h₁)) Γ(-s₁) exp(i φ(h₂)) Γ(-s₂) ⋯ Ω⟩`, where `Γ(-s)` is the isometry `x₀ ↦ x₀ - s` and `Ω = e 0` is the vacuum.
The same holds between the vectors of fields `f`, `g` at positive Euclidean times. -/
def AdsFree (a q : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop :=
  ∀ (Hn : ℕ → Type) [∀ n, NormedAddCommGroup (Hn n)] [∀ n, InnerProductSpace ℂ (Hn n)] [∀ n, CompleteSpace (Hn n)] (v : ∀ n, Fut → Hn n) (T : ∀ n, Hn n →L[ℂ] Hn n) (Wn : ∀ n, ((Fin 3 → ℤ) →₀ ℝ) → Hn n →L[ℂ] Hn n)
    (E : ∀ n, ℂ → Hn n →L[ℂ] Hn n), (∀ n, Theory (σ n) (v n) (T n) (Wn n) (E n)) →
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (qq : (halfE green2).T → K), Particle .adS w2 2 (halfE green2) k w U qq →
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H), FreeTheory .adS (halfE green2) w U qq e Γ Φ →
  ∃ (ψ : SpaceTest → K) (A : SpaceTest → H →L[ℂ] H),
    (∀ h V, Tube .adS V → inner ℂ (k V) (ψ h) = ∫ y : Fin 3 → ℝ, (h.1 y : ℂ) * (((y 2 ^ 4)⁻¹ : ℝ) * w2 (formC .adS (real (pt0 y)) (bar V)))) ∧ (∀ h, IsWeylOp e (ψ h) (A h)) ∧
    (∀ l : List (ℝ × SpaceTest), Tendsto (fun n => inner ℂ (v n nul) (word (fun h => Wn n (sharpA (q n) (a n) h)) (fun z => E n (z / a n)) (realWord l) (v n nul))) atTop
      (𝓝 (inner ℂ (e 0) (word A (fun z => Γ (para (tvec (-z.im)))) (realWord l) (e 0))))) ∧
    ∀ f g : HTest, Str f → Str g → ∀ F F' : ℕ → Fut, (∀ n, (F n).1 = smearA (q n) (a n) f) → (∀ n, (F' n).1 = smearA (q n) (a n) g) → ∀ l : List (ℝ × SpaceTest),
      Tendsto (fun n => inner ℂ (v n (F n)) (word (fun h => Wn n (sharpA (q n) (a n) h)) (fun z => E n (z / a n)) (realWord l) (v n (F' n)))) atTop
        (𝓝 (inner ℂ ((Real.exp (-(Wall.two f f) / 2) : ℂ) • e (Complex.I • qq ⇑f.1)) (word A (fun z => Γ (para (tvec (-z.im)))) (realWord l) ((Real.exp (-(Wall.two g g) / 2) : ℂ) • e (Complex.I • qq ⇑g.1)))))

/-- **`φ⁴` at small fixed coupling on the half-space at `M² = -2` converges at real times to the free field on anti-de Sitter space with `Δ = 2`**, along every sequence of real spacings `a_n → 0`, with the field divided by the constant `√(r unit)`, and along every sequence
of integer scales with the normalisation of the library.  (States exist: `WordsSmall`.) -/
def WordsFree : Prop := ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → (∃! b, Critical (phiSpin l b) 1) ∧ ∀ b, Critical (phiSpin l b) 1 →
  (∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Tendsto (Gap.zeta (phiSpin l b) 1) (𝓝[>] 0) (𝓝 r) ∧
    ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, AdsState (phiSpin l b) (phiK 1 (-2)) (σ n)) → AdsFree a (fun _ => √(1 / (r * unit))) σ) ∧
  ∀ L μ σ, Seq (phiSpin l b) phiK (fun _ => 1) (fun _ => -2) L μ σ → AdsFree (fun n => 1 / L n) (qL L μ) σ

end RealTime.Lat
