import RealTime.LatWDefs
import RealTime.WallStatement

/-!
# Real-time correlation functions of the lattice models on anti-de Sitter space: the statements

The `φ⁴` and Ising models on the half-space `x₃ > 0` of `ℤ⁴` are lattice models on Euclidean anti-de Sitter space in Poincaré coordinates.  Coordinate `0` is the time; every state on the half-space has a Hilbert space, a transfer matrix and a unitary
evolution in Poincaré time (`Theory`, `LatStatement.lean`).  This file says that the correlation functions of the fields at sharp times, with arbitrary real times between them, converge to those of a free field.

* `WordsSmall`: `φ⁴` at small fixed coupling and `M² = -2`, **along every sequence of spacings**, no subsequences.  The limit is the free field on anti-de Sitter space with `Δ = 2`.
* `WordsCrit`: critical models on most scales, with any bare masses `M²_n ≥ -2`, along every subsequence along which the Euclidean fields converge; the limit has the covariance `C` of that subsequence, which is not identified here.

What is not said: nothing about global time, in which the energies are discrete; nothing about rates, or about uniformity in the times; nothing about fields smeared in real time; the test functions have compact support inside the open half-space, so nothing is said about the field at
the boundary; the operators are the bounded functions `exp(i φ(h))`, and moments are treated in a separate statement.
-/

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace RealTime.Lat

open FlatTriviality
open RealTime.AdsT (HTest PosT FieldLim)

/-- **Convergence of the real-time correlation functions on the half-space** for the states `σ_n`, at the spacings `a_n` and with the normalisations `q_n` of the field, to those of the Gaussian field with covariance `C`.
For all realisations of the lattice theories and every realisation of the theory in real Poincaré time of `C` (`AdsT.Theory`), with its exponential vectors `e` (`Coherent`), its time-zero one-particle vectors `ψ h` and the operators `A h = exp(i φ(h))`:
* the evolution: `⟨v_n f, E_n(z/a_n) v_n g⟩ → ⟨v f, E(z) v g⟩` for `Re z ≥ 0`, in particular for real times `z = i s`;
* words: `⟨v_n f, exp(i φ_n(h₁)) E_n(z₁/a_n) exp(i φ_n(h₂)) E_n(z₂/a_n) ⋯ v_n g⟩ → ⟨v f, exp(i φ(h₁)) E(z₁) exp(i φ(h₂)) E(z₂) ⋯ v g⟩`, where `φ_n(h)` is the lattice field at the sharp time zero, smeared over space only;
* in the vacuum the limit is `exp(-wick)`, an explicit function of the one-particle vectors. -/
def AdsWords (a q : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (C : HTest → HTest → ℝ) : Prop :=
  ∀ (H : ℕ → Type) [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] (v : ∀ n, Fut → H n) (T : ∀ n, H n →L[ℂ] H n) (W : ∀ n, ((Fin 3 → ℤ) →₀ ℝ) → H n →L[ℂ] H n)
    (E : ∀ n, ℂ → H n →L[ℂ] H n), (∀ n, Theory (σ n) (v n) (T n) (W n) (E n)) →
  ∀ (G K : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (w : HTest → G) (EE : ℂ → G →L[ℂ] G) (P : (Fin 3 → ℝ) → G →L[ℂ] G)
    (k : HTest → K) (E₁ : ℂ → K →L[ℂ] K) (P₁ : (Fin 3 → ℝ) → K →L[ℂ] K), AdsT.Theory C w EE P k E₁ P₁ →
  (∀ f g, PosT f → PosT g → ∀ F F' : ℕ → Fut, (∀ n, (F n).1 = smearA (q n) (a n) f) → (∀ n, (F' n).1 = smearA (q n) (a n) g) → ∀ z : ℂ, 0 ≤ z.re →
    Tendsto (fun n => inner ℂ (v n (F n)) (E n (z / a n) (v n (F' n)))) atTop (𝓝 (inner ℂ (w f) (EE z (w g))))) ∧
  ∀ e : K → G, Coherent C w EE k E₁ e → ∀ (ψ : SpaceTest → K) (A : SpaceTest → G →L[ℂ] G), (∀ h, IsAdsSharp k h (ψ h)) → (∀ h, IsWeylOp e (ψ h) (A h)) →
  (∀ f g, PosT f → PosT g → ∀ F F' : ℕ → Fut, (∀ n, (F n).1 = smearA (q n) (a n) f) → (∀ n, (F' n).1 = smearA (q n) (a n) g) → ∀ l : List (ℂ × SpaceTest), (∀ p ∈ l, 0 ≤ p.1.re) →
    Tendsto (fun n => inner ℂ (v n (F n)) (word (fun h => W n (sharpA (q n) (a n) h)) (fun z => E n (z / a n)) l (v n (F' n)))) atTop (𝓝 (inner ℂ (w f) (word A EE l (w g))))) ∧
  ∀ l : List (ℂ × SpaceTest), (∀ p ∈ l, 0 ≤ p.1.re) →
    Tendsto (fun n => inner ℂ (v n nul) (word (fun h => W n (sharpA (q n) (a n) h)) (fun z => E n (z / a n)) l (v n nul))) atTop (𝓝 (Complex.exp (-wickA E₁ ψ l)))

/-- **The objects in `AdsWords` exist**: the lattice theories of the states `σ_n`; the vectors `F n` of smeared fields (the spacings are positive); the theory of `C` in real time; and in *every* such theory with a complete one-particle space the exponential vectors,
the one-particle vectors `ψ h` and the operators `A h`. -/
def AdsObjects (a q : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (C : HTest → HTest → ℝ) : Prop :=
  (∀ n, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (v : Fut → H) (T : H →L[ℂ] H) (W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H) (E : ℂ → H →L[ℂ] H), Theory (σ n) v T W E) ∧
  (∀ f, PosT f → ∀ n, 0 < a n → ∃ F : Fut, F.1 = smearA (q n) (a n) f) ∧ AdsT.HRealTime C ∧
  ∀ (G K : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (w : HTest → G) (EE : ℂ → G →L[ℂ] G) (P : (Fin 3 → ℝ) → G →L[ℂ] G)
    (k : HTest → K) (E₁ : ℂ → K →L[ℂ] K) (P₁ : (Fin 3 → ℝ) → K →L[ℂ] K), AdsT.Theory C w EE P k E₁ P₁ →
    ∃ e : K → G, Coherent C w EE k E₁ e ∧ ∃ (ψ : SpaceTest → K) (A : SpaceTest → G →L[ℂ] G), (∀ h, IsAdsSharp k h (ψ h)) ∧ ∀ h, IsWeylOp e (ψ h) (A h)

/-- The normalisation of the library at the scale `L`: with it `smearA` is the field `TA (Sig μ L) L` of `AdsTime` and `AdsLatticeLimit`. -/
noncomputable def qL (L : ℕ → ℕ) (μ : ℕ → ProbabilityMeasure (Site → ℝ)) (n : ℕ) : ℝ := (L n : ℝ) ^ 3 / √(Sig (μ n) (L n))

/-- **`φ⁴` at small fixed coupling on the half-space at `M² = -2`: convergence in real time along every sequence of spacings.**  For `0 < l ≤ l₀` there is one critical `b` at the coupling `1`, the states exist, `ζ(a) → r` with `0 < r ≤ 1`, and
* for **every** sequence of real spacings `a_n → 0`, with the field `y₃ χ`, `χ = φ/a`, divided by the constant `√(r unit)`, and
* for **every** sequence of integer scales `L_n → ∞`, `a_n = 1/L_n`, with the normalisation of the library,
the evolution in Poincaré time and all words of fields at sharp times converge to those of the theory with covariance `two`, the free field on anti-de Sitter space with `Δ = 2` (`TwoTheory`: its energies in global time are `0, 2, 3, 4, …`). -/
def WordsSmall : Prop := ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → (∃! b, Critical (phiSpin l b) 1) ∧ ∀ b, Critical (phiSpin l b) 1 →
  (∃ σ, AdsState (phiSpin l b) (phiK 1 (-2)) σ) ∧
  (∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Tendsto (Gap.zeta (phiSpin l b) 1) (𝓝[>] 0) (𝓝 r) ∧
    ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, AdsState (phiSpin l b) (phiK 1 (-2)) (σ n)) →
      AdsWords a (fun _ => √(1 / (r * unit))) σ Wall.two ∧ AdsObjects a (fun _ => √(1 / (r * unit))) σ Wall.two) ∧
  ∀ L μ σ, Seq (phiSpin l b) phiK (fun _ => 1) (fun _ => -2) L μ σ → AdsWords (fun n => 1 / L n) (qL L μ) σ Wall.two ∧ AdsObjects (fun n => 1 / L n) (qL L μ) σ Wall.two

/-- **The critical models on the half-space on most scales.**  There is a set `E` of scales of density zero, which depends on the single-spin law and on the couplings `K` only, such that for all bare masses `M²_n ≥ -2` and all scales `L_n → ∞` which avoid it: the Euclidean fields converge
along a subsequence, and along every such subsequence the real-time correlation functions converge to those of the limit.  The limit `C` may depend on the subsequence.  The bare masses may be unbounded; then the limit may be zero, its Hilbert
space contains only the vacuum, and the statement has no content.  For bounded bare masses there are particles on most scales (`AdsParticle`). -/
def WordsCrit (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∀ J, Critical ρ J → ∃ E : Set ℕ, DensityZero E ∧
  ∀ M2 L μ σ, Seq ρ K (fun _ => J) M2 L μ σ → (∀ n, Nat.log 2 (L n) ∉ E) →
    (∃ (ns : ℕ → ℕ) (C : HTest → HTest → ℝ), StrictMono ns ∧ FieldLim (L ∘ ns) (μ ∘ ns) (σ ∘ ns) C) ∧
    ∀ (ns : ℕ → ℕ) (C : HTest → HTest → ℝ), StrictMono ns → FieldLim (L ∘ ns) (μ ∘ ns) (σ ∘ ns) C →
      AdsWords (fun n => 1 / (L ∘ ns) n) (qL (L ∘ ns) (μ ∘ ns)) (σ ∘ ns) C ∧ AdsObjects (fun n => 1 / (L ∘ ns) n) (qL (L ∘ ns) (μ ∘ ns)) (σ ∘ ns) C

end RealTime.Lat
