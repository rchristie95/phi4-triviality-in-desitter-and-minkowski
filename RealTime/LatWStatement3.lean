import RealTime.LatWTwo
import RealTime.LatWStatement

/-!
# Two-point functions of the field itself at real times: statements

The statements of `LatStatement.lean` and `LatWStatement.lean` are about the bounded operators `exp(i φ(h))`.  Here are the two-point functions of the unbounded field: `⟨φ_n(h) Ω_n, e^{-i s H_n/a_n} φ_n(h') Ω_n⟩`, where `φ_n(h)` is the lattice field at the sharp
time zero, smeared with `h` over space only, and `φ_n(h) Ω_n` is defined in the Hilbert space of the lattice theory as a derivative of `t ↦ exp(i t φ_n(h)) Ω_n` (`IsFieldVec`).

* `TwoPointMink`: on `ℤ⁴` they converge for all real times `s` to the two-point function of the free massless field, `∫ conj ψ(p) e^{-i s|p|} ψ'(p) d³p/2|p|`; `CritTwoPoint`: at the critical coupling on most scales; `SmallTwoPoint`: at small fixed coupling for every `a_n → 0`.
* `AdsTwo`: the same on the half-space, that is on anti-de Sitter space, in Poincaré time; `SmallAdsTwo`, `CritAdsTwo`.

Not stated: higher moments with several real times, such as `⟨φ e^{-isH} φ e^{-is'H} φ e^{-is''H} φ⟩`.  Already the product `φ_n(h) e^{-i s H_n} φ_n(h') Ω_n` needs that `e^{-i s H_n} φ_n(h') Ω_n` is in the domain of the unbounded operator `φ_n(h)`, which is not proved here.
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace RealTime.Lat

open FlatTriviality
open RealTime.AdsT (HTest FieldLim)

/-- **The two-point function at real times on Minkowski space.**  For all states `μ_n` and all realisations of the lattice theories: the vectors `φ(u) Ω_n` exist for all `u`, and are unique; and for all test functions `h`, `h'` on space, with the one-particle
vectors `ψ`, `ψ'` (their Fourier transforms, `IsSharp`) and all real times `s`, positive or negative, `⟨φ_n(h) Ω_n, e^{-i s H_n/a_n} φ_n(h') Ω_n⟩ → ∫ conj ψ(p) e^{-i s|p|} ψ'(p) d³p/2|p|`.
Here `φ_n(h)` is the field `χ = √J φ/a` divided by `√ζ(a_n)`, as in `sharp`.  (The limit is the function `1/(4π²(|x-y|² - (s - i0)²))` smeared with `h` and `h'`; this form is not stated here.) -/
def TwoPointMink (ρ : Measure ℝ) (J : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) →
  ∀ (H : ℕ → Type) [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] (v : ∀ n, Fut → H n) (T : ∀ n, H n →L[ℂ] H n) (W : ∀ n, ((Fin 3 → ℤ) →₀ ℝ) → H n →L[ℂ] H n)
    (E : ∀ n, ℂ → H n →L[ℂ] H n), (∀ n, Theory (μ n) (v n) (T n) (W n) (E n)) →
  (∀ n u, ∃! x, IsFieldVec (v n nul) (W n) u x) ∧
  ∀ (h h' : Test3) (ψ ψ' : OnePart), IsSharp h ψ → IsSharp h' ψ' → ∀ x x' : ∀ n, H n, (∀ n, IsFieldVec (v n nul) (W n) (sharp J (Gap.zeta ρ J (a n)) (a n) h) (x n)) → (∀ n, IsFieldVec (v n nul) (W n) (sharp J (Gap.zeta ρ J (a n)) (a n) h') (x' n)) →
    ∀ s : ℝ, Tendsto (fun n => inner ℂ (x n) (E n (Complex.I * s / a n) (x' n))) atTop (𝓝 (∫ p, conj (ψ p) * (Complex.exp (-(Complex.I * (s * ‖p‖ : ℝ))) * ψ' p) ∂cone))

/-- At the critical coupling, for all sequences of spacings that avoid a set of scales of density zero.  (States exist: `CritRealTime`; sequences: `scales_exist`; lattice theories: `LatticeTheory`; `ψ`: `sharp_exists`.) -/
def CritTwoPoint (ρ : Measure ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∀ J, Critical ρ J → (∃ μ, State ρ J μ) ∧ ∃ E : Set ℕ, DensityZero E ∧
  ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, Nat.log 2 ⌊1 / a n⌋₊ ∉ E) → TwoPointMink ρ J a

/-- **At small fixed `φ⁴` coupling along every sequence of spacings.** -/
def SmallTwoPoint : Prop := ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → (∃! b, Critical (phiSpin l b) 1) ∧
  ∀ b, Critical (phiSpin l b) 1 → (∃ μ, State (phiSpin l b) 1 μ) ∧ ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → TwoPointMink (phiSpin l b) 1 a

/-- **The two-point function at real Poincaré times on the half-space**, for states `σ_n`, spacings `a_n`, normalisations `q_n` and the covariance `C` of the limit: in every realisation of the theory of `C`,
`⟨φ_n(h) Ω_n, E_n(z/a_n) φ_n(h') Ω_n⟩ → ⟨ψ h, E₁(z) ψ h'⟩` for all `Re z ≥ 0`, in particular for real times `z = i s`.  In the free theory on anti-de Sitter space `E₁(i s)` is the isometry `x₀ ↦ x₀ - s`, and `ψ h` is determined by its inner products with the vectors of complex
points, which are given by the two-point function at real
points (`PoincareTime`). -/
def AdsTwo (a q : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (C : HTest → HTest → ℝ) : Prop :=
  ∀ (H : ℕ → Type) [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] (v : ∀ n, Fut → H n) (T : ∀ n, H n →L[ℂ] H n) (W : ∀ n, ((Fin 3 → ℤ) →₀ ℝ) → H n →L[ℂ] H n)
    (E : ∀ n, ℂ → H n →L[ℂ] H n), (∀ n, Theory (σ n) (v n) (T n) (W n) (E n)) →
  (∀ n u, ∃! x, IsFieldVec (v n nul) (W n) u x) ∧
  ∀ (G K : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (w : HTest → G) (EE : ℂ → G →L[ℂ] G) (P : (Fin 3 → ℝ) → G →L[ℂ] G)
    (k : HTest → K) (E₁ : ℂ → K →L[ℂ] K) (P₁ : (Fin 3 → ℝ) → K →L[ℂ] K), AdsT.Theory C w EE P k E₁ P₁ →
  ∀ (h h' : SpaceTest) (ψ ψ' : K), IsAdsSharp k h ψ → IsAdsSharp k h' ψ' →
    ∀ x x' : ∀ n, H n, (∀ n, IsFieldVec (v n nul) (W n) (sharpA (q n) (a n) h) (x n)) → (∀ n, IsFieldVec (v n nul) (W n) (sharpA (q n) (a n) h') (x' n)) →
    ∀ z : ℂ, 0 ≤ z.re → Tendsto (fun n => inner ℂ (x n) (E n (z / a n) (x' n))) atTop (𝓝 (inner ℂ ψ (E₁ z ψ')))

/-- `AdsTwo` for `φ⁴` at small fixed coupling at `M² = -2`, along every sequence of spacings, with the free field `Δ = 2` as the limit.  (Everything that is quantified over exists: `WordsSmall`.) -/
def SmallAdsTwo : Prop := ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → (∃! b, Critical (phiSpin l b) 1) ∧ ∀ b, Critical (phiSpin l b) 1 →
  (∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Tendsto (Gap.zeta (phiSpin l b) 1) (𝓝[>] 0) (𝓝 r) ∧
    ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, AdsState (phiSpin l b) (phiK 1 (-2)) (σ n)) → AdsTwo a (fun _ => √(1 / (r * unit))) σ Wall.two) ∧
  ∀ L μ σ, Seq (phiSpin l b) phiK (fun _ => 1) (fun _ => -2) L μ σ → AdsTwo (fun n => 1 / L n) (qL L μ) σ Wall.two

/-- `AdsTwo` for the critical models on most scales, along every subsequence along which the Euclidean fields converge.  (Such subsequences exist: `WordsCrit`.) -/
def CritAdsTwo (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∀ J, Critical ρ J → ∃ E : Set ℕ, DensityZero E ∧
  ∀ M2 L μ σ, Seq ρ K (fun _ => J) M2 L μ σ → (∀ n, Nat.log 2 (L n) ∉ E) →
    ∀ (ns : ℕ → ℕ) (C : HTest → HTest → ℝ), StrictMono ns → FieldLim (L ∘ ns) (μ ∘ ns) (σ ∘ ns) C → AdsTwo (fun n => 1 / (L ∘ ns) n) (qL (L ∘ ns) (μ ∘ ns)) (σ ∘ ns) C

end RealTime.Lat
