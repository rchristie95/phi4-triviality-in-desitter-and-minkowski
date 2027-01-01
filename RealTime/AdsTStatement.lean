import RealTime.AdsTDefs
import DSTriviality.StatementAdS3
import DSTriviality.StatementAdSCov
import DSTriviality.StatementWeak
import DSTriviality.StatementLawSeq

/-!
# Real time in anti-de Sitter space: the statements

Everything is on the Poincaré patch: the half-space `z = y₃ > 0` with the metric `(dy₀² + dy₁² + dy₂² + dz²)/z²`.  Real time is `y₀ = i t`: the translations of `y₀` are isometries of anti-de Sitter space, and
after the rotation `t` is Poincaré time.  The lattice fields are zero at the boundary `z = 0`.  The definitions of the test functions `HTest`, of the covariances `HalfCov` and of the real-time theories `HRealTime` and
`HScaleTime` are in `AdsTDefs.lean`.

* `AdsTime`: for one single-spin law (`φ⁴` with fixed `l > 0` and `b`, or Ising spins), for **all couplings at most critical, which may change with the scale, and all bare masses `M²_n ≥ -2`**, bounded or not: the normalised
  fields converge in law along a subsequence, and every limit is a Gaussian field on the half-space whose covariance has all real translations parallel to the boundary, the symmetries of the cube in `y₀, y₁, y₂`, reflection
  positivity, and **a quantum theory in real time**: a Hilbert space with a vacuum and unitary `exp(-itH)`, `H ≥ 0`, commuting with unitary translations of `y₁, y₂`.  The theory is free: a Fock space over a one-particle space.
  If the bare masses are bounded, the limit field is not zero.
* `AdsTimeSeq`: the same for `φ⁴` models whose parameters `l_n`, `b_n` change with the scale in any way.
* `AdsParticle`: at the critical coupling, for bounded `M²_n ≥ -2`, and for scales outside a set of density zero, every limit has a one-particle space that is not zero,
  and the vacuum is the only state of energy zero.
* `AdsConfTime`: for `M² = -2` at the critical coupling, for scales outside a set of density zero, the covariance of every limit is between those of two free fields, also between the vectors of the one-particle space.
* `AdsFreeTime`: the free field of mass `M² = Δ(Δ - 3)` for every `Δ > 1/2`, so also for `-9/4 ≤ M² < -2` with both roots `Δ`: the theory in real time, one-particle vectors of positive norm, and **unitary dilatations
  `D t` with `D t exp(-isH) D t⁻¹ = exp(-i e^t s H)`**.  These are the covariances of the limits at weak coupling in `StatementWeak.lean` and `StatementAdSCov.lean` (`AdsWeakTime`, `AdsCov`).

**What is not said.**  There is one theory for every limit `C`.  For `AdsTime` and `AdsParticle` the covariance `C` is not identified, different subsequences may give different `C`, and no dilatations and no further isometries of
anti-de Sitter space are proved for it.  All theories are free: this is triviality.  In `AdsTime` the one-particle space may be zero: for a coupling fixed below the critical value one expects that the normalised field becomes
white noise, which has no dynamics (this is not proved here).  In `AdsTime` and `AdsTimeSeq` it is not said that the
vacuum is the only state of energy zero (it is in the other statements).  No time-ordered or Wightman functions at real points are written down; the one-particle inner products
`⟨k f, exp(-itH) k g⟩` are smeared Wightman functions.  Nothing is said about global time, about the special conformal transformations, about `M² < -2` at a fixed coupling, or about other boundary conditions.  In `AdsParticle` the scales with `log₂ L_n` in a set of density zero are excluded.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace RealTime.AdsT

open FlatTriviality

/-- The normalised lattice fields converge to the Gaussian field with covariance `C`: the two-point functions converge, and for every `f_1, …, f_k` the vector `(T_{f_1}, …, T_{f_k})` converges in law to a law
on `ℝ^k` for which every combination `∑ c_i x_i` is normal with mean zero and variance `∑ c_i c_j C(f_i, f_j)`. -/
structure FieldLim (L : ℕ → ℕ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) (C : HTest → HTest → ℝ) : Prop where
  two : ∀ f g : HTest, Tendsto (fun n => ∫ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ * TA (Sig (μ n) (L n)) (L n) g.1 φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (C f g))
  law : ∀ (k : ℕ) (f : Fin k → HTest), ∃ ν : ProbabilityMeasure (Fin k → ℝ), ToLaw L μ σ (fun i => (f i).1) ν ∧
    ∀ c : Fin k → ℝ, ∃ v : ℝ≥0, (v : ℝ) = ∑ i, ∑ j, c i * c j * C (f i) (f j) ∧ (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v

/-- A limit along a subsequence exists, and every limit is a field on the half-space with the symmetries of `HalfCov` and with a quantum theory in real time.  It is not zero if the bare masses `M2` are bounded. -/
def TimeLim (M2 : ℕ → ℝ) (L : ℕ → ℕ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop :=
  (∃ (ns : ℕ → ℕ) (C : HTest → HTest → ℝ), StrictMono ns ∧ FieldLim (L ∘ ns) (μ ∘ ns) (σ ∘ ns) C) ∧
  ∀ (ns : ℕ → ℕ) (C : HTest → HTest → ℝ), StrictMono ns → FieldLim (L ∘ ns) (μ ∘ ns) (σ ∘ ns) C → HalfCov C ∧ HRealTime C ∧
    ∀ B : ℝ, (∀ n, M2 n ≤ B) → ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → (∃ y, f.1 y ≠ 0) → 0 < C f f

/-- **Real time in anti-de Sitter space for all couplings up to the critical one and all bare masses `M²_n ≥ -2`**, for the single-spin law `ρ` and the couplings `K` (`phiK`: mass in the site term; `isingK`: mass in the couplings). -/
def AdsTime (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J M2 L μ σ, Seq ρ K J M2 L μ σ → TimeLim M2 L μ σ

/-- The same for `φ⁴` models with parameters that change with the scale. -/
def AdsTimeSeq (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ l b J M2 L μ σ, SeqB K l b J M2 L μ σ → TimeLim M2 L μ σ

/-- **The vacuum is the only state of energy zero**, in every theory in real time with covariance `C`: for `t → ∞`, `exp(-tH)` goes to zero strongly on the one-particle space, and on the Fock space it converges
strongly to the projection onto the vacuum `v 0`.  In real time: no one-particle vector `x ≠ 0` satisfies `exp(-itH) x = x` for all `t`, and only the multiples of `v 0` do so in the
Fock space. -/
def OneVacuum (C : HTest → HTest → ℝ) : Prop := ∀ (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (v : HTest → H) (E : ℂ → H →L[ℂ] H) (W : (Fin 3 → ℝ) → H →L[ℂ] H) (k : HTest → K) (E₁ : ℂ → K →L[ℂ] K) (W₁ : (Fin 3 → ℝ) → K →L[ℂ] K), Theory C v E W k E₁ W₁ →
    (∀ x : K, Tendsto (fun t : ℝ => E₁ t x) atTop (𝓝 0)) ∧ (∀ x : H, Tendsto (fun t : ℝ => E t x) atTop (𝓝 (inner ℂ (v 0) x • v 0))) ∧
    (∀ x : K, (∀ t : ℝ, E₁ (Complex.I * t) x = x) → x = 0) ∧ ∀ x : H, (∀ t : ℝ, E (Complex.I * t) x = x) → x = inner ℂ (v 0) x • v 0

/-- **Particles at the critical coupling**: `C(θf, f)` is the squared norm of the vector `k f` of the one-particle space, see `Theory.inner_one`.  The vacuum is the only state of energy zero, so these
vectors have a real dynamics. -/
def AdsParticle (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∃ E : Set ℕ, DensityZero E ∧
  ∀ J, Critical ρ J → ∀ M2 L μ σ, Seq ρ K (fun _ => J) M2 L μ σ → (∀ n, Nat.log 2 (L n) ∉ E) → ∀ B : ℝ, (∀ n, M2 n ≤ B) →
    ∀ C, FieldLim L μ σ C → OneVacuum C ∧ ∃ f : HTest, (∀ y, 0 ≤ f.1 y) ∧ PosT f ∧ 0 < C (trefl f) f

/-- For `M² = -2` the covariance of every limit is at least that of the free field with `Δ = 2`, and at most the mean of those with `Δ = 1` and `Δ = 2`.  So every `f ≥ 0` at positive times gives a particle. -/
def AdsConfTime (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∃ E : Set ℕ, DensityZero E ∧
  ∀ J, Critical ρ J → ∀ L μ σ, Seq ρ K (fun _ => J) (fun _ => -2) L μ σ → (∀ n, Nat.log 2 (L n) ∉ E) → ∀ C, FieldLim L μ σ C → OneVacuum C ∧
    (∀ f h : HTest, (∀ y, 0 ≤ f.1 y) → (∀ y, 0 ≤ h.1 y) → covH green2 f.1 h.1 ≤ C f h ∧ C f h ≤ covH greenHalf f.1 h.1) ∧
    ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → PosT f → (∃ y, f.1 y ≠ 0) → 0 < C (trefl f) f

/-- A covariance with a quantum theory in real time, with dilatations `f ↦ e^(-p t) f(e^(-t) y)`, with no state of energy zero except the vacuum, and for which every `f ≥ 0` at positive times, `f ≠ 0`, gives a particle. -/
def ScaleField (p : ℕ) (C : HTest → HTest → ℝ) : Prop := HalfCov C ∧ DilInv p C ∧ HScaleTime p C ∧ OneVacuum C ∧ ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → PosT f → (∃ y, f.1 y ≠ 0) → 0 < C (trefl f) f

/-- **The free field of mass `M² = Δ(Δ - 3)` in real Poincaré time**, for every `Δ > 1/2`.  The covariance is written for the two conventions of the library: for the field `Φ` smeared with the volume `d⁴y/z⁴` (`dens`), and for
`χ = Φ/z` smeared with `d⁴y` (`covF`). -/
def AdsFreeTime : Prop := (∀ Δ : ℝ, 1 / 2 < Δ → (∃ g, IsGreen Δ g) ∧ ∀ g, IsGreen Δ g →
    ScaleField 0 (fun f h => ∫ z, dens g f.1 h.1 z) ∧ ScaleField 3 fun f h => covF g f.1 h.1) ∧
  -- the covariances in `AdsConf`, in units of the field on `ℤ⁴`
  ScaleField 0 (fun f h => covH green1 f.1 h.1) ∧ ScaleField 0 (fun f h => covH green2 f.1 h.1) ∧ ScaleField 0 fun f h => covH greenHalf f.1 h.1

/-- **The limits at weak coupling have a theory in real time with dilatations.**  `WeakFree α g`: the `φ⁴` models with `M² = Δ(Δ - 3)`, `Δ = α + 1`, and couplings that vanish faster than the spacing converge to the field with covariance `∫ dens g`. -/
def AdsWeakTime : Prop := ∀ α : ℝ, -(1 / 2) < α → ∃ g : ℝ → ℝ, WeakFree α g ∧ ScaleField 0 fun f h => ∫ z, dens g f.1 h.1 z

/-- **The same for the larger window of `AdsCov`**: critical couplings `J_n`, quartic couplings with `(l/J²)(1 + log (1 + H))² → 0`, and bare masses `-2 - t_n`, `t_n → α(1-α)`. -/
def AdsSmallTime : Prop := ∃ K : ℝ, 0 < K ∧ ∀ α : ℝ, 1 / 2 < α → α ≤ 1 → α * (1 - α) * K ≤ 1 → ∃ g : ℝ → ℝ, IsGreen (α + 1) g ∧ ScaleField 3 (fun f h => covF g f.1 h.1) ∧
  ∀ c₀ l b J t L H V μ σ, SeqSmall c₀ l b J t L H V μ σ → Tendsto (fun n => l n / J n ^ 2 * (1 + Real.log (1 + H n)) ^ 2) atTop (𝓝 0) → Tendsto t atTop (𝓝 (α * (1 - α))) →
    (∀ f h : HTest, Tendsto (fun n => ∫ φ, chiS (J n) 1 (L n) f.1 φ * chiS (J n) 1 (L n) h.1 φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (covF g f.1 h.1))) ∧
    ∀ (k : ℕ) (f : Fin k → HTest) (c : Fin k → ℝ),
      Tendsto (fun n => ∫ φ, Complex.exp ((∑ i, c i * chiS (J n) 1 (L n) (f i).1 φ : ℝ) * Complex.I) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(∑ i, ∑ j, c i * c j * covF g (f i).1 (f j).1) / 2) : ℂ))

end RealTime.AdsT
