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
  The correlations decay at least like `1/t²` in Euclidean time, and the vacuum is the only state of energy zero.  If the bare masses are bounded, the limit field is not zero.
* `AdsTimeSeq`: the same for `φ⁴` models whose parameters `l_n`, `b_n` change with the scale in any way.
* `AdsBelow`: if the couplings stay below a fixed number `J' < J_c`, the limit field is a **white noise**, and every theory in real time that belongs to it contains only the vacuum: **no dynamics below the critical coupling**.
* `AdsNoise`: if in addition the bare masses are bounded, the limit exists without a subsequence and is exactly the white noise `noiseC` with `C(f, h) = (1/16) ∫ z⁻⁶ f h d⁴y`, the same for every law, coupling, bare mass and scale.
  `NoiseFixed`: it is a fixed point of the renormalisation group, with `κ = m²`.
* `AdsParticle`: at the critical coupling, and for couplings `J_n` in a window `[J_c - ε(L_n), J_c]` below it, for bounded `M²_n ≥ -2` and for scales outside a set of density zero, **every test function `f ≥ 0`, `f ≠ 0`, at positive
  times gives a one-particle vector that is not zero**.
* `AdsSpread`, `AdsSpreadSeq`: the same conclusion for any couplings at most critical, for any scales and also for laws that change with the scale, under the condition `Spread` on the block spins of the model on `ℤ⁴`.
* `AdsConfTime`: for `M² = -2` at the critical coupling, for scales outside a set of density zero, the covariance of every limit is at least that of the free field with `Δ = 2` and at most `greenHalf`, the mean of the covariances of the
  free fields with `Δ = 1` and `Δ = 2` (this mean is not itself the covariance of a free field with a definite `Δ`).  This holds also between the vectors of the one-particle space.
* `AdsRg`, `AdsRgSeq`: **the renormalisation group acts on the theories in real time**.  If `C` is the limit for the scales `L_n`, the limits for the scales `m L_n` of the same lattice states are `C'(f, g) = κ C(f(·/m), g(·/m))`, and
  the theory of `C'` lives on the same Hilbert spaces, with **`H` replaced by `m H`** and the field multiplied by `√κ`.  The number `κ` is between a positive constant and `m⁶`.
* `AdsRgCrit`: at the critical coupling, if both `L_n` and `m L_n` are outside the exceptional set, then `κ = 1` and no subsequence is needed: **the field has its canonical dimension, there is no anomalous dimension**.
* `OneTheory`: two theories in real time with the same covariance `C` are unitarily equivalent, with their time evolutions and translations.
* `AdsFreeTime`: the free field of mass `M² = Δ(Δ - 3)` for every `Δ > 1/2`, so also for `-9/4 ≤ M² < -2` with both roots `Δ`: the theory in real time, one-particle vectors of positive norm, and **unitary dilatations
  `D t` with `D t exp(-isH) D t⁻¹ = exp(-i e^t s H)`**.  These are the covariances of the limits at weak coupling in `StatementWeak.lean` and `StatementAdSCov.lean` (`AdsWeakTime`, `AdsCov`).

**What is not said.**  There is one theory for every limit `C`.  For `AdsTime` and `AdsParticle` the covariance `C` is not identified, different subsequences may give different `C`, and no dilatations and no further isometries of
anti-de Sitter space are proved for it.  All theories are free: this is triviality.  In `AdsTime` the one-particle space may be zero, and by `AdsBelow` it is zero for couplings that stay below `J' < J_c`.  Nothing is said about the case where the
couplings go to `J_c` from below outside the window of `AdsParticle` and `Spread` is not known.  The size `ε(L)` of the window is not computed.  If the bare masses are not bounded, `AdsBelow` describes the white noise only by
`C(f, g) = 0` for disjoint supports; its density is then not identified, and it may be zero.  The white noise `noiseC` is not invariant under the dilatations of anti-de Sitter space (`NoiseFixed` has the factor `m²`): the normalisation
`Σ_L` is that of the flat lattice.  In `AdsParticle` and `AdsRgCrit` the scales with `log₂ L_n` in a set of density zero are excluded.  The flow `C ↦ C'` of `AdsRg` is on the limits; that it has a fixed point at the critical coupling
for `M² ≠ -2` is not said.  No time-ordered or Wightman functions at real points are written down; the one-particle inner products `⟨k f, exp(-itH) k g⟩` are smeared Wightman functions.  Nothing is said about global time, about the
special conformal transformations, about `M² < -2` at a fixed coupling, or about other boundary conditions.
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

/-- **The vacuum is the only state of energy zero**, in every theory in real time with covariance `C`: for `t → ∞`, `exp(-tH)` goes to zero strongly on the one-particle space, and on the Fock space it converges
strongly to the projection onto the vacuum `v 0`.  In real time: no one-particle vector `x ≠ 0` satisfies `exp(-itH) x = x` for all `t`, and only the multiples of `v 0` do so in the
Fock space. -/
def OneVacuum (C : HTest → HTest → ℝ) : Prop := ∀ (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (v : HTest → H) (E : ℂ → H →L[ℂ] H) (W : (Fin 3 → ℝ) → H →L[ℂ] H) (k : HTest → K) (E₁ : ℂ → K →L[ℂ] K) (W₁ : (Fin 3 → ℝ) → K →L[ℂ] K), Theory C v E W k E₁ W₁ →
    (∀ x : K, Tendsto (fun t : ℝ => E₁ t x) atTop (𝓝 0)) ∧ (∀ x : H, Tendsto (fun t : ℝ => E t x) atTop (𝓝 (inner ℂ (v 0) x • v 0))) ∧
    (∀ x : K, (∀ t : ℝ, E₁ (Complex.I * t) x = x) → x = 0) ∧ ∀ x : H, (∀ t : ℝ, E (Complex.I * t) x = x) → x = inner ℂ (v 0) x • v 0

/-- The unitary map `U` takes the vectors `v f` to `v' f`, and the time evolution and the translations of the first theory to those of the second. -/
def Intertwines {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (U : H ≃ₗᵢ[ℂ] H') (v : HTest → H) (E : ℂ → H →L[ℂ] H) (W : (Fin 3 → ℝ) → H →L[ℂ] H)
    (v' : HTest → H') (E' : ℂ → H' →L[ℂ] H') (W' : (Fin 3 → ℝ) → H' →L[ℂ] H') : Prop :=
  (∀ f, PosT f → U (v f) = v' f) ∧ (∀ z : ℂ, 0 ≤ z.re → ∀ x, U (E z x) = E' z (U x)) ∧ ∀ a, a 0 = 0 → ∀ x, U (W a x) = W' a (U x)

/-- **The covariance determines the theory in real time** up to unitary equivalence, on the Fock space and on the one-particle space.  So one can speak of *the* theory of `C`. -/
def OneTheory (C : HTest → HTest → ℝ) : Prop := ∀ (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (v : HTest → H) (E : ℂ → H →L[ℂ] H) (W : (Fin 3 → ℝ) → H →L[ℂ] H) (k : HTest → K) (E₁ : ℂ → K →L[ℂ] K) (W₁ : (Fin 3 → ℝ) → K →L[ℂ] K), Theory C v E W k E₁ W₁ →
  ∀ (H' K' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  (v' : HTest → H') (E' : ℂ → H' →L[ℂ] H') (W' : (Fin 3 → ℝ) → H' →L[ℂ] H') (k' : HTest → K') (E₁' : ℂ → K' →L[ℂ] K') (W₁' : (Fin 3 → ℝ) → K' →L[ℂ] K'), Theory C v' E' W' k' E₁' W₁' →
    (∃ U : H ≃ₗᵢ[ℂ] H', Intertwines U v E W v' E' W') ∧ ∃ U₁ : K ≃ₗᵢ[ℂ] K', Intertwines U₁ k E₁ W₁ k' E₁' W₁'

/-- `C(f, g shifted by t)` is at most a constant times `1/t²`. -/
def Decay (C : HTest → HTest → ℝ) : Prop := ∀ f g : HTest, ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → |C f (slide (tvec t) g)| ≤ B / t ^ 2

/-- A limit along a subsequence exists, and every limit is a field on the half-space with the symmetries of `HalfCov`, with a quantum theory in real time in which the vacuum is the only state of energy zero, and with correlations
that decay at least like `1/t²`.  It is not zero if the bare masses `M2` are bounded. -/
def TimeLim (M2 : ℕ → ℝ) (L : ℕ → ℕ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop :=
  (∃ (ns : ℕ → ℕ) (C : HTest → HTest → ℝ), StrictMono ns ∧ FieldLim (L ∘ ns) (μ ∘ ns) (σ ∘ ns) C) ∧
  ∀ (ns : ℕ → ℕ) (C : HTest → HTest → ℝ), StrictMono ns → FieldLim (L ∘ ns) (μ ∘ ns) (σ ∘ ns) C → (HalfCov C ∧ HRealTime C ∧ OneVacuum C ∧ Decay C) ∧
    ∀ B : ℝ, (∀ n, M2 n ≤ B) → ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → (∃ y, f.1 y ≠ 0) → 0 < C f f

/-- **Real time in anti-de Sitter space for all couplings up to the critical one and all bare masses `M²_n ≥ -2`**, for the single-spin law `ρ` and the couplings `K` (`phiK`: mass in the site term; `isingK`: mass in the couplings). -/
def AdsTime (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J M2 L μ σ, Seq ρ K J M2 L μ σ → TimeLim M2 L μ σ

/-- The same for `φ⁴` models with parameters that change with the scale. -/
def AdsTimeSeq (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ l b J M2 L μ σ, SeqB K l b J M2 L μ σ → TimeLim M2 L μ σ

/-- `C(f, g) = 0` if `f` and `g` have disjoint supports. -/
def White (C : HTest → HTest → ℝ) : Prop := ∀ f g : HTest, (∀ y, f.1 y * g.1 y = 0) → C f g = 0

/-- Every theory in real time with covariance `C` is empty: the one-particle space is zero, and the only states are the multiples of the vacuum. -/
def NoDynamics (C : HTest → HTest → ℝ) : Prop := ∀ (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (v : HTest → H) (E : ℂ → H →L[ℂ] H) (W : (Fin 3 → ℝ) → H →L[ℂ] H) (k : HTest → K) (E₁ : ℂ → K →L[ℂ] K) (W₁ : (Fin 3 → ℝ) → K →L[ℂ] K), Theory C v E W k E₁ W₁ →
    (∀ x : K, x = 0) ∧ ∀ x : H, x = inner ℂ (v 0) x • v 0

/-- **No dynamics below the critical coupling.**  The normalised field is a white noise if the couplings stay below a fixed `J' < J₀`, where `J₀` is the critical coupling.  The bare masses are any numbers `≥ -2`. -/
def AdsBelow (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J₀, Critical ρ J₀ → ∀ J', J' < J₀ → ∀ J M2 L μ σ, Seq ρ K J M2 L μ σ → (∀ n, J n ≤ J') →
  ∀ C, FieldLim L μ σ C → White C ∧ NoDynamics C

/-- The white noise on the half-space with density `1/(16 z⁶)` for the Lebesgue measure `d⁴y`.  Here `16` is the volume of the cube `|y_i| ≤ 1` of the normalisation `Σ_L`, and `z⁻⁶` comes from the factors `z⁻³` with which the
lattice field is smeared. -/
noncomputable def noiseC (f h : HTest) : ℝ := 1 / 16 * ∫ y, f.1 y * h.1 y / y 3 ^ 6

/-- **The limit below the critical coupling, exactly.**  If the couplings stay below a fixed `J' < J₀` and the bare masses `M²_n ≥ -2` are bounded, the normalised fields converge, without a subsequence, to the white noise
`noiseC`.  The limit does not depend on the law `ρ`, on the couplings, on the bare masses, or on the scales. -/
def AdsNoise (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J₀, Critical ρ J₀ → ∀ J', J' < J₀ → ∀ J M2 L μ σ, Seq ρ K J M2 L μ σ → (∀ n, J n ≤ J') → ∀ B : ℝ, (∀ n, M2 n ≤ B) →
  FieldLim L μ σ noiseC

/-- Every test function `f ≥ 0`, `f ≠ 0`, at positive times gives a particle: `C(θf, f)` is the squared norm of the vector `k f` of the one-particle space, see `Theory.inner_one`. -/
def Particles (C : HTest → HTest → ℝ) : Prop := ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → PosT f → (∃ y, f.1 y ≠ 0) → 0 < C (trefl f) f

/-- **Particles at the critical coupling**, and for couplings in a window `[J₀ - ε(L_n), J₀]` below it. -/
def AdsParticle (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∃ E : Set ℕ, DensityZero E ∧ ∀ J₀, Critical ρ J₀ → ∃ ε : ℕ → ℝ, (∀ L, 0 < ε L) ∧
  ∀ J M2 L μ σ, Seq ρ K J M2 L μ σ → (∀ n, Nat.log 2 (L n) ∉ E) → (∀ n, J₀ - ε (L n) ≤ J n) → ∀ B : ℝ, (∀ n, M2 n ≤ B) → ∀ C, FieldLim L μ σ C → OneVacuum C ∧ Particles C

/-- **The criterion.**  `Σ_L` is the second moment of the block spin of size `L` in the model on `ℤ⁴`.  For a massless field `Σ_L` grows like `L⁶`, and `m⁴ Σ_(L/m) / Σ_L` is of order `m⁻²`; for white noise `Σ_L` grows like `L⁴` and
this ratio is of order one. -/
def Spread (L : ℕ → ℕ) (μ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop := ∀ η : ℝ, 0 < η → ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, (m : ℝ) ^ 4 * Sig (μ n) (L n / m) ≤ η * Sig (μ n) (L n)

/-- **Particles under the condition `Spread`**, for all couplings at most critical and bounded bare masses. -/
def AdsSpread (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J M2 L μ σ, Seq ρ K J M2 L μ σ → Spread L μ → ∀ B : ℝ, (∀ n, M2 n ≤ B) → ∀ C, FieldLim L μ σ C → OneVacuum C ∧ Particles C

/-- The same for `φ⁴` models with parameters that change with the scale. -/
def AdsSpreadSeq (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ l b J M2 L μ σ, SeqB K l b J M2 L μ σ → Spread L μ → ∀ B : ℝ, (∀ n, M2 n ≤ B) → ∀ C, FieldLim L μ σ C → OneVacuum C ∧ Particles C

/-! ### The renormalisation group -/

/-- The covariance at another scale: `dil 0 (log m) f` is the function `f(y/m)`. -/
noncomputable def rgC (κ m : ℝ) (C : HTest → HTest → ℝ) (f g : HTest) : ℝ := κ * C (dil 0 (Real.log m) f) (dil 0 (Real.log m) g)

/-- **The white noise is a fixed point of the renormalisation group**, with `κ = m²`.  At the critical coupling `κ = 1` by `AdsRgCrit`. -/
def NoiseFixed : Prop := ∀ m : ℝ, 0 < m → rgC (m ^ 2) m noiseC = noiseC

/-- **The theory of `rgC κ m C` is the theory of `C` with other units**: the same Hilbert spaces, the same vacuum, `exp(-zH)` replaced by `exp(-z m H)` (so `H` by `m H`, also in real time), translations by `a` replaced by translations by
`m a`, and the field `φ(f)` replaced by `√κ φ(f(·/m))`. -/
def RgTheory (κ m : ℝ) (C : HTest → HTest → ℝ) : Prop := ∀ (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (v : HTest → H) (E : ℂ → H →L[ℂ] H) (W : (Fin 3 → ℝ) → H →L[ℂ] H) (k : HTest → K) (E₁ : ℂ → K →L[ℂ] K) (W₁ : (Fin 3 → ℝ) → K →L[ℂ] K), Theory C v E W k E₁ W₁ →
    Theory (rgC κ m C) (fun f => v (√κ • dil 0 (Real.log m) f)) (fun z => E (m * z)) (fun a => W (m • a)) (fun f => k (√κ • dil 0 (Real.log m) f)) (fun z => E₁ (m * z)) fun a => W₁ (m • a)

/-- One step of the renormalisation group, by the factor `m`: the states are the same, and the scales are `m L_n` instead of `L_n`. -/
def RgStep (c₀ : ℝ) (L : ℕ → ℕ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop := ∀ m : ℕ, 0 < m → ∀ C, FieldLim L μ σ C →
  (∃ (ns : ℕ → ℕ) (C' : HTest → HTest → ℝ), StrictMono ns ∧ FieldLim ((fun n => m * L n) ∘ ns) (μ ∘ ns) (σ ∘ ns) C') ∧
  ∀ (ns : ℕ → ℕ) (C' : HTest → HTest → ℝ), StrictMono ns → FieldLim ((fun n => m * L n) ∘ ns) (μ ∘ ns) (σ ∘ ns) C' → ∃ κ : ℝ, c₀ ≤ κ ∧ κ ≤ (m : ℝ) ^ 6 ∧ C' = rgC κ m C ∧ RgTheory κ m C

/-- **The renormalisation group acts on the theories in real time**, for all couplings at most critical and all bare masses `M²_n ≥ -2`. -/
def AdsRg (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ J M2 L μ σ, Seq ρ K J M2 L μ σ → RgStep c₀ L μ σ

/-- The same for `φ⁴` models with parameters that change with the scale; the constant is the same for all of them. -/
def AdsRgSeq (K : ℝ → ℝ → Site → Site → ℝ) : Prop := ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ l b J M2 L μ σ, SeqB K l b J M2 L μ σ → RgStep c₀ L μ σ

/-- **No anomalous dimension at the critical coupling**: if the scales `L_n` and `m L_n` are outside the exceptional set, then `κ = 1`, and the limit for the scales `m L_n` exists without a subsequence. -/
def AdsRgCrit (ρ : Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∃ E : Set ℕ, DensityZero E ∧ ∀ J, Critical ρ J → ∀ M2 L μ σ, Seq ρ K (fun _ => J) M2 L μ σ → (∀ n, Nat.log 2 (L n) ∉ E) →
  ∀ m : ℕ, 0 < m → (∀ n, Nat.log 2 (m * L n) ∉ E) → ∀ C, FieldLim L μ σ C → FieldLim (fun n => m * L n) μ σ (rgC 1 m C) ∧ RgTheory 1 m C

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
