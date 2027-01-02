import RealTime.MassStatement
import RealTime.DsMStatement
/-!
# The mass law on the sphere for every `M² > 0`: the statements

The model and the notation are those of `RealTime/MassStatement.lean`: the critical lattice `φ⁴` model with a small fixed bare coupling `g`, the site term of the sphere `S⁴` in stereographic coordinates with the bare mass
`2 - t_n`, the spacing `a_n → 0`, the field `a³ ∑_x Ω(ax)³ h(ax) φ_x`.  In that file the limit is identified for `0 < M² < 5`.  Here the restriction `M² < 5` is removed, and `t_n` may have any sign, also a changing one.

Everything below is unconditional: no published theorem is a hypothesis.  The proofs are in `RealTime/HeavyMain.lean`.
-/
open MeasureTheory Filter Topology
namespace RealTime.Heavy
open FlatTriviality Mass

/-- **The mass law for all masses**, at one coupling `g`, the critical `b`, with the field strength `r` and the scale `Zs(a) ≍ log(1/a)^{1/3}` (this order is `MassLawAt.third` in `AllMassLaw`).  For `a_n → 0`, every sequence `t_n` of real numbers (of any sign) and all
states `σ_n` of the model with the bare mass `2 - t_n`:

* `law`: if `t_n / Zs(a_n) → τ < 1`, the limit is `√r` times the free field of mass `M² = 2(1-τ)`: in law for every smooth test function (`FreeLimit`); for the average over the whole sphere in law and with the second
  moment (`ZeroModeLimit`); and jointly for finitely many smooth test functions, in law and with all moments (`DsM.ToSphere`).  There is no lower bound for `τ`, so every `M² > 0` occurs;
* `conv`: conversely, if the second moment of the average over the whole sphere converges to the value `r (8π²/3)/M²` of a free field of some mass `M² > 0`, then `t_n/Zs(a_n) → 1 - M²/2`;
* `reach`: every `M² > 0` is reached, along every `a_n → 0`, with `t_n = (1 - M²/2) Zs(a_n)` for large `n`;
* `off`: if `t_n / Zs(a_n) → -∞`, the field disappears: for every continuous `h` the second moment of the average against `h` tends to `0`, and the average tends to `0` in law;
* `off_conv`: conversely, if the second moment of the average over the whole sphere tends to `0`, then `t_n / Zs(a_n) → -∞`.

*What is not said*: nothing for `τ ≥ 1` (see `MassLawAt`); no rates, and no uniformity in `M²`; the convergence of `Zs(a)/log(1/a)^{1/3}` is not shown here, but in `Soft.MassConst` for every scale with these properties.  In `off` nothing is said about the field after division by
its standard deviation.  `Mass.LargeMassAt.gauss` does not help there: it is about the undivided average, whose variance tends to `0`. -/
structure AllMassAt (g b r : ℝ) (Zs : ℝ → ℝ) : Prop where
  law : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) →
    τ < 1 → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) → FreeLimit r (2 * (1 - τ)) a σ ∧ ZeroModeLimit r (2 * (1 - τ)) a σ ∧ DsM.ToSphere (2 * (1 - τ)) r a σ
  conv : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (M2 : ℝ), 0 < M2 → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) →
    Tendsto (fun n => ∫ φ, (a n ^ 3 * sphField (a n) 1 φ) ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * (8 * Real.pi ^ 2 / 3) / M2)) → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 (1 - M2 / 2))
  reach : ∀ M2 : ℝ, 0 < M2 → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∃ (t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ᶠ n in atTop, t n = (1 - M2 / 2) * Zs (a n)) ∧
    (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) ∧ FreeLimit r M2 a σ ∧ ZeroModeLimit r M2 a σ ∧ DsM.ToSphere M2 r a σ
  off : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) →
    Tendsto (fun n => t n / Zs (a n)) atTop atBot → ∀ h : C(S4, ℝ), Tendsto (fun n => ∫ φ, (a n ^ 3 * sphField (a n) h φ) ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 1)
  off_conv : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) →
    Tendsto (fun n => ∫ φ, (a n ^ 3 * sphField (a n) 1 φ) ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 0) → Tendsto (fun n => t n / Zs (a n)) atTop atBot

/-- **The mass law for every `M² > 0`, with one field strength and one scale**, for every small fixed bare coupling.  `g₀` is chosen before the mass.  `b` exists and is unique; states exist for all spacings and all bare
masses (`BoundedMassAt.exist`).  The same `r = 1 + O(g)` and the same `Zs` serve for `AllMassAt`, for the statements of `RealTime/MassStatement.lean` and for the bounded bare masses. -/
def AllMassLaw : Prop := ∃ g₀ C : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g < g₀ → (∃! b, Critical (phiSpin (g / 4) b) 1) ∧ ∀ b, Critical (phiSpin (g / 4) b) 1 →
  ∃ (r : ℝ) (Zs : ℝ → ℝ), 0 < r ∧ |r - 1| ≤ C * g ∧ AllMassAt g b r Zs ∧ MassLawAt g b r Zs ∧ LargeMassAt g b r Zs ∧ BoundedMassAt g b r

/-- **Reflected expectations on the lattice converge to inner products of the real-time theory, for every `M² > 0`.**  This is `DsM.LatticeInner` without the restriction `M² ≤ 2`.  The hypothesis `ToSphere` holds in the
situation of `AllMassAt.law`, for every `M² > 0`. -/
def LatticeInnerAll : Prop := ∀ (M2 r : ℝ) (a : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), 0 < M2 → 0 < r → DsM.ToSphere M2 r a σ →
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K) (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K),
    Particle .dS (DsM.dSW M2 r) 0 (DsM.sphereM M2 r) k w U q ∧
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H) (v : C(S4, ℝ) → H),
    FreeTheory .dS (DsM.sphereM M2 r) w U q e Γ Φ ∧ (∀ f, v f = (Real.exp (-((DsM.sphereM M2 r).cov f f) / 2) : ℂ) • e (Complex.I • q f)) ∧
    ∀ f g : C(S4, ℝ), Rg.bx_Smooth f → Rg.bx_Smooth g → tsupport f ⊆ {p | 0 < (p : R5) 0} → tsupport g ⊆ {p | 0 < (p : R5) 0} →
      Tendsto (fun n => ((∫ φ, Real.cos (a n ^ 3 * sphField (a n) (g - turn flipS f) φ) ∂(σ n : Measure (Site → ℝ)) : ℝ) : ℂ)) atTop (𝓝 (inner ℂ (v f) (v g)))

open DsM.Th in
/-- **The real-time dynamics comes from the lattice, for every `M² > 0`.**  This is `DsM.LatticeDynamics` without the restriction `M² ≤ 2`: in every realisation of the free field of mass `M` on de Sitter space the
correlation functions in the time of the standard observer are the analytic continuations of the limits of the lattice expectations, in the angle of rotation of the sphere
(for `θ₀ > 0`; for `θ₀ = 0` the clause only gives the value at `s = 0`). -/
def LatticeDynamicsAll : Prop := ∀ (M2 r : ℝ) (a : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), 0 < M2 → 0 < r → DsM.ToSphere M2 r a σ →
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K) (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K),
    Particle .dS (DsM.dSW M2 r) 0 (DsM.sphereM M2 r) k w U q →
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : K → H) (Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H) (Φ : TestFn → H →L[ℂ] H) (v : C(S4, ℝ) → H),
    FreeTheory .dS (DsM.sphereM M2 r) w U q e Γ Φ → (∀ f, v f = (Real.exp (-((DsM.sphereM M2 r).cov f f) / 2) : ℂ) • e (Complex.I • q f)) →
    v 0 = e 0 ∧ Dense (Submodule.span ℂ (v '' {f | tsupport f ⊆ {p | 0 < (p : R5) 0}}) : Set H) ∧
    ∀ f g : C(S4, ℝ), Rg.bx_Smooth f → Rg.bx_Smooth g → tsupport f ⊆ {p | 0 < (p : R5) 0} → ∀ θ₀ : ℝ, 0 ≤ θ₀ → (∀ θ ∈ Set.Icc 0 θ₀, tsupport (turn (rotS θ) g) ⊆ {p | 0 < (p : R5) 0}) →
      ∃ 𝓕 : ℂ → ℂ, ContinuousOn 𝓕 (strip θ₀) ∧ DifferentiableOn ℂ 𝓕 (strip' θ₀) ∧ (∃ C : ℝ, ∀ z ∈ strip θ₀, ‖𝓕 z‖ ≤ C) ∧ (∀ s : ℝ, 𝓕 s = inner ℂ (v f) (Γ (time 1 s) (v g))) ∧
        ∀ θ ∈ Set.Icc 0 θ₀, Tendsto (fun n => ((∫ φ, Real.cos (a n ^ 3 * sphField (a n) (turn (rotS θ) g - turn flipS f) φ) ∂(σ n : Measure (Site → ℝ)) : ℝ) : ℂ)) atTop (𝓝 (𝓕 (Complex.I * θ)))

/-- **Mass renormalisation and real time on de Sitter space for every mass `M² > 0`, at a small fixed bare coupling `g`.**  This is `LatticeMassToRealTime` of `RealTime/Together.lean` without the restriction `M² < 5`, and
with moments.  `b` is the critical value of the flat model.  There are a field strength `r = 1 + O(g)` and a scale `Zs(a) ≍ log(1/a)^{1/3}`, chosen before the mass, such that for every `M² > 0` and every `a_n → 0`:

* there are bare masses `2 - t_n` with `t_n = (1 - M²/2) Zs(a_n)` for large `n`, and states of the lattice model with them;
* for every sequence `t_n` with `t_n/Zs(a_n) → 1 - M²/2` and all states, the average of the field against every smooth function `h` on the sphere converges in law to a centred Gaussian variable whose variance is the
  covariance of `DsM.sphereM M2 r`, the field with the kernel `r (-∇² + M²)⁻¹`; the joint laws and all moments of finitely many averages converge too (`DsM.ToSphere`);
* this field continues to the free field of mass `M` (times `√r`) on de Sitter space in real time (`DsM.ContinuesM`).  This clause is a statement about the field on the sphere alone.

By `LatticeInnerAll` and `LatticeDynamicsAll` the lattice expectations converge to inner products and to continued correlation functions of this theory.

*What is not said*: nothing about Ising spins or about the mass in the couplings; no explicit `g₀`, no rates; for the convergence of `Zs(a)/log(1/a)^{1/3}` see `Soft.MassConst`.  No real-time dynamics is given to the lattice model on the sphere (unlike the flat and the half-space models in `LatStatement.lean`): the limit is
taken first, on the sphere, and then continued. -/
def LatticeAllMassToRealTime : Prop := ∃ g₀ C : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g < g₀ → (∃! b, Critical (phiSpin (g / 4) b) 1) ∧ ∀ b, Critical (phiSpin (g / 4) b) 1 →
  ∃ (r : ℝ) (Zs : ℝ → ℝ), 0 < r ∧ |r - 1| ≤ C * g ∧ OneThird Zs ∧ ∀ M2 : ℝ, 0 < M2 →
    (∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
      (∃ (t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ᶠ n in atTop, t n = (1 - M2 / 2) * Zs (a n)) ∧ Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 (1 - M2 / 2)) ∧
        ∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) ∧
      ∀ (t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 (1 - M2 / 2)) → (∀ n, StateK (phiSpin (g / 4) b) (siteK 1 (a n) (2 - t n)) (σ n)) →
        (∀ (H : R5 → ℝ) (h : C(S4, ℝ)), ContDiff ℝ (⊤ : ℕ∞) H → (∀ p : S4, h p = H p) →
          Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-((DsM.sphereM M2 r).cov h h) / 2)))) ∧
        DsM.ToSphere M2 r a σ) ∧
    DsM.ContinuesM M2 (DsM.dSW M2 r) (DsM.sphereM M2 r)
end RealTime.Heavy
