import DSTriviality.StatementSmallCoupling
import FixedCoupling.StatementSphereLaw

/-!
# The main Claim of `small_coupling_revised.tex` and its torus: the definitions of `final_draft.lean`

Definitions only (prefix `bx_`).  Dictionary: `φ` = lattice field, `J = 1`, single spin weight `exp(-(λ₀/4) s⁴ - b s²)`, `ν = 2 b - 8`; `z θ` of the text is `-t Ω²`
with `t = 2 z / r ≥ 0`, so the coupling matrix is `siteK 1 a (2 - t)`; `∫ h φ` over the sphere is `a³ * sphField a h φ`.
Changed against the draft: the side of the torus in `bx_Geo.side` is `𝖫^(q+3)` (route.md, section 5, item 3).
-/

open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality

namespace Rg

/-- `𝖫 = log (1/a)`. -/
noncomputable def bx_LL (a : ℝ) : ℝ := Real.log (1 / a)
/-- `𝗏 = 8π²/3`, the volume of the sphere. -/
noncomputable def bx_vv : ℝ := 8 * Real.pi ^ 2 / 3
/-- Smooth on all of the sphere. -/
def bx_Smooth (h : C(S4, ℝ)) : Prop := ∃ H : R5 → ℝ, ContDiff ℝ (⊤ : ℕ∞) H ∧ ∀ p : S4, h p = H p
/-- `(h, (-∇² + M²)⁻¹ h)` as a supremum.  For `M² = 0` it is used only if `∫ h = 0`. -/
noncomputable def bx_sobo (M2 : ℝ) (h : S4 → ℝ) : ℝ :=
  sSup {v | ∃ F : R5 → ℝ, ContDiff ℝ 2 F ∧ v = 2 * ∫ p : S4, h p * F p ∂area - ∫ p : S4, F p * (-sphLap F p + M2 * F p) ∂area}

/-- A probability space with the integrals `∫ h φ` over the sphere. -/
structure bx_Sys where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  fld : C(S4, ℝ) → Ω → ℝ
attribute [instance] bx_Sys.mΩ

/-- `S = ⟨X²⟩`, `X = ∫ φ`. -/
noncomputable def bx_Sys.S (s : bx_Sys) : ℝ := ∫ o, s.fld 1 o ^ 2 ∂s.P

/-- `(c_n X, ∫ h_1 φ, …, ∫ h_k φ)` converges in law and with all moments to `π ⊗ ν`; `ν` is the centred Gaussian law with
variances `r (h, (-∇² + M²)⁻¹ h)`.  The functions `F` have polynomial growth, so bounded continuous `F` and all mixed moments are included. -/
def bx_JLim (s : ℕ → bx_Sys) (c : ℕ → ℝ) (π : Measure ℝ) (r M2 : ℝ) {k : ℕ} (h : Fin k → C(S4, ℝ)) : Prop :=
  ∃ ν : ProbabilityMeasure (Fin k → ℝ),
    (∀ e : Fin k → ℝ, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, e i * x i) = gaussianReal 0 (r * bx_sobo M2 fun p => ∑ i, e i * h i p).toNNReal) ∧
    ∀ F : ℝ × (Fin k → ℝ) → ℝ, Continuous F → (∃ (A : ℝ) (m : ℕ), ∀ x, |F x| ≤ A * (1 + ‖x‖) ^ m) →
      (∀ᶠ n in atTop, Integrable (fun o => F (c n * (s n).fld 1 o, fun i => (s n).fld (h i) o)) (s n).P) ∧
      Tendsto (fun n => ∫ o, F (c n * (s n).fld 1 o, fun i => (s n).fld (h i) o) ∂(s n).P) atTop (𝓝 (∫ x, F x ∂π.prod (ν : Measure (Fin k → ℝ))))

/-- Case 1, fixed mass.  `c = 0`, so the first component is absent; `h = 1` is allowed, so `X` is one of the averages. -/
def bx_Case1 (r M2 : ℝ) (s : ℕ → bx_Sys) : Prop :=
  Tendsto (fun n => (s n).S) atTop (𝓝 (r * bx_vv / M2)) ∧
  ∀ (k : ℕ) (h : Fin k → C(S4, ℝ)), (∀ i, bx_Smooth (h i)) → bx_JLim s 0 (Measure.dirac 0) r M2 h

/-- Case 2, intermediate. -/
def bx_Case2 (r : ℝ) (a : ℕ → ℝ) (s : ℕ → bx_Sys) : Prop :=
  Tendsto (fun n => (s n).S) atTop atTop ∧ Tendsto (fun n => (s n).S / √(bx_LL (a n))) atTop (𝓝 0) ∧
  ∀ (k : ℕ) (h : Fin k → C(S4, ℝ)), (∀ i, bx_Smooth (h i) ∧ ∫ p, h i p ∂area = 0) → bx_JLim s (fun n => 1 / √(s n).S) (gaussianReal 0 1) r 0 h

/-- `c(κ)` of (ckappa), with `cg = lim ĝ 𝖫`. -/
noncomputable def bx_cκ (cg κ : ℝ) : ℝ := bx_vv ^ 2 / √cg * meanL κ fun y => y ^ 2

/-- Case 3, light window.  `ĝ` is replaced by `cg/𝖫`; since `ĝ 𝖫 → cg` this gives the same limits. -/
def bx_Case3 (r cg κ : ℝ) (a : ℕ → ℝ) (s : ℕ → bx_Sys) : Prop :=
  Tendsto (fun n => (s n).S / √(bx_LL (a n))) atTop (𝓝 (bx_cκ cg κ)) ∧
  ∀ (k : ℕ) (h : Fin k → C(S4, ℝ)), (∀ i, bx_Smooth (h i) ∧ ∫ p, h i p ∂area = 0) →
    bx_JLim s (fun n => (cg / bx_LL (a n)) ^ (1 / 4 : ℝ) / bx_vv) (quartP κ) r 0 h

/-- The infinite lattice in the state `σ`. -/
noncomputable def bx_latSys (a : ℝ) (σ : ProbabilityMeasure (Site → ℝ)) : bx_Sys := ⟨Site → ℝ, σ, fun h φ => a ^ 3 * sphField a h φ⟩
/-- `σ` is a state of the model of the Claim. -/
def bx_IsSt (l b a t : ℝ) (σ : ProbabilityMeasure (Site → ℝ)) : Prop := StateK (phiSpin (l / 4) b) (siteK 1 a (2 - t)) σ

/-- The conclusions at one bare coupling. -/
structure bx_MainAt (l b r cg : ℝ) : Prop where
  /-- States exist. In every state the sums converge absolutely, a.s., and all moments are finite. -/
  exist : ∀ a t : ℝ, 0 < a → a ≤ 1 → 0 ≤ t → (∃ σ, bx_IsSt l b a t σ) ∧ ∀ σ, bx_IsSt l b a t σ →
    (∀ᵐ φ ∂(σ : Measure (Site → ℝ)), Summable fun x : Site => cf a x ^ 3 * |φ x|) ∧
    ∀ (h : C(S4, ℝ)) (m : ℕ), Integrable (fun φ => |sphField a h φ| ^ m) (σ : Measure (Site → ℝ))
  /-- Every sequence with `S ≤ C 𝖫^{1/2}`. -/
  main : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (C : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) → (∀ n, bx_IsSt l b (a n) (t n) (σ n)) →
    (∀ᶠ n in atTop, (bx_latSys (a n) (σ n)).S ≤ C * √(bx_LL (a n))) → ∀ i : ℕ → ℕ, StrictMono i → ∃ j : ℕ → ℕ, StrictMono j ∧
      let u := i ∘ j
      let s := fun n => bx_latSys (a (u n)) (σ (u n))
      (∃ M2, 0 < M2 ∧ M2 ≤ 2 ∧ bx_Case1 r M2 s) ∨ bx_Case2 r (a ∘ u) s ∨ ∃ κ, bx_Case3 r cg κ (a ∘ u) s
  /-- Every `M² ∈ (0, 2]` occurs, along the whole sequence and for all states. -/
  mass : ∀ M2, 0 < M2 → M2 ≤ 2 → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∃ t : ℕ → ℝ, (∀ n, 0 ≤ t n) ∧
    ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → bx_Case1 r M2 fun n => bx_latSys (a n) (σ n)
  /-- Every `κ` occurs. -/
  light : ∀ κ : ℝ, ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∃ t : ℕ → ℝ, (∀ n, 0 ≤ t n) ∧
    ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → bx_Case3 r cg κ a fun n => bx_latSys (a n) (σ n)

/-- **The main Claim.** The order of the constants: `λ_*, C` first, then `λ₀`, then `b, r, cg`, then the sequences. -/
def bx_MainClaim : Prop := ∃ ls : ℝ, 0 < ls ∧ ∃ Cr : ℝ, ∀ l, 0 < l → l ≤ ls →
  (∃! b, Critical (phiSpin (l / 4) b) 1) ∧ ∀ b, Critical (phiSpin (l / 4) b) 1 → ∃ r cg : ℝ, 0 < r ∧ |r - 1| ≤ Cr * l ∧ 0 < cg ∧ bx_MainAt l b r cg

/-! ## 2. The torus -/

/-- `∑ (g/4 φ⁴ + ½ ν(x) φ² + ½ φ(-Δφ))`; `torU` is the case of constant `ν`. -/
noncomputable def bx_torE {n : ℕ} [NeZero n] (g : ℝ) (ν : Tor n → ℝ) (φ : Tor n → ℝ) : ℝ :=
  ∑ x, (1 / 4 * g * φ x ^ 4 + 1 / 2 * ν x * φ x ^ 2 + 1 / 2 * (φ x * ∑ i, (2 * φ x - φ (x + Pi.single i 1) - φ (x - Pi.single i 1))))
/-- The Gibbs measure on the torus. -/
noncomputable def bx_torP {n : ℕ} [NeZero n] (g : ℝ) (ν : Tor n → ℝ) : Measure (Tor n → ℝ) :=
  volume.withDensity fun φ => ENNReal.ofReal (Real.exp (-bx_torE g ν φ) / ∫ ψ : Tor n → ℝ, Real.exp (-bx_torE g ν ψ))
/-- Macroscopic coordinates, in the cube around the origin. -/
noncomputable def bx_torY {n : ℕ} (a : ℝ) (x : Tor n) : Fin 4 → ℝ := fun i => a * (x i).valMinAbs
/-- `|x|`. -/
noncomputable def bx_nr (y : Fin 4 → ℝ) : ℝ := √(∑ i, y i ^ 2)
/-- `∫ h φ` on the torus. -/
noncomputable def bx_tfld {n : ℕ} [NeZero n] (a : ℝ) (h : C(S4, ℝ)) (φ : Tor n → ℝ) : ℝ := a ^ 3 * ∑ x : Tor n, conf (bx_torY a x) ^ 3 * h (stereo (bx_torY a x)) * φ x

/-- The numbers that define the torus for every spacing `a`. -/
structure bx_Fam where
  n : ℝ → ℕ
  n0 : ∀ a, NeZero (n a)
  /-- `z_*` and `r_a` -/
  zs : ℝ → ℝ
  ra : ℝ → ℝ
  /-- the cut of the lump near the faces, `0 ≤ u ≤ 1` -/
  u : ∀ a, Tor (n a) → ℝ
  /-- the added mass `z_* 𝗆` in macroscopic units -/
  w : ∀ a, Tor (n a) → ℝ
  /-- the largest `t` that is considered -/
  t1 : ℝ → ℝ
attribute [instance] bx_Fam.n0

/-- The site mass (torusmass). -/
noncomputable def bx_Fam.mass (T : bx_Fam) (νc a t : ℝ) (x : Tor (T.n a)) : ℝ := νc - t * a ^ 2 * conf (bx_torY a x) ^ 2 * T.u a x + a ^ 2 * T.w a x
/-- The measure on the torus. -/
noncomputable def bx_Fam.P (T : bx_Fam) (g νc a t : ℝ) : Measure (Tor (T.n a) → ℝ) := bx_torP g (T.mass νc a t)
/-- The torus as a system. -/
noncomputable def bx_Fam.sys (T : bx_Fam) (g νc a t : ℝ) : bx_Sys := ⟨Tor (T.n a) → ℝ, T.P g νc a t, bx_tfld a⟩
/-- `τ = (r_a / r)(z / z_*) = r_a t / (2 z_*)`. -/
noncomputable def bx_Fam.tau (T : bx_Fam) (a t : ℝ) : ℝ := T.ra a * t / (2 * T.zs a)

/-- Geometry of the torus for the power `ρ = 𝖫^q`.  `C`, `c` may depend on `q`, `λ₀`, but not on `a`. -/
structure bx_Geo (T : bx_Fam) (q : ℕ) : Prop where
  side : ∃ C, ∀ᶠ a in 𝓝[>] 0, bx_LL a ^ (q + 3) ≤ a * T.n a ∧ a * T.n a ≤ C * bx_LL a ^ (q + 3)
  zs : ∃ c C, 0 < c ∧ ∀ᶠ a in 𝓝[>] 0, c * bx_LL a ^ (1 / 3 : ℝ) ≤ T.zs a ∧ T.zs a ≤ C * bx_LL a ^ (1 / 3 : ℝ)
  u : ∀ᶠ a in 𝓝[>] 0, ∀ x, 0 ≤ T.u a x ∧ T.u a x ≤ 1 ∧ (bx_nr (bx_torY a x) ≤ a * T.n a / 4 → T.u a x = 1)
  w : ∃ c C, 0 < c ∧ ∀ᶠ a in 𝓝[>] 0, ∀ x, 0 ≤ T.w a x ∧ T.w a x ≤ C * T.zs a * (bx_LL a ^ (2 * q))⁻¹ ∧
    (bx_nr (bx_torY a x) ≤ bx_LL a ^ q → T.w a x = 0) ∧ (3 / 2 * bx_LL a ^ q ≤ bx_nr (bx_torY a x) → c * T.zs a * (bx_LL a ^ (2 * q))⁻¹ ≤ T.w a x)
  t1 : ∀ᶠ a in 𝓝[>] 0, 0 < T.t1 a
  /-- `τ ≤ 1 + o(1)` -/
  tau : Tendsto (fun a => T.tau a (T.t1 a)) (𝓝[>] 0) (𝓝 1)


end Rg
