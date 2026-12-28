import Mathlib

/-! The main claim of `small_coupling_revised.tex`, written from the text only.
Everything below is defined from Mathlib. No definition of the project is used.
Three clauses of `MainClaim` were changed later: the infinite lattice is claimed to exist for `a ≤ 1` only, the limit of the running coupling
is given, and the clause for `z = 0` was added. -/

open MeasureTheory Filter Topology ProbabilityTheory
noncomputable section
namespace RgAu

/-! ### The lattice model -/

/-- Sites of `ℤ⁴`. -/
abbrev Site := Fin 4 → ℤ
/-- The box `{-n, …, n}⁴`. -/
def box (n : ℕ) : Finset Site := Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))
/-- A field in the box, continued by `0`. -/
def ext0 {n : ℕ} (φ : box n → ℝ) (x : Site) : ℝ := if h : x ∈ box n then φ ⟨x, h⟩ else 0
/-- The action `∑ₓ ½|∇φ|² + ½ ν(x) φ² + (lam/4) φ⁴`; `box (n+1)` contains a corner of every bond
that touches `box n`, and each bond is counted once. -/
def action (lam : ℝ) (ν : Site → ℝ) {n : ℕ} (φ : box n → ℝ) : ℝ :=
  ∑ x ∈ box (n + 1), ((1 / 2) * ∑ i : Fin 4, (ext0 φ (x + Pi.single i 1) - ext0 φ x) ^ 2
    + (1 / 2) * ν x * ext0 φ x ^ 2 + lam / 4 * ext0 φ x ^ 4)
/-- Expectation in the box, `φ = 0` outside. -/
def boxE (lam : ℝ) (ν : Site → ℝ) (n : ℕ) (G : (Site → ℝ) → ℝ) : ℝ :=
  (∫ φ : box n → ℝ, G (ext0 φ) * Real.exp (-action lam ν φ)) /
    ∫ φ : box n → ℝ, Real.exp (-action lam ν φ)
/-- `μ` is the critical site mass: the infimum of the homogeneous masses with finite
susceptibility `∑ₓ ⟨φ₀φₓ⟩`. -/
def IsCritical (lam μ : ℝ) : Prop :=
  IsGLB {ν : ℝ | ∃ K : ℝ, ∀ n, ∑ x ∈ box n, boxE lam (fun _ => ν) n (fun φ => φ 0 * φ x) ≤ K} μ

/-! ### The sphere in the stereographic chart -/

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E5 := EuclideanSpace ℝ (Fin 5)
/-- The conformal factor. -/
def Om (x : E4) : ℝ := 2 / (1 + ‖x‖ ^ 2)
/-- Inverse stereographic projection `ℝ⁴ → S⁴ ⊂ ℝ⁵`. -/
def sig (x : E4) : E5 :=
  WithLp.toLp 2 (Fin.snoc (fun i => Om x * x i) (1 - Om x) : Fin 5 → ℝ)
/-- Smooth functions on the sphere are restrictions of smooth functions `F` on `ℝ⁵`. -/
def Smooth (F : E5 → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) F
/-- Integral over the sphere. -/
def sphInt (F : E5 → ℝ) : ℝ := ∫ x : E4, Om x ^ 4 * F (sig x)
/-- `∫ (|∇u|² + M² u²)` over the sphere with metric `Ω² dx²`. -/
def sphEnergy (M2 : ℝ) (U : E5 → ℝ) : ℝ :=
  ∫ x : E4, (Om x ^ 2 * ‖fderiv ℝ (fun y => U (sig y)) x‖ ^ 2 + M2 * Om x ^ 4 * U (sig x) ^ 2)
/-- `v = (f, r (-∇² + M²)⁻¹ f)`, as the maximum of `2 (f,u) - r⁻¹ (u, (-∇² + M²) u)`.
For `M = 0` it is meant for `f` of mean zero. -/
def IsFreeVar (r M2 : ℝ) (F : E5 → ℝ) (v : ℝ) : Prop :=
  IsLUB {t | ∃ U, Smooth U ∧ t = 2 * sphInt (fun y => F y * U y) - r⁻¹ * sphEnergy M2 U} v
/-- `Q` is the joint law of the free field with covariance `r (-∇² + M²)⁻¹` on `F₁, …, F_k`. -/
def IsFreeLaw (r M2 : ℝ) {k : ℕ} (F : Fin k → E5 → ℝ) (Q : Measure (Fin k → ℝ)) : Prop :=
  IsProbabilityMeasure Q ∧ ∀ t : Fin k → ℝ, ∃ v : NNReal,
    IsFreeVar r M2 (fun y => ∑ i, t i * F i y) v ∧
      Q.map (fun q => ∑ i, t i * q i) = gaussianReal 0 v

/-! ### The field on the sphere, lattice spacing `a` -/

/-- Site mass `μ_c + z a² θ(ax)`, `θ = -2Ω²/r`. -/
def nuAt (μ r a z : ℝ) (x : Site) : ℝ :=
  μ + z * a ^ 2 * (-2 * Om (WithLp.toLp 2 fun i => a * (x i : ℝ)) ^ 2 / r)
/-- `∫ f φ` over the sphere `= a⁴ ∑ₓ Ω³ f χ` with `χ(ax) = φₓ/a`, for a configuration of
finite support. -/
def pair (a : ℝ) (F : E5 → ℝ) (φ : Site → ℝ) : ℝ :=
  ∑ᶠ x : Site, a ^ 4 * Om (WithLp.toLp 2 fun i => a * (x i : ℝ)) ^ 3 *
    F (sig (WithLp.toLp 2 fun i => a * (x i : ℝ))) * (a⁻¹ * φ x)
/-- Continuous functions of polynomial growth: weak convergence and all moments at once. -/
def Obs (k : ℕ) (G : ℝ → (Fin k → ℝ) → ℝ) : Prop :=
  Continuous (fun p : ℝ × (Fin k → ℝ) => G p.1 p.2) ∧
    ∃ (C : ℝ) (m : ℕ), ∀ s q, |G s q| ≤ C * (1 + |s| + ‖q‖) ^ m
/-- The state of the infinite lattice: limit of boxes. -/
def state (lam μ r a z : ℝ) (G : (Site → ℝ) → ℝ) : ℝ :=
  limUnder atTop fun n => boxE lam (nuAt μ r a z) n G
/-- `S = ⟨X²⟩`, `X = ∫ φ`. -/
def SS (lam μ r a z : ℝ) : ℝ := state lam μ r a z fun φ => pair a (fun _ => 1) φ ^ 2
/-- `(c X, φ(F₁), …, φ(F_k))` converges in law and with all moments to `Q`. -/
def Conv (lam μ r : ℝ) (a z c : ℕ → ℝ) {k : ℕ} (F : Fin k → E5 → ℝ)
    (Q : Measure (ℝ × (Fin k → ℝ))) : Prop :=
  ∀ G, Obs k G → Tendsto (fun j => state lam μ r (a j) (z j) fun φ =>
    G (c j * pair (a j) (fun _ => 1) φ) fun i => pair (a j) (F i) φ) atTop
      (𝓝 (∫ p, G p.1 p.2 ∂Q))

/-! ### The three cases and the claim -/

/-- `vol S⁴ = 8π²/3`. -/
def vS : ℝ := 8 * Real.pi ^ 2 / 3
/-- The probability law with density `∝ exp(-v (y⁴/4 + κ y²/2))`. -/
def quartic (κ : ℝ) : Measure ℝ :=
  let w := (volume : Measure ℝ).withDensity fun y =>
    ENNReal.ofReal (Real.exp (-vS * (y ^ 4 / 4 + κ * y ^ 2 / 2)))
  (w Set.univ)⁻¹ • w

def Case1 (lam μ r : ℝ) (a z : ℕ → ℝ) (M2 : ℝ) : Prop :=
  (∃ s, Tendsto (fun j => SS lam μ r (a j) (z j)) atTop (𝓝 s)) ∧
  ∀ (k : ℕ) (F : Fin k → E5 → ℝ), (∀ i, Smooth (F i)) → ∃ Q, IsFreeLaw r M2 F Q ∧
    Conv lam μ r a z (fun _ => 0) F ((Measure.dirac 0).prod Q)
def Case2 (lam μ r : ℝ) (a z : ℕ → ℝ) : Prop :=
  Tendsto (fun j => SS lam μ r (a j) (z j)) atTop atTop ∧
  Tendsto (fun j => SS lam μ r (a j) (z j) / √(Real.log (1 / a j))) atTop (𝓝 0) ∧
  ∀ (k : ℕ) (F : Fin k → E5 → ℝ), (∀ i, Smooth (F i)) → (∀ i, sphInt (F i) = 0) →
    ∃ Q, IsFreeLaw r 0 F Q ∧
    Conv lam μ r a z (fun j => (√(SS lam μ r (a j) (z j)))⁻¹) F ((gaussianReal 0 1).prod Q)
def Case3 (lam μ r : ℝ) (g : ℝ → ℝ) (a z : ℕ → ℝ) (κ : ℝ) : Prop :=
  (∃ c > 0, Tendsto (fun j => SS lam μ r (a j) (z j) / √(Real.log (1 / a j))) atTop (𝓝 c)) ∧
  ∀ (k : ℕ) (F : Fin k → E5 → ℝ), (∀ i, Smooth (F i)) → (∀ i, sphInt (F i) = 0) →
    ∃ Q, IsFreeLaw r 0 F Q ∧
    Conv lam μ r a z (fun j => g (a j) ^ (1 / 4 : ℝ) / vS) F ((quartic κ).prod Q)

/-- Exactly one of the three cases. -/
def OneCase (lam μ r : ℝ) (g : ℝ → ℝ) (a z : ℕ → ℝ) : Prop :=
  ((∃ M2, 0 < M2 ∧ M2 ≤ 2 ∧ Case1 lam μ r a z M2) ∧ ¬ Case2 lam μ r a z ∧
      ¬ ∃ κ, Case3 lam μ r g a z κ) ∨
  (Case2 lam μ r a z ∧ (¬ ∃ M2, 0 < M2 ∧ M2 ≤ 2 ∧ Case1 lam μ r a z M2) ∧
      ¬ ∃ κ, Case3 lam μ r g a z κ) ∨
  ((∃ κ, Case3 lam μ r g a z κ) ∧ (¬ ∃ M2, 0 < M2 ∧ M2 ≤ 2 ∧ Case1 lam μ r a z M2) ∧
      ¬ Case2 lam μ r a z)

/-- The spacings tend to zero through positive values. -/
def ToZero (a : ℕ → ℝ) : Prop := (∀ j, 0 < a j) ∧ Tendsto a atTop (𝓝 0)

/-- The claim. `lam` is the bare coupling, `r` and `g` (running coupling) depend on it only. Both are determined:
`r` by the critical model without the mass term (second clause), and `g a ~ 8π² / (9 r² log (1/a))`. -/
def MainClaim : Prop :=
  ∃ lams > 0, ∃ Cr : ℝ, ∀ lam, 0 < lam → lam ≤ lams →
  ∃ μ, IsCritical lam μ ∧ ∃ r > 0, |r - 1| ≤ Cr * lam ∧
  ∃ g : ℝ → ℝ, (∀ a, 0 < g a) ∧
    Tendsto (fun a => g a * Real.log (1 / a)) (𝓝[>] 0) (𝓝 (8 * Real.pi ^ 2 / (9 * r ^ 2))) ∧
  -- `z = 0`, the critical model of flat space: `S` does not contain `r` here (`SS_zero`), so this determines `r`
  (∀ a : ℕ → ℝ, ToZero a → Tendsto (fun j => SS lam μ r (a j) 0) atTop (𝓝 (r * vS / 2)) ∧
    Case1 lam μ r a (fun _ => 0) 2) ∧
  -- the infinite lattice exists (first text: without `a ≤ 1`)
  (∀ a z : ℝ, 0 < a → a ≤ 1 → 0 ≤ z → ∀ (c : ℝ) (k : ℕ) (F : Fin k → E5 → ℝ), (∀ i, Smooth (F i)) →
    ∀ G, Obs k G → ∃ l, Tendsto (fun n => boxE lam (nuAt μ r a z) n fun φ =>
      G (c * pair a (fun _ => 1) φ) fun i => pair a (F i) φ) atTop (𝓝 l)) ∧
  -- the three cases
  (∀ a z : ℕ → ℝ, ToZero a → (∀ j, 0 ≤ z j) →
    (∃ C : ℝ, ∀ᶠ j in atTop, SS lam μ r (a j) (z j) ≤ C * √(Real.log (1 / a j))) →
    ∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧
      OneCase lam μ r g (a ∘ s ∘ t) (z ∘ s ∘ t)) ∧
  -- every parameter occurs
  (∀ M2, 0 < M2 → M2 ≤ 2 → ∃ z : ℝ → ℝ, (∀ a, 0 ≤ z a) ∧
    ∀ a : ℕ → ℝ, ToZero a → Case1 lam μ r a (z ∘ a) M2) ∧
  (∀ κ : ℝ, ∃ z : ℝ → ℝ, (∀ a, 0 ≤ z a) ∧
    ∀ a : ℕ → ℝ, ToZero a → Case3 lam μ r g a (z ∘ a) κ)

/-- Without the mass term nothing depends on `r`. -/
theorem SS_zero (lam μ r r' a : ℝ) : SS lam μ r a 0 = SS lam μ r' a 0 := by
  have h : nuAt μ r a 0 = nuAt μ r' a 0 := funext fun x => by simp [nuAt]
  unfold SS state
  rw [h]

end RgAu
