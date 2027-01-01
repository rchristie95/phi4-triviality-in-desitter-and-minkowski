import DSTriviality.StatementAdS

/-!
# Real time on the half-space: definitions

The half-space `y₃ > 0` of `ℝ⁴` is Euclidean anti-de Sitter space in Poincaré coordinates.  Coordinate `0` is the (Euclidean) Poincaré time, coordinates `1, 2` are
the directions of space along the boundary, and `y₃ = z` is the distance from the boundary.  The symmetries used here are those of the coordinates `0, 1, 2` and, for scale
invariant covariances, the dilatations `y ↦ e^t y`.

* `HTest`: real continuous functions with compact support *inside* the open half-space.
* `HalfCov C`: `C` is the covariance of a Gaussian field on the half-space, invariant under all real translations of `y₀, y₁, y₂` and under the symmetries of the cube in these three coordinates,
  and reflection positive in `y₀`.
* `Dynamics v E W`: unitary time evolution `exp(-itH) = E (i t)` with `H ≥ 0`, and commuting unitary translations `W` of `y₁, y₂`.
* `Theory C v E W k E₁ W₁`: the quantum theory in real Poincaré time that belongs to `C`, with the free structure: coherent states over the one-particle space.
* `Dilates p v E W D`: unitary dilatations with `D t exp(-zH) D t⁻¹ = exp(-e^t z H)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace RealTime.AdsT

open FlatTriviality

/-! ### Test functions on the half-space -/

/-- The test functions whose support is a compact subset of the open half-space `y₃ > 0`. -/
def halfTest : Submodule ℝ Test where
  carrier := {f | tsupport f ⊆ {y | 0 < y 3}}
  add_mem' {f g} hf hg := (tsupport_add (f := f) (g := g)).trans (Set.union_subset hf hg)
  zero_mem' := by
    change tsupport (fun _ : Fin 4 → ℝ => (0 : ℝ)) ⊆ _
    simp [tsupport, Function.support_fun_zero]
  smul_mem' c f hf := (tsupport_smul_subset_right (fun _ : Fin 4 → ℝ => c) f).trans hf

/-- Test functions on the half-space; `f.1` is the function on `ℝ⁴`. -/
abbrev HTest := halfTest

/-- `f ∘ e`, for a homeomorphism `e` such that `e⁻¹` maps the half-space into itself. -/
def move (f : HTest) (e : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ)) (h : ∀ y, 0 < e y 3 → 0 < y 3) : HTest := ⟨f.1.comp e, by
  have k : tsupport (f.1.comp e) = e ⁻¹' tsupport f.1 := tsupport_comp_eq_preimage f.1 e
  change tsupport (f.1.comp e) ⊆ _
  rw [k]; exact fun y hy => h y (f.2 hy)⟩

/-- The vector `(b₀, b₁, b₂, 0)`, parallel to the boundary. -/
def hvec (b : Fin 3 → ℝ) : Fin 4 → ℝ := ![b 0, b 1, b 2, 0]

/-- The translate `f(y - (b, 0))`. -/
def slide (b : Fin 3 → ℝ) (f : HTest) : HTest := move f (Homeomorph.subRight (hvec b)) fun _ h => by simpa [hvec] using h

/-- The symmetries `y ↦ (s_i y_σ(i))_i` of the cube that do not touch the coordinate `y₃`. -/
def csym (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤˣ) (hσ : σ 3 = 3) (hs : s 3 = 1) (f : HTest) : HTest :=
  move f (cubeSym σ s) fun y h => by simpa [cubeSym, hσ, hs] using h

/-- The reflection of time, `y₀ ↦ -y₀`. -/
def trefl (f : HTest) : HTest := csym 1 (Function.update 1 0 (-1)) rfl (by simp) f

/-- `f` lives at positive times. -/
def PosT (f : HTest) : Prop := PosTime f.1

/-- The dilated function `e^(-p t) f(e^(-t) y)`. -/
noncomputable def dil (p : ℕ) (t : ℝ) (f : HTest) : HTest :=
  Real.exp (-(p * t)) • move f (Homeomorph.smulOfNeZero (Real.exp (-t)) (Real.exp_pos _).ne') fun _ h => pos_of_mul_pos_right h (Real.exp_pos _).le

/-- The translation by `t` in time. -/
def tvec (t : ℝ) : Fin 3 → ℝ := Pi.single 0 t

/-! ### The Euclidean field -/

/-- The covariance of a Gaussian field on the half-space `y₃ > 0`, invariant under all real translations of `y₀, y₁, y₂` and under permutations and reflections of these coordinates, and reflection positive. -/
structure HalfCov (C : HTest → HTest → ℝ) : Prop where
  symm : ∀ f g, C f g = C g f
  add : ∀ f g h, C (f + g) h = C f h + C g h
  smul : ∀ (c : ℝ) f g, C (c • f) g = c * C f g
  nonneg : ∀ f, 0 ≤ C f f
  /-- `C` is continuous for uniform convergence with supports in the compact set `‖y‖ ≤ r`, `y₃ ≥ 1/r` of the half-space. -/
  bound : ∀ r : ℝ, ∃ B : ℝ, ∀ f g : HTest, (∀ y, f.1 y ≠ 0 → ‖y‖ ≤ r ∧ 1 / r ≤ y 3) → (∀ y, g.1 y ≠ 0 → ‖y‖ ≤ r ∧ 1 / r ≤ y 3) →
    ∀ M N : ℝ, (∀ y, |f.1 y| ≤ M) → (∀ y, |g.1 y| ≤ N) → |C f g| ≤ B * M * N
  transl : ∀ b f g, C (slide b f) (slide b g) = C f g
  cube : ∀ σ s hσ hs f g, C (csym σ s hσ hs f) (csym σ s hσ hs g) = C f g
  /-- Reflection positivity. -/
  refl_pos : ∀ f, PosT f → 0 ≤ C (trefl f) f
  /-- The two-point function is nonnegative. -/
  pos : ∀ f g : HTest, (∀ y, 0 ≤ f.1 y) → (∀ y, 0 ≤ g.1 y) → 0 ≤ C f g

/-- `C` is invariant under the dilatations `f ↦ e^(-p t) f(e^(-t) y)`. -/
def DilInv (p : ℕ) (C : HTest → HTest → ℝ) : Prop := ∀ t f g, C (dil p t f) (dil p t g) = C f g

/-! ### Real time -/

/-- Unitary time evolution with positive energy and unitary translations of space on a Hilbert space `H`, for vectors `v f` labelled by test functions at positive times.
`E z` is `exp(-zH)` for `Re z ≥ 0`: Euclidean time for real `z`, real time `exp(-itH)` for `z = i t`.  That it is a contraction for all `Re z ≥ 0` says `H ≥ 0`.
`W a`, for `a = (0, a₁, a₂)`, is the translation by `a` parallel to the boundary. -/
structure Dynamics {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : HTest → H) (E : ℂ → H →L[ℂ] H) (W : (Fin 3 → ℝ) → H →L[ℂ] H) : Prop where
  dense : Dense (Submodule.span ℂ (v '' {f | PosT f}) : Set H)
  euclid : ∀ t : ℝ, 0 ≤ t → ∀ f, PosT f → E t (v f) = v (slide (tvec t) f)
  zero : E 0 = 1
  add : ∀ z w : ℂ, 0 ≤ z.re → 0 ≤ w.re → E (z + w) = E z * E w
  contr : ∀ z : ℂ, 0 ≤ z.re → ∀ x, ‖E z x‖ ≤ ‖x‖
  adj : ∀ z : ℂ, 0 ≤ z.re → ∀ x y, inner ℂ (E z x) y = inner ℂ x (E (star z) y)
  holo : DifferentiableOn ℂ E {z | 0 < z.re}
  cont : ∀ x, ContinuousOn (fun z => E z x) {z | 0 ≤ z.re}
  unitary : ∀ t : ℝ, ∀ x y, inner ℂ (E (Complex.I * t) x) (E (Complex.I * t) y) = inner ℂ x y
  space : ∀ a, a 0 = 0 → ∀ f, PosT f → W a (v f) = v (slide a f)
  space_unitary : ∀ a, a 0 = 0 → ∀ x y, inner ℂ (W a x) (W a y) = inner ℂ x y
  space_add : ∀ a b, a 0 = 0 → b 0 = 0 → W (a + b) = W a * W b
  space_comm : ∀ a, a 0 = 0 → ∀ z : ℂ, 0 ≤ z.re → W a * E z = E z * W a
  space_cont : ∀ x, ContinuousOn (fun a => W a x) {a | a 0 = 0}

/-- **The quantum theory in real Poincaré time** that belongs to the Gaussian field with covariance `C` on the half-space.
`v f` is the vector of the functional `exp(i φ(f))`, `v 0` is the vacuum. -/
structure Theory (C : HTest → HTest → ℝ) {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (v : HTest → H) (E : ℂ → H →L[ℂ] H) (W : (Fin 3 → ℝ) → H →L[ℂ] H) (k : HTest → K) (E₁ : ℂ → K →L[ℂ] K) (W₁ : (Fin 3 → ℝ) → K →L[ℂ] K) : Prop where
  /-- The inner product is the reflected expectation `⟨exp(i φ(g) - i φ(θf))⟩` of the Euclidean field. -/
  inner_field : ∀ f g, PosT f → PosT g → inner ℂ (v f) (v g) = Real.exp (-(C (g - trefl f) (g - trefl f)) / 2)
  dyn : Dynamics v E W
  vac_norm : ‖v 0‖ = 1
  vac_time : ∀ z : ℂ, 0 ≤ z.re → E z (v 0) = v 0
  vac_space : ∀ a, a 0 = 0 → W a (v 0) = v 0
  /-- The one-particle space. -/
  inner_one : ∀ f g, PosT f → PosT g → inner ℂ (k f) (k g) = C (trefl f) g
  dyn_one : Dynamics k E₁ W₁
  /-- No interaction: `H` is the Fock space over `K` with the evolution given by `E₁`; `v f` is a multiple of the coherent state of `k f`. -/
  free : ∀ z : ℂ, 0 ≤ z.re → ∀ f g, PosT f → PosT g → inner ℂ (v f) (E z (v g)) = Real.exp (-(C f f + C g g) / 2) * Complex.exp (inner ℂ (k f) (E₁ z (k g)))

/-- The Gaussian field with covariance `C` has a quantum theory in real Poincaré time, without interaction. -/
def HRealTime (C : HTest → HTest → ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (v : HTest → H) (E : ℂ → H →L[ℂ] H) (W : (Fin 3 → ℝ) → H →L[ℂ] H) (k : HTest → K) (E₁ : ℂ → K →L[ℂ] K) (W₁ : (Fin 3 → ℝ) → K →L[ℂ] K), Theory C v E W k E₁ W₁

/-- Unitary dilatations.  `time` says `D t exp(-zH) D t⁻¹ = exp(-e^t z H)`, in particular for real time `z = i s`, that is `D t H D t⁻¹ = e^t H`: the Hamiltonian contains no scale. -/
structure Dilates (p : ℕ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : HTest → H) (E : ℂ → H →L[ℂ] H) (W : (Fin 3 → ℝ) → H →L[ℂ] H) (D : ℝ → H →L[ℂ] H) : Prop where
  act : ∀ t f, PosT f → D t (v f) = v (dil p t f)
  unitary : ∀ t x y, inner ℂ (D t x) (D t y) = inner ℂ x y
  zero : D 0 = 1
  add : ∀ s t, D (s + t) = D s * D t
  cont : ∀ x, Continuous fun t => D t x
  time : ∀ t (z : ℂ), 0 ≤ z.re → D t * E z = E (Real.exp t * z) * D t
  space : ∀ t a, a 0 = 0 → D t * W a = W (Real.exp t • a) * D t

/-- The theory of `HRealTime`, with unitary dilatations on the Fock space and on the one-particle space. -/
def HScaleTime (p : ℕ) (C : HTest → HTest → ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (v : HTest → H) (E : ℂ → H →L[ℂ] H) (W : (Fin 3 → ℝ) → H →L[ℂ] H) (k : HTest → K) (E₁ : ℂ → K →L[ℂ] K) (W₁ : (Fin 3 → ℝ) → K →L[ℂ] K) (D : ℝ → H →L[ℂ] H) (D₁ : ℝ → K →L[ℂ] K),
    Theory C v E W k E₁ W₁ ∧ Dilates p v E W D ∧ Dilates p k E₁ W₁ D₁

end RealTime.AdsT
