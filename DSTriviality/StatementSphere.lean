module

public import DSTriviality.StatementCrit

/-!
# The sphere at the critical coupling, on two pages

This file states, with Mathlib and the files `Statement*.lean` only, what is proved on the sphere `S⁴` of radius one at zero offset.

* **The lattice model.**  The point with stereographic coordinates `y ∈ ℝ⁴` is `stereo y`, the metric of the sphere is `conf(y)² dy²`, and the lattice is `aℤ⁴` in
  these coordinates.  At offset zero the conformal coupling to the curvature is the whole mass term, and it is absorbed by the change of variables
  `φ_sphere = φ/conf`.  In the variable `φ` the lattice model on the sphere is then the flat model with the same couplings.  The average of the sphere's field
  against `h` over the volume `conf⁴ dy` is `∑ conf³ h φ` (`sphField`).
  **This is a definition of the model on the sphere.**  Its lattice spacing on the sphere is `a·conf(y)`, which varies from point to point, and the bare mass is
  critical in these local units.  The lattice model itself is the flat critical model, and the sphere enters through the change of variables only.  For Ising the
  spins `±1` are the values of `φ`, not of `φ_sphere`.  Other lattices on the sphere are not covered.
  For `φ⁴` the sum in `sphField` converges for almost every `φ` (`Phi4.good_ae` in `PhiField.lean`); for Ising spins it converges for every `φ`.
* `SphereFree ρ`: at the critical coupling these averages, divided by the standard deviation of the average of the field over the whole sphere, converge in law
  to a Gaussian field with covariance `sphCov`, along every sequence of spacings `a_n → 0` such that `⌊log₂ ⌊1/a_n⌋⌋` avoids a fixed set of density zero.
  The set may depend on `ρ`, and density refers to the scales `j = ⌊log₂(1/a)⌋`, so scales are counted logarithmically, as in `StatementCrit.lean`.
  **Nothing is said about the scales in this set**, nor about offsets other than zero.
* `ConformalField`: `sphCov` has, up to its normalisation, the kernel `green` of the inverse `G` of `-Δ + 2` on the unit sphere (`M² = 2H²` for the sphere of
  radius `1/H`).  What is proved is `G(-Δ + 2)F = F` for all functions `F` of class `C²`.  The covariance is invariant under all rotations and reflections of the sphere.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- `ℝ⁵` with its Euclidean norm. -/
abbrev R5 := EuclideanSpace ℝ (Fin 5)

/-- The unit sphere in `ℝ⁵`. -/
noncomputable abbrev S4 := Metric.sphere (0 : R5) 1

/-- The conformal factor `2/(1 + |y|²)`. -/
noncomputable def conf (y : Fin 4 → ℝ) : ℝ := 2 / (1 + ∑ i, y i ^ 2)

/-- The point of the sphere with stereographic coordinates `y`. -/
noncomputable def stereo (y : Fin 4 → ℝ) : S4 := ⟨!₂[conf y - 1, conf y * y 0, conf y * y 1, conf y * y 2, conf y * y 3], by
  have h : conf y * (1 + ∑ i, y i ^ 2) = 2 := div_mul_cancel₀ _ (by positivity)
  rw [Fin.sum_univ_four] at h
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_five]
  simp only [Real.norm_eq_abs, sq_abs]
  simp
  linear_combination conf y * h⟩

/-- The surface measure of the sphere. -/
noncomputable def area : Measure S4 := (volume : Measure R5).toSphere

/-- `1/(4π²|p - q|²)`, with the distance in `ℝ⁵`. -/
noncomputable def green (p q : S4) : ℝ := 1 / (4 * Real.pi ^ 2 * ‖(p : R5) - q‖ ^ 2)

/-- The covariance `∬ f(p) g(q) green(p, q)`, divided by its value for `f = g = 1`. -/
noncomputable def sphCov (f g : C(S4, ℝ)) : ℝ := (∫ z : S4 × S4, f z.1 * g z.2 * green z.1 z.2 ∂area.prod area) / ∫ z : S4 × S4, green z.1 z.2 ∂area.prod area

/-- The Laplace operator of the sphere: the Laplacian on `ℝ⁵` of the extension `F(x/|x|)`. -/
noncomputable def sphLap (F : R5 → ℝ) (p : S4) : ℝ := Laplacian.laplacian (fun x : R5 => F (‖x‖⁻¹ • x)) (p : R5)

/-- `f ∘ R` for an orthogonal map `R` of `ℝ⁵`. -/
def turn (R : R5 ≃ₗᵢ[ℝ] R5) (f : C(S4, ℝ)) : C(S4, ℝ) := ⟨fun p => f ⟨R p, by simp⟩, by fun_prop⟩

/-- The average of the sphere's field against `h`, for the spacing `a`, up to the constant `a⁴`. -/
noncomputable def sphField (a : ℝ) (h : C(S4, ℝ)) (φ : Site → ℝ) : ℝ := ∑' x : Site, conf (fun i => a * x i) ^ 3 * h (stereo fun i => a * x i) * φ x

/-- The average in units of the standard deviation of the average over the whole sphere. -/
noncomputable def sphT (μ : ProbabilityMeasure (Site → ℝ)) (a : ℝ) (h : C(S4, ℝ)) (φ : Site → ℝ) : ℝ :=
  sphField a h φ / √(∫ ψ, sphField a 1 ψ ^ 2 ∂(μ : Measure (Site → ℝ)))

/-- **The limit on the sphere at the critical coupling and zero offset**, on a set of scales of density one.  Scales are
counted logarithmically, and the set may depend on `ρ`.  All `h` are allowed, so the joint laws of several
averages converge as well. -/
def SphereFree (ρ : Measure ℝ) : Prop := (∃ J, Critical ρ J) ∧ ∃ E : Set ℕ, DensityZero E ∧
  ∀ J, Critical ρ J → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, Nat.log 2 ⌊1 / a n⌋₊ ∉ E) →
    ∀ μ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ J (μ n)) →
      ∀ h : C(S4, ℝ), Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * sphT (μ n) (a n) h φ) ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(sphCov h h) / 2)))

/-- **The free field with `M² = 2H²`.** -/
def ConformalField : Prop :=
  -- the integrals in `sphCov` exist, and the normalisation is not zero
  Integrable (fun z : S4 × S4 => green z.1 z.2) (area.prod area) ∧ sphCov 1 1 = 1 ∧
  -- `sphCov` is a covariance
  (∀ f g, sphCov f g = sphCov g f) ∧ (∀ f, 0 ≤ sphCov f f) ∧
  -- all rotations and reflections
  (∀ R f g, sphCov (turn R f) (turn R g) = sphCov f g) ∧
  -- `green` inverts `-Δ + 2` on functions of class `C²`: `G(-Δ + 2)F = F`
  (∀ F : R5 → ℝ, ContDiff ℝ 2 F → ∀ q : S4, Integrable (fun p => green p q * (-sphLap F p + 2 * F p)) area ∧ ∫ p, green p q * (-sphLap F p + 2 * F p) ∂area = F q)

end FlatTriviality
