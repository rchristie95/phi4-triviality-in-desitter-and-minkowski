import FixedCoupling.StatementSphereLaw

/-!
# The tilted double well for the whole field on the sphere, at vanishing coupling

The setting is that of `StatementSpherePaper.lean` and `StatementSphereLaw.lean`: critical `φ⁴` models on `aℤ⁴` in stereographic coordinates, `a_n → 0`, `λ_n log^{3/2}(1 + 1/a_n) → 0` (`SeqInf`).
The field on the sphere of radius one is `χ_x = √J φ_x/(a conf(ax))` (`chiL`), the volume of a site is `vS a x`, the interaction is `(λ/4) χ⁴`, and `u_n` is a lowest mode of the critical model on the infinite lattice.
There the double well is symmetric.  Here a uniform source is added.

*The model.*  `gibbsS ρ K V S F` is the average of `F` with the weight `exp(½ ∑ K(x,y) φ_x φ_y + S(φ))`.  There are three sources, all linear in the field (`Src.val`), with a real number `h`:
* `low`: `S = h V Y`, `V = 8π²/3`, with `Y = λ^{1/4} V_Λ⁻¹ ∫uχ` the amplitude of the lowest mode;
* `plain`: the same with the plain average `λ^{1/4} V_Λ⁻¹ ∫χ`;
* `field`: `S = h λ^{1/4} ∫χ`, the integral being the sum over the sites of `Λ` with their volumes.  This is the usual uniform source.

*The first theorem*, `TiltAll`.  With the masses `M²_n = (c_n + κ)√λ_n` of `LightAll` (`c_n` depends neither on `κ` nor on `h`), and for all real `κ` and `h`: the vector `(Y, ψ(f_1), …, ψ(f_k))` under the model with the source converges in law to `limitT κ h f`.
This is the product of the law with density `∝ exp(-V (y⁴/4 + κ y²/2 - h y))` and of the centred Gaussian law with covariance `(-Δ)⁻¹`, which is the same as without a source.
It holds for each of the three sources, and with `Y` the amplitude of the lowest mode or the plain average (`Avg`); uniformly in all finite regions that contain a cube, and on the infinite lattice in the sense of `LawVec`.

*The potential of the draft.*  `pot m2 α g Φ = m² Φ²/2 - α Φ³/6 + g Φ⁴/24`.  `PotShift`: with `Φ = α/g + λ^{-1/4} y`, `λ = g/6`, it is a constant plus `y⁴/4 + κ y²/2 - h y`, where
`κ = (m² - α²/(2g))/√λ` (`kap`) and `h = (α³/(3g²) - m² α/g)/λ^{1/4}` (`hh`).  So the law with density `∝ exp(-V pot(Φ))` is the law of `α/g + λ^{-1/4} Y` for `Y` with the tilted law.
`WellIff`: `y⁴/4 + κ y²/2 - h y` has two different local minima if and only if `27 h² < -4 κ³`, and then it has exactly three critical points, minimum, maximum, minimum.
`V11Values`: for `m² = 0.7`, `α = 3.556`, `g = 6.413` one has `κ ≈ -0.2765`, `h ≈ -0.0233`, and the criterion holds.

*The second theorem*, `PotAll`.  `gibbsP` is the lattice model whose potential at each site is `pot m2 α g (α/g + χ_x)` times the volume of the site.  The other terms are the kinetic term on the sphere of radius one (`siteK` with `M² = 0`), the site term `b φ²` with the critical value of flat space (it contains the diagonal part of the lattice Laplacian and the mass counterterm of order `λ/a²`), and a second mass counterterm `½ c √λ χ²`.
If `g_n = 6 λ_n` and `m²_n`, `α_n` are such that `κ` and `h` do not depend on `n`, then the vector of the first theorem converges in law to `limitT κ h f`.  `PotFamily`: the shape of every potential occurs at every coupling, so such families exist.  `V11Law` is the result for the shape of the draft: for every sequence `a_n > 0`, `a_n → 0`, there exist critical models for which it holds; for given models that satisfy `SeqInf` use `PotAll`.

**What is not said.**
* The coupling `λ_n` tends to zero.  Nothing at a fixed coupling, in particular nothing at `g = 6.413`: only the *shape* `(κ, h)` of that potential is kept, along a family in which `m²_n - α_n²/(2g_n)` is of order `√λ_n` and `h λ_n^{1/4}` is the source.
  The limit `g → 0` at a fixed `m² > 0` is a different one and is not covered.
* The bare mass contains the counterterm `c_n √λ_n`.  It is known that `c_n √λ_n → 0`; `c_n` is not computed and it is not claimed that it is bounded.
* The variable of the lattice model is the fluctuation `χ` around the point `α/g`.  A constant shift of the field is not an exact symmetry of the kinetic term of this lattice, because the lattice field is `χ` times the conformal factor; the model with the kinetic term
  of the unshifted field is not covered.
  The flat site term `b φ²` and the counterterm `½ c_n √λ_n χ²` are also centred at `α/g`.  In terms of `Φ` the model therefore has a linear counterterm fixed by this choice, and a model whose mass counterterms are centred at `Φ = 0` is not covered.
* The metric is that of the sphere (Euclidean de Sitter space, equilibrium).  Nothing about real time, tunnelling rates, or the continuation to de Sitter space.
* As in `LawVec`: on the infinite lattice only limits of laws of finitely many observables, no rate, bounded continuous functions `G`, and "for all large `n`" may depend on the test functions, on `G`, `h`, `ε`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace FlatTriviality

/-! ### The model with a source -/

/-- Gibbs average on `V` with the weight `exp(½ ∑ K(x,y) φ_x φ_y + S(φ))`; the spins outside `V` are zero.  For `S = 0` this is `gibbsK`. -/
noncomputable def gibbsS (ρ : Measure ℝ) (K : Site → Site → ℝ) (V : Finset Site) (S F : (Site → ℝ) → ℝ) : ℝ :=
  (∫ φ : V → ℝ, F (fun x => if h : x ∈ V then φ ⟨x, h⟩ else 0) * Real.exp ((1 / 2) * (∑ x : V, ∑ y : V, K x y * φ x * φ y) + S fun x => if h : x ∈ V then φ ⟨x, h⟩ else 0) ∂Measure.pi fun _ => ρ) /
    ∫ φ : V → ℝ, Real.exp ((1 / 2) * (∑ x : V, ∑ y : V, K x y * φ x * φ y) + S fun x => if h : x ∈ V then φ ⟨x, h⟩ else 0) ∂Measure.pi fun _ => ρ

/-- The two averages: with the lowest mode, and the plain one. -/
inductive Avg | low | plain

noncomputable def Avg.val : Avg → (l J a : ℝ) → Finset Site → (u φ : Site → ℝ) → ℝ
  | .low, l, J, a, Λ, u, φ => ampY l J a Λ u φ
  | .plain, l, J, a, Λ, _, φ => avgL l J a Λ φ

/-- The three sources. -/
inductive Src | low | plain | field

noncomputable def Src.val : Src → (h l J a : ℝ) → Finset Site → (u φ : Site → ℝ) → ℝ
  | .low, h, l, J, a, Λ, u, φ => h * (8 * Real.pi ^ 2 / 3) * ampY l J a Λ u φ
  | .plain, h, l, J, a, Λ, _, φ => h * (8 * Real.pi ^ 2 / 3) * avgL l J a Λ φ
  | .field, h, l, J, a, Λ, _, φ => h * √√(lamL l J) * ∑ x ∈ Λ, vS a x * chiL J a φ x

/-- The vector `(Y, ψ(f_1), …, ψ(f_k))`, with one of the two averages for `Y`. -/
noncomputable def vecT (A : Avg) (l J a : ℝ) (Λ : Finset Site) (u : Site → ℝ) {k : ℕ} (f : Fin k → R5 → ℝ) (φ : Site → ℝ) : ℝ × EuclideanSpace ℝ (Fin k) :=
  (A.val l J a Λ u φ, WithLp.toLp 2 fun i => psiL J a Λ u (fun p => f i p) φ)

/-- `⟨G(Y, ψ(f_1), …, ψ(f_k))⟩` in the region `Λ`, for the model with a source. -/
noncomputable def meanT (A : Avg) (S : Src) (h l b J a m : ℝ) (u : Site → ℝ) {k : ℕ} (f : Fin k → R5 → ℝ) (G : ℝ × EuclideanSpace ℝ (Fin k) → ℝ) (Λ : Finset Site) : ℝ :=
  gibbsS (phiSpin l b) (siteK J a m) Λ (S.val h l J a Λ u) fun φ => G (vecT A l J a Λ u f φ)

/-! ### The limit -/

/-- `y⁴/4 + κ y²/2 - h y`. -/
noncomputable def well (κ h y : ℝ) : ℝ := y ^ 4 / 4 + κ * y ^ 2 / 2 - h * y

/-- The tilted law: the density `exp(-V (y⁴/4 + κ y²/2 - h y))`, `V = 8π²/3`, normalised. -/
noncomputable def tiltP (κ h : ℝ) : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (Real.exp (-(8 * Real.pi ^ 2 / 3 * well κ h y)) / ∫ y, Real.exp (-(8 * Real.pi ^ 2 / 3 * well κ h y)))

/-- The limit law: the tilted law for `Y`, and the centred Gaussian vector of `limitP` with covariance `(-Δ)⁻¹`, independent. -/
noncomputable def limitT (κ h : ℝ) {k : ℕ} (f : Fin k → R5 → ℝ) : Measure (ℝ × EuclideanSpace ℝ (Fin k)) := (tiltP κ h).prod (multivariateGaussian 0 (covL f))

/-- Convergence in law of a family of averages `E n G Λ`, uniformly in all regions that contain the cube, and on the infinite lattice. -/
def LawTo {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (N : ℕ → ℕ) (E : ℕ → (X → ℝ) → Finset Site → ℝ) (P : Measure X) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ G : BoundedContinuousFunction X ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |E n G Λ - ∫ x, G x ∂P| < ε) ∧
  ∃ ν : ℕ → ProbabilityMeasure X, (∀ᶠ n in atTop, ∀ G : BoundedContinuousFunction X ℝ, Tendsto (E n G) atTop (𝓝 (∫ x, G x ∂(ν n : Measure X)))) ∧
    ∀ G : BoundedContinuousFunction X ℝ, Tendsto (fun n => ∫ x, G x ∂(ν n : Measure X)) atTop (𝓝 (∫ x, G x ∂P))

/-- The law of the vector for the masses `m n` and the source `h`, for both averages and all three sources. -/
def TiltVec (l b J a : ℕ → ℝ) (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (m : ℕ → ℝ) (κ h : ℝ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → R5 → ℝ), (∀ i, ContDiff ℝ 3 (f i)) → ∀ (A : Avg) (S : Src),
    LawTo N (fun n G Λ => meanT A S h (l n) (b n) (J n) (a n) (m n) (u n) f G Λ) (limitT κ h f)

/-- What is said about the cubes and the lowest modes, as in `LightAll`. -/
structure LowFacts (l b J a : ℕ → ℝ) (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ : ℕ → ℝ) : Prop where
  size : Tendsto (fun n => a n * N n) atTop atTop
  low : ∀ᶠ n in atTop, IsLowInf (l n) (b n) (J n) (a n) (u n) (τ n)
  eig : Tendsto τ atTop (𝓝 (1 / 2))
  sum : ∀ᶠ n in atTop, Summable fun x => vS (a n) x * (u n x - 1) ^ 2
  one : Tendsto (fun n => ∑' x, vS (a n) x * (u n x - 1) ^ 2) atTop (𝓝 0)
  unif : ∀ r ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |a n * x i| ≤ r) → |u n x - 1| ≤ ε

/-- **The tilted double well for the whole field.** -/
def TiltAll : Prop :=
  ∀ l b J a, SeqInf l b J a → ∃ (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ : ℕ → ℝ), LowFacts l b J a N u τ ∧
    -- the masses for which `⟨Y²⟩` without a source is exactly that of the quartic law
    (∀ κ : ℝ, ∃ M2 : ℕ → ℝ, Tendsto M2 atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, Tendsto (sqU (l n) (b n) (J n) (a n) (M2 n) (u n)) atTop (𝓝 (meanL κ fun y => y ^ 2))) ∧ ∀ h : ℝ, TiltVec l b J a N u M2 κ h) ∧
    -- the masses `(c_n + κ)√λ_n`
    ∃ c : ℕ → ℝ, Tendsto (fun n => c n * √(lamL (l n) (J n))) atTop (𝓝 0) ∧
      ∀ κ h : ℝ, TiltVec l b J a N u (fun n => (c n + κ) * √(lamL (l n) (J n))) κ h

/-! ### The potential -/

/-- `m² Φ²/2 - α Φ³/6 + g Φ⁴/24`. -/
noncomputable def pot (m2 α g Φ : ℝ) : ℝ := m2 * Φ ^ 2 / 2 - α * Φ ^ 3 / 6 + g * Φ ^ 4 / 24

/-- `κ = (m² - α²/(2g))/√(g/6)`. -/
noncomputable def kap (m2 α g : ℝ) : ℝ := (m2 - α ^ 2 / (2 * g)) / √(g / 6)

/-- `h = (α³/(3g²) - m² α/g)/(g/6)^{1/4}`. -/
noncomputable def hh (m2 α g : ℝ) : ℝ := (α ^ 3 / (3 * g ^ 2) - m2 * α / g) / √√(g / 6)

/-- **The shift removes the cubic term.** -/
def PotShift : Prop := ∀ m2 α g : ℝ, 0 < g →
  -- the potential in the shifted field: quartic with `λ = g/6`, mass `m² - α²/(2g)`, and a linear term
  (∀ x, pot m2 α g (α / g + x) = pot m2 α g (α / g) + (g / 6) * x ^ 4 / 4 + (m2 - α ^ 2 / (2 * g)) * x ^ 2 / 2 - (α ^ 3 / (3 * g ^ 2) - m2 * α / g) * x) ∧
  -- in the scaled variable
  (∀ y, pot m2 α g (α / g + y / √√(g / 6)) = pot m2 α g (α / g) + well (kap m2 α g) (hh m2 α g) y) ∧
  -- the law with density `∝ exp(-V pot)`
  (tiltP (kap m2 α g) (hh m2 α g)).map (fun y => α / g + y / √√(g / 6)) =
    volume.withDensity fun Φ => ENNReal.ofReal (Real.exp (-(8 * Real.pi ^ 2 / 3 * pot m2 α g Φ)) / ∫ Φ, Real.exp (-(8 * Real.pi ^ 2 / 3 * pot m2 α g Φ)))

/-- **When it is a double well.** -/
def WellIff : Prop := ∀ κ h : ℝ,
  (27 * h ^ 2 < -4 * κ ^ 3 ↔ ∃ y y' : ℝ, y ≠ y' ∧ IsLocalMin (well κ h) y ∧ IsLocalMin (well κ h) y') ∧
  (27 * h ^ 2 < -4 * κ ^ 3 → ∃ y₁ y₂ y₃ : ℝ, y₁ < y₂ ∧ y₂ < y₃ ∧ IsLocalMin (well κ h) y₁ ∧ IsLocalMax (well κ h) y₂ ∧ IsLocalMin (well κ h) y₃ ∧
    ∀ y, deriv (well κ h) y = 0 ↔ y = y₁ ∨ y = y₂ ∨ y = y₃)

/-- The criterion in terms of `m²`, `α`, `g`. -/
def PotCrit : Prop := ∀ m2 α g : ℝ, 0 < g →
  (27 * hh m2 α g ^ 2 < -4 * kap m2 α g ^ 3 ↔ 27 * (g / 6) * (α ^ 3 / (3 * g ^ 2) - m2 * α / g) ^ 2 < -4 * (m2 - α ^ 2 / (2 * g)) ^ 3)

/-- The numbers of the draft: `m² = 0.7`, `α = 3.556`, `g = 6.413`. -/
def V11Values : Prop :=
  |kap 0.7 3.556 6.413 + 0.2765| < 0.0001 ∧ |hh 0.7 3.556 6.413 + 0.0233| < 0.0001 ∧ 27 * hh 0.7 3.556 6.413 ^ 2 < -4 * kap 0.7 3.556 6.413 ^ 3

/-- The model with the potential `pot m2 α g (α/g + χ_x)`: Lebesgue measure for the `φ_x`; the kinetic term on the sphere with the mass counterterm `½ c χ²` (`siteK J a c`); the site term `b φ²` of the critical model of flat space; and the potential times the volume of the site.  There is no other quartic term. -/
noncomputable def expP (b J a c m2 α g : ℝ) (V : Finset Site) (φ : V → ℝ) : ℝ :=
  (1 / 2) * (∑ x : V, ∑ y : V, siteK J a c x y * φ x * φ y) - ∑ x : V, b * φ x ^ 2 - ∑ x : V, vS a x * pot m2 α g (α / g + √J * φ x / (a * cf a x))

noncomputable def gibbsP (b J a c m2 α g : ℝ) (V : Finset Site) (F : (Site → ℝ) → ℝ) : ℝ :=
  (∫ φ : V → ℝ, F (fun x => if h : x ∈ V then φ ⟨x, h⟩ else 0) * Real.exp (expP b J a c m2 α g V φ)) / ∫ φ : V → ℝ, Real.exp (expP b J a c m2 α g V φ)

/-- **The potential with a cubic term, on the lattice.**  `c_n` does not depend on the potential. -/
def PotAll : Prop :=
  ∀ l b J a, SeqInf l b J a → ∃ (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ : ℕ → ℝ), LowFacts l b J a N u τ ∧
    ∃ c : ℕ → ℝ, Tendsto (fun n => c n * √(lamL (l n) (J n))) atTop (𝓝 0) ∧
      ∀ (κ h : ℝ) (m2 α g : ℕ → ℝ), (∀ n, g n = 6 * lamL (l n) (J n)) → (∀ n, kap (m2 n) (α n) (g n) = κ) → (∀ n, hh (m2 n) (α n) (g n) = h) →
        ∀ (k : ℕ) (f : Fin k → R5 → ℝ), (∀ i, ContDiff ℝ 3 (f i)) → ∀ A : Avg,
          LawTo N (fun n G Λ => gibbsP (b n) (J n) (a n) (c n * √(lamL (l n) (J n))) (m2 n) (α n) (g n) Λ fun φ => G (vecT A (l n) (J n) (a n) Λ (u n) f φ)) (limitT κ h f)

/-- Such families exist: the shape of any potential, for instance that of the draft, occurs at every coupling `g' > 0`, with `α` proportional to `g'^{3/4}` and `m²` proportional to `g'^{1/2}`. -/
def PotFamily : Prop := ∀ m2 α g : ℝ, 0 < g → ∀ g' : ℝ, 0 < g' →
  kap (√(g' / g) * m2) (√(g' / g) * √√(g' / g) * α) g' = kap m2 α g ∧ hh (√(g' / g) * m2) (√(g' / g) * √√(g' / g) * α) g' = hh m2 α g

/-- The two last statements together, for the numbers of the draft: for all spacings `a_n → 0` there are critical models with `λ_n → 0`, and potentials with `g_n = 6 λ_n` and the shape of `m² = 0.7`, `α = 3.556`, `g = 6.413`, for which the law of the vector converges
to the tilted law with `κ ≈ -0.2765`, `h ≈ -0.0233` times the Gaussian law.  With `r_n = g_n/6.413 → 0` the potentials have `m²_n = 0.7 r_n^{1/2}` and `α_n = 3.556 r_n^{3/4}`. -/
def V11Law : Prop :=
  ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∃ (l b J : ℕ → ℝ) (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ c g r : ℕ → ℝ), SeqInf l b J a ∧ LowFacts l b J a N u τ ∧
    Tendsto (fun n => c n * √(lamL (l n) (J n))) atTop (𝓝 0) ∧ (∀ n, g n = 6 * lamL (l n) (J n)) ∧ Tendsto g atTop (𝓝 0) ∧ (∀ n, r n = g n / 6.413) ∧
    ∀ (k : ℕ) (f : Fin k → R5 → ℝ), (∀ i, ContDiff ℝ 3 (f i)) → ∀ A : Avg,
      LawTo N (fun n G Λ => gibbsP (b n) (J n) (a n) (c n * √(lamL (l n) (J n))) (√(r n) * 0.7) (√(r n) * √√(r n) * 3.556) (g n) Λ fun φ => G (vecT A (l n) (J n) (a n) Λ (u n) f φ))
        (limitT (kap 0.7 3.556 6.413) (hh 0.7 3.556 6.413) f)

end FlatTriviality
