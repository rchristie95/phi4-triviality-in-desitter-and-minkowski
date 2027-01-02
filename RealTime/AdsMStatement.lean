import RealTime.SoftMassStatement
import RealTime.WallStatement
/-!
# The mass law on anti-de Sitter space at a small fixed bare coupling: the statements

Model and conventions as in `RealTime/WallStatement.lean` and `RealTime/SoftMassStatement.lean`: the critical lattice `φ⁴` model with a small **fixed** bare coupling `g` (the quartic term is `(g/4) φ⁴`), nearest neighbour coupling `1`, on the
half-space `x₃ > 0` of `ℤ⁴`, with no spins at `x₃ ≤ 0`.  With the spacing `a → 0` this is Euclidean anti-de Sitter space (radius one, Poincaré coordinates, `z = a x₃`).  The bare mass is in the site term of `phiK`: `phiK 1 (-2 + m)` has the
additional term `½ m ∑_x φ_x²/x₃²`, `m ≥ 0`.

`AdsMassLaw`, **proved without hypotheses** in `RealTime/AdsMMain.lean`: the bare mass has to grow like `log(1/a)^{1/3}`, exactly as on the sphere (`MassConst`) and with the same constant `A(g)`.  If `m_n / ((A/2) log(1/a_n)^{1/3}) → M² + 2`, the
limit is the free field of mass `M²` with the boundary dimension `Δ = 3/2 + √(9/4 + M²)`.  Every `M² ≥ -2` is reached, so every `Δ ≥ 2`.

**What is not said.**  Nothing about `m_n < 0`, that is about masses `-9/4 ≤ M² < -2` at a fixed coupling, and nothing about the other choice `Δ = 3/2 - √(9/4 + M²)` or other boundary conditions.  (For `m_n < 0` of the order `log(1/a)^{1/3}` the naive
statement is not expected to be true: a bare mass that is constant in space has an effective size `(log(1/a)/log(x₃))^{1/3}` near the wall, where `x₃` is in lattice units, which is beyond the Breitenlohner-Freedman bound.  This is a heuristic remark,
and nothing is proved about it.)  For `large` only the two-point functions are stated to vanish, and nothing is said about the field divided by its standard deviation.  Convergence of the real-time correlation functions of the lattice models
(`LatWStatement.lean`) is proved in this library along every sequence only for `M² = -2`.  No rates of convergence.  Only the site form of the mass, not the bond form `isingK`.  The real-time theory is given in Poincaré time with translations and dilatations; the continuation to the whole of anti-de Sitter space
with all isometries is in this library only for `Δ = 1, 2` and not for general `Δ`.  All limits are free fields: this is triviality.
-/
open MeasureTheory Filter Topology
namespace RealTime.AdsM
open FlatTriviality RealTime.AdsT RealTime.Soft

/-- The boundary dimension `Δ = 3/2 + √(9/4 + M²)`, the larger root of `Δ(Δ - 3) = M²`. -/
noncomputable def Del (M2 : ℝ) : ℝ := 3 / 2 + √(9 / 4 + M2)

/-- The Green function of `-Δ_{AdS} + M²` with this boundary dimension, as a function of `cosh d`; see `GreenOK`. -/
noncomputable def greenM (M2 : ℝ) : ℝ → ℝ := Light.greenA (Del M2 - 1)

/-- `greenM M²` is the only Green function (`IsGreen`) of boundary dimension `Δ = Del M²`, where `Δ(Δ - 3) = M²`, `Δ ≥ 2`; for `M² = -2` it is the elementary `green2`; and every `Δ ≥ 2` occurs. -/
def GreenOK : Prop := (∀ M2 : ℝ, -2 ≤ M2 → Del M2 * (Del M2 - 3) = M2 ∧ 2 ≤ Del M2 ∧ IsGreen (Del M2) (greenM M2) ∧ ∀ g, IsGreen (Del M2) g → ∀ d, 0 < d → g (Real.cosh d) = greenM M2 (Real.cosh d)) ∧
  (∀ d, 0 < d → greenM (-2) (Real.cosh d) = green2 (Real.cosh d)) ∧ ∀ Δ : ℝ, 2 ≤ Δ → -2 ≤ Δ * (Δ - 3) ∧ Del (Δ * (Δ - 3)) = Δ

/-- The fields `χ_n(f) = ∑ a⁴ z⁻⁴ f(y) z χ(y)`, `χ = φ/a`, of the half-space states `σ_n` at the spacings `a_n` converge to the Gaussian field with covariance `r ∬ f h G(cosh d)` (`covA`, with the volume `d⁴y/z⁴`): the two-point functions, and the
characteristic functions of all vectors `(χ_n(f_1), …, χ_n(f_k))`.  The same as `Wall.TwoLim` with any propagator. -/
def FreeLim (a : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (r : ℝ) (G : ℝ → ℝ) : Prop :=
  (∀ f h, Inside f → Inside h → Tendsto (fun n => ∫ φ, Gap.chiH 1 (a n) f φ * Gap.chiH 1 (a n) h φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * Gap.covA G f h))) ∧
  ∀ (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ), (∀ i, Inside (f i)) → ∀ c : Fin k → ℝ,
    Tendsto (fun n => ∫ φ, Complex.exp ((∑ i, c i * Gap.chiH 1 (a n) (f i) φ : ℝ) * Complex.I) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(r * ∑ i, ∑ j, c i * c j * Gap.covA G (f i) (f j)) / 2) : ℂ))

/-- **The mass law for one model**, with the field strength `r` and the scale `Z(a)` of the mass.  For all spacings `a_n → 0`, all `m_n ≥ 0`, and all infinite-volume states `σ_n` of the half-space models with the bare masses `-2 + m_n`:

* `free`: if `m_n / Z(a_n) → M² + 2`, then the fields converge to the free field of mass `M²` with boundary dimension `Δ = 3/2 + √(9/4 + M²)`;
* `bounded`: if the `m_n` are bounded, the limit is the one for `M² = -2`, `Δ = 2`;
* `large`: if `m_n / Z(a_n) → ∞`, the two-point functions tend to zero;
* `converse`: if the two-point functions converge for all test functions, to anything, then either `m_n / Z(a_n)` converges to some `M² + 2 ≥ 0`, and the limit is the one of `free`, or `m_n / Z(a_n) → ∞`, and the limit is zero. -/
structure MassLawAdS (g b r : ℝ) (Z : ℝ → ℝ) : Prop where
  free : ∀ (a m : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ m n) → (∀ n, AdsState (phiSpin (g / 4) b) (phiK 1 (-2 + m n)) (σ n)) →
    ∀ M2 : ℝ, -2 ≤ M2 → Tendsto (fun n => m n / Z (a n)) atTop (𝓝 (M2 + 2)) → FreeLim a σ r (greenM M2)
  bounded : ∀ (a m : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ m n) → (∀ n, AdsState (phiSpin (g / 4) b) (phiK 1 (-2 + m n)) (σ n)) →
    ∀ B : ℝ, (∀ n, m n ≤ B) → FreeLim a σ r green2
  large : ∀ (a m : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ m n) → (∀ n, AdsState (phiSpin (g / 4) b) (phiK 1 (-2 + m n)) (σ n)) →
    Tendsto (fun n => m n / Z (a n)) atTop atTop → ∀ f h, Inside f → Inside h → Tendsto (fun n => ∫ φ, Gap.chiH 1 (a n) f φ * Gap.chiH 1 (a n) h φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 0)
  converse : ∀ (a m : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ m n) → (∀ n, AdsState (phiSpin (g / 4) b) (phiK 1 (-2 + m n)) (σ n)) →
    ∀ T : ((Fin 4 → ℝ) → ℝ) → ((Fin 4 → ℝ) → ℝ) → ℝ, (∀ f h, Inside f → Inside h → Tendsto (fun n => ∫ φ, Gap.chiH 1 (a n) f φ * Gap.chiH 1 (a n) h φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (T f h))) →
      (Tendsto (fun n => m n / Z (a n)) atTop atTop ∧ ∀ f h, Inside f → Inside h → T f h = 0) ∨
      ∃ M2 : ℝ, -2 ≤ M2 ∧ Tendsto (fun n => m n / Z (a n)) atTop (𝓝 (M2 + 2)) ∧ ∀ f h, Inside f → Inside h → T f h = r * Gap.covA (greenM M2) f h

/-- **The theories in real time.**  For every `M² ≥ -2` the covariance of the limit has a quantum theory in real Poincaré time, with the vacuum as the only state of energy zero, and unitary dilatations (`AdsT.ScaleField`).  In the normalisation of the library
at the scales `L_n` (`AdsT.FieldLim`, in units of the block spin of the model on `ℤ⁴`), the models with `m_n / Z(1/L_n) → M² + 2` converge to the field with this covariance. -/
def MassTime (g b : ℝ) (Z : ℝ → ℝ) : Prop := ∀ M2 : ℝ, -2 ≤ M2 → ScaleField 0 (fun f h => covH (greenM M2) f.1 h.1) ∧
  ∀ (m : ℕ → ℝ) L μ σ, (∀ n, 0 ≤ m n) → Seq (phiSpin (g / 4) b) phiK (fun _ => 1) (fun n => -2 + m n) L μ σ → Tendsto (fun n => m n / Z (1 / L n)) atTop (𝓝 (M2 + 2)) → FieldLim L μ σ fun f h => covH (greenM M2) f.1 h.1

/-- **The mass law on anti-de Sitter space at a small fixed bare coupling**, with the explicit mass renormalisation `(A/2) log(1/a)^{1/3}`.  For every small `g > 0` and the critical `b` there are the field strength `r = 1 + O(g)` and the constant
`A = 2 (9g/(8π²))^{1/3} (1 + O(g(1 + |log g|)))` such that `MassLawAdS` and `MassTime` hold.  They are the constants of the sphere: the mass law `Heavy.AllMassAt` on `S⁴` holds with the same `r` and `A`.  States exist for all `m ≥ 0`, so that there are
sequences for every `M² ≥ -2` (`m_n = (M² + 2) (A/2) log(1/a_n)^{1/3}`, the last clause). -/
def AdsMassLaw : Prop := GreenOK ∧ ∃ g₀ C : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g < g₀ → (∃! b, Critical (phiSpin (g / 4) b) 1) ∧ ∀ b, Critical (phiSpin (g / 4) b) 1 →
  ∃ r A : ℝ, 0 < r ∧ |r - 1| ≤ C * g ∧ 0 < A ∧ |A / (2 * (9 * g / (8 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)) - 1| ≤ C * (g * (1 + |Real.log g|)) ∧ FlatLimit g b r ∧ Heavy.AllMassAt g b r (logScale A) ∧
    MassLawAdS g b r (logScale (A / 2)) ∧ MassTime g b (logScale (A / 2)) ∧
    (∀ m : ℝ, 0 ≤ m → ∃ σ, AdsState (phiSpin (g / 4) b) (phiK 1 (-2 + m)) σ) ∧
    ∀ M2 : ℝ, -2 ≤ M2 → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∃ (m : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 ≤ m n) ∧ (∀ᶠ n in atTop, m n = (M2 + 2) * logScale (A / 2) (a n)) ∧
      (∀ n, AdsState (phiSpin (g / 4) b) (phiK 1 (-2 + m n)) (σ n)) ∧ FreeLim a σ r (greenM M2)

end RealTime.AdsM
