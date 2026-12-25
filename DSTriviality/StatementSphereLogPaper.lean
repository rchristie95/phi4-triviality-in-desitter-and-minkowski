module

public import DSTriviality.StatementSpherePaper
public import DSTriviality.StatementSphereLogInf

/-!
# Light fields with one logarithm: Theorem `thm:lightlog` with the lowest mode in the average

As `StatementSphereLogInf.lean`, but with `Y = λ^{1/4} V⁻¹∫uχ`, where `u` is a lowest mode of the critical model on the infinite lattice `ℤ⁴`, as in `StatementSpherePaper.lean`.  There the couplings satisfy `λ log^{3/2}(1/a) → 0`; here `λ log(1/a) → 0` is enough.

`LightLogPaper` says, for critical `φ⁴` models with `a_n → 0` and `(l_n/J_n²) log(1/a_n) → 0`:
* the lowest modes `u_n` tend to one in `L²` of the sphere;
* (a) for each real `κ` there are bare masses `M²_n` for which `⟨Y²⟩` on the infinite lattice is, for all large `n`, exactly the second moment of the density `∝ exp(-V (y⁴/4 + κ y²/2))`, and for these masses `Y` converges in law to this density.  By `FlatTriviality.light_mean` every number `ς > 0` is the second moment for some `κ`;
* (b) there are numbers `m_n`, the same for all `κ`, such that for the masses `m_n + κ√λ` the law of `Y` converges to the same density.

The laws are given by characteristic functions.  They hold uniformly in all finite regions that contain a cube, and for the limits of the finite regions, which exist.

**What is not said.**
* The coupling tends to zero.  Nothing at a fixed coupling.
* It is not said that `M²_n → 0`, and the eigenvalue of `u_n` is not said to tend to `1/2`.
* Nothing about the other modes.
* It is not claimed that the infinite lattice has only one lowest mode.
* No rate, and `m_n` is not computed.  Ising spins are not covered.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- `⟨cos(sY)⟩` in the region `Λ`, for `Y` with the mode `u`. -/
noncomputable def cosY (l b J a m : ℝ) (u : Site → ℝ) (s : ℝ) (Λ : Finset Site) : ℝ := gibbsK (phiSpin l b) (siteK J a m) Λ fun φ => Real.cos (s * ampY l J a Λ u φ)

/-- `⟨sin(sY)⟩` in the region `Λ`. -/
noncomputable def sinY (l b J a m : ℝ) (u : Site → ℝ) (s : ℝ) (Λ : Finset Site) : ℝ := gibbsK (phiSpin l b) (siteK J a m) Λ fun φ => Real.sin (s * ampY l J a Λ u φ)

/-- The law of `Y` for the masses `m n`: in all regions that contain the cube, and on the infinite lattice. -/
def LawY (l b J a : ℕ → ℝ) (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (m : ℕ → ℝ) (κ : ℝ) : Prop :=
  ∀ s : ℝ,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ →
      |cosY (l n) (b n) (J n) (a n) (m n) (u n) s Λ - meanL κ fun y => Real.cos (s * y)| < ε ∧ sinY (l n) (b n) (J n) (a n) (m n) (u n) s Λ = 0) ∧
    ∃ L : ℕ → ℝ, (∀ᶠ n in atTop, Tendsto (cosY (l n) (b n) (J n) (a n) (m n) (u n) s) atTop (𝓝 (L n))) ∧ Tendsto L atTop (𝓝 (meanL κ fun y => Real.cos (s * y)))

/-- **Theorem `thm:lightlog`.** -/
def LightLogPaper : Prop :=
  ∀ l b J a, SeqLog l b J a → ∃ (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ : ℕ → ℝ),
    -- the size of the cubes, and the lowest modes of the infinite lattice
    Tendsto (fun n => a n * N n) atTop atTop ∧ (∀ᶠ n in atTop, IsLowInf (l n) (b n) (J n) (a n) (u n) (τ n)) ∧
    (∀ᶠ n in atTop, Summable fun x => vS (a n) x * (u n x - 1) ^ 2) ∧ Tendsto (fun n => ∑' x, vS (a n) x * (u n x - 1) ^ 2) atTop (𝓝 0) ∧
    -- (a)
    (∀ κ : ℝ, ∃ M2 : ℕ → ℝ, (∀ᶠ n in atTop, Tendsto (sqU (l n) (b n) (J n) (a n) (M2 n) (u n)) atTop (𝓝 (meanL κ fun y => y ^ 2))) ∧ LawY l b J a N u M2 κ) ∧
    -- (b)
    ∃ m : ℕ → ℝ, ∀ κ : ℝ, LawY l b J a N u (fun n => m n + κ * √(lamL (l n) (J n))) κ

end FlatTriviality
