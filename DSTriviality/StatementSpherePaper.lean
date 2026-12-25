module

public import DSTriviality.StatementSphereFull

/-!
# Light fields on the sphere: Theorem `thm:light` as it is stated in the paper

`u` is a lowest mode of the critical model on the infinite lattice `ℤ⁴`, `Φ̃ = V⁻¹∫uχ` its amplitude, and `Y = λ^{1/4} Φ̃` (in the other files `Y` is the plain average).  `ψ(f) = ∫ f (χ - Φ̃ u)`.

`LightPaper` says, for critical `φ⁴` models with `a_n → 0` and `(l_n/J_n²) log^{3/2}(1/a_n) → 0`:
* (a) for each real `κ` there are bare masses `M²_n → 0` for which `⟨Y²⟩` on the infinite lattice is, for all large `n`, exactly the second moment of the density `∝ exp(-V (y⁴/4 + κ y²/2))`.  By `FlatTriviality.light_mean` every number `ς > 0` is the second moment for some `κ`;
* (b) `u_n → 1` in `L²` and uniformly on compact subsets of the chart, and for the masses in (a) the joint law of `Y` and `ψ(f)`, `f = -ΔF + c`, converges: `Y` to the quartic law, `ψ(f)` to a Gaussian with the variance `∫ F(-ΔF)`, and the two are independent in the limit;
* (c) there are numbers `c_n`, the same for all `κ`, with `c_n √λ → 0`, such that the laws in (b) hold for the masses `(c_n + κ)√λ`.

The laws are given by characteristic functions, `s` and `f` arbitrary.  They hold uniformly in all finite regions that contain a cube, and for the limits of the finite regions, which exist.

**What is not said.**
* The coupling tends to zero.  Nothing at a fixed coupling.
* It is not claimed that the infinite lattice has only one lowest mode.
* No rate, and `c_n` is not computed.  Ising spins are not covered.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- `Y = λ^{1/4} V⁻¹∫uχ`, with the lowest mode `u`. -/
noncomputable def ampY (l J a : ℝ) (Λ : Finset Site) (u φ : Site → ℝ) : ℝ := √√(lamL l J) * ampL J a Λ u φ

/-- `⟨Y²⟩` in the region `Λ`. -/
noncomputable def sqU (l b J a m : ℝ) (u : Site → ℝ) (Λ : Finset Site) : ℝ := gibbsK (phiSpin l b) (siteK J a m) Λ fun φ => ampY l J a Λ u φ ^ 2

/-- `⟨cos(sY + ψ(f))⟩` in the region `Λ`. -/
noncomputable def cosU (l b J a m : ℝ) (u : Site → ℝ) (s : ℝ) (f : S4 → ℝ) (Λ : Finset Site) : ℝ := gibbsK (phiSpin l b) (siteK J a m) Λ fun φ => Real.cos (s * ampY l J a Λ u φ + psiL J a Λ u f φ)

/-- `⟨sin(sY + ψ(f))⟩` in the region `Λ`. -/
noncomputable def sinU (l b J a m : ℝ) (u : Site → ℝ) (s : ℝ) (f : S4 → ℝ) (Λ : Finset Site) : ℝ := gibbsK (phiSpin l b) (siteK J a m) Λ fun φ => Real.sin (s * ampY l J a Λ u φ + psiL J a Λ u f φ)

/-- The joint law of `Y` and the other modes, for the masses `m n`: in all regions that contain the cube, and on the infinite lattice. -/
def LawU (l b J a : ℕ → ℝ) (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (m : ℕ → ℝ) (κ : ℝ) : Prop :=
  ∀ F : R5 → ℝ, ContDiff ℝ 3 F → ∀ c s : ℝ,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ →
      |cosU (l n) (b n) (J n) (a n) (m n) (u n) s (fun p => -sphLap F p + c) Λ - Real.exp (-(∫ p : S4, F p * -sphLap F p ∂area) / 2) * meanL κ fun y => Real.cos (s * y)| < ε ∧
      sinU (l n) (b n) (J n) (a n) (m n) (u n) s (fun p => -sphLap F p + c) Λ = 0) ∧
    ∃ L : ℕ → ℝ, (∀ᶠ n in atTop, Tendsto (cosU (l n) (b n) (J n) (a n) (m n) (u n) s fun p => -sphLap F p + c) atTop (𝓝 (L n))) ∧
      Tendsto L atTop (𝓝 (Real.exp (-(∫ p : S4, F p * -sphLap F p ∂area) / 2) * meanL κ fun y => Real.cos (s * y)))

/-- **Theorem `thm:light`.** -/
def LightPaper : Prop :=
  ∀ l b J a, SeqInf l b J a → ∃ (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ : ℕ → ℝ),
    -- the size of the cubes, and the lowest modes of the infinite lattice
    Tendsto (fun n => a n * N n) atTop atTop ∧ (∀ᶠ n in atTop, IsLowInf (l n) (b n) (J n) (a n) (u n) (τ n)) ∧ Tendsto τ atTop (𝓝 (1 / 2)) ∧
    -- (b), the lowest mode tends to one
    (∀ᶠ n in atTop, Summable fun x => vS (a n) x * (u n x - 1) ^ 2) ∧ Tendsto (fun n => ∑' x, vS (a n) x * (u n x - 1) ^ 2) atTop (𝓝 0) ∧
    (∀ r ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |a n * x i| ≤ r) → |u n x - 1| ≤ ε) ∧
    -- (a) and (b), the masses and the laws
    (∀ κ : ℝ, ∃ M2 : ℕ → ℝ, Tendsto M2 atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, Tendsto (sqU (l n) (b n) (J n) (a n) (M2 n) (u n)) atTop (𝓝 (meanL κ fun y => y ^ 2))) ∧ LawU l b J a N u M2 κ) ∧
    -- (c)
    ∃ c : ℕ → ℝ, Tendsto (fun n => c n * √(lamL (l n) (J n))) atTop (𝓝 0) ∧ ∀ κ : ℝ, LawU l b J a N u (fun n => (c n + κ) * √(lamL (l n) (J n))) κ

end FlatTriviality
