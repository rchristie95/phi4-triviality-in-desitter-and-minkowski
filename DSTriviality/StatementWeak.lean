module

public import DSTriviality.StatementAdS3

/-!
# Anti-de Sitter space with a coupling that vanishes faster than the lattice spacing

This file states the Theorem of `ads_weak_window.md` with the two facts about the free lattice model that it uses.

The sites are those of the box `|x_i| ≤ N`, `1 ≤ x₃ ≤ N`, with no field outside.  Let `α > -1/2` and `h(z) = z^α` for `z ≥ 1`, `h(0) = 0`.  The free model has the action `½ ∑ K(x,y) φ_x φ_y` with
`-1` for neighbours and `6 + (h(z+1) + h(z-1))/h(z)` on the diagonal, `z = x₃` (`formK`).  Compared with the critical value `8` the site term has the extra part `α(α-1)/z² + O(z⁻⁴)`, which is the mass term
of anti-de Sitter space with `M² = Δ(Δ - 3)`, `Δ = α + 1`, and a special value in the first layer `z = 1`.  The interacting model has in addition `∑ (l φ_x⁴ - 6 l C(x,x) φ_x²)` with `C = K⁻¹` in the box:
a bare coupling `l > 0` and the first-order mass counterterm, which depends on the site (`weakW`).

* `GreenBound α` and `GreenLimit α` are statements about the inverse matrix `C` only, that is about a random walk.  They are Lemma 1 and Lemma 2 of the note.
* `WeakFree α`: **if the spacing `a` goes to zero, `a N → ∞` and `l N → 0`, the field `Φ = z φ/a` converges in law to the free field with `M² = Δ(Δ - 3)` and this `Δ`.**

`BridgeWeak.lean` proves that `GreenBound α` and `GreenLimit α` imply `WeakFree α`, for every `α > -1/2`.  All bare masses with `M² ≥ -9/4` occur: with the larger root `Δ ≥ 3/2` for `α ≥ 1/2`, and with the
smaller root `1/2 < Δ < 3/2` for `-1/2 < α < 1/2`.

**What is not said.**  Since `l N → 0` and `a N → ∞`, the coupling vanishes faster than the spacing.  The model is then close to a free one.  Nothing is said about a fixed coupling, or one that vanishes like
`1/log(1/a)`, about Ising spins, about correlations at the boundary, or about real time.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace FlatTriviality

/-- `z^α` for `z ≥ 1`, and `0` at the wall. -/
noncomputable def hgt (α : ℝ) (z : ℤ) : ℝ := if 1 ≤ z then (z : ℝ) ^ α else 0

/-- The site term of the free model. -/
noncomputable def siteW (α : ℝ) (x : Site) : ℝ := 6 + (hgt α (x 3 + 1) + hgt α (x 3 - 1)) / hgt α (x 3)

open Classical in
/-- The quadratic form of the free model in the box; the spins outside are zero. -/
noncomputable def formK (α : ℝ) (N : ℕ) : Matrix (half N) (half N) ℝ := fun x y => if x = y then siteW α x else if nbr x y then -1 else 0

/-- The covariance of the free model in the box. -/
noncomputable def greenC (α : ℝ) (N : ℕ) : Matrix (half N) (half N) ℝ := (formK α N)⁻¹

/-- The weight of the interacting model. -/
noncomputable def weakW (α : ℝ) (N : ℕ) (l : ℝ) (φ : half N → ℝ) : ℝ :=
  Real.exp (-(1 / 2 * ∑ x, ∑ y, formK α N x y * φ x * φ y) - ∑ x, (l * φ x ^ 4 - 6 * l * greenC α N x x * φ x ^ 2))

/-- Averages in the interacting model. -/
noncomputable def weakE (α : ℝ) (N : ℕ) (l : ℝ) (F : (half N → ℝ) → ℂ) : ℂ := (∫ φ, (weakW α N l φ : ℂ) * F φ) / ∫ φ, (weakW α N l φ : ℂ)

/-- The site `x` as a point of the half-space. -/
def pt (a : ℝ) (x : Site) : Fin 4 → ℝ := fun i => a * x i

/-- The field `Φ = z φ/a` smeared with `f` and the volume `d⁴y/z⁴` of anti-de Sitter space: `∑ a⁴ z⁻⁴ f(y) (z φ_x/a)` with `y = a x`, `z = y₃`. -/
noncomputable def adsField (a : ℝ) (N : ℕ) (f : (Fin 4 → ℝ) → ℝ) (φ : half N → ℝ) : ℝ := ∑ x : half N, a ^ 4 * (pt a x 3 ^ 4)⁻¹ * f (pt a x) * (pt a x 3 * (φ x / a))

/-- The size of the covariance: with `r = max(1, |x - y|)` in the maximum norm, `r⁻² (x₃ y₃/(max(x₃, r) max(y₃, r)))^α`. -/
noncomputable def sizeC (α : ℝ) (x y : Site) : ℝ :=
  let r : ℝ := max 1 ((Finset.univ.sup fun i => (x i - y i).natAbs : ℕ) : ℝ)
  (r ^ 2)⁻¹ * ((x 3 : ℝ) * (y 3 : ℝ) / (max (x 3 : ℝ) r * max (y 3 : ℝ) r)) ^ α

/-- **Lemma 1 of the note**, for all boxes with the same constant. -/
def GreenBound (α : ℝ) : Prop := ∃ c : ℝ, ∀ N, ∀ x y : half N, greenC α N x y ≤ c * sizeC α x y

/-- Spacings and boxes: `a → 0` and `a N → ∞`. -/
def Boxes (a : ℕ → ℝ) (N : ℕ → ℕ) : Prop := (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ Tendsto (fun n => a n * N n) atTop atTop

/-- **Lemma 2 of the note**: the covariances of the smeared free fields converge to that of the free field on anti-de Sitter space with `Δ = α + 1`. -/
def GreenLimit (α : ℝ) (g : ℝ → ℝ) : Prop := IsGreen (α + 1) g ∧ ∀ a N, Boxes a N → ∀ f h, Inside f → Inside h →
  Tendsto (fun n => ∑ x : half (N n), ∑ y : half (N n), (a n ^ 4 * (pt (a n) x 3 ^ 4)⁻¹ * f (pt (a n) x) * (pt (a n) x 3 / a n)) * (a n ^ 4 * (pt (a n) y 3 ^ 4)⁻¹ * h (pt (a n) y) * (pt (a n) y 3 / a n)) *
    greenC α (N n) x y) atTop (𝓝 (∫ z, dens g f h z))

/-- **The scaling limit is the free field** with covariance `g`, `Δ = α + 1`: convergence of the characteristic function of `(Φ(f_1), …, Φ(f_k))` at every `c`, which is convergence in law, and of the covariances. -/
def WeakFree (α : ℝ) (g : ℝ → ℝ) : Prop := IsGreen (α + 1) g ∧ ∀ a N, Boxes a N → ∀ l : ℕ → ℝ, (∀ n, 0 < l n) → Tendsto (fun n => l n * N n) atTop (𝓝 0) →
  (∀ (k : ℕ) (f : Fin k → (Fin 4 → ℝ) → ℝ), (∀ i, Inside (f i)) → ∀ c : Fin k → ℝ,
    Tendsto (fun n => weakE α (N n) (l n) fun φ => Complex.exp (Complex.I * ∑ i, c i * adsField (a n) (N n) (f i) φ)) atTop
      (𝓝 (Real.exp (-(∑ i, ∑ j, c i * c j * ∫ z, dens g (f i) (f j) z) / 2)))) ∧
  ∀ f h, Inside f → Inside h → Tendsto (fun n => weakE α (N n) (l n) fun φ => adsField (a n) (N n) f φ * adsField (a n) (N n) h φ) atTop (𝓝 (∫ z, dens g f h z : ℝ))

end FlatTriviality
