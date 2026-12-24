module

public import DSTriviality.StatementAdS3
public import DSTriviality.StatementWall
public import DSTriviality.StatementWallIsing

/-!
# Statement: when is the limit of the half-space model the free field with `Δ = 2`?

Corollary `cor:wall` of the paper, for Ising spins, and the remark after equation `wallphi`, for `φ⁴` spins.  The model on the half-space has zero field at the boundary and bare mass `M² = -2`, at the
critical coupling and along the scales of `StatementAdS3.lean`.  Its limit is the free field with `Δ = 2` **if and only if** the correction terms of the exact formulas of `StatementWall.lean` and
`StatementWallIsing.lean` are small after smearing: first the box grows to the whole lattice, then the scale `L` goes to infinity.

**What is not said: whether the terms are small.**  That is open, and so is the question whether the limit has `Δ = 2`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FlatTriviality

/-- The reflection `x₃ ↦ 1 - x₃` in the plane halfway between the layers `0` and `1`. -/
def mirr (x : Site) : Site := Function.update x 3 (1 - x 3)

/-- The sites of the box `half m` and of its mirror image. -/
def place (m : ℕ) : half m ⊕ half m → Site
  | .inl u => u
  | .inr u => mirr u

/-- `TA`, smeared twice, for a function `P` of two sites: `∑ z⁻³ f(x/L) z'⁻³ h(y/L) P(x,y)`, divided by `S`.  Compare `TA`. -/
noncomputable def smear (S : ℝ) (L : ℕ) (f h : (Fin 4 → ℝ) → ℝ) (P : Site → Site → ℝ) : ℝ :=
  (∑' x : Site, ∑' y : Site, (((x 3 / L : ℝ) ^ 4)⁻¹ * f (fun i => x i / L) * (x 3 / L : ℝ)) * (((y 3 / L : ℝ) ^ 4)⁻¹ * h (fun i => y i / L) * (y 3 / L : ℝ)) * P x y) / S

/-- The smeared `P n m` tends to zero: first `m → ∞`, the size of the box, and then `n → ∞`, along the scales `L n`. -/
def Small (μ : ℕ → ProbabilityMeasure (Site → ℝ)) (L : ℕ → ℕ) (P : ℕ → Site → Site → ℝ) : Prop :=
  ∀ f h, Inside f → Inside h → (∀ y, 0 ≤ f y) → (∀ y, 0 ≤ h y) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ m in atTop, |smear (Sig (μ n) (L n)) (L n) f h (P m)| ≤ ε

/-- The smeared fields of `σ_n` converge in law to the free field with `M² = -2` and `Δ = 2`.  (Joint laws are included, because the statement is for all `f`.) -/
def LimitTwo (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) (L : ℕ → ℕ) : Prop := ∀ f, Inside f →
  Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * TA (Sig (μ n) (L n)) (L n) f φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(covH green2 f f) / 2)))

open Classical in
/-- The flat couplings on the box and its mirror image. -/
noncomputable def boxK (J : ℝ) (m : ℕ) (e : Sym2 (half m ⊕ half m)) : NNReal := if ∃ a b, e = s(a, b) ∧ nbr (place m a) (place m b) then J.toNNReal else 0

/-- The orders in which the bonds are examined, one for each box. -/
abbrev Orders : Type := ∀ m, half m ⊕ half m → Finset (Sym2 (half m ⊕ half m)) → Option (half m ⊕ half m)

/-- The term `A(x,y)` in the box, for `x ≠ y` in the upper half. -/
noncomputable def boxA (nx : Orders) (J : ℝ) (m : ℕ) (x y : Site) : ℝ := if h : (x ∈ half m ∧ y ∈ half m) ∧ x ≠ y then IsingWall.termA (nx m) (boxK J m) ⟨x, h.1.1⟩ ⟨y, h.1.2⟩ else 0

/-- The term `B(x,y)` in the box, for `x ≠ y` in the upper half. -/
noncomputable def boxB (nx : Orders) (J : ℝ) (m : ℕ) (x y : Site) : ℝ := if h : (x ∈ half m ∧ y ∈ half m) ∧ x ≠ y then IsingWall.termB (nx m) (boxK J m) ⟨x, h.1.1⟩ ⟨y, h.1.2⟩ else 0

open Classical in
/-- The right side of the formula for `φ⁴`: the couplings are `J` between neighbours, and the wall bonds are at the sites with `x₃ = 1`. -/
noncomputable def boxW (ρ : Measure ℝ) (J : ℝ) (m : ℕ) (x y : Site) : ℝ := if h : x ∈ half m ∧ y ∈ half m then
  ∫ ε in (0 : ℝ)..1, wallSum ρ (fun u v : half m => if nbr u v then J else 0) (fun u : half m => if (u : Site) 3 = 1 then J else 0) ⟨x, h.1⟩ ⟨y, h.2⟩ ε else 0

/-- **The criterion for Ising spins.** -/
def WallLimit : Prop := ∃ E : Set ℕ, DensityZero E ∧ ∀ J, Critical isingSpin J → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E) →
  ∀ μ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State isingSpin J (μ n)) → (∀ n, AdsState isingSpin (isingK J (-2)) (σ n)) →
    ∀ nx : Orders, (∀ m, IsingWall.Order (nx m)) → (LimitTwo μ σ L ↔ Small μ L (boxA nx J) ∧ Small μ L (boxB nx J))

/-- **The criterion for `φ⁴` spins** with the density `exp(-l s⁴ - b s²)`. -/
def WallLimitPhi (l b : ℝ) : Prop := ∃ E : Set ℕ, DensityZero E ∧ ∀ J, Critical (phiSpin l b) J → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E) →
  ∀ μ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State (phiSpin l b) J (μ n)) → (∀ n, AdsState (phiSpin l b) (phiK J (-2)) (σ n)) →
    (LimitTwo μ σ L ↔ Small μ L (boxW (phiSpin l b) J))

end FlatTriviality
