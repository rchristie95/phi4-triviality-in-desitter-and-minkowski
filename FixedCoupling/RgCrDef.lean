import DSTriviality.StatementMass
import FixedCoupling.RgStFinal
import FixedCoupling.RgFlow2
/-!
# The critical flow: definitions and statements that do not involve the constants of prop:step

The flow is run for `φ' = φ/√(1+z₀)` with covariance `(-Δ+m²)⁻¹`, on tori of side `L^N` with `m² ≤ L^(-2N)`.
Every `def ... : Prop` is a statement; the theorems that prove them are in later files.
-/
open Finset MeasureTheory Filter Topology
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

/-! ### Potentials of the symmetric class -/
section
variable {L N : ℕ}
/-- `(g/4) φ⁴ + (ν/2) φ² + (z/2) φ(-Δφ)`. -/
noncomputable def crit_V (V : ℝ × ℝ × ℝ) : st_Pot L N := fun _ S => match S with
  | four => (V.1 / 4 : ℝ) | two => (V.2.2 / 2 : ℝ)
  | dd p => if p.1.1 = p.1.2 then (-V.2.1 / 2 : ℝ) else 0
  | _ => 0
/-- The pair's own `γ`. -/
noncomputable def crit_gam {j : ℕ} [NeZero L] (w Γ : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) : ℂ :=
  st_U w Γ V (st_K0 K) 0 (gg ⟨(0, 0), le_rfl⟩)
end
/-- `w_j`, for `a_Δ = 0`. -/
noncomputable abbrev crit_w (Nc L N j : ℕ) (σ m2 : ℝ) : st_Cov L N := st_wj Nc L N j σ 0 m2
/-- `Γ_{j+1}`, with the full cut `σ L^(j+1)/2`. -/
noncomputable abbrev crit_G (Nc L N j : ℕ) (σ m2 : ℝ) : st_Cov L N := st_Gam Nc L N j σ 0 m2 (cov_Tj L σ (j + 1))

/-- A flow of the map of prop:step with its own `γ`, at the scales `j < N`. `V j = (g_j, z_j, ν_j)`, `ν` unscaled. -/
structure crit_Flow (Nc L N : ℕ) [NeZero L] (σ m2 : ℝ) (V : ℕ → ℝ × ℝ × ℝ) (K : ∀ j, st_Act L N j) : Prop where
  K0 : K 0 = 0
  hK : ∀ j, j + 1 < N → K (j + 1) =
    st_oK (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_gam (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V (V j)) (K j)) (crit_V (V j)) (K j)
  hV : ∀ j, j + 1 < N → crit_V (V (j + 1)) =
    st_oV (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_gam (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V (V j)) (K j)) (crit_V (V j)) (K j)

/-- `β' = 9 log L / (8π²)`. -/
noncomputable def crit_bt (L : ℕ) : ℝ := 9 * Real.log L / (8 * Real.pi ^ 2)

/-! ### (b) on finite tori -/
/-- The action `∑ (lam/4) φ⁴ + (nu/2) φ² + ½ (∇φ)²` on the torus of side `M`. -/
noncomputable def crit_H {M : ℕ} [NeZero M] (lam nu : ℝ) (φ : norm_Site 4 M → ℝ) : ℝ :=
  ∑ x, (lam / 4 * φ x ^ 4 + nu / 2 * φ x ^ 2 + 1 / 2 * ∑ μ : Fin 4, (φ (x + Pi.single μ 1) - φ x) ^ 2)
/-- `2π k·x / M`. -/
noncomputable def crit_ph {M : ℕ} (k : Fin 4 → ℤ) (x : norm_Site 4 M) : ℝ := 2 * Real.pi / M * ∑ μ, (k μ : ℝ) * ((x μ).val : ℝ)
/-- `Ĝ(k) = |Λ|⁻¹ ⟨|∑ e^{ipx} φ_x|²⟩`; `k = 0` is the susceptibility of the torus. -/
noncomputable def crit_S (M : ℕ) [NeZero M] (lam nu : ℝ) (k : Fin 4 → ℤ) : ℝ :=
  (∫ φ : norm_Site 4 M → ℝ, ((∑ x, Real.cos (crit_ph k x) * φ x) ^ 2 + (∑ x, Real.sin (crit_ph k x) * φ x) ^ 2) * Real.exp (-crit_H lam nu φ)) /
    (∫ φ : norm_Site 4 M → ℝ, Real.exp (-crit_H lam nu φ)) / (M : ℝ) ^ 4
/-- The site mass of the lattice model that belongs to a flow. -/
noncomputable def crit_nu (m2 : ℝ) (V₀ : ℝ × ℝ × ℝ) : ℝ := (m2 + V₀.2.2) / (1 + V₀.2.1)
/-- The symbol of `-Δ` at `2πk/M`. -/
noncomputable def crit_sy (M : ℕ) (k : Fin 4 → ℤ) : ℝ := ∑ μ, (2 - 2 * Real.cos (2 * Real.pi * k μ / M))

/-- The single-site law for which the nearest-neighbour model with coupling `1` is `crit_H lam nu`. -/
noncomputable abbrev crit_rho (lam nu : ℝ) : Measure ℝ := FlatTriviality.phiSpin (lam / 4) ((8 + nu) / 2)

/-- The susceptibility above the critical point with one logarithm: replaces Theorem 1.1 of arXiv:1403.7424 in (decay2), (decay3). No flow. -/
def crit_sus : Prop := ∃ C ls : ℝ, 0 < C ∧ 0 < ls ∧ ∀ lam : ℝ, 0 < lam → lam ≤ ls → ∀ nc : ℝ, FlatTriviality.Critical (crit_rho lam nc) 1 →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ n, ∑ x ∈ FlatTriviality.cube n, FlatTriviality.gibbs (crit_rho lam (nc + δ)) 1 (FlatTriviality.cube n) (fun φ => φ 0 * φ x) ≤
    C / δ * (1 + |Real.log δ|)

open Classical in
/-- The sharp length above the critical point: a cube with boundary flux at most `½`. NOT PROVED in this form and not used: `crX_len` has a set inside
the cube in place of the cube, `crX_len_cube` a cube with the fourth power of the logarithm. -/
def crit_len : Prop := ∃ C ls : ℝ, 0 < C ∧ 0 < ls ∧ ∀ lam : ℝ, 0 < lam → lam ≤ ls → ∀ nc : ℝ, FlatTriviality.Critical (crit_rho lam nc) 1 →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ n : ℕ, (n : ℝ) ^ 2 ≤ C / δ * (1 + |Real.log δ|) ^ 2 ∧
    ∑ x ∈ FlatTriviality.cube n, ∑ y ∈ FlatTriviality.cube (n + 1) \ FlatTriviality.cube n,
      (if FlatTriviality.nbr x y then FlatTriviality.gibbs (crit_rho lam (nc + δ)) 1 (FlatTriviality.cube n) (fun φ => φ 0 * φ x) else 0) ≤ 1 / 2

/-- The infrared bound on a torus of any side, at every site mass (also below the critical one), for momenta `≠ 0`. -/
def crit_ir : Prop := ∀ (M : ℕ) [NeZero M], 3 ≤ M → ∀ lam nu : ℝ, 0 < lam → ∀ k : Fin 4 → ℤ, (∃ μ, ¬ (M : ℤ) ∣ k μ) →
  crit_sy M k * crit_S M lam nu k ≤ 1

/-! ### Interfaces of the packages -/
/-- (A1), lower bound: every scale with `j + 1 < N` counts, `c` depends on `L`. -/
def crit_A1 : Prop := ∀ Nc : ℕ, 4 ≤ Nc → ∀ L : ℕ, 81 ≤ L → ∃ c B : ℝ, 0 < c ∧ ∀ (N j : ℕ) (σ m2 : ℝ), j + 1 < N → (L : ℝ)⁻¹ < σ → σ ≤ 1 →
  0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ → ∀ _ : NeZero L,
  c ≤ 9 * ∑ x : norm_Site 4 (L ^ N), (crit_w Nc L N (j + 1) σ m2 0 x ^ 2 - crit_w Nc L N j σ m2 0 x ^ 2) ∧
  9 * ∑ x : norm_Site 4 (L ^ N), (crit_w Nc L N (j + 1) σ m2 0 x ^ 2 - crit_w Nc L N j σ m2 0 x ^ 2) ≤ B

/-- The one-step constants of the exact second-order map, in the notation of `flow_pt`: `μ = L^(2j) ν`. -/
noncomputable def crit_coef (Nc L N j : ℕ) [NeZero L] (σ m2 : ℝ) : flow_Coef ℝ :=
  let w := crit_w Nc L N j σ m2 0
  let w' := crit_w Nc L N (j + 1) σ m2 0
  let G := fun x => w' x - w x
  let sq := fun x : norm_Site 4 (L ^ N) => (((x 0).valMinAbs : ℤ) : ℝ) ^ 2
  let l := (L : ℝ) ^ (2 * (j + 1))
  let D := fun x => ∑ μ : Fin 4, (2 * G x - G (x + Pi.single μ 1) - G (x - Pi.single μ 1))
  let β := 9 * ∑ x, (w' x ^ 2 - w x ^ 2)
  { lam := (L : ℝ) ^ 2, a := (∑ x, w x) / (L : ℝ) ^ (2 * j), a' := (∑ x, w' x) / l
    b := (∑ x, sq x * w x) / 2 / (L : ℝ) ^ (4 * j), b' := (∑ x, sq x * w' x) / 2 / l ^ 2
    β := β, γ := 1 / 3, θ := -3 * ∑ x, sq x * (w' x ^ 3 - w x ^ 3), η := l * (3 * G 0)
    ξ := l * (6 * ∑ x, (w' x ^ 3 - w x ^ 3 - 3 * w x ^ 2 * G 0) + β * G 0), π := l * (3 * ∑ x, D x * (2 * w x + G x)) }

/-- **The exact second-order flow of the actual map** (`K = 0`): no remainder. -/
def crit_second : Prop := ∀ (P Nc L N j : ℕ) [NeZero L] (σ m2 : ℝ), 2 * P + 15 ≤ 2 * Nc → mom_Scale P L N j j σ 0 m2 (cov_Tj L σ (j + 1)) 1 →
  ∀ g z μ : ℝ, let w := crit_w Nc L N j σ m2; let Γ := crit_G Nc L N j σ m2
    let V : st_Pot L N := crit_V (g, z, μ / (L : ℝ) ^ (2 * j)); let c := crit_coef Nc L N j σ m2
    st_oV w Γ (crit_gam w Γ V (0 : st_Act L N j)) V (0 : st_Act L N j) =
      crit_V (flow_ptg c g μ, flow_ptz c g z μ, flow_ptm c g z μ / (L : ℝ) ^ (2 * (j + 1)))

/-- (A2), and the smallness of the two extra numbers of the change of variables is not needed: all scales have weight one. -/
def crit_A2 : Prop := ∀ Nc : ℕ, 9 ≤ Nc → ∀ L : ℕ, 81 ≤ L → ∃ T : ℝ, ∀ (N j : ℕ) (σ m2 : ℝ), j + 1 < N → (L : ℝ)⁻¹ < σ → σ ≤ 1 →
  0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ → ∀ _ : NeZero L, let c := crit_coef Nc L N j σ m2
  |c.a| ≤ T ∧ |c.a'| ≤ T ∧ |c.b| ≤ T ∧ |c.b'| ≤ T ∧ |c.β| ≤ T ∧ |c.θ| ≤ T ∧ |c.η| ≤ T ∧ |c.ξ| ≤ T ∧ |c.π| ≤ T

/-- The input for `flow_g_asymp`-type bounds: `∑_{i<j} β_i = β' j + o(j)`, uniformly on the tori. -/
def crit_sumbeta : Prop := ∀ Nc : ℕ, 9 ≤ Nc → ∀ L : ℕ, 81 ≤ L → ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ (N j : ℕ) (σ m2 : ℝ), j < N → (L : ℝ)⁻¹ < σ → σ ≤ 1 →
  0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ → ∀ _ : NeZero L, |9 * ∑ x : norm_Site 4 (L ^ N), crit_w Nc L N j σ m2 0 x ^ 2 - crit_bt L * j| ≤ ε * j + T

end Rg
