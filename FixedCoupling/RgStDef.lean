import FixedCoupling.RgStDigest
import FixedCoupling.RgStIface
import FixedCoupling.RgStGauss
import FixedCoupling.RgSob8
/-!
# Definitions for prop:step, part 1: blocks, potentials, localisation, the heat operator

Conventions. Sites: `norm_Site 4 (L^N)`. Fields: real functions of the sites. Blocks of scale `j`: `Fin 4 → ZMod (L^(N-j))`
with the graph `clos_torus`. Functions of the field: `st_Fn L N = (field → ℂ)`, a commutative ring (pointwise), used by `circ`, `alg_Rp`.
Potentials: 27 complex coefficients at each site, with respect to the monomials `sY_Idx 4`. Polynomials are FUNCTIONS of the field.
Everything is defined for all arguments; smoothness, evenness, locality, convergence are statements, not part of the definitions.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

/-! ### Blocks -/
abbrev st_Fld (L N : ℕ) := norm_Site 4 (L ^ N) → ℝ
abbrev st_Fn (L N : ℕ) := st_Fld L N → ℂ
abbrev st_Blk (L N j : ℕ) := Fin 4 → ZMod (L ^ (N - j))
abbrev st_Act (L N j : ℕ) := Finset (st_Blk L N j) → st_Fn L N

section
variable {L N j : ℕ}

/-- Two blocks of scale `j` touch. -/
abbrev st_G (L N j : ℕ) : SimpleGraph (st_Blk L N j) := clos_torus (L ^ (N - j))
/-- The block of a site. -/
def st_bk (j : ℕ) (x : norm_Site 4 (L ^ N)) : st_Blk L N j := sd_blk (L ^ (N - j)) (L ^ j) x
/-- The corner of a block. -/
def st_co (b : st_Blk L N j) : Fin 4 → ℤ := fun i => ((L ^ j * (b i).val : ℕ) : ℤ)
/-- The block of the next scale. -/
def st_up (b : st_Blk L N j) : st_Blk L N (j + 1) := st_ifUp L (L ^ (N - (j + 1))) b
/-- The union of the blocks at distance at most `k` from `b`: `b^□` for `k = 15`, `b^(□,1)` for `k = 16`. -/
def st_nb (k : ℕ) (b : st_Blk L N j) : Set (norm_Site 4 (L ^ N)) := sob_nb (L ^ N) (st_co b) (L ^ j) k
/-- Coordinates on `b^(□,1)`. -/
def st_cht (b : st_Blk L N j) : norm_Site 4 (L ^ N) → Fin 4 → ℝ := sob_ch (sob_sh (st_co b) (L ^ j) 16)

variable [NeZero L]
/-- The sites of a block. -/
noncomputable def st_bl (b : st_Blk L N j) : Finset (norm_Site 4 (L ^ N)) := sob_bl (st_co b) (L ^ j)
/-- The sites of a polymer. -/
noncomputable def st_sites (X : Finset (st_Blk L N j)) : Finset (norm_Site 4 (L ^ N)) :=
  univ.filter fun x => st_bk j x ∈ X
/-- `X^□`. -/
def st_sq (X : Finset (st_Blk L N j)) : Set (norm_Site 4 (L ^ N)) := norm_nbU (st_nb 15) X
/-- The blocks of scale `j` in a polymer of scale `j+1`. -/
def st_pre (X : Finset (st_Blk L N (j + 1))) : Finset (st_Blk L N j) := univ.filter fun b => st_up b ∈ X
end

/-! ### Monomials and potentials -/
section
variable {M : ℕ}
/-- `D_μ` on the torus. -/
noncomputable def st_D (μ : Fin 4) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) : ℝ :=
  (f (x + Pi.single μ 1) - f (x - Pi.single μ 1)) / 2
/-- `Δ_μ` on the torus. -/
noncomputable def st_L (μ : Fin 4) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) : ℝ :=
  f (x + Pi.single μ 1) + f (x - Pi.single μ 1) - 2 * f x
/-- The 27 monomials of (T1): `1, φ², φ⁴`, 4 `φ D_μ φ`, 10 `φ D_μ D_ν φ` (`φ Δ_μ φ` for `μ = ν`), 10 `D_μ φ D_ν φ`
(half the sum of the squared differences for `μ = ν`). -/
noncomputable def st_mon : sY_Idx 4 → (norm_Site 4 M → ℝ) → norm_Site 4 M → ℝ
  | one, _, _ => 1
  | two, f, x => f x ^ 2
  | four, f, x => f x ^ 4
  | d1 μ, f, x => f x * st_D μ f x
  | dd p, f, x => f x * (if p.1.1 = p.1.2 then st_L p.1.1 f x else st_D p.1.1 (st_D p.1.2 f) x)
  | gg p, f, x => if p.1.1 = p.1.2 then
      ((f (x + Pi.single p.1.1 1) - f x) ^ 2 + (f (x - Pi.single p.1.1 1) - f x) ^ 2) / 2
      else st_D p.1.1 f x * st_D p.1.2 f x
end

/-- A potential: 27 complex coefficients at every site. `V x one = u(x)`, `V x four = g(x)/4`, `V x two = ν(x)/2`. -/
abbrev st_Pot (L N : ℕ) := norm_Site 4 (L ^ N) → sY_Idx 4 → ℂ

/-- The factors by which the coefficients `u, g, ν, ν_m` of (pot) differ from ours: `1, 4, 2, 1`. -/
def st_fac : sY_Idx 4 → ℝ
  | four => 4
  | two => 2
  | _ => 1

section
variable {L N : ℕ}
/-- `V_x` as a function of the field. -/
noncomputable def st_Vx (V : st_Pot L N) (x : norm_Site 4 (L ^ N)) : st_Fn L N :=
  fun φ => ∑ S, V x S * (st_mon S φ x : ℂ)
/-- `V(S)` for a set of sites. -/
noncomputable def st_VX (V : st_Pot L N) (s : Finset (norm_Site 4 (L ^ N))) : st_Fn L N := ∑ x ∈ s, st_Vx V x

variable [NeZero L]
/-- `V(b)`. -/
noncomputable def st_Vb {j : ℕ} (V : st_Pot L N) (b : st_Blk L N j) : st_Fn L N := st_VX V (st_bl b)

/-- The weight of a coefficient in the norm of the potential: `L^{4j} · fac · h^{p(m)} · L^{-q(m) j}`. -/
noncomputable def st_w (L j : ℕ) (h : ℝ) (S : sY_Idx 4) : ℝ :=
  (L : ℝ) ^ (4 * j) * st_fac S * h ^ sY_deg S / ((L : ℝ) ^ j) ^ sY_dif S
/-- `‖V‖_h`, a supremum over the sites and the 27 labels. -/
noncomputable def st_nV (j : ℕ) (h : ℝ) (V : st_Pot L N) : ℝ := ‖fun x S => (st_w L j h S : ℂ) * V x S‖
/-- The potential without its constant part. -/
def st_drop (V : st_Pot L N) : st_Pot L N := fun x S => if S = one then 0 else V x S

/-- The domain `𝒟_B` of real potentials. `Cp` is `C_D'`; `C_D = 4`. -/
structure st_DB (j : ℕ) (g B Cp : ℝ) (V : st_Pot L N) : Prop where
  real : ∀ x S, (V x S).im = 0
  u : ∀ x, V x one = 0
  g_lo : ∀ x, g / 4 ≤ (4 * V x four).re
  g_hi : ∀ x, (4 * V x four).re ≤ 4 * g
  ν : ∀ x, ‖2 * V x two‖ ≤ B * Cp * g / (L : ℝ) ^ (2 * j)
  grad : ∀ x S, S ≠ one → S ≠ two → S ≠ four → ‖V x S‖ ≤ Cp * g * ((L : ℝ) ^ j) ^ (sY_dif S : ℤ) / (L : ℝ) ^ (2 * j)
/-- The complex ball of radius `r` around `𝒟_B`, in `‖·‖_h`. -/
def st_DBc (j : ℕ) (h g B Cp r : ℝ) (V : st_Pot L N) : Prop := ∃ V₀, st_DB j g B Cp V₀ ∧ st_nV j h (V - V₀) ≤ r

/-! ### Localisation, for complex functions of a field on the torus -/
/-- Coordinates centred at `z`. -/
def st_ctr {M : ℕ} (z x : norm_Site 4 M) : Fin 4 → ℝ := fun i => ((x i - z i).valMinAbs : ℝ)
/-- The pairing `⟨F,f⟩₀` in order `n`. -/
noncomputable def st_pr (n : ℕ) (F : st_Fn L N) (f : (Fin n → norm_Site 4 (L ^ N)) → ℝ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ y : Fin n → norm_Site 4 (L ^ N),
    (f y : ℂ) * iteratedFDeriv ℝ n F 0 (fun i => Pi.single (y i) 1)
/-- The coordinate `μ` relative to the barycentre of `X`, in the chart around `z`. -/
noncomputable def st_u (z : norm_Site 4 (L ^ N)) (X : Finset (norm_Site 4 (L ^ N))) (μ : Fin 4)
    (x : norm_Site 4 (L ^ N)) : ℝ := st_ctr z x μ - (∑ y ∈ X, st_ctr z y μ) / X.card
/-- Second moments of `X`. -/
noncomputable def st_M (z : norm_Site 4 (L ^ N)) (X : Finset (norm_Site 4 (L ^ N))) (μ ν : Fin 4) : ℝ :=
  (∑ x ∈ X, st_u z X μ x * st_u z X ν x) / X.card
/-- The 27 coefficients of `Loc_X F`, `X` a set of sites, computed in the chart around `z`. The formulas are those of `sY_loc`. -/
noncomputable def st_loc (z : norm_Site 4 (L ^ N)) (X : Finset (norm_Site 4 (L ^ N))) (F : st_Fn L N) : sY_Idx 4 → ℂ
  | one => F 0 / X.card
  | four => st_pr 4 F (fun _ => 1) / X.card
  | two => st_pr 2 F (fun _ => 1) / X.card
  | d1 μ => st_pr 2 F (fun y => st_u z X μ (y 0) + st_u z X μ (y 1)) / X.card
  | dd p => ((sY_kap p)⁻¹ : ℝ) * (st_pr 2 F (fun y =>
      st_u z X p.1.1 (y 0) * st_u z X p.1.2 (y 0) + st_u z X p.1.1 (y 1) * st_u z X p.1.2 (y 1)) / X.card -
      2 * (st_pr 2 F (fun _ => 1) / X.card) * (st_M z X p.1.1 p.1.2 : ℝ))
  | gg p => ((sY_kap p)⁻¹ : ℝ) * (st_pr 2 F (fun y =>
      st_u z X p.1.1 (y 0) * st_u z X p.1.2 (y 1) + st_u z X p.1.2 (y 0) * st_u z X p.1.1 (y 1)) / X.card -
      2 * (st_pr 2 F (fun _ => 1) / X.card) * (st_M z X p.1.1 p.1.2 : ℝ))
/-- `Loc_x F` for a site: coefficients. -/
noncomputable def st_locx (x : norm_Site 4 (L ^ N)) (F : st_Fn L N) : sY_Idx 4 → ℂ := st_loc x {x} F
/-- `(1 - Loc_x) F`. -/
noncomputable def st_oml (x : norm_Site 4 (L ^ N)) (F : st_Fn L N) : st_Fn L N :=
  F - st_Vx (fun _ => st_locx x F) x
/-- A site of `X` (`0` if `X` is empty). -/
noncomputable def st_base {j : ℕ} (X : Finset (st_Blk L N j)) : norm_Site 4 (L ^ N) :=
  open Classical in if h : (st_sites X).Nonempty then h.choose else 0
/-- `Loc_X F` for a polymer, as a potential supported on `X` with coefficients constant on `X`. -/
noncomputable def st_LocX {j : ℕ} (X : Finset (st_Blk L N j)) (F : st_Fn L N) : st_Pot L N :=
  fun x S => if st_bk j x ∈ X then st_loc (st_base X) (st_sites X) F S else 0

/-! ### Gaussian integration and the heat operator -/
abbrev st_Cov (L N : ℕ) := Matrix (norm_Site 4 (L ^ N)) (norm_Site 4 (L ^ N)) ℝ
/-- The law of the noise. -/
noncomputable abbrev st_P (Γ : st_Cov L N) : Measure (EuclideanSpace ℝ (norm_Site 4 (L ^ N))) := multivariateGaussian 0 Γ
/-- `E θF`: `φ ↦ ∫ F(φ+ζ) dP(ζ)`. -/
noncomputable def st_E (Γ : st_Cov L N) (F : st_Fn L N) : st_Fn L N := fun φ => ∫ ζ, F (φ + WithLp.ofLp ζ) ∂(st_P Γ)
/-- `Cov[θA;θA']`. -/
noncomputable def st_Cv (Γ : st_Cov L N) (A A' : st_Fn L N) : st_Fn L N := st_E Γ (A * A') - st_E Γ A * st_E Γ A'
/-- `e^{cΔ_C}` on polynomials of degree at most `19` (`Δ^m` with `m ≤ 9`): the exponential series ends there. `c = ±½`. -/
noncomputable def st_heat (c : ℝ) (C : st_Cov L N) (F : st_Fn L N) : st_Fn L N := mom_eDl c C 10 F
/-- `F_C[A;A']`, for polynomials of degree at most `4`. -/
noncomputable def st_FC (C : st_Cov L N) (A A' : st_Fn L N) : st_Fn L N :=
  st_heat (1 / 2) C (st_heat (-(1 / 2)) C A * st_heat (-(1 / 2)) C A') - A * A'
end
end Rg
