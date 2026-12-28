import FixedCoupling.RgStSpecU
/-!
# Package 2: covariances, bounds of W, P, E₊θV (Step 2)
`s = false` is the scale `ℓ`, `s = true` is `𝔥`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
/-- 2a. The two covariances: positive, invariant, finite range; `w = 0` at scale 0. -/
def Spec2a : Prop := ∀ E : st_Env, E.Ok → E.Γ.PosSemidef ∧ E.w.PosSemidef ∧ st_CovInv E.Γ ∧ st_CovInv E.w ∧
    st_Range E.Γ ((E.L : ℝ) ^ (E.j + 1) / 2) ∧ st_Range E.w ((E.L : ℝ) ^ E.j / 2) ∧ (E.j = 0 → E.w = 0)
/-- 2b. Change of scale and of `h` in the norm of a potential. -/
def Spec2b : Prop := st_lvl1 fun E C => ∀ (s : Bool) (V : E.Pot), E.nvp s V ≤ C * E.nv s V ∧ E.nv s V ≤ C * E.nvp s V ∧
    E.nv true V ≤ C * E.g⁻¹ * E.nv false V ∧ (E.Gd E.c V → E.nv true V ≤ C * (1 + E.B * E.g ^ (1 / 2 : ℝ))) ∧
    (E.Gdp E.c V → E.nvp true V ≤ C * (1 + E.B * E.g ^ (1 / 2 : ℝ)))
/-- 2c. **(Fbd)** for one pair, summed over `y`, outside the supremum over `x`; the norm of scale `j`. -/
def Spec2c : Prop := st_lvl1 fun E C => ∀ (s : Bool) (A A' : E.Pot) x,
    ∑ y, E.T' s (st_FC E.Γ (st_Vx A x) (st_Vx A' y)) 0 ≤ ENNReal.ofReal (C * E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A * E.nv s A')
/-- 2d. **Bound of `W`** for one pair, at scale `j` with `w`, and at scale `j+1` with `w + Γ₊` (induction over the scales). -/
def Spec2d : Prop := st_lvl1 fun E C => ∀ (s : Bool) (A A' : E.Pot) x,
    ∑ y, E.T' s (st_oml x (st_FC E.w (st_Vx A x) (st_Vx A' y))) 0
      ≤ ENNReal.ofReal (C * E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A * E.nv s A') ∧
    ∑ y, E.Tp s (st_oml x (st_FC (E.w + E.Γ) (st_Vx A x) (st_Vx A' y))) 0
      ≤ ENNReal.ofReal (C * E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nvp s A * E.nvp s A')
/-- 2e. `W` is a polynomial of degree at most 6, even, and depends on `b^□` at scale `j`, on `B^□` at scale `j+1`. -/
def Spec2e : Prop := ∀ E : st_Env, E.Ok → ∀ (A A' : E.Pot) x, mom_pol 7 (st_Wb E.w A A' x) ∧ mom_pol 7 (st_Wb (E.w + E.Γ) A A' x) ∧
    st_Reg (st_Wb E.w A A' x) (st_nb 15 (st_bk E.j x : E.Bk)) ∧ st_Reg (st_Wb (E.w + E.Γ) A A' x) (st_nb 15 (st_bk (E.j + 1) x : E.Bp))
/-- 2f. **(Wbd)** on blocks and at all fields, bilinear. -/
def Spec2f : Prop := st_lvl1 fun E C => ∀ (s : Bool) (A A' : E.Pot) (φ : E.Fld),
    (∀ b : E.Bk, E.T' s (∑ x ∈ st_bl b, st_Wb E.w A A' x) φ ≤
      ENNReal.ofReal (C * E.ra s * E.nv s A * E.nv s A' * (1 + E.ph s (st_nb 15 b) φ) ^ 6)) ∧
    (∀ b : E.Bk, E.Tp s (∑ x ∈ st_bl b, st_Wb (E.w + E.Γ) A A' x) φ ≤
      ENNReal.ofReal (C * E.ra s * E.nvp s A * E.nvp s A' * (1 + E.php s (st_nb 15 (st_up b)) φ) ^ 6)) ∧
    ∀ B : E.Bp, E.Tp s (∑ x ∈ st_bl B, st_Wb (E.w + E.Γ) A A' x) φ ≤
      ENNReal.ofReal (C * E.ra s * E.nvp s A * E.nvp s A' * (1 + E.php s (st_nb 15 B) φ) ^ 6)
/-- 2g. **(Pbd)**, bilinear, and `E₊θV - V`. -/
def Spec2g : Prop := st_lvl1 fun E C => (∀ A A' : E.Pot, E.nv false (st_PPb E.w E.Γ A A') ≤ C * E.nv false A * E.nv false A') ∧
    ∀ (s : Bool) (A : E.Pot), E.nv s (st_EV E.Γ A - A) ≤ C * E.ra s * E.nv s A
/-- 2h. `ϖ` as a covariance: dependence, degree, bound, for sets of sites in `X`. -/
def Spec2h : Prop := st_lvl1 fun E C => ∀ (s : Bool) (A : E.Pot) (B : E.Bp) (T : Finset E.Site) (φ : E.Fld),
    st_Reg (st_Cv E.Γ (st_Vb A B) (st_VX A T)) (st_nb 15 B) ∧ E.Tp s (st_Cv E.Γ (st_Vb A B) (st_VX A T)) φ ≤
      ENNReal.ofReal (C * E.ra s * E.nv s A * E.nv s A * (1 + E.php s (st_nb 15 B) φ) ^ 6)
/-- 2i. The heat operator with `Γ₊` changes norms by a factor that does not depend on `L`, because `ℓ₀ ≥ L^{2p+9}`: potentials (factor 2)
and polynomials of degree `≤ 8` near one block. From `mom_prop6` (`k = 8`) and `cov_lemma1b_torus`. For the induction 2d. -/
def Spec2i : Prop := st_lvl0 fun E C => ∀ (s : Bool) (c : ℝ), c = 1 / 2 ∨ c = -(1 / 2) →
    (∀ A : E.Pot, E.nv s (fun x => st_locx x (st_heat c E.Γ (st_Vx A x))) ≤ 2 * E.nv s A) ∧
    ∀ (b : E.Bk) (F : E.Fn), mom_pol 9 F → norm_Dep F (st_nb 15 b) → E.T' s (st_heat c E.Γ F) 0 ≤ ENNReal.ofReal C * E.T' s F 0
-- `SpecT_W` is also proved in this package.
end Rg
