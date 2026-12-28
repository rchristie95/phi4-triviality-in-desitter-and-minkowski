import FixedCoupling.RgStSpecU
/-!
# Package 1: exact algebra of polynomials, heat operator, Loc at a site
All statements hold for every `E` with `E.Ok`, without constants, except 1j.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
variable {L N j : ℕ} [NeZero L]
/-- 1a. The monomials: polynomials of degree at most 4, even, depending on the field at distance `≤ 1`. -/
def Spec1a : Prop := ∀ E : st_Env, E.Ok → ∀ (V : E.Pot) x, mom_pol 5 (st_Vx V x) ∧
    st_Reg (st_Vx V x) {y | ∀ i, |st_ctr x y i| ≤ 1}
/-- 1b. The heat operator: preserves polynomials, semigroup in the covariance, inverse. For positive matrices, as in RgMom8. -/
def Spec1b : Prop := ∀ E : st_Env, E.Ok → ∀ (C C' : st_Cov E.L E.N), C.PosSemidef → C'.PosSemidef → ∀ (c : ℝ) (F : E.Fn), mom_pol 20 F →
    (∀ k ≤ 20, mom_pol k F → mom_pol k (st_heat c C F)) ∧ st_heat c (C + C') F = st_heat c C (st_heat c C' F) ∧
    st_heat c C (st_heat (-c) C F) = F ∧ ((∀ φ, F (-φ) = F φ) → ∀ φ, st_heat c C F (-φ) = st_heat c C F φ)
/-- 1c. Linearity of the heat operator, of `E₊θ` on polynomials, and of `F_C`. -/
def Spec1c : Prop := ∀ E : st_Env, E.Ok → ∀ (C : st_Cov E.L E.N), C.PosSemidef → ∀ (c : ℝ) (a : ℂ) (F G A : E.Fn), mom_pol 20 F → mom_pol 20 G →
    st_heat c C (a • F + G) = a • st_heat c C F + st_heat c C G ∧
    (mom_pol 5 F → mom_pol 5 G → mom_pol 5 A → st_FC C (a • F + G) A = a • st_FC C F A + st_FC C G A ∧
      st_FC C A (a • F + G) = a • st_FC C A F + st_FC C A G)
/-- 1d. `E₊θ = e^{½Δ_Γ}` (PROVED: `st_E_heat`), and Wick for two factors. -/
def Spec1d : Prop := ∀ E : st_Env, E.Ok → ∀ Γ : st_Cov E.L E.N, Γ.PosSemidef → (∀ F : E.Fn, mom_pol 20 F → st_E Γ F = st_heat (1 / 2) Γ F) ∧
    ∀ A A' : E.Fn, mom_pol 5 A → mom_pol 5 A' → st_Cv Γ A A' = st_FC Γ (st_E Γ A) (st_E Γ A')
/-- 1e. `Loc_x` is a linear projection on the span of the monomials. -/
def Spec1e : Prop := ∀ E : st_Env, E.Ok → ∀ x : E.Site, (∀ V : E.Pot, st_locx x (st_Vx V x) = V x) ∧
    (∀ (a : ℂ) (F G : E.Fn), ContDiffAt ℝ ∞ F 0 → ContDiffAt ℝ ∞ G 0 → st_locx x (a • F + G) = a • st_locx x F + st_locx x G) ∧
    ∀ F : E.Fn, ContDiffAt ℝ ∞ F 0 → st_locx x (st_oml x F) = 0
/-- 1f. The span at `x` is closed under `e^{cΔ_C}`; the coefficients of `E₊θV`. -/
def Spec1f : Prop := ∀ E : st_Env, E.Ok → ∀ Γ : st_Cov E.L E.N, Γ.PosSemidef → st_CovInv Γ → ∀ (V : E.Pot) x,
    (∀ c, st_Vx (fun _ => st_locx x (st_heat c Γ (st_Vx V x))) x = st_heat c Γ (st_Vx V x)) ∧
    st_Vx (st_EV Γ V) x = st_E Γ (st_Vx V x) ∧ (∀ S, S ≠ one → S ≠ two → st_EV Γ V x S = V x S) ∧
    st_EV Γ V x two = V x two + 6 * (Γ x x : ℂ) * V x four
/-- 1g. Linearity in the potentials of `W`, `P`, `E₊θV`. -/
def Spec1g : Prop := ∀ E : st_Env, E.Ok → ∀ w Γ : st_Cov E.L E.N, w.PosSemidef → Γ.PosSemidef → ∀ (a : ℂ) (A B C : E.Pot),
    st_Wb w (a • A + B) C = a • st_Wb w A C + st_Wb w B C ∧ st_Wb w C (a • A + B) = a • st_Wb w C A + st_Wb w C B ∧
    st_PPb w Γ (a • A + B) C = a • st_PPb w Γ A C + st_PPb w Γ B C ∧ st_PPb w Γ C (a • A + B) = a • st_PPb w Γ C A + st_PPb w Γ C B ∧
    st_EV Γ (a • A + B) = a • st_EV Γ A + st_EV Γ B
/-- 1h. **(Wrec).** `A = E₊θA₀`, `A' = E₊θA₀'`. -/
def Spec1h : Prop := ∀ E : st_Env, E.Ok → ∀ w Γ : st_Cov E.L E.N, w.PosSemidef → Γ.PosSemidef → st_CovInv w → st_CovInv Γ → ∀ (A A' : E.Pot) x (Y : Finset E.Site),
    st_oml x (st_FC (w + Γ) (st_Vx (st_EV Γ A) x) (st_VX (st_EV Γ A') Y)) =
      st_oml x (st_E Γ (st_oml x (st_FC w (st_Vx A x) (st_VX A' Y))) + st_FC Γ (st_Vx (st_EV Γ A) x) (st_VX (st_EV Γ A') Y))
/-- 1i. **(pert)**, bilinear, site by site. -/
def Spec1i : Prop := ∀ E : st_Env, E.Ok → ∀ w Γ : st_Cov E.L E.N, w.PosSemidef → Γ.PosSemidef → st_CovInv w → st_CovInv Γ → ∀ (A A' : E.Pot) x,
    st_E Γ (st_Wb w A A' x) + (1 / 2 : ℂ) • st_Cv Γ (st_Vx A x) (st_VX A' univ) - st_Vx (st_PPb w Γ A A') x =
      st_Wb (w + Γ) (st_EV Γ A) (st_EV Γ A') x
/-- 1j. **The elementary bound of a potential by its norm**, at scale `j` and at scale `j+1`; without quartic term the degree is 2.
TO BE PROVED FIRST: used by 2c, 2h, 3d, 3h, 4c, 4d, 4g, 4k, 4l, 7a, 7d. Constant of level 0. -/
def Spec1j : Prop := st_lvl0 fun E C => ∀ s : Bool,
    (∀ (x : E.Site) (S : sY_Idx 4), E.T' s (fun φ => (st_mon S φ x : ℂ)) 0 ≤ ENNReal.ofReal (C * (E.H s : ℝ) ^ sY_deg S / ((E.L : ℝ) ^ E.j) ^ sY_dif S) ∧
      E.Tp s (fun φ => (st_mon S φ x : ℂ)) 0 ≤ ENNReal.ofReal (C * (E.Hp s : ℝ) ^ sY_deg S / ((E.L : ℝ) ^ (E.j + 1)) ^ sY_dif S)) ∧
    ∀ (A : E.Pot) (φ : E.Fld),
    (∀ (b : E.Bk), ∀ x ∈ st_bl b, E.T' s (st_Vx A x) φ ≤ ENNReal.ofReal (C * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A * (1 + E.ph s (st_nb 15 b) φ) ^ 4)) ∧
    (∀ (B : E.Bp), ∀ x ∈ st_bl B, E.Tp s (st_Vx A x) φ ≤
      ENNReal.ofReal (C * ((E.L : ℝ) ^ (4 * (E.j + 1)))⁻¹ * E.nvp s A * (1 + E.php s (st_nb 15 B) φ) ^ 4)) ∧
    (∀ b : E.Bk, E.T' s (st_Vb A b) φ ≤ ENNReal.ofReal (C * E.nv s A * (1 + E.ph s (st_nb 15 b) φ) ^ 4)) ∧
    (∀ B : E.Bp, E.Tp s (st_Vb A B) φ ≤ ENNReal.ofReal (C * E.nvp s A * (1 + E.php s (st_nb 15 B) φ) ^ 4)) ∧
    ((∀ x, A x four = 0) → (∀ b : E.Bk, E.T' s (st_Vb A b) φ ≤ ENNReal.ofReal (C * E.nv s A * (1 + E.ph s (st_nb 15 b) φ) ^ 2)) ∧
      ∀ B : E.Bp, E.Tp s (st_Vb A B) φ ≤ ENNReal.ofReal (C * E.nvp s A * (1 + E.php s (st_nb 15 B) φ) ^ 2))
/-- 1k. The constant part of a potential does not enter `W`. For 8e: `I_V^Y` and `K/I_V^Y` then differ from those of `st_drop V` by numbers
`e^{∓u(Y)}`, which cancel in `Lin1`. -/
def Spec1k : Prop := ∀ E : st_Env, E.Ok → ∀ w : st_Cov E.L E.N, w.PosSemidef → ∀ (A A' : E.Pot) x,
    st_Wb w (st_drop A) (st_drop A') x = st_Wb w A A' x
end Rg
