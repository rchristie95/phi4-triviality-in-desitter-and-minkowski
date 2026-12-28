import FixedCoupling.RgStSpecU
/-!
# Package 3: localisation on polymers, Q and J, contraction (T1, T2 for the model)
`K/I` is used only through its germ at zero field.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
/-- 3a. Algebra of `Loc_X` for small `X`: linear, projection on potentials constant on `X`, independent of the chart. -/
def Spec3a : Prop := ∀ E : st_Env, E.Ok → ∀ X : Finset E.Bk, Small E.G X → ∀ z ∈ st_sites X,
    (∀ F : E.Fn, st_Germ F (st_sq X) → st_loc z (st_sites X) F = st_loc (st_base X) (st_sites X) F) ∧
    (∀ (a : ℂ) (F G : E.Fn), ContDiffAt ℝ ∞ F 0 → ContDiffAt ℝ ∞ G 0 →
      st_loc z (st_sites X) (a • F + G) = a • st_loc z (st_sites X) F + st_loc z (st_sites X) G) ∧
    ∀ c : sY_Idx 4 → ℂ, st_loc z (st_sites X) (st_VX (fun _ => c) (st_sites X)) = c
/-- 3b. The null space of `Loc_X` is an ideal. -/
def Spec3b : Prop := ∀ E : st_Env, E.Ok → ∀ X : Finset E.Bk, Small E.G X → ∀ F G : E.Fn, st_Germ F (st_sq X) → st_Germ G (st_sq X) →
    st_loc (st_base X) (st_sites X) F = 0 → st_loc (st_base X) (st_sites X) (F * G) = 0
/-- 3c. `W_V(x)` is in the null space for every `x ∈ X`, and so is every function without Taylor coefficients of order `≤ 4`. -/
def Spec3c : Prop := ∀ E : st_Env, E.Ok → ∀ X : Finset E.Bk, Small E.G X →
    (∀ (A A' : E.Pot), ∀ x ∈ st_sites X, st_loc (st_base X) (st_sites X) (st_Wb E.w A A' x) = 0) ∧
    ∀ F : E.Fn, ContDiffAt ℝ ∞ F 0 → (∀ k ≤ 4, iteratedFDeriv ℝ k F 0 = 0) → st_loc (st_base X) (st_sites X) F = 0
/-- 3d. **(T1), bounds**, per block and for the coefficients, with a constant that does not depend on `L`. -/
def Spec3d : Prop := st_lvl0 fun E C => ∀ (s : Bool) (X : Finset E.Bk), Small E.G X → ∀ F : E.Fn, st_Germ F (st_sq X) →
    ∀ M : ℝ, 0 ≤ M → E.T' s F 0 ≤ ENNReal.ofReal M →
    E.nv s (st_LocX X F) ≤ C * M ∧ ∀ b ∈ X, ∀ φ, E.T' s (st_Vb (st_LocX X F) b) φ ≤ ENNReal.ofReal (C * M * (1 + E.ph s (st_nb 15 b) φ) ^ 4)
/-- 3e. **(T2)** for small polymers. -/
def Spec3e : Prop := st_lvl0 fun E C => ∀ (s : Bool) (X : Finset E.Bk), Small E.G X → ∀ F : E.Fn, st_Reg F (st_sq X) → ∀ φ,
    E.Tp s (F - st_VX (st_LocX X F) (st_sites X)) φ ≤
      ENNReal.ofReal (C * (E.L : ℝ)⁻¹ ^ 5 * (1 + E.php s (st_sq X) φ) ^ 5) * ⨆ t : unitInterval, E.T' s F ((t : ℝ) • φ)
/-- 3f. **(T2)** for a site, at zero field: (sitecontr). For all pairs of scales `i, i+1` with a common `g`, as the induction in 2d needs.
(`0 < h'` is needed: for `h' = 0` the seminorm is 0 and the statement is false.) -/
def Spec3f : Prop := st_lvl0 fun E C => ∀ i : ℕ, i ≤ E.j → ∀ (x : E.Site) (F : E.Fn), st_Reg F (st_nb 15 (st_bk i x : st_Blk E.L E.N i)) →
    ∀ h h' : ℝ≥0, 0 < h → 0 < h' → (h' : ℝ) ≤ 2 / E.L * h →
    norm_T (st_Ph E.q E.N (i + 1) h') (st_oml x F) 0 ≤ ENNReal.ofReal (C * (E.L : ℝ)⁻¹ ^ 5) * norm_T (st_Ph E.q E.N i h) F 0
/-- 3j. Boundedness of `Loc_x` at one scale `i ≤ j+1`: coefficients, and `1 - Loc_x`. For 2d and 2g, where `Loc_x` acts on functions of the field
within one block length of the scale of the range. -/
def Spec3j : Prop := st_lvl0 fun E C => ∀ i : ℕ, i ≤ E.j + 1 → ∀ (x : E.Site) (F : E.Fn), st_Reg F (st_nb 15 (st_bk i x : st_Blk E.L E.N i)) →
    ∀ h : ℝ≥0, 0 < h → ∀ M : ℝ, 0 ≤ M → norm_T (st_Ph E.q E.N i h) F 0 ≤ ENNReal.ofReal M →
    (∀ S, st_fac S * (h : ℝ) ^ sY_deg S / ((E.L : ℝ) ^ i) ^ sY_dif S * ‖st_locx x F S‖ ≤ C * M) ∧
    norm_T (st_Ph E.q E.N i h) (st_oml x F) 0 ≤ ENNReal.ofReal (C * M)
/-- 3g. **(Qbd)** for `Q`: bounded and linear in `K`, and Lipschitz in `V` at fixed `K` (for `SpecT_dfV`). -/
def Spec3g : Prop := st_lvl1 fun E C => ∀ V : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V → ∀ K : E.Act, st_Adm K →
    ∀ M : ℝ, 0 ≤ M → st_nK E.q 1 E.g K ≤ ENNReal.ofReal M → E.nv false (st_Q E.w V K) ≤ C * M ∧
    (∀ V' : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V' →
      E.nv false (st_Q E.w V K - st_Q E.w V' K) ≤ C * M * E.nv false (V - V')) ∧
    ∀ (a : ℂ) (K' : E.Act), st_Adm K' → st_Q E.w V (a • K + K') = a • st_Q E.w V K + st_Q E.w V K'
open Classical in
/-- 3h. `J`: zero sum, dependence, and `‖J_b‖ ≤ C M` at `ℓ`, `C g⁻¹ M` at `𝔥`. -/
def Spec3h : Prop := st_lvl1 fun E C => ∀ V : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V → ∀ K : E.Act, st_Adm K →
    ∀ M : ℝ, 0 ≤ M → st_nK E.q 1 E.g K ≤ ENNReal.ofReal M → ∀ b : E.Bk,
    ∑ X ∈ univ.filter (fun X => Small E.G X ∧ b ∈ X), st_J E.w V K b X = 0 ∧
    ∀ X, Small E.G X → b ∈ X → st_Reg (st_J E.w V K b X) (st_nb 15 b) ∧ ∀ (s : Bool) φ,
      E.T' s (st_J E.w V K b X) φ ≤ ENNReal.ofReal (C * (if s then E.g⁻¹ else 1) * M * (1 + E.ph s (st_nb 15 b) φ) ^ 4)
/-- 3i. `Loc_X` commutes with the symmetries. -/
def Spec3i : Prop := ∀ E : st_Env, E.Ok → ∀ T : sY_Sym 4, st_pres E.L E.N E.j T → ∀ X : Finset E.Bk, Small E.G X → ∀ F F' : E.Fn,
    st_Germ F (st_sq X) → (∀ φ, F' φ = F fun x => φ (st_act T x)) → Small E.G (st_actX T X) ∧ st_Germ F' (st_sq (st_actX T X)) ∧
    st_SymV T (st_LocX X F) (st_LocX (st_actX T X) F')
end Rg
