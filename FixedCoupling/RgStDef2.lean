import FixedCoupling.RgStDef
/-!
# Definitions for prop:step, part 2: the functionals `W, P, Q`, the six maps, the output `(δu, V₊, K₊)`

All maps take two arbitrary matrices `w`, `Γ` (the covariance integrated so far, and that of the step) and the number `γ` (the
background's `γ̄`). The actual matrices are in part 3. `w + Γ` plays the role of `w` at the next scale.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Rg
open sY_Idx
variable {L N j : ℕ} [NeZero L]

/-! ### `W`, `P`, `E θ V`, `I`, `Q`, `V̂`, `U` -/
/-- The bilinear form `W(A_x, A'(Λ)) = ½ (1-Loc_x) F_w[A_x; A'(Λ)]`. -/
noncomputable def st_Wb (w : st_Cov L N) (A A' : st_Pot L N) (x : norm_Site 4 (L ^ N)) : st_Fn L N :=
  (1 / 2 : ℂ) • st_oml x (st_FC w (st_Vx A x) (st_VX A' univ))
/-- `W_V(x)`. -/
noncomputable def st_W (w : st_Cov L N) (V : st_Pot L N) (x : norm_Site 4 (L ^ N)) : st_Fn L N := st_Wb w V V x
/-- `W_V(b)`, for a block of ANY scale `j`. -/
noncomputable def st_WB (w : st_Cov L N) (V : st_Pot L N) (b : st_Blk L N j) : st_Fn L N := ∑ x ∈ st_bl b, st_W w V x
/-- `I(b) = e^{-V(b)} (1 + W_V(b))`. -/
noncomputable def st_I (w : st_Cov L N) (V : st_Pot L N) (b : st_Blk L N j) : st_Fn L N :=
  fun φ => Complex.exp (-st_Vb V b φ) * (1 + st_WB w V b φ)
/-- `E₊θV` as a potential: the coefficients of `E₊θV_x`, read off with `Loc_x` (which is the identity on the span). -/
noncomputable def st_EV (Γ : st_Cov L N) (V : st_Pot L N) : st_Pot L N := fun x => st_locx x (st_E Γ (st_Vx V x))
/-- `P(A,A')`, the bilinear form of `P_V`, as a potential. -/
noncomputable def st_PPb (w Γ : st_Cov L N) (A A' : st_Pot L N) : st_Pot L N :=
  fun x => st_locx x (st_E Γ (st_Wb w A A' x) + (1 / 2 : ℂ) • st_Cv Γ (st_Vx A x) (st_VX A' univ))
/-- `P_V`. -/
noncomputable def st_PP (w Γ : st_Cov L N) (V : st_Pot L N) : st_Pot L N := st_PPb w Γ V V
/-- `K / I` on `X`: `K(X) / I^X`. Only its germ at zero field is used. -/
noncomputable def st_KI (w : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) (X : Finset (st_Blk L N j)) : st_Fn L N :=
  fun φ => K X φ / ∏ b ∈ X, st_I w V b φ
open Classical in
/-- `Q = ∑_{X small} Loc_X (K/I)`. -/
noncomputable def st_Q (w : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) : st_Pot L N :=
  ∑ X ∈ univ.filter (Small (st_G L N j)), st_LocX X (st_KI w V K X)
/-- `V̂ = V - Q`. -/
noncomputable def st_Vh (w : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) : st_Pot L N := V - st_Q w V K
/-- `U = E₊θV̂ - P_V̂`. -/
noncomputable def st_U (w Γ : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) : st_Pot L N :=
  st_EV Γ (st_Vh w V K) - st_PP w Γ (st_Vh w V K)

/-! ### The six maps, generic in their inputs -/
open Classical in
/-- `J_b(X)` of Map 1. -/
noncomputable def st_J (w : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) (b : st_Blk L N j)
    (X : Finset (st_Blk L N j)) : st_Fn L N :=
  if X = {b} then -∑ X' ∈ univ.filter (fun X' => Small (st_G L N j) X' ∧ b ∈ X' ∧ X' ≠ {b}), st_Vb (st_LocX X' (st_KI w V K X')) b
  else if Small (st_G L N j) X ∧ b ∈ X then st_Vb (st_LocX X (st_KI w V K X)) b else 0
/-- Map 1. -/
noncomputable def st_K1 (w : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) : st_Act L N j :=
  alg_Rp (st_G L N j) (Small (st_G L N j)) univ (st_I w V) K (st_J w V K)
/-- Map 2. -/
noncomputable def st_K2 (w : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) : st_Act L N j :=
  circ (st_G L N j) (fun b => st_I w V b - st_I w (st_Vh w V K) b) (st_K1 w V K)
/-- Map 3 for given `Ĩ`, `Î`, `K₂`: `∑_{Ȳ=X} Ĩ^{X∖Y} E₊[((θÎ-Ĩ) ∘ θK₂)(Y)]`. `Ĩ` is taken at `φ`, the rest at `φ+ζ`. -/
noncomputable def st_M3 (Γ : st_Cov L N) (It Ih : st_Blk L N j → st_Fn L N) (K : st_Act L N j) : st_Act L N (j + 1) :=
  fun X φ => ∑ Y ∈ univ.filter (fun Y : Finset (st_Blk L N j) => Y.image st_up = X), (∏ b ∈ st_pre X \ Y, It b φ) *
    ∫ ζ, circ (st_G L N j) (fun b => Ih b (φ + WithLp.ofLp ζ) - It b φ) (fun Z => K Z (φ + WithLp.ofLp ζ)) Y ∂(st_P Γ)
/-- `Ĩ(b)`: `U` and `W₊[U]`, on blocks of scale `j`. -/
noncomputable def st_It (w Γ : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) (b : st_Blk L N j) : st_Fn L N :=
  st_I (w + Γ) (st_U w Γ V K) b
/-- Map 3. -/
noncomputable def st_K3 (w Γ : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) : st_Act L N (j + 1) :=
  st_M3 Γ (st_It w Γ V K) (st_I w (st_Vh w V K)) (st_K2 w V K)
/-- `ϖ_B(X)` for a potential `V` (which is `V̂`). Zero unless `X = {B}`, or `X = {B,B'}` with `B'` touching `B`. -/
noncomputable def st_vpi (Γ : st_Cov L N) (V : st_Pot L N) (B : st_Blk L N (j + 1)) (X : Finset (st_Blk L N (j + 1))) : st_Fn L N :=
  open Classical in
  if X = {B} then -((1 / 2 : ℂ) • st_Cv Γ (st_Vb V B) (st_VX V (univ \ st_bl B)))
  else if Conn (st_G L N (j + 1)) X ∧ X.card = 2 ∧ B ∈ X then
    (1 / 2 : ℂ) • st_Cv Γ (st_Vb V B) (st_VX V (st_sites (X.erase B))) else 0
/-- `Ĩ^B = ∏_{b ⊂ B} Ĩ(b)`. -/
noncomputable def st_ItB (w Γ : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) (B : st_Blk L N (j + 1)) : st_Fn L N :=
  ∏ b ∈ st_pre {B}, st_It w Γ V K b
/-- Map 4. -/
noncomputable def st_K4 (w Γ : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) : st_Act L N (j + 1) :=
  alg_Rp (st_G L N (j + 1)) (Small (st_G L N (j + 1))) univ (st_ItB w Γ V K) (st_K3 w Γ V K) (st_vpi Γ (st_Vh w V K))
/-- Map 5; `I⁺(B)` is `st_I (w+Γ) U B` with a block `B` of scale `j+1`. -/
noncomputable def st_K5 (w Γ : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) : st_Act L N (j + 1) :=
  circ (st_G L N (j + 1)) (fun B => st_ItB w Γ V K B - st_I (w + Γ) (st_U w Γ V K) B) (st_K4 w Γ V K)
/-- `γ N`, `N_x = ∑_μ (g_{μμ} + φ Δ_μ φ)`, as a potential. -/
def st_gN (γ : ℂ) : st_Pot L N := fun _ S => match S with
  | dd p => if p.1.1 = p.1.2 then γ else 0
  | gg p => if p.1.1 = p.1.2 then γ else 0
  | _ => 0
/-- The constant part of a potential. -/
def st_cst (V : st_Pot L N) : st_Pot L N := fun x S => if S = one then V x one else 0
/-- `δu(x)`. -/
noncomputable def st_du (w Γ : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) (x : norm_Site 4 (L ^ N)) : ℂ := st_U w Γ V K x one
/-- `V₊ = U - δu - γ N`. -/
noncomputable def st_Vp (w Γ : st_Cov L N) (γ : ℂ) (V : st_Pot L N) (K : st_Act L N j) : st_Pot L N :=
  st_U w Γ V K - st_cst (st_U w Γ V K) - st_gN γ
/-- `K̃(X) = e^{(δu+γN)(X)} K⁽⁵⁾(X)`. -/
noncomputable def st_Kt (w Γ : st_Cov L N) (γ : ℂ) (V : st_Pot L N) (K : st_Act L N j) : st_Act L N (j + 1) :=
  fun X φ => Complex.exp (st_VX (st_cst (st_U w Γ V K) + st_gN γ) (st_sites X) φ) * st_K5 w Γ V K X φ
/-- `D(B) = e^{-V₊(B)} (W₊[U] - W₊[V₊])(B)`. -/
noncomputable def st_DD (w Γ : st_Cov L N) (γ : ℂ) (V : st_Pot L N) (K : st_Act L N j) (B : st_Blk L N (j + 1)) : st_Fn L N :=
  fun φ => Complex.exp (-st_Vb (st_Vp w Γ γ V K) B φ) * (st_WB (w + Γ) (st_U w Γ V K) B φ - st_WB (w + Γ) (st_Vp w Γ γ V K) B φ)
/-- `K₊ = D ∘₊ K̃`. -/
noncomputable def st_Kp (w Γ : st_Cov L N) (γ : ℂ) (V : st_Pot L N) (K : st_Act L N j) : st_Act L N (j + 1) :=
  circ (st_G L N (j + 1)) (st_DD w Γ γ V K) (st_Kt w Γ γ V K)

/-! ### The map of the proposition -/
/-- At scale `0` the activity is replaced by `0`. -/
def st_K0 (K : st_Act L N j) : st_Act L N j := if j = 0 then 0 else K
/-- `δu` of the step. -/
noncomputable def st_oU (w Γ : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) : norm_Site 4 (L ^ N) → ℂ := st_du w Γ V (st_K0 K)
/-- `V₊` of the step. -/
noncomputable def st_oV (w Γ : st_Cov L N) (γ : ℂ) (V : st_Pot L N) (K : st_Act L N j) : st_Pot L N := st_Vp w Γ γ V (st_K0 K)
/-- `K₊` of the step. -/
noncomputable def st_oK (w Γ : st_Cov L N) (γ : ℂ) (V : st_Pot L N) (K : st_Act L N j) : st_Act L N (j + 1) := st_Kp w Γ γ V (st_K0 K)
/-- `(I ∘ K)(Λ)`. -/
noncomputable def st_Z (w : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) : st_Fn L N := circ (st_G L N j) (st_I w V) K univ
end Rg
