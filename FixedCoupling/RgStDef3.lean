import FixedCoupling.RgStDef2
/-!
# Definitions for prop:step, part 3: covariances, norms of activities, symmetries, and THE STATEMENT

`st_PropStep` is prop:step for the actual map; its docstring says what is left out.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

/-! ### The actual covariances -/
/-- The cutoff of order `Nc` and its transform: `cov_cut_f0`. -/
noncomputable abbrev st_cuth (Nc : ℕ) : ℝ → ℝ := cov_spl (1 / (2 * Nc)) (Nc - 1)
/-- `Γ_{j+1}`: the part `σL^j/2 < t ≤ T` (`0 < t ≤ T` for `j = 0`) of the decomposition, `T ≤ L^{j+1}/2`. -/
noncomputable def st_Gam (Nc L N j : ℕ) (σ aD a T : ℝ) : st_Cov L N := mom_cov (st_cuth Nc) (cov_f0 Nc) L N j σ aD a T 1
/-- `w_j = ∑_{i<j} Γ_{i+1}`, the pieces with the full cuts `σL^{i+1}/2`. -/
noncomputable def st_wj (Nc L N j : ℕ) (σ aD a : ℝ) : st_Cov L N :=
  ∑ i ∈ range j, st_Gam Nc L N i σ aD a (cov_Tj L σ (i + 1))

/-! ### Field scales, regulators, norms -/
/-- The constants that do not change with the scale: `p, ℓ₀, k₀, κ₀, ϱ`. -/
structure st_Prm where
  P : ℕ
  l₀ : ℝ≥0
  k₀ : ℝ
  κ : ℝ
  ρ : ℝ
/-- `𝔥_j = k₀ g^{-1/4} L^{-j}`. -/
noncomputable def st_h (k₀ : ℝ) (L j : ℕ) (g : ℝ) : ℝ≥0 := (k₀ * g ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ j)⁻¹).toNNReal

variable {L N j : ℕ} [NeZero L]
/-- `‖·‖_{h,Φ}` at scale `j`. -/
noncomputable abbrev st_Ph (q : st_Prm) (N j : ℕ) (h : ℝ≥0) : Seminorm ℝ (st_Fld L N) := norm_Phi h ((L ^ j : ℕ) : ℝ≥0) q.P
/-- `G(X,φ)`. -/
noncomputable def st_RG (q : st_Prm) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) : ℝ :=
  norm_G (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16) X fun _ => φ
/-- `𝒢^{(γ)}(X,φ)`. -/
noncomputable def st_RcG (q : st_Prm) (g γ : ℝ) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) : ℝ :=
  norm_cG q.κ (st_h q.k₀ L j g) (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P st_bl (st_nb 16) st_cht γ X fun _ => φ
/-- `A^a(X)`. -/
noncomputable def st_A (q : st_Prm) (a : ℝ) (X : Finset (st_Blk L N j)) : ℝ := wt (st_G L N j) q.ρ X ^ a
/-- `‖K‖_ℓ`, with the weight `A^a`. -/
noncomputable def st_nl (q : st_Prm) (a : ℝ) (K : st_Act L N j) : ℝ≥0∞ :=
  ⨆ X, ⨆ _ : Conn (st_G L N j) X, ⨆ φ, norm_T (st_Ph q N j (mom_l q.l₀ L j)) (K X) φ / ENNReal.ofReal (st_A q a X * st_RG q X φ)
/-- `‖K‖_𝔥`, with the weight `A^a`. -/
noncomputable def st_nh (q : st_Prm) (a g : ℝ) (K : st_Act L N j) : ℝ≥0∞ :=
  ⨆ X, ⨆ _ : Conn (st_G L N j) X, ⨆ φ, norm_T (st_Ph q N j (st_h q.k₀ L j g)) (K X) φ / ENNReal.ofReal (st_A q a X * st_RcG q g 1 X φ)
/-- `‖K‖ = ‖K‖_ℓ + g^{9/4} ‖K‖_𝔥`; the norm of the text is `a = 1`. -/
noncomputable def st_nK (q : st_Prm) (a g : ℝ) (K : st_Act L N j) : ℝ≥0∞ :=
  st_nl q a K + ENNReal.ofReal (g ^ (9 / 4 : ℝ)) * st_nh q a g K
/-- The space of activities: on connected polymers smooth, even, depending on the field in `X^□`. -/
structure st_Adm (K : st_Act L N j) : Prop where
  smooth : ∀ X, Conn (st_G L N j) X → ContDiff ℝ ∞ (K X)
  even : ∀ X, Conn (st_G L N j) X → ∀ φ, K X (-φ) = K X φ
  dep : ∀ X, Conn (st_G L N j) X → norm_Dep (K X) (st_sq X)

/-! ### Lattice symmetries, as relations between an object and its image -/
/-- A signed permutation of the coordinates with a translation, on the torus. -/
def st_act {M : ℕ} (T : sY_Sym 4) (x : norm_Site 4 M) : norm_Site 4 M := fun i => (T.ε i : ZMod M) * x (T.σ.symm i) + (T.t i : ZMod M)
/-- `T` maps blocks of scale `j` to blocks. -/
def st_pres (L N j : ℕ) (T : sY_Sym 4) : Prop :=
  ∀ x y : norm_Site 4 (L ^ N), (st_bk j x : st_Blk L N j) = st_bk j y → (st_bk j (st_act T x) : st_Blk L N j) = st_bk j (st_act T y)
/-- The image of a polymer. -/
noncomputable def st_actX (T : sY_Sym 4) (X : Finset (st_Blk L N j)) : Finset (st_Blk L N j) :=
  (st_sites X).image fun x => st_bk j (st_act T x)
/-- `V'` is the image of `V`: `V'_{Tx}(φ) = V_x(φ∘T)`. -/
def st_SymV (T : sY_Sym 4) (V V' : st_Pot L N) : Prop := ∀ x S, V' (st_act T x) (T.lab S) = (T.sg S : ℂ) * V x S
/-- `K'` is the image of `K`: `K'(TX)(φ) = K(X)(φ∘T)`. -/
def st_SymK (T : sY_Sym 4) (K K' : st_Act L N j) : Prop :=
  ∀ X, Conn (st_G L N j) X → ∀ φ, K' (st_actX T X) φ = K X fun x => φ (st_act T x)

/-! ### The background -/
/-- The assumptions on the background, and the definition of `γ̄`. `r` is `8 C_RG`. -/
structure st_Bg (q : st_Prm) (g Cp r : ℝ) (w Γ : st_Cov L N) (V : st_Pot L N) (K : st_Act L N j) (γ : ℂ) : Prop where
  dom : st_DB j g 1 Cp V
  const : ∀ x y, V x = V y
  no_gv : ∀ x p, V x (gg p) = 0
  symV : ∀ T, st_pres L N j T → st_SymV T V V
  adm : st_Adm K
  symK : ∀ T, st_pres L N j T → st_SymK T K K
  small : st_nK q 1 g K ≤ ENNReal.ofReal (r * g ^ 3)
  gam : γ = st_U w Γ V (st_K0 K) 0 (gg ⟨(0, 0), le_rfl⟩)

/-- `U` is a potential of the symmetric class, and `γ` is its coefficient of `(∇φ)²`. -/
structure st_BgU (γ : ℂ) (U : st_Pot L N) : Prop where
  const : ∀ x, U x = U 0
  d1 : ∀ μ, U 0 (d1 μ) = 0
  off : ∀ p : sY_Pr 4, p.1.1 ≠ p.1.2 → U 0 (dd p) = 0 ∧ U 0 (gg p) = 0
  diag : ∀ p : sY_Pr 4, p.1.1 = p.1.2 → U 0 (gg p) = γ ∧ U 0 (dd p) = U 0 (dd ⟨(0, 0), le_rfl⟩)

/-! ### Derivatives -/
/-- The input displaced along `m` directions of potentials and `n` directions of activities, as a function of `m + n` complex numbers. -/
noncomputable def st_line {m n : ℕ} (F : st_Pot L N → st_Act L N j → ℂ) (V : st_Pot L N) (K : st_Act L N j)
    (dV : Fin m → st_Pot L N) (dK : Fin n → st_Act L N j) (z : Fin m ⊕ Fin n → ℂ) : ℂ :=
  F (V + ∑ i, z (.inl i) • dV i) (K + ∑ i, z (.inr i) • dK i)
/-- `D_V^m D_K^n F` at `(V,K)` in these directions. -/
noncomputable def st_der {m n : ℕ} (F : st_Pot L N → st_Act L N j → ℂ) (V : st_Pot L N) (K : st_Act L N j)
    (dV : Fin m → st_Pot L N) (dK : Fin n → st_Act L N j) : ℂ :=
  iteratedFDeriv ℂ (m + n) (st_line F V K dV dK) 0 fun k => Pi.single (finSumFinEquiv.symm k) 1

/-! ### The conclusions (i) to (v) -/
/-- Conclusions of prop:step for one input `(V,K)`. `CL = C_L`, `CR = C_RG`, `CB = C(B)`. -/
structure st_Concl (q : st_Prm) (g gp B Cp CL CR CB : ℝ) (Mc : ℕ → ℕ → ℝ) (w Γ : st_Cov L N) (γ : ℂ)
    (Vb : st_Pot L N) (Kb : st_Act L N j) (V : st_Pot L N) (K : st_Act L N j) : Prop where
  /-- The output is an activity of the space. -/
  adm : st_Adm (st_oK w Γ γ V K)
  /-- The map is defined: the integrals of Map 3 converge, for every `Y` (without this clause (i) could hold between values of
  divergent integrals, which Lean sets to 0). -/
  intK : ∀ (Y : Finset (st_Blk L N j)) (φ : st_Fld L N), Integrable (fun ζ => circ (st_G L N j)
    (fun b => st_I w (st_Vh w V (st_K0 K)) b (φ + WithLp.ofLp ζ) - st_It w Γ V (st_K0 K) b φ)
    (fun Z => st_K2 w V (st_K0 K) Z (φ + WithLp.ofLp ζ)) Y) (st_P Γ)
  /-- The integral on the left of (i) converges. -/
  intZ : (j = 0 → K = 0) → ∀ φ : st_Fld L N, Integrable (fun ζ => st_Z w V K (φ + WithLp.ofLp ζ)) (st_P Γ)
  /-- (i), for `j = 0` with `K = 0` only. -/
  exact : (j = 0 → K = 0) → ∀ φ, st_E Γ (st_Z w V K) φ =
    Complex.exp (-∑ x, st_oU w Γ V K x) * st_Z (w + Γ) (st_oV w Γ γ V K) (st_oK w Γ γ V K) φ
  /-- (ii), the bound of `K₊`. -/
  bdK : st_nK q 1 gp (st_oK w Γ γ V K) ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * gp ^ 3)
  /-- (ii), the bound of `V₊`. -/
  bdV : st_nV j (mom_l q.l₀ L j) (st_drop (st_oV w Γ γ V K - st_EV Γ V)) ≤ CL * ((1 + B) ^ 2 * g ^ 2 + (st_nK q 1 g K).toReal)
  /-- (ii), analyticity and derivatives. The derivative is again an activity, in particular smooth in the field; without that the
  Taylor norm would not test all orders. -/
  bdD : ∀ (m n : ℕ) (dV : Fin m → st_Pot L N) (dK : Fin n → st_Act L N j), (∀ i, st_nV j (mom_l q.l₀ L j) (dV i) ≤ 1) →
    (∀ i, st_Adm (dK i)) → (∀ i, st_nK q 1 g (dK i) ≤ 1) →
    (∀ X, Conn (st_G L N (j + 1)) X → ∀ φ, AnalyticAt ℂ (st_line (fun V K => st_oK w Γ γ V K X φ) V K dV dK) 0) ∧
    st_Adm (fun X φ => st_der (fun V K => st_oK w Γ γ V K X φ) V K dV dK) ∧
    st_nK q 1 gp (fun X φ => st_der (fun V K => st_oK w Γ γ V K X φ) V K dV dK) ≤ ENNReal.ofReal
      (if n = 0 then Mc m n * (1 + B) ^ 3 * g ^ (3 - m : ℝ) else Mc m n * g ^ (-m - 9 / 4 * (n - 1) : ℝ))
  /-- (ii), the contraction. (That this derivative is smooth is `bdD` with `m = 0`, `n = 1`.) -/
  contr : ∀ dK : st_Act L N j, st_Adm dK → st_nK q 1 g dK ≤ 1 →
    st_nK q 1 gp (fun X φ => st_der (m := 0) (n := 1) (fun V K => st_oK w Γ γ V K X φ) V K (fun _ => 0) (fun _ => dK))
      ≤ ENNReal.ofReal (1 / 32 * (L : ℝ) ^ (-1 / 2 : ℝ))
  /-- (iii). -/
  Wl : ∀ b : st_Blk L N j, norm_T (st_Ph q N j (mom_l q.l₀ L j)) (st_WB w V b) 0 ≤ ENNReal.ofReal (CL * (1 + B) ^ 2 * g ^ 2)
  Wh : ∀ b : st_Blk L N j, norm_T (st_Ph q N j (st_h q.k₀ L j g)) (st_WB w V b) 0 ≤
    ENNReal.ofReal (CL * (1 + B ^ 2 * g) * g ^ (1 / 2 : ℝ))
  /-- (iv), locality of `δu` and `V₊`: four blocks of scale `j+1`. -/
  locV : ∀ V' K', st_DB j g B Cp V' → st_Adm K' → st_nK q 1 g K' ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3) →
    ∀ B₀ : st_Blk L N (j + 1), (∀ x ∈ st_nb 4 B₀, V x = V' x) →
    (∀ Z, Conn (st_G L N j) Z → (st_sites Z : Set _) ⊆ st_nb 4 B₀ → K Z = K' Z) →
    ∀ x ∈ st_bl B₀, st_oU w Γ V K x = st_oU w Γ V' K' x ∧ st_oV w Γ γ V K x = st_oV w Γ γ V' K' x
  /-- (iv), locality of `K₊`. -/
  locK : ∀ V' K', st_DB j g B Cp V' → st_Adm K' → st_nK q 1 g K' ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3) →
    ∀ X, Conn (st_G L N (j + 1)) X → (∀ x ∈ norm_nbU (st_nb 4) X, V x = V' x) →
    (∀ Z, Conn (st_G L N j) Z → (st_sites Z : Set _) ⊆ norm_nbU (st_nb 4) X → K Z = K' Z) →
    st_oK w Γ γ V K X = st_oK w Γ γ V' K' X
  /-- (iv), symmetry. -/
  sym : ∀ T, st_pres L N j T → st_pres L N (j + 1) T → ∀ V' K', st_SymV T V V' → st_SymK T K K' → st_Adm K' →
    (∀ x, st_oU w Γ V' K' (st_act T x) = st_oU w Γ V K x) ∧ st_SymV T (st_oV w Γ γ V K) (st_oV w Γ γ V' K') ∧
    st_SymK T (st_oK w Γ γ V K) (st_oK w Γ γ V' K')
  /-- (iv), on the background: `U` has constant coefficients, no `φ D_μ φ`, and its terms with two derivatives are
  `y φΔφ + γ̄ (∇φ)²`. -/
  bg : st_BgU γ (st_U w Γ Vb (st_K0 Kb))
  /-- So `V₊` has the coefficients of `φ⁴`, `φ²` of `U`, and `y - γ̄` at `φΔφ`, and no other term. -/
  bgV : ∀ x, st_oV w Γ γ Vb Kb x = fun S => match S with
    | four => st_U w Γ Vb (st_K0 Kb) 0 four | two => st_U w Γ Vb (st_K0 Kb) 0 two
    | dd p => if p.1.1 = p.1.2 then st_U w Γ Vb (st_K0 Kb) 0 (dd ⟨(0, 0), le_rfl⟩) - γ else 0 | _ => 0
  /-- (v). -/
  dfK : st_nK q 1 gp (st_oK w Γ γ V K - st_oK w Γ γ Vb Kb) ≤
    ENNReal.ofReal (1 / 2) * st_nK q 1 g (K - Kb) + ENNReal.ofReal (CB * g ^ 2 * st_nV j (mom_l q.l₀ L j) (V - Vb))
  dfV : st_nV j (mom_l q.l₀ L j) (st_drop (st_oV w Γ γ V K - st_oV w Γ γ Vb Kb - st_EV Γ (V - Vb))) ≤
    CB * (g * st_nV j (mom_l q.l₀ L j) (V - Vb) + st_nV j (mom_l q.l₀ L j) (V - Vb) ^ 2 + (st_nK q 1 g (K - Kb)).toReal)

/-- **Proposition `prop:step`**, for the actual map, WITHOUT one sentence of (iv): that on the symmetric background the map is the map
of [P] with two changes. The map of [P] is not defined in Lean; `bg`, `bgV` state the form of `U` and `V₊` there instead. Order of the constants: `p`, the cutoff, `k₀`, `κ₀`, then `L`, `ℓ₀`, `C_D'`, `ϱ`,
then `C_L`, `C_RG`, `M_{p,q}`, then `B`, then `g_*` and `C(B)`; all before `N`, `j`, the covariance, `g`, `g₊`, the background, `V`, `K`. -/
def st_PropStep : Prop :=
  ∀ P : ℕ, 3 ≤ P → ∀ Nc : ℕ, 2 * P + 15 ≤ 2 * Nc → ∀ k₀ : ℝ, 0 < k₀ → k₀ ≤ 1 → ∃ κs : ℝ, 0 < κs ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κs →
  ∃ Ls : ℕ, ∀ (L : ℕ) [NeZero L], Ls ≤ L → ∀ l₀ : ℝ≥0, (L : ℝ) ^ (2 * P + 9) ≤ l₀ → ∀ Cp : ℝ, 1 ≤ Cp →
  ∃ ρs : ℝ, 0 < ρs ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρs → ∃ CL CR : ℝ, 0 < CL ∧ 0 < CR ∧ ∃ Mc : ℕ → ℕ → ℝ, ∀ B : ℝ, 1 ≤ B →
  ∃ gs CB : ℝ, 0 < gs ∧ 0 < CB ∧ ∀ (N j : ℕ) (σ aD a T : ℝ), mom_Scale P L N j j σ aD a T 1 →
  ∀ g gp : ℝ, 0 < g → g ≤ gs → g / 2 ≤ gp → gp ≤ 2 * g →
  ∀ (Vb : st_Pot L N) (Kb : st_Act L N j) (γ : ℂ),
    st_Bg ⟨P, l₀, k₀, κ, ρ⟩ g Cp (8 * CR) (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) Vb Kb γ →
  ∀ (V : st_Pot L N) (K : st_Act L N j), st_DB j g B Cp V → st_Adm K →
    st_nK ⟨P, l₀, k₀, κ, ρ⟩ 1 g K ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3) →
    st_Concl ⟨P, l₀, k₀, κ, ρ⟩ g gp B Cp CL CR CB Mc (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ Vb Kb V K
end Rg
