import FixedCoupling.RgStComp
/-!
# The common quantifier frame, the parameters of the flow, and prop:flow as a statement

Definitions and statements only. Every `def ... : Prop` is a statement; the theorems proved here are the rules for the frame.

Order of the constants, for all parts:
`P, Nc, k₀ | κ₀ | L | ℓ₀ | C_D' ≥ C_s | ϱ | C_RG ≥ C_r | C_L, C_c, M_{m,n}` (any constants with `fl_StepOK`) `|` constants of the theorem `| N, j, ...`.
* `fl_Pre Φ`: "for every large `C_RG` there are the other constants with `Φ`";
* `fl_Pre2 Φ`: "`Φ` holds for ALL constants with `fl_StepOK`, beyond thresholds of its own". All theorems of all parts have this form;
* `fl_and`: two theorems of this form hold together; `fl_use`: with `fl_StepEx` they hold for common constants; `fl_ex`: the constants chosen.

Units: LATTICE units. `L^j` is the block side at scale `j`; `s` is the lattice spacing in macroscopic units, `1/Λ₀ = s L^J`. The lump is a function
`t` on the sites.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
namespace Rg
open sY_Idx

/-! ## 0. Parameters, covariances, the three flows -/
/-- Everything that does not change with the scale. `J` is the scale where the flow stops. -/
structure fl_Par where
  (Nc L N J : ℕ)
  ne : NeZero L
  q : st_Prm
  (Cp σ aD a : ℝ)
attribute [instance] fl_Par.ne

namespace fl_Par
variable (E : fl_Par)
abbrev Site := norm_Site 4 (E.L ^ E.N)
abbrev Fld := st_Fld E.L E.N
abbrev Pot := st_Pot E.L E.N
abbrev Act (j : ℕ) := st_Act E.L E.N j
abbrev Blk (j : ℕ) := st_Blk E.L E.N j
/-- `w_j`, the covariance integrated before scale `j`. -/
noncomputable def w (j : ℕ) : st_Cov E.L E.N := st_wj E.Nc E.L E.N j E.σ E.aD E.a
/-- `Γ_{j+1}`, with the full cut `σ L^{j+1}/2`. -/
noncomputable def Γ (j : ℕ) : st_Cov E.L E.N := st_Gam E.Nc E.L E.N j E.σ E.aD E.a (cov_Tj E.L E.σ (j + 1))
/-- `ℓ_j`. -/
noncomputable def ℓ (j : ℕ) : ℝ≥0 := mom_l E.q.l₀ E.L j
/-- The Taylor norm at `ℓ_j`. -/
noncomputable def T (j : ℕ) (F : st_Fn E.L E.N) (φ : E.Fld) : ℝ≥0∞ := norm_T (st_Ph E.q E.N j (E.ℓ j)) F φ
/-- The Taylor norm at `𝔥_j`. -/
noncomputable def Th (j : ℕ) (g : ℝ) (F : st_Fn E.L E.N) (φ : E.Fld) : ℝ≥0∞ := norm_T (st_Ph E.q E.N j (st_h E.q.k₀ E.L j g)) F φ
/-- `ξ_b`, with the extra layer `b^{□,1}`. -/
noncomputable def ξ {j : ℕ} (b : E.Blk j) (φ : E.Fld) : ℝ := norm_PhiY (E.ℓ j) ((E.L ^ j : ℕ) : ℝ≥0) E.q.P (st_nb 16 b) φ
/-- `D_b`: the same modulo affine functions. -/
noncomputable def D {j : ℕ} (b : E.Blk j) (φ : E.Fld) : ℝ :=
  norm_PhiA (E.ℓ j) ((E.L ^ j : ℕ) : ℝ≥0) E.q.P (st_nb 16 b) (st_cht b) φ
/-- `ξ_X`, on `X^□`. -/
noncomputable def ξX {j : ℕ} (X : Finset (E.Blk j)) (φ : E.Fld) : ℝ := norm_PhiY (E.ℓ j) ((E.L ^ j : ℕ) : ℝ≥0) E.q.P (st_sq X) φ
/-- The conditions of prop:step at every scale up to `J`. -/
structure Ok : Prop where
  sc : ∀ j ≤ E.J, mom_Scale E.q.P E.L E.N j j E.σ E.aD E.a (cov_Tj E.L E.σ (j + 1)) 1

/-- The flow from `(V₀, 0)`, with the counterterms `γ̄` of the background. -/
noncomputable def flow (γ : ℕ → ℂ) (V₀ : E.Pot) : ∀ j, E.Pot × E.Act j
  | 0 => (V₀, 0)
  | j + 1 => (st_oV (E.w j) (E.Γ j) (γ j) (flow γ V₀ j).1 (flow γ V₀ j).2, st_oK (E.w j) (E.Γ j) (γ j) (flow γ V₀ j).1 (flow γ V₀ j).2)

/-- `D(V₊,K₊)` at `(V,K)` in the direction `(v,k)`. -/
noncomputable def dstep (j : ℕ) (γ : ℂ) (V : E.Pot) (K : E.Act j) (v : E.Pot) (k : E.Act j) : E.Pot × E.Act (j + 1) :=
  (fun x S => st_der (m := 1) (n := 0) (fun V K => st_oV (E.w j) (E.Γ j) γ V K x S) V K (fun _ => v) (fun _ => 0) +
      st_der (m := 0) (n := 1) (fun V K => st_oV (E.w j) (E.Γ j) γ V K x S) V K (fun _ => 0) (fun _ => k),
   fun X φ => st_der (m := 1) (n := 0) (fun V K => st_oK (E.w j) (E.Γ j) γ V K X φ) V K (fun _ => v) (fun _ => 0) +
      st_der (m := 0) (n := 1) (fun V K => st_oK (E.w j) (E.Γ j) γ V K X φ) V K (fun _ => 0) (fun _ => k))

/-- The initial direction `½ φ²` at every site. -/
noncomputable def v0 : E.Pot := fun _ S => if S = two then 1 / 2 else 0
/-- The linear flow `(v_j, k_j)` along the background: it defines `∏_{l<j} m_l` and the activities `k_j` of the text. -/
noncomputable def lin (γ : ℕ → ℂ) (Vb : ℕ → E.Pot) (Kb : ∀ j, E.Act j) : ∀ j, E.Pot × E.Act j
  | 0 => (E.v0, 0)
  | j + 1 => E.dstep j (γ j) (Vb j) (Kb j) (lin γ Vb Kb j).1 (lin γ Vb Kb j).2
/-- `p_j = ∏_{l<j} m_l`: twice the coefficient of `φ²` in `v_j`. -/
noncomputable def p (γ : ℕ → ℂ) (Vb : ℕ → E.Pot) (Kb : ∀ j, E.Act j) (j : ℕ) : ℝ := (2 * (E.lin γ Vb Kb j).1 0 two).re
end fl_Par

/-! ## 1. Input: the step, with one new clause (package F1) -/
/-- NEW clause, not in `st_Concl`: `V₊` minus its linear part at the background is of second order. `dfV` gives only a relative error
`O(g)` per step, and `∑ g_l` diverges. `K` with `K = 0` at `j = 0`. -/
def fl_QuadV {L N j : ℕ} [NeZero L] (q : st_Prm) (g C : ℝ) (w Γ : st_Cov L N) (γ : ℂ) (Vb : st_Pot L N) (Kb : st_Act L N j)
    (V : st_Pot L N) (K : st_Act L N j) : Prop :=
  st_nV j (mom_l q.l₀ L j) (st_drop fun x S => st_oV w Γ γ V K x S - st_oV w Γ γ Vb Kb x S -
      (st_der (m := 1) (n := 0) (fun V K => st_oV w Γ γ V K x S) Vb Kb (fun _ => V - Vb) (fun _ => 0) +
        st_der (m := 0) (n := 1) (fun V K => st_oV w Γ γ V K x S) Vb Kb (fun _ => 0) (fun _ => K - Kb)))
    ≤ C * (st_nV j (mom_l q.l₀ L j) (V - Vb) ^ 2 + st_nV j (mom_l q.l₀ L j) (V - Vb) * (st_nK q 1 g (K - Kb)).toReal +
        (st_nK q 1 g (K - Kb)).toReal ^ 2)

/-- "`CL, CR, Cc, Mc` are constants for which prop:step, its companions and the new clause hold." All later parts should take this as
hypothesis, so that they share `C_RG`. -/
def fl_StepOK (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CL CR Cc : ℝ) (Mc : ℕ → ℕ → ℝ) : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ gs CB : ℝ, 0 < gs ∧ 0 < CB ∧ ∀ (N j : ℕ) (σ aD a T : ℝ), mom_Scale q.P L N j j σ aD a T 1 →
  ∀ g gp : ℝ, 0 < g → g ≤ gs → g / 2 ≤ gp → gp ≤ 2 * g → ∀ (Vb : st_Pot L N) (Kb : st_Act L N j) (γ : ℂ),
    st_Bg q g Cp (8 * CR) (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) Vb Kb γ →
  ∀ (V : st_Pot L N) (K : st_Act L N j), st_DB j g B Cp V → st_Adm K → st_nK q 1 g K ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3) →
    st_Concl q g gp B Cp CL CR CB Mc (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ Vb Kb V K ∧
    st_Comp q g gp B Cc (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ V K ∧
    fl_QuadV q g CB (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ Vb Kb V K

/-! ## 2. The frame -/
/-- `Φ` holds for every large `C_RG`, with suitable `C_L`, `C_c`, `M_{m,n}`. -/
def fl_Pre (Φ : ∀ (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CL CR Cc : ℝ) (Mc : ℕ → ℕ → ℝ), Prop) : Prop :=
  ∀ P : ℕ, 3 ≤ P → ∀ Nc : ℕ, 2 * P + 15 ≤ 2 * Nc → ∀ k₀ : ℝ, 0 < k₀ → k₀ ≤ 1 → ∃ κs : ℝ, 0 < κs ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κs →
  ∃ Ls : ℕ, ∀ (L : ℕ) [NeZero L], Ls ≤ L → ∀ l₀ : ℝ≥0, (L : ℝ) ^ (2 * P + 9) ≤ l₀ → ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ Cp : ℝ, Cs ≤ Cp →
  ∃ ρs : ℝ, 0 < ρs ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρs → ∃ Cr : ℝ, 0 < Cr ∧ ∀ CR : ℝ, Cr ≤ CR → ∃ CL Cc : ℝ, 0 < CL ∧ 0 < Cc ∧ ∃ Mc : ℕ → ℕ → ℝ,
    Φ Nc L ⟨P, l₀, k₀, κ, ρ⟩ Cp CL CR Cc Mc

/-- `Φ` holds for ALL constants with `fl_StepOK`, once `κ₀, L, C_D', ϱ, C_RG` are beyond thresholds of its own. -/
def fl_Pre2 (Φ : ∀ (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CL CR Cc : ℝ) (Mc : ℕ → ℕ → ℝ), Prop) : Prop :=
  ∀ P : ℕ, 3 ≤ P → ∀ Nc : ℕ, 2 * P + 15 ≤ 2 * Nc → ∀ k₀ : ℝ, 0 < k₀ → k₀ ≤ 1 → ∃ κs : ℝ, 0 < κs ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κs →
  ∃ Ls : ℕ, ∀ (L : ℕ) [NeZero L], Ls ≤ L → ∀ l₀ : ℝ≥0, (L : ℝ) ^ (2 * P + 9) ≤ l₀ → ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ Cp : ℝ, Cs ≤ Cp →
  ∃ ρs : ℝ, 0 < ρs ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρs → ∃ Cr : ℝ, 0 < Cr ∧ ∀ CL CR Cc : ℝ, 0 < CL → Cr ≤ CR → 0 < Cc → ∀ Mc : ℕ → ℕ → ℝ,
    fl_StepOK Nc L ⟨P, l₀, k₀, κ, ρ⟩ Cp CL CR Cc Mc → Φ Nc L ⟨P, l₀, k₀, κ, ρ⟩ Cp CL CR Cc Mc

/-- **prop:step with its companions and the new clause, for every large `C_RG`** (statement). It is stronger than `st_propStep_comp`, which gives
one `C_RG`. The specifications allow it: `SpecT_bdK` holds for every number `≥ 32 C`, `st_comp` for every positive number. -/
def fl_StepEx : Prop := fl_Pre fun Nc L _ q Cp CL CR Cc Mc => fl_StepOK Nc L q Cp CL CR Cc Mc

section rules
variable {Φ Ψ : ∀ (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CL CR Cc : ℝ) (Mc : ℕ → ℕ → ℝ), Prop}

/-- Any number of theorems of this form hold together. -/
theorem fl_and (h : fl_Pre2 Φ) (h' : fl_Pre2 Ψ) : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => Φ Nc L q Cp CL CR Cc Mc ∧ Ψ Nc L q Cp CL CR Cc Mc := by
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κa, a1, S⟩ := h P hP Nc hNc k₀ hk hk1
  obtain ⟨κb, b1, R⟩ := h' P hP Nc hNc k₀ hk hk1
  refine ⟨min κa κb, lt_min a1 b1, fun κ hκ hκ' => ?_⟩
  obtain ⟨La, S⟩ := S κ hκ (hκ'.trans (min_le_left _ _))
  obtain ⟨Lb, R⟩ := R κ hκ (hκ'.trans (min_le_right _ _))
  refine ⟨max La Lb, fun L _ hL l₀ hl₀ => ?_⟩
  obtain ⟨Ca, a2, S⟩ := S L ((le_max_left _ _).trans hL) l₀ hl₀
  obtain ⟨Cb, b2, R⟩ := R L ((le_max_right _ _).trans hL) l₀ hl₀
  refine ⟨max Ca Cb, a2.trans (le_max_left _ _), fun Cp hCp => ?_⟩
  obtain ⟨ρa, a3, S⟩ := S Cp ((le_max_left _ _).trans hCp)
  obtain ⟨ρb, b3, R⟩ := R Cp ((le_max_right _ _).trans hCp)
  refine ⟨min ρa ρb, lt_min a3 b3, fun ρ hρ hρ' => ?_⟩
  obtain ⟨ra, a4, S⟩ := S ρ hρ (hρ'.trans (min_le_left _ _))
  obtain ⟨rb, b4, R⟩ := R ρ hρ (hρ'.trans (min_le_right _ _))
  exact ⟨max ra rb, lt_max_of_lt_left a4, fun CL CR Cc c1 c2 c3 Mc H =>
    ⟨S CL CR Cc c1 ((le_max_left _ _).trans c2) c3 Mc H, R CL CR Cc c1 ((le_max_right _ _).trans c2) c3 Mc H⟩⟩

/-- Weakening; the implication may use the step and the signs and sizes of the constants. -/
theorem fl_mono (h : fl_Pre2 Φ) (H : ∀ (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CL CR Cc : ℝ) (Mc : ℕ → ℕ → ℝ), 1 ≤ Cp → 0 < CL → 0 < CR → 0 < Cc →
    fl_StepOK Nc L q Cp CL CR Cc Mc → Φ Nc L q Cp CL CR Cc Mc → Ψ Nc L q Cp CL CR Cc Mc) : fl_Pre2 Ψ := by
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κa, a1, S⟩ := h P hP Nc hNc k₀ hk hk1
  refine ⟨κa, a1, fun κ hκ hκ' => ?_⟩
  obtain ⟨La, S⟩ := S κ hκ hκ'
  refine ⟨La, fun L _ hL l₀ hl₀ => ?_⟩
  obtain ⟨Ca, a2, S⟩ := S L hL l₀ hl₀
  refine ⟨Ca, a2, fun Cp hCp => ?_⟩
  obtain ⟨ρa, a3, S⟩ := S Cp hCp
  refine ⟨ρa, a3, fun ρ hρ hρ' => ?_⟩
  obtain ⟨ra, a4, S⟩ := S ρ hρ hρ'
  exact ⟨ra, a4, fun CL CR Cc c1 c2 c3 Mc h' => H _ _ _ _ _ _ _ _ (a2.trans hCp) c1 (a4.trans_le c2) c3 h' (S CL CR Cc c1 c2 c3 Mc h')⟩

/-- How a theorem of this form is used. -/
theorem fl_use (h0 : fl_StepEx) (h : fl_Pre2 Φ) :
    fl_Pre fun Nc L _ q Cp CL CR Cc Mc => fl_StepOK Nc L q Cp CL CR Cc Mc ∧ Φ Nc L q Cp CL CR Cc Mc := by
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κa, a1, S⟩ := h0 P hP Nc hNc k₀ hk hk1
  obtain ⟨κb, b1, R⟩ := h P hP Nc hNc k₀ hk hk1
  refine ⟨min κa κb, lt_min a1 b1, fun κ hκ hκ' => ?_⟩
  obtain ⟨La, S⟩ := S κ hκ (hκ'.trans (min_le_left _ _))
  obtain ⟨Lb, R⟩ := R κ hκ (hκ'.trans (min_le_right _ _))
  refine ⟨max La Lb, fun L _ hL l₀ hl₀ => ?_⟩
  obtain ⟨Ca, a2, S⟩ := S L ((le_max_left _ _).trans hL) l₀ hl₀
  obtain ⟨Cb, b2, R⟩ := R L ((le_max_right _ _).trans hL) l₀ hl₀
  refine ⟨max Ca Cb, a2.trans (le_max_left _ _), fun Cp hCp => ?_⟩
  obtain ⟨ρa, a3, S⟩ := S Cp ((le_max_left _ _).trans hCp)
  obtain ⟨ρb, b3, R⟩ := R Cp ((le_max_right _ _).trans hCp)
  refine ⟨min ρa ρb, lt_min a3 b3, fun ρ hρ hρ' => ?_⟩
  obtain ⟨ra, a4, S⟩ := S ρ hρ (hρ'.trans (min_le_left _ _))
  obtain ⟨rb, b4, R⟩ := R ρ hρ (hρ'.trans (min_le_right _ _))
  refine ⟨max ra rb, lt_max_of_lt_left a4, fun CR hR => ?_⟩
  obtain ⟨CL, Cc, c1, c3, Mc, S⟩ := S CR ((le_max_left _ _).trans hR)
  exact ⟨CL, Cc, c1, c3, Mc, S, R CL CR Cc c1 ((le_max_right _ _).trans hR) c3 Mc S⟩

/-- The constants, once chosen: `P`, `Nc`, `k₀` given, `L` as large as wanted. -/
theorem fl_ex (h : fl_Pre Φ) {P Nc : ℕ} (hP : 3 ≤ P) (hNc : 2 * P + 15 ≤ 2 * Nc) {k₀ : ℝ} (hk : 0 < k₀) (hk1 : k₀ ≤ 1) (L₀ : ℕ) :
    ∃ (L : ℕ) (_ : NeZero L) (l₀ : ℝ≥0) (κ ρ Cp CL CR Cc : ℝ) (Mc : ℕ → ℕ → ℝ), L₀ ≤ L ∧ (L : ℝ) ^ (2 * P + 9) ≤ l₀ ∧ 0 < κ ∧ 0 < ρ ∧ 1 ≤ Cp ∧
      0 < CL ∧ 0 < CR ∧ 0 < Cc ∧ Φ Nc L ⟨P, l₀, k₀, κ, ρ⟩ Cp CL CR Cc Mc := by
  obtain ⟨κ, a1, S⟩ := h P hP Nc hNc k₀ hk hk1
  obtain ⟨Ls, S⟩ := S κ a1 le_rfl
  let L := max (max Ls L₀) 1
  haveI : NeZero L := ⟨by have : 1 ≤ L := le_max_right _ _; omega⟩
  obtain ⟨Cp, a2, S⟩ := S L ((le_max_left _ _).trans (le_max_left _ _)) ((L : ℝ≥0) ^ (2 * P + 9)) (by push_cast; exact le_rfl)
  obtain ⟨ρ, a3, S⟩ := S Cp le_rfl
  obtain ⟨CR, a4, S⟩ := S ρ a3 le_rfl
  obtain ⟨CL, Cc, c1, c3, Mc, S⟩ := S CR le_rfl
  exact ⟨L, inferInstance, _, κ, ρ, Cp, CL, CR, Cc, Mc, (le_max_right _ _).trans (le_max_left _ _), by push_cast; exact le_rfl, a1, a3, a2, c1, a4, c3, S⟩
end rules

/-! ## 3. Input: the background (from part `crit`) -/
/-- The critical flow on the torus, up to scale `J`. `g` is the REFERENCE coupling of the norms; the actual one is `4 V̄_j(four)`. -/
structure fl_Bgd (E : fl_Par) (CR Cb : ℝ) (g : ℕ → ℝ) (V : ℕ → E.Pot) (K : ∀ j, E.Act j) (γ : ℕ → ℂ) : Prop where
  K0 : K 0 = 0
  Vs : ∀ j < E.J, V (j + 1) = st_oV (E.w j) (E.Γ j) (γ j) (V j) (K j)
  Ks : ∀ j < E.J, K (j + 1) = st_oK (E.w j) (E.Γ j) (γ j) (V j) (K j)
  g0 : ∀ j ≤ E.J, 0 < g j
  gr : ∀ j < E.J, g j / 2 ≤ g (j + 1) ∧ g (j + 1) ≤ g j
  /-- The ACTUAL coupling is almost constant over a few scales; for the counterterm. -/
  gl : ∀ i j, i ≤ j → j ≤ E.J → |(4 * V i 0 four).re - (4 * V j 0 four).re| ≤ Cb * ((j : ℝ) - i) * g i ^ 2
  bg : ∀ j ≤ E.J, st_Bg E.q (g j) E.Cp (8 * CR) (E.w j) (E.Γ j) (V j) (K j) (γ j)
  /-- Room inside `𝒟_B` for the lump: `st_DB` alone would leave none for the coupling and the gradient terms. -/
  gV : ∀ j ≤ E.J, |(4 * V j 0 four).re - g j| ≤ Cb * g j ^ 2 * (1 + |Real.log (g j)|)
  zV : ∀ j ≤ E.J, ‖V j 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ E.Cp / 2 * g j
  νV : ∀ j ≤ E.J, ‖2 * V j 0 two‖ ≤ Cb * g j / (E.L : ℝ) ^ (2 * j)
  bdK : ∀ j ≤ E.J, st_nK E.q 1 (g j) (K j) ≤ ENNReal.ofReal (Cb * g j ^ 3)
  real : ∀ j ≤ E.J, ∀ X φ, (K j X φ).im = 0

/-! ## 4. The lump -/
/-- `t` is the lump in lattice units, `ω` a slowly varying majorant. `θ_𝕋` itself changes sign near `|x| = ρ`, so its derivative is not
bounded by `sup |θ_𝕋|` over nearby blocks; `ω` replaces `|θ_𝕋|` in all errors. In macroscopic units `ω` is a constant times
`τΩ² + ρ⁻² min(1,|x|/ρ)⁴ + P⁻²`; an indicator in place of the middle term would violate `slow`. -/
structure fl_Lump (E : fl_Par) (s Cω : ℝ) (t ω : E.Site → ℝ) : Prop where
  s0 : 0 < s
  stop : s * (E.L : ℝ) ^ E.J ≤ 1
  ω0 : ∀ x, 0 < ω x
  le : ∀ x, |t x| ≤ ω x
  lip : ∀ x y, |t y - t x| ≤ Cω * (s * cov_len (y - x)) * (1 + s * cov_len (y - x)) ^ 4 * ω x
  slow : ∀ x y, ω y ≤ Cω * (1 + s * cov_len (y - x)) ^ 4 * ω x

/-- The initial potential: the critical one with the lump added to the mass. -/
noncomputable def fl_V0 {E : fl_Par} (Vb : E.Pot) (t : E.Site → ℝ) : E.Pot := fun x S => Vb x S + if S = two then (t x / 2 : ℂ) else 0

/-! ## 5. prop:flow -/
/-- The bounds of prop:flow at scale `i`, pointwise. `e = p_i L^{2i}`, so `e ω(x)` is `e_i(x)` of the text. -/
structure fl_AtScale (E : fl_Par) (s C B : ℝ) (g e pi : ℝ) (i : ℕ) (t ω : E.Site → ℝ) (Vb : E.Pot) (Kb : E.Act i) (V : E.Pot) (K : E.Act i) :
    Prop where
  dom : st_DB i g B E.Cp V
  adm : st_Adm K
  bdK : st_nK E.q 1 g K ≤ ENNReal.ofReal (C * g ^ 3)
  mass : ∀ x, ‖2 * (V x two - Vb x two) - (pi * t x : ℝ)‖ ≤ C * (s * (E.L : ℝ) ^ i + e * ω x) * (pi * ω x)
  rest : ∀ x S, S ≠ one → S ≠ two → st_w E.L i (E.ℓ i) S * ‖V x S - Vb x S‖ ≤ C * g * (e * ω x)
  dKl : ∀ X, Conn (st_G E.L E.N i) X → ∀ x ∈ st_sites X, ∀ φ, E.T i (K X - Kb X) φ ≤
    ENNReal.ofReal (C * g ^ 2 * (e * ω x) * (1 + X.card) ^ 4 * st_A E.q 1 X * st_RG E.q X φ)
  dKh : ∀ X, Conn (st_G E.L E.N i) X → ∀ x ∈ st_sites X, ∀ φ, E.Th i g (K X - Kb X) φ ≤
    ENNReal.ofReal (C * g ^ (-1 / 4 : ℝ) * (e * ω x) * (1 + X.card) ^ 4 * st_A E.q 1 X * st_RcG E.q g 1 X φ)

/-- **Package F4: prop:flow.** Constants: first those of the step; then `C_b` (background), `C_ω`, `B'` (size of the lump at the last scale);
then `B`, `C`, `g_*`; then everything else. The size is assumed at the LAST scale only. -/
def fl_FlowThm : Prop := fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc =>
  ∀ Cb Cω B' : ℝ, 1 ≤ Cb → 1 ≤ Cω → 1 ≤ B' → ∃ B C gs : ℝ, 1 ≤ B ∧ 0 < C ∧ 0 < gs ∧ ∀ (N J : ℕ) (σ aD a : ℝ),
  let E : fl_Par := ⟨Nc, L, N, J, inferInstance, q, Cp, σ, aD, a⟩
  E.Ok → ∀ (g : ℕ → ℝ) (Vb : ℕ → E.Pot) (Kb : ∀ j, E.Act j) (γ : ℕ → ℂ), g 0 ≤ gs → fl_Bgd E CR Cb g Vb Kb γ →
    (∀ i < J, |E.p γ Vb Kb (i + 1) - E.p γ Vb Kb i| ≤ C * g i * E.p γ Vb Kb i) ∧ (∀ i ≤ J, 0 < E.p γ Vb Kb i) ∧
    ∀ (s : ℝ) (t ω : E.Site → ℝ), fl_Lump E s Cω t ω → (∀ x, E.p γ Vb Kb J * (L : ℝ) ^ (2 * J) * ω x ≤ B' * g J) →
    ∀ i ≤ J, fl_AtScale E s C B (g i) (E.p γ Vb Kb i * (L : ℝ) ^ (2 * i)) (E.p γ Vb Kb i) i t ω (Vb i) (Kb i)
      (E.flow γ (fl_V0 (Vb 0) t) i).1 (E.flow γ (fl_V0 (Vb 0) t) i).2
end Rg
