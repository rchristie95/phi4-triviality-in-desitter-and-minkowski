import FixedCoupling.RgStDef5
import FixedCoupling.RgLat2
/-!
# Common language of the specifications: the parameters of a step, the levels of constants, bounds with regulators

* `st_Env`: all parameters of a step. `c` is an INPUT constant (for instance the constant in the hypothesis `st_Good`), which may depend on
  `L`; `e` is the small constant `c_L`; `r` is `C_RG`.
* `st_lvl0 Φ … st_lvl3 Φ`: "`Φ E C` holds with a constant `C ≥ 1` of level `i`, for `κ₀` small, `L` large, `ϱ` small, `e` small, `g` small".
  Order: `P, Nc, k₀ | κ₀ | C⁰ | L | ℓ₀, C_D', c | C¹ | ϱ | e | C² | r, B | C³ | g | everything else`.
  Level 0 constants do not depend on `L`; level 1 not on `ϱ`; level 2 not on `C_RG, B`; level 3 on all but `g, j, N`.
* `st_lvlN_mono`, `st_lvl01`, `st_lvl12`, `st_lvl23`, `st_lvlN_and`, `st_lvl1_chain`, `st_lvlN_g`, `st_lvl1_rho`, `st_lvl0_L`: how to combine them.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg

structure st_Env where
  (Nc L N j : ℕ)
  ne : NeZero L
  q : st_Prm
  (Cp c e r B g gp σ aD a T : ℝ)
attribute [instance] st_Env.ne

/-- The conditions that contain no threshold. -/
structure st_Env.Ok (E : st_Env) : Prop where
  hP : 3 ≤ E.q.P
  hNc : 2 * E.q.P + 15 ≤ 2 * E.Nc
  k0 : 0 < E.q.k₀
  k1 : E.q.k₀ ≤ 1
  κ0 : 0 < E.q.κ
  sc : mom_Scale E.q.P E.L E.N E.j E.j E.σ E.aD E.a E.T 1
  l0 : (E.L : ℝ) ^ (2 * E.q.P + 9) ≤ E.q.l₀
  Cp1 : 1 ≤ E.Cp
  c1 : 1 ≤ E.c
  ρ0 : 0 < E.q.ρ
  ρ1 : E.q.ρ < 1
  e0 : 0 < E.e
  e1 : E.e ≤ 1
  r0 : 0 < E.r
  B1 : 1 ≤ E.B
  g0 : 0 < E.g
  g1 : E.g ≤ 1
  gp0 : E.g / 2 ≤ E.gp
  gp1 : E.gp ≤ 2 * E.g

/-! ### Levels of constants -/
/-- `E` has the given parameters, satisfies `Ok`, and `g ≤ gs`. -/
def st_Env.Is (E : st_Env) (P Nc : ℕ) (k₀ κ : ℝ) (L : ℕ) (l₀ : ℝ≥0) (Cp c ρ e r B gs : ℝ) : Prop :=
  E.Ok ∧ E.q = ⟨P, l₀, k₀, κ, ρ⟩ ∧ E.Nc = Nc ∧ E.L = L ∧ E.Cp = Cp ∧ E.c = c ∧ E.e = e ∧ E.r = r ∧ E.B = B ∧ E.g ≤ gs

def st_lvl0 (Φ : st_Env → ℝ → Prop) : Prop :=
  ∀ (P Nc : ℕ) (k₀ : ℝ), ∃ κs : ℝ, 0 < κs ∧ ∀ κ, κ ≤ κs → ∃ C : ℝ, 1 ≤ C ∧ ∃ Ls : ℕ, ∀ L, Ls ≤ L → ∀ (l₀ : ℝ≥0) (Cp c : ℝ),
  ∃ ρs : ℝ, 0 < ρs ∧ ∀ ρ, ρ ≤ ρs → ∃ es : ℝ, 0 < es ∧ ∀ e, e ≤ es → ∀ r B : ℝ, ∃ gs : ℝ, 0 < gs ∧
  ∀ E : st_Env, E.Is P Nc k₀ κ L l₀ Cp c ρ e r B gs → Φ E C
def st_lvl1 (Φ : st_Env → ℝ → Prop) : Prop :=
  ∀ (P Nc : ℕ) (k₀ : ℝ), ∃ κs : ℝ, 0 < κs ∧ ∀ κ, κ ≤ κs → ∃ Ls : ℕ, ∀ L, Ls ≤ L → ∀ (l₀ : ℝ≥0) (Cp c : ℝ), ∃ C : ℝ, 1 ≤ C ∧
  ∃ ρs : ℝ, 0 < ρs ∧ ∀ ρ, ρ ≤ ρs → ∃ es : ℝ, 0 < es ∧ ∀ e, e ≤ es → ∀ r B : ℝ, ∃ gs : ℝ, 0 < gs ∧
  ∀ E : st_Env, E.Is P Nc k₀ κ L l₀ Cp c ρ e r B gs → Φ E C
def st_lvl2 (Φ : st_Env → ℝ → Prop) : Prop :=
  ∀ (P Nc : ℕ) (k₀ : ℝ), ∃ κs : ℝ, 0 < κs ∧ ∀ κ, κ ≤ κs → ∃ Ls : ℕ, ∀ L, Ls ≤ L → ∀ (l₀ : ℝ≥0) (Cp c : ℝ),
  ∃ ρs : ℝ, 0 < ρs ∧ ∀ ρ, ρ ≤ ρs → ∃ es : ℝ, 0 < es ∧ ∀ e, e ≤ es → ∃ C : ℝ, 1 ≤ C ∧ ∀ r B : ℝ, ∃ gs : ℝ, 0 < gs ∧
  ∀ E : st_Env, E.Is P Nc k₀ κ L l₀ Cp c ρ e r B gs → Φ E C
def st_lvl3 (Φ : st_Env → ℝ → Prop) : Prop :=
  ∀ (P Nc : ℕ) (k₀ : ℝ), ∃ κs : ℝ, 0 < κs ∧ ∀ κ, κ ≤ κs → ∃ Ls : ℕ, ∀ L, Ls ≤ L → ∀ (l₀ : ℝ≥0) (Cp c : ℝ),
  ∃ ρs : ℝ, 0 < ρs ∧ ∀ ρ, ρ ≤ ρs → ∃ es : ℝ, 0 < es ∧ ∀ e, e ≤ es → ∀ r B : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∃ gs : ℝ, 0 < gs ∧
  ∀ E : st_Env, E.Is P Nc k₀ κ L l₀ Cp c ρ e r B gs → Φ E C

section levels
variable {Φ Ψ : st_Env → ℝ → Prop}

theorem st_Is_g {E : st_Env} {P Nc : ℕ} {k₀ κ : ℝ} {L : ℕ} {l₀ : ℝ≥0} {Cp c ρ e r B gs gs' : ℝ} (h : gs ≤ gs')
    (H : E.Is P Nc k₀ κ L l₀ Cp c ρ e r B gs) : E.Is P Nc k₀ κ L l₀ Cp c ρ e r B gs' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := H
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10.trans h⟩

theorem st_lvl01 (h : st_lvl0 Φ) : st_lvl1 Φ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨C, hC, Ls, h⟩ := h κ hκ
  exact ⟨Ls, fun L hL l₀ Cp c => ⟨C, hC, h L hL l₀ Cp c⟩⟩
theorem st_lvl12 (h : st_lvl1 Φ) : st_lvl2 Φ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨C, hC, ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  exact ⟨es, h3, fun e he => ⟨C, hC, h e he⟩⟩
theorem st_lvl23 (h : st_lvl2 Φ) : st_lvl3 Φ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨es, h3, fun e he r B => ?_⟩
  obtain ⟨C, hC, h⟩ := h e he
  exact ⟨C, hC, h r B⟩

/-- The constants of two statements, both at most `C`. -/
def st_both (Φ Ψ : st_Env → ℝ → Prop) (E : st_Env) (C : ℝ) : Prop :=
  (∃ C₁, 1 ≤ C₁ ∧ C₁ ≤ C ∧ Φ E C₁) ∧ ∃ C₂, 1 ≤ C₂ ∧ C₂ ≤ C ∧ Ψ E C₂

/-- Change of the constant by a function `f ≥ 1`, and of the statement. -/
theorem st_lvl0_mono (f : ℝ → ℝ) (hf : ∀ C, 1 ≤ C → 1 ≤ f C) (H : ∀ E : st_Env, E.Ok → ∀ C, 1 ≤ C → Φ E C → Ψ E (f C)) (h : st_lvl0 Φ) :
    st_lvl0 Ψ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨C, hC, Ls, h⟩ := h κ hκ
  refine ⟨f C, hf C hC, Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨es, h3, fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e he r B
  exact ⟨gs, h4, fun E hE => H E hE.1 C hC (h E hE)⟩
/-- At level 1 the function may depend on `P, Nc, k₀, κ₀, L, ℓ₀, C_D', c`. -/
theorem st_lvl1_mono (f : ℕ → ℕ → ℝ → ℝ → ℕ → ℝ≥0 → ℝ → ℝ → ℝ → ℝ) (hf : ∀ P Nc k₀ κ L l₀ Cp c C, 1 ≤ C → 1 ≤ f P Nc k₀ κ L l₀ Cp c C)
    (H : ∀ E : st_Env, E.Ok → ∀ C, 1 ≤ C → Φ E C → Ψ E (f E.q.P E.Nc E.q.k₀ E.q.κ E.L E.q.l₀ E.Cp E.c C)) (h : st_lvl1 Φ) :
    st_lvl1 Ψ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨C, hC, ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨f P Nc k₀ κ L l₀ Cp c C, hf _ _ _ _ _ _ _ _ C hC, ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨es, h3, fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e he r B
  refine ⟨gs, h4, fun E hE => ?_⟩
  have h5 := H E hE.1 C hC (h E hE)
  obtain ⟨-, a2, a3, a4, a5, a6, -⟩ := hE
  rw [a2, a3, a4, a5, a6] at h5
  exact h5

theorem st_lvl0_and (h : st_lvl0 Φ) (h' : st_lvl0 Ψ) : st_lvl0 (st_both Φ Ψ) := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  obtain ⟨κs', h1', h'⟩ := h' P Nc k₀
  refine ⟨min κs κs', lt_min h1 h1', fun κ hκ => ?_⟩
  obtain ⟨C, hC, Ls, h⟩ := h κ (hκ.trans (min_le_left _ _))
  obtain ⟨C', hC', Ls', h'⟩ := h' κ (hκ.trans (min_le_right _ _))
  refine ⟨max C C', hC.trans (le_max_left _ _), max Ls Ls', fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L ((le_max_left _ _).trans hL) l₀ Cp c
  obtain ⟨ρs', h2', h'⟩ := h' L ((le_max_right _ _).trans hL) l₀ Cp c
  refine ⟨min ρs ρs', lt_min h2 h2', fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ (hρ.trans (min_le_left _ _))
  obtain ⟨es', h3', h'⟩ := h' ρ (hρ.trans (min_le_right _ _))
  refine ⟨min es es', lt_min h3 h3', fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e (he.trans (min_le_left _ _)) r B
  obtain ⟨gs', h4', h'⟩ := h' e (he.trans (min_le_right _ _)) r B
  exact ⟨min gs gs', lt_min h4 h4', fun E hE => ⟨⟨C, hC, le_max_left _ _, h E (st_Is_g (min_le_left _ _) hE)⟩,
    ⟨C', hC', le_max_right _ _, h' E (st_Is_g (min_le_right _ _) hE)⟩⟩⟩
theorem st_lvl2_and (h : st_lvl2 Φ) (h' : st_lvl2 Ψ) : st_lvl2 (st_both Φ Ψ) := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  obtain ⟨κs', h1', h'⟩ := h' P Nc k₀
  refine ⟨min κs κs', lt_min h1 h1', fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ (hκ.trans (min_le_left _ _))
  obtain ⟨Ls', h'⟩ := h' κ (hκ.trans (min_le_right _ _))
  refine ⟨max Ls Ls', fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L ((le_max_left _ _).trans hL) l₀ Cp c
  obtain ⟨ρs', h2', h'⟩ := h' L ((le_max_right _ _).trans hL) l₀ Cp c
  refine ⟨min ρs ρs', lt_min h2 h2', fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ (hρ.trans (min_le_left _ _))
  obtain ⟨es', h3', h'⟩ := h' ρ (hρ.trans (min_le_right _ _))
  refine ⟨min es es', lt_min h3 h3', fun e he => ?_⟩
  obtain ⟨C, hC, h⟩ := h e (he.trans (min_le_left _ _))
  obtain ⟨C', hC', h'⟩ := h' e (he.trans (min_le_right _ _))
  refine ⟨max C C', hC.trans (le_max_left _ _), fun r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h r B
  obtain ⟨gs', h4', h'⟩ := h' r B
  exact ⟨min gs gs', lt_min h4 h4', fun E hE => ⟨⟨C, hC, le_max_left _ _, h E (st_Is_g (min_le_left _ _) hE)⟩,
    ⟨C', hC', le_max_right _ _, h' E (st_Is_g (min_le_right _ _) hE)⟩⟩⟩
theorem st_lvl3_and (h : st_lvl3 Φ) (h' : st_lvl3 Ψ) : st_lvl3 (st_both Φ Ψ) := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  obtain ⟨κs', h1', h'⟩ := h' P Nc k₀
  refine ⟨min κs κs', lt_min h1 h1', fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ (hκ.trans (min_le_left _ _))
  obtain ⟨Ls', h'⟩ := h' κ (hκ.trans (min_le_right _ _))
  refine ⟨max Ls Ls', fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L ((le_max_left _ _).trans hL) l₀ Cp c
  obtain ⟨ρs', h2', h'⟩ := h' L ((le_max_right _ _).trans hL) l₀ Cp c
  refine ⟨min ρs ρs', lt_min h2 h2', fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ (hρ.trans (min_le_left _ _))
  obtain ⟨es', h3', h'⟩ := h' ρ (hρ.trans (min_le_right _ _))
  refine ⟨min es es', lt_min h3 h3', fun e he r B => ?_⟩
  obtain ⟨C, hC, gs, h4, h⟩ := h e (he.trans (min_le_left _ _)) r B
  obtain ⟨C', hC', gs', h4', h'⟩ := h' e (he.trans (min_le_right _ _)) r B
  exact ⟨max C C', hC.trans (le_max_left _ _), min gs gs', lt_min h4 h4', fun E hE =>
    ⟨⟨C, hC, le_max_left _ _, h E (st_Is_g (min_le_left _ _) hE)⟩, ⟨C', hC', le_max_right _ _, h' E (st_Is_g (min_le_right _ _) hE)⟩⟩⟩

/-- **Chaining at level 1.** The input constant `c` of `Ψ` may be the output constant of `Φ`. -/
theorem st_lvl1_chain (h : st_lvl1 Φ) (h' : st_lvl1 Ψ) : st_lvl1 fun E C =>
    ∃ C₁, 1 ≤ C₁ ∧ C₁ ≤ C ∧ Φ E C₁ ∧ ∃ C₂, 1 ≤ C₂ ∧ C₂ ≤ C ∧ Ψ { E with c := C₁ } C₂ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  obtain ⟨κs', h1', h'⟩ := h' P Nc k₀
  refine ⟨min κs κs', lt_min h1 h1', fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ (hκ.trans (min_le_left _ _))
  obtain ⟨Ls', h'⟩ := h' κ (hκ.trans (min_le_right _ _))
  refine ⟨max Ls Ls', fun L hL l₀ Cp c => ?_⟩
  obtain ⟨C, hC, ρs, h2, h⟩ := h L ((le_max_left _ _).trans hL) l₀ Cp c
  obtain ⟨C', hC', ρs', h2', h'⟩ := h' L ((le_max_right _ _).trans hL) l₀ Cp C
  refine ⟨max C C', hC.trans (le_max_left _ _), min ρs ρs', lt_min h2 h2', fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ (hρ.trans (min_le_left _ _))
  obtain ⟨es', h3', h'⟩ := h' ρ (hρ.trans (min_le_right _ _))
  refine ⟨min es es', lt_min h3 h3', fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e (he.trans (min_le_left _ _)) r B
  obtain ⟨gs', h4', h'⟩ := h' e (he.trans (min_le_right _ _)) r B
  refine ⟨min gs gs', lt_min h4 h4', fun E hE => ⟨C, hC, le_max_left _ _, h E (st_Is_g (min_le_left _ _) hE), C', hC', le_max_right _ _,
    h' _ ?_⟩⟩
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, _, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩, a2, a3, a4, a5, _, a7, a8, a9, a10⟩ :=
    st_Is_g (min_le_right gs gs') hE
  exact ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, hC, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩, a2, a3, a4, a5, rfl, a7, a8, a9, a10⟩

/-- `g` may be taken small depending on everything, including the constant. -/
theorem st_lvl1_g (δ : ℝ → st_Prm → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (hδ : ∀ C q L Cp c e r B, 0 < δ C q L Cp c e r B) (h : st_lvl1 Φ) :
    st_lvl1 fun E C => Φ E C ∧ E.g ≤ δ C E.q E.L E.Cp E.c E.e E.r E.B := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨C, hC, ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨C, hC, ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨es, h3, fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e he r B
  refine ⟨min gs (δ C ⟨P, l₀, k₀, κ, ρ⟩ L Cp c e r B), lt_min h4 (hδ _ _ _ _ _ _ _ _), fun E hE =>
    ⟨h E (st_Is_g (min_le_left _ _) hE), ?_⟩⟩
  obtain ⟨-, a2, -, a4, a5, a6, a7, a8, a9, a10⟩ := hE
  rw [a2, a4, a5, a6, a7, a8, a9]; exact a10.trans (min_le_right _ _)
theorem st_lvl3_g (δ : ℝ → st_Prm → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (hδ : ∀ C q L Cp c e r B, 0 < δ C q L Cp c e r B) (h : st_lvl3 Φ) :
    st_lvl3 fun E C => Φ E C ∧ E.g ≤ δ C E.q E.L E.Cp E.c E.e E.r E.B := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨es, h3, fun e he r B => ?_⟩
  obtain ⟨C, hC, gs, h4, h⟩ := h e he r B
  refine ⟨C, hC, min gs (δ C ⟨P, l₀, k₀, κ, ρ⟩ L Cp c e r B), lt_min h4 (hδ _ _ _ _ _ _ _ _), fun E hE =>
    ⟨h E (st_Is_g (min_le_left _ _) hE), ?_⟩⟩
  obtain ⟨-, a2, -, a4, a5, a6, a7, a8, a9, a10⟩ := hE
  rw [a2, a4, a5, a6, a7, a8, a9]; exact a10.trans (min_le_right _ _)
/-- `ϱ` may be taken small depending on the constant of level 1. -/
theorem st_lvl1_rho (δ : ℝ → ℕ → ℝ → ℝ → ℕ → ℝ≥0 → ℝ → ℝ → ℝ) (hδ : ∀ C P k₀ κ L l₀ Cp c, 0 < δ C P k₀ κ L l₀ Cp c) (h : st_lvl1 Φ) :
    st_lvl1 fun E C => Φ E C ∧ E.q.ρ ≤ δ C E.q.P E.q.k₀ E.q.κ E.L E.q.l₀ E.Cp E.c := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨C, hC, ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨C, hC, min ρs (δ C P k₀ κ L l₀ Cp c), lt_min h2 (hδ _ _ _ _ _ _ _ _), fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ (hρ.trans (min_le_left _ _))
  refine ⟨es, h3, fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e he r B
  refine ⟨gs, h4, fun E hE => ⟨h E hE, ?_⟩⟩
  obtain ⟨-, a2, -, a4, a5, a6, -⟩ := hE
  rw [a2, a4, a5, a6]; exact hρ.trans (min_le_right _ _)
/-- `L` may be taken large depending on the constant of level 0. -/
theorem st_lvl0_L (f : ℝ → ℕ → ℝ → ℝ → ℕ) (h : st_lvl0 Φ) :
    st_lvl0 fun E C => Φ E C ∧ f C E.q.P E.q.k₀ E.q.κ ≤ E.L := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨C, hC, Ls, h⟩ := h κ hκ
  refine ⟨C, hC, max Ls (f C P k₀ κ), fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L ((le_max_left _ _).trans hL) l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨es, h3, fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e he r B
  refine ⟨gs, h4, fun E hE => ⟨h E hE, ?_⟩⟩
  obtain ⟨-, a2, -, a4, -⟩ := hE
  rw [a2, a4]; exact (le_max_right _ _).trans hL
end levels

/-! ### Shorthand for one step. `s = false`: scale `ℓ`; `s = true`: scale `𝔥`. -/
namespace st_Env
variable (E : st_Env)
abbrev Fn := st_Fn E.L E.N
abbrev Fld := st_Fld E.L E.N
abbrev Pot := st_Pot E.L E.N
abbrev Site := norm_Site 4 (E.L ^ E.N)
abbrev Bk := st_Blk E.L E.N E.j
abbrev Bp := st_Blk E.L E.N (E.j + 1)
abbrev Act := st_Act E.L E.N E.j
abbrev Actp := st_Act E.L E.N (E.j + 1)
abbrev G := st_G E.L E.N E.j
abbrev Gp := st_G E.L E.N (E.j + 1)
noncomputable abbrev w : st_Cov E.L E.N := st_wj E.Nc E.L E.N E.j E.σ E.aD E.a
noncomputable abbrev Γ : st_Cov E.L E.N := st_Gam E.Nc E.L E.N E.j E.σ E.aD E.a E.T
/-- `ℓ_j` or `𝔥_j`. -/
noncomputable def H (s : Bool) : ℝ≥0 := if s then st_h E.q.k₀ E.L E.j E.g else mom_l E.q.l₀ E.L E.j
/-- `ℓ_{j+1}` or `𝔥_{j+1}`. -/
noncomputable def Hp (s : Bool) : ℝ≥0 := if s then st_h E.q.k₀ E.L (E.j + 1) E.gp else mom_l E.q.l₀ E.L (E.j + 1)
/-- `‖F‖_{h,T(φ)}` at scale `j`. -/
noncomputable def T' (s : Bool) (F : E.Fn) (φ : E.Fld) : ℝ≥0∞ := norm_T (st_Ph E.q E.N E.j (E.H s)) F φ
/-- `‖F‖_{h₊,T₊(φ)}` at scale `j+1`. -/
noncomputable def Tp (s : Bool) (F : E.Fn) (φ : E.Fld) : ℝ≥0∞ := norm_T (st_Ph E.q E.N (E.j + 1) (E.Hp s)) F φ
/-- `ε(h)`. -/
noncomputable def ep (s : Bool) : ℝ := if s then E.g ^ (1 / 4 : ℝ) * (1 + E.B * E.g ^ (1 / 2 : ℝ)) else (1 + E.B) * E.g
/-- `λ_h`: `λ` at `ℓ`, `g^{-9/4} λ` at `𝔥`. -/
noncomputable def lam (s : Bool) (l : ℝ) : ℝ := if s then E.g ^ (-(9 / 4) : ℝ) * l else l
/-- The regulator that goes with `s`: `𝒢^{(γ)}` or `G^γ`, scale `j`. -/
noncomputable def R (s : Bool) (γ : ℝ) (X : Finset E.Bk) (φ : E.Fld) : ℝ := if s then st_RcG E.q E.g γ X φ else st_RG E.q X φ ^ γ
/-- The same at scale `j+1`. -/
noncomputable def Rp (s : Bool) (γ : ℝ) (X : Finset E.Bp) (φ : E.Fld) : ℝ := if s then st_RcG E.q E.gp γ X φ else st_RG E.q X φ ^ γ
/-- Bound for all fields with the regulator, scale `j`. -/
def Ba (s : Bool) (M γ : ℝ) (X : Finset E.Bk) (F : E.Fn) : Prop := ∀ φ, E.T' s F φ ≤ ENNReal.ofReal (M * E.R s γ X φ)
/-- Bound for all fields with the regulator, scale `j+1`. -/
def Bap (s : Bool) (M γ : ℝ) (X : Finset E.Bp) (F : E.Fn) : Prop := ∀ φ, E.Tp s F φ ≤ ENNReal.ofReal (M * E.Rp s γ X φ)
/-- The bounds of Steps 5 and 6 at scale `j+1`: at `𝔥₊` for all fields, at `ℓ₊` for `φ = 0` only. -/
def Bdp (s : Bool) (M γ : ℝ) (X : Finset E.Bp) (F : E.Fn) : Prop :=
  if s then E.Bap true M γ X F else E.Tp false F 0 ≤ ENNReal.ofReal M
/-- `P_B(φ) = 1 + ‖φ‖_{𝔥₊,Φ₊(B^□)}`. -/
noncomputable def PB (B : E.Bp) (φ : E.Fld) : ℝ := 1 + norm_PhiY (E.Hp true) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P (st_nb 15 B) φ
/-- `p(b,φ) = 1 + ‖φ/𝔥‖_{L⁴(b)} + ‖φ‖_{𝔥,Φ~(b^□)}`. -/
noncomputable def pb (b : E.Bk) (φ : E.Fld) : ℝ :=
  lat_p (st_bl b) (E.H true) ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 15 b) (st_cht b) φ
/-- `‖ζ‖_{ℓ,Φ(b^{□,1})}` at scale `i` (`i = j` or `j+1`) on the neighbourhood of a block of scale `j`. -/
noncomputable def nz (i : ℕ) (b : E.Bk) (ζ : E.Fld) : ℝ := mom_nrm E.q.P E.q.l₀ E.L i (st_nb 16 b) ζ
/-- Good potentials: what stability needs, for complex coefficients. `c` is the constant. -/
structure _root_.Rg.st_Good {L N : ℕ} [NeZero L] (j : ℕ) (l g B c : ℝ) (V : st_Pot L N) : Prop where
  re : ∀ x, g / 16 ≤ (4 * V x .four).re
  arg : ∀ x, ‖4 * V x .four‖ ≤ 6 / 5 * (4 * V x .four).re
  up : ∀ x, ‖4 * V x .four‖ ≤ 16 * g
  nrm : st_nV j l V ≤ c * ((1 + B) * g)
/-- Good at scale `j` with constant `C`. -/
def Gd (C : ℝ) (V : E.Pot) : Prop := st_Good E.j (E.H false) E.g E.B C V
/-- Good at scale `j+1` with constant `C`. -/
def Gdp (C : ℝ) (V : E.Pot) : Prop := st_Good (E.j + 1) (E.Hp false) E.gp E.B C V
/-- Input of the step in the complex domain: `V` in the ball of radius `e g` around `𝒟_B`, `‖K‖ ≤ λ ≤ e g^{9/4}`; `K = 0` for `j = 0`. -/
structure In (l : ℝ) (V : E.Pot) (K : E.Act) : Prop where
  V : st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V
  adm : st_Adm K
  l0 : 0 ≤ l
  l1 : l ≤ E.e * E.g ^ (9 / 4 : ℝ)
  bd : st_nK E.q 1 E.g K ≤ ENNReal.ofReal l
  z : E.j = 0 → K = 0
/-- What Maps 3 to 6 need of `K⁽²⁾`: bounds `c λ_h A^{1-ξ/4}` with regulators of power 1, `ξ = 1/625`. -/
structure K2ok (l : ℝ) (k : E.Act) : Prop where
  adm : st_Adm k
  l0 : 0 ≤ l
  l1 : l ≤ E.e * E.g ^ (9 / 4 : ℝ)
  bd : ∀ X, Conn E.G X → ∀ s, E.Ba s (E.c * E.lam s l * st_A E.q (1 - 1 / 2500) X) 1 X (k X)
  z : E.j = 0 → ∀ X, Conn E.G X → k X = 0

/-! Maps 3 to 6 as functions of `V̂` and `K⁽²⁾`. -/
noncomputable def fU (V : E.Pot) : E.Pot := st_EV E.Γ V - st_PP E.w E.Γ V
noncomputable def fV (γ : ℂ) (V : E.Pot) : E.Pot := E.fU V - st_cst (E.fU V) - st_gN γ
noncomputable def fIt (V : E.Pot) (b : E.Bk) : E.Fn := st_I (E.w + E.Γ) (E.fU V) b
noncomputable def fItB (V : E.Pot) (B : E.Bp) : E.Fn := ∏ b ∈ st_pre {B}, E.fIt V b
/-- `δI(b)` at `φ` and noise `ζ`. -/
noncomputable def dI (V : E.Pot) (b : E.Bk) (φ ζ : E.Fld) : ℂ := st_I E.w V b (φ + ζ) - E.fIt V b φ
noncomputable def f3 (V : E.Pot) (k : E.Act) : E.Actp := st_M3 E.Γ (E.fIt V) (st_I E.w V) k
noncomputable def f4 (V : E.Pot) (k : E.Act) : E.Actp := alg_Rp E.Gp (Small E.Gp) univ (E.fItB V) (E.f3 V k) (st_vpi E.Γ V)
noncomputable def f5 (V : E.Pot) (k : E.Act) : E.Actp := circ E.Gp (fun B => E.fItB V B - st_I (E.w + E.Γ) (E.fU V) B) (E.f4 V k)
noncomputable def fD (γ : ℂ) (V : E.Pot) (B : E.Bp) : E.Fn :=
  fun φ => Complex.exp (-st_Vb (E.fV γ V) B φ) * (st_WB (E.w + E.Γ) (E.fU V) B φ - st_WB (E.w + E.Γ) (E.fV γ V) B φ)
noncomputable def fKt (γ : ℂ) (V : E.Pot) (k : E.Act) : E.Actp :=
  fun X φ => Complex.exp (st_VX (st_cst (E.fU V) + st_gN γ) (st_sites X) φ) * E.f5 V k X φ
noncomputable def fp (γ : ℂ) (V : E.Pot) (k : E.Act) : E.Actp := circ E.Gp (E.fD γ V) (E.fKt γ V k)
/-- `K₊` of the step is `fp` at `V̂` and `K⁽²⁾`. -/
theorem fp_eq (γ : ℂ) (V : E.Pot) (K : E.Act) :
    st_Kp E.w E.Γ γ V K = E.fp γ (st_Vh E.w V K) (st_K2 E.w V K) := rfl
theorem f3_eq (V : E.Pot) (K : E.Act) : st_K3 E.w E.Γ V K = E.f3 (st_Vh E.w V K) (st_K2 E.w V K) := rfl
end st_Env
end Rg
