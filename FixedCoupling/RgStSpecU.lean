import FixedCoupling.RgStSpecT
/-!
# More common language: chaining of levels, hypotheses `Vok`, regulated integrands
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
section levels
variable {Φ Ψ : st_Env → ℝ → Prop}

private theorem st_Is_c {E : st_Env} {P Nc : ℕ} {k₀ κ : ℝ} {L : ℕ} {l₀ : ℝ≥0} {Cp c ρ e r B gs C : ℝ} (hC : 1 ≤ C)
    (H : E.Is P Nc k₀ κ L l₀ Cp c ρ e r B gs) : ({ E with c := C } : st_Env).Is P Nc k₀ κ L l₀ Cp C ρ e r B gs := by
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, _, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩, a2, a3, a4, a5, _, a7, a8, a9, a10⟩ := H
  exact ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, hC, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩, a2, a3, a4, a5, rfl, a7, a8, a9, a10⟩

/-- Chaining 1 → 2: the constant of a level 1 statement becomes the input constant `c` of a level 2 statement. -/
theorem st_lvl12_chain (h : st_lvl1 Φ) (h' : st_lvl2 Ψ) : st_lvl2 fun E C => ∃ C₁, 1 ≤ C₁ ∧ Φ E C₁ ∧ Ψ { E with c := C₁ } C :=
  fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  obtain ⟨κs', h1', h'⟩ := h' P Nc k₀
  refine ⟨min κs κs', lt_min h1 h1', fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ (hκ.trans (min_le_left _ _))
  obtain ⟨Ls', h'⟩ := h' κ (hκ.trans (min_le_right _ _))
  refine ⟨max Ls Ls', fun L hL l₀ Cp c => ?_⟩
  obtain ⟨C, hC, ρs, h2, h⟩ := h L ((le_max_left _ _).trans hL) l₀ Cp c
  obtain ⟨ρs', h2', h'⟩ := h' L ((le_max_right _ _).trans hL) l₀ Cp C
  refine ⟨min ρs ρs', lt_min h2 h2', fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ (hρ.trans (min_le_left _ _))
  obtain ⟨es', h3', h'⟩ := h' ρ (hρ.trans (min_le_right _ _))
  refine ⟨min es es', lt_min h3 h3', fun e he => ?_⟩
  obtain ⟨C', hC', h'⟩ := h' e (he.trans (min_le_right _ _))
  refine ⟨C', hC', fun r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e (he.trans (min_le_left _ _)) r B
  obtain ⟨gs', h4', h'⟩ := h' r B
  exact ⟨min gs gs', lt_min h4 h4', fun E hE => ⟨C, hC, h E (st_Is_g (min_le_left _ _) hE), h' _ (st_Is_c hC (st_Is_g (min_le_right _ _) hE))⟩⟩
/-- Chaining 1 → 3. -/
theorem st_lvl13_chain (h : st_lvl1 Φ) (h' : st_lvl3 Ψ) : st_lvl3 fun E C => ∃ C₁, 1 ≤ C₁ ∧ Φ E C₁ ∧ Ψ { E with c := C₁ } C :=
  fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  obtain ⟨κs', h1', h'⟩ := h' P Nc k₀
  refine ⟨min κs κs', lt_min h1 h1', fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ (hκ.trans (min_le_left _ _))
  obtain ⟨Ls', h'⟩ := h' κ (hκ.trans (min_le_right _ _))
  refine ⟨max Ls Ls', fun L hL l₀ Cp c => ?_⟩
  obtain ⟨C, hC, ρs, h2, h⟩ := h L ((le_max_left _ _).trans hL) l₀ Cp c
  obtain ⟨ρs', h2', h'⟩ := h' L ((le_max_right _ _).trans hL) l₀ Cp C
  refine ⟨min ρs ρs', lt_min h2 h2', fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ (hρ.trans (min_le_left _ _))
  obtain ⟨es', h3', h'⟩ := h' ρ (hρ.trans (min_le_right _ _))
  refine ⟨min es es', lt_min h3 h3', fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e (he.trans (min_le_left _ _)) r B
  obtain ⟨C', hC', gs', h4', h'⟩ := h' e (he.trans (min_le_right _ _)) r B
  exact ⟨C', hC', min gs gs', lt_min h4 h4', fun E hE =>
    ⟨C, hC, h E (st_Is_g (min_le_left _ _) hE), h' _ (st_Is_c hC (st_Is_g (min_le_right _ _) hE))⟩⟩
/-- Chaining 1 → 0: a constant that does not depend on `L`, although the input constant does. -/
theorem st_lvl10_chain (h : st_lvl1 Φ) (h' : st_lvl0 Ψ) : st_lvl0 fun E C => ∃ C₁, 1 ≤ C₁ ∧ Φ E C₁ ∧ Ψ { E with c := C₁ } C :=
  fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  obtain ⟨κs', h1', h'⟩ := h' P Nc k₀
  refine ⟨min κs κs', lt_min h1 h1', fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ (hκ.trans (min_le_left _ _))
  obtain ⟨C', hC', Ls', h'⟩ := h' κ (hκ.trans (min_le_right _ _))
  refine ⟨C', hC', max Ls Ls', fun L hL l₀ Cp c => ?_⟩
  obtain ⟨C, hC, ρs, h2, h⟩ := h L ((le_max_left _ _).trans hL) l₀ Cp c
  obtain ⟨ρs', h2', h'⟩ := h' L ((le_max_right _ _).trans hL) l₀ Cp C
  refine ⟨min ρs ρs', lt_min h2 h2', fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ (hρ.trans (min_le_left _ _))
  obtain ⟨es', h3', h'⟩ := h' ρ (hρ.trans (min_le_right _ _))
  refine ⟨min es es', lt_min h3 h3', fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e (he.trans (min_le_left _ _)) r B
  obtain ⟨gs', h4', h'⟩ := h' e (he.trans (min_le_right _ _)) r B
  exact ⟨min gs gs', lt_min h4 h4', fun E hE =>
    ⟨C, hC, h E (st_Is_g (min_le_left _ _) hE), h' _ (st_Is_c hC (st_Is_g (min_le_right _ _) hE))⟩⟩
theorem st_lvl1_and (h : st_lvl1 Φ) (h' : st_lvl1 Ψ) : st_lvl1 (st_both Φ Ψ) := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  obtain ⟨κs', h1', h'⟩ := h' P Nc k₀
  refine ⟨min κs κs', lt_min h1 h1', fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ (hκ.trans (min_le_left _ _))
  obtain ⟨Ls', h'⟩ := h' κ (hκ.trans (min_le_right _ _))
  refine ⟨max Ls Ls', fun L hL l₀ Cp c => ?_⟩
  obtain ⟨C, hC, ρs, h2, h⟩ := h L ((le_max_left _ _).trans hL) l₀ Cp c
  obtain ⟨C', hC', ρs', h2', h'⟩ := h' L ((le_max_right _ _).trans hL) l₀ Cp c
  refine ⟨max C C', hC.trans (le_max_left _ _), min ρs ρs', lt_min h2 h2', fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ (hρ.trans (min_le_left _ _))
  obtain ⟨es', h3', h'⟩ := h' ρ (hρ.trans (min_le_right _ _))
  refine ⟨min es es', lt_min h3 h3', fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e (he.trans (min_le_left _ _)) r B
  obtain ⟨gs', h4', h'⟩ := h' e (he.trans (min_le_right _ _)) r B
  exact ⟨min gs gs', lt_min h4 h4', fun E hE => ⟨⟨C, hC, le_max_left _ _, h E (st_Is_g (min_le_left _ _) hE)⟩,
    ⟨C', hC', le_max_right _ _, h' E (st_Is_g (min_le_right _ _) hE)⟩⟩⟩
/-- `L` may be taken large depending on `P, k₀, κ₀`, at every level (here 1). Combine with `st_lvl1_and`. -/
theorem st_lvl1_L (f : ℕ → ℝ → ℝ → ℕ) : st_lvl1 fun E _ => f E.q.P E.q.k₀ E.q.κ ≤ E.L := fun P Nc k₀ =>
  ⟨1, one_pos, fun κ _ => ⟨f P k₀ κ, fun L hL l₀ Cp c => ⟨1, le_rfl, 1, one_pos, fun ρ _ => ⟨1, one_pos, fun e _ r B => ⟨1, one_pos,
    fun E hE => by obtain ⟨-, a2, -, a4, -⟩ := hE; rw [a2, a4]; exact hL⟩⟩⟩⟩⟩
/-! ### The level between 1 and 2: `… c | ϱ | C | e | r, B | g`. Maps 4 to 6 need `C e ≤ ϱ^{16a}`, so `C` must come before `e`. -/
def st_lvlR (Φ : st_Env → ℝ → Prop) : Prop :=
  ∀ (P Nc : ℕ) (k₀ : ℝ), ∃ κs : ℝ, 0 < κs ∧ ∀ κ, κ ≤ κs → ∃ Ls : ℕ, ∀ L, Ls ≤ L → ∀ (l₀ : ℝ≥0) (Cp c : ℝ),
  ∃ ρs : ℝ, 0 < ρs ∧ ∀ ρ, ρ ≤ ρs → ∃ C : ℝ, 1 ≤ C ∧ ∃ es : ℝ, 0 < es ∧ ∀ e, e ≤ es → ∀ r B : ℝ, ∃ gs : ℝ, 0 < gs ∧
  ∀ E : st_Env, E.Is P Nc k₀ κ L l₀ Cp c ρ e r B gs → Φ E C
theorem st_lvlR2 (h : st_lvlR Φ) : st_lvl2 Φ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨C, hC, es, h3, h⟩ := h ρ hρ
  exact ⟨es, h3, fun e he => ⟨C, hC, h e he⟩⟩
theorem st_lvl1R (h : st_lvl1 Φ) : st_lvlR Φ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨C, hC, ρs, h2, h⟩ := h L hL l₀ Cp c
  exact ⟨ρs, h2, fun ρ hρ => ⟨C, hC, h ρ hρ⟩⟩
/-- `e` small depending on the constant and on `ϱ`, `L`: what `bnd_Hyp5.a2_le`, `bnd_lemma4_first.hAρ` ask for. -/
theorem st_lvlR_e (δ : ℝ → ℝ → ℕ → ℝ) (hδ : ∀ C ρ L, 0 < δ C ρ L) (h : st_lvlR Φ) : st_lvlR fun E C => Φ E C ∧ E.e ≤ δ C E.q.ρ E.L :=
  fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨C, hC, es, h3, h⟩ := h ρ hρ
  refine ⟨C, hC, min es (δ C ρ L), lt_min h3 (hδ _ _ _), fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e (he.trans (min_le_left _ _)) r B
  refine ⟨gs, h4, fun E hE => ⟨h E hE, ?_⟩⟩
  obtain ⟨-, a2, -, a4, -, -, a7, -⟩ := hE
  rw [a2, a4, a7]; exact he.trans (min_le_right _ _)
/-- `g` small depending on everything, including the constant. -/
theorem st_lvlR_g (δ : ℝ → st_Prm → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (hδ : ∀ C q L Cp c e r B, 0 < δ C q L Cp c e r B) (h : st_lvlR Φ) :
    st_lvlR fun E C => Φ E C ∧ E.g ≤ δ C E.q E.L E.Cp E.c E.e E.r E.B := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨C, hC, es, h3, h⟩ := h ρ hρ
  refine ⟨C, hC, es, h3, fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e he r B
  refine ⟨min gs (δ C ⟨P, l₀, k₀, κ, ρ⟩ L Cp c e r B), lt_min h4 (hδ _ _ _ _ _ _ _ _), fun E hE =>
    ⟨h E (st_Is_g (min_le_left _ _) hE), ?_⟩⟩
  obtain ⟨-, a2, -, a4, a5, a6, a7, a8, a9, a10⟩ := hE
  rw [a2, a4, a5, a6, a7, a8, a9]; exact a10.trans (min_le_right _ _)
/-- Change of the constant by a function of `P, ℓ₀, k₀, κ₀, ϱ`, `L`, `C_D'`, `c`. -/
theorem st_lvlR_mono (f : st_Prm → ℕ → ℝ → ℝ → ℝ → ℝ) (hf : ∀ q L Cp c C, 1 ≤ C → 1 ≤ f q L Cp c C)
    (H : ∀ E : st_Env, E.Ok → ∀ C, 1 ≤ C → Φ E C → Ψ E (f E.q E.L E.Cp E.c C)) (h : st_lvlR Φ) : st_lvlR Ψ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨C, hC, es, h3, h⟩ := h ρ hρ
  refine ⟨f ⟨P, l₀, k₀, κ, ρ⟩ L Cp c C, hf _ _ _ _ _ hC, es, h3, fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e he r B
  refine ⟨gs, h4, fun E hE => ?_⟩
  have h5 := H E hE.1 C hC (h E hE)
  obtain ⟨-, a2, -, a4, a5, a6, -⟩ := hE
  rw [a2, a4, a5, a6] at h5
  exact h5
theorem st_lvlR_and (h : st_lvlR Φ) (h' : st_lvlR Ψ) : st_lvlR (st_both Φ Ψ) := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  obtain ⟨κs', h1', h'⟩ := h' P Nc k₀
  refine ⟨min κs κs', lt_min h1 h1', fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ (hκ.trans (min_le_left _ _))
  obtain ⟨Ls', h'⟩ := h' κ (hκ.trans (min_le_right _ _))
  refine ⟨max Ls Ls', fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L ((le_max_left _ _).trans hL) l₀ Cp c
  obtain ⟨ρs', h2', h'⟩ := h' L ((le_max_right _ _).trans hL) l₀ Cp c
  refine ⟨min ρs ρs', lt_min h2 h2', fun ρ hρ => ?_⟩
  obtain ⟨C, hC, es, h3, h⟩ := h ρ (hρ.trans (min_le_left _ _))
  obtain ⟨C', hC', es', h3', h'⟩ := h' ρ (hρ.trans (min_le_right _ _))
  refine ⟨max C C', hC.trans (le_max_left _ _), min es es', lt_min h3 h3', fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e (he.trans (min_le_left _ _)) r B
  obtain ⟨gs', h4', h'⟩ := h' e (he.trans (min_le_right _ _)) r B
  exact ⟨min gs gs', lt_min h4 h4', fun E hE => ⟨⟨C, hC, le_max_left _ _, h E (st_Is_g (min_le_left _ _) hE)⟩,
    ⟨C', hC', le_max_right _ _, h' E (st_Is_g (min_le_right _ _) hE)⟩⟩⟩
/-- Chaining 1 → R. -/
theorem st_lvl1R_chain (h : st_lvl1 Φ) (h' : st_lvlR Ψ) : st_lvlR fun E C => ∃ C₁, 1 ≤ C₁ ∧ C₁ ≤ C ∧ Φ E C₁ ∧ ∃ C₂, 1 ≤ C₂ ∧ C₂ ≤ C ∧
    Ψ { E with c := C₁ } C₂ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  obtain ⟨κs', h1', h'⟩ := h' P Nc k₀
  refine ⟨min κs κs', lt_min h1 h1', fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ (hκ.trans (min_le_left _ _))
  obtain ⟨Ls', h'⟩ := h' κ (hκ.trans (min_le_right _ _))
  refine ⟨max Ls Ls', fun L hL l₀ Cp c => ?_⟩
  obtain ⟨C, hC, ρs, h2, h⟩ := h L ((le_max_left _ _).trans hL) l₀ Cp c
  obtain ⟨ρs', h2', h'⟩ := h' L ((le_max_right _ _).trans hL) l₀ Cp C
  refine ⟨min ρs ρs', lt_min h2 h2', fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ (hρ.trans (min_le_left _ _))
  obtain ⟨C', hC', es', h3', h'⟩ := h' ρ (hρ.trans (min_le_right _ _))
  refine ⟨max C C', hC.trans (le_max_left _ _), min es es', lt_min h3 h3', fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e (he.trans (min_le_left _ _)) r B
  obtain ⟨gs', h4', h'⟩ := h' e (he.trans (min_le_right _ _)) r B
  exact ⟨min gs gs', lt_min h4 h4', fun E hE =>
    ⟨C, hC, le_max_left _ _, h E (st_Is_g (min_le_left _ _) hE), C', hC', le_max_right _ _, h' _ (st_Is_c hC (st_Is_g (min_le_right _ _) hE))⟩⟩
/-- Change of the constant at level 3 by any function of the parameters. -/
theorem st_lvl3_mono (f : st_Prm → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (hf : ∀ q L Cp c e r B C, 1 ≤ C → 1 ≤ f q L Cp c e r B C)
    (H : ∀ E : st_Env, E.Ok → ∀ C, 1 ≤ C → Φ E C → Ψ E (f E.q E.L E.Cp E.c E.e E.r E.B C)) (h : st_lvl3 Φ) : st_lvl3 Ψ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨es, h3, fun e he r B => ?_⟩
  obtain ⟨C, hC, gs, h4, h⟩ := h e he r B
  refine ⟨f ⟨P, l₀, k₀, κ, ρ⟩ L Cp c e r B C, hf _ _ _ _ _ _ _ _ hC, gs, h4, fun E hE => ?_⟩
  have h5 := H E hE.1 C hC (h E hE)
  obtain ⟨-, a2, -, a4, a5, a6, a7, a8, a9, -⟩ := hE
  rw [a2, a4, a5, a6, a7, a8, a9] at h5
  exact h5
/-- **A statement without a constant may be moved from level 3 down to level 0.** For 7b, 8a, 8b, … inside statements of lower level. -/
theorem st_lvl3_free {Ξ : st_Env → Prop} (h : st_lvl3 fun E _ => Ξ E) : st_lvl0 fun E _ => Ξ E := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ hκ
  refine ⟨1, le_rfl, Ls, fun L hL l₀ Cp c => ?_⟩
  obtain ⟨ρs, h2, h⟩ := h L hL l₀ Cp c
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ hρ
  refine ⟨es, h3, fun e he r B => ?_⟩
  obtain ⟨_, _, gs, h4, h⟩ := h e he r B
  exact ⟨gs, h4, h⟩

end levels

/-- Invariance of a covariance under all lattice isometries (this contains symmetry and translations). -/
def st_CovInv {L N : ℕ} (C : st_Cov L N) : Prop := ∀ (T : sY_Sym 4) x y, C (st_act T x) (st_act T y) = C x y
/-- Range below `r` in the sup distance. -/
def st_Range {L N : ℕ} (C : st_Cov L N) (r : ℝ) : Prop := ∀ x y, (∃ i, r ≤ |((y i - x i).valMinAbs : ℝ)|) → C x y = 0
/-- Smooth NEAR zero (one neighbourhood for all orders), even, depending on `Y`: what `Loc` needs of a function. `st_Germ_ext`
(RgStShare) gives a globally smooth function with the same germ. -/
structure st_Germ {L N : ℕ} [NeZero L] (F : st_Fn L N) (Y : Set (norm_Site 4 (L ^ N))) : Prop where
  smooth : ∀ᶠ φ in 𝓝 0, ContDiffAt ℝ ∞ F φ
  even : ∀ φ, F (-φ) = F φ
  dep : norm_Dep F Y
/-- Globally smooth, even, depending on `Y`. -/
structure st_Reg {L N : ℕ} [NeZero L] (F : st_Fn L N) (Y : Set (norm_Site 4 (L ^ N))) : Prop where
  smooth : ContDiff ℝ ∞ F
  even : ∀ φ, F (-φ) = F φ
  dep : norm_Dep F Y

namespace st_Env
variable (E : st_Env)
/-- `(ℓ/h)²`. -/
noncomputable def ra (s : Bool) : ℝ := ((E.H false : ℝ) / E.H s) ^ 2
noncomputable abbrev nv (s : Bool) (V : E.Pot) : ℝ := st_nV E.j (E.H s) V
noncomputable abbrev nvp (s : Bool) (V : E.Pot) : ℝ := st_nV (E.j + 1) (E.Hp s) V
/-- `‖φ‖_{h,Φ(Y)}` at scale `j`, and at scale `j+1`. -/
noncomputable def ph (s : Bool) (Y : Set E.Site) (φ : E.Fld) : ℝ := norm_PhiY (E.H s) ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P Y φ
noncomputable def php (s : Bool) (Y : Set E.Site) (φ : E.Fld) : ℝ := norm_PhiY (E.Hp s) ((E.L ^ (E.j + 1) : ℕ) : ℝ≥0) E.q.P Y φ
/-- What the maps 3 to 6 need of `A = V̂`: `A`, `U`, `V₊` are good, at both scales, with constant `C`. -/
structure Vok (C : ℝ) (γ : ℂ) (A : E.Pot) : Prop where
  a : E.Gd C A
  u : E.Gd C (E.fU A)
  up : E.Gdp C (E.fU A)
  v : E.Gdp C (E.fV γ A)
  γ : ‖γ‖ ≤ C * E.g ^ 2
/-- The regulated majorant with interpolation: supremum over `t(b) ∈ [0,1]` of
`∏_b 𝒢^{(q)}(b, φ+t(b)ζ) e^{q‖ζ‖²} (1+‖ζ‖_j)^r (1+‖ζ‖_{j+1})^r`. -/
noncomputable def Sup (q r : ℝ) (Y : Finset E.Bk) (φ ζ : E.Fld) : ℝ≥0∞ := ⨆ t : E.Bk → unitInterval, ENNReal.ofReal
  (∏ b ∈ Y, (E.R true q {b} (φ + (t b : ℝ) • ζ) * Real.exp (q * E.nz E.j b ζ ^ 2) *
    (1 + E.nz E.j b ζ) ^ r * (1 + E.nz (E.j + 1) b ζ) ^ r))
/-- The term of Map 3 with closure data `X`, `Y`, and `K⁽²⁾` on `W ⊆ Y`. -/
noncomputable def m3 (A : E.Pot) (k : E.Act) (X : Finset E.Bp) (Y W : Finset E.Bk) : E.Fn := fun φ =>
  (∏ b ∈ st_pre X \ Y, E.fIt A b φ) * ∫ ζ, (∏ b ∈ Y \ W, E.dI A b φ (WithLp.ofLp ζ)) * ext E.G k W (φ + WithLp.ofLp ζ) ∂(st_P E.Γ)
/-- The block average of `(φ/𝔥₊)²` over the blocks of `S`, in units of blocks of scale `j+1`. -/
noncomputable def u2 (S : Finset E.Bk) (φ : E.Fld) : ℝ := (((E.L : ℝ) ^ (E.j + 1)) ^ 4)⁻¹ * ∑ x ∈ st_sites S, (φ x / E.Hp true) ^ 2
open Classical in
/-- First part of the linearised `K⁽²⁾`: `I^Y (1-Loc_Y)(k/I)` for small `Y`, and `k(Y)` otherwise. -/
noncomputable def Lin1 (V : E.Pot) (k : E.Act) (Y : Finset E.Bk) : E.Fn := fun φ =>
  k Y φ - if Small E.G Y then (∏ b ∈ Y, st_I E.w V b φ) * st_VX (st_LocX Y (st_KI E.w V k Y)) (st_sites Y) φ else 0
/-- Second part: `1_{Y=b} e^{-V(b)} D_V W_V(b)[Q̇]`. -/
noncomputable def Lin2 (V : E.Pot) (k : E.Act) (Y : Finset E.Bk) : E.Fn := fun φ =>
  if Y.card = 1 then ∑ b ∈ Y, Complex.exp (-st_Vb V b φ) *
    ∑ x ∈ st_bl b, (st_Wb E.w (st_Q E.w V k) V x φ + st_Wb E.w V (st_Q E.w V k) x φ) else 0
/-- The linearisation of `K ↦ K⁽²⁾` at `K = 0`, formula (lin2). -/
noncomputable def Lin (V : E.Pot) (k : E.Act) : E.Act := fun Y => E.Lin1 V k Y + E.Lin2 V k Y
end st_Env
end Rg
