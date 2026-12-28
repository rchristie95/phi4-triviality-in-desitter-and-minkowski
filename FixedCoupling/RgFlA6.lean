import FixedCoupling.RgFlA5
import FixedCoupling.RgStComp
/-!
# Package STEPOK, part 6: `fl_StepEx`

**prop:step, its companions `st_Comp` and the clause `fl_QuadV` hold with common constants, for every `C_RG ≥ 32 C`.** The assembly is that of
`st_assembly`, with `C_RG` universally quantified: the levels put `C` of `SpecT_bdK` before `C_RG`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff
namespace Rg

private lemma flA_ofR {a b : ℝ} (h : a ≤ b) {x : ENNReal} (hx : x ≤ ENNReal.ofReal a) : x ≤ ENNReal.ofReal b :=
  hx.trans (ENNReal.ofReal_le_ofReal h)

set_option linter.unusedVariables false in
set_option maxHeartbeats 1000000 in
/-- **The step with every large `C_RG`**, in the frozen form. The threshold for `C_D'` is `1`. -/
theorem flA_stepEx : fl_StepEx := by
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6⟩, h7, h8, h9, h10, h11, h12, h13, h14⟩ := flA_specs
  have A2 := st_lvl2_and h3 (st_lvl2_and h4 (st_lvl2_and h5 h7))
  have A3 := st_lvl3_and h1 (st_lvl3_and h2 (st_lvl3_and h6 (st_lvl3_and h12 (st_lvl3_and h13 (st_lvl3_and h14 h0)))))
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κa, a1, A2⟩ := A2 P Nc k₀
  obtain ⟨κb, b1, A3⟩ := A3 P Nc k₀
  obtain ⟨κd, d1, S⟩ := st_comp P hP Nc hNc k₀ hk hk1
  refine ⟨min (min κa κb) κd, lt_min (lt_min a1 b1) d1, fun κ hκ hκ' => ?_⟩
  obtain ⟨La, A2⟩ := A2 κ (hκ'.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨Lb, A3⟩ := A3 κ (hκ'.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨Ld, S⟩ := S κ hκ (hκ'.trans (min_le_right _ _))
  refine ⟨max (max La Lb) Ld, fun L _ hL l₀ hl₀ => ⟨1, le_rfl, fun Cp hCp => ?_⟩⟩
  obtain ⟨ρa, a2, A2⟩ := A2 L ((le_max_left _ _).trans ((le_max_left _ _).trans hL)) l₀ Cp 1
  obtain ⟨ρb, b2, A3⟩ := A3 L ((le_max_right _ _).trans ((le_max_left _ _).trans hL)) l₀ Cp 1
  obtain ⟨ρd, d2, S⟩ := S L ((le_max_right _ _).trans hL) l₀ hl₀ Cp hCp
  refine ⟨min (min (min ρa ρb) (1 / 2)) ρd, lt_min (lt_min (lt_min a2 b2) (by norm_num)) d2, fun ρ hρ hρ'' => ?_⟩
  have hρ' : ρ ≤ min (min ρa ρb) (1 / 2) := hρ''.trans (min_le_left _ _)
  obtain ⟨ea, a3, A2⟩ := A2 ρ (hρ'.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨eb, b3, A3⟩ := A3 ρ (hρ'.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨Cc, hCc, S⟩ := S ρ hρ (hρ''.trans (min_le_right _ _))
  set e := min (min ea eb) 1 with he
  have e0 : 0 < e := lt_min (lt_min a3 b3) one_pos
  obtain ⟨C, hC, A2⟩ := A2 e ((min_le_left _ _).trans (min_le_left _ _))
  have hC0 : 0 < C := by linarith
  refine ⟨32 * C, by positivity, fun CR hCR => ⟨C, Cc, hC0, hCc, st_Mc (C * (1 + CR)), fun B hB => ?_⟩⟩
  have hCR0 : 0 < CR := by linarith
  obtain ⟨ga, a4, A2⟩ := A2 CR B
  obtain ⟨C', hC', gb, b4, A3⟩ := A3 e ((min_le_left _ _).trans (min_le_right _ _)) CR B
  obtain ⟨gd, d4, S⟩ := S CR hCR0 B hB
  refine ⟨min (min (min ga gb) 1) gd, C', lt_min (lt_min (lt_min a4 b4) one_pos) d4, by linarith, ?_⟩
  intro N j σ aD a T hsc g gp hg hgs' hgp hgp' Vb Kb γ hbg V K hV hK hKb
  have hgs : g ≤ min (min ga gb) 1 := hgs'.trans (min_le_left _ _)
  have hcomp := S N j σ aD a T hsc g gp hg (hgs'.trans (min_le_right _ _)) hgp hgp' Vb Kb γ hbg V K hV hK hKb
  let E : st_Env := ⟨Nc, L, N, j, inferInstance, ⟨P, l₀, k₀, κ, ρ⟩, Cp, 1, e, CR, B, g, gp, σ, aD, a, T⟩
  have hOk : E.Ok := ⟨hP, hNc, hk, hk1, hκ, hsc, hl₀, hCp, le_rfl, hρ, lt_of_le_of_lt (hρ'.trans (min_le_right _ _)) (by norm_num), e0,
    min_le_right _ _, hCR0, hB, hg, hgs.trans (min_le_right _ _), hgp, hgp'⟩
  have hD : E.Dat γ Vb Kb V K := ⟨hbg, hV, hK, hKb⟩
  have hg0 : (0 : ℝ) ≤ g := hg.le
  have hgp0 : (0 : ℝ) ≤ gp := by linarith
  obtain ⟨⟨C₁, c1, c1', F1⟩, _, _, m1, ⟨C₂, c2, c2', F2⟩, _, _, m2, ⟨C₃, c3, c3', F3⟩, C₄, c4, c4', F4⟩ :=
    A2 E ⟨hOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgs.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨⟨_, _, _, G1⟩, _, _, _, ⟨_, _, _, G2⟩, _, _, _, ⟨_, _, _, G3⟩, _, _, n3, ⟨D₄, d4, d4', G4⟩, _, _, n4, ⟨D₅, d5, d5', G5⟩, _, _, n5,
      ⟨D₆, d6, d6', G7⟩, _, _, _, G6⟩ :=
    A3 E ⟨hOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgs.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have k2 : C₂ ≤ C := c2'.trans m1
  have k3 : C₃ ≤ C := c3'.trans (m2.trans m1)
  have k4 : C₄ ≤ C := c4'.trans (m2.trans m1)
  have k5 : D₄ ≤ C' := d4'.trans (by linarith)
  have k6 : D₅ ≤ C' := d5'.trans (by linarith)
  have k7 : D₆ ≤ C' := d6'.trans (by linarith)
  have hMc : ∀ m n, st_Mc (C₃ * (1 + CR)) m n ≤ st_Mc (C * (1 + CR)) m n := fun m n => by unfold st_Mc; gcongr
  have nn : ∀ (j) (h : ℝ) (V : st_Pot L N), 0 ≤ st_nV j h V := fun _ _ _ => norm_nonneg _
  refine ⟨?_, hcomp, ?_⟩
  · exact {
      adm := G1 _ _ _ _ _ hD
      intK := (G6 _ _ _ _ _ hD).1
      intZ := (G6 _ _ _ _ _ hD).2
      exact := G2 _ _ _ _ _ hD
      bdK := F1 _ _ _ _ _ hD (by show 32 * C₁ ≤ CR; linarith)
      bdV := (F2 _ _ _ _ _ hD).trans (mul_le_mul_of_nonneg_right k2 (by have := ENNReal.toReal_nonneg (a := st_nK E.q 1 E.g K); positivity))
      bdD := fun m n dV dK h1 h2 h3 => by
        obtain ⟨u, u', v⟩ := F3 _ _ _ _ _ hD m n dV dK h1 h2 h3
        refine ⟨u, u', flA_ofR ?_ v⟩
        have := hMc m n
        have hB' : (0:ℝ) ≤ 1 + B := by linarith
        show (if n = 0 then st_Mc (C₃ * (1 + CR)) m n * (1 + B) ^ 3 * g ^ (3 - m : ℝ) else st_Mc (C₃ * (1 + CR)) m n * g ^ (-m - 9 / 4 * (n - 1) : ℝ)) ≤ _
        split_ifs <;> gcongr
      contr := G3 _ _ _ _ _ hD
      Wl := fun b => flA_ofR (by gcongr) ((F4 _ _ _ _ _ hD).1 b)
      Wh := fun b => flA_ofR (by gcongr) ((F4 _ _ _ _ _ hD).2 b)
      locV := fun V' K' _ _ _ => h8 E hOk γ V V' K K'
      locK := fun V' K' _ _ _ => h9 E hOk γ V V' K K'
      sym := fun T h h' V' K' hV' hK' ha => h10 E hOk γ T h h' V V' K K' hK ha hV' hK'
      bg := h11 E hOk γ Vb Kb hbg
      bgV := st_bgV_of (h11 E hOk γ Vb Kb hbg)
      dfK := (G4 _ _ _ _ _ hD).trans (by
        have := nn j (mom_l l₀ L j) (V - Vb)
        show _ + ENNReal.ofReal (D₄ * g ^ 2 * st_nV j (mom_l l₀ L j) (V - Vb)) ≤ _
        gcongr)
      dfV := (G5 _ _ _ _ _ hD).trans (mul_le_mul_of_nonneg_right k6 (by
        have a := nn E.j (E.H false) (V - Vb)
        have b := ENNReal.toReal_nonneg (a := st_nK E.q 1 E.g (K - Kb))
        have : 0 ≤ E.g := hg0
        positivity)) }
  · refine (G7 _ _ _ _ _ hD).trans (mul_le_mul_of_nonneg_right k7 ?_)
    have a := nn E.j (mom_l E.q.l₀ E.L E.j) (V - Vb)
    have b := ENNReal.toReal_nonneg (a := st_nK E.q 1 E.g (K - Kb))
    positivity

set_option linter.unusedVariables false in
/-- How it is used: every theorem of the form `fl_Pre2` holds together with the step, for common constants. -/
theorem flA_use {Φ : ∀ (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CL CR Cc : ℝ) (Mc : ℕ → ℕ → ℝ), Prop} (h : fl_Pre2 Φ) :
    fl_Pre fun Nc L _ q Cp CL CR Cc Mc => fl_StepOK Nc L q Cp CL CR Cc Mc ∧ Φ Nc L q Cp CL CR Cc Mc := fl_use flA_stepEx h
end Rg
