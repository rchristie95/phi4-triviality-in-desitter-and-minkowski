import FixedCoupling.RgStFinal
/-!
# Companions of prop:step

Two bounds that the later sections of the draft use and `st_PropStep` does not state. `st_comp` has the hypotheses of `st_PropStep` and its order of
constants, and holds for EVERY number `C_RG > 0` (`CR`), in particular for that of `st_propStep`; `st_propStep_comp` is prop:step and both bounds
with the same constants.
* (a) the bound of `K₊` with the better weight `A₊^{1+1/10000}`, `1/10000 = ξ/16`;
* (b) the bound of `W_{w+Γ}[V₊]` on blocks of scale `j+1` at zero field, for `ℓ_{j+1}` and `𝔥_{j+1}`: clause (iii) at the next scale, without the
  hypothesis that `V₊` lies in the domain there.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff
namespace Rg
open st_Env

/-- The two bounds. `C` is the constant. -/
structure st_Comp {L N j : ℕ} [NeZero L] (q : st_Prm) (g gp B C : ℝ) (w Γ : st_Cov L N) (γ : ℂ) (V : st_Pot L N) (K : st_Act L N j) : Prop where
  /-- (a). -/
  bdK : st_nK q (1 + 1 / 10000) gp (st_oK w Γ γ V K) ≤ ENNReal.ofReal (C * ((1 + B) ^ 3 * g ^ 3 + (st_nK q 1 g K).toReal))
  /-- (b) at `ℓ_{j+1}`. -/
  Wl : ∀ b : st_Blk L N (j + 1), norm_T (st_Ph q N (j + 1) (mom_l q.l₀ L (j + 1))) (st_WB (w + Γ) (st_oV w Γ γ V K) b) 0 ≤
    ENNReal.ofReal (C * (1 + B) ^ 2 * gp ^ 2)
  /-- (b) at `𝔥_{j+1}`. -/
  Wh : ∀ b : st_Blk L N (j + 1), norm_T (st_Ph q N (j + 1) (st_h q.k₀ L (j + 1) gp)) (st_WB (w + Γ) (st_oV w Γ γ V K) b) 0 ≤
    ENNReal.ofReal (C * (1 + B ^ 2 * gp) * gp ^ (1 / 2 : ℝ))

/-- The specifications needed, proved again as in `st_propStep`. -/
theorem st_comp_specs : Spec4a ∧ Spec4b ∧ Spec7a ∧ Spec2b ∧ Spec2f ∧ Spec7j := by
  have h1f : Spec1f := st_1f
  have h2a : Spec2a := st_2a
  have h2b : Spec2b := st_2b
  have h1a : Spec1a := st_1a
  have h1b : Spec1b := st_1b
  have h1c : Spec1c := st_1c
  have h1d : Spec1d := st_1d
  have h1e : Spec1e := st_1e
  have h1j : Spec1j := st_1j
  have h2c : Spec2c := st_2c h1a h1b h1d h1j
  have h1h : Spec1h := st_1h
  have h3j : Spec3j := st_3j
  have h2i : Spec2i := st_2i h1a h1b h1e h1j h3j
  have h3f : Spec3f := st_3f
  have h2d : Spec2d := st_2d h1a h1b h1c h1d h1e h1f h1h h2c h2i h3f h3j
  have h2e : Spec2e := st_2e h1a h1b h1c h1d
  have h2g : Spec2g := st_2g h1a h1b h1c h1d h1e h1f h1j h2c h2d h2e h2i h3j
  have h1g : Spec1g := st_1g
  have h2f : Spec2f := st_2f h1a h1c h1e h2d h2e
  have h3d : Spec3d := st_3d h1j
  have h4f : Spec4f := st_4f h1j h2e h2f
  have h4m : Spec4m := st_4m
  have h3g : Spec3g := st_3g h1a h1g h1j h2a h2e h2f h3d h4f h4m
  have h4a : Spec4a := st_4a h1f h2a h2b h2g h3g
  have h4b : Spec4b := st_4b h1f h2a h2b h2g h3g
  have h3h : Spec3h := st_3h h1a h1g h1j h2a h2b h2e h2f h3d h4f h4m
  have h4e : Spec4e := st_4e h2e h2f
  have h6e : Spec6e := st_6e h1a h2e
  have h5d : Spec5d := st_5d
  have h6f : Spec6f := st_6f h1a h2a h2e h5d
  have h7a : Spec7a := st_7a h1a h1g h1j h2a h2b h2e h2f h3g h3h h4b h4e h6e h6f
  have h5c : Spec5c := st_5c
  have h4c : Spec4c := st_4c
  have h4d : Spec4d := st_4d
  have h4g : Spec4g := st_4g h1f h2a h2b h2g
  have h5h : Spec5h := st_5h
  have h7p : Spec7p := st_7p h1j h2b h2e h2f h4c h4d h4e h4g h5h h6f
  have h7b : Spec7b := st_7b h5c h6f h7p
  have h6a : Spec6a := st_6a
  have hT_int : SpecT_int := st_T_int h4a h4b h7a h7b h6a
  have h6g : Spec6g := st_6g h1a h2a h2e h5d
  have hT_adm : SpecT_adm := st_T_adm h4a h4b h7a h7b h6e h6g
  have h5e : Spec5e := st_5e
  have h6b : Spec6b := st_6b h5e
  have h6c : Spec6c := st_6c h1a h2a
  have h6d : Spec6d := st_6d h6c
  have hT_exact : SpecT_exact := st_T_exact h4a h4b h7a h7b h6a h6b h6d h6e h6f
  have h1k : Spec1k := st_1k
  have h4k : Spec4k := st_4k h1g h1k h2a h2e h2f
  have h4l : Spec4l := st_4l h1j
  have h5g : Spec5g := st_5g
  have h4j : Spec4j := st_4j h2e h2f
  have h2h : Spec2h := st_2h h1a h1b h1c h1d h1f h2c h2i
  have h4i : Spec4i := st_4i h2e h2f
  have h5f : Spec5f := st_5f
  have h7e : Spec7e := st_7e h2b h2h h4i h5f h6f
  have h5a : Spec5a := st_5a
  have h5b : Spec5b := st_5b
  have h7c : Spec7c := st_7c h4i h5a h5b h5c h5f h6f h7p
  have h1i : Spec1i := st_1i
  have h7d : Spec7d := st_7d h1a h1b h1c h1d h1f h1g h1i h1j h2b h2c h2e h2f h2g h2i h4c h4d h4g h4i h5a h5b h5c h5f h5h h6f
  have h7f : Spec7f := st_7f h6f h7b h7c h7d
  have h7g : Spec7g := st_7g h2h h4j h6f h6g h7b h7e h7f
  have h7h : Spec7h := st_7h h4j h6f h6g h7b h7g
  have h7i : Spec7i := st_7i h4k h4l h5g h6f h6g h7b h7h
  have h7j : Spec7j := st_rough_input h4b h7a h7i
  exact ⟨h4a, h4b, h7a, h2b, h2f, h7j⟩

theorem st_comp_a (h4a : Spec4a) (h7j : Spec7j) : st_lvlR (st_all fun E C γ _ _ V K =>
    st_nK E.q (1 + 1 / 10000) E.gp (st_oK E.w E.Γ γ V K) ≤ ENNReal.ofReal (C * ((1 + E.B) ^ 3 * E.g ^ 3 + (st_nK E.q 1 E.g K).toReal))) := by
  refine st_lvlR_mono (fun _ _ _ _ C => C) (fun _ _ _ _ _ h => h) ?_ (st_lvl1R_chain (st_lvl1_and h4a st_small) h7j)
  rintro E hE C hC ⟨C₁, c1, c1', ⟨⟨D₁, d1, d1', F1⟩, _, _, _, F2⟩, C₂, c2, c2', F3⟩ γ Vb Kb V K H
  have hI := st_Dat_In hE F2 H
  have hγ : ‖γ‖ ≤ C₁ * E.g ^ 2 := (F1 γ Vb Kb H.bg).trans (mul_le_mul_of_nonneg_right d1' (sq_nonneg _))
  have hf : st_nK E.q 1 E.g K ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top H.bd
  have n0 := ENNReal.toReal_nonneg (a := st_nK E.q 1 E.g K)
  have hI' : E.In (st_nK E.q 1 E.g K).toReal V (st_K0 K) :=
    ⟨hI.V, hI.adm, n0, (ENNReal.toReal_le_of_le_ofReal hI.l0 H.bd).trans hI.l1, by rw [ENNReal.ofReal_toReal hf]; exact st_nK_K0 _ _ _ _, hI.z⟩
  refine (F3 _ γ V _ hγ ((st_In_c _).2 hI')).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right c2' ?_))
  have := hE.B1; have := hE.g0
  positivity

theorem st_comp_b (h4a : Spec4a) (h4b : Spec4b) (h7a : Spec7a) (h2b : Spec2b) (h2f : Spec2f) : st_lvl1 (st_all fun E C γ _ _ V K =>
    (∀ b : E.Bp, norm_T (st_Ph E.q E.N (E.j + 1) (E.Hp false)) (st_WB (E.w + E.Γ) (st_oV E.w E.Γ γ V K) b) 0 ≤
      ENNReal.ofReal (C * (1 + E.B) ^ 2 * E.gp ^ 2)) ∧
    ∀ b : E.Bp, norm_T (st_Ph E.q E.N (E.j + 1) (E.Hp true)) (st_WB (E.w + E.Γ) (st_oV E.w E.Γ γ V K) b) 0 ≤
      ENNReal.ofReal (C * (1 + E.B ^ 2 * E.gp) * E.gp ^ (1 / 2 : ℝ))) := by
  refine st_lvl1_mono (fun _ _ k₀ _ _ l₀ _ _ C => (1 + 8 * ((l₀ : ℝ) / k₀) ^ 2) * C ^ 3) (fun _ _ k₀ _ _ l₀ _ _ C h => ?_) ?_
    (st_lvl1_and h2f (st_lvl1_chain (st_data h4a h4b h7a) h2b))
  · have : 1 ≤ C ^ 3 := one_le_pow₀ h
    have : 0 ≤ ((l₀ : ℝ) / k₀) ^ 2 := by positivity
    nlinarith
  rintro E hE C hC ⟨⟨C₁, l1, c1, h1⟩, C₂, l2, c2, C₃, l3, c3, h3, C₄, l4, c4, h4⟩ γ Vb Kb V K hD
  have g0 := hE.g0
  have B1 := hE.B1
  have k0 := hE.k0
  have p0 : 0 < E.gp := by have := hE.gp0; linarith
  have hgp : E.g ≤ 2 * E.gp := by have := hE.gp0; linarith
  have C0 : 0 ≤ C := by linarith
  set A : E.Pot := st_oV E.w E.Γ γ V K with hA
  have G : E.Gdp C₃ A := (h3 γ Vb Kb V K hD).vok.v
  have n1 : 0 ≤ E.nvp false A := norm_nonneg _
  have n2 : 0 ≤ E.nvp true A := norm_nonneg _
  have a1 : E.nvp false A ≤ C * ((1 + E.B) * E.gp) := G.nrm.trans (by gcongr; linarith)
  have q0 : 0 < E.g ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos g0 _
  have r0 : 0 < E.gp ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos p0 _
  have q2 : (E.g ^ (1 / 2 : ℝ)) ^ 2 = E.g := by rw [← Real.rpow_natCast, ← Real.rpow_mul g0.le]; norm_num
  have r2 : (E.gp ^ (1 / 2 : ℝ)) ^ 2 = E.gp := by rw [← Real.rpow_natCast, ← Real.rpow_mul p0.le]; norm_num
  have qr : E.g ^ (1 / 2 : ℝ) ≤ 2 * E.gp ^ (1 / 2 : ℝ) := by nlinarith
  have a2 : E.nvp true A ≤ C * (1 + E.B * E.g ^ (1 / 2 : ℝ)) := ((h4 true A).2.2.2.2 G).trans (by gcongr; linarith)
  have w0 : 0 ≤ ((E.q.l₀ : ℝ) / E.q.k₀) ^ 2 := by positivity
  have z : ∀ s (b : E.Bp), E.php s (st_nb 15 b) 0 = 0 := fun s b => map_zero _
  have BB : 0 ≤ E.B := by linarith
  refine ⟨fun b => ?_, fun b => ?_⟩
  · refine ((h1 false A A 0).2.2 b).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [z, stB_ra_false hE]
    calc _ ≤ C * 1 * (C * ((1 + E.B) * E.gp)) * (C * ((1 + E.B) * E.gp)) * (1 + 0) ^ 6 := by gcongr
      _ = 1 * C ^ 3 * (1 + E.B) ^ 2 * E.gp ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · refine ((h1 true A A 0).2.2 b).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [z, stB_ra_true hE]
    have e1 : (1 + E.B * E.g ^ (1 / 2 : ℝ)) ^ 2 ≤ 4 * (1 + E.B ^ 2 * E.gp) := by
      have : (E.B * E.g ^ (1 / 2 : ℝ)) ^ 2 = E.B ^ 2 * E.g := by rw [mul_pow, q2]
      have h : E.B ^ 2 * E.g ≤ E.B ^ 2 * (2 * E.gp) := by gcongr
      nlinarith [sq_nonneg (1 - E.B * E.g ^ (1 / 2 : ℝ))]
    calc _ ≤ C * (((E.q.l₀ : ℝ) / E.q.k₀) ^ 2 * E.g ^ (1 / 2 : ℝ)) * (C * (1 + E.B * E.g ^ (1 / 2 : ℝ))) * (C * (1 + E.B * E.g ^ (1 / 2 : ℝ))) * (1 + 0) ^ 6 := by
          gcongr
      _ = ((E.q.l₀ : ℝ) / E.q.k₀) ^ 2 * C ^ 3 * (1 + E.B * E.g ^ (1 / 2 : ℝ)) ^ 2 * E.g ^ (1 / 2 : ℝ) := by ring
      _ ≤ ((E.q.l₀ : ℝ) / E.q.k₀) ^ 2 * C ^ 3 * (4 * (1 + E.B ^ 2 * E.gp)) * (2 * E.gp ^ (1 / 2 : ℝ)) := by gcongr
      _ = 8 * ((E.q.l₀ : ℝ) / E.q.k₀) ^ 2 * C ^ 3 * (1 + E.B ^ 2 * E.gp) * E.gp ^ (1 / 2 : ℝ) := by ring
      _ ≤ _ := by gcongr; linarith

/-- The statement of the companion: hypotheses and order of constants as in `st_PropStep`; the constant `C` comes after `ϱ` and before `C_RG`
(`CR`), which is any positive number. -/
def st_CompStep : Prop :=
  ∀ P : ℕ, 3 ≤ P → ∀ Nc : ℕ, 2 * P + 15 ≤ 2 * Nc → ∀ k₀ : ℝ, 0 < k₀ → k₀ ≤ 1 → ∃ κs : ℝ, 0 < κs ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κs →
  ∃ Ls : ℕ, ∀ (L : ℕ) [NeZero L], Ls ≤ L → ∀ l₀ : ℝ≥0, (L : ℝ) ^ (2 * P + 9) ≤ l₀ → ∀ Cp : ℝ, 1 ≤ Cp →
  ∃ ρs : ℝ, 0 < ρs ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρs → ∃ C : ℝ, 0 < C ∧ ∀ CR : ℝ, 0 < CR → ∀ B : ℝ, 1 ≤ B →
  ∃ gs : ℝ, 0 < gs ∧ ∀ (N j : ℕ) (σ aD a T : ℝ), mom_Scale P L N j j σ aD a T 1 →
  ∀ g gp : ℝ, 0 < g → g ≤ gs → g / 2 ≤ gp → gp ≤ 2 * g →
  ∀ (Vb : st_Pot L N) (Kb : st_Act L N j) (γ : ℂ),
    st_Bg ⟨P, l₀, k₀, κ, ρ⟩ g Cp (8 * CR) (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) Vb Kb γ →
  ∀ (V : st_Pot L N) (K : st_Act L N j), st_DB j g B Cp V → st_Adm K →
    st_nK ⟨P, l₀, k₀, κ, ρ⟩ 1 g K ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3) →
    st_Comp ⟨P, l₀, k₀, κ, ρ⟩ g gp B C (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ V K

/-- **The better weight of `K₊`, and the bound of `W₊[V₊]` on the blocks of the next scale.** -/
theorem st_comp : st_CompStep := by
  obtain ⟨h4a, h4b, h7a, h2b, h2f, h7j⟩ := st_comp_specs
  have A := st_lvlR_and (st_comp_a h4a h7j) (st_lvl1R (st_comp_b h4a h4b h7a h2b h2f))
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κs, a1, A⟩ := A P Nc k₀
  refine ⟨κs, a1, fun κ hκ hκ' => ?_⟩
  obtain ⟨Ls, A⟩ := A κ hκ'
  refine ⟨Ls, fun L _ hL l₀ hl₀ Cp hCp => ?_⟩
  obtain ⟨ρs, a2, A⟩ := A L hL l₀ Cp 1
  refine ⟨min ρs (1 / 2), lt_min a2 (by norm_num), fun ρ hρ hρ' => ?_⟩
  obtain ⟨C, hC, es, a3, A⟩ := A ρ (hρ'.trans (min_le_left _ _))
  refine ⟨C, by linarith, fun CR hR B hB => ?_⟩
  obtain ⟨gs, a4, A⟩ := A (min es 1) (min_le_left _ _) CR B
  refine ⟨min gs 1, lt_min a4 one_pos, ?_⟩
  intro N j σ aD a T hsc g gp hg hgs hgp hgp' Vb Kb γ hbg V K hV hK hKb
  let E : st_Env := ⟨Nc, L, N, j, inferInstance, ⟨P, l₀, k₀, κ, ρ⟩, Cp, 1, min es 1, CR, B, g, gp, σ, aD, a, T⟩
  have hOk : E.Ok := ⟨hP, hNc, hk, hk1, hκ, hsc, hl₀, hCp, le_rfl, hρ, lt_of_le_of_lt (hρ'.trans (min_le_right _ _)) (by norm_num),
    lt_min a3 one_pos, min_le_right _ _, hR, hB, hg, hgs.trans (min_le_right _ _), hgp, hgp'⟩
  have hD : E.Dat γ Vb Kb V K := ⟨hbg, hV, hK, hKb⟩
  obtain ⟨⟨C₁, c1, c1', F1⟩, C₂, c2, c2', F2⟩ := A E ⟨hOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgs.trans (min_le_left _ _)⟩
  have hB0 : 0 ≤ 1 + B := by linarith
  have hp0 : 0 < gp := by linarith
  have n0 := ENNReal.toReal_nonneg (a := st_nK E.q 1 E.g K)
  refine ⟨(F1 _ _ _ _ _ hD).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right c1' ?_)),
    fun b => ((F2 _ _ _ _ _ hD).1 b).trans (ENNReal.ofReal_le_ofReal ?_), fun b => ((F2 _ _ _ _ _ hD).2 b).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have : 0 ≤ (1 + B) ^ 3 * g ^ 3 := by positivity
    exact add_nonneg this n0
  · show C₂ * (1 + B) ^ 2 * gp ^ 2 ≤ C * (1 + B) ^ 2 * gp ^ 2
    gcongr
  · show C₂ * (1 + B ^ 2 * gp) * gp ^ (1 / 2 : ℝ) ≤ C * (1 + B ^ 2 * gp) * gp ^ (1 / 2 : ℝ)
    gcongr

/-- (a) in the form of clause (ii): with `C (1 + C_RG)` in place of `C_RG`. -/
theorem st_Comp.bdK' {L N j : ℕ} [NeZero L] {q : st_Prm} {g gp B C CR : ℝ} {w Γ : st_Cov L N} {γ : ℂ} {V : st_Pot L N} {K : st_Act L N j}
    (h : st_Comp q g gp B C w Γ γ V K) (hC : 0 ≤ C) (hR : 0 ≤ CR) (hB : 1 ≤ B) (hg : 0 < g) (hgp : g / 2 ≤ gp)
    (hK : st_nK q 1 g K ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3)) :
    st_nK q (1 + 1 / 10000) gp (st_oK w Γ γ V K) ≤ ENNReal.ofReal (8 * C * (1 + CR) * (1 + B) ^ 3 * gp ^ 3) := by
  refine h.bdK.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hK
  have h2 : g ^ 3 ≤ 8 * gp ^ 3 := by
    calc g ^ 3 ≤ (2 * gp) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ C * ((1 + B) ^ 3 * g ^ 3 + CR * (1 + B) ^ 3 * g ^ 3) := by gcongr
    _ = C * (1 + CR) * (1 + B) ^ 3 * g ^ 3 := by ring
    _ ≤ C * (1 + CR) * (1 + B) ^ 3 * (8 * gp ^ 3) := by gcongr
    _ = _ := by ring

/-- **prop:step together with its companions**, all with the same constants, for the same data. -/
theorem st_propStep_comp :
    ∀ P : ℕ, 3 ≤ P → ∀ Nc : ℕ, 2 * P + 15 ≤ 2 * Nc → ∀ k₀ : ℝ, 0 < k₀ → k₀ ≤ 1 → ∃ κs : ℝ, 0 < κs ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κs →
    ∃ Ls : ℕ, ∀ (L : ℕ) [NeZero L], Ls ≤ L → ∀ l₀ : ℝ≥0, (L : ℝ) ^ (2 * P + 9) ≤ l₀ → ∀ Cp : ℝ, 1 ≤ Cp →
    ∃ ρs : ℝ, 0 < ρs ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρs → ∃ CL CR C : ℝ, 0 < CL ∧ 0 < CR ∧ 0 < C ∧ ∃ Mc : ℕ → ℕ → ℝ, ∀ B : ℝ, 1 ≤ B →
    ∃ gs CB : ℝ, 0 < gs ∧ 0 < CB ∧ ∀ (N j : ℕ) (σ aD a T : ℝ), mom_Scale P L N j j σ aD a T 1 →
    ∀ g gp : ℝ, 0 < g → g ≤ gs → g / 2 ≤ gp → gp ≤ 2 * g →
    ∀ (Vb : st_Pot L N) (Kb : st_Act L N j) (γ : ℂ),
      st_Bg ⟨P, l₀, k₀, κ, ρ⟩ g Cp (8 * CR) (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) Vb Kb γ →
    ∀ (V : st_Pot L N) (K : st_Act L N j), st_DB j g B Cp V → st_Adm K →
      st_nK ⟨P, l₀, k₀, κ, ρ⟩ 1 g K ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * g ^ 3) →
      st_Concl ⟨P, l₀, k₀, κ, ρ⟩ g gp B Cp CL CR CB Mc (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ Vb Kb V K ∧
      st_Comp ⟨P, l₀, k₀, κ, ρ⟩ g gp B C (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a T) γ V K := by
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κa, a1, S⟩ := st_propStep P hP Nc hNc k₀ hk hk1
  obtain ⟨κb, b1, R⟩ := st_comp P hP Nc hNc k₀ hk hk1
  refine ⟨min κa κb, lt_min a1 b1, fun κ hκ hκ' => ?_⟩
  obtain ⟨La, S⟩ := S κ hκ (hκ'.trans (min_le_left _ _))
  obtain ⟨Lb, R⟩ := R κ hκ (hκ'.trans (min_le_right _ _))
  refine ⟨max La Lb, fun L _ hL l₀ hl₀ Cp hCp => ?_⟩
  obtain ⟨ρa, a2, S⟩ := S L ((le_max_left _ _).trans hL) l₀ hl₀ Cp hCp
  obtain ⟨ρb, b2, R⟩ := R L ((le_max_right _ _).trans hL) l₀ hl₀ Cp hCp
  refine ⟨min ρa ρb, lt_min a2 b2, fun ρ hρ hρ' => ?_⟩
  obtain ⟨CL, CR, hL0, hR0, Mc, S⟩ := S ρ hρ (hρ'.trans (min_le_left _ _))
  obtain ⟨C, hC0, R⟩ := R ρ hρ (hρ'.trans (min_le_right _ _))
  refine ⟨CL, CR, C, hL0, hR0, hC0, Mc, fun B hB => ?_⟩
  obtain ⟨ga, CB, a3, hCB, S⟩ := S B hB
  obtain ⟨gb, b3, R⟩ := R CR hR0 B hB
  refine ⟨min ga gb, CB, lt_min a3 b3, hCB, fun N j σ aD a T hsc g gp hg hgs hgp hgp' Vb Kb γ hbg V K hV hK hKb => ⟨?_, ?_⟩⟩
  · exact S N j σ aD a T hsc g gp hg (hgs.trans (min_le_left _ _)) hgp hgp' Vb Kb γ hbg V K hV hK hKb
  · exact R N j σ aD a T hsc g gp hg (hgs.trans (min_le_right _ _)) hgp hgp' Vb Kb γ hbg V K hV hK hKb
end Rg
