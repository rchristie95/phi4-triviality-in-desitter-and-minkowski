import FixedCoupling.RgSmcC19
/-!
# Prop. A, part C20: `smc_Cx` exists for every point of the path
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam}

theorem smc_cx_ev (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HD : sm_D F K) (HT : sm_Ty F K) (Hd : sm_dec F K) {C₀ : ℝ} (C₀0 : 0 < C₀) : ∃ (K0 M Cj CΘ Cs : ℝ) (k c' : ℕ), 1 ≤ K0 ∧ 0 ≤ Cj ∧ ∀ Pl : ℕ, c' + 20 ≤ Pl →
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → ∃ (QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ) (ωQ : F.Site a → ℝ)
    (Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ) (ϖ : F.Site a → ℝ) (zb : ℝ) (Θ : F.Fld a → ℝ), smc_Cx F K0 M Cj CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ ∧
      ∀ J u, sm_LP F a (sm_Rb a) C₀ J u → smb_St F a t k (c' + 9) Cs M (sm_Rb a / a) J u Θ (fun x χ => fderiv ℝ (smb_lZ F a t QW Q3 EY) χ (u x)) zb := by
  obtain ⟨K0, k, K1, hY⟩ := smc_Yy_ev B D HD Hd
  obtain ⟨M, M1, hTy⟩ := HT 20
  obtain ⟨CΘ, CΘ0, hΘ⟩ := sh1_Typ_cut
  obtain ⟨Cj, c', Cj0, hlast⟩ := B.last sh_k (4 * M) smb_k.1 smb_k.2 (by linarith)
  obtain ⟨Cω, hl⟩ := B.lump
  refine ⟨K0, M, Cj, CΘ, smc_cS F C₀ Cj CΘ Cω, k, c', K1, Cj0.le, fun Pl hPl => ?_⟩
  filter_upwards [hY Pl (by omega), hTy, hlast, hl, D.c1.choose_spec, smb_Rb_ev one_pos, smb_Rb_big B (show (0 : ℝ) ≤ 200 by norm_num), smb_lump B, sm_LL.eventually_ge_atTop (max C₀ 1), smb_y_top.eventually_ge_atTop (10 ^ 4)]
    with a hY hTy last hl c1 Rb1 Rb lu lC y4 t ht
  have Y := hY t ht
  have g0 := Y.Z.g0
  have g1 : F.g a < 1 := by linarith [Y.Z.g3]
  obtain ⟨⟨QW, Q3, EY, L, ωQ, Ker, T⟩, ϖ, zb, Co⟩ := last t ht.1
  obtain ⟨Θ, cΘ, oΘ, sΘ⟩ := hΘ (F.par a) (F.m a) M (F.g a) (by linarith) g0 g1
  have sC := c1.2.1
  have hK : (F.C1 a)⁻¹.IsSymm := by unfold Matrix.IsSymm; rw [Matrix.transpose_nonsing_inv, sC]
  have X : smc_Cx F K0 M Cj CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ := ⟨Y, M1, Cj0.le, CΘ0.le, hPl, y4, hK, L, T, Co, cΘ, oΘ, sΘ, by
    have l0 : 0 < bx_LL a := by linarith [Y.Z.l1]
    refine Real.sqrt_le_iff.2 ⟨by positivity, (hTy t ht).trans (le_of_eq ?_)⟩
    rw [← inv_pow, ← inv_pow, ← pow_mul]⟩
  refine ⟨QW, Q3, EY, ωQ, Ker, ϖ, zb, Θ, X, fun J u HL => smc_St0 X C₀0 lC Rb1 Rb (hl t ht.1) ⟨(lu t ht.1).1, fun x => ((lu t ht.1).2 x).1⟩ HL⟩
end Rg
