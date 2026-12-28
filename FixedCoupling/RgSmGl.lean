import FixedCoupling.RgSmGl5

/-!
# The glue: the statements of `RgSmDef3` with the critical flow, the flow with the lump, the last step and the comparison with the infinite lattice give the main Claim
-/
open Filter Topology FlatTriviality
namespace Rg

/-- All packages, for one family. -/
theorem sm_run (P : sm_Parts) : sm_All fun F => sm_S0 F ∧ sm_M1 F ∧ ∀ K, 0 < K → sm_Av F K ∧ sm_M0 F K := by
  intro Nc L q Cp CR Cg Ct
  obtain ⟨l1, p1, H1⟩ := P.P1 Nc L q Cp CR Cg Ct
  obtain ⟨l2, p2, H2⟩ := P.P2 Nc L q Cp CR Cg Ct
  obtain ⟨l3, p3, H3⟩ := P.P3 Nc L q Cp CR Cg Ct
  obtain ⟨l4, p4, H4⟩ := P.P4 Nc L q Cp CR Cg Ct
  obtain ⟨l5, p5, H5⟩ := P.P5 Nc L q Cp CR Cg Ct
  obtain ⟨l6, p6, H6⟩ := P.P6 Nc L q Cp CR Cg Ct
  obtain ⟨l7, p7, H7⟩ := P.P7 Nc L q Cp CR Cg Ct
  obtain ⟨l8, p8, H8⟩ := P.P8 Nc L q Cp CR Cg Ct
  refine ⟨min (min (min l1 l2) (min l3 l4)) (min (min l5 l6) (min l7 l8)), by positivity, fun F e1 e2 e3 e4 e5 e6 e7 hl B => ?_⟩
  simp only [le_min_iff] at hl
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩ := hl
  have D := H1 F e1 e2 e3 e4 e5 e6 e7 h1 B
  have LP := H2 F e1 e2 e3 e4 e5 e6 e7 h2 B D
  obtain ⟨S0, T4⟩ := H4 F e1 e2 e3 e4 e5 e6 e7 h4 B D LP
  have all : ∀ K, 0 < K → sm_D F K ∧ sm_Ty F K ∧ sm_51 F K ∧ sm_52 F K ∧ sm_53 F K ∧ sm_dec F K ∧ sm_L F K ∧ sm_Sψ F K ∧ sm_Av F K := fun K hK => by
    obtain ⟨d, ty, x1⟩ := T4 K hK
    obtain ⟨x2, x3, dc⟩ := H3 F e1 e2 e3 e4 e5 e6 e7 h3 B K hK x1
    obtain ⟨l, lx⟩ := H5 F e1 e2 e3 e4 e5 e6 e7 h5 B D K hK d ty x1 dc
    have s := H6 F e1 e2 e3 e4 e5 e6 e7 h6 B D LP K hK d ty x1 x2 x3 dc l
    exact ⟨d, ty, x1, x2, x3, dc, l, s, H7 F e1 e2 e3 e4 e5 e6 e7 h7 B D LP K hK d ty x1 x2 x3 dc l lx s⟩
  obtain ⟨M0, M1⟩ := H8 F e1 e2 e3 e4 e5 e6 e7 h8 B D LP all
  exact ⟨S0, M1, fun K hK => ⟨(all K hK).2.2.2.2.2.2.2.2, M0 K hK⟩⟩

/-- **The interface of `RgShDef` from the packages.** -/
theorem sm_inputs (ha : crit_a) (hc : crit_c) (hl : crit_lim) (hy : crit_asy) (hf : sm_FlowLast) (P : sm_Parts) : sh_SDInputs := by
  obtain ⟨Nc, L, q, Cp, CR, Cg, Ct, l1, p1, H⟩ := sm_family ha hc hl hy hf
  obtain ⟨l2, p2, R⟩ := sm_run P Nc L q Cp CR Cg Ct
  refine ⟨min l1 l2, lt_min p1 p2, 2 * Cg, fun l l0 hl b hb => ?_⟩
  obtain ⟨r, r0, r1, H⟩ := H l l0 (hl.trans (min_le_left _ _)) (2 * b - 8) (by
    have : (8 + (2 * b - 8)) / 2 = b := by ring
    unfold crit_rho; rw [this]; exact hb)
  have rp : 0 < r := by linarith
  refine ⟨r, sm_cg r, rp, r1, by unfold sm_cg; positivity, fun K hK => ⟨10, fun pw hpw => ?_⟩⟩
  obtain ⟨F, e1, e2, e3, e4, e5, e6, e7, el, eν, er, ep, B⟩ := H pw hpw
  obtain ⟨S0, M1, h⟩ := R F e1 e2 e3 e4 e5 e6 e7 (by rw [el]; exact hl.trans (min_le_right _ _)) B
  have := sm_facts B hK S0 (h K hK).1 (h K hK).2 M1
  rwa [el, eν, er, ep] at this

/-- **The glue theorem.** The main Claim from the critical flow (`crit_a`, `crit_c`, `crit_lim`, `crit_asy`), the flow with the lump (`sh_OutThm`, `sh_ProdThm`), the last step (`sh_LastThm`),
the comparison with the infinite lattice (`sh_BoxShort`) and the eight packages `sm_P1` … `sm_P8`. -/
theorem sm_main (ha : crit_a) (hc : crit_c) (hl : crit_lim) (hy : crit_asy) (h1 : sh_OutThm) (h2 : sh_ProdThm) (h3 : sh_LastThm) (hB : sh_BoxShort) (P : sm_Parts) : sh_MainClaim :=
  sh_claim_of_parts hB (sm_inputs ha hc hl hy (sm_flow_last h1 h2 h3) P)
end Rg
