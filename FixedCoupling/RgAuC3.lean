import FixedCoupling.RgSmGl
import FixedCoupling.RgCrL12
import FixedCoupling.RgCrC5
import FixedCoupling.RgCrB11
import FixedCoupling.RgCrE12
import FixedCoupling.RgCrG2
import FixedCoupling.RgFlD3
import FixedCoupling.RgFlP14
import FixedCoupling.RgLsA48
import FixedCoupling.RgSmaB1
import FixedCoupling.RgSmaB14
import FixedCoupling.RgSmaC9
import FixedCoupling.RgSmbA26
import FixedCoupling.RgSmbB23
import FixedCoupling.RgSmcB19
import FixedCoupling.RgSmcC37
import FixedCoupling.RgSmcC66
/-!
# Audit, reader 3: `sm_Base` has an instance, the paths are not empty, and the consequences of the Claim without hypotheses
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace Rg

theorem auC_crit_c : crit_c := crC_main crB_b
theorem auC_lim : crit_lim := crL_lim crE_crit_a crB_b auC_crit_c
theorem auC_last : sm_FlowLast := sm_flow_last flD_OutThm flP_prod lsA_LastThm
theorem auC_parts : sm_Parts := ⟨sma_P1, sma_P2, sma_P3, smb_P4, smb_P5, smc_P6, smc_P7, smc_P8⟩

/-- For every small bare coupling there is a family with `sm_Base`, to which all packages apply. For every size `K` of the window its path is not empty: it contains `t = 0`
and points where `S = K 𝖫^{1/2}` exactly. The local propagators `J`, `u` exist. So the packages are not statements about nothing. -/
theorem auC_family : ∃ ls : ℝ, 0 < ls ∧ ∀ l, 0 < l → l ≤ ls → ∃ F : sm_Fam, F.l = l ∧ sm_Base F ∧ sm_LPex F ∧
    ∀ K, 0 < K → sm_Av F K ∧ sm_M0 F K ∧ ∃ t1 : ℝ → ℝ, ∀ᶠ a in 𝓝[>] 0, 0 < t1 a ∧ F.S a (t1 a) = K * √(bx_LL a) ∧ ∀ t ∈ Set.Icc 0 (t1 a), F.Path K a t := by
  obtain ⟨Nc, L, q, Cp, CR, Cg, Ct, l1, p1, H⟩ := sm_family crE_crit_a auC_crit_c auC_lim crG_asy auC_last
  obtain ⟨l2, p2, R⟩ := sm_run auC_parts Nc L q Cp CR Cg Ct
  obtain ⟨l3, p3, D⟩ := auC_parts.P1 Nc L q Cp CR Cg Ct
  obtain ⟨l4, p4, E⟩ := auC_parts.P2 Nc L q Cp CR Cg Ct
  refine ⟨min (min l1 l2) (min l3 l4), by positivity, fun l l0 hl => ?_⟩
  simp only [le_min_iff] at hl
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hl
  obtain ⟨b, hb, -⟩ := sh_crit_unique l0
  obtain ⟨r, r0, r1, H⟩ := H l l0 h1 (2 * b - 8) (by
    have : (8 + (2 * b - 8)) / 2 = b := by ring
    unfold crit_rho; rw [this]; exact hb)
  obtain ⟨F, e1, e2, e3, e4, e5, e6, e7, el, eν, er, ep, B⟩ := H 10 le_rfl
  obtain ⟨S0, M1, h⟩ := R F e1 e2 e3 e4 e5 e6 e7 (by rw [el]; exact h2) B
  have d := D F e1 e2 e3 e4 e5 e6 e7 (by rw [el]; exact h3) B
  refine ⟨F, el, B, E F e1 e2 e3 e4 e5 e6 e7 (by rw [el]; exact h4) B d, fun K hK => ⟨(h K hK).1, (h K hK).2, ?_⟩⟩
  obtain ⟨t1, ht1, -⟩ := sm_hit B hK S0 (h K hK).1
  exact ⟨t1, ht1.mono fun a h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The interface, without hypotheses. The step to `sh_MainClaim` is `bxS_claim`; it cannot be imported here together with the packages (name clash of the flat copies). -/
theorem auC_inputs : sh_SDInputs := sm_inputs crE_crit_a auC_crit_c auC_lim crG_asy auC_last auC_parts

end Rg
