import FixedCoupling.RgMain
import FixedCoupling.RgValDef
/-!
# The values of `r` and `cg`

`sh_MainClaim` says only that `r` and `cg` exist. Here the claim is proved with `cg = 8π²/(9 r²)` (`sm_cg`), and `r` is identified by the critical model of flat space:
without the mass term (`t = 0`) the limit is the free field with `M² = 2`, so `S → r 𝗏/2`. The left side does not contain `r`.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace Rg

/-- The interface with `cg = 8π²/(9 r²)`. -/
def val_Inputs : Prop := ∃ ls : ℝ, 0 < ls ∧ ∃ Cr : ℝ, ∀ l, 0 < l → l ≤ ls → ∀ b, Critical (phiSpin (l / 4) b) 1 →
  ∃ r : ℝ, 0 < r ∧ |r - 1| ≤ Cr * l ∧ sh_InputsAt l b r (sm_cg r)

/-- As `sm_inputs`, with the value of `cg` kept. -/
theorem val_inputs : val_Inputs := by
  obtain ⟨Nc, L, q, Cp, CR, Cg, Ct, l1, p1, H⟩ := sm_family crE_crit_a crF_c crF_lim crG_asy (sm_flow_last flD_OutThm flP_prod lsA_LastThm)
  obtain ⟨l2, p2, R⟩ := sm_run main_parts Nc L q Cp CR Cg Ct
  refine ⟨min l1 l2, lt_min p1 p2, 2 * Cg, fun l l0 hl b hb => ?_⟩
  obtain ⟨r, r0, r1, H⟩ := H l l0 (hl.trans (min_le_left _ _)) (2 * b - 8) (by
    have : (8 + (2 * b - 8)) / 2 = b := by ring
    unfold crit_rho; rw [this]; exact hb)
  refine ⟨r, by linarith, r1, fun K hK => ⟨10, fun pw hpw => ?_⟩⟩
  obtain ⟨F, e1, e2, e3, e4, e5, e6, e7, el, eν, er, ep, B⟩ := H pw hpw
  obtain ⟨S0, M1, h⟩ := R F e1 e2 e3 e4 e5 e6 e7 (by rw [el]; exact hl.trans (min_le_right _ _)) B
  have := sm_facts B hK S0 (h K hK).1 (h K hK).2 M1
  rwa [el, eν, er, ep] at this

lemma sm_cg_pos {r : ℝ} (r0 : 0 < r) : 0 < sm_cg r := by unfold sm_cg; positivity

/-- **At the critical point of flat space, without the mass term, the limit has `M² = 2`**: Case 1, and `S → r 𝗏/2`. -/
theorem val_zero {l b r cg : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) (g0 : 0 < cg) (I : sh_InputsAt l b r cg)
    (a : ℕ → ℝ) (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (hσ : ∀ n, bx_IsSt l b (a n) 0 (σ n)) :
    bx_Case1 r 2 fun n => bx_latSys (a n) (σ n) := by
  obtain ⟨T, q, G, F, B⟩ := bxS_tori hl hl4 hb r0 g0 I 0 one_pos
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  have lT := sh1_S_lim hl F a0 ha (t := fun _ => 0) (fun _ => le_rfl) (τ := 0) one_pos (by simp [bx_Fam.tau])
  rw [sub_zero, mul_one] at lT
  have hL := sh1_LL a0 ha
  have dS := (B a (fun _ => 0) σ a0 ha (fun _ => le_rfl) hσ (by
    obtain ⟨c, C, c0, h⟩ := G.zs
    filter_upwards [ha'.eventually h, hL.eventually_ge_atTop 0] with n h1 h2
    have : 0 ≤ T.zs (a n) := le_trans (by positivity) h1.1
    positivity) (by
    filter_upwards [lT.eventually (gt_mem_nhds (lt_add_one _)), hL.eventually_ge_atTop (r * bx_vv / 2 + 1)] with n h1 h2
    exact .inr (h1.le.trans h2))).2
  have lS : Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 (r * bx_vv / 2)) := by simpa using dS.add lT
  refine bxS_lat1 (C := r * bx_vv / 2 + 1) hl hl4 hb r0 g0 I ⟨a0, ha, fun _ => le_rfl, hσ, ?_⟩ two_pos lS
  have v := bx_vv_pos
  filter_upwards [lS.eventually (gt_mem_nhds (lt_add_one _)), (Real.tendsto_sqrt_atTop.comp hL).eventually_ge_atTop 1] with n h1 h2
  exact h1.le.trans (le_mul_of_one_le_right (by positivity) h2)

/-- **The main claim with the values of `r` and `cg`.** -/
theorem main_claimV : sh_MainClaimV := by
  obtain ⟨l1, p1, Cr, H⟩ := val_inputs
  obtain ⟨l2, p2, B⟩ := bxS_boxShort
  refine ⟨min (min l1 l2) 4, by positivity, Cr, fun l l0 hl => ⟨sh_crit_unique l0, fun b hb => ?_⟩⟩
  simp only [le_min_iff] at hl
  obtain ⟨⟨h1, h2⟩, h4⟩ := hl
  obtain ⟨r, r0, r1, I⟩ := H l l0 h1 b hb
  have g0 := sm_cg_pos r0
  exact ⟨r, r0, r1, sh_main_at r0 g0 (B l l0 h2 b hb r _ r0 g0 I), val_zero l0 h4 hb r0 g0 I⟩

theorem sh_MainClaimV.old (H : sh_MainClaimV) : sh_MainClaim := by
  obtain ⟨ls, h0, Cr, H⟩ := H
  refine ⟨ls, h0, Cr, fun l l0 hl => ⟨(H l l0 hl).1, fun b hb => ?_⟩⟩
  obtain ⟨r, r0, r1, h, -⟩ := (H l l0 hl).2 b hb
  exact ⟨r, _, r0, r1, sm_cg_pos r0, h⟩
end Rg
