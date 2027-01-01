import RealTime.MassNEq
import RealTime.MassNFam
import RealTime.MassNBd
import FixedCoupling.RgMain
/-!
# The inputs of `bma` from the flow

`tor_neg`: on the tori the second moments for bounded `t ≤ 0` converge.  `all_inputs`: one family for all.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace RealTime.Mass
open Rg

lemma y_top : Tendsto smb_y (𝓝[>] 0) atTop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp bxS_LL

/-- **The tori, bounded `t ≤ 0`.** -/
theorem tor_neg {F : sm_Fam} (B : sm_Base F) (BN : N.sm_BaseN F) (t1 : ℝ → ℝ) {b : ℝ} (hν : F.νc = 2 * b - 8) : TorNeg (F.T t1) F.l b (F.r * bx_vv / 2) := by
  intro T₀ ε e0
  have D := sma_dict B
  obtain ⟨l2, p2, H2⟩ := sma_P2 F.Nc F.L F.q F.Cp F.CR F.Cg F.Ct
  have LP : sm_LPex F := sma_LPex B
  obtain ⟨K', hS⟩ := smb_S0 B
  obtain ⟨C, hC⟩ := N.sm_eqN B D BN one_pos (smb_propD B D LP one_pos) (sma_cdec B 1) hS
  have v := bx_vv_pos
  have rp : 0 < F.r := by linarith [B.r0.1]
  have z : Tendsto F.zs (𝓝[>] 0) atTop := Third.atTop B.zs
  have δ : Tendsto (fun a => |F.ra a - F.r| * bx_vv + 4 * (|C| * (smb_y a)⁻¹) + F.r * bx_vv * (2 * |T₀| / F.zs a)) (𝓝[>] 0) (𝓝 0) := by
    have d1 : Tendsto (fun a => |F.ra a - F.r| * bx_vv) (𝓝[>] 0) (𝓝 0) := by simpa using ((B.ra.sub_const F.r).abs).mul_const bx_vv
    have d2 : Tendsto (fun a => 4 * (|C| * (smb_y a)⁻¹)) (𝓝[>] 0) (𝓝 0) := by simpa using ((tendsto_inv_atTop_zero.comp y_top).const_mul |C|).const_mul 4
    have d3 : Tendsto (fun a => F.r * bx_vv * (2 * |T₀| / F.zs a)) (𝓝[>] 0) (𝓝 0) := by simpa using (z.const_div_atTop (2 * |T₀|)).const_mul (F.r * bx_vv)
    simpa using (d1.add d2).add d3
  filter_upwards [hC, sm_ev B, δ.eventually (ge_mem_nhds e0), z.eventually_ge_atTop (4 * |T₀| + 1)] with a hC ⟨a0, l1, r1, r2, z0, G0⟩ hδ hz t tT t0
  have T0 := abs_nonneg T₀
  have t2 : -|T₀| ≤ t := by linarith [le_abs_self T₀]
  have e := hC t ⟨t0, by nlinarith⟩
  have hSS : ((F.T t1).sys F.l (2 * b - 8) a t).S = F.S a t := by rw [← hν]; rfl
  rw [hSS]
  set τ := F.tau a t with hτ
  have eτ : τ = F.ra a * t / (2 * F.zs a) := rfl
  have τ1 : τ ≤ 0 := by rw [eτ]; exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) t0) (by linarith)
  have τ2 : -τ ≤ 2 * |T₀| / F.zs a := by
    rw [eτ, ← neg_div, div_le_div_iff₀ (by linarith) z0]
    nlinarith [mul_nonneg (show 0 ≤ 4 - F.ra a by linarith) (show 0 ≤ -t by linarith), mul_nonneg z0.le (show 0 ≤ t + |T₀| by linarith)]
  have ra0 : 0 < F.ra a := by linarith
  have y0 : 0 < (smb_y a)⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos (by linarith) _)
  have e1 : |2 * (1 - τ) * (F.S a t / F.ra a) - bx_vv| ≤ |C| * (smb_y a)⁻¹ := e.trans (mul_le_mul_of_nonneg_right (le_abs_self C) y0.le)
  have id1 : F.S a t - F.r * bx_vv / 2 = ((F.ra a - F.r) * bx_vv + F.ra a * (2 * (1 - τ) * (F.S a t / F.ra a) - bx_vv) + F.r * bx_vv * τ) / (2 * (1 - τ)) := by
    have : 2 * (1 - τ) ≠ 0 := by linarith
    have : (1 - τ) ≠ 0 := by linarith
    field_simp; ring
  rw [id1, abs_div, abs_of_pos (show 0 < 2 * (1 - τ) by linarith), div_le_iff₀ (by linarith)]
  have b1 : |(F.ra a - F.r) * bx_vv| = |F.ra a - F.r| * bx_vv := by rw [abs_mul, abs_of_pos v]
  have b2 : |F.ra a * (2 * (1 - τ) * (F.S a t / F.ra a) - bx_vv)| ≤ 4 * (|C| * (smb_y a)⁻¹) := by
    rw [abs_mul, abs_of_pos ra0]; exact mul_le_mul r2 e1 (abs_nonneg _) (by norm_num)
  have b3 : |F.r * bx_vv * τ| ≤ F.r * bx_vv * (2 * |T₀| / F.zs a) := by
    rw [abs_mul, abs_of_pos (by positivity), abs_of_nonpos τ1]; exact mul_le_mul_of_nonneg_left τ2 (by positivity)
  calc _ ≤ |(F.ra a - F.r) * bx_vv| + |F.ra a * (2 * (1 - τ) * (F.S a t / F.ra a) - bx_vv)| + |F.r * bx_vv * τ| := abs_add_three _ _ _
    _ ≤ ε := by linarith
    _ ≤ ε * (2 * (1 - τ)) := le_mul_of_one_le_right e0.le (by linarith)

/-- A sequence of counterexamples. -/
lemma seq_of {p : ℝ → Prop} (h : ¬ ∀ᶠ a in 𝓝[>] (0 : ℝ), p a) : ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ ∀ n, ¬ p (a n) := by
  have f : ∃ᶠ a in 𝓝[>] (0 : ℝ), ¬ p a ∧ 0 < a := (not_eventually.1 h).and_eventually self_mem_nhdsWithin
  obtain ⟨a, ha, H⟩ := exists_seq_forall_of_frequently f
  exact ⟨a, fun n => (H n).2, (tendsto_nhdsWithin_iff.1 ha).1, fun n => (H n).1⟩

section
variable {l b r cg : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) (g0 : 0 < cg) (I : sh_InputsAt l b r cg)
include hl hl4 hb r0 g0 I

/-- Bounded `t ≥ 0`: Case 1 with `M² = 2`. -/
theorem case1_bdd {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, 0 ≤ t n) {T₀ : ℝ} (tT : ∀ n, t n ≤ T₀)
    (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n)) : bx_Case1 r 2 fun n => bx_latSys (a n) (σ n) := by
  obtain ⟨Zs, hZ, H⟩ := case1_tau hl hl4 hb r0 g0 I
  have z := hZ.atTop.comp (ev_of a0 ha)
  have lim : Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (z.const_div_atTop T₀)
    · filter_upwards [z.eventually_gt_atTop 0] with n hn using div_nonneg (t0 n) (le_of_lt hn)
    · filter_upwards [z.eventually_gt_atTop 0] with n hn using div_le_div_of_nonneg_right (tT n) (le_of_lt hn)
  have := H a t σ 0 a0 ha t0 hσ one_pos lim
  rwa [sub_zero, mul_one] at this

/-- The inputs of `bma`. -/
theorem at_inputs {T : bx_Fam} (hT : TorNeg T l b (r * bx_vv / 2)) : AtInputs l b r T where
  neg := hT
  zero ε e0 := by
    by_contra k
    obtain ⟨a, a0, ha, H⟩ := seq_of k
    simp only [not_forall, not_le] at H
    choose μ hμ h using H
    have L := (case1_bdd hl hl4 hb r0 g0 I a0 ha (fun _ => le_rfl) (T₀ := 0) (fun _ => le_rfl) hμ).1
    obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 L ε e0)).exists
    rw [Real.dist_eq] at hn
    exact absurd (h n) (not_lt.2 hn.le)
  pos T₀ := by
    refine ⟨r * bx_vv / 2 + 1, ?_⟩
    by_contra k
    obtain ⟨a, a0, ha, H⟩ := seq_of k
    simp only [not_forall, not_le] at H
    choose t σ t0 tT hσ h using H
    have L := (case1_bdd hl hl4 hb r0 g0 I a0 ha t0 tT hσ).1
    obtain ⟨n, hn⟩ := (L.eventually (gt_mem_nhds (lt_add_one _))).exists
    exact absurd (h n) (not_lt.2 (le_of_lt hn))
  chf a t σ a0 ha t0 := fun ⟨T₀, tT⟩ hσ h => chf_cont hl hb r0 a0 ha t0 hσ (case1_bdd hl hl4 hb r0 g0 I a0 ha t0 tT hσ) h
end

/-- **One field strength for everything**: the interface of the flow for `t ≥ 0`, and the tori for bounded `t ≤ 0`. -/
theorem all_inputs : ∃ ls Cr : ℝ, 0 < ls ∧ ∀ l, 0 < l → l ≤ ls → ∀ b, Critical (phiSpin (l / 4) b) 1 →
    ∃ r : ℝ, 0 < r ∧ |r - 1| ≤ Cr * l ∧ sh_InputsAt l b r (sm_cg r) ∧ ∃ T : bx_Fam, bx_Geo T 12 ∧ (∀ a z, T.u a z = 1) ∧ TorNeg T l b (r * bx_vv / 2) := by
  obtain ⟨Nc, L, q, Cp, CR, Cg, Ct, l1, p1, H⟩ := N.sm_familyN crE_crit_a crF_c crF_lim crG_asy (sm_flow_last flD_OutThm flP_prod lsA_LastThm)
  obtain ⟨l2, p2, R⟩ := sm_run main_parts Nc L q Cp CR Cg Ct
  refine ⟨min l1 l2, 2 * Cg, lt_min p1 p2, fun l l0 hl b hb => ?_⟩
  obtain ⟨r, r0, r1, H⟩ := H l l0 (hl.trans (min_le_left _ _)) (2 * b - 8) (by
    have : (8 + (2 * b - 8)) / 2 = b := by ring
    unfold crit_rho; rw [this]; exact hb)
  refine ⟨r, by linarith, r1, fun K hK => ⟨10, fun pw hpw => ?_⟩, ?_⟩
  · obtain ⟨F, e1, e2, e3, e4, e5, e6, e7, el, eν, er, ep, B, -⟩ := H pw hpw
    obtain ⟨S0, M1, h⟩ := R F e1 e2 e3 e4 e5 e6 e7 (by rw [el]; exact hl.trans (min_le_right _ _)) B
    have := sm_facts B hK S0 (h K hK).1 (h K hK).2 M1
    rwa [el, eν, er, ep] at this
  · obtain ⟨F, -, -, -, -, -, -, -, el, eν, er, ep, B, BN⟩ := H 12 (by norm_num)
    have z : ∀ᶠ a in 𝓝[>] 0, 0 < 2 * F.zs a / F.ra a := by
      filter_upwards [sm_ev B] with a ⟨a0, l1, r1, r2, z0, G0⟩
      have : 0 < F.ra a := by linarith
      positivity
    have G := sm_geo B z (tendsto_const_nhds.congr' (by
      filter_upwards [sm_ev B] with a ⟨a0, l1, r1, r2, z0, G0⟩
      have : 0 < F.ra a := by linarith
      unfold sm_Fam.tau; field_simp))
    rw [ep] at G
    have t := tor_neg B BN (fun a => 2 * F.zs a / F.ra a) eν
    rw [el, er] at t
    exact ⟨_, G.tobx_Geo, fun _ _ => rfl, t⟩
end RealTime.Mass
