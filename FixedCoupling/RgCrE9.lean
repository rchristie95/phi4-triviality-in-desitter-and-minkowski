import FixedCoupling.RgCrE8
import FixedCoupling.RgBbs9
/-!
# Package C6, part 9: the flow in the new variables for every start `g₀`, continuous in `g₀`
-/
open Finset MeasureTheory Filter
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- (A1), (A2). -/
def crE_Co (c : bbs_Coef) (B cc T : ℝ) : Prop := flow_A1 c.β ⊤ B cc 0 ∧ (∀ l, |c.θ l| ≤ T * flow_chi ⊤ l) ∧ (∀ l, |c.η l| ≤ T * flow_chi ⊤ l) ∧
  (∀ l, |c.ξ l| ≤ T * flow_chi ⊤ l) ∧ ∀ l, |c.π l| ≤ T * flow_chi ⊤ l

/-- The coefficients satisfy (A1), (A2). -/
theorem crE_co12 {Nc L : ℕ} [NeZero L] (hNc : 9 ≤ Nc) (hL : 81 ≤ L) : ∃ B cc T : ℝ, 0 < B ∧ 0 < cc ∧ 0 ≤ T ∧ ∀ N σ m2, crE_cd L N σ m2 →
    crE_Co (crE_c Nc L N σ m2 cc) B cc T := by
  obtain ⟨cc, B, c0, h1⟩ := crA_A1 Nc (by omega) L hL
  obtain ⟨T, hT⟩ := crA_A2 Nc hNc L hL
  refine ⟨max B cc, cc, |T|, lt_max_of_lt_right c0, c0, abs_nonneg T, fun N σ m2 h => ?_⟩
  have T0 := abs_nonneg T
  have k := fun j hj => hT N j σ m2 hj h.s0 h.s1 h.m0 h.m1 inferInstance
  have k1 := fun j hj => h1 N j σ m2 hj h.s0 h.s1 h.m0 h.m1 inferInstance
  have tT := le_abs_self T
  refine ⟨⟨lt_max_of_lt_right c0, c0, fun j => ?_, fun j => ?_, ⟨∅, by simp, fun j _ _ => ?_⟩⟩, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩ <;>
    simp only [flow_chi_top, mul_one, crE_c] <;> split_ifs with hj
  · exact c0.le.trans (k1 j hj).1
  · exact c0.le
  · exact (k1 j hj).2.trans (le_max_left _ _)
  · exact le_max_right _ _
  · exact (k1 j hj).1
  · exact le_rfl
  · exact (k l hj).2.2.2.2.2.1.trans tT
  · rwa [abs_zero]
  · exact (k l hj).2.2.2.2.2.2.1.trans tT
  · rwa [abs_zero]
  · exact (k l hj).2.2.2.2.2.2.2.1.trans tT
  · rwa [abs_zero]
  · exact (k l hj).2.2.2.2.2.2.2.2.trans tT
  · rwa [abs_zero]

/-- A flow in the new variables with its bounds. -/
structure crE_Fl (Nc L N : ℕ) [NeZero L] (σ m2 : ℝ) (q : st_Prm) (CR B cc T H x : ℝ) (g zb mb : ℕ → ℝ) (U : ℕ → ℝ × ℝ × ℝ) : Prop where
  g0 : g 0 = x
  hy : bbs_Hyp (crE_c Nc L N σ m2 cc) ⊤ B cc 0 T g zb mb
  hs : H * (g 0 * |Real.log (g 0)| ^ 2) ≤ 1 / 8
  fl : bbs_VFlow (crE_c Nc L N σ m2 cc) 0 (crE_Psi Nc L N σ m2) (crE_Phi Nc L N σ m2) U
  st : (U 0).1 = x
  dom : bbs_VDom ⊤ g zb mb H U
  adm : ∀ j, st_Adm (bbs_KK 0 (crE_Psi Nc L N σ m2) U j)
  sym : ∀ j ≤ N, ∀ S, st_pres L N j S → st_SymK S (bbs_KK 0 (crE_Psi Nc L N σ m2) U j) (bbs_KK 0 (crE_Psi Nc L N σ m2) U j)
  small : ∀ j, st_nK q 1 (g j) (bbs_KK 0 (crE_Psi Nc L N σ m2) U j) ≤ ENNReal.ofReal (2 * CR * g j ^ 3)
  real : ∀ j X φ, (bbs_KK 0 (crE_Psi Nc L N σ m2) U j X φ).im = 0

theorem crE_ex {Nc L : ℕ} [NeZero L] {q : st_Prm} {Cp CR A M gs B cc T : ℝ} (hL : 81 ≤ L) (pk : crE_Pk Nc L q Cp CR A M gs) (hR : 0 < CR)
    (l0 : 0 < q.l₀) (k0 : 0 < q.k₀) (κ0 : 0 < q.κ) (ρ0 : 0 < q.ρ) (hB : 0 < B) (hcc : 0 < cc) (hT : 0 ≤ T) (hC : bbs_Z cc 0 T + 2 ≤ Cp) :
    ∃ H g1 : ℝ, 0 < H ∧ 0 < g1 ∧ g1 ≤ gs ∧ ∀ N σ m2, crE_cd L N σ m2 →
      crE_Co (crE_c Nc L N σ m2 cc) B cc T → ∀ a b : ℝ, 0 < a → b ≤ g1 →
      ∃ (g zb mb : Set.Icc a b → ℕ → ℝ) (U : Set.Icc a b → ℕ → ℝ × ℝ × ℝ), (∀ x : Set.Icc a b, crE_Fl Nc L N σ m2 q CR B cc T H x (g x) (zb x) (mb x) (U x)) ∧
        ∀ j, Continuous fun x => U x j := by
  have M0 := pk.M0
  have hΛ : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : (81 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  obtain ⟨H, H0, hs⟩ := bbs_all_small (Λ := (L : ℝ) ^ 2) (γ := 1 / 3) (κ := 1 / 16) (M := 8 * M) (a := 2 * CR) (R := CR) (b := 1 / 2) 0 hB hcc hT hΛ (by norm_num)
    hR.le (by norm_num) (by positivity) (by positivity) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨g2, g20, hs⟩ := hs H le_rfl
  have ev := (bbs_eps_tendsto.const_mul H).eventually (gt_mem_nhds (show H * 0 < 1 / 8 by norm_num))
  obtain ⟨g3, g30, hg3⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ev
  have g30 : 0 < g3 := g30
  refine ⟨H, min gs (min g2 (min g3 (min 1 (1 / (2 * B))))), H0, lt_min pk.gs0 (lt_min g20 (lt_min g30 (lt_min one_pos (by positivity)))), min_le_left _ _,
    fun N σ m2 cd hco a b ha hb => ?_⟩
  obtain ⟨A1, c1, c2, c3, c4⟩ := hco
  have le : ∀ x : Set.Icc a b, 0 < x.1 ∧ x.1 ≤ gs ∧ x.1 ≤ g2 ∧ x.1 ≤ g3 ∧ x.1 ≤ 1 ∧ B * x.1 ≤ 1 / 2 := fun x => by
    have h := x.2.2.trans hb
    simp only [le_min_iff] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨ha.trans_le x.2.1, h1, h2, h3, h4, ?_⟩
    rw [le_div_iff₀ (by positivity)] at h5; linarith
  have dex := fun x : Set.Icc a b => bbs_Data_exists (g0 := x.1) A1 hT c1 c2 c3 c4 hΛ (show (0 : ℝ) ≤ 1 / 3 by norm_num) (le x).1 (le x).2.2.2.2.1 (le x).2.2.2.2.2
    (show (1 / 3 : ℝ) * (B * x.1) ≤ 1 / 2 by linarith [(le x).2.2.2.2.2])
  choose g zb mb g0 dat using dex
  have sm := fun x => hs _ ⊤ (g x) (zb x) (mb x) rfl rfl (dat x) (by rw [g0]; exact (le x).1) (by rw [g0]; exact (le x).2.2.1)
  have ok : ∀ x j, crE_ok q (g x j) := fun x j => ⟨l0, k0, κ0, ρ0, bbs_gp (sm x).1 j⟩
  have hg : ∀ x, g x 0 ≤ gs := fun x => by rw [g0]; exact (le x).2.1
  have hs8 : ∀ x, H * (g x 0 * |Real.log (g x 0)| ^ 2) ≤ 1 / 8 := fun x => by
    rw [g0]; exact (hg3 (show x.1 ∈ Set.Ioc 0 g3 from ⟨(le x).1, (le x).2.2.2.1⟩)).le
  have lp := fun x => crE_lip pk cd hR (ok x) (sm x).1 (hg x) H0.le (hs8 x) hC
  have md := fun x => crE_model pk cd hR (ok x) (sm x).1 (hg x) H0.le (hs8 x) hC
  choose U u1 u2 u3 _ using fun x => bbs_V_unique (sm x).1 (sm x).2.1 zero_le_one (lp x) (md x)
  have dm : ∀ x, bbs_VDom ⊤ (g x) (zb x) (mb x) H (U x) := fun x => bbs_VDom_mono (sm x).1 (by linarith) (u3 x)
  refine ⟨g, zb, mb, U, fun x => ?_, fun j => ?_⟩
  · have s := (sm x).2.1
    have lf := bbs_lift (sm x).1 (lp x) (md x) s.a0.le s.κ0 s.k1 s.k2 (dm x)
    have ke := bbs_KK_eq (md x) (K := bbs_KK (F := fun j => crE_E N j L (ok x j)) 0 _ (U x)) rfl (fun _ => rfl) lf.1
    refine ⟨g0 x, (sm x).1, hs8 x, u1 x, (u2 x).trans (g0 x), dm x, fun j => ?_, fun j hj => ?_, fun j => ?_, fun j => ?_⟩ <;> rw [← ke j]
    · exact crE_i_adm _
    · exact crE_i_sym hj _
    · rw [crE_i_nK]
      refine ENNReal.ofReal_le_ofReal ((lf.1 j).1.trans (le_of_eq ?_))
      rw [bbs_u, flow_chi_top, one_mul]
    · exact crE_i_real _
  · refine continuous_iff_continuousAt.2 fun x₀ => ?_
    exact bbs_crcont (Fl := 𝓝 x₀) (K := 1) (H := H) (cp := fun _ => crE_c Nc L N σ m2 cc) (Jp := fun _ => ⊤) (gp := g) (zp := zb) (mp := mb) (Vp := U) (sm x₀).1 (sm x₀).2.1
      zero_le_one (lp x₀) (md x₀) ⟨u1 x₀, u2 x₀, dm x₀⟩ (fun p => (sm p).1)
      ⟨fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds,
        tendsto_const_nhds, tendsto_const_nhds⟩
      (by simp only [g0]; exact continuous_subtypeVal.tendsto x₀) (fun _ _ => (one_mul _).ge) le_rfl H0.le (one_mul H).le
      (crE_mc pk cd hR (ok x₀) (sm x₀).1 (hg x₀) H0.le (hs8 x₀) hC (𝓝 x₀)) (fun p => ⟨u1 p, u2 p, dm p⟩) j
end Rg
