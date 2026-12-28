import FixedCoupling.RgCrE7
/-!
# Package C6, part 8: the assumptions of the flow theorem hold
-/
open Finset MeasureTheory Filter
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section
variable {Nc L N : ℕ} [NeZero L] {σ m2 : ℝ} {q : st_Prm} {Cp CR A M gs B cc T H : ℝ} {g zb mb : ℕ → ℝ}

theorem crE_w8 (hy : bbs_Hyp (crE_c Nc L N σ m2 cc) ⊤ B cc 0 T g zb mb) (hH : 0 ≤ H) (hs : H * (g 0 * |Real.log (g 0)| ^ 2) ≤ 1 / 8) (j : ℕ) :
    H * bbs_w g j ≤ g j / 8 := by
  have a := bbs_glog hy 1 (by norm_num) j
  have g0 := bbs_gp hy j
  rw [pow_one] at a
  have b := mul_le_mul_of_nonneg_left a hH
  have := mul_le_mul_of_nonneg_left (b.trans hs) g0.le
  calc _ = g j * (H * (g j * |Real.log (g j)|)) := by rw [bbs_w]; ring
    _ ≤ _ := by linarith

variable (pk : crE_Pk Nc L q Cp CR A M gs) (cd : crE_cd L N σ m2) (hR : 0 < CR) (h : ∀ j, crE_ok q (g j))
  (hy : bbs_Hyp (crE_c Nc L N σ m2 cc) ⊤ B cc 0 T g zb mb) (hg : g 0 ≤ gs) (hH : 0 ≤ H) (hs : H * (g 0 * |Real.log (g 0)| ^ 2) ≤ 1 / 8)
  (hC : bbs_Z cc 0 T + 2 ≤ Cp)
include pk cd hR hy hg hH hs hC

/-- Bounds in the domain of the flow theorem, for `U` only. -/
theorem crE_Ub {j : ℕ} {U : ℝ × ℝ × ℝ} (h1 : |U.1 - g j| ≤ H * bbs_w g j) (h2 : |U.2.1 - zb j| ≤ H * (flow_chi ⊤ j * bbs_w g j))
    (h3 : |U.2.2 - mb j| ≤ H * (flow_chi ⊤ j * bbs_w g j)) :
    |U.1 - g j| ≤ g j / 8 ∧ |U.2.1| ≤ (bbs_Z cc 0 T + 1) * g j ∧ |U.2.2| ≤ (bbs_Z cc 0 T + 1) * g j ∧ crE_Ud Cp (g j) U := by
  have w := crE_w8 hy hH hs j
  have g0 := bbs_gp hy j
  obtain ⟨z1, z2⟩ := bbs_Vbar_bound hy j
  rw [flow_chi_top, one_mul] at h2 h3 z1 z2
  have a1 : |U.2.1| ≤ (bbs_Z cc 0 T + 1) * g j := by
    have := abs_add_le (U.2.1 - zb j) (zb j); rw [sub_add_cancel] at this; linarith
  have a2 : |U.2.2| ≤ (bbs_Z cc 0 T + 1) * g j := by
    have := abs_add_le (U.2.2 - mb j) (mb j); rw [sub_add_cancel] at this; linarith
  refine ⟨h1.trans w, a1, a2, (h1.trans w).trans (by linarith), a1.trans ?_, a2.trans ?_⟩ <;> nlinarith

theorem crE_dn {j : ℕ} {p : crE_E N j L (h j) × ℝ × ℝ × ℝ} (hp : p ∈ bbs_Dom (E := fun j => crE_E N j L (h j)) ⊤ g zb mb (2 * CR) H j) :
    ∀ᶠ y in 𝓝 p, y ∈ crE_Dz (N := N) (L := L) CR Cp (h j) := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  obtain ⟨u1, u2, u3, -⟩ := crE_Ub pk cd hR hy hg hH hs hC h1 h2 h3
  have g0 := bbs_gp hy j
  refine crE_Dz_nhds hR (h j) ?_ u1 (u2.trans ?_) (u3.trans ?_)
  · refine h0.trans (le_of_eq ?_)
    rw [bbs_u, flow_chi_top, one_mul]
  · gcongr; linarith
  · gcongr; linarith
theorem crE_dz {j : ℕ} {p : crE_E N j L (h j) × ℝ × ℝ × ℝ} (hp : p ∈ bbs_Dom (E := fun j => crE_E N j L (h j)) ⊤ g zb mb (2 * CR) H j) :
    p ∈ crE_Dz (N := N) (L := L) CR Cp (h j) := (crE_dn pk cd hR h hy hg hH hs hC hp).self_of_nhds

theorem crE_model : bbs_Model (E := fun j => crE_E N j L (h j)) ⊤ g zb mb (2 * CR) H 0 (crE_Psi Nc L N σ m2) (crE_Phi Nc L N σ m2) (fun j => crE_i (h j))
    (fun j => crE_psi Nc σ m2 (h j) (h (j + 1))) (fun j => crE_ph Nc σ m2 (h j)) where
  zero := crE_i_zero _
  psi j p hp := by
    by_cases hj : j + 1 < N
    · exact (crE_one pk cd hj (h j) (h (j + 1)) ((flow_g_pos_le hy.rc j).2.trans hg)
      (by have := flow_g_half hy.rc j; linarith) (flow_g_anti hy.rc (Nat.le_succ j)) hR).1 p (crE_dz pk cd hR h hy hg hH hs hC hp)
    · obtain ⟨a, b, -⟩ := crE_triv (Nc := Nc) (σ := σ) (m2 := m2) hj (h j) (h (j + 1)) p
      rw [a, b]; exact crE_i_zero _
  rho _ _ _ := rfl

theorem crE_lip : bbs_Lip (E := fun j => crE_E N j L (h j)) ⊤ g zb mb (2 * CR) H CR (1 / 16) (8 * M)
    (fun j => crE_psi Nc σ m2 (h j) (h (j + 1))) (fun j => crE_ph Nc σ m2 (h j)) := by
  have M0 := pk.M0
  have dz := fun {j} {p : crE_E N j L (h j) × ℝ × ℝ × ℝ} hp => crE_dz pk cd hR h hy hg hH hs hC (j := j) (p := p) hp
  have o := fun {j : ℕ} (hj : j + 1 < N) => crE_one (Nc := Nc) (L := L) (N := N) (σ := σ) (m2 := m2) (q := q) (g := g j) (gp := g (j + 1)) pk cd hj (h j) (h (j + 1)) ((flow_g_pos_le hy.rc j).2.trans hg)
      (by have := flow_g_half hy.rc j; linarith) (flow_g_anti hy.rc (Nat.le_succ j)) hR
  have tr := fun {j : ℕ} (hj : ¬ j + 1 < N) (p : crE_E N j L (h j) × ℝ × ℝ × ℝ) => crE_triv (Nc := Nc) (σ := σ) (m2 := m2) hj (h j) (h (j + 1)) p
  have ge2 : ∀ j, g j ^ 2 ≤ 4 * g (j + 1) ^ 2 := fun j => by
    have a := flow_g_half hy.rc j; have := bbs_gp hy j; nlinarith
  have ge3 : ∀ j, g j ^ 3 ≤ 8 * g (j + 1) ^ 3 := fun j => by
    have a := flow_g_half hy.rc j; have := (bbs_gp hy j).le
    calc _ ≤ (2 * g (j + 1)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have gp := bbs_gp hy
  refine ⟨fun j V hV => ?_, fun j p hp r hr => ?_, fun j p hp => ?_, fun j p hp r hr => ?_⟩
  · rw [bbs_u, flow_chi_top, one_mul]
    by_cases hj : j + 1 < N
    · exact (o hj).2.1 V (dz hV).2
    · rw [(tr hj _).1, norm_zero]; have := gp (j + 1); positivity
  · rw [flow_chi_top, one_mul]
    by_cases hj : j + 1 < N
    · refine ((o hj).2.2.1 p (dz hp) r (dz hr)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
      have := mul_le_mul_of_nonneg_left (ge2 j) M0
      nlinarith [mul_nonneg M0 (sq_nonneg (g (j + 1)))]
    · rw [(tr hj _).1, (tr hj _).1, sub_self, norm_zero]; positivity
  · rw [bbs_u, flow_chi_top, one_mul]
    by_cases hj : j + 1 < N
    · refine ((o hj).2.2.2.1 p (dz hp)).trans ?_
      have := mul_le_mul_of_nonneg_left (ge3 j) M0
      linarith
    · rw [(tr hj _).2.2, norm_zero]; have := gp (j + 1); positivity
  · rw [flow_chi_top, one_mul]
    by_cases hj : j + 1 < N
    · refine ((o hj).2.2.2.2 p (dz hp) r (dz hr)).trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
      have := mul_le_mul_of_nonneg_left (ge2 j) M0
      nlinarith [mul_nonneg M0 (sq_nonneg (g (j + 1)))]
    · rw [(tr hj _).2.2, (tr hj _).2.2, sub_self, norm_zero]; positivity

theorem crE_mc {P : Type*} (Fl : Filter P) : bbs_MapCont (E := fun j => crE_E N j L (h j)) Fl ⊤ g zb mb (2 * CR) H (fun _ => crE_Psi Nc L N σ m2) (fun _ => crE_Phi Nc L N σ m2)
    (fun j => crE_i (h j)) (fun _ j => crE_psi Nc σ m2 (h j) (h (j + 1))) (fun _ j => crE_ph Nc σ m2 (h j))
    (fun j => crE_psi Nc σ m2 (h j) (h (j + 1))) (fun j => crE_ph Nc σ m2 (h j)) := by
  have dn := fun {j} {p : crE_E N j L (h j) × ℝ × ℝ × ℝ} hp => crE_dn pk cd hR h hy hg hH hs hC (j := j) (p := p) hp
  have o := fun {j : ℕ} (hj : j + 1 < N) => crE_one (Nc := Nc) (L := L) (N := N) (σ := σ) (m2 := m2) (q := q) (g := g j) (gp := g (j + 1)) pk cd hj (h j) (h (j + 1)) ((flow_g_pos_le hy.rc j).2.trans hg)
      (by have := flow_g_half hy.rc j; linarith) (flow_g_anti hy.rc (Nat.le_succ j)) hR
  have tr := fun {j : ℕ} (hj : ¬ j + 1 < N) (p : crE_E N j L (h j) × ℝ × ℝ × ℝ) => crE_triv (Nc := Nc) (σ := σ) (m2 := m2) hj (h j) (h (j + 1)) p
  refine ⟨fun j x hx => ?_, fun j x hx => ?_, fun j x hx => ?_⟩
  · refine crE_cts (a := 1 / 16) (b := M * g j ^ 2) Fl ((dn hx).mono fun y hyz => ?_)
    by_cases hj : j + 1 < N
    · exact (o hj).2.2.1 y hyz x (dn hx).self_of_nhds
    · rw [(tr hj _).1, (tr hj _).1, sub_self, norm_zero]; have := pk.M0; positivity
  · refine crE_cts (a := M) (b := M * g j ^ 2) Fl ((dn hx).mono fun y hyz => ?_)
    by_cases hj : j + 1 < N
    · exact (o hj).2.2.2.2 y hyz x (dn hx).self_of_nhds
    · rw [(tr hj _).2.2, (tr hj _).2.2, sub_self, norm_zero]; have := pk.M0; positivity
  · have tt : Tendsto (fun y : P × (crE_E N j L (h j) × ℝ × ℝ × ℝ) => y.2) (Fl ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
    filter_upwards [tt.eventually (dn hx)] with y hyz
    refine ⟨?_, rfl⟩
    by_cases hj : j + 1 < N
    · exact (o hj).1 y.2 hyz
    · obtain ⟨a, b, -⟩ := tr hj y.2
      rw [a, b]; exact crE_i_zero _
end
end Rg
