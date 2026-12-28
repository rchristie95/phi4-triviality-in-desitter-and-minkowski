import FixedCoupling.RgCrE9
/-!
# Package C6, part 10: from the flow in the new variables to the critical flow, with all bounds
-/
open Finset MeasureTheory Filter
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

theorem crE_Kd_congr {L N j : ℕ} [NeZero L] {q : st_Prm} {g CR : ℝ} (hj : j ≤ N) {K K' : st_Act L N j} (h : ∀ X, Conn (st_G L N j) X → K X = K' X)
    (a : st_Adm K') (s : ∀ S, st_pres L N j S → st_SymK S K' K') (n : st_nK q 1 g K' ≤ ENNReal.ofReal (4 * CR * g ^ 3)) (r : ∀ X φ, (K X φ).im = 0) :
    crE_Kd q g CR K where
  adm := stH_adm_congr h a
  sym S hS X hX φ := by rw [h _ hX, h _ (crE_actX_conn hj hS hX)]; exact s S hS X hX φ
  small := by rwa [stH_nK_congr h]
  real := r

theorem crE_sub0 {L N j : ℕ} [NeZero L] (q : st_Prm) (g : ℝ) {K K' : st_Act L N j} (h : ∀ X, Conn (st_G L N j) X → K X = K' X) : st_nK q 1 g (K - K') = 0 :=
  (stAu_nK_zero_iff q 1 g _).2 fun X hX => by rw [Pi.sub_apply, h X hX, sub_self]

section
variable (Nc L N : ℕ) [NeZero L] (σ m2 : ℝ) (U : ℕ → ℝ × ℝ × ℝ)
/-- The activities of the flow of the actual map. -/
noncomputable def crE_K : ∀ j, st_Act L N j
  | 0 => 0
  | j + 1 => crE_kp Nc L N σ m2 j (crE_K j) (U j)
/-- The couplings of the flow in physical coordinates. -/
noncomputable def crE_V (j : ℕ) : ℝ × ℝ × ℝ := crE_in Nc L N σ m2 j (U j)
end

section
variable {Nc L N : ℕ} [NeZero L] {σ m2 : ℝ} {q : st_Prm} {Cp CR A M gs B cc T H x : ℝ} {g zb mb : ℕ → ℝ} {U : ℕ → ℝ × ℝ × ℝ}
  (pk : crE_Pk Nc L q Cp CR A M gs) (cd : crE_cd L N σ m2) (hR : 0 < CR) (F : crE_Fl Nc L N σ m2 q CR B cc T H x g zb mb U)
  (hg : x ≤ gs) (hH : 0 ≤ H) (hC : bbs_Z cc 0 T + 2 ≤ Cp) (hM : M * x ≤ flow_rad A)
include pk cd hR F hg hH hC

theorem crE_u (j : ℕ) : |(U j).2.1| ≤ (bbs_Z cc 0 T + 1) * g j ∧ crE_Ud Cp (g j) (U j) := by
  obtain ⟨h1, h2, h3⟩ := F.dom j
  obtain ⟨-, a, -, b⟩ := crE_Ub pk cd hR F.hy (by rw [F.g0]; exact hg) hH F.hs hC h1 h2 h3
  exact ⟨a, b⟩
theorem crE_g (j : ℕ) : 0 < g j ∧ g j ≤ gs ∧ g j ≤ x ∧ g j / 2 ≤ g (j + 1) ∧ g (j + 1) ≤ g j := by
  have a := (flow_g_pos_le F.hy.rc j)
  rw [F.g0] at a
  exact ⟨a.1, a.2.trans hg, a.2, by linarith [flow_g_half F.hy.rc j], flow_g_anti F.hy.rc (Nat.le_succ j)⟩

/-- The two sequences of activities agree on connected polymers. -/
theorem crE_same : ∀ j, j < N → (∀ X, Conn (st_G L N j) X → crE_K Nc L N σ m2 U j X = bbs_KK 0 (crE_Psi Nc L N σ m2) U j X) ∧
    crE_Kd q (g j) CR (crE_K Nc L N σ m2 U j) := by
  have kd0 : ∀ j ≤ N, crE_Kd q (g j) CR (bbs_KK 0 (crE_Psi Nc L N σ m2) U j) := fun j hj =>
    ⟨F.adm j, F.sym j hj, (F.small j).trans (ENNReal.ofReal_le_ofReal (by have := (crE_g pk cd hR F hg hH hC j).1; gcongr; norm_num)), F.real j⟩
  have mk : ∀ j ≤ N, (∀ X, Conn (st_G L N j) X → crE_K Nc L N σ m2 U j X = bbs_KK 0 (crE_Psi Nc L N σ m2) U j X) →
      (∀ X φ, (crE_K Nc L N σ m2 U j X φ).im = 0) → crE_Kd q (g j) CR (crE_K Nc L N σ m2 U j) := fun j hj h r =>
    crE_Kd_congr hj h (kd0 j hj).adm (kd0 j hj).sym (kd0 j hj).small r
  intro j
  induction j with
  | zero => exact fun hj => ⟨fun _ _ => rfl, mk 0 (Nat.zero_le _) (fun _ _ => rfl) fun _ _ => rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨g1, g2, -, g3, g4⟩ := crE_g pk cd hR F hg hH hC j
    have u := (crE_u pk cd hR F hg hH hC j).2
    have s := pk.step N j σ m2 cd hj _ _ g1 g2 g3 g4 _ _ _ _ h2 u (kd0 j (by omega)) u
    have d := s.2.2.2.1
    rw [crE_sub0 q _ h1, sub_self, norm_zero, mul_zero, mul_zero, ENNReal.ofReal_zero, add_zero] at d
    have e := (stAu_nK_zero_iff q 1 _ _).1 (le_antisymm d zero_le)
    have E : ∀ X, Conn (st_G L N (j + 1)) X → crE_K Nc L N σ m2 U (j + 1) X = bbs_KK 0 (crE_Psi Nc L N σ m2) U (j + 1) X := fun X hX => by
      have h3 : bbs_KK 0 (crE_Psi Nc L N σ m2) U (j + 1) = crE_cut (crE_kp Nc L N σ m2 j (bbs_KK 0 (crE_Psi Nc L N σ m2) U j) (U j)) := ite_eq_left hj
      rw [h3, crE_cut_eq _ hX]
      exact sub_eq_zero.1 (e X hX)
    exact ⟨E, mk _ hj.le E s.1.2.1⟩

/-- The flow of the couplings. -/
theorem crE_Vstep (hM : M * x ≤ flow_rad A) {j : ℕ} (hj : j + 1 < N) : crE_V Nc L N σ m2 U (j + 1) = crE_vp Nc L N σ m2 j (crE_K Nc L N σ m2 U j) (U j) := by
  obtain ⟨h1, h2⟩ := crE_same pk cd hR F hg hH hC j (by omega)
  obtain ⟨g1, g2, g5, g3, g4⟩ := crE_g pk cd hR F hg hH hC j
  have u := (crE_u pk cd hR F hg hH hC j).2
  have k0 : crE_Kd q (g j) CR (bbs_KK 0 (crE_Psi Nc L N σ m2) U j) :=
    ⟨F.adm j, F.sym j (by omega), (F.small j).trans (ENNReal.ofReal_le_ofReal (by gcongr; norm_num)), F.real j⟩
  obtain ⟨-, -, -, -, s5, -, s7⟩ := pk.step N j σ m2 cd hj _ _ g1 g2 g3 g4 _ _ _ _ h2 u k0 u
  rw [crE_sub0 q _ h1, sub_self, norm_zero, ENNReal.toReal_zero, mul_zero, mul_zero, add_zero] at s7
  have e := sub_eq_zero.1 (norm_le_zero_iff.1 s7)
  have f : U (j + 1) = crE_out Nc L N σ m2 (j + 1) (crE_vp Nc L N σ m2 j (crE_K Nc L N σ m2 U j) (U j)) := by
    have := F.fl j
    rw [crE_c_phi _ _ _ _ _ _ hj, crE_Phi, ite_eq_left hj] at this
    simp only at this
    rw [← e] at this
    rw [this, crE_rho]; abel
  have ha := (pk.adm N j σ m2 cd hj).ha'
  rw [(crE_a_eq Nc L N σ m2 j).2] at ha
  rw [crE_V, f, crE_in, crE_out, flow_inv_T (A := A) (by linarith [pk.A1]) ha (s5.trans (le_trans (mul_le_mul_of_nonneg_left g5 pk.M0) hM)), crE_us_sc]
end
end Rg
