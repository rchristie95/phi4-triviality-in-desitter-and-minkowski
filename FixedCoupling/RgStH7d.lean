import FixedCoupling.RgStH7c
/-!
# Package 8, file 7d: `SpecT_contr`, `SpecT_bdK`, `SpecT_dfK` from 8j, 7j and `SpecT_bdD`
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : st_Env}
theorem stH_nK_congr {L N j : ℕ} [NeZero L] {q : st_Prm} {a g : ℝ} {K K' : st_Act L N j} (h : ∀ X, Conn (st_G L N j) X → K X = K' X) : st_nK q a g K = st_nK q a g K' := by
  have h1 : st_nl q a K = st_nl q a K' := by
    unfold st_nl; exact iSup_congr fun X => iSup_congr fun hX => by rw [h X hX]
  have h2 : st_nh q a g K = st_nh q a g K' := by
    unfold st_nh; exact iSup_congr fun X => iSup_congr fun hX => by rw [h X hX]
  rw [st_nK, st_nK, h1, h2]
theorem stH_nK_zero {L N j : ℕ} [NeZero L] (q : st_Prm) (a g : ℝ) : st_nK q a g (0 : st_Act L N j) = 0 := by
  have h0 : ∀ (p : Seminorm ℝ (st_Fld L N)) φ, norm_T p (0 : st_Fn L N) φ = 0 := fun p φ => (norm_T_const p (0 : ℂ) φ).trans (by simp)
  simp [st_nK, st_nl, st_nh, h0]
theorem stH_DBc_self (hE : E.Ok) {V : E.Pot} (H : st_DB E.j E.g E.B E.Cp V) : st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V :=
  ⟨V, H, by
    have := hE.e0; have := hE.g0
    have h := stD_nV_smul E.j (E.H false) 0 (0 : E.Pot); rw [zero_smul, norm_zero, zero_mul] at h
    rw [sub_self, h]; positivity⟩
/-- `C_RG (1+B)³ g³`. -/
noncomputable def stH_l (E : st_Env) : ℝ := E.r * (1 + E.B) ^ 3 * E.g ^ 3
theorem stH_l_pos (hE : E.Ok) : 0 < stH_l E := by have := hE.r0; have := hE.B1; have := hE.g0; unfold stH_l; positivity
noncomputable def stH_dc (C : ℝ) (_ : st_Prm) (L : ℕ) (_ _ _ r B : ℝ) : ℝ :=
  (1 / (64 * (1 + |st_Mc (C * (1 + r)) 0 2|) * (1 + |r|) * (1 + |B|) ^ 3 * (1 + (L:ℝ)) ^ (1 / 2 : ℝ))) ^ (4 / 3 : ℝ)
theorem stH_dc_use (hE : E.Ok) {C C₂ : ℝ} (hC₂ : 1 ≤ C₂) (hC : C₂ ≤ C) (hg : E.g ≤ stH_dc C E.q E.L E.Cp E.c E.e E.r E.B) :
    stH_l E * (st_Mc (C₂ * (1 + E.r)) 0 2 * E.g ^ (-((0:ℕ):ℝ) - 9 / 4 * (((2:ℕ):ℝ) - 1))) ≤ 1 / 64 * (E.L : ℝ) ^ (-1 / 2 : ℝ) := by
  have hB := hE.B1; have hg0 := hE.g0; have hr := hE.r0
  have hL : (0:ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  have hC0 : 0 ≤ C := by linarith
  have hMM : st_Mc (C₂ * (1 + E.r)) 0 2 ≤ st_Mc (C * (1 + E.r)) 0 2 := by unfold st_Mc; gcongr
  have M0 : 0 ≤ st_Mc (C₂ * (1 + E.r)) 0 2 := by unfold st_Mc; positivity
  rw [stH_dc, abs_of_nonneg (M0.trans hMM), abs_of_pos hr, abs_of_pos (by linarith : 0 < E.B)] at hg
  set M := st_Mc (C₂ * (1 + E.r)) 0 2
  set M' := st_Mc (C * (1 + E.r)) 0 2
  have M0' := M0.trans hMM
  have h1 : E.g ^ (3 / 4 : ℝ) ≤ 1 / (64 * (1 + M') * (1 + E.r) * (1 + E.B) ^ 3 * (1 + (E.L:ℝ)) ^ (1 / 2 : ℝ)) := by
    refine (Real.rpow_le_rpow hg0.le hg (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity)]; norm_num
  have h2 : E.g ^ 3 * E.g ^ (-((0:ℕ):ℝ) - 9 / 4 * (((2:ℕ):ℝ) - 1)) = E.g ^ (3 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_add hg0]; norm_num
  have h3 : (1 + (E.L:ℝ)) ^ (-1 / 2 : ℝ) ≤ (E.L : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_le_rpow_of_nonpos hL (by linarith) (by norm_num)
  have h4 : ((1 + (E.L:ℝ)) ^ (1 / 2 : ℝ))⁻¹ = (1 + (E.L:ℝ)) ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_neg (by positivity)]; norm_num
  calc _ = M * E.r * (1 + E.B) ^ 3 * E.g ^ (3 / 4 : ℝ) := by rw [stH_l, ← h2]; ring
    _ ≤ (1 + M') * (1 + E.r) * (1 + E.B) ^ 3 * (1 / (64 * (1 + M') * (1 + E.r) * (1 + E.B) ^ 3 * (1 + (E.L:ℝ)) ^ (1 / 2 : ℝ))) := by gcongr <;> linarith
    _ = 1 / 64 * ((1 + (E.L:ℝ)) ^ (1 / 2 : ℝ))⁻¹ := by field_simp
    _ ≤ _ := by rw [h4]; gcongr
theorem stH_zero_dV : (fun i : Fin 0 => (i.elim0 : E.Pot)) = fun _ => 0 := funext fun i => i.elim0

/-- **The contraction.** -/
theorem st_T_contr (h4a : Spec4a) (h8j : Spec8j) (hD : SpecT_bdD) : SpecT_contr := by
  refine st_lvl3_imp ?_ (st_lvl3_g stH_dc (fun C q L Cp c e r B => by unfold stH_dc; positivity) (st_lvl3_and (st_lvl13_chain h4a h8j) (st_lvl23 hD)))
  rintro E hE C hC ⟨⟨⟨_, _, _, C₁, c1, F1, F2⟩, C₂, c2, c2', F3⟩, hg⟩ γ Vb Kb V K H dK hdK hdn
  have l0 := stH_l_pos hE
  have hr := hE.r0
  have hnum := stH_dc_use hE c2 c2' hg
  have M0 : 0 ≤ st_Mc (C₂ * (1 + E.r)) 0 2 * E.g ^ (-((0:ℕ):ℝ) - 9 / 4 * (((2:ℕ):ℝ) - 1)) := by have := hE.g0; unfold st_Mc; positivity
  set d₀ : E.Act := (((stH_l E)⁻¹ : ℝ) : ℂ) • K with hd₀
  have e0 : ((stH_l E : ℝ) : ℂ) • d₀ = K := stH_unscale l0.ne' K
  have key := stH_seg02 hE (fun V K => st_oK E.w E.Γ γ V K) V d₀ dK l0.le M0 fun t ht => by
    rw [e0]
    have := F3 γ Vb Kb V _ (stH_Dat_smul hE H ht.1 ht.2) 0 2 (fun _ => 0) ![d₀, dK] (fun i => i.elim0)
      (Fin.forall_fin_two.2 ⟨stH_adm_smul _ H.adm, hdK⟩) (Fin.forall_fin_two.2 ⟨stH_nK_scale hE H.adm l0 H.bd, hdn⟩)
    rwa [ite_eq_right (by norm_num)] at this
  rw [e0] at key
  have D1 := fun (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) => F3 γ Vb Kb V _ (stH_Dat_smul hE H ht.1 ht.2) 0 1 (fun _ => 0) (fun _ => dK) (fun i => i.elim0) (fun _ => hdK) fun _ => hdn
  have D11 := D1 1 ⟨zero_le_one, le_rfl⟩
  have D10 := D1 0 ⟨le_rfl, zero_le_one⟩
  rw [Complex.ofReal_one, one_smul] at D11
  rw [Complex.ofReal_zero, zero_smul] at D10
  set A : E.Actp := fun X φ => st_der (m := 0) (n := 1) (fun V K => st_oK E.w E.Γ γ V K X φ) V K (fun _ => 0) (fun _ => dK) with hA
  set A0 : E.Actp := fun X φ => st_der (m := 0) (n := 1) (fun V K => st_oK E.w E.Γ γ V K X φ) V 0 (fun _ => 0) (fun _ => dK) with hA0
  have b0 : st_nK E.q 1 E.gp A0 ≤ ENNReal.ofReal (1 / 64 * (E.L : ℝ) ^ (-1 / 2 : ℝ)) := F2 γ V (F1 γ Vb Kb H.bg) H.V dK hdK hdn
  have e : st_nK E.q 1 E.gp A = st_nK E.q 1 E.gp ((A - A0) + A0) := by rw [sub_add_cancel]
  have hsub : st_Adm (A - A0) := by
    have := stH_adm_add D11.2.1 (stH_adm_smul (-1) D10.2.1); rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have b1 : st_nK E.q 1 E.gp (A - A0) ≤ ENNReal.ofReal (1 / 64 * (E.L : ℝ) ^ (-1 / 2 : ℝ)) := by
    refine le_trans (le_of_eq (stH_nK_congr fun X hX => ?_)) (key.trans (ENNReal.ofReal_le_ofReal hnum))
    funext φ
    exact congrArg₂ (· - ·) (stH_der01 (D11.1 X hX φ)) (stH_der01 (D10.1 X hX φ))
  change st_nK E.q 1 E.gp A ≤ _
  rw [e]
  refine (stH_nK_add hE.ρ0 hsub D10.2.1).trans ((add_le_add b1 b0).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

theorem stH_L_half (hE : E.Ok) : (E.L : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := by
  have : (1:ℝ) ≤ E.L := by exact_mod_cast NeZero.pos E.L
  exact Real.rpow_le_one_of_one_le_of_nonpos this (by norm_num)
/-- **The bound of `K₊`.** -/
theorem st_T_bdK (h4a : Spec4a) (h7j : Spec7j) (hD : SpecT_bdD) (hc : SpecT_contr) : SpecT_bdK := by
  refine st_lvl2_imp ?_ (st_lvl2_and (st_lvl12_chain h4a (st_lvlR2 h7j)) (st_lvl2_and (st_lvl12 (st_lvl01 (st_lvl3_free hc))) hD))
  rintro E hE C hC ⟨⟨D, d1, d2, C₁, c1, F1, F2⟩, _, _, _, ⟨_, _, _, F3⟩, _, _, _, F4⟩ γ Vb Kb V K H hCr
  have l0 := stH_l_pos hE
  have hB := hE.B1; have hg0 := hE.g0; have hr := hE.r0; have hgp := hE.gp0; have hgp0 := stH_gp hE
  have H0 : E.Dat γ Vb Kb V 0 := by have := stH_Dat_smul hE H le_rfl zero_le_one; rwa [Complex.ofReal_zero, zero_smul] at this
  have adm : ∀ K, E.Dat γ Vb Kb V K → st_Adm (st_oK E.w E.Γ γ V K) := fun K H => by
    have := (F4 γ Vb Kb V K H 0 0 (fun _ => 0) (fun _ => 0) (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0).2.1
    simpa only [stH_der00] using this
  set d₀ : E.Act := (((stH_l E)⁻¹ : ℝ) : ℂ) • K with hd₀
  have e0 : ((stH_l E : ℝ) : ℂ) • d₀ = K := stH_unscale l0.ne' K
  have a0 : st_Adm d₀ := stH_adm_smul _ H.adm
  have n0 : st_nK E.q 1 E.g d₀ ≤ 1 := stH_nK_scale hE H.adm l0 H.bd
  have L1 := stH_L_half hE
  have key := stH_seg11 hE (fun V K => st_oK E.w E.Γ γ V K) V 0 0 d₀ (a := 0) (b := stH_l E) (M := 0) (M' := 1 / 32) le_rfl l0.le le_rfl (by norm_num) fun t ht => by
    have Ht := stH_Dat_smul hE H ht.1 ht.2
    have z : st_nV E.j (E.H false) (0 : E.Pot) ≤ 1 := by
      have := stD_nV_smul E.j (E.H false) 0 (0 : E.Pot); rw [zero_smul, norm_zero, zero_mul] at this; rw [this]; exact zero_le_one
    simp only [smul_zero, add_zero, zero_add, e0, deriv_const]
    have n1 := F4 γ Vb Kb V _ Ht 1 1 (fun _ => 0) (fun _ => d₀) (fun _ => z) (fun _ => a0) fun _ => n0
    have n2 := F4 γ Vb Kb V _ Ht 0 1 (fun _ => 0) (fun _ => d₀) (fun i => i.elim0) (fun _ => a0) fun _ => n0
    have n3 := F3 γ Vb Kb V _ Ht d₀ a0 n0
    have ee : ∀ X, Conn E.Gp X → (fun φ => deriv (fun w : ℂ => st_oK E.w E.Γ γ V ((t : ℂ) • K + w • d₀) X φ) 0) =
        fun φ => st_der (m := 0) (n := 1) (fun V K => st_oK E.w E.Γ γ V K X φ) V ((t : ℂ) • K) (fun _ => 0) (fun _ => d₀) := fun X hX => funext fun φ => (stH_der01 (n2.1 X hX φ)).symm
    refine ⟨n1.1, ⟨stH_adm_zero, by rw [ENNReal.ofReal_zero]; exact (stH_nK_zero E.q 1 _).le⟩, ⟨fun X hX => ee X hX ▸ n2.2.1.smooth X hX, fun X hX φ => ?_, fun X hX => ee X hX ▸ n2.2.1.dep X hX⟩, ?_⟩
    · exact (congrFun (ee X hX) (-φ)).trans ((n2.2.1.even X hX φ).trans (congrFun (ee X hX) φ).symm)
    · rw [stH_nK_congr ee]
      refine n3.trans (ENNReal.ofReal_le_ofReal ?_)
      linarith
  simp only [smul_zero, add_zero, zero_add, e0, zero_mul] at key
  have a1 := adm K H
  have a2 := adm 0 H0
  have hsub : st_Adm (st_oK E.w E.Γ γ V K - st_oK E.w E.Γ γ V 0) := by
    have := stH_adm_add a1 (stH_adm_smul (-1) a2); rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have hI : E.In 0 V (0 : E.Act) := ⟨stH_DBc_self hE H.V, stH_adm_zero, le_rfl, by have := hE.e0; positivity, by rw [stH_nK_zero E.q 1 _]; exact zero_le, fun _ => rfl⟩
  have b0 : st_nK E.q 1 E.gp (st_oK E.w E.Γ γ V (0 : E.Act)) ≤ ENNReal.ofReal (D * ((1 + E.B) ^ 3 * E.g ^ 3 + 0)) := by
    have z : st_K0 (0 : E.Act) = 0 := by unfold st_K0; simp
    rw [st_oK, z]
    exact stH_nK_a hE (F2 0 γ V 0 (F1 γ Vb Kb H.bg) ((st_In_c _).2 hI))
  rw [← sub_add_cancel (st_oK E.w E.Γ γ V K) (st_oK E.w E.Γ γ V 0)]
  refine (stH_nK_add hE.ρ0 hsub a2).trans ((add_le_add key b0).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h8 : E.g ^ 3 ≤ 8 * E.gp ^ 3 := by
    calc E.g ^ 3 ≤ (2 * E.gp) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have hC1 : D ≤ E.r / 32 := by linarith
  have P0 : 0 ≤ (1 + E.B) ^ 3 * E.g ^ 3 := by positivity
  calc _ ≤ stH_l E * (1 / 32) + E.r / 32 * ((1 + E.B) ^ 3 * E.g ^ 3) := by nlinarith
    _ = E.r / 16 * (1 + E.B) ^ 3 * E.g ^ 3 := by rw [stH_l]; ring
    _ ≤ E.r / 16 * (1 + E.B) ^ 3 * (8 * E.gp ^ 3) := by gcongr
    _ ≤ _ := by have : 0 ≤ E.r * (1 + E.B) ^ 3 * E.gp ^ 3 := by positivity
                linarith
end Rg
