import FixedCoupling.RgStH7d
/-!
# Package 8, file 7e: `SpecT_dfK`
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : st_Env}
theorem stH_adm_congr {L N j : ℕ} [NeZero L] {K K' : st_Act L N j} (h : ∀ X, Conn (st_G L N j) X → K X = K' X) (H : st_Adm K') : st_Adm K :=
  ⟨fun X hX => h X hX ▸ H.smooth X hX, fun X hX => h X hX ▸ H.even X hX, fun X hX => h X hX ▸ H.dep X hX⟩
theorem stH_nK_neg {L N j : ℕ} [NeZero L] (q : st_Prm) (a g : ℝ) (K : st_Act L N j) : st_nK q a g (-K) = st_nK q a g K := by
  have h0 : ∀ (p : Seminorm ℝ (st_Fld L N)) X φ, norm_T p ((-K) X) φ = norm_T p (K X) φ := fun p X φ => norm_T_neg p (K X) φ
  simp only [st_nK, st_nl, st_nh, h0]
theorem stH_adm_sub {L N j : ℕ} [NeZero L] {K K' : st_Act L N j} (h : st_Adm K) (h' : st_Adm K') : st_Adm (K - K') := by
  have := stH_adm_add h (stH_adm_smul (-1) h'); rwa [neg_one_smul, ← sub_eq_add_neg] at this
/-- The data on the segment from the background to the input. -/
theorem stH_Dat_seg (hE : E.Ok) {γ : ℂ} {Vb : E.Pot} {Kb : E.Act} {V : E.Pot} {K : E.Act} (H : E.Dat γ Vb Kb V K) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    E.Dat γ Vb Kb (Vb + (t : ℂ) • (V - Vb)) (Kb + (t : ℂ) • (K - Kb)) := by
  have hB := hE.B1; have hg0 := hE.g0; have hr := hE.r0
  have l0 := (stH_l_pos hE).le
  have b1 : st_nK E.q 1 E.g Kb ≤ ENNReal.ofReal (stH_l E) := H.bg.small.trans (ENNReal.ofReal_le_ofReal (by
    rw [stH_l]
    have : (8:ℝ) ≤ (1 + E.B) ^ 3 := by nlinarith [sq_nonneg (E.B - 1), mul_nonneg (by linarith : 0 ≤ E.B - 1) (sq_nonneg (1 + E.B))]
    have : 8 * E.r ≤ E.r * (1 + E.B) ^ 3 := by nlinarith
    gcongr))
  refine ⟨H.bg, stH_DB_conv (stH_DB_mono hE hB H.bg.dom) H.V h0 h1, stH_adm_add H.bg.adm (stH_adm_smul _ (stH_adm_sub H.adm H.bg.adm)), ?_⟩
  have e : Kb + (t : ℂ) • (K - Kb) = ((1 - t : ℝ) : ℂ) • Kb + (t : ℂ) • K := by push_cast; module
  have h1' : 0 ≤ 1 - t := by linarith
  rw [e]
  refine (stH_nK_add hE.ρ0 (stH_adm_smul _ H.bg.adm) (stH_adm_smul _ H.adm)).trans ((add_le_add ((stH_nK_smul hE.ρ0 _ H.bg.adm).trans (mul_le_mul_right b1 _))
    ((stH_nK_smul hE.ρ0 _ H.adm).trans (mul_le_mul_right H.bd _))).trans (le_of_eq ?_))
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1', ← ENNReal.ofReal_mul h1', ← ENNReal.ofReal_mul h0]
  change _ + ENNReal.ofReal (t * stH_l E) = ENNReal.ofReal (stH_l E)
  rw [← ENNReal.ofReal_add (mul_nonneg h1' l0) (mul_nonneg h0 l0)]; congr 1; ring
theorem stH_scale_le {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) : (x + ε)⁻¹ * x ≤ 1 := by
  rw [inv_mul_le_iff₀ (by positivity)]; linarith
/-- For one environment, with free constants. -/
theorem stH_dfK (hE : E.Ok) {G : E.Pot → E.Act → E.Actp} {V : E.Pot} {K : E.Act} (dV : E.Pot) {dK : E.Act} (hdK : st_Adm dK) (hfin : st_nK E.q 1 E.g dK ≠ ⊤) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ (v : E.Pot) (k : E.Act), st_nV E.j (E.H false) v ≤ 1 → st_Adm k → st_nK E.q 1 E.g k ≤ 1 →
      (∀ X, Conn E.Gp X → ∀ φ, AnalyticAt ℂ (st_line (fun V K => G V K X φ) (V + (t : ℂ) • dV) (K + (t : ℂ) • dK) (fun _ : Fin 1 => v) fun _ : Fin 1 => k) 0) ∧
      (st_Adm (fun X φ => deriv (fun w : ℂ => G (V + (t : ℂ) • dV + w • v) (K + (t : ℂ) • dK) X φ) 0) ∧
      st_nK E.q 1 E.gp (fun X φ => deriv (fun w : ℂ => G (V + (t : ℂ) • dV + w • v) (K + (t : ℂ) • dK) X φ) 0) ≤ ENNReal.ofReal M) ∧
      st_Adm (fun X φ => deriv (fun w : ℂ => G (V + (t : ℂ) • dV) (K + (t : ℂ) • dK + w • k) X φ) 0) ∧
      st_nK E.q 1 E.gp (fun X φ => deriv (fun w : ℂ => G (V + (t : ℂ) • dV) (K + (t : ℂ) • dK + w • k) X φ) 0) ≤ ENNReal.ofReal (1 / 32)) :
    st_nK E.q 1 E.gp (G (V + dV) (K + dK) - G V K) ≤ ENNReal.ofReal (1 / 2) * st_nK E.q 1 E.g dK + ENNReal.ofReal (M * st_nV E.j (E.H false) dV) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0:ℝ) < ε := hε
  set x := (st_nK E.q 1 E.g dK).toReal with hx
  set y := st_nV E.j (E.H false) dV with hy
  have x0 : 0 ≤ x := ENNReal.toReal_nonneg
  have y0 : 0 ≤ y := norm_nonneg _
  have ex : st_nK E.q 1 E.g dK = ENNReal.ofReal x := (ENNReal.ofReal_toReal hfin).symm
  set δ : ℝ := ε / (M + 1) with hδ
  have δ0 : 0 < δ := by positivity
  have ea := stH_unscale (A := E.Pot) (l := y + δ) (by positivity) dV
  have eb := stH_unscale (A := E.Act) (l := x + δ) (by positivity) dK
  have key := stH_seg11 hE G V K ((((y + δ)⁻¹ : ℝ) : ℂ) • dV) ((((x + δ)⁻¹ : ℝ) : ℂ) • dK) (a := y + δ) (b := x + δ) (by positivity) (by positivity) hM (by norm_num : (0:ℝ) ≤ 1 / 32) fun t ht => by
    rw [ea, eb]
    refine h t ht _ _ ?_ (stH_adm_smul _ hdK) (stH_nK_scale hE hdK (by positivity) ?_)
    · rw [stD_nV_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact stH_scale_le y0 δ0
    · rw [ex]; exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [ea, eb] at key
  refine key.trans ?_
  rw [ex, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : δ * (M + 1) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith
/-- **The difference of `K₊` from the background.** -/
theorem st_T_dfK (hD : SpecT_bdD) (hc : SpecT_contr) : SpecT_dfK := by
  refine st_lvl3_mono (fun _ _ _ _ _ r B C => 1 + |st_Mc (C * (1 + r)) 1 0 * (1 + B) ^ 3|) (fun _ _ _ _ _ _ _ _ _ => le_add_of_nonneg_right (abs_nonneg _)) ?_
    (st_lvl3_and hc (st_lvl23 hD))
  rintro E hE C hC ⟨⟨_, _, _, F3⟩, C₂, c2, c2', F4⟩ γ Vb Kb V K H
  have hB := hE.B1; have hg0 := hE.g0; have hr := hE.r0
  have hC0 : 0 ≤ C := by linarith
  have M0 : 0 ≤ st_Mc (C₂ * (1 + E.r)) 1 0 := by unfold st_Mc; positivity
  have hMM : st_Mc (C₂ * (1 + E.r)) 1 0 ≤ st_Mc (C * (1 + E.r)) 1 0 := by unfold st_Mc; gcongr
  have hfin : st_nK E.q 1 E.g (K - Kb) ≠ ⊤ := by
    have h1 := stH_nK_add hE.ρ0 (a := 1) (g := E.g) H.adm (stH_adm_smul (-1) H.bg.adm)
    rw [neg_one_smul, ← sub_eq_add_neg] at h1
    refine ne_top_of_le_ne_top ?_ (h1.trans (add_le_add H.bd ((stH_nK_neg _ _ _ _).le.trans H.bg.small)))
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have key := stH_dfK hE (G := fun V K => st_oK E.w E.Γ γ V K) (V := Vb) (K := Kb) (V - Vb) (stH_adm_sub H.adm H.bg.adm) hfin
    (M := st_Mc (C₂ * (1 + E.r)) 1 0 * (1 + E.B) ^ 3 * E.g ^ 2) (by positivity) fun t ht v k hv hk hkn => by
    have Ht := stH_Dat_seg hE H ht.1 ht.2
    have n1 := F4 γ Vb Kb _ _ Ht 1 1 (fun _ => v) (fun _ => k) (fun _ => hv) (fun _ => hk) fun _ => hkn
    have n2 := F4 γ Vb Kb _ _ Ht 0 1 (fun _ => 0) (fun _ => k) (fun i => i.elim0) (fun _ => hk) fun _ => hkn
    have n3 := F3 γ Vb Kb _ _ Ht k hk hkn
    have n4 := F4 γ Vb Kb _ _ Ht 1 0 (fun _ => v) (fun _ => 0) (fun _ => hv) (fun i => i.elim0) fun i => i.elim0
    have e2 := fun X hX => funext fun φ => (stH_der01 (n2.1 X hX φ)).symm
    have e4 := fun X hX => funext fun φ => (stH_der10 (n4.1 X hX φ)).symm
    refine ⟨n1.1, ⟨stH_adm_congr e4 n4.2.1, ?_⟩, stH_adm_congr e2 n2.2.1, ?_⟩
    · rw [stH_nK_congr e4]
      refine n4.2.2.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [ite_eq_left rfl, show (3 - ((1:ℕ):ℝ)) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    · rw [stH_nK_congr e2]
      refine n3.trans (ENNReal.ofReal_le_ofReal ?_)
      linarith [stH_L_half hE]
  rw [add_sub_cancel, add_sub_cancel] at key
  refine key.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have y0 : 0 ≤ st_nV E.j (E.H false) (V - Vb) := norm_nonneg _
  have : st_Mc (C₂ * (1 + E.r)) 1 0 * (1 + E.B) ^ 3 ≤ 1 + |st_Mc (C * (1 + E.r)) 1 0 * (1 + E.B) ^ 3| :=
    (mul_le_mul_of_nonneg_right hMM (by positivity)).trans ((le_abs_self _).trans (by linarith))
  gcongr
end Rg
