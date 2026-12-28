import FixedCoupling.RgStH8b
/-!
# Package 8, file 8c: 8j from 8h and 8i
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : st_Env}
theorem stH_line_an {F : E.Pot → E.Act → ℂ} {V : E.Pot} {k : E.Act} (h : AnalyticAt ℂ (fun t : ℂ => F V (t • k)) 0) :
    AnalyticAt ℂ (st_line F V (0 : E.Act) (fun _ : Fin 0 => 0) fun _ : Fin 1 => k) 0 := by
  have h3 : AnalyticAt ℂ (fun z : Fin 0 ⊕ Fin 1 → ℂ => z (.inr 0)) 0 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 0 ⊕ Fin 1 => ℂ) (.inr 0)).analyticAt _
  have := AnalyticAt.comp (g := fun t : ℂ => F V (t • k)) (f := fun z : Fin 0 ⊕ Fin 1 → ℂ => z (.inr 0)) (x := 0) h h3
  refine this.congr (Filter.Eventually.of_forall fun z => ?_)
  simp [st_line]
/-- 8j for one environment. -/
theorem stH_8j (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (hE : E.Ok) (hj : 1 ≤ E.j) {C C' : ℝ} (hC : 1 ≤ C) {γ : ℂ} {V : E.Pot} {k : E.Act} (hF : stH_Fp E C C' γ)
    (hV : st_DB E.j E.g E.B E.Cp V) (hk : st_Adm k) (hkn : st_nK E.q 1 E.g k ≤ 1) (ok : ∀ t : ℂ, ‖t‖ < E.e * E.g / C → E.Vok C γ (V - t • st_Q E.w V k))
    (h7 : ∀ (l : ℝ) (K : E.Act), E.In l V K → ({ E with c := C } : st_Env).K2ok l (st_K2 E.w V K))
    (hL : st_Adm (E.Lin V k) ∧ ∀ X, Conn E.G X → ∀ s, E.Ba s (C * E.lam s 1 * st_A E.q (1 - 1 / 2500) X) 1 X (E.Lin V k X))
    {X} (hX : Conn E.Gp X) (φ : E.Fld) :
    st_der (m := 0) (n := 1) (fun V K => st_oK E.w E.Γ γ V K X φ) V (0 : E.Act) (fun _ => 0) (fun _ => k) =
      deriv (fun t : ℂ => E.fp γ (V - t • st_Q E.w V k) (0 : E.Act) X φ) 0 + deriv (fun t : ℂ => E.fp γ V (t • E.Lin V k) X φ) 0 := by
  have hB := hE.B1; have hg0 := hE.g0; have he := hE.e0
  have hVc := stH_DBc_self hE hV
  have hW : ∀ b : E.Bk, st_I E.w V b 0 ≠ 0 := fun b => stH_I_ne _ _ _
  have hz0 := fun X (hX : Conn E.G X) φ => stH_K2_zero hE hVc h7 hX φ
  have hsm := (stH_Wfacts h1g h2a h2e E hE).2
  set r := min (E.e * E.g / C) (E.e * E.g ^ (9 / 4 : ℝ)) with hr
  have r0 : 0 < r := lt_min (by positivity) (by positivity)
  let F : (Fin 3 → ℂ) → ℂ := fun z => E.fp γ (V - z 0 • st_Q E.w V k) (z 1 • stH_Hq E V k (z 2)) X φ
  have hp : ∀ i : Fin 3, ∀ z : Fin 3 → ℂ, AnalyticAt ℂ (fun z : Fin 3 → ℂ => z i) z := fun i z => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticAt z
  have hFa : AnalyticAt ℂ F 0 := by
    refine (hF.fam 3 {z | ∀ i, ‖z i‖ < r} (E.e * E.g ^ (9 / 4 : ℝ)) (fun z => V - z 0 • st_Q E.w V k) (fun z => z 1 • stH_Hq E V k (z 2)) (stH_poly_open _)
      (fun z hz => ⟨ok _ ((hz 0).trans_le (min_le_left _ _)), ?_⟩) (fun x S z _ => analyticAt_const.sub ((hp 0 z).mul analyticAt_const)) fun Y hY ψ z _ => ?_).2 X hX φ 0
        (show ∀ i, _ by intro i; simpa using r0)
    · have h1 := ((hz 1).trans_le (min_le_right _ _)).le
      have h2 := stH_Hq_ok hE (by linarith : 0 ≤ C) hj hk hkn hVc h7 hL h1 ((hz 2).trans_le (min_le_right _ _)).le
      refine ⟨h2.adm, by positivity, le_rfl, fun Y hY s ψ => (h2.bd Y hY s ψ).trans (ENNReal.ofReal_le_ofReal ?_), h2.z⟩
      have a : 0 ≤ st_A E.q (1 - 1 / 2500) Y := (stH_A_pos hE.ρ0 _ _).le
      have b : 0 ≤ E.R s 1 Y ψ := (stH_R_pos s 1 Y ψ).le
      have c : E.lam s ‖z 1‖ ≤ E.lam s (E.e * E.g ^ (9 / 4 : ℝ)) := by
        rw [stH_lam_mul s ‖z 1‖, stH_lam_mul s (E.e * _)]; exact mul_le_mul_of_nonneg_right h1 (stH_lam_nn hE s zero_le_one)
      change C * E.lam s ‖z 1‖ * _ * _ ≤ C * E.lam s _ * _ * _
      gcongr
    · exact (hp 1 z).mul ((stH_Hq_an h1g h2a h2e hE hW hk hY ψ (hz0 Y hY ψ) (z 2)).comp (f := fun z : Fin 3 → ℂ => z 2) (hp 2 z))
  have ch := st_chain3 hFa (Filter.Eventually.of_forall fun t => by simp [F])
  have eA : (fun t : ℂ => F ![t, 0, 0]) = fun t => E.fp γ (V - t • st_Q E.w V k) 0 X φ := by funext t; simp [F]
  have eB : (fun t : ℂ => F ![0, t, 0]) = fun t => E.fp γ V (t • E.Lin V k) X φ := by funext t; simp [F, stH_Hq]
  have eK : ∀ t : ℂ, F ![t, t, t] = st_oK E.w E.Γ γ V (t • k) X φ := fun t => by
    have e0 : st_K0 (t • k : E.Act) = t • k := by unfold st_K0; rw [ite_eq_right (by omega)]
    have e1 : st_oK E.w E.Γ γ V (t • k : E.Act) = E.fp γ (V - t • st_Q E.w V k) (st_K2 E.w V (t • k)) := by
      change E.fp γ (V - st_Q E.w V (st_K0 (t • k : E.Act))) (st_K2 E.w V (st_K0 (t • k : E.Act))) = _
      rw [e0, stH_Q_smul hsm V hk t]
    rw [e1]
    change E.fp γ (V - t • st_Q E.w V k) (t • stH_Hq E V k t) X φ = _
    rw [stH_fp_congr γ _ fun Y hY => ?_]
    by_cases ht : t = 0
    · funext ψ; rw [ht, zero_smul, zero_smul, hz0 Y hY ψ]; rfl
    · unfold stH_Hq; rw [ite_eq_right ht, smul_inv_smul₀ ht]
  rw [funext eK, eA, eB] at ch
  have hKa : AnalyticAt ℂ (fun t : ℂ => st_oK E.w E.Γ γ V (t • k) X φ) 0 := by
    have h3 : AnalyticAt ℂ (fun t : ℂ => (![t, t, t] : Fin 3 → ℂ)) 0 := by
      have := (ContinuousLinearMap.pi (R := ℂ) fun _ : Fin 3 => ContinuousLinearMap.id ℂ ℂ).analyticAt 0
      refine this.congr (Filter.Eventually.of_forall fun t => ?_)
      funext i; fin_cases i <;> rfl
    have := AnalyticAt.comp (g := F) (f := fun t : ℂ => (![t, t, t] : Fin 3 → ℂ)) (x := 0) (by convert hFa using 1; funext i; fin_cases i <;> rfl) h3
    exact this.congr (Filter.Eventually.of_forall eK)
  rw [stH_der01 (stH_line_an (F := fun V K => st_oK E.w E.Γ γ V K X φ) hKa), ← ch.deriv]
  simp only [zero_add]
/-- `(C+1)/L ≤ L^{-1/2}/64` for `L ≥ (64(C+1))²`. -/
theorem stH_L_use {C : ℝ} (hC : 1 ≤ C) {L : ℕ} (h : ⌈(64 * (C + 1)) ^ 2⌉₊ ≤ L) : (L : ℝ)⁻¹ + C * (L : ℝ)⁻¹ ≤ 1 / 64 * (L : ℝ) ^ (-1 / 2 : ℝ) := by
  have h1 : (64 * (C + 1)) ^ 2 ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h)
  have h0 : (0:ℝ) < L := lt_of_lt_of_le (by positivity) h1
  have h2 : 64 * (C + 1) ≤ Real.sqrt L := Real.le_sqrt_of_sq_le h1
  have h3 : (L : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt L)⁻¹ := by rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg h0.le, Real.sqrt_eq_rpow]
  have h4 : 0 < Real.sqrt L := Real.sqrt_pos.2 h0
  have h5 : (L : ℝ) = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt h0.le).symm
  rw [h3]
  have h6 : (L : ℝ)⁻¹ = (Real.sqrt L)⁻¹ * (Real.sqrt L)⁻¹ := by rw [← mul_inv, ← h5]
  have h7 : (C + 1) * (Real.sqrt L)⁻¹ ≤ 1 / 64 := by rw [← div_eq_mul_inv, div_le_iff₀ h4]; linarith
  have h8 : 0 < (Real.sqrt L)⁻¹ := by positivity
  rw [h6]; nlinarith
/-- What 8j needs at level 1. -/
def stH_P2 (E : st_Env) (C : ℝ) : Prop := stH_P E C ∧ (∀ (l : ℝ) (V : E.Pot) (K : E.Act), E.In l V K → ({ E with c := C } : st_Env).K2ok l (st_K2 E.w V K)) ∧
  (1 ≤ E.j → ∀ (γ : ℂ) (V : E.Pot), ‖γ‖ ≤ E.c * E.g ^ 2 → st_DB E.j E.g E.B E.Cp V → ∀ k : E.Act, st_Adm k → st_nK E.q 1 E.g k ≤ 1 → st_Adm (E.Lin V k) ∧
    ∀ X, Conn E.G X → ∀ s, E.Ba s (C * E.lam s 1 * st_A E.q (1 - 1 / 2500) X) 1 X (E.Lin V k X))
theorem stH_P_mono (hE : E.Ok) {C C' : ℝ} (h : C ≤ C') (H : stH_P E C) : stH_P E C' :=
  ⟨fun l V K hI γ hγ => ⟨st_Vok_mono hE h (H.1 l V K hI γ hγ).1, st_Vok_mono hE h (H.1 l V K hI γ hγ).2⟩, fun V hV K hK hn => (H.2 V hV K hK hn).trans h⟩
theorem stH_P2_lvl (h3g : Spec3g) (h4b : Spec4b) (h7a : Spec7a) (h8l : Spec8l) : st_lvl1 stH_P2 := by
  refine st_lvl1_imp ?_ (st_lvl1_and h7a (st_lvl1_chain (stH_P_lvl h3g h4b) h8l))
  rintro E hE C hC ⟨⟨D, d1, d2, F1⟩, D', d1', d2', C₁, c1, c2, F2, C₂, c3, c4, F3⟩
  refine ⟨stH_P_mono hE (c2.trans d2') F2, fun l V K h => st_K2ok_mono hE d2 (F1 l V K h), fun hj γ V hγ hV k hk hkn => ?_⟩
  have hVc := stH_DBc_self hE hV
  obtain ⟨a, b⟩ := F3 hj V hVc (F2.1 0 V 0 (stH_In0 hE hVc) γ hγ).2.a k hk hkn
  refine ⟨a, fun X hX s φ => (b X hX s φ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have u := stH_lam_nn hE s zero_le_one
  have v : 0 ≤ st_A E.q (1 - 1 / 2500) X := (stH_A_pos hE.ρ0 _ _).le
  have w : 0 ≤ E.R s 1 X φ := (stH_R_pos s 1 X φ).le
  have := c4.trans d2'
  change C₂ * E.lam s 1 * _ * _ ≤ C * E.lam s 1 * _ * _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this u) v) w
/-- 8j. -/
theorem st_8j (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (h3g : Spec3g) (h4b : Spec4b) (h6g : Spec6g) (h7a : Spec7a) (h7b : Spec7b) (h7i : Spec7i) (h8b : Spec8b)
    (h8h : Spec8h) (h8i : Spec8i) (h8l : Spec8l) : Spec8j := by
  refine st_lvl3_imp ?_ (st_lvl3_and (stH_Fp_lvl h6g h7b h7i h8b (stH_P2_lvl h3g h4b h7a h8l))
    (st_lvl3_and (st_lvl23 (st_lvl12 (st_lvl01 (st_lvl0_L (fun C _ _ _ => ⌈(64 * (C + 1)) ^ 2⌉₊) (st_lvl10_chain h4b h8h))))) h8i))
  rintro E hE C hC ⟨⟨C', c0, c0', C₁, c1, c2, ⟨F1, F2, F3⟩, F4⟩, _, _, _, ⟨C₃, c3, -, ⟨C₂, c4, F5, F6⟩, hL⟩, _, _, _, F7⟩ γ V hγ hV k hk hkn
  rcases Nat.eq_zero_or_pos E.j with hj | hj
  · have e : ∀ X φ, st_der (m := 0) (n := 1) (fun V K => st_oK E.w E.Γ γ V K X φ) V (0 : E.Act) (fun _ => 0) (fun _ => k) = 0 := fun X φ => by
      have e0 : ∀ K : E.Act, st_K0 K = 0 := fun K => by unfold st_K0; rw [ite_eq_left hj]
      have e1 : ∀ K : E.Act, st_oK E.w E.Γ γ V K = st_Kp E.w E.Γ γ V 0 := fun K => by unfold st_oK; rw [e0]
      have hc : AnalyticAt ℂ (fun t : ℂ => st_oK E.w E.Γ γ V (t • k) X φ) 0 := by simp only [e1]; exact analyticAt_const
      rw [stH_der01 (stH_line_an (F := fun V K => st_oK E.w E.Γ γ V K X φ) hc)]
      simp only [e1, deriv_const]
    have e2 : (fun X φ => st_der (m := 0) (n := 1) (fun V K => st_oK E.w E.Γ γ V K X φ) V (0 : E.Act) (fun _ => 0) (fun _ => k)) = (0 : E.Actp) := funext fun X => funext fun φ => e X φ
    rw [e2, stH_nK_zero]; exact zero_le
  · have hVc := stH_DBc_self hE hV
    have hQ := F1.2 V hVc k hk hkn
    have a := F7 hj γ V hγ hV k hk hkn
    have hv := (F5 0 V 0 (stH_In0 hE hVc) γ hγ).2
    have b := F6 hj γ V ((st_Vok_c _).2 hv) hVc k hk hkn
    rw [stH_nK_congr (K' := (fun X φ => deriv (fun t : ℂ => E.fp γ (V - t • st_Q E.w V k) (0 : E.Act) X φ) 0) + fun X φ => deriv (fun t : ℂ => E.fp γ V (t • E.Lin V k) X φ) 0)
      fun X hX => funext fun φ => stH_8j h1g h2a h2e hE hj c1 (F4 γ) hV hk hkn (fun t ht => (F1.1 0 _ _ (stH_In0 hE (stH_DBc_line hE hV c1 hQ ht.le)) γ hγ).2)
        (fun l K h => F2 l V K h) (F3 hj γ V hγ hV k hk hkn) hX φ]
    refine (stH_nK_add hE.ρ0 a.1 b.1).trans ((add_le_add a.2 b.2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (stH_L_use c3 hL)
end Rg
