import FixedCoupling.RgStH7
import FixedCoupling.RgStD1c
/-!
# Package 8, file 7b: `SpecT_bdD`, the derivatives of the step
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : st_Env}
theorem stH_nV_sum (i : ℕ) (h : ℝ) {ι : Type*} (s : Finset ι) (V : ι → E.Pot) : st_nV i h (∑ a ∈ s, V a) ≤ ∑ a ∈ s, st_nV i h (V a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; have := stD_nV_smul i h 0 (0 : E.Pot); rw [zero_smul, norm_zero, zero_mul] at this; exact this.le
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (stD_nV_add i h _ _).trans (by linarith)
/-- An affine family of inputs stays in the domain. -/
theorem stH_In_fam (hE : E.Ok) {k : ℕ} {V : E.Pot} {K : E.Act} {dV : Fin k → E.Pot} {dK : Fin k → E.Act} {r b : Fin k → ℝ} {l₀ l : ℝ} (hV : st_DB E.j E.g E.B E.Cp V)
    (hK : st_Adm K) (hl0 : 0 ≤ l₀) (hKn : st_nK E.q 1 E.g K ≤ ENNReal.ofReal l₀) (hd : ∀ i, st_Adm (dK i)) (hb : ∀ i, 0 ≤ b i) (hdn : ∀ i, st_nK E.q 1 E.g (dK i) ≤ ENNReal.ofReal (b i))
    (hr : ∀ i, 0 < r i) (h1 : ∑ i, r i * st_nV E.j (E.H false) (dV i) ≤ E.e * E.g) (h2 : l₀ + ∑ i, r i * b i ≤ l) (h3 : l ≤ E.e * E.g ^ (9 / 4 : ℝ))
    (h0 : E.j = 0 → K = 0 ∧ ∀ i, dK i = 0) {z : Fin k → ℂ} (hz : ∀ i, ‖z i‖ < r i) : E.In l (V + ∑ i, z i • dV i) (K + ∑ i, z i • dK i) := by
  obtain ⟨u, v⟩ := stH_nK_sum hE.ρ0 (a := 1) (g := E.g) univ (K := fun i => z i • dK i) fun i _ => stH_adm_smul _ (hd i)
  have hs : 0 ≤ ∑ i, r i * b i := sum_nonneg fun i _ => mul_nonneg (hr i).le (hb i)
  refine ⟨⟨V, hV, ?_⟩, stH_adm_add hK u, by linarith, h3, ?_, fun h => ?_⟩
  · rw [add_sub_cancel_left]
    refine (stH_nV_sum _ _ _ _).trans (le_trans (sum_le_sum fun i _ => ?_) h1)
    rw [stD_nV_smul]
    exact mul_le_mul_of_nonneg_right (hz i).le (norm_nonneg _)
  · refine (stH_nK_add hE.ρ0 hK u).trans ((add_le_add hKn (v.trans (sum_le_sum fun i _ => (stH_nK_smul hE.ρ0 (z i) (hd i)).trans
      (?_ : _ ≤ ENNReal.ofReal (r i * b i))))).trans ?_)
    · rw [ENNReal.ofReal_mul (hr i).le, ← ofReal_norm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hz i).le) (hdn i)
    · rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hr i).le (hb i), ← ENNReal.ofReal_add hl0 hs]
      exact ENNReal.ofReal_le_ofReal h2
  · obtain ⟨a, a'⟩ := h0 h; simp [a, a']
theorem stH_fam_an {k : ℕ} {V : E.Pot} {K : E.Act} {dV : Fin k → E.Pot} {dK : Fin k → E.Act} (hK : st_Adm K) (hd : ∀ i, st_Adm (dK i)) (O : Set (Fin k → ℂ)) :
    (∀ x S, AnalyticOnNhd ℂ (fun z => (V + ∑ i, z i • dV i : E.Pot) x S) O) ∧
    ∀ m x, Conn E.G x → ∀ φ (f : Fin m → E.Fld), AnalyticOnNhd ℂ (fun z => iteratedFDeriv ℝ m ((K + ∑ i, z i • dK i : E.Act) x) φ f) O := by
  have hz : ∀ i, AnalyticOnNhd ℂ (fun z : Fin k → ℂ => z i) O := fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).analyticOnNhd _
  refine ⟨fun x S => ?_, fun m x hx φ f => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact analyticOnNhd_const.add (Finset.analyticOnNhd_fun_sum _ fun i _ => (hz i).mul analyticOnNhd_const)
  · have e : ∀ z : Fin k → ℂ, iteratedFDeriv ℝ m ((K + ∑ i, z i • dK i : E.Act) x) φ f = iteratedFDeriv ℝ m (K x) φ f + ∑ i, z i * iteratedFDeriv ℝ m (dK i x) φ f := fun z => by
      have e1 : (K + ∑ i, z i • dK i : E.Act) x = K x + ∑ i, z i • dK i x := by simp [Finset.sum_apply]
      have s1 : ∀ i, ContDiff ℝ m (z i • dK i x) := fun i => (contDiff_const.smul ((hd i).smooth x hx)).of_le (by exact_mod_cast le_top)
      have e2 : (∑ i, z i • dK i x) = fun ψ => ∑ i, (z i • dK i x) ψ := by funext ψ; simp
      rw [e1, iteratedFDeriv_add_apply ((hK.smooth x hx).contDiffAt.of_le (by exact_mod_cast le_top)) (by rw [e2]; exact (ContDiff.sum fun i _ => s1 i).contDiffAt), e2,
        iteratedFDeriv_sum fun i _ => s1 i]
      simp only [add_apply, Finset.sum_apply, sum_apply]
      congr 1
      exact sum_congr rfl fun i _ => by
        rw [iteratedFDeriv_const_smul_apply (((hd i).smooth x hx).contDiffAt.of_le (by exact_mod_cast le_top))]; rfl
    simp only [e]
    exact analyticOnNhd_const.add (Finset.analyticOnNhd_fun_sum _ fun i _ => (hz i).mul analyticOnNhd_const)
theorem stH_poly_open {n : ℕ} (r : Fin n → ℝ) : IsOpen {z : Fin n → ℂ | ∀ i, ‖z i‖ < r i} := by
  rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

/-- The step for one environment: families, and the bound. -/
structure stH_Stp (E : st_Env) (C : ℝ) (γ : ℂ) : Prop where
  fam : ∀ (n : ℕ) (O : Set (Fin n → ℂ)) (l : ℝ) (V : (Fin n → ℂ) → E.Pot) (K : (Fin n → ℂ) → E.Act), IsOpen O →
      (∀ z ∈ O, E.In l (V z) (K z)) → (∀ x S, AnalyticOnNhd ℂ (fun z => V z x S) O) →
      (∀ m x, Conn E.G x → ∀ φ (f : Fin m → E.Fld), AnalyticOnNhd ℂ (fun z => iteratedFDeriv ℝ m (K z x) φ f) O) →
      (∀ z ∈ O, st_Adm (st_Kp E.w E.Γ γ (V z) (K z))) ∧
      ∀ X, Conn E.Gp X → ∀ φ, AnalyticOnNhd ℂ (fun z => st_Kp E.w E.Γ γ (V z) (K z) X φ) O
  bd : ∀ (l : ℝ) (V : E.Pot) (K : E.Act), E.In l V K → st_nK E.q 1 E.gp (st_Kp E.w E.Γ γ V K) ≤ ENNReal.ofReal (C * ((1 + E.B) ^ 3 * E.g ^ 3 + l))
/-- Affine families: derivative and Cauchy estimate. -/
theorem stH_Stp.der (hE : E.Ok) {C : ℝ} (hC : 0 ≤ C) {γ : ℂ} (H : stH_Stp E C γ) {k : ℕ} {V : E.Pot} {K : E.Act} {dV : Fin k → E.Pot} {dK : Fin k → E.Act} {r b : Fin k → ℝ}
    {l₀ l : ℝ} (hV : st_DB E.j E.g E.B E.Cp V)
    (hK : st_Adm K) (hl0 : 0 ≤ l₀) (hKn : st_nK E.q 1 E.g K ≤ ENNReal.ofReal l₀) (hd : ∀ i, st_Adm (dK i)) (hb : ∀ i, 0 ≤ b i) (hdn : ∀ i, st_nK E.q 1 E.g (dK i) ≤ ENNReal.ofReal (b i))
    (hr : ∀ i, 0 < r i) (h1 : ∑ i, r i * st_nV E.j (E.H false) (dV i) ≤ E.e * E.g) (h2 : l₀ + ∑ i, r i * b i ≤ l) (h3 : l ≤ E.e * E.g ^ (9 / 4 : ℝ))
    (h0 : E.j = 0 → K = 0 ∧ ∀ i, dK i = 0) :
    (∀ X, Conn E.Gp X → ∀ φ, AnalyticOnNhd ℂ (fun z : Fin k → ℂ => st_Kp E.w E.Γ γ (V + ∑ i, z i • dV i) (K + ∑ i, z i • dK i) X φ) {z | ∀ i, ‖z i‖ < r i}) ∧
    st_Adm (fun X φ => iteratedFDeriv ℂ k (fun z : Fin k → ℂ => st_Kp E.w E.Γ γ (V + ∑ i, z i • dV i) (K + ∑ i, z i • dK i) X φ) 0 fun i => Pi.single i 1) ∧
    st_nK E.q 1 E.gp (fun X φ => iteratedFDeriv ℂ k (fun z : Fin k → ℂ => st_Kp E.w E.Γ γ (V + ∑ i, z i • dV i) (K + ∑ i, z i • dK i) X φ) 0 fun i => Pi.single i 1) ≤
      ENNReal.ofReal (2 * (C * ((1 + E.B) ^ 3 * E.g ^ 3 + l)) * ∏ i, (r i)⁻¹) := by
  have hI := fun (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖ < r i) => stH_In_fam (E := E) hE hV hK hl0 hKn hd hb hdn hr h1 h2 h3 h0 hz
  obtain ⟨a1, a2⟩ := stH_fam_an (E := E) (V := V) (dV := dV) hK hd {z | ∀ i, ‖z i‖ < r i}
  obtain ⟨u, v⟩ := H.fam k _ l _ _ (stH_poly_open r) (fun z hz => hI z hz) a1 a2
  have hl : 0 ≤ l := le_trans (add_nonneg hl0 (sum_nonneg fun i _ => mul_nonneg (hr i).le (hb i))) h2
  have hB := hE.B1
  have hg := hE.g0
  exact ⟨v, st_8m E hE k r (fun z => st_Kp E.w E.Γ γ (V + ∑ i, z i • dV i) (K + ∑ i, z i • dK i)) (C * ((1 + E.B) ^ 3 * E.g ^ 3 + l)) (by positivity) hr
    (fun z hz => ⟨u z hz, H.bd l _ _ (hI z hz)⟩) v⟩

theorem stH_nK_a (hE : E.Ok) {M : ℝ} {K : E.Actp} (h : st_nK E.q (1 + 1 / 10000) E.gp K ≤ ENNReal.ofReal M) : st_nK E.q 1 E.gp K ≤ ENNReal.ofReal M :=
  (stH_nK_anti hE.ρ0 hE.ρ1.le (by norm_num) K).trans h
/-- Both parts, for the data of the step. -/
theorem stH_Stp_data (h1a : Spec1a) (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (h4a : Spec4a) (h4b : Spec4b) (h6e : Spec6e) (h6g : Spec6g) (h7a : Spec7a) (h7b : Spec7b)
    (h7j : Spec7j) (h7p : Spec7p) : st_lvl2 (st_all fun E C γ _ _ _ _ => stH_Stp E C γ) := by
  refine st_lvl2_imp ?_ (st_lvl2_and (st_lvl12_chain h4a (st_lvlR2 h7j)) (st_lvl12 (st_lvl01 (st_lvl3_free (st_lvl13_chain h4a (stH_kp_fam h1a h1g h2a h2e h4b h6e h6g h7a h7b h7p))))))
  rintro E hE C hC ⟨⟨D, d1, d2, C₁, c1, F1, F2⟩, _, _, _, C₂, c2, F3, F4⟩ γ Vb Kb V K H
  have hB := hE.B1
  have hg := hE.g0
  refine ⟨fun n O l V K hO hI hV hK => F4 n O l γ V K hO (F3 γ Vb Kb H.bg) (fun z hz => (st_In_c _).2 (hI z hz)) hV hK, fun l V K hI => ?_⟩
  refine (stH_nK_a hE (F2 l γ V K (F1 γ Vb Kb H.bg) ((st_In_c _).2 hI))).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right d2 ?_))
  have := hI.l0; positivity

/-! ### Numbers -/
noncomputable def stH_dl (e r B : ℝ) : ℝ := if 0 < e then (e / (2 * (1 + |r|) * (1 + |B|) ^ 3)) ^ (4 / 3 : ℝ) else 1
theorem stH_dl_pos (e r B : ℝ) : 0 < stH_dl e r B := by unfold stH_dl; split_ifs <;> positivity
theorem stH_dl_use (hE : E.Ok) (h : E.g ≤ stH_dl E.e E.r E.B) : (1 + E.B) ^ 3 * E.g ^ 3 ≤ E.g ^ (9 / 4 : ℝ) ∧
    E.r * (1 + E.B) ^ 3 * E.g ^ 3 ≤ E.e / 2 * E.g ^ (9 / 4 : ℝ) := by
  have hB := hE.B1; have hg := hE.g0; have he := hE.e0; have he1 := hE.e1; have hr := hE.r0
  rw [stH_dl, ite_eq_left he, abs_of_pos hr, abs_of_pos (by linarith : 0 < E.B)] at h
  have h1 : E.g ^ (3 / 4 : ℝ) ≤ E.e / (2 * (1 + E.r) * (1 + E.B) ^ 3) := by
    refine (Real.rpow_le_rpow hg.le h (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity)]; norm_num
  have h2 : E.g ^ 3 = E.g ^ (3 / 4 : ℝ) * E.g ^ (9 / 4 : ℝ) := by rw [← Real.rpow_add hg, ← Real.rpow_natCast]; norm_num
  have h3 : (1 + E.r) * (1 + E.B) ^ 3 * E.g ^ 3 ≤ E.e / 2 * E.g ^ (9 / 4 : ℝ) := by
    calc _ ≤ (1 + E.r) * (1 + E.B) ^ 3 * (E.e / (2 * (1 + E.r) * (1 + E.B) ^ 3) * E.g ^ (9 / 4 : ℝ)) := by rw [h2]; gcongr
      _ = _ := by field_simp
  have p1 : 0 ≤ (1 + E.B) ^ 3 * E.g ^ 3 := by positivity
  have p2 : 0 ≤ E.r * ((1 + E.B) ^ 3 * E.g ^ 3) := by positivity
  have p3 : 0 ≤ E.g ^ (9 / 4 : ℝ) := by positivity
  constructor <;> nlinarith
noncomputable def stH_fC (e C : ℝ) : ℝ := 4 * C * (1 + |e|⁻¹)
theorem stH_num0 {C e r B g : ℝ} (hC : 1 ≤ C) (he : 0 < e) (hr : 0 < r) (hB : 1 ≤ B) (hg : 0 < g) (m : ℕ) :
    2 * (C * ((1 + B) ^ 3 * g ^ 3 + r * (1 + B) ^ 3 * g ^ 3)) * ((e * g / (2 * (m + 1)))⁻¹) ^ m ≤ st_Mc (stH_fC e C * (1 + r)) m 0 * (1 + B) ^ 3 * g ^ (3 - m : ℝ) := by
  have h1 : g ^ (3 - m : ℝ) = g ^ 3 * (g⁻¹) ^ m := by
    rw [Real.rpow_sub hg, Real.rpow_natCast, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, inv_pow]; rfl
  have i : 0 < e⁻¹ := inv_pos.2 he
  have h2 : 2 / e ≤ stH_fC e C * (1 + r) := by
    rw [stH_fC, abs_of_pos he, div_eq_mul_inv]
    calc 2 * e⁻¹ ≤ 4 * 1 * (1 + e⁻¹) * (1 + 0) := by linarith
      _ ≤ _ := by gcongr
  have h3 : 2 * C ≤ stH_fC e C := by
    rw [stH_fC, abs_of_pos he]; nlinarith [mul_pos (by linarith : 0 < C) i]
  rw [h1, st_Mc]
  have e1 : (e * g / (2 * (m + 1)))⁻¹ = 2 / e * (m + 1) * g⁻¹ := by field_simp
  rw [e1, mul_pow, add_zero]
  have X0 : 0 ≤ stH_fC e C * (1 + r) := le_trans (by positivity) h2
  calc _ = 2 * C * (1 + r) * (2 / e * (m + 1)) ^ m * (1 + B) ^ 3 * (g ^ 3 * g⁻¹ ^ m) := by ring
    _ ≤ stH_fC e C * (1 + r) * (stH_fC e C * (1 + r) * (m + 1)) ^ m * (1 + B) ^ 3 * (g ^ 3 * g⁻¹ ^ m) := by gcongr
    _ = _ := by push_cast; ring
theorem stH_num1 {C e r B g : ℝ} (hC : 1 ≤ C) (he : 0 < e) (he1 : e ≤ 1) (hr : 0 < r) (hg : 0 < g) (h : (1 + B) ^ 3 * g ^ 3 ≤ g ^ (9 / 4 : ℝ)) (m n : ℕ) :
    2 * (C * ((1 + B) ^ 3 * g ^ 3 + e * g ^ (9 / 4 : ℝ))) * (((e * g / (2 * (m + 1)))⁻¹) ^ m * ((e * g ^ (9 / 4 : ℝ) / (2 * (n + 1)))⁻¹) ^ n) ≤
      st_Mc (stH_fC e C * (1 + r)) m n * g ^ (-m - 9 / 4 * (n - 1) : ℝ) := by
  have i : 0 < e⁻¹ := inv_pos.2 he
  set G := g ^ (9 / 4 : ℝ) with hG
  have G0 : 0 < G := by positivity
  have h1 : g ^ (-m - 9 / 4 * (n - 1) : ℝ) = G * ((g⁻¹) ^ m * (G⁻¹) ^ n) := by
    rw [show (-m - 9 / 4 * (n - 1) : ℝ) = 9 / 4 + (-(m:ℝ) + -(9 / 4 * n)) by ring, Real.rpow_add hg, Real.rpow_add hg, Real.rpow_neg hg.le, Real.rpow_neg hg.le, Real.rpow_mul hg.le,
      Real.rpow_natCast, Real.rpow_natCast, inv_pow, inv_pow]
  have h2 : 2 / e ≤ stH_fC e C * (1 + r) := by
    rw [stH_fC, abs_of_pos he, div_eq_mul_inv]
    calc 2 * e⁻¹ ≤ 4 * 1 * (1 + e⁻¹) * (1 + 0) := by linarith
      _ ≤ _ := by gcongr
  have h3 : 4 * C ≤ stH_fC e C * (1 + r) := by
    rw [stH_fC, abs_of_pos he]
    calc 4 * C = 4 * C * (1 + 0) * (1 + 0) := by ring
      _ ≤ _ := by gcongr
  have e1 : (e * g / (2 * (m + 1)))⁻¹ = 2 / e * (m + 1) * g⁻¹ := by field_simp
  have e2 : (e * G / (2 * (n + 1)))⁻¹ = 2 / e * (n + 1) * G⁻¹ := by field_simp
  have h4 : (1 + B) ^ 3 * g ^ 3 + e * G ≤ 2 * G := by nlinarith
  rw [h1, st_Mc, e1, e2, mul_pow _ g⁻¹, mul_pow _ G⁻¹, pow_add]
  have mm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have nn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have X0 : 0 ≤ stH_fC e C * (1 + r) := le_trans (by positivity) h2
  calc _ ≤ 2 * (C * (2 * G)) * ((2 / e * (m + 1)) ^ m * g⁻¹ ^ m * ((2 / e * (n + 1)) ^ n * G⁻¹ ^ n)) := by gcongr
    _ = 4 * C * ((2 / e * (m + 1)) ^ m * (2 / e * (n + 1)) ^ n) * (G * (g⁻¹ ^ m * G⁻¹ ^ n)) := by ring
    _ ≤ stH_fC e C * (1 + r) * ((stH_fC e C * (1 + r) * (m + n + 1)) ^ m * (stH_fC e C * (1 + r) * (m + n + 1)) ^ n) * (G * (g⁻¹ ^ m * G⁻¹ ^ n)) := by
      gcongr
      · linarith
      · linarith
/-- **Derivatives of the step.** -/
theorem st_T_bdD (h1a : Spec1a) (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (h4a : Spec4a) (h4b : Spec4b) (h6e : Spec6e) (h6g : Spec6g) (h7a : Spec7a) (h7b : Spec7b)
    (h7j : Spec7j) (h7p : Spec7p) : SpecT_bdD := by
  refine stH_lvl2_e stH_fC (fun e C hC => ?_) (fun _ => stH_dl) (fun _ => stH_dl_pos) ?_ (stH_Stp_data h1a h1g h2a h2e h4a h4b h6e h6g h7a h7b h7j h7p)
  · have : 0 ≤ |e|⁻¹ := by positivity
    unfold stH_fC; nlinarith
  intro E hE C hC hg F γ Vb Kb V K H m n dV dK hdV hdK hdn
  obtain ⟨n1, n2⟩ := stH_dl_use hE hg
  have S := F γ Vb Kb V K H
  have hB := hE.B1; have hg0 := hE.g0; have he := hE.e0; have he1 := hE.e1; have hr := hE.r0
  set G := E.g ^ (9 / 4 : ℝ) with hG
  have G0 : 0 < G := by positivity
  let ι := finSumFinEquiv (m := m) (n := n)
  let dV' : Fin (m + n) → E.Pot := fun i => Sum.elim dV (fun _ => 0) (ι.symm i)
  let dK' : Fin (m + n) → E.Act := fun i => Sum.elim (fun _ => 0) (fun a => st_K0 (dK a)) (ι.symm i)
  let r' : Fin (m + n) → ℝ := fun i => Sum.elim (fun _ : Fin m => E.e * E.g / (2 * (m + 1))) (fun _ : Fin n => E.e * G / (2 * (n + 1))) (ι.symm i)
  let b' : Fin (m + n) → ℝ := fun i => Sum.elim (fun _ : Fin m => (0:ℝ)) (fun _ : Fin n => 1) (ι.symm i)
  have sm : ∀ {M : Type} [AddCommMonoid M] (f : Fin m ⊕ Fin n → M), ∑ i, f (ι.symm i) = ∑ a, f (.inl a) + ∑ a, f (.inr a) := fun f => by
    rw [Equiv.sum_comp ι.symm f, Fintype.sum_sum_type]
  have nz : ∀ (q : st_Prm) (a g : ℝ), st_nK q a g (0 : E.Act) = 0 := fun q a g => by
    have h0 : ∀ (p : Seminorm ℝ E.Fld) φ, norm_T p (0 : E.Fn) φ = 0 := fun p φ => (norm_T_const p (0 : ℂ) φ).trans (by simp)
    simp [st_nK, st_nl, st_nh, h0]
  let l : ℝ := if n = 0 then E.r * (1 + E.B) ^ 3 * E.g ^ 3 else E.e * G
  have q1 : (m:ℝ) * (E.e * E.g / (2 * (m + 1)) * 1) ≤ E.e * E.g := by
    have : (m:ℝ) / (2 * (m + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    calc _ = (m:ℝ) / (2 * (m + 1)) * (E.e * E.g) := by ring
      _ ≤ 1 * (E.e * E.g) := by gcongr
      _ = _ := one_mul _
  have q2 : (n:ℝ) * (E.e * G / (2 * (n + 1))) ≤ E.e / 2 * G := by
    have : (n:ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc _ = (n:ℝ) / (n + 1) * (E.e / 2 * G) := by field_simp
      _ ≤ 1 * (E.e / 2 * G) := by gcongr
      _ = _ := one_mul _
  have key := S.der hE (by linarith) (V := V) (K := st_K0 K) (dV := dV') (dK := dK') (r := r') (b := b') (l₀ := E.r * (1 + E.B) ^ 3 * E.g ^ 3) (l := l) H.V (st_K0_adm H.adm)
    (by positivity) ((st_nK_K0 _ _ _ _).trans H.bd)
    (fun i => by cases h : ι.symm i <;> simp only [dK', h, Sum.elim_inl, Sum.elim_inr]; exacts [stH_adm_zero, st_K0_adm (hdK _)])
    (fun i => by cases h : ι.symm i <;> simp [b', h])
    (fun i => by cases h : ι.symm i <;> simp only [dK', b', h, Sum.elim_inl, Sum.elim_inr]
                 · rw [nz]; exact zero_le
                 · rw [ENNReal.ofReal_one]; exact (st_nK_K0 _ _ _ _).trans (hdn _))
    (fun i => by cases h : ι.symm i <;> simp only [r', h, Sum.elim_inl, Sum.elim_inr] <;> positivity)
    (by
      have z0 : st_nV E.j (E.H false) (0 : E.Pot) = 0 := by have := stD_nV_smul E.j (E.H false) 0 (0 : E.Pot); rwa [zero_smul, norm_zero, zero_mul] at this
      rw [sm fun a => Sum.elim (fun _ : Fin m => E.e * E.g / (2 * (m + 1))) (fun _ : Fin n => E.e * G / (2 * (n + 1))) a * st_nV E.j (E.H false) (Sum.elim dV (fun _ => 0) a)]
      simp only [Sum.elim_inl, Sum.elim_inr, z0, mul_zero, sum_const_zero, add_zero]
      refine (sum_le_card_nsmul _ _ (E.e * E.g / (2 * (m + 1)) * 1) fun i _ => ?_).trans (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; exact q1)
      exact mul_le_mul_of_nonneg_left (hdV i) (by positivity))
    (by
      rw [sm fun a => Sum.elim (fun _ : Fin m => E.e * E.g / (2 * (m + 1))) (fun _ : Fin n => E.e * G / (2 * (n + 1))) a * Sum.elim (fun _ : Fin m => (0:ℝ)) (fun _ : Fin n => 1) a]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, zero_add, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, l]
      split_ifs with h
      · simp [h]
      · linarith)
    (by simp only [l]; split_ifs
        · refine n2.trans ?_; gcongr; linarith
        · exact le_rfl)
    (fun h => ⟨by simp [st_K0, h], fun i => by cases h' : ι.symm i <;> simp [dK', h', st_K0, h]⟩)
  obtain ⟨k1, k2, k3⟩ := key
  -- the line in the new index
  have eL : ∀ X φ, (fun z : Fin (m + n) → ℂ => st_line (fun V K => st_oK E.w E.Γ γ V K X φ) V K dV dK fun i => z (ι i)) =
      fun z => st_Kp E.w E.Γ γ (V + ∑ i, z i • dV' i) (st_K0 K + ∑ i, z i • dK' i) X φ := fun X φ => funext fun z => by
    have e1 : ∑ i, z i • dV' i = ∑ a, z (ι (.inl a)) • dV a := by
      have := sm fun a => z (ι a) • Sum.elim dV (fun _ => (0 : E.Pot)) a
      simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, smul_zero, sum_const_zero, add_zero] at this
      exact this
    have e2 : ∑ i, z i • dK' i = ∑ a, z (ι (.inr a)) • st_K0 (dK a) := by
      have := sm fun a => z (ι a) • Sum.elim (fun _ => (0 : E.Act)) (fun a => st_K0 (dK a)) a
      simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, smul_zero, sum_const_zero, zero_add] at this
      exact this
    have e3 : st_K0 K + ∑ i, z i • dK' i = st_K0 (K + ∑ a, z (ι (.inr a)) • dK a) := by
      rw [e2]; unfold st_K0; split_ifs <;> simp
    rw [e3, e1]; rfl
  have eD : (fun X φ => st_der (fun V K => st_oK E.w E.Γ γ V K X φ) V K dV dK) = fun X φ => iteratedFDeriv ℂ (m + n) (fun z : Fin (m + n) → ℂ =>
      st_Kp E.w E.Γ γ (V + ∑ i, z i • dV' i) (st_K0 K + ∑ i, z i • dK' i) X φ) 0 fun i => Pi.single i 1 := by
    funext X φ
    rw [st_der, stH_iter_re ι.symm, ← eL]; rfl
  refine ⟨fun X hX φ => ?_, eD ▸ k2, eD ▸ k3.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have h1 := k1 X hX φ 0 (by intro i; rw [Pi.zero_apply, norm_zero]; cases h : ι.symm i <;> simp only [r', h, Sum.elim_inl, Sum.elim_inr] <;> positivity)
    rw [← eL] at h1
    let T : (Fin m ⊕ Fin n → ℂ) →L[ℂ] (Fin (m + n) → ℂ) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (ι.symm i)
    have h2 : AnalyticAt ℂ T 0 := T.analyticAt 0
    have h3 := AnalyticAt.comp (g := fun z : Fin (m + n) → ℂ => st_line (fun V K => st_oK E.w E.Γ γ V K X φ) V K dV dK fun i => z (ι i)) (f := T) (x := 0) (by rw [map_zero]; exact h1) h2
    refine h3.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Function.comp]
    exact congrArg _ (funext fun i => by simp [T])
  · have pr : ∏ i, (r' i)⁻¹ = ((E.e * E.g / (2 * (m + 1)))⁻¹) ^ m * ((E.e * G / (2 * (n + 1)))⁻¹) ^ n := by
      have := Equiv.prod_comp ι.symm fun a => (Sum.elim (fun _ : Fin m => E.e * E.g / (2 * (m + 1))) (fun _ : Fin n => E.e * G / (2 * (n + 1))) a)⁻¹
      refine this.trans ?_
      rw [Fintype.prod_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, Fintype.card_fin]
    rw [pr]
    simp only [l]
    split_ifs with h
    · subst h; rw [pow_zero, mul_one]
      exact stH_num0 hC he hr hB hg0 m
    · exact stH_num1 hC he he1 hr hg0 n1 m n
end Rg
