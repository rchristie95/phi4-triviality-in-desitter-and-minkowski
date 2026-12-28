import FixedCoupling.RgLsA22
/-!
Package S4b (first half), part 23: the gas theorem, the remainder (**Lemma 8**, abstractly), and the vanishing on sets that are not connected.
-/
open Finset MeasureTheory Filter Topology
open scoped ContDiff Nat
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p p₁ p₂ : Seminorm ℝ E}
variable {α : Type*} [LinearOrder α] [Fintype α] {G : SimpleGraph α} {A v : α → E → Ω → ℂ} {U : Set E}

lemma lsA_x02 (n : ℕ) : lsA_x0 ^ n ≤ 2 * lsA_x0 ^ n := le_mul_of_one_le_left (by unfold lsA_x0; positivity) one_le_two

/-- Coefficients vanish if the function does. -/
lemma lsA_c2_zero {I : Finset (ℕ × ℕ)} {a : ℕ × ℕ → Finset α → E → ℂ} {Y : Finset α} {χ : E} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (h : ∀ t t' : ℂ, ‖t‖ ≤ ρ → ‖t'‖ ≤ σ → ln_Ft G I a Y t t' χ = 0) (i j : ℕ) : ln_c2 G I a Y i j χ = 0 := by
  have h1 : ∀ t', ‖t'‖ ≤ σ → ln_c1 G I a Y i t' χ = 0 := fun t' ht' => by
    have : (fun t => ln_Ft G I a Y t t' χ) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) hρ] with t ht using h t t' (by simpa using ht) ht'
    rw [ln_c1, this.iteratedDeriv_eq i]; simp
  have : (fun t' => ln_c1 G I a Y i t' χ) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) hσ] with t ht using h1 t (by simpa using ht)
  rw [ln_c2, this.iteratedDeriv_eq j]; simp

lemma lsA_dc_Ft {I : Finset (ℕ × ℕ)} {c : ℕ × ℕ → Finset α → E → ℂ} (Y : Finset α) (t t' : ℂ) (χ : E) : ln_Ft G (lsA_dI I) (lsA_dc I c) Y t t' χ = ln_Ft G I c Y t t χ := by
  unfold ln_Ft; simp only [lsA_dc_mt]
lemma lsA_dc_c1 {I : Finset (ℕ × ℕ)} {c : ℕ × ℕ → Finset α → E → ℂ} (Y : Finset α) (i : ℕ) (t' : ℂ) (χ : E) :
    ln_c1 G (lsA_dI I) (lsA_dc I c) Y i t' χ = (i ! : ℂ)⁻¹ * iteratedDeriv i (fun t => ln_Ft G I c Y t t χ) 0 := by
  unfold ln_c1; simp only [lsA_dc_Ft]

variable (H : lsA_Hyp G p₁ μ A v) (hU : IsOpen U) {ρ₂ : ℝ} (r2 : 2 ≤ ρ₂)
  (h2 : ∀ Y, Conn G Y → ∀ χ ∈ U, ∑ x ∈ lsA_I α, ENNReal.ofReal (ρ₂ ^ x.1 * ρ₂ ^ x.2) * norm_T p₂ (lsA_c μ A v x Y) χ ≤ ENNReal.ofReal (lsA_x0 ^ Y.card))
include H hU r2 h2
/-- The polynomial parts vanish on `U` unless `Y` is connected. -/
theorem lsA_gas_conn {Y : Finset α} (hY : ¬ Conn G Y) {χ : E} (hχ : χ ∈ U) : lsA_QT μ A v Y χ = 0 ∧ lsA_QV μ v Y χ = 0 ∧ lsA_QA μ A Y χ = 0 := by
  have r0 : 0 < ρ₂ := by linarith
  have L : ln_Act2 G 80 p₂ U (1/2) 400000 ρ₂ ρ₂ (lsA_I α) (lsA_c μ A v) := lsA_mkAct H.hG H.hdeg hU (fun x Y => (H.cs x Y).contDiffOn) r0 r0
    fun Y hY χ hχ => (h2 Y hY χ hχ).trans (ENNReal.ofReal_le_ofReal (lsA_x02 _))
  have L2 : ln_Act2 G 80 p₂ U (1/2) 400000 ρ₂ 1 (lsA_dI (lsA_I α)) (lsA_dc (lsA_I α) (lsA_c μ A v)) := lsA_mkAct H.hG H.hdeg hU (fun x Y => (ContDiff.sum fun y _ => H.cs y Y).contDiffOn) r0 one_pos
    fun Y hY χ hχ => ((lsA_dc_T p₂ H.cs Y χ).trans (h2 Y hY χ hχ)).trans (ENNReal.ofReal_le_ofReal (lsA_x02 _))
  have hz : ∀ t t' : ℂ, ‖t‖ ≤ ρ₂ → ‖t'‖ ≤ ρ₂ → ln_Ft G (lsA_I α) (lsA_c μ A v) Y t t' χ = 0 := fun t t' ht ht' =>
    ln_F_conn (fun V _ => by rw [ln_app_exp L hχ ht ht' V]; exact Complex.exp_ne_zero _) hY
  have z2 := lsA_c2_zero r0 r0 hz
  refine ⟨sum_eq_zero fun n hn => ?_, ?_, ?_⟩
  · have h := H.cum1 L2 Y hχ (mem_Icc.1 hn).1 (mem_Icc.1 hn).2
    have : (fun t => ln_Ft G (lsA_I α) (lsA_c μ A v) Y t t χ) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) r0] with t ht using hz t t (by simpa using ht) (by simpa using ht)
    rw [this.iteratedDeriv_eq n] at h
    have h' : (0:ℂ) = lsA_mb (lsA_mo μ (fun a χ o => A a χ o + v a χ o) χ) Y n := by rw [← h]; simp
    exact_mod_cast h'.symm
  · have h := (H.cum2 L Y hχ (n := 2) (by norm_num) (by norm_num)).2
    rw [z2] at h; exact_mod_cast h.symm
  · have h := (H.cum2 L Y hχ (n := 2) (by norm_num) (by norm_num)).1
    rw [z2] at h; exact_mod_cast h.symm

/-- The polynomial part as a sum of coefficients. -/
theorem lsA_QT_c1 (Y : Finset α) : ∀ χ ∈ U, ((lsA_QT μ A v Y χ : ℝ) : ℂ) = ∑ i ∈ range 12, ln_c1 G (lsA_dI (lsA_I α)) (lsA_dc (lsA_I α) (lsA_c μ A v)) Y i 0 χ := fun χ hχ => by
  have r0 : 0 < ρ₂ := by linarith
  have L2 : ln_Act2 G 80 p₂ U (1/2) 400000 ρ₂ 1 (lsA_dI (lsA_I α)) (lsA_dc (lsA_I α) (lsA_c μ A v)) := lsA_mkAct H.hG H.hdeg hU (fun x Y => (ContDiff.sum fun y _ => H.cs y Y).contDiffOn) r0 one_pos
    fun Y hY χ hχ => ((lsA_dc_T p₂ H.cs Y χ).trans (h2 Y hY χ hχ)).trans (ENNReal.ofReal_le_ofReal (lsA_x02 _))
  have e : ∀ i, ln_c1 G (lsA_dI (lsA_I α)) (lsA_dc (lsA_I α) (lsA_c μ A v)) Y i 0 χ = (i ! : ℂ)⁻¹ * iteratedDeriv i (fun t => ln_Ft G (lsA_I α) (lsA_c μ A v) Y t t χ) 0 := fun i => lsA_dc_c1 Y i 0 χ
  have z : ln_Ft G (lsA_I α) (lsA_c μ A v) Y 0 0 χ = 0 := by
    refine sum_eq_zero fun V _ => ?_
    rw [ln_L, sum_eq_zero fun b _ => ?_, mul_zero]
    rw [H.Xi0, H.Xi0]; simp
  rw [sum_range_eq_add_Ico _ (by norm_num : 0 < 12), e 0, iteratedDeriv_zero, z, mul_zero, zero_add, lsA_QT]
  push_cast
  refine sum_congr (by ext; simp; omega) fun i hi => ?_
  rw [e]; exact (H.cum1 L2 Y hχ (mem_Icc.1 hi).1 (mem_Icc.1 hi).2).symm


variable {a : Finset α → E → ℂ} (sa : ∀ Y, ContDiff ℝ ∞ (a Y)) {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1 / 2)
  (h3 : ∀ Y, Conn G Y → ∀ χ ∈ U, norm_T p₂ (fun χ => a Y χ - ∫ o, ∏ b ∈ Y, lsA_P (A b χ o) (v b χ o) ∂μ) χ ≤ ENNReal.ofReal (δ * lsA_x0 ^ Y.card))
include sa d0 d1 h3
theorem lsA_gas_E (Y : Finset α) : ContDiffOn ℝ ∞ (lsA_ER G μ A v a Y) U ∧ (∀ χ ∈ U, norm_T p₂ (lsA_ER G μ A v a Y) χ ≤
      ENNReal.ofReal (2 * δ + 2 * ρ₂⁻¹ ^ 12) * ENNReal.ofReal (4 / 400000) ^ Y.card) ∧
    ∀ χ ∈ U, ln_Xi G (fun Z => a Z χ) univ = Complex.exp (∑ Z, ln_F G (fun Z => a Z χ) Z) ∧ (¬ Conn G Y → ln_F G (fun Z => a Z χ) Y = 0) := by
  have r0 : 0 < ρ₂ := by linarith
  have x00 : 0 ≤ lsA_x0 := by unfold lsA_x0; positivity
  have L2 : ln_Act2 G 80 p₂ U (1/2) 400000 ρ₂ 1 (lsA_dI (lsA_I α)) (lsA_dc (lsA_I α) (lsA_c μ A v)) := lsA_mkAct H.hG H.hdeg hU (fun x Y => (ContDiff.sum fun y _ => H.cs y Y).contDiffOn) r0 one_pos
    fun Y hY χ hχ => ((lsA_dc_T p₂ H.cs Y χ).trans (h2 Y hY χ hχ)).trans (ENNReal.ofReal_le_ofReal (lsA_x02 _))
  -- the main part as a sum of coefficients
  set P : Finset α → E → ℂ := fun Y χ => ln_mt (lsA_I α) (lsA_c μ A v) 1 1 Y χ with hP
  have eP : ∀ Y χ, P Y χ = ∫ o, ∏ b ∈ Y, lsA_P (A b χ o) (v b χ o) ∂μ := fun Y χ => by
    have := lsA_c_gen H.hA H.hv H.hp H.hC Y 1 1 χ
    change ln_mt _ _ _ _ _ _ = _
    unfold ln_mt
    simpa only [one_mul] using this
  have sP : ∀ Y, ContDiff ℝ ∞ (P Y) := fun Y => ContDiff.sum fun x _ => contDiff_const.mul (H.cs x Y)
  have bP : ∀ Y, Conn G Y → ∀ χ ∈ U, norm_T p₂ (P Y) χ ≤ ENNReal.ofReal (lsA_x0 ^ Y.card) := fun Y hY χ hχ => by
    refine le_trans ?_ (h2 Y hY χ hχ)
    have e : P Y = fun χ => ∑ x ∈ lsA_I α, lsA_c μ A v x Y χ := by funext χ; simp [hP, ln_mt]
    rw [e]
    refine (lsA_T_sum p₂ _ (fun x _ => H.cs x Y) χ).2.trans (sum_le_sum fun x _ => ?_)
    refine le_mul_of_one_le_left zero_le ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith)))
  set b : ℕ × ℕ → Finset α → E → ℂ := fun x Y χ => if x.1 = 0 then P Y χ else a Y χ - P Y χ with hb
  set I₂ : Finset (ℕ × ℕ) := {(0, 0), (1, 0)} with hI₂
  have L3 : ln_Act2 G 80 p₂ U (1/2) 400000 δ⁻¹ 1 I₂ b := by
    refine lsA_mkAct H.hG H.hdeg hU (fun x Y => ?_) (by positivity) one_pos fun Y hY χ hχ => ?_
    · by_cases hx : x.1 = 0
      · simp only [hb, hx, if_true]; exact (sP Y).contDiffOn
      · simp only [hb, hx, if_false]; exact ((sa Y).sub (sP Y)).contDiffOn
    · rw [sum_pair (by simp)]
      simp only [hb, if_true, one_ne_zero, if_false, pow_zero, mul_one, pow_one, ENNReal.ofReal_one, one_mul]
      have h := h3 Y hY χ hχ
      simp only [← eP] at h
      calc _ ≤ ENNReal.ofReal (lsA_x0 ^ Y.card) + ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (δ * lsA_x0 ^ Y.card) := add_le_add (bP Y hY χ hχ) (mul_le_mul_right h _)
        _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, inv_mul_cancel₀ d0.ne', one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have e1 : ∀ Z χ, ln_Ft G I₂ b Z 1 0 χ = ln_F G (fun Z => a Z χ) Z := fun Z χ => by
    unfold ln_Ft; congr 1; funext Z
    rw [ln_mt, sum_pair (by simp)]; simp [hb]
  have e0 : ∀ Z χ, ln_c1 G I₂ b Z 0 0 χ = ln_Ft G (lsA_dI (lsA_I α)) (lsA_dc (lsA_I α) (lsA_c μ A v)) Z 1 0 χ := fun Z χ => by
    rw [ln_c1, iteratedDeriv_zero]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, ln_Ft, lsA_dc_mt]
    congr 1; funext Z
    rw [ln_mt, sum_pair (by simp)]; simp [hb, hP]
  have z0 : ∀ {s : ℝ}, 0 < s → ‖(0:ℂ)‖ ≤ s := fun h => by simpa using h.le
  have hδi : (1:ℝ) < δ⁻¹ := (one_lt_inv₀ d0).2 (by linarith)
  have A1 := (ln_app_t L3 Y (t' := 0) (z0 one_pos)).2 hδi 1
  have A2 := ln_app_t L2 Y (t' := 0) (z0 one_pos)
  have hQ := lsA_QT_c1 H hU r2 h2 Y
  set F1 : E → ℂ := fun x => ln_Ft G I₂ b Y 1 0 x - ∑ i ∈ range 1, ln_c1 G I₂ b Y i 0 x with hF1
  set F2 : E → ℂ := fun x => ln_Ft G (lsA_dI (lsA_I α)) (lsA_dc (lsA_I α) (lsA_c μ A v)) Y 1 0 x - ∑ i ∈ range 12, ln_c1 G (lsA_dI (lsA_I α)) (lsA_dc (lsA_I α) (lsA_c μ A v)) Y i 0 x with hF2
  have s1 : ContDiffOn ℝ ∞ F1 U := (ln_app_val L3 Y (t := 1) (t' := 0) (by simpa using hδi.le) (z0 one_pos)).1.sub (ContDiffOn.sum fun i _ => ((ln_app_t L3 Y (t' := 0) (z0 one_pos)).1 i).1)
  have s2 : ContDiffOn ℝ ∞ F2 U := (ln_app_val L2 Y (t := 1) (t' := 0) (by simpa using (by linarith : (1:ℝ) ≤ ρ₂)) (z0 one_pos)).1.sub (ContDiffOn.sum fun i _ => (A2.1 i).1)
  have eE : ∀ χ ∈ U, lsA_ER G μ A v a Y χ = (F1 χ + F2 χ).re := fun χ hχ => by
    have : F1 χ + F2 χ = ln_F G (fun Z => a Z χ) Y - (lsA_QT μ A v Y χ : ℝ) := by
      rw [hQ χ hχ, hF1, hF2]; simp only [sum_range_one, e1, e0]; ring
    rw [this, lsA_ER, Complex.sub_re, Complex.ofReal_re]
  obtain ⟨R1, R2⟩ := lsA_T_re p₂ hU (s1.add s2) eE
  refine ⟨R1, fun χ hχ => (R2 χ hχ).trans ?_, fun χ hχ => ⟨?_, fun hY => ?_⟩⟩
  · have q1 := A1 χ hχ
    have q2 := A2.2 (by linarith) 12 χ hχ
    refine (ln_T_add hU p₂ hχ s1 s2).trans ((add_le_add q1 q2).trans ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (div_nonneg (by positivity) (sub_nonneg.2 (inv_le_one_of_one_le₀ hδi.le)))
      (div_nonneg (by positivity) (sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))))]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [inv_inv, pow_one]
    have t1 : δ / (1 - δ) ≤ 2 * δ := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have t2 : ρ₂⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) r2
    have t3 : ρ₂⁻¹ ^ 12 / (1 - ρ₂⁻¹) ≤ 2 * ρ₂⁻¹ ^ 12 := by
      have : 0 ≤ ρ₂⁻¹ ^ 12 := by positivity
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  · have := ln_app_exp L3 hχ (t := 1) (t' := 0) (by simpa using hδi.le) (z0 one_pos) univ
    simp only [e1, powerset_univ] at this
    rw [← this]; congr 1; funext Z
    rw [ln_mt, sum_pair (by simp)]; simp [hb]
  · rw [← e1]
    exact ln_F_conn (fun V _ => by rw [ln_app_exp L3 hχ (t := 1) (t' := 0) (by simpa using hδi.le) (z0 one_pos) V]; exact Complex.exp_ne_zero _) hY
end Rg
