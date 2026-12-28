import FixedCoupling.RgLnP5
/-!
Package S4a, the table after Lemma 2 in `laststep.md`: with `|B| ≤ S⁴`, all distances in `B` below `T`, `λ = 1 + log(T/r)`,
`‖∑_{x ∈ B} c_x (P_x - E P_x)‖_q ≤ C ·` (S²r⁻²√λ for ζ⁴; S²Tr⁻² for ζ³; S²√λ for ζ²; S²T for ζ; S²r⁻² for ζD²ζ; S²r⁻¹ for ζDζ and D²ζ; S²√λ for Dζ).
-/
open MeasureTheory ProbabilityTheory Real Finset
local notation "ℝ≥0∞" => ENNReal
namespace Rg

section
variable {n : ℕ} [NeZero n]

/-- The assumptions of the table. -/
structure ln_Set (Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ) (C r T S : ℝ) (B : Finset (norm_Site 4 n)) (c : norm_Site 4 n → ℝ) : Prop where
  psd : Γ.PosSemidef
  hC : 1 ≤ C
  hr : 1/2 ≤ r
  hrT : r ≤ T
  dec : ln_Dec Γ C r 4
  hS : 0 ≤ S
  card : (B.card : ℝ) ≤ S ^ 4
  dist : ∀ x ∈ B, ∀ y ∈ B, (cov_len (y - x) : ℝ) < T
  hc : ∀ x, |c x| ≤ 1
  hc0 : ∀ x ∉ B, c x = 0

variable {Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ} {C r T S : ℝ} {B : Finset (norm_Site 4 n)} {c : norm_Site 4 n → ℝ}

/-- `1 + log(T/r)`. -/
noncomputable def ln_lam (r T : ℝ) : ℝ := 1 + Real.log (T / r)

lemma ln_row (H : ln_Set Γ C r T S B c) {m : ℕ} (l : Fin m → List (Fin 4 × Bool)) (hl : ∀ i, (l i).length ≤ 2) {Y : ℝ} (hY : 0 ≤ Y)
    (hR : ∀ J : Finset (Fin m), J.Nonempty → Even (Jᶜ).card →
      (r ^ (2 * ∑ i ∈ Jᶜ, ((l i).length + 1)))⁻¹ * ln_W r T (2 * ∑ i ∈ J, ((l i).length + 1)) ≤ Y ^ 2) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (ln_poly Γ l c) (ENNReal.ofReal q) (mom_ga Γ) ≤ ENNReal.ofReal (ln_Cp q C m * (S ^ 2 * Y)) := by
  refine (ln_poly_bound H.psd H.hC H.hr H.hrT H.dec l (fun i => by have := hl i; omega) B H.dist c H.hc H.hc0 hR hq).trans ?_
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by unfold ln_Cp; positivity))
  have hS := H.hS
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ ≤ S ^ 4 * Y ^ 2 := mul_le_mul_of_nonneg_right H.card (by positivity)
    _ = _ := by ring

lemma ln_facts (H : ln_Set Γ C r T S B c) : 0 < r ∧ 0 < T ∧ 1 ≤ ln_lam r T := by
  have h1 := H.hr; have h2 := H.hrT
  have h3 : 0 < r := by linarith
  refine ⟨h3, by linarith, ?_⟩
  have := Real.log_nonneg ((one_le_div h3).2 h2)
  unfold ln_lam; linarith

/-- Row `ζ⁴`. -/
theorem ln_z4 (H : ln_Set Γ C r T S B c) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (ln_poly Γ (fun _ : Fin 4 => []) c) (ENNReal.ofReal q) (mom_ga Γ) ≤ ENNReal.ofReal (ln_Cp q C 4 * (S ^ 2 * ((r ^ 2)⁻¹ * √(ln_lam r T)))) := by
  obtain ⟨hr, hT, hl⟩ := ln_facts H
  refine ln_row H _ (by simp) (by positivity) (fun J hJ he => ?_) hq
  have hc := card_add_card_compl J
  have hJ1 := hJ.card_pos
  rw [Fintype.card_fin] at hc
  have h0 : 0 ≤ (r ^ 4)⁻¹ := by positivity
  rw [mul_pow, Real.sq_sqrt (by linarith), show ((r ^ 2)⁻¹) ^ 2 = (r ^ 4)⁻¹ by rw [inv_pow, ← pow_mul]]
  simp only [List.length_nil, zero_add, sum_const, smul_eq_mul, mul_one]
  have : (J.card = 2 ∧ (Jᶜ).card = 2) ∨ (J.card = 4 ∧ (Jᶜ).card = 0) := by obtain ⟨k, hk⟩ := he; omega
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · simp [ln_W, ln_lam]
  · simp only [ln_W]; norm_num; exact le_mul_of_one_le_right (by positivity) hl

/-- Row `ζ³`. -/
theorem ln_z3 (H : ln_Set Γ C r T S B c) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (ln_poly Γ (fun _ : Fin 3 => []) c) (ENNReal.ofReal q) (mom_ga Γ) ≤ ENNReal.ofReal (ln_Cp q C 3 * (S ^ 2 * (T * (r ^ 2)⁻¹))) := by
  obtain ⟨hr, hT, hl⟩ := ln_facts H
  refine ln_row H _ (by simp) (by positivity) (fun J hJ he => ?_) hq
  have hc := card_add_card_compl J
  have hJ1 := hJ.card_pos
  rw [Fintype.card_fin] at hc
  simp only [List.length_nil, zero_add, sum_const, smul_eq_mul, mul_one]
  have : (J.card = 1 ∧ (Jᶜ).card = 2) ∨ (J.card = 3 ∧ (Jᶜ).card = 0) := by obtain ⟨k, hk⟩ := he; omega
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · simp only [ln_W]; norm_num; rw [mul_pow, inv_pow, ← pow_mul, mul_comm]
  · simp only [ln_W]; norm_num
    rw [mul_pow, inv_pow, ← pow_mul]
    have h3 : r ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hr.le H.hrT 2
    calc (r ^ 2)⁻¹ = r ^ 2 * (r ^ (2 * 2))⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

/-- Row `ζ²`. -/
theorem ln_z2 (H : ln_Set Γ C r T S B c) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (ln_poly Γ (fun _ : Fin 2 => []) c) (ENNReal.ofReal q) (mom_ga Γ) ≤ ENNReal.ofReal (ln_Cp q C 2 * (S ^ 2 * √(ln_lam r T))) := by
  obtain ⟨hr, hT, hl⟩ := ln_facts H
  refine ln_row H _ (by simp) (by positivity) (fun J hJ he => ?_) hq
  have hc := card_add_card_compl J
  have hJ1 := hJ.card_pos
  rw [Fintype.card_fin] at hc
  simp only [List.length_nil, zero_add, sum_const, smul_eq_mul, mul_one]
  have : J.card = 2 ∧ (Jᶜ).card = 0 := by obtain ⟨k, hk⟩ := he; omega
  rw [this.1, this.2, Real.sq_sqrt (by linarith)]
  simp [ln_W, ln_lam]

/-- Two fields with `a`, `b` differences, `a + b = 1, 2`: rows `ζDζ` and `ζD²ζ` (also `DζDζ`). -/
theorem ln_zz (H : ln_Set Γ C r T S B c) (a b : List (Fin 4 × Bool)) (h1 : 1 ≤ a.length + b.length) (h2 : a.length + b.length ≤ 2) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (ln_poly Γ ![a, b] c) (ENNReal.ofReal q) (mom_ga Γ) ≤ ENNReal.ofReal (ln_Cp q C 2 * (S ^ 2 * (r ^ (a.length + b.length))⁻¹)) := by
  obtain ⟨hr, hT, hl⟩ := ln_facts H
  refine ln_row H _ (fun i => by fin_cases i <;> simp <;> omega) (by positivity) (fun J hJ he => ?_) hq
  have hc := card_add_card_compl J
  have hJ1 := hJ.card_pos
  rw [Fintype.card_fin] at hc
  have h3 : J.card = 2 ∧ (Jᶜ).card = 0 := by obtain ⟨k, hk⟩ := he; omega
  have h4 : J = univ := (card_eq_iff_eq_univ J).1 (by simpa using h3.1)
  subst h4
  have h5 : 2 * ∑ i : Fin 2, ((![a, b] i).length + 1) = 2 * (a.length + b.length) + 4 := by simp [Fin.sum_univ_two]; ring
  rw [h5, ln_W, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
  simp [pow_mul']

/-- One field: rows `ζ`, `Dζ`, `D²ζ`. -/
theorem ln_z1 (H : ln_Set Γ C r T S B c) (a : List (Fin 4 × Bool)) (ha : a.length ≤ 2) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (ln_poly Γ (fun _ : Fin 1 => a) c) (ENNReal.ofReal q) (mom_ga Γ) ≤
      ENNReal.ofReal (ln_Cp q C 1 * (S ^ 2 * if a.length = 0 then T else if a.length = 1 then √(ln_lam r T) else r⁻¹)) := by
  obtain ⟨hr, hT, hl⟩ := ln_facts H
  refine ln_row H _ (fun i => ha) (by split_ifs <;> positivity) (fun J hJ he => ?_) hq
  have h4 : J = univ := by
    obtain ⟨j, hj⟩ := hJ; ext i; rw [Subsingleton.elim i j]; exact ⟨fun _ => mem_univ _, fun _ => hj⟩
  subst h4
  rw [compl_univ, sum_empty, mul_zero, pow_zero, inv_one, one_mul]
  obtain h | h | h : a.length = 0 ∨ a.length = 1 ∨ a.length = 2 := by omega
  · simp [h, ln_W]
  · simp only [h]; norm_num [ln_W, ln_lam]
    rw [Real.sq_sqrt (by have := hl; unfold ln_lam at this; linarith)]
  · simp only [h]; norm_num [ln_W]
end
end Rg
