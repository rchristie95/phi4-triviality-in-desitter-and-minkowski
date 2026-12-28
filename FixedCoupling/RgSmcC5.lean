import FixedCoupling.RgSmcC4
import FixedCoupling.RgSmbB16
/-!
# Prop. A, part C5: the pairings for up to 69 letters, with the cut-off; linear forms and cubes of linear forms against `X^{2m+1}`
-/
open MeasureTheory Filter Topology Finset
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- The constant of the pairings. -/
noncomputable def smc_c9 (D : ℕ) : ℝ := 1 + ∑ n ∈ range 70, (((n + D - 1)‼ : ℝ) + √((n + D + (n + D) - 1)‼ : ℝ))
lemma smc_c9_1 (D : ℕ) : 1 ≤ smc_c9 D := le_add_of_nonneg_right (sum_nonneg fun n _ => by positivity)
lemma smc_c9_le {n : ℕ} (hn : n < 70) (D : ℕ) : ((n + D - 1)‼ : ℝ) ≤ smc_c9 D ∧ √((n + D + (n + D) - 1)‼ : ℝ) ≤ smc_c9 D := by
  have h := single_le_sum (f := fun n => ((n + D - 1)‼ : ℝ) + √((n + D + (n + D) - 1)‼ : ℝ)) (fun n _ => by positivity) (mem_range.2 hn)
  have h1 : (0 : ℝ) ≤ ((n + D - 1)‼ : ℝ) := by positivity
  have h2 := Real.sqrt_nonneg ((n + D + (n + D) - 1)‼ : ℝ)
  unfold smc_c9; constructor <;> linarith

/-- The second moment of a product of letters, on a small set. -/
lemma smc_new_sm (B : sm_Base F) (A : smb_At F a t k) (hD : (F.DD a).PosSemidef) (H : smb_New F a t) {n D : ℕ} (hn : n < 70) {h : Fin n → F.Site a → ℝ} {hX : F.Site a → ℝ} (h1 : ∀ i, F.GGk a t (h i) (h i) ≤ 1)
    (hX1 : F.GGk a t hX hX ≤ 1) {T : Set (F.Fld a)} (hT : MeasurableSet T) :
    Integrable (fun χ => |(∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * T.indicator 1 χ|) (F.law a t) ∧
    ∫ χ, |(∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * T.indicator 1 χ| ∂F.law a t ≤ smc_c9 D * √((F.law a t).real T) := by
  have := A.pr
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have pf : smb_pg (F := F) (a := a) fun χ => (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D := (smb_pg.prod _ fun i _ => smb_pg.lin _).mul ((smb_pg.lin _).pow D)
  have mI : AEStronglyMeasurable (T.indicator (1 : F.Fld a → ℝ)) (F.law a t) := (measurable_one.indicator hT).aestronglyMeasurable
  have e2 : ∀ χ, T.indicator (1 : F.Fld a → ℝ) χ ^ 2 = T.indicator 1 χ := fun χ => by rcases smb_01 T χ with c | c <;> rw [c] <;> norm_num
  have cs := smb_cs pf.1.aestronglyMeasurable mI ((pf.pow 2).int A) (by simp only [e2]; exact (integrable_const (1 : ℝ)).indicator hT)
  simp only [e2] at cs
  rw [integral_indicator_one hT] at cs
  refine ⟨?_, cs.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
  · refine ((pf.int A).mono (pf.1.aestronglyMeasurable.mul mI) (ae_of_all _ fun χ => ?_)).abs
    change ‖(∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * T.indicator (1 : F.Fld a → ℝ) χ‖ ≤ _
    rw [norm_mul]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rcases smb_01 T χ with c | c <;> rw [c] <;> norm_num
  · refine le_trans (Real.sqrt_le_sqrt ?_) (smc_c9_le hn D).2
    set f : Fin (n + D) → F.Site a → ℝ := Fin.append h fun _ => hX with hf
    have e : ∀ χ : F.Fld a, (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D = ∏ i, ∑ x, f i x * χ x := fun χ => by
      rw [Fin.prod_univ_add]; simp only [hf, Fin.append_left, Fin.append_right, prod_const, card_univ, Fintype.card_fin]
    simp only [e]
    exact smb_new_even B r0 hD H fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [hf, Fin.append_left]; exact h1 i
      · rw [hf, Fin.append_right]; exact hX1

/-- **The pairing lemma, with the cut-off.** -/
theorem smc_pr (B : sm_Base F) (A : smb_At F a t k) (hD : (F.DD a).PosSemidef) (H : smb_New F a t) {n D : ℕ} (hn : n < 70) (on : Odd n) (oD : Odd D) {h : Fin n → F.Site a → ℝ} {hX : F.Site a → ℝ} (h1 : ∀ i, F.GGk a t (h i) (h i) ≤ 1)
    (hX1 : F.GGk a t hX hX ≤ 1) {κ : ℝ} (κ0 : 0 ≤ κ) (hκ : ∀ i, F.GGk a t (h i) hX ≤ κ) {T : Set (F.Fld a)} (hT : MeasurableSet T) {Θ : F.Fld a → ℝ} (cΘ : Continuous Θ) (Θ0 : ∀ χ, 0 ≤ Θ χ) (Θ1 : ∀ χ, Θ χ ≤ 1) (ΘT : ∀ χ ∉ T, Θ χ = 1) :
    |∫ χ, (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * Θ χ ∂F.law a t| ≤ smc_c9 D * (κ + √((F.law a t).real T)) := by
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have pf : smb_pg (F := F) (a := a) fun χ => (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D := (smb_pg.prod _ fun i _ => smb_pg.lin _).mul ((smb_pg.lin _).pow D)
  have i1 := pf.int A
  have i2 : Integrable (fun χ => (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * Θ χ) (F.law a t) := by
    refine i1.mono (pf.1.mul cΘ).aestronglyMeasurable (ae_of_all _ fun χ => ?_)
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs, abs_of_nonneg (Θ0 χ)]; exact Θ1 χ)
  obtain ⟨i3, b3⟩ := smc_new_sm (D := D) B A hD H hn h1 hX1 hT
  have b1 := smb_new_odd B r0 hD H on oD h1 hX1 κ0 hκ
  have b2 : |∫ χ, (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D ∂F.law a t - ∫ χ, (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * Θ χ ∂F.law a t| ≤ smc_c9 D * √((F.law a t).real T) := by
    rw [← integral_sub i1 i2]
    refine (smb_absint i3 fun χ => ?_).trans b3
    by_cases hχ : χ ∈ T
    · have : T.indicator (1 : F.Fld a → ℝ) χ = 1 := Set.indicator_of_mem hχ 1
      rw [this, mul_one, ← mul_one_sub, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith [Θ1 χ], by linarith [Θ0 χ]⟩)
    · rw [ΘT χ hχ, mul_one, sub_self, abs_zero]; exact abs_nonneg _
  have b4 := mul_le_mul_of_nonneg_right (smc_c9_le hn D).1 κ0
  have := (abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).trans_le b2)
  linarith

/-- The basic facts on the moments, at one `(a, t)`: `β² ≥ K(X, X)`. -/
structure smc_Mm (F : sm_Fam) (a t : ℝ) (k : ℕ) (β : ℝ) : Prop where
  B : sm_Base F
  A : smb_At F a t k
  hD : (F.DD a).PosSemidef
  N : smb_New F a t
  β1 : 1 ≤ β
  hX : F.GGk a t (smb_hX F a) (smb_hX F a) ≤ β ^ 2
/-- `X`. -/
noncomputable def smc_X (F : sm_Fam) (a : ℝ) (χ : F.Fld a) : ℝ := ∑ x, smb_hX F a x * χ x

section
variable {β : ℝ} (W : smc_Mm F a t k β)
include W
lemma smc_Mm.r0 : 0 ≤ F.ra a := by linarith [W.A.O.r1]
lemma smc_Mm.X1 : F.GGk a t (fun x => β⁻¹ * smb_hX F a x) (fun x => β⁻¹ * smb_hX F a x) ≤ 1 := by
  have b0 : 0 < β := by linarith [W.β1]
  rw [smb_GGk_smul, smb_GGk_symm W.hD, smb_GGk_smul, abs_of_pos (by positivity)]
  calc _ ≤ β⁻¹ * (β⁻¹ * β ^ 2) := by gcongr; exact W.hX
    _ = 1 := by field_simp
lemma smc_nz {α : ℝ} (α0 : 0 < α) {e : F.Site a → ℝ} (h : F.GGk a t e e ≤ α ^ 2) : F.GGk a t (fun x => α⁻¹ * e x) (fun x => α⁻¹ * e x) ≤ 1 := by
  rw [smb_GGk_smul, smb_GGk_symm W.hD, smb_GGk_smul, abs_of_pos (by positivity)]
  calc _ ≤ α⁻¹ * (α⁻¹ * α ^ 2) := by gcongr
    _ = 1 := by field_simp
lemma smc_nx {α : ℝ} (α0 : 0 < α) (e : F.Site a → ℝ) : F.GGk a t (fun x => α⁻¹ * e x) (fun x => β⁻¹ * smb_hX F a x) = (α * β)⁻¹ * F.GGk a t e (smb_hX F a) := by
  have b0 : 0 < β := by linarith [W.β1]
  rw [smb_GGk_smul, smb_GGk_symm W.hD, smb_GGk_smul, abs_of_pos (by positivity), abs_of_pos (by positivity), smb_GGk_symm W.hD, mul_inv]; ring

/-- **The pairing of `n` letters of size `α` against `X^D Θ`.** -/
theorem smc_letters {n D : ℕ} (hn : n < 70) (on : Odd n) (oD : Odd D) {e : Fin n → F.Site a → ℝ} {α κ : ℝ} (α0 : 0 < α) (h1 : ∀ i, F.GGk a t (e i) (e i) ≤ α ^ 2) (κ0 : 0 ≤ κ) (hκ : ∀ i, F.GGk a t (e i) (smb_hX F a) ≤ κ)
    {T : Set (F.Fld a)} (hT : MeasurableSet T) {Θ : F.Fld a → ℝ} (cΘ : Continuous Θ) (Θ0 : ∀ χ, 0 ≤ Θ χ) (Θ1 : ∀ χ, Θ χ ≤ 1) (ΘT : ∀ χ ∉ T, Θ χ = 1) :
    |∫ χ, (∏ i, ∑ x, e i x * χ x) * (smc_X F a χ ^ D * Θ χ) ∂F.law a t| ≤ α ^ n * β ^ D * (smc_c9 D * ((α * β)⁻¹ * κ + √((F.law a t).real T))) := by
  have b0 : 0 < β := by linarith [W.β1]
  have h := smc_pr W.B W.A W.hD W.N hn on oD (h := fun i x => α⁻¹ * e i x) (hX := fun x => β⁻¹ * smb_hX F a x) (fun i => smc_nz W α0 (h1 i)) W.X1 (κ := (α * β)⁻¹ * κ) (by positivity)
    (fun i => by rw [smc_nx W α0]; gcongr; exact hκ i) hT cΘ Θ0 Θ1 ΘT
  have q : ∀ (c : ℝ) (e : F.Site a → ℝ) (χ : F.Fld a), ∑ x, c * e x * χ x = c * ∑ x, e x * χ x := fun c e χ => by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  have e1 : ∀ χ : F.Fld a, (∏ i, ∑ x, e i x * χ x) * (smc_X F a χ ^ D * Θ χ) = α ^ n * β ^ D * ((∏ i, ∑ x, α⁻¹ * e i x * χ x) * (∑ x, β⁻¹ * smb_hX F a x * χ x) ^ D * Θ χ) := fun χ => by
    simp only [q, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_pow, inv_pow, smc_X]
    field_simp
  simp only [e1]
  rw [integral_const_mul, abs_mul, abs_of_pos (by positivity)]
  gcongr

/-- The same without cut-off. -/
theorem smc_letters0 {n m : ℕ} (hn : n + 1 < 70) (on : Odd (n + 1)) {e : Fin (n + 1) → F.Site a → ℝ} {v κ : ℝ} (v0 : 0 ≤ v) (h1 : ∀ i, F.GGk a t (e i) (e i) ≤ v ^ 2) (κ0 : 0 ≤ κ) (hκ : ∀ i, F.GGk a t (e i) (smb_hX F a) ≤ κ) :
    |∫ χ, (∏ i, ∑ x, e i x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t| ≤ smc_c9 (2 * m + 1) * v ^ n * β ^ (2 * m) * κ := by
  have b0 : 0 < β := by linarith [W.β1]
  have c0 := smc_c9_1 (2 * m + 1)
  have key : ∀ α : ℝ, v < α → |∫ χ, (∏ i, ∑ x, e i x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t| ≤ smc_c9 (2 * m + 1) * α ^ n * β ^ (2 * m) * κ := fun α hα => by
    have α0 : 0 < α := v0.trans_lt hα
    have h := smc_letters W hn on (odd_two_mul_add_one m) α0 (fun i => (h1 i).trans (pow_le_pow_left₀ v0 hα.le 2)) κ0 hκ (T := ∅) MeasurableSet.empty (Θ := fun _ => 1) continuous_const (fun _ => zero_le_one) (fun _ => le_rfl) fun _ _ => rfl
    simp only [mul_one, measureReal_empty, Real.sqrt_zero, add_zero] at h
    refine h.trans (le_of_eq ?_)
    rw [pow_succ α n, pow_succ β (2 * m)]; field_simp
  have cont : ∀ c : ℝ, Filter.Tendsto (fun α : ℝ => c * α ^ n * β ^ (2 * m) * κ) (𝓝[>] v) (𝓝 (c * v ^ n * β ^ (2 * m) * κ)) := fun c =>
    ((((continuous_const.mul (continuous_id.pow n)).mul continuous_const).mul continuous_const).tendsto v).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto (cont _) (eventually_nhdsWithin_of_forall fun α hα => key α hα)

/-- **Linear forms.** -/
theorem smc_lin1 (e : F.Site a → ℝ) (m : ℕ) : |∫ χ, (∑ x, e x * χ x) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t| ≤ smc_c9 (2 * m + 1) * β ^ (2 * m) * ∑ y, |e y| * smb_κ F a t y := by
  have g0 := smb_GGk_nn (t := t) W.B W.r0
  have h := smc_letters0 W (n := 0) (m := m) (by norm_num) (by norm_num) (e := fun _ => e) (v := √(F.GGk a t e e)) (Real.sqrt_nonneg _) (fun _ => by rw [Real.sq_sqrt (g0 e e)]) (g0 e _) fun _ => le_rfl
  simp only [univ_unique, prod_const, card_singleton, pow_one, pow_zero, mul_one, Nat.reduceAdd, card_univ, Fintype.card_fin] at h
  have c0 := smc_c9_1 (2 * m + 1)
  have b0 : 0 < β := by linarith [W.β1]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have := smb_GGk_sup (t := t) W.B W.r0 e (fun y => smb_dl y) (smb_hX F a)
  rwa [smb_dl_sup] at this

/-- **Cubes of linear forms.** -/
theorem smc_cube (e : F.Site a → ℝ) (m : ℕ) : |∫ χ, (∑ x, e x * χ x) ^ 3 * smc_X F a χ ^ (2 * m + 1) ∂F.law a t| ≤ smc_c9 (2 * m + 1) * F.GGk a t e e * β ^ (2 * m) * F.GGk a t e (smb_hX F a) := by
  have g0 := smb_GGk_nn (t := t) W.B W.r0
  have h := smc_letters0 W (n := 2) (m := m) (by norm_num) (by decide) (e := fun _ => e) (v := √(F.GGk a t e e)) (Real.sqrt_nonneg _) (fun _ => by rw [Real.sq_sqrt (g0 e e)]) (g0 e _) fun _ => le_rfl
  simpa only [prod_const, card_univ, Fintype.card_fin, Nat.reduceAdd, Real.sq_sqrt (g0 e e)] using h

/-- Moments. -/
theorem smc_mom (e : F.Site a → ℝ) {v : ℝ} (v0 : 0 ≤ v) (hv : F.GGk a t e e ≤ v ^ 2) (p D : ℕ) :
    ∫ χ, ((∑ x, e x * χ x) ^ p * smc_X F a χ ^ D) ^ 2 ∂F.law a t ≤ ((p + D + (p + D) - 1)‼ : ℝ) * (v ^ p * β ^ D) ^ 2 := by
  have b0 : 0 < β := by linarith [W.β1]
  have key : ∀ α : ℝ, v < α → ∫ χ, ((∑ x, e x * χ x) ^ p * smc_X F a χ ^ D) ^ 2 ∂F.law a t ≤ ((p + D + (p + D) - 1)‼ : ℝ) * (α ^ p * β ^ D) ^ 2 := fun α hα => by
    have α0 : 0 < α := v0.trans_lt hα
    set f : Fin (p + D) → F.Site a → ℝ := Fin.append (fun _ x => α⁻¹ * e x) fun _ x => β⁻¹ * smb_hX F a x with hf
    have h := smb_new_even W.B W.r0 W.hD W.N (h := f) fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [hf, Fin.append_left]; exact smc_nz W α0 (hv.trans (pow_le_pow_left₀ v0 hα.le 2))
      · rw [hf, Fin.append_right]; exact W.X1
    have q : ∀ (c : ℝ) (e : F.Site a → ℝ) (χ : F.Fld a), ∑ x, c * e x * χ x = c * ∑ x, e x * χ x := fun c e χ => by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    have e1 : ∀ χ : F.Fld a, ((∑ x, e x * χ x) ^ p * smc_X F a χ ^ D) ^ 2 = (α ^ p * β ^ D) ^ 2 * (∏ i, ∑ x, f i x * χ x) ^ 2 := fun χ => by
      rw [Fin.prod_univ_add]; simp only [hf, Fin.append_left, Fin.append_right, prod_const, card_univ, Fintype.card_fin, q, smc_X]
      rw [← mul_pow]; congr 1; simp only [mul_pow, inv_pow]; field_simp
    simp only [e1]
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have cont : Filter.Tendsto (fun α : ℝ => ((p + D + (p + D) - 1)‼ : ℝ) * (α ^ p * β ^ D) ^ 2) (𝓝[>] v) (𝓝 (((p + D + (p + D) - 1)‼ : ℝ) * (v ^ p * β ^ D) ^ 2)) :=
    ((continuous_const.mul (((continuous_id.pow p).mul continuous_const).pow 2)).tendsto v).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto cont (eventually_nhdsWithin_of_forall fun α hα => key α hα)
end
end Rg
