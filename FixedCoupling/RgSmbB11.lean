import FixedCoupling.RgSmbB7
import FixedCoupling.RgSmbB10
/-!
# P5, part 11: logarithms, removal of the cut-off, exponents, derivatives of products
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ}

/-- Powers of `u` are logarithms. -/
lemma smb_upl (Z : smb_Sz F a) {M : ℝ} (M1 : 1 ≤ M) (n : ℕ) : sh_u M (F.g a) ^ n ≤ M ^ n * sm_pl a n := by
  have g0 := Z.g0; have l1 := Z.l1
  have U1 := smb_u1 Z M1
  have h1 : Real.log (F.g a)⁻¹ ≤ Real.log (bx_LL a) := by
    refine Real.log_le_log (inv_pos.2 g0) ?_
    rw [← one_div, div_le_iff₀ g0]; linarith [Z.g1]
  have h0 : 0 ≤ Real.log (F.g a)⁻¹ := Real.log_nonneg ((one_le_inv₀ g0).2 (by linarith [Z.g3]))
  have h2 : sh_u M (F.g a) ≤ M * Real.log (bx_LL a) := by
    have : sh_u M (F.g a) ^ 2 = M * Real.log (F.g a)⁻¹ := Real.sq_sqrt (by positivity)
    nlinarith
  unfold sm_pl; rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) h2 n

/-- `Λ² ĝ ≤ C`. -/
lemma smb_lg (B : sm_Base F) (Z : smb_Sz F a) : F.g a ≤ 2 * F.L ^ 2 * (a * smb_s F a) ^ 2 := by
  have g0 := Z.g0
  have h : F.g a ≤ F.g a ^ (1 - sh_k) := by
    conv_lhs => rw [← Real.rpow_one (F.g a)]
    exact Real.rpow_le_rpow_of_exponent_ge g0 (by linarith [Z.g3]) (by linarith [smb_k.1])
  exact h.trans Z.s2

/-- The integral with the cut-off removed. -/
lemma smb_uncut {k N : ℕ} {C M ρ zb : ℝ} {J u : F.Site a → F.Site a → ℝ} {Θ : F.Fld a → ℝ} {ℓ : F.Site a → F.Fld a → ℝ} (W : smb_St F a t k N C M ρ J u Θ ℓ zb) (x : F.Site a) {Φ : F.Fld a → ℝ} (hΦ : smb_pg Φ)
    (hI : Integrable (fun χ => |Φ χ| * (|smb_gg F a J x χ| * (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ.indicator 1 χ)) (F.law a t)) :
    |∫ χ, smb_cb F a J x χ * Φ χ ∂F.law a t - ∫ χ, smb_cb F a J x χ * (Φ χ * Θ χ) ∂F.law a t| ≤ 1 / (smb_s F a : ℝ) ^ 3 * ∫ χ, |Φ χ| * (|smb_gg F a J x χ| * (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ.indicator 1 χ) ∂F.law a t := by
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast W.s1
  have pc := smb_cb_pg J x
  have i1 := (pc.mul hΦ).int W.A
  have i2 : Integrable (fun χ => smb_cb F a J x χ * (Φ χ * Θ χ)) (F.law a t) := W.ci (pc.1.mul (hΦ.1.mul W.Θc)) W.Θk.mul_left.mul_left
  rw [← integral_sub i1 i2]
  refine (smb_absint (hI.const_mul (1 / (smb_s F a : ℝ) ^ 3)) fun χ => ?_).trans_eq (integral_const_mul _ _)
  by_cases h : χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a)
  · rw [W.Θo χ h, mul_one, sub_self, abs_zero]
    have : 0 ≤ (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ.indicator (1 : F.Fld a → ℝ) χ := Set.indicator_nonneg (fun _ _ => zero_le_one) χ
    positivity
  · have hI1 : (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ.indicator (1 : F.Fld a → ℝ) χ = 1 := Set.indicator_of_mem (s := (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) h 1
    rw [hI1, mul_one, show smb_cb F a J x χ * Φ χ - smb_cb F a J x χ * (Φ χ * Θ χ) = smb_cb F a J x χ * Φ χ * (1 - Θ χ) by ring, abs_mul, abs_mul]
    have h1 : |1 - Θ χ| ≤ 1 := abs_le.2 ⟨by linarith [W.Θ1 χ], by linarith [W.Θ0 χ]⟩
    have h2 : |smb_cb F a J x χ| ≤ 1 / (smb_s F a : ℝ) ^ 3 * |smb_gg F a J x χ| := by
      have h3 : |(smb_s F a : ℝ) ^ 3 * smb_cb F a J x χ| ≤ |smb_gg F a J x χ| := by
        refine le_trans ?_ (le_abs_self _); unfold smb_gg; linarith
      rw [abs_mul, abs_of_pos (by positivity : 0 < (smb_s F a : ℝ) ^ 3)] at h3
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
    calc _ ≤ 1 / (smb_s F a : ℝ) ^ 3 * |smb_gg F a J x χ| * |Φ χ| * 1 := by gcongr
      _ = _ := by ring

/-- The exponents. -/
lemma smb_L_alg {a s R G g th κ E1 P1 P2 q U : ℝ} (a0 : 0 < a) (s0 : 0 < s) (R0 : 0 < R) (R1 : R ≤ 1) (G0 : 0 < G) (g0 : 0 < g) (gk : g ≤ κ * (a * s) ^ 2) (qk : q ≤ κ * (a * s) ^ 2) (q0 : 0 ≤ q) (th0 : 0 ≤ th) (κ0 : 0 ≤ κ)
    (P0 : 0 ≤ P1) (U0 : 0 ≤ U) (hE : E1 ≤ P1) (hK : 0 ≤ E1) :
    G / a ^ 3 * (U * ((1 / ((R / a) ^ 2 * s) + 1 / s ^ 3 * (G * (R / a) ^ 2 / s ^ 2 + g + (a * (R / a)) ^ 2 * (g + th))) * E1 + 1 / s ^ 2 * P2 + 1 / s ^ 3 * (P1 * q))) ≤
      U * (1 + 3 * κ) * (P1 * (G * R⁻¹ ^ 2 + (G * (a * s)⁻¹ ^ 2) ^ 2 * R ^ 2 + G * (a * s)⁻¹ ^ 2 * R ^ 2 * th) * (a * s)⁻¹) + U * (G * (a * s)⁻¹ ^ 2 * (P2 / a)) := by
  set l := (a * s)⁻¹ with hl
  have l0 : 0 < l := by positivity
  have aR : a * (R / a) = R := by field_simp
  have Ri : 1 ≤ R⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ R0).2 R1)
  have h1 : l ^ 2 * g ≤ κ := by
    calc _ ≤ l ^ 2 * (κ * (a * s) ^ 2) := by gcongr
      _ = κ := by rw [hl]; field_simp
  have h2 : l ^ 2 * q ≤ κ := by
    calc _ ≤ l ^ 2 * (κ * (a * s) ^ 2) := by gcongr
      _ = κ := by rw [hl]; field_simp
  have R2 : R ^ 2 ≤ 1 := pow_le_one₀ R0.le R1
  have e : G / a ^ 3 * (U * ((1 / ((R / a) ^ 2 * s) + 1 / s ^ 3 * (G * (R / a) ^ 2 / s ^ 2 + g + (a * (R / a)) ^ 2 * (g + th))) * E1 + 1 / s ^ 2 * P2 + 1 / s ^ 3 * (P1 * q))) =
      U * ((l * (G * R⁻¹ ^ 2 + (G * l ^ 2) ^ 2 * R ^ 2 + G * l ^ 2 * R ^ 2 * th + G * (l ^ 2 * g) * (1 + R ^ 2))) * E1 + G * l * (l ^ 2 * q) * P1) + U * (G * l ^ 2 * (P2 / a)) := by
    rw [aR, hl]; field_simp; ring
  rw [e]
  refine add_le_add ?_ le_rfl
  set X := G * R⁻¹ ^ 2 + (G * l ^ 2) ^ 2 * R ^ 2 + G * l ^ 2 * R ^ 2 * th with hX
  have X0 : 0 ≤ X := by positivity
  have GX : G ≤ X := by
    have : G * 1 ≤ G * R⁻¹ ^ 2 := by gcongr
    have : 0 ≤ (G * l ^ 2) ^ 2 * R ^ 2 + G * l ^ 2 * R ^ 2 * th := by positivity
    linarith
  have h3 : G * (l ^ 2 * g) * (1 + R ^ 2) ≤ X * κ * 2 := by gcongr; linarith
  have h4 : G * l * (l ^ 2 * q) * P1 ≤ X * l * κ * P1 := by gcongr
  have h5 : l * (X + G * (l ^ 2 * g) * (1 + R ^ 2)) * E1 ≤ l * (X + X * κ * 2) * P1 := by gcongr
  rw [mul_assoc U]
  refine mul_le_mul_of_nonneg_left ?_ U0
  linarith

lemma smb_flin_pg (h : F.Site a → ℝ) : smb_pg (F.lin a h) := (smb_pg.const (a ^ 3)).mul (smb_pg.lin h)
/-- `δ_y` of a product of linear functions. -/
noncomputable def smb_δ (F : sm_Fam) (a : ℝ) {n : ℕ} (f : Fin n → F.Site a → ℝ) (y : F.Site a) (χ : F.Fld a) : ℝ := ∑ i, f i y * ∏ j ∈ univ.erase i, F.lin a (f j) χ
lemma smb_δ_pg {n : ℕ} (f : Fin n → F.Site a → ℝ) (y : F.Site a) : smb_pg (smb_δ F a f y) := smb_pg.sum _ fun i _ => (smb_pg.const _).mul (smb_pg.prod _ fun j _ => smb_flin_pg _)
/-- The derivative of a product. -/
lemma smb_prod_d {n : ℕ} (f : Fin n → F.Site a → ℝ) (u : F.Site a → ℝ) (χ : F.Fld a) : fderiv ℝ (fun χ => ∏ i, F.lin a (f i) χ) χ u = a ^ 3 * ∑ y, u y * smb_δ F a f y χ := by
  have dl : ∀ (h : F.Site a → ℝ), HasFDerivAt (F.lin a h) (a ^ 3 • ∑ y, h y • (ContinuousLinearMap.proj y : F.Fld a →L[ℝ] ℝ)) χ := fun h =>
    (HasFDerivAt.fun_sum fun y _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F.Site a => ℝ) y).hasFDerivAt.const_mul (h y))).const_mul (a ^ 3)
  have lu : ∀ h : F.Site a → ℝ, (a ^ 3 • ∑ y, h y • (ContinuousLinearMap.proj y : F.Fld a →L[ℝ] ℝ)) u = a ^ 3 * ∑ y, h y * u y := fun h => by simp
  have h : HasFDerivAt (fun χ => ∏ i, F.lin a (f i) χ) (∑ i, (∏ j ∈ univ.erase i, F.lin a (f j) χ) • (a ^ 3 • ∑ y, f i y • (ContinuousLinearMap.proj y : F.Fld a →L[ℝ] ℝ))) χ := HasFDerivAt.finsetProd (u := univ) fun i _ => dl (f i)
  rw [h.fderiv]
  have e : (∑ i, (∏ j ∈ univ.erase i, F.lin a (f j) χ) • (a ^ 3 • ∑ y, f i y • (ContinuousLinearMap.proj y : F.Fld a →L[ℝ] ℝ))) u = ∑ i, (∏ j ∈ univ.erase i, F.lin a (f j) χ) * (a ^ 3 * ∑ y, f i y * u y) := by
    simp
  rw [e]
  unfold smb_δ
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring
/-- `E|DΦ[u]|/a` for a product. -/
lemma smb_prod_dI {k n : ℕ} (A : smb_At F a t k) {p : ℝ} (p1 : 1 < p) (f : Fin n → F.Site a → ℝ) (u : F.Site a → ℝ) :
    Integrable (fun χ => fderiv ℝ (fun χ => ∏ i, F.lin a (f i) χ) χ u) (F.law a t) ∧
      (∫ χ, |fderiv ℝ (fun χ => ∏ i, F.lin a (f i) χ) χ u| ∂F.law a t) / a ≤ F.I a fun y => |u y| / a ^ 2 * F.nrm a t p (smb_δ F a f y) := by
  have a0 := A.O.a0
  simp only [smb_prod_d]
  have pd : smb_pg (F := F) (a := a) fun χ => a ^ 3 * ∑ y, u y * smb_δ F a f y χ := (smb_pg.const _).mul (smb_pg.sum _ fun y _ => (smb_pg.const _).mul (smb_δ_pg f y))
  refine ⟨pd.int A, ?_⟩
  rw [div_le_iff₀ a0]
  have h1 : ∀ χ, |a ^ 3 * ∑ y, u y * smb_δ F a f y χ| ≤ a ^ 3 * ∑ y, |u y| * |smb_δ F a f y χ| := fun χ => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]
    exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun y _ => abs_mul _ _))) (by positivity)
  have i1 : ∀ y ∈ (univ : Finset (F.Site a)), Integrable (fun χ => |u y| * |smb_δ F a f y χ|) (F.law a t) := fun y _ => ((smb_δ_pg f y).abs.int A).const_mul _
  refine (integral_mono (pd.abs.int A) ((integrable_finsetSum _ i1).const_mul _) h1).trans ?_
  rw [integral_const_mul, integral_finsetSum _ i1]
  simp only [integral_const_mul]
  calc _ ≤ a ^ 3 * ∑ y, |u y| * F.nrm a t p (smb_δ F a f y) := mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (smb_jen A p1 (smb_δ_pg f y)) (abs_nonneg _)) (by positivity)
    _ = _ := by unfold sm_Fam.I; simp only [mul_sum, sum_mul]; exact sum_congr rfl fun y _ => by field_simp
end Rg
