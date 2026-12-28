import FixedCoupling.RgSmcC9
import FixedCoupling.RgSmcB2
/-!
# Prop. A, part C10: the score equation tested with `X^{2m+1}`: `smc_sc`
-/
open MeasureTheory Filter Topology Finset
open scoped Matrix Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ} {β : ℝ}

noncomputable def smc_cM (D : ℕ) : ℝ := 1 + √((0 + D + (0 + D) - 1)‼ : ℝ)
lemma smc_cM1 (D : ℕ) : 1 ≤ smc_cM D := le_add_of_nonneg_right (Real.sqrt_nonneg _)
lemma smc_X_Po : smc_Po (smc_X F a) := smc_Po.lin _

section
variable (W : smc_Mm F a t k β)
include W
lemma smc_XE2 (D : ℕ) : √(∫ χ, (smc_X F a χ ^ D) ^ 2 ∂F.law a t) ≤ smc_cM D * β ^ D := by
  have b0 : 0 < β := by linarith [W.β1]
  have z0 : F.GGk a t (fun _ => 0) (fun _ => 0) ≤ 1 ^ 2 := by unfold sm_Fam.GGk sm_Fam.kf; simp
  have h := smc_mom W (fun _ => 0) (v := 1) zero_le_one z0 0 D
  simp only [pow_zero, one_mul] at h
  refine Real.sqrt_le_iff.2 ⟨by have := smc_cM1 D; positivity, h.trans ?_⟩
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have q : (0 : ℝ) ≤ ((0 + D + (0 + D) - 1)‼ : ℝ) := by positivity
  unfold smc_cM
  nlinarith [Real.sq_sqrt q, Real.sqrt_nonneg ((0 + D + (0 + D) - 1)‼ : ℝ)]
lemma smc_XE1 (D : ℕ) : ∫ χ, |smc_X F a χ ^ D| ∂F.law a t ≤ smc_cM D * β ^ D := by
  have := W.A.pr
  have h := smc_tail W.A ((smc_X_Po (F := F) (a := a)).pow D).abs (w := fun _ => 1) aestronglyMeasurable_const (T := Set.univ) MeasurableSet.univ (by simp) (by simp)
  simp only [mul_one, sq_abs, probReal_univ, Real.sqrt_one] at h
  exact (le_abs_self _).trans (h.trans (smc_XE2 W D))

theorem smc_sc (hK : (F.C1 a)⁻¹.IsSymm) {C C₀ M : ℝ} {V₀ : (F.par a).Pot} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ}
    (H : sh_LastStep' (F.par a) (F.m a) C (4 * M) (F.g a) V₀ (F.fl a t).1 (F.fl a t).2 QW Q3 EY) (C0 : 0 ≤ C₀) {Θ : F.Fld a → ℝ}
    (hΘ : sh1_Cut (sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a))) C₀ Θ) (oΘ : ∀ χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a), Θ χ = 1) (sΘ : tsupport Θ ⊆ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a))
    {h U : F.Site a → ℝ} (hU : ∀ y, (F.C1 a)⁻¹.mulVec U y = h y) {r0 : ℝ} (r00 : 0 ≤ r0) {P R : F.Fld a → ℝ} (hP : smc_Po P) (mR : Measurable R)
    (hf : ∀ χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a), |fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ U + P χ - R χ| ≤ r0) (m : ℕ) :
    |∫ χ, ((∑ x, h x * χ x) + P χ) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t - (2 * m + 1) * (∑ y, smb_hX F a y * U y) * ∫ χ, smc_X F a χ ^ (2 * m) ∂F.law a t| ≤
      |∫ χ, R χ * (smc_X F a χ ^ (2 * m + 1) * Θ χ) ∂F.law a t| + r0 * (smc_cM (2 * m + 1) * β ^ (2 * m + 1)) +
      (C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U * (smc_cM (2 * m + 1) * β ^ (2 * m + 1)) + √(∫ χ, (((∑ x, h x * χ x) + P χ) * smc_X F a χ ^ (2 * m + 1)) ^ 2 ∂F.law a t)
        + (2 * m + 1) * |∑ y, smb_hX F a y * U y| * (smc_cM (2 * m) * β ^ (2 * m))) * √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) := by
  have A := W.A
  have := A.pr
  have b0 : 0 < β := by linarith [W.β1]
  set μ := F.law a t with hμ
  set Ty := sh_Typ (F.par a) (F.m a) M (F.g a) with hTy
  have mT : MeasurableSet Tyᶜ := (sh_Typ_ok (F.par a) (F.m a) M (F.g a)).1.measurableSet.compl
  set q := √(μ.real Tyᶜ) with hq
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  set X : F.Fld a → ℝ := smc_X F a with hX
  set Y : F.Fld a → ℝ := fun χ => ∑ x, h x * χ x with hY
  have pX : smc_Po X := smc_X_Po
  have pY : smc_Po Y := smc_Po.lin h
  have dX0 : ContDiff ℝ 1 X := by rw [hX]; unfold smc_X; fun_prop
  have dX : ContDiff ℝ 1 fun χ => X χ ^ (2 * m + 1) := dX0.pow _
  set hu := ∑ y, smb_hX F a y * U y with hhu
  have fX : ∀ χ, fderiv ℝ (fun χ => X χ ^ (2 * m + 1)) χ U = (2 * m + 1) * hu * X χ ^ (2 * m) := fun χ => by
    have h1 : HasFDerivAt X (∑ x, smb_hX F a x • (ContinuousLinearMap.proj x : F.Fld a →L[ℝ] ℝ)) χ := HasFDerivAt.fun_sum fun x _ => (ContinuousLinearMap.proj x : F.Fld a →L[ℝ] ℝ).hasFDerivAt.const_mul (smb_hX F a x)
    have h2 : (∑ x, smb_hX F a x • (ContinuousLinearMap.proj x : F.Fld a →L[ℝ] ℝ)) U = hu := by simp [hhu]
    rw [(h1.pow (2 * m + 1)).fderiv, FunLike.coe_smul, Pi.smul_apply, h2, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    push_cast; ring
  have Z1 : ContDiff ℝ 1 (F.Z1 a t) := H.smooth.of_le (by norm_cast)
  have Θ1 : ContDiff ℝ 1 Θ := hΘ.smooth.of_le (by norm_cast)
  have cΘ := Θ1.continuous
  have ci : ∀ {f : F.Fld a → ℝ}, Continuous f → HasCompactSupport f → Integrable f μ := fun hf hc => sh1_coarse_int Z1.continuous hf hc
  obtain ⟨c, hc⟩ := H.log_eq
  have main := sh1_score_cut hK H.pos Z1 Θ1 hΘ.comp dX U
  change ∫ χ, (χ ⬝ᵥ (F.C1 a)⁻¹.mulVec U) * (X χ ^ (2 * m + 1) * Θ χ) ∂μ = ∫ χ, fderiv ℝ (fun χ => X χ ^ (2 * m + 1)) χ U * Θ χ ∂μ + ∫ χ, X χ ^ (2 * m + 1) * fderiv ℝ Θ χ U ∂μ + ∫ χ, X χ ^ (2 * m + 1) * Θ χ * (fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ) ∂μ at main
  have e1 : ∀ χ : F.Fld a, (χ ⬝ᵥ (F.C1 a)⁻¹.mulVec U) = Y χ := fun χ => by
    rw [hY]; unfold dotProduct; exact sum_congr rfl fun y _ => by rw [hU]; ring
  simp only [e1, fX] at main
  have aΘ : ∀ χ, |Θ χ| ≤ 1 := fun χ => abs_le.2 ⟨by linarith [hΘ.nn χ], hΘ.le χ⟩
  have bd : ∀ {f : F.Fld a → ℝ}, smc_Po f → Integrable (fun χ => f χ * Θ χ) μ := fun hf => ci (hf.1.mul cΘ) hΘ.comp.mul_left
  set G : F.Fld a → ℝ := fun χ => fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ with hG
  have cG : Continuous G := ((Z1.continuous_fderiv one_ne_zero).clm_apply continuous_const).div Z1.continuous fun χ => (H.pos χ).ne'
  have pD : smc_Po fun χ => X χ ^ (2 * m + 1) := pX.pow _
  have iG : Integrable (fun χ => X χ ^ (2 * m + 1) * Θ χ * G χ) μ := ci ((pD.1.mul cΘ).mul cG) (hΘ.comp.mul_left.mul_right)
  -- typical fields
  have typ : ∀ χ, |X χ ^ (2 * m + 1) * Θ χ * (G χ + P χ - R χ)| ≤ r0 * |X χ ^ (2 * m + 1)| := fun χ => by
    by_cases h0 : Θ χ = 0
    · simp only [h0, mul_zero, zero_mul, abs_zero]; positivity
    have hχ := sΘ (subset_tsupport Θ h0)
    have U4 := (sh_Typ_ok (F.par a) (F.m a) (4 * M) (F.g a)).1.mem_nhds hχ
    have d : G χ = fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ U := by
      have h1 : fderiv ℝ (fun χ => Real.log (F.Z1 a t χ)) χ = (F.Z1 a t χ)⁻¹ • fderiv ℝ (F.Z1 a t) χ := fderiv.log (Z1.differentiable one_ne_zero χ) (H.pos χ).ne'
      have h2 : (fun χ => Real.log (F.Z1 a t χ)) =ᶠ[𝓝 χ] fun χ => c + (-sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) := by
        filter_upwards [U4] with ψ hψ
        refine (hc ψ hψ).trans ?_
        unfold sh_Q sh_EE; ring
      have h3 := h2.fderiv_eq (𝕜 := ℝ)
      rw [h1, fderiv_const_add] at h3
      rw [← h3]; simp [hG, div_eq_inv_mul]
    rw [d, abs_mul, abs_mul, mul_comm r0]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (aΘ χ)) (hf χ hχ) (abs_nonneg _) (abs_nonneg _)
  have iP : Integrable (fun χ => X χ ^ (2 * m + 1) * Θ χ * P χ) μ := ((bd (pD.mul hP)).congr (ae_of_all _ fun χ => by ring))
  have iD : Integrable (fun χ => |X χ ^ (2 * m + 1)|) μ := pD.abs.int A
  have iE : Integrable (fun χ => X χ ^ (2 * m + 1) * Θ χ * (G χ + P χ - R χ)) μ :=
    (iD.const_mul r0).mono' (((pD.1.mul cΘ).measurable.mul ((cG.add hP.1).measurable.sub mR)).aestronglyMeasurable) (ae_of_all _ typ)
  have iR : Integrable (fun χ => R χ * (X χ ^ (2 * m + 1) * Θ χ)) μ := (((iG.add iP).sub iE).congr (ae_of_all _ fun χ => by simp only [Pi.add_apply, Pi.sub_apply]; ring))
  have b4 : |∫ χ, X χ ^ (2 * m + 1) * Θ χ * (G χ + P χ - R χ) ∂μ| ≤ r0 * (smc_cM (2 * m + 1) * β ^ (2 * m + 1)) := by
    refine (smb_absint (iD.const_mul r0) typ).trans ?_
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (smc_XE1 W _) r00
  have s4 : ∫ χ, X χ ^ (2 * m + 1) * Θ χ * (G χ + P χ - R χ) ∂μ = ∫ χ, X χ ^ (2 * m + 1) * Θ χ * G χ ∂μ + ∫ χ, X χ ^ (2 * m + 1) * Θ χ * P χ ∂μ - ∫ χ, R χ * (X χ ^ (2 * m + 1) * Θ χ) ∂μ := by
    have i12 : Integrable (fun χ => X χ ^ (2 * m + 1) * Θ χ * G χ + X χ ^ (2 * m + 1) * Θ χ * P χ) μ := iG.add iP
    rw [← integral_add iG iP, ← integral_sub i12 iR]
    exact integral_congr_ae (ae_of_all _ fun χ => by ring)
  -- the derivative of the cut-off
  have b3 : |∫ χ, X χ ^ (2 * m + 1) * fderiv ℝ Θ χ U ∂μ| ≤ C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U * (smc_cM (2 * m + 1) * β ^ (2 * m + 1)) * q := by
    set p := C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U with hp
    have p0 : 0 ≤ p := mul_nonneg C0 (apply_nonneg _ _)
    have mI : AEStronglyMeasurable (Tyᶜ.indicator (1 : F.Fld a → ℝ)) μ := (measurable_one.indicator mT).aestronglyMeasurable
    have h1 := smc_tail A pD.abs (w := Tyᶜ.indicator 1) mI mT (fun χ => by rcases smb_01 Tyᶜ χ with c | c <;> rw [c] <;> norm_num) (fun χ h => Set.indicator_of_notMem h _)
    simp only [sq_abs] at h1
    have iI : Integrable (fun χ => |X χ ^ (2 * m + 1)| * Tyᶜ.indicator 1 χ) μ := iD.mono' (pD.abs.1.aestronglyMeasurable.mul mI) (ae_of_all _ fun χ => by
      rw [Real.norm_eq_abs, abs_mul, abs_abs]; refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rcases smb_01 Tyᶜ χ with c | c <;> rw [c] <;> norm_num)
    refine (smb_absint (iI.const_mul p) fun χ => ?_).trans ?_
    · rw [abs_mul]
      by_cases hχ : χ ∈ Ty
      · rw [hΘ.d0 χ U (le_of_lt hχ), abs_zero, mul_zero]
        have : 0 ≤ Tyᶜ.indicator (1 : F.Fld a → ℝ) χ := by rcases smb_01 Tyᶜ χ with c | c <;> rw [c] <;> norm_num
        positivity
      · have : (Tyᶜ).indicator (1 : F.Fld a → ℝ) χ = 1 := Set.indicator_of_mem (s := Tyᶜ) hχ 1
        rw [this, mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_right (hΘ.d χ U) (abs_nonneg _)
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right (smc_XE2 W _) q0))) p0).trans (le_of_eq (by ring))
  have drop : ∀ {f : F.Fld a → ℝ}, smc_Po f → |∫ χ, f χ ∂μ - ∫ χ, f χ * Θ χ ∂μ| ≤ √(∫ χ, f χ ^ 2 ∂μ) * q := fun {f} hf => by
    rw [← integral_sub (hf.int A) (bd hf)]
    have : (fun χ => f χ - f χ * Θ χ) = fun χ => f χ * (1 - Θ χ) := by funext χ; ring
    rw [this]
    refine smc_tail (w := fun χ => 1 - Θ χ) A hf (continuous_const.sub cΘ).aestronglyMeasurable mT (fun χ => abs_le.2 ⟨by linarith [hΘ.le χ], by linarith [hΘ.nn χ]⟩) fun χ hχ => ?_
    rw [oΘ χ (Set.notMem_compl_iff.1 hχ), sub_self]
  have b5 := drop ((pY.add hP).mul pD)
  have b6 := (drop (pX.pow (2 * m))).trans (mul_le_mul_of_nonneg_right (smc_XE2 W (2 * m)) q0)
  have s1 : ∫ χ, (Y χ + P χ) * X χ ^ (2 * m + 1) * Θ χ ∂μ = ∫ χ, Y χ * (X χ ^ (2 * m + 1) * Θ χ) ∂μ + ∫ χ, X χ ^ (2 * m + 1) * Θ χ * P χ ∂μ := by
    rw [← integral_add ((bd (pY.mul pD)).congr (ae_of_all _ fun χ => by ring)) iP]
    exact integral_congr_ae (ae_of_all _ fun χ => by ring)
  have s2 : ∫ χ, (2 * m + 1) * hu * X χ ^ (2 * m) * Θ χ ∂μ = (2 * m + 1) * hu * ∫ χ, X χ ^ (2 * m) * Θ χ ∂μ := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun χ => by ring)
  rw [s2] at main
  have b6' : |(2 * m + 1) * hu * (∫ χ, X χ ^ (2 * m) ∂μ - ∫ χ, X χ ^ (2 * m) * Θ χ ∂μ)| ≤ (2 * m + 1) * |hu| * (smc_cM (2 * m) * β ^ (2 * m)) * q := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * m + 1), mul_assoc _ (_ * _) q]
    exact mul_le_mul_of_nonneg_left b6 (by positivity)
  set j1 := ∫ χ, R χ * (X χ ^ (2 * m + 1) * Θ χ) ∂μ
  have id : ∫ χ, (Y χ + P χ) * X χ ^ (2 * m + 1) ∂μ - (2 * m + 1) * hu * ∫ χ, X χ ^ (2 * m) ∂μ = (∫ χ, (Y χ + P χ) * X χ ^ (2 * m + 1) ∂μ - ∫ χ, (Y χ + P χ) * X χ ^ (2 * m + 1) * Θ χ ∂μ)
      + ∫ χ, X χ ^ (2 * m + 1) * fderiv ℝ Θ χ U ∂μ + ∫ χ, X χ ^ (2 * m + 1) * Θ χ * (G χ + P χ - R χ) ∂μ + j1 - (2 * m + 1) * hu * (∫ χ, X χ ^ (2 * m) ∂μ - ∫ χ, X χ ^ (2 * m) * Θ χ ∂μ) := by
    rw [s1, s4, main]; ring
  rw [id]
  have tri : ∀ p1 p2 p3 p4 p5 : ℝ, |p1 + p2 + p3 + p4 - p5| ≤ |p1| + |p2| + |p3| + |p4| + |p5| := fun p1 p2 p3 p4 p5 => by
    rw [abs_le]; constructor <;> linarith [neg_abs_le p1, neg_abs_le p2, neg_abs_le p3, neg_abs_le p4, neg_abs_le p5, le_abs_self p1, le_abs_self p2, le_abs_self p3, le_abs_self p4, le_abs_self p5]
  refine (tri _ _ _ _ _).trans ?_
  change _ ≤ |j1| + r0 * _ + (_ + √(∫ χ, ((Y χ + P χ) * X χ ^ (2 * m + 1)) ^ 2 ∂μ) + _) * q
  refine (add_le_add (add_le_add (add_le_add (add_le_add b5 b3) b4) (le_refl |j1|)) b6').trans (le_of_eq ?_)
  ring
end
end Rg
