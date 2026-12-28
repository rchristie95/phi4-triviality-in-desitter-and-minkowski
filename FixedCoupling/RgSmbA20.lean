import FixedCoupling.RgSmbA15
import FixedCoupling.RgSmbA17
import FixedCoupling.RgSh19
/-!
# P4, part 20: the score equation for the average `X = ∑ β χ`, at one spacing: `smb_score1`
-/
open MeasureTheory Filter Topology Finset
open scoped Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

lemma smb_absint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} (ig : Integrable g μ) (h : ∀ o, |f o| ≤ g o) : |∫ o, f o ∂μ| ≤ ∫ o, g o ∂μ := by
  have := norm_integral_le_of_norm_le (f := f) ig (ae_of_all _ fun o => by rw [Real.norm_eq_abs]; exact h o)
  rwa [Real.norm_eq_abs] at this
lemma smb_01 {Ω : Type*} (T : Set Ω) (o : Ω) : T.indicator (1 : Ω → ℝ) o = 0 ∨ T.indicator (1 : Ω → ℝ) o = 1 := by
  by_cases c : o ∈ T <;> simp [c]

/-- `∫ |∑hχ| 1_T ≤ N(h) √P(T)`. -/
lemma smb_At.ind (A : smb_At F a t k) (h : F.Site a → ℝ) {T : Set (F.Fld a)} (hT : MeasurableSet T) :
    Integrable (fun χ => |(∑ x, h x * χ x) * T.indicator 1 χ|) (F.law a t) ∧ ∫ χ, |(∑ x, h x * χ x) * T.indicator 1 χ| ∂F.law a t ≤ smb_N F a t h * √((F.law a t).real T) := by
  have := A.pr
  have i1 : Integrable (fun χ => ∑ x, h x * χ x) (F.law a t) := by simpa using A.lint h 1
  have e : ∀ χ, T.indicator (1 : F.Fld a → ℝ) χ ^ 2 = T.indicator 1 χ := fun χ => by by_cases c : χ ∈ T <;> simp [c]
  have m1 : AEStronglyMeasurable (T.indicator (1 : F.Fld a → ℝ)) (F.law a t) := (measurable_one.indicator hT).aestronglyMeasurable
  have ii : Integrable (fun χ => T.indicator (1 : F.Fld a → ℝ) χ ^ 2) (F.law a t) := by
    simp only [e]; exact (integrable_const (1 : ℝ)).indicator hT
  refine ⟨(i1.mono (i1.1.mul m1) (ae_of_all _ fun χ => ?_)).abs, ?_⟩
  · change ‖(∑ x, h x * χ x) * T.indicator (1 : F.Fld a → ℝ) χ‖ ≤ _
    rw [norm_mul]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
    by_cases c : χ ∈ T <;> simp [c]
  · refine (smb_cs i1.1 m1 (A.lint h 2) ii).trans (le_of_eq ?_)
    simp only [e]
    rw [integral_indicator_one hT]; rfl

/-- **The score equation gives the bound of the average.** -/
theorem smb_score1 (B : sm_Base F) (A : smb_At F a t k) (hK : (F.C1 a)⁻¹.IsSymm) {C C₀ M : ℝ} {V₀ : (F.par a).Pot} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ}
    (H : sh_LastStep' (F.par a) (F.m a) C (4 * M) (F.g a) V₀ (F.fl a t).1 (F.fl a t).2 QW Q3 EY) (C0 : 0 ≤ C₀) {Θ : F.Fld a → ℝ}
    (hΘ : sh1_Cut (sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a))) C₀ Θ) (oΘ : ∀ χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a), Θ χ = 1) (sΘ : tsupport Θ ⊆ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a))
    {β h τ U : F.Site a → ℝ} (hU : ∀ y, (F.C1 a)⁻¹.mulVec U y = β y - h y) {ε : ℝ} (ε0 : 0 ≤ ε)
    (hf : ∀ χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a), |fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ U + ∑ x, τ x * χ x| ≤ ε) :
    smb_N F a t β ^ 2 ≤ smb_N F a t β * (smb_N F a t h + smb_N F a t τ + ε + C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U * √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ))
      + |∑ y, β y * U y| + √3 * F.GGk a t β β * √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) := by
  have := A.pr
  set μ := F.law a t with hμ
  set Ty := sh_Typ (F.par a) (F.m a) M (F.g a) with hTy
  have mT : MeasurableSet Tyᶜ := (sh_Typ_ok (F.par a) (F.m a) M (F.g a)).1.measurableSet.compl
  set P := μ.real Tyᶜ with hP
  set X : F.Fld a → ℝ := fun χ => ∑ x, β x * χ x with hX
  set Y : F.Fld a → ℝ := fun χ => ∑ x, h x * χ x with hY
  have cX : Continuous X := smb_lin_c β
  have cY : Continuous Y := smb_lin_c h
  have dX : ContDiff ℝ 1 X := by rw [hX]; fun_prop
  have fX : ∀ χ, fderiv ℝ X χ U = ∑ y, β y * U y := fun χ => by
    have : HasFDerivAt X (∑ x, β x • (ContinuousLinearMap.proj x : F.Fld a →L[ℝ] ℝ)) χ := HasFDerivAt.fun_sum fun x _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F.Site a => ℝ) x).hasFDerivAt.const_mul (β x)
    rw [this.fderiv]; simp
  have Z1 : ContDiff ℝ 1 (F.Z1 a t) := H.smooth.of_le (by norm_cast)
  have Θ1 : ContDiff ℝ 1 Θ := hΘ.smooth.of_le (by norm_cast)
  have cΘ := Θ1.continuous
  have ci : ∀ {f : F.Fld a → ℝ}, Continuous f → HasCompactSupport f → Integrable f μ := fun hf hc => sh1_coarse_int Z1.continuous hf hc
  obtain ⟨c, hc⟩ := H.log_eq
  have main := sh1_score_cut hK H.pos Z1 Θ1 hΘ.comp dX U
  change ∫ χ, (χ ⬝ᵥ (F.C1 a)⁻¹.mulVec U) * (X χ * Θ χ) ∂μ = ∫ χ, fderiv ℝ X χ U * Θ χ ∂μ + ∫ χ, X χ * fderiv ℝ Θ χ U ∂μ + ∫ χ, X χ * Θ χ * (fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ) ∂μ at main
  have e1 : ∀ χ : F.Fld a, (χ ⬝ᵥ (F.C1 a)⁻¹.mulVec U) * (X χ * Θ χ) = X χ ^ 2 * Θ χ - Y χ * (X χ * Θ χ) := fun χ => by
    have : χ ⬝ᵥ (F.C1 a)⁻¹.mulVec U = X χ - Y χ := by
      rw [hX, hY]; unfold dotProduct; dsimp only
      rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ => by rw [hU]; ring
    rw [this]; ring
  have i1 : Integrable (fun χ => X χ ^ 2 * Θ χ) μ := ci ((cX.pow 2).mul cΘ) hΘ.comp.mul_left
  have i2 : Integrable (fun χ => Y χ * (X χ * Θ χ)) μ := ci (cY.mul (cX.mul cΘ)) (hΘ.comp.mul_left.mul_left)
  simp only [e1] at main
  rw [integral_sub i1 i2] at main
  have aΘ : ∀ χ, |Θ χ| ≤ 1 := fun χ => abs_le.2 ⟨by linarith [hΘ.nn χ], hΘ.le χ⟩
  -- the four terms
  have b1 : |∫ χ, Y χ * (X χ * Θ χ) ∂μ| ≤ smb_N F a t β * smb_N F a t h := by
    refine (smb_absint (A.lint2 β h).abs fun χ => ?_).trans (A.cs β h)
    rw [show Y χ * (X χ * Θ χ) = X χ * Y χ * Θ χ by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (aΘ χ)
  have b2 : |∫ χ, fderiv ℝ X χ U * Θ χ ∂μ| ≤ |∑ y, β y * U y| := by
    refine (smb_absint (μ := μ) (integrable_const |∑ y, β y * U y|) fun χ => ?_).trans (le_of_eq (by rw [integral_const, probReal_univ, one_smul]))
    rw [fX, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (aΘ χ)
  obtain ⟨j3, b3'⟩ := A.ind β mT
  have b3 : |∫ χ, X χ * fderiv ℝ Θ χ U ∂μ| ≤ C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U * (smb_N F a t β * √P) := by
    have p0 : 0 ≤ C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U := mul_nonneg C0 (apply_nonneg _ _)
    refine (smb_absint (j3.const_mul (C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U)) fun χ => ?_).trans ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left b3' p0))
    rw [abs_mul]
    by_cases hχ : χ ∈ Ty
    · rw [hΘ.d0 χ U (le_of_lt hχ), abs_zero, mul_zero]; positivity
    · have : (Tyᶜ).indicator (1 : F.Fld a → ℝ) χ = 1 := Set.indicator_of_mem (s := Tyᶜ) hχ 1
      rw [this, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hΘ.d χ U) (abs_nonneg _)
  have i4 : Integrable (fun χ => |X χ|) μ := by have := (A.lint β 1).abs; simpa using this
  have b4' : ∫ χ, |X χ| ∂μ ≤ smb_N F a t β := by
    have := (A.ind β (T := Set.univ) MeasurableSet.univ).2
    simpa using this
  have b4 : |∫ χ, X χ * Θ χ * (fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ) ∂μ| ≤ smb_N F a t β * smb_N F a t τ + ε * smb_N F a t β := by
    refine (smb_absint ((A.lint2 β τ).abs.add (i4.const_mul ε)) fun χ => ?_).trans ?_
    · by_cases h0 : Θ χ = 0
      · rw [h0, mul_zero, zero_mul, abs_zero]; exact add_nonneg (abs_nonneg _) (mul_nonneg ε0 (abs_nonneg _))
      have hχ := sΘ (subset_tsupport Θ h0)
      have U4 := (sh_Typ_ok (F.par a) (F.m a) (4 * M) (F.g a)).1.mem_nhds hχ
      have d : fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ = fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ U := by
        have h1 : fderiv ℝ (fun χ => Real.log (F.Z1 a t χ)) χ = (F.Z1 a t χ)⁻¹ • fderiv ℝ (F.Z1 a t) χ := ((Z1.differentiable one_ne_zero χ).hasFDerivAt.log (H.pos χ).ne').fderiv
        have h2 : (fun χ => Real.log (F.Z1 a t χ)) =ᶠ[𝓝 χ] fun χ => c + (-sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) := by
          filter_upwards [U4] with ψ hψ
          refine (hc ψ hψ).trans ?_
          unfold sh_Q sh_EE; ring
        have h3 := h2.fderiv_eq (𝕜 := ℝ)
        rw [h1, fderiv_const_add] at h3
        rw [← h3]; simp [div_eq_inv_mul]
      rw [d, abs_mul, abs_mul]
      have h1 := hf χ hχ
      set ℓ := fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ U
      have h2 : |ℓ| ≤ |∑ x, τ x * χ x| + ε := by
        have := abs_sub (ℓ + ∑ x, τ x * χ x) (∑ x, τ x * χ x)
        rw [add_sub_cancel_right] at this; linarith
      change |X χ| * |Θ χ| * |ℓ| ≤ |X χ * ∑ x, τ x * χ x| + ε * |X χ|
      calc _ ≤ |X χ| * 1 * (|∑ x, τ x * χ x| + ε) := mul_le_mul (mul_le_mul_of_nonneg_left (aΘ χ) (abs_nonneg _)) h2 (abs_nonneg _) (by positivity)
        _ = _ := by rw [abs_mul]; ring
    · have i5 := (A.lint2 β τ).abs
      have : ∫ χ, (|(∑ x, β x * χ x) * ∑ x, τ x * χ x| + ε * |X χ|) ∂μ = ∫ χ, |(∑ x, β x * χ x) * ∑ x, τ x * χ x| ∂μ + ε * ∫ χ, |X χ| ∂μ := by
        rw [integral_add i5 (i4.const_mul ε), integral_const_mul]
      refine le_trans (le_of_eq this) (add_le_add (A.cs β τ) (mul_le_mul_of_nonneg_left b4' ε0))
  -- the atypical part
  have b5 : ∫ χ, X χ ^ 2 ∂μ - ∫ χ, X χ ^ 2 * Θ χ ∂μ ≤ √3 * F.GGk a t β β * √P := by
    rw [← integral_sub (A.lint β 2) i1]
    have m1 : AEStronglyMeasurable (Tyᶜ.indicator (1 : F.Fld a → ℝ)) μ := (measurable_one.indicator mT).aestronglyMeasurable
    have e : ∀ χ, Tyᶜ.indicator (1 : F.Fld a → ℝ) χ ^ 2 = Tyᶜ.indicator 1 χ := fun χ => by rcases smb_01 Tyᶜ χ with c | c <;> rw [c] <;> norm_num
    have ii : Integrable (fun χ => Tyᶜ.indicator (1 : F.Fld a → ℝ) χ ^ 2) μ := by simp only [e]; exact (integrable_const (1 : ℝ)).indicator mT
    have ee : ∀ χ, (X χ ^ 2) ^ 2 = X χ ^ (2 * 2) := fun χ => by ring
    have i6 : Integrable (fun χ => (X χ ^ 2) ^ 2) μ := by simp only [ee]; exact A.lint β (2 * 2)
    have cs := smb_cs (f := fun χ => X χ ^ 2) (cX.pow 2).aestronglyMeasurable m1 i6 ii
    simp only [e, ee] at cs
    rw [integral_indicator_one mT] at cs
    have nm := A.nm β 2
    norm_num [Nat.doubleFactorial] at nm
    have i7 : Integrable (fun χ => |X χ ^ 2 * Tyᶜ.indicator 1 χ|) μ := by
      refine ((A.lint β 2).mono ((A.lint β 2).1.mul m1) (ae_of_all _ fun χ => ?_)).abs
      change ‖X χ ^ 2 * Tyᶜ.indicator (1 : F.Fld a → ℝ) χ‖ ≤ _
      rw [norm_mul]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rcases smb_01 Tyᶜ χ with c | c <;> rw [c] <;> norm_num
    refine (integral_mono ((A.lint β 2).sub i1) i7 fun χ => ?_).trans (cs.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)))
    · change X χ ^ 2 - X χ ^ 2 * Θ χ ≤ |X χ ^ 2 * Tyᶜ.indicator 1 χ|
      by_cases hχ : χ ∈ Ty
      · rw [oΘ χ hχ, mul_one, sub_self]; exact abs_nonneg _
      · have : (Tyᶜ).indicator (1 : F.Fld a → ℝ) χ = 1 := Set.indicator_of_mem (s := Tyᶜ) hχ 1
        rw [this, mul_one, abs_of_nonneg (sq_nonneg _)]
        nlinarith [mul_nonneg (sq_nonneg (X χ)) (hΘ.nn χ)]
    · have G0 : 0 ≤ F.GGk a t β β := smb_GGk_nn B (by linarith [A.O.r1]) β β
      rw [← Real.sqrt_sq G0, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by simpa using nm)
  have e6 : smb_N F a t β ^ 2 = ∫ χ, X χ ^ 2 ∂μ := smb_N_sq β
  have := abs_le.1 b1; have := abs_le.1 b2; have := abs_le.1 b3; have := abs_le.1 b4
  rw [e6]
  linarith [this.2]
end Rg
