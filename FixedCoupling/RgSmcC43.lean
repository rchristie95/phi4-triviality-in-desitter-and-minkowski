import FixedCoupling.RgSmcB2
/-!
# The other modes, part C43: the score equation with a general function in front
-/
open MeasureTheory Filter Topology Finset
open scoped Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

theorem smc_scoreq (B : sm_Base F) (A : smb_At F a t k) (hK : (F.C1 a)⁻¹.IsSymm) {C C₀ M : ℝ} {V₀ : (F.par a).Pot} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ}
    (H : sh_LastStep' (F.par a) (F.m a) C (4 * M) (F.g a) V₀ (F.fl a t).1 (F.fl a t).2 QW Q3 EY) (C0 : 0 ≤ C₀) {Θ : F.Fld a → ℝ}
    (hΘ : sh1_Cut (sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a))) C₀ Θ) (oΘ : ∀ χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a), Θ χ = 1) (sΘ : tsupport Θ ⊆ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a))
    {X D : F.Fld a → ℝ} (pX : smc_Po X) (dX : ContDiff ℝ 1 X) (pD : smc_Po D)
    {β h U : F.Site a → ℝ} (hU : ∀ y, (F.C1 a)⁻¹.mulVec U y = h y) (fX : ∀ χ, fderiv ℝ X χ U = D χ) {ε : ℝ} (ε0 : 0 ≤ ε) {Pq : F.Fld a → ℝ} (hP : smc_Po Pq)
    (hf : ∀ χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a), |fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ U
      + ∑ x, (β x - h x) * χ x + Pq χ| ≤ ε) :
    |∫ χ, X χ * (∑ x, β x * χ x) ∂F.law a t - ∫ χ, D χ ∂F.law a t + ∫ χ, X χ * Pq χ ∂F.law a t| ≤ ε * ∫ χ, |X χ| ∂F.law a t
      + (√(∫ χ, (X χ * (∑ x, β x * χ x)) ^ 2 ∂F.law a t) + √(∫ χ, D χ ^ 2 ∂F.law a t) + √(∫ χ, (X χ * Pq χ) ^ 2 ∂F.law a t)
        + C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U * √(∫ χ, X χ ^ 2 ∂F.law a t)) * √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) := by
  have := A.pr
  set μ := F.law a t with hμ
  set Ty := sh_Typ (F.par a) (F.m a) M (F.g a) with hTy
  have mT : MeasurableSet Tyᶜ := (sh_Typ_ok (F.par a) (F.m a) M (F.g a)).1.measurableSet.compl
  set P := μ.real Tyᶜ with hP'
  set Z : F.Fld a → ℝ := fun χ => ∑ x, β x * χ x with hZ
  set Y : F.Fld a → ℝ := fun χ => ∑ x, h x * χ x with hY
  have pY : smc_Po Y := smc_Po.lin h
  have pZ : smc_Po Z := smc_Po.lin β
  have Z1 : ContDiff ℝ 1 (F.Z1 a t) := H.smooth.of_le (by norm_cast)
  have Θ1 : ContDiff ℝ 1 Θ := hΘ.smooth.of_le (by norm_cast)
  have cΘ := Θ1.continuous
  have ci : ∀ {f : F.Fld a → ℝ}, Continuous f → HasCompactSupport f → Integrable f μ := fun hf hc => sh1_coarse_int Z1.continuous hf hc
  obtain ⟨c, hc⟩ := H.log_eq
  have main := sh1_score_cut hK H.pos Z1 Θ1 hΘ.comp dX U
  change ∫ χ, (χ ⬝ᵥ (F.C1 a)⁻¹.mulVec U) * (X χ * Θ χ) ∂μ = ∫ χ, fderiv ℝ X χ U * Θ χ ∂μ + ∫ χ, X χ * fderiv ℝ Θ χ U ∂μ + ∫ χ, X χ * Θ χ * (fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ) ∂μ at main
  have e1 : ∀ χ : F.Fld a, (χ ⬝ᵥ (F.C1 a)⁻¹.mulVec U) * (X χ * Θ χ) = Y χ * (X χ * Θ χ) := fun χ => by
    have : χ ⬝ᵥ (F.C1 a)⁻¹.mulVec U = Y χ := by rw [hY]; unfold dotProduct; exact sum_congr rfl fun y _ => by rw [hU]; ring
    rw [this]
  simp only [e1, fX] at main
  have aΘ : ∀ χ, |Θ χ| ≤ 1 := fun χ => abs_le.2 ⟨by linarith [hΘ.nn χ], hΘ.le χ⟩
  have bd : ∀ {f : F.Fld a → ℝ}, smc_Po f → Integrable (fun χ => f χ * Θ χ) μ := fun hf => ci (hf.1.mul cΘ) hΘ.comp.mul_left
  set W : F.Fld a → ℝ := fun χ => X χ * Θ χ * (fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ) with hW
  have iW : Integrable W μ := by
    have c1 : Continuous fun χ => fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ := ((Z1.continuous_fderiv one_ne_zero).clm_apply continuous_const).div Z1.continuous fun χ => (H.pos χ).ne'
    exact ci ((pX.1.mul cΘ).mul c1) (hΘ.comp.mul_left.mul_right)
  have i4 : Integrable (fun χ => |X χ|) μ := pX.abs.int A
  have b4 : |∫ χ, (W χ + (X χ * (Z χ - Y χ + Pq χ)) * Θ χ) ∂μ| ≤ ε * ∫ χ, |X χ| ∂μ := by
    refine (smb_absint (i4.const_mul ε) fun χ => ?_).trans (by rw [integral_const_mul])
    by_cases h0 : Θ χ = 0
    · simp only [hW, h0, mul_zero, zero_mul, add_zero, abs_zero]; exact mul_nonneg ε0 (abs_nonneg _)
    have hχ := sΘ (subset_tsupport Θ h0)
    have U4 := (sh_Typ_ok (F.par a) (F.m a) (4 * M) (F.g a)).1.mem_nhds hχ
    have d : fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ = fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ U := by
      have h1 : fderiv ℝ (fun χ => Real.log (F.Z1 a t χ)) χ = (F.Z1 a t χ)⁻¹ • fderiv ℝ (F.Z1 a t) χ := fderiv.log (Z1.differentiable one_ne_zero χ) (H.pos χ).ne'
      have h2 : (fun χ => Real.log (F.Z1 a t χ)) =ᶠ[𝓝 χ] fun χ => c + (-sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) := by
        filter_upwards [U4] with ψ hψ
        refine (hc ψ hψ).trans ?_
        unfold sh_Q sh_EE; ring
      have h3 := h2.fderiv_eq (𝕜 := ℝ)
      rw [h1, fderiv_const_add] at h3
      rw [← h3]; simp [div_eq_inv_mul]
    have h1 := hf χ hχ
    simp only [hW]
    rw [d]
    set ℓ : ℝ := (fderiv ℝ (fun χ : F.Fld a => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ) U
    have e5 : ∑ x, (β x - h x) * χ x = Z χ - Y χ := by
      simp only [hY, hZ, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [e5] at h1
    have e6 : X χ * Θ χ * ℓ + X χ * (Z χ - Y χ + Pq χ) * Θ χ = X χ * Θ χ * (ℓ + (Z χ - Y χ) + Pq χ) := by ring
    rw [e6, abs_mul, abs_mul]
    calc _ ≤ |X χ| * 1 * ε := mul_le_mul (mul_le_mul_of_nonneg_left (aΘ χ) (abs_nonneg _)) h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have iY := bd (pX.mul pY)
  have iZ := bd (pX.mul pZ)
  have iP := bd (pX.mul hP)
  have split : ∫ χ, (W χ + (X χ * (Z χ - Y χ + Pq χ)) * Θ χ) ∂μ = ∫ χ, W χ ∂μ + ∫ χ, X χ * Z χ * Θ χ ∂μ - ∫ χ, X χ * Y χ * Θ χ ∂μ + ∫ χ, X χ * Pq χ * Θ χ ∂μ := by
    have : (fun χ => W χ + (X χ * (Z χ - Y χ + Pq χ)) * Θ χ) = fun χ => W χ + X χ * Z χ * Θ χ - X χ * Y χ * Θ χ + X χ * Pq χ * Θ χ := by funext χ; ring
    have a1 : Integrable (fun χ => W χ + X χ * Z χ * Θ χ) μ := iW.add iZ
    have a2 : Integrable (fun χ => W χ + X χ * Z χ * Θ χ - X χ * Y χ * Θ χ) μ := a1.sub iY
    rw [this, integral_add a2 iP, integral_sub a1 iY, integral_add iW iZ]
  have eY : ∫ χ, X χ * Y χ * Θ χ ∂μ = ∫ χ, Y χ * (X χ * Θ χ) ∂μ := integral_congr_ae (ae_of_all _ fun χ => by ring)
  have b3' : ∫ χ, |X χ| * (Tyᶜ).indicator (1 : F.Fld a → ℝ) χ ∂μ ≤ √(∫ χ, X χ ^ 2 ∂μ) * √P := by
    have h := smc_tail A pX.abs (w := (Tyᶜ).indicator (1 : F.Fld a → ℝ)) (T := Tyᶜ) ((measurable_one.indicator mT).aestronglyMeasurable) mT (fun χ => by
      by_cases hχ : χ ∈ Tyᶜ
      · rw [Set.indicator_of_mem hχ]; simp
      · rw [Set.indicator_of_notMem hχ]; simp) fun χ hχ => Set.indicator_of_notMem hχ _
    simp only [sq_abs] at h
    exact (le_abs_self _).trans h
  have j3 : Integrable (fun χ => |X χ| * (Tyᶜ).indicator (1 : F.Fld a → ℝ) χ) μ := by
    have : (fun χ => |X χ| * (Tyᶜ).indicator (1 : F.Fld a → ℝ) χ) = (Tyᶜ).indicator fun χ => |X χ| := by
      funext χ
      by_cases hχ : χ ∈ Tyᶜ
      · rw [Set.indicator_of_mem hχ, Set.indicator_of_mem hχ]; simp
      · rw [Set.indicator_of_notMem hχ, Set.indicator_of_notMem hχ]; simp
    rw [this]; exact i4.indicator mT
  have b3 : |∫ χ, X χ * fderiv ℝ Θ χ U ∂μ| ≤ C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U * (√(∫ χ, X χ ^ 2 ∂μ) * √P) := by
    have p0 : 0 ≤ C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U := mul_nonneg C0 (apply_nonneg _ _)
    refine (smb_absint (j3.const_mul (C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U)) fun χ => ?_).trans ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left b3' p0))
    rw [abs_mul]
    by_cases hχ : χ ∈ Ty
    · rw [hΘ.d0 χ U (le_of_lt hχ), abs_zero, mul_zero, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hχ)]; simp
    · have : (Tyᶜ).indicator (1 : F.Fld a → ℝ) χ = 1 := Set.indicator_of_mem (s := Tyᶜ) hχ 1
      rw [this, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hΘ.d χ U) (abs_nonneg _)
  have drop : ∀ {f : F.Fld a → ℝ}, smc_Po f → |∫ χ, f χ ∂μ - ∫ χ, f χ * Θ χ ∂μ| ≤ √(∫ χ, f χ ^ 2 ∂μ) * √P := fun {f} hf => by
    rw [← integral_sub (hf.int A) (bd hf)]
    have : (fun χ => f χ - f χ * Θ χ) = fun χ => f χ * (1 - Θ χ) := by funext χ; ring
    rw [this]
    refine smc_tail (w := fun χ => 1 - Θ χ) A hf (continuous_const.sub cΘ).aestronglyMeasurable mT (fun χ => abs_le.2 ⟨by linarith [hΘ.le χ], by linarith [hΘ.nn χ]⟩) fun χ hχ => ?_
    rw [oΘ χ (Set.notMem_compl_iff.1 hχ), sub_self]
  have b5 := drop (pX.mul pZ)
  have b6 := drop (pX.mul hP)
  have b7 := drop pD
  rw [split, eY, main] at b4
  have := abs_le.1 b3; have := abs_le.1 b4; have := abs_le.1 b5; have := abs_le.1 b6; have := abs_le.1 b7
  have eW : ∫ χ, X χ * Θ χ * (fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ) ∂μ = ∫ χ, W χ ∂μ := rfl
  rw [eW] at *
  rw [abs_le]; constructor <;> linarith
end Rg
