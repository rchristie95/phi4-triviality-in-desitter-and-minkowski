import FixedCoupling.RgSmcB1
/-!
# Prop. S, part B2: functions of polynomial growth; the score equation for `X = ∑ β χ` with the quartic term kept: `smc_score`
-/
open MeasureTheory Filter Topology Finset
open scoped Matrix
set_option linter.unusedVariables false
namespace Rg

/-- Continuous, of polynomial growth. -/
def smc_Po {V : Type*} [Fintype V] (f : (V → ℝ) → ℝ) : Prop := Continuous f ∧ ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ χ, |f χ| ≤ C * (1 + ‖χ‖) ^ n
namespace smc_Po
variable {V : Type*} [Fintype V] {f g : (V → ℝ) → ℝ}
lemma const (c : ℝ) : smc_Po fun _ : V → ℝ => c := ⟨continuous_const, |c|, 0, abs_nonneg _, fun _ => by simp⟩
lemma coord (x : V) : smc_Po fun χ : V → ℝ => χ x := ⟨continuous_apply x, 1, 1, zero_le_one, fun χ => by
  have := norm_le_pi_norm χ x; rw [Real.norm_eq_abs] at this; linarith⟩
lemma mul (hf : smc_Po f) (hg : smc_Po g) : smc_Po fun χ => f χ * g χ := by
  obtain ⟨c, C, n, C0, h⟩ := hf; obtain ⟨c', C', n', C0', h'⟩ := hg
  refine ⟨c.mul c', C * C', n + n', by positivity, fun χ => ?_⟩
  rw [abs_mul]
  calc _ ≤ (C * (1 + ‖χ‖) ^ n) * (C' * (1 + ‖χ‖) ^ n') := mul_le_mul (h χ) (h' χ) (abs_nonneg _) (by positivity)
    _ = _ := by ring
lemma add (hf : smc_Po f) (hg : smc_Po g) : smc_Po fun χ => f χ + g χ := by
  obtain ⟨c, C, n, C0, h⟩ := hf; obtain ⟨c', C', n', C0', h'⟩ := hg
  refine ⟨c.add c', C + C', n + n', by positivity, fun χ => ?_⟩
  have o : 1 ≤ 1 + ‖χ‖ := by linarith [norm_nonneg χ]
  have a1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ o (Nat.le_add_right n n')) C0
  have a2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ o (Nat.le_add_left n' n)) C0'
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]; linarith [h χ, h' χ]
lemma cmul (c : ℝ) (hf : smc_Po f) : smc_Po fun χ => c * f χ := (const c).mul hf
lemma sub (hf : smc_Po f) (hg : smc_Po g) : smc_Po fun χ => f χ - g χ := by
  have := hf.add (hg.cmul (-1)); simpa [sub_eq_add_neg] using this
lemma pow (hf : smc_Po f) : ∀ n : ℕ, smc_Po fun χ => f χ ^ n
  | 0 => by simpa using const (V := V) 1
  | n + 1 => by simpa [pow_succ] using (hf.pow n).mul hf
lemma abs (hf : smc_Po f) : smc_Po fun χ => |f χ| := by
  obtain ⟨c, C, n, C0, h⟩ := hf; exact ⟨c.abs, C, n, C0, fun χ => by rw [abs_abs]; exact h χ⟩
lemma sum {ι : Type*} (s : Finset ι) {F : ι → (V → ℝ) → ℝ} (h : ∀ i ∈ s, smc_Po (F i)) : smc_Po fun χ => ∑ i ∈ s, F i χ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (V := V) 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
lemma lin (h : V → ℝ) : smc_Po fun χ : V → ℝ => ∑ x, h x * χ x := sum _ fun x _ => (coord x).cmul _
end smc_Po

variable {F : sm_Fam} {a t : ℝ} {k : ℕ}
lemma smc_Po.int {f : F.Fld a → ℝ} (hf : smc_Po f) (A : smb_At F a t k) : Integrable f (F.law a t) := by
  have := A.pr
  obtain ⟨c, C, n, C0, h⟩ := hf
  refine Integrable.mono' (g := fun χ => C * (2 ^ n * (1 + ‖χ‖ ^ n))) ((((integrable_const (1 : ℝ)).add (A.mi n)).const_mul _).const_mul _) c.aestronglyMeasurable (ae_of_all _ fun χ => (h χ).trans (mul_le_mul_of_nonneg_left ?_ C0))
  have z := norm_nonneg χ
  rcases le_total ‖χ‖ 1 with q | q
  · calc _ ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg z n])
  · calc _ ≤ (2 * ‖χ‖) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = 2 ^ n * ‖χ‖ ^ n := mul_pow _ _ _
      _ ≤ _ := by gcongr; linarith

lemma smc_int5 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f1 f2 f3 f4 f5 : Ω → ℝ} (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) (h5 : Integrable f5 μ) :
    ∫ o, (f1 o + f2 o + f3 o - f4 o + f5 o) ∂μ = ∫ o, f1 o ∂μ + ∫ o, f2 o ∂μ + ∫ o, f3 o ∂μ - ∫ o, f4 o ∂μ + ∫ o, f5 o ∂μ := by
  have a1 : Integrable (fun o => f1 o + f2 o) μ := h1.add h2
  have a2 : Integrable (fun o => f1 o + f2 o + f3 o) μ := a1.add h3
  have a3 : Integrable (fun o => f1 o + f2 o + f3 o - f4 o) μ := a2.sub h4
  rw [integral_add a3 h5, integral_sub a2 h4, integral_add a1 h3, integral_add h1 h2]

/-- Leaving out an event. -/
lemma smc_tail (A : smb_At F a t k) {f w : F.Fld a → ℝ} (hf : smc_Po f) (mw : AEStronglyMeasurable w (F.law a t)) {T : Set (F.Fld a)} (hT : MeasurableSet T) (h1 : ∀ χ, |w χ| ≤ 1) (h0 : ∀ χ ∉ T, w χ = 0) :
    |∫ χ, f χ * w χ ∂F.law a t| ≤ √(∫ χ, f χ ^ 2 ∂F.law a t) * √((F.law a t).real T) := by
  have := A.pr
  have m : MemLp f 2 (F.law a t) := (memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable).2 ((hf.pow 2).int A)
  simpa using sh1_drop m mw hT zero_le_one h1 h0

/-- **The score equation with the quartic term.** -/
theorem smc_score (B : sm_Base F) (A : smb_At F a t k) (hK : (F.C1 a)⁻¹.IsSymm) {C C₀ M : ℝ} {V₀ : (F.par a).Pot} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ}
    (H : sh_LastStep' (F.par a) (F.m a) C (4 * M) (F.g a) V₀ (F.fl a t).1 (F.fl a t).2 QW Q3 EY) (C0 : 0 ≤ C₀) {Θ : F.Fld a → ℝ}
    (hΘ : sh1_Cut (sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a))) C₀ Θ) (oΘ : ∀ χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a), Θ χ = 1) (sΘ : tsupport Θ ⊆ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a))
    {β h e U : F.Site a → ℝ} (hU : ∀ y, (F.C1 a)⁻¹.mulVec U y = h y) {ε : ℝ} (ε0 : 0 ≤ ε) {Pq : F.Fld a → ℝ} (hP : smc_Po Pq)
    (hf : ∀ χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a), |fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ U
      + ∑ x, (β x + e x - h x) * χ x + Pq χ| ≤ ε) :
    smb_N F a t β ^ 2 ≤ smb_N F a t β * (smb_N F a t e + ε + C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U * √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ))
      + |∑ y, β y * U y| + (√3 * F.GGk a t β β + √(∫ χ, ((∑ x, β x * χ x) * Pq χ) ^ 2 ∂F.law a t)) * √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ)
      + |∫ χ, (∑ x, β x * χ x) * Pq χ ∂F.law a t| := by
  have := A.pr
  set μ := F.law a t with hμ
  set Ty := sh_Typ (F.par a) (F.m a) M (F.g a) with hTy
  have mT : MeasurableSet Tyᶜ := (sh_Typ_ok (F.par a) (F.m a) M (F.g a)).1.measurableSet.compl
  set P := μ.real Tyᶜ with hP'
  set X : F.Fld a → ℝ := fun χ => ∑ x, β x * χ x with hX
  set Y : F.Fld a → ℝ := fun χ => ∑ x, h x * χ x with hY
  set Z : F.Fld a → ℝ := fun χ => ∑ x, e x * χ x with hZ
  have pX : smc_Po X := smc_Po.lin β
  have pY : smc_Po Y := smc_Po.lin h
  have pZ : smc_Po Z := smc_Po.lin e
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
  have e1 : ∀ χ : F.Fld a, (χ ⬝ᵥ (F.C1 a)⁻¹.mulVec U) * (X χ * Θ χ) = Y χ * (X χ * Θ χ) := fun χ => by
    have : χ ⬝ᵥ (F.C1 a)⁻¹.mulVec U = Y χ := by rw [hY]; unfold dotProduct; exact sum_congr rfl fun y _ => by rw [hU]; ring
    rw [this]
  simp only [e1] at main
  have aΘ : ∀ χ, |Θ χ| ≤ 1 := fun χ => abs_le.2 ⟨by linarith [hΘ.nn χ], hΘ.le χ⟩
  have bd : ∀ {f : F.Fld a → ℝ}, smc_Po f → Integrable (fun χ => f χ * Θ χ) μ := fun hf => ci (hf.1.mul cΘ) hΘ.comp.mul_left
  -- the difference `h - β - e - (∂ log Z + P)` is small
  set W : F.Fld a → ℝ := fun χ => X χ * Θ χ * (fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ) with hW
  have iW : Integrable W μ := by
    have c1 : Continuous fun χ => fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ := ((Z1.continuous_fderiv one_ne_zero).clm_apply continuous_const).div Z1.continuous fun χ => (H.pos χ).ne'
    exact ci ((pX.1.mul cΘ).mul c1) (hΘ.comp.mul_left.mul_right)
  have i4 : Integrable (fun χ => |X χ|) μ := pX.abs.int A
  have b4' : ∫ χ, |X χ| ∂μ ≤ smb_N F a t β := by
    have := (A.ind β (T := Set.univ) MeasurableSet.univ).2
    simpa using this
  have b4 : |∫ χ, (W χ + (X χ * (X χ + Z χ - Y χ + Pq χ)) * Θ χ) ∂μ| ≤ ε * smb_N F a t β := by
    refine (smb_absint (i4.const_mul ε) fun χ => ?_).trans (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left b4' ε0)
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
    have e5 : ∑ x, (β x + e x - h x) * χ x = X χ + Z χ - Y χ := by
      simp only [hX, hY, hZ, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [e5] at h1
    have e6 : X χ * Θ χ * ℓ + X χ * (X χ + Z χ - Y χ + Pq χ) * Θ χ = X χ * Θ χ * (ℓ + (X χ + Z χ - Y χ) + Pq χ) := by ring
    rw [e6, abs_mul, abs_mul]
    calc _ ≤ |X χ| * 1 * ε := mul_le_mul (mul_le_mul_of_nonneg_left (aΘ χ) (abs_nonneg _)) h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have iY := bd (pX.mul pY)
  have iZ := bd (pX.mul pZ)
  have iP := bd (pX.mul hP)
  have iX := bd (pX.mul pX)
  have split : ∫ χ, (W χ + (X χ * (X χ + Z χ - Y χ + Pq χ)) * Θ χ) ∂μ = ∫ χ, W χ ∂μ + ∫ χ, X χ * X χ * Θ χ ∂μ + ∫ χ, X χ * Z χ * Θ χ ∂μ - ∫ χ, X χ * Y χ * Θ χ ∂μ + ∫ χ, X χ * Pq χ * Θ χ ∂μ := by
    have : (fun χ => W χ + (X χ * (X χ + Z χ - Y χ + Pq χ)) * Θ χ) = fun χ => W χ + X χ * X χ * Θ χ + X χ * Z χ * Θ χ - X χ * Y χ * Θ χ + X χ * Pq χ * Θ χ := by funext χ; ring
    rw [this]; exact smc_int5 iW iX iZ iY iP
  have eY : ∫ χ, X χ * Y χ * Θ χ ∂μ = ∫ χ, Y χ * (X χ * Θ χ) ∂μ := integral_congr_ae (ae_of_all _ fun χ => by ring)
  have b1 : |∫ χ, X χ * Z χ * Θ χ ∂μ| ≤ smb_N F a t β * smb_N F a t e := by
    refine (smb_absint (A.lint2 β e).abs fun χ => ?_).trans (A.cs β e)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (aΘ χ)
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
  -- the atypical part
  have drop : ∀ {f : F.Fld a → ℝ}, smc_Po f → |∫ χ, f χ ∂μ - ∫ χ, f χ * Θ χ ∂μ| ≤ √(∫ χ, f χ ^ 2 ∂μ) * √P := fun {f} hf => by
    rw [← integral_sub (hf.int A) (bd hf)]
    have : (fun χ => f χ - f χ * Θ χ) = fun χ => f χ * (1 - Θ χ) := by funext χ; ring
    rw [this]
    refine smc_tail (w := fun χ => 1 - Θ χ) A hf (continuous_const.sub cΘ).aestronglyMeasurable mT (fun χ => abs_le.2 ⟨by linarith [hΘ.le χ], by linarith [hΘ.nn χ]⟩) fun χ hχ => ?_
    rw [oΘ χ (Set.notMem_compl_iff.1 hχ), sub_self]
  have b5 := drop (pX.mul pX)
  have b6 := drop (pX.mul hP)
  have q5 : √(∫ χ, (X χ * X χ) ^ 2 ∂μ) ≤ √3 * F.GGk a t β β := by
    have nm := A.nm β 2
    norm_num [Nat.doubleFactorial] at nm
    have G0 : 0 ≤ F.GGk a t β β := smb_GGk_nn B (by linarith [A.O.r1]) β β
    rw [← Real.sqrt_sq G0, ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt (le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun χ => ?_))) nm)
    change (X χ * X χ) ^ 2 = X χ ^ 4; ring
  have b5' := b5.trans (mul_le_mul_of_nonneg_right q5 (Real.sqrt_nonneg _))
  have e6 : smb_N F a t β ^ 2 = ∫ χ, X χ * X χ ∂μ := (smb_N_sq β).trans (integral_congr_ae (ae_of_all _ fun χ => sq _))
  rw [split, eY, main] at b4
  have := abs_le.1 b1; have := abs_le.1 b2; have := abs_le.1 b3; have := abs_le.1 b4; have := abs_le.1 b5'; have := abs_le.1 b6
  have := neg_abs_le (∫ χ, X χ * Pq χ ∂μ)
  rw [e6]
  set q1 := ∫ χ, X χ * X χ ∂μ
  set q2 := |∫ χ, X χ * Pq χ ∂μ|
  have eW : ∫ χ, X χ * Θ χ * (fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ) ∂μ = ∫ χ, W χ ∂μ := rfl
  rw [eW] at *
  linarith
end Rg
