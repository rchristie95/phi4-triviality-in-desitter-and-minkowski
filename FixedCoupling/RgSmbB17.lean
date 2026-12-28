import FixedCoupling.RgSmbB16
import FixedCoupling.RgSmbB11
/-!
# P5, part 17: the reduction for `Φ = X^{2m+1}` at one place: `smb_perx`
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k N : ℕ} {c C M ρ zb β : ℝ} {J u : F.Site a → F.Site a → ℝ} {Θ : F.Fld a → ℝ} {ℓ : F.Site a → F.Fld a → ℝ} {T : Set (F.Fld a)}

/-- Absolute moments of `X`, on a set. -/
lemma smb_Cx.XD (W : smb_Cx F a t k c C β J u T Θ) (D : ℕ) {S : Set (F.Fld a)} (hS : MeasurableSet S) :
    Integrable (fun χ => |F.lin a (F.O3 a) χ ^ D| * S.indicator 1 χ) (F.law a t) ∧ ∫ χ, |F.lin a (F.O3 a) χ ^ D| * S.indicator 1 χ ∂F.law a t ≤ β ^ D * (smb_c9 D * √((F.law a t).real S)) := by
  have β0 : 0 < β := by linarith [W.β1]
  have I0 : ∀ χ, 0 ≤ S.indicator (1 : F.Fld a → ℝ) χ := fun χ => Set.indicator_nonneg (fun _ _ => zero_le_one) χ
  obtain ⟨h1, h2⟩ := smb_new_sm (n := 0) (D := D) W.B W.A W.hD W.H (by norm_num) (h := fun i => i.elim0) (hX := fun z => β⁻¹ * smb_hX F a z) (fun i => i.elim0) W.X1 hS
  have e : ∀ χ, |F.lin a (F.O3 a) χ ^ D| * S.indicator 1 χ = β ^ D * |(∏ i : Fin 0, ∑ x, (fun i : Fin 0 => (i.elim0 : F.Site a → ℝ)) i x * χ x) * (∑ x, β⁻¹ * smb_hX F a x * χ x) ^ D * S.indicator 1 χ| := fun χ => by
    rw [W.XX, mul_pow, abs_mul, abs_mul, abs_of_nonneg (I0 χ), abs_of_pos (by positivity : 0 < β ^ D)]
    simp [smb_Xh]; ring
  simp only [e]
  exact ⟨h1.const_mul _, by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h2 (by positivity)⟩

lemma smb_Cx.XE (W : smb_Cx F a t k c C β J u T Θ) (D : ℕ) : ∫ χ, |F.lin a (F.O3 a) χ ^ D| ∂F.law a t ≤ β ^ D * smb_c9 D := by
  have := W.A.pr
  simpa using (W.XD D MeasurableSet.univ).2

/-- The gradient kernel. -/
noncomputable def smb_Lu (F : sm_Fam) (a : ℝ) (u : F.Site a → F.Site a → ℝ) (x y : F.Site a) : ℝ := ∑ μ : Fin 4, st_L μ (u x) y

/-- **The reduction at one place.** -/
theorem smb_perx (S : smb_St F a t k N C M ρ J u Θ ℓ zb) (W : smb_Cx F a t k c C β J u (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ Θ) (m : ℕ) (x : F.Site a) :
    |∫ χ, smb_cb F a J x χ * (F.lin a (F.O3 a) χ ^ (2 * m + 1) * Θ χ) ∂F.law a t| ≤
      β ^ (2 * m + 1) * (smb_α F a c * (50000 * C ^ 4 / ρ ^ 2 * smb_Bd F a t c β J (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ (2 * m + 1) x x)
        + ∑ y, F.G a * |u x y| * (smb_α F a c ^ 5 * (16 * C ^ 2 * smb_Bd F a t c β J (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ (2 * m + 1) x y))
        + ∑ y, C * F.g a * |smb_Lu F a u x y| * (smb_α F a c ^ 3 * (4 * C * smb_Bd F a t c β J (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ (2 * m + 1) x y)))
      + 8 * C * (sh_u (4 * M) (F.g a) / smb_s F a) ^ 2 * ((2 * m + 1) * |F.lin a (F.O3 a) (u x)| * (β ^ (2 * m) * smb_c9 (2 * m)))
      + 8 * C * (sh_u (4 * M) (F.g a) / smb_s F a) ^ 2 * (C / smb_s F a) * (β ^ (2 * m + 1) * (smb_c9 (2 * m + 1) * √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ)))
      + 8 * C * (sh_u (4 * M) (F.g a) / smb_s F a) ^ 2 * (sh_u (4 * M) (F.g a) / smb_s F a * (C * sh_u (4 * M) (F.g a) ^ N) * ((a * ρ) ^ 2 * (F.g a + F.th a x))) * (β ^ (2 * m + 1) * smb_c9 (2 * m + 1)) := by
  have := S.A.pr
  have oD : Odd (2 * m + 1) := ⟨m, rfl⟩
  have C1 := S.C1; have ρ1 := S.ρ1; have G0 := S.G0; have g0 := S.Z.g0; have U1 := S.U1; have s1 := S.s1'; have t0 := S.th0 x
  have a0 := S.Z.a0
  have β0 : 0 < β := by linarith [W.β1]
  have α0 := W.α0
  set T := (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ with hT
  set D := 2 * m + 1 with hD
  set X : F.Fld a → ℝ := F.lin a (F.O3 a) with hX
  set A := sh_u (4 * M) (F.g a) / smb_s F a with hA
  have A0 : 0 < A := by positivity
  have pX : smb_pg X := smb_flin_pg _
  have cdX : ContDiff ℝ 1 X := by rw [hX]; unfold sm_Fam.lin; fun_prop
  have cdΦ : ContDiff ℝ 1 fun χ => X χ ^ D := cdX.pow D
  have aΘ : ∀ χ, |Θ χ| ≤ 1 := fun χ => by rw [abs_of_nonneg (S.Θ0 χ)]; exact S.Θ1 χ
  have dΦ : ∀ χ, fderiv ℝ (fun χ => X χ ^ D) χ (u x) = (2 * m + 1) * X χ ^ (2 * m) * F.lin a (F.O3 a) (u x) := fun χ => by
    have d1 : HasFDerivAt X (a ^ 3 • ∑ y, F.O3 a y • (ContinuousLinearMap.proj y : F.Fld a →L[ℝ] ℝ)) χ :=
      (HasFDerivAt.fun_sum fun y _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F.Site a => ℝ) y).hasFDerivAt.const_mul (F.O3 a y))).const_mul (a ^ 3)
    have : (a ^ 3 • ∑ y, F.O3 a y • (ContinuousLinearMap.proj y : F.Fld a →L[ℝ] ℝ)) (u x) = F.lin a (F.O3 a) (u x) := by unfold sm_Fam.lin; simp
    generalize (a ^ 3 • ∑ y, F.O3 a y • (ContinuousLinearMap.proj y : F.Fld a →L[ℝ] ℝ)) = V at d1 this
    rw [(d1.pow D).fderiv]
    rw [hD, Nat.add_sub_cancel]
    simp only [FunLike.coe_smul, Pi.smul_apply, this, smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have core := S.core x cdΦ
  set B : F.Site a → F.Site a → ℝ := smb_Bd F a t c β J T D with hB
  -- 1. the linear part
  have b1 : |∫ χ, ((3 * (u x x - F.C1 a 0 0) + ∑ y, J x y * u x y) * χ x + 2 * (∑ y, J x y * u x y) * ∑ y, J x y * χ y) * (X χ ^ D * Θ χ) ∂F.law a t| ≤ β ^ D * (smb_α F a c * (50000 * C ^ 4 / ρ ^ 2 * B x x)) := by
    refine (W.P1 oD x _ _).trans ?_
    have h3 := S.H.uc x
    have h4 := S.H.ju S.s1 x
    set j := ∑ y, J x y * u x y
    have C4 : C ≤ C ^ 4 := le_self_pow₀ C1 (by norm_num)
    have : |3 * (u x x - F.C1 a 0 0) + j| + |2 * j| ≤ 50000 * C ^ 4 / ρ ^ 2 := by
      calc _ ≤ 3 * (C / ρ ^ 2) + 16000 * C ^ 4 / ρ ^ 2 + 2 * (16000 * C ^ 4 / ρ ^ 2) := by
            refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ h4)) ?_
            · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; gcongr
            · rw [abs_mul, abs_two]; gcongr
        _ = (3 * C + 48000 * C ^ 4) / ρ ^ 2 := by ring
        _ ≤ _ := by gcongr; linarith
    have := W.Bd0 D x x
    gcongr
  -- 2. the derivative of `Φ`
  have ev : ∀ χ, X χ ^ (2 * m) = |X χ ^ (2 * m)| := fun χ => (abs_of_nonneg ((even_two_mul m).pow_nonneg _)).symm
  have b2 : |∫ χ, smb_qq (J x) x (u x x) χ * (fderiv ℝ (fun χ => X χ ^ D) χ (u x) * Θ χ) ∂F.law a t| ≤ 8 * C * A ^ 2 * ((2 * m + 1) * |F.lin a (F.O3 a) (u x)| * (β ^ (2 * m) * smb_c9 (2 * m))) := by
    have i := ((pX.pow (2 * m)).abs.int S.A).const_mul (8 * C * A ^ 2 * ((2 * m + 1) * |F.lin a (F.O3 a) (u x)|))
    refine (smb_absint i fun χ => ?_).trans ?_
    · by_cases h0 : Θ χ = 0
      · rw [h0, mul_zero, mul_zero, abs_zero]; positivity
      have h := S.qle (S.Θs χ h0) x
      rw [dΦ, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * m + 1)]
      calc _ ≤ 8 * C * A ^ 2 * ((2 * m + 1) * |X χ ^ (2 * m)| * |F.lin a (F.O3 a) (u x)| * 1) := by gcongr; exact aΘ χ
        _ = _ := by ring
    · rw [integral_const_mul]
      calc _ ≤ 8 * C * A ^ 2 * ((2 * m + 1) * |F.lin a (F.O3 a) (u x)|) * (β ^ (2 * m) * smb_c9 (2 * m)) := mul_le_mul_of_nonneg_left (W.XE (2 * m)) (by positivity)
        _ = _ := by ring
  -- 3. the derivative of `Θ`
  obtain ⟨iT, bT⟩ := W.XD D W.hT
  have b3 : |∫ χ, smb_qq (J x) x (u x x) χ * (X χ ^ D * fderiv ℝ Θ χ (u x)) ∂F.law a t| ≤ 8 * C * A ^ 2 * (C / smb_s F a) * (β ^ D * (smb_c9 D * √((F.law a t).real T))) := by
    refine (smb_absint (iT.const_mul (8 * C * A ^ 2 * (C / smb_s F a))) fun χ => ?_).trans ?_
    · by_cases h0 : fderiv ℝ Θ χ (u x) = 0
      · rw [h0, mul_zero, mul_zero, abs_zero]
        have : 0 ≤ T.indicator (1 : F.Fld a → ℝ) χ := Set.indicator_nonneg (fun _ _ => zero_le_one) χ
        positivity
      have h := S.qle (S.Θds x χ h0) x
      have hI1 : T.indicator (1 : F.Fld a → ℝ) χ = 1 := Set.indicator_of_mem (s := T) (fun hh => h0 (S.Θd0 x χ hh)) 1
      rw [abs_mul, abs_mul, hI1, mul_one]
      calc _ ≤ 8 * C * A ^ 2 * (|X χ ^ D| * (C / smb_s F a)) := by gcongr; exact S.Θd x χ
        _ = _ := by ring
    · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left bT (by positivity)
  -- 4. the force
  have pq : smb_pg fun χ => smb_qq (J x) x (u x x) χ := (((smb_pg.coord x).pow 2).add ((smb_pg.coord x).mul (smb_pg.lin (J x)))).add ((smb_pg.lin (J x)).pow 2) |>.sub (smb_pg.const _)
  have iℓ : Integrable (fun χ => smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * ℓ x χ) (F.law a t) := by
    refine (S.ℓi x (pq.mul (pX.pow D)).1).congr (ae_of_all _ fun χ => ?_); dsimp only; ring
  have e4 : ∀ χ, smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * smb_f4 F a u x χ = ∑ y, F.G a * u x y * (smb_qq (J x) x (u x x) χ * (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) * (X χ ^ D * Θ χ)) := fun χ => by
    unfold smb_f4; rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  have e2 : ∀ χ, smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * smb_f2 F a zb u x χ = ∑ y, zb * smb_Lu F a u x y * (smb_qq (J x) x (u x x) χ * χ y * (X χ ^ D * Θ χ)) := fun χ => by
    unfold smb_f2 smb_Lu; rw [← mul_assoc, mul_sum]; exact sum_congr rfl fun y _ => by ring
  have i4 : ∀ y ∈ (univ : Finset (F.Site a)), Integrable (fun χ => F.G a * u x y * (smb_qq (J x) x (u x x) χ * (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) * (X χ ^ D * Θ χ))) (F.law a t) := fun y _ => (W.P5 oD x y).1.const_mul _
  have i2 : ∀ y ∈ (univ : Finset (F.Site a)), Integrable (fun χ => zb * smb_Lu F a u x y * (smb_qq (J x) x (u x x) χ * χ y * (X χ ^ D * Θ χ))) (F.law a t) := fun y _ => (W.P3 oD x y).1.const_mul _
  have b4 : |∫ χ, smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * smb_f4 F a u x χ ∂F.law a t| ≤ β ^ D * ∑ y, F.G a * |u x y| * (smb_α F a c ^ 5 * (16 * C ^ 2 * B x y)) := by
    simp only [e4]
    rw [integral_finsetSum _ i4, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [integral_const_mul, abs_mul, abs_mul, abs_of_pos G0]
    calc _ ≤ F.G a * |u x y| * (β ^ D * (smb_α F a c ^ 5 * (16 * C ^ 2 * B x y))) := mul_le_mul_of_nonneg_left (W.P5 oD x y).2 (by positivity)
      _ = _ := by ring
  have b5 : |∫ χ, smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * smb_f2 F a zb u x χ ∂F.law a t| ≤ β ^ D * ∑ y, C * F.g a * |smb_Lu F a u x y| * (smb_α F a c ^ 3 * (4 * C * B x y)) := by
    simp only [e2]
    rw [integral_finsetSum _ i2, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [integral_const_mul, abs_mul, abs_mul]
    have b0 := W.Bd0 D x y
    calc _ ≤ C * F.g a * |smb_Lu F a u x y| * (β ^ D * (smb_α F a c ^ 3 * (4 * C * B x y))) := mul_le_mul (mul_le_mul_of_nonneg_right S.zbb (abs_nonneg _)) (W.P3 oD x y).2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  set er := A * (C * sh_u (4 * M) (F.g a) ^ N) * ((a * ρ) ^ 2 * (F.g a + F.th a x)) with her
  have er0 : 0 ≤ er := by positivity
  have j4 : Integrable (fun χ => smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * smb_f4 F a u x χ) (F.law a t) := by simp only [e4]; exact integrable_finsetSum _ i4
  have j2 : Integrable (fun χ => smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * smb_f2 F a zb u x χ) (F.law a t) := by simp only [e2]; exact integrable_finsetSum _ i2
  have b6 : |∫ χ, smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * (ℓ x χ + smb_f4 F a u x χ - smb_f2 F a zb u x χ) ∂F.law a t| ≤ 8 * C * A ^ 2 * er * (β ^ D * smb_c9 D) := by
    refine (smb_absint (((pX.pow D).abs.int S.A).const_mul (8 * C * A ^ 2 * er)) fun χ => ?_).trans ?_
    · by_cases h0 : Θ χ = 0
      · rw [h0, mul_zero, mul_zero, zero_mul, abs_zero]; positivity
      have h := S.qle (S.Θs χ h0) x
      have h' := S.frc x χ (S.Θs χ h0)
      rw [abs_mul, abs_mul, abs_mul]
      calc _ ≤ 8 * C * A ^ 2 * (|X χ ^ D| * 1) * er := by gcongr; exact aΘ χ
        _ = _ := by ring
    · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (W.XE D) (by positivity)
  have e6 : ∫ χ, smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * ℓ x χ ∂F.law a t = ∫ χ, smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * (ℓ x χ + smb_f4 F a u x χ - smb_f2 F a zb u x χ) ∂F.law a t
      - ∫ χ, smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * smb_f4 F a u x χ ∂F.law a t + ∫ χ, smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * smb_f2 F a zb u x χ ∂F.law a t := by
    have : ∀ χ, smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * (ℓ x χ + smb_f4 F a u x χ - smb_f2 F a zb u x χ) = smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * ℓ x χ + smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * smb_f4 F a u x χ - smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * smb_f2 F a zb u x χ := fun χ => by ring
    simp only [this]
    have j3 : Integrable (fun χ => smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * ℓ x χ + smb_qq (J x) x (u x x) χ * (X χ ^ D * Θ χ) * smb_f4 F a u x χ) (F.law a t) := iℓ.add j4
    rw [integral_sub j3 j2, integral_add iℓ j4]; ring
  rw [e6] at core
  change ∫ χ, smb_cb F a J x χ * (X χ ^ D * Θ χ) ∂F.law a t = _ at core
  rw [core]
  rw [abs_le] at b1 b2 b3 b4 b5 b6 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2]
end Rg
