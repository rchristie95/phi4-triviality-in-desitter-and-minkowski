import FixedCoupling.RgSmbB5
/-!
# P5, part 6: the reduction of the cube, all terms by absolute values on typical fields: `smb_St.redL`
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k N : ℕ} {C M ρ zb : ℝ} {J u : F.Site a → F.Site a → ℝ} {Θ : F.Fld a → ℝ} {ℓ : F.Site a → F.Fld a → ℝ}
namespace smb_St
variable (W : smb_St F a t k N C M ρ J u Θ ℓ zb)
include W

/-- The factor of `Φ` without vertex. -/
lemma nvle {χ : F.Fld a} (hχ : χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a)) (x : F.Site a) :
    |(3 * (u x x - F.C1 a 0 0) + ∑ y, J x y * u x y) * χ x + 2 * (∑ y, J x y * u x y) * ∑ y, J x y * χ y| ≤ 90000 * C ^ 4 * (1 / ρ ^ 2 * (sh_u (4 * M) (F.g a) / smb_s F a)) := by
  have U1 := W.U1; have s1 := W.s1'; have C1 := W.C1; have ρ1 := W.ρ1
  set A := sh_u (4 * M) (F.g a) / smb_s F a with hA
  have A0 : 0 < A := by positivity
  have h1 := smb_Typ_le (by linarith) W.s1 hχ x
  have h2 := W.Yle hχ x
  have h3 := W.H.uc x
  have h4 := W.H.ju W.s1 x
  set j := ∑ y, J x y * u x y
  set Y := ∑ y, J x y * χ y
  set r := 1 / ρ ^ 2 with hr
  have r0 : 0 < r := by positivity
  have h3 : |u x x - F.C1 a 0 0| ≤ C * r := h3.trans (le_of_eq (by rw [hr]; ring))
  have h4 : |j| ≤ 16000 * C ^ 4 * r := h4.trans (le_of_eq (by rw [hr]; ring))
  have C4 : C ≤ C ^ 4 := le_self_pow₀ C1 (by norm_num)
  calc _ ≤ (3 * |u x x - F.C1 a 0 0| + |j|) * |χ x| + 2 * |j| * |Y| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_eq (by rw [abs_mul, abs_mul, abs_two])))
        rw [abs_mul]; refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (le_of_eq (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]))) (abs_nonneg _)
    _ ≤ (3 * (C * r) + 16000 * C ^ 4 * r) * A + 2 * (16000 * C ^ 4 * r) * (2 * A) := by gcongr
    _ = (3 * C + 80000 * C ^ 4) * (r * A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- `D log Z₁` on typical fields. -/
lemma ℓle {χ : F.Fld a} (hχ : χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a)) (x : F.Site a) :
    |ℓ x χ| ≤ 70000 * C ^ 4 * sh_u (4 * M) (F.g a) ^ (N + 3) / smb_s F a * (F.G a * ρ ^ 2 / (smb_s F a : ℝ) ^ 2 + F.g a + (a * ρ) ^ 2 * (F.g a + F.th a x)) := by
  have U1 := W.U1; have s1 := W.s1'; have C1 := W.C1; have g0 := W.Z.g0; have G0 := W.G0; have t0 := W.th0 x
  have h4 := W.f4le hχ x
  have h2 := W.f2le hχ x
  have hf := W.frc x χ hχ
  set U := sh_u (4 * M) (F.g a)
  set s : ℝ := (smb_s F a : ℝ)
  have s0 : 0 < s := by linarith
  have U3 : U ^ 3 ≤ U ^ (N + 3) := pow_le_pow_right₀ U1 (by omega)
  have Ua : U ≤ U ^ (N + 3) := le_self_pow₀ U1 (by omega)
  have Ub : U * U ^ N ≤ U ^ (N + 3) := by rw [← pow_succ']; exact pow_le_pow_right₀ U1 (by omega)
  have C42 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ C1 (by norm_num)
  have C41 : C ≤ C ^ 4 := le_self_pow₀ C1 (by norm_num)
  have e : ℓ x χ = (ℓ x χ + smb_f4 F a u x χ - smb_f2 F a zb u x χ) - smb_f4 F a u x χ + smb_f2 F a zb u x χ := by ring
  set T := (a * ρ) ^ 2 * (F.g a + F.th a x)
  have T0 : 0 ≤ T := by positivity
  rw [e]
  calc _ ≤ U / s * (C * U ^ N) * T + 64000 * C ^ 4 * (F.G a * (U / s) ^ 3 * ρ ^ 2) + C ^ 2 * (F.g a * (U / s)) :=
        (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hf h4)) h2)
    _ = C * (U * U ^ N) / s * T + 64000 * C ^ 4 * U ^ 3 / s * (F.G a * ρ ^ 2 / s ^ 2) + C ^ 2 * U / s * F.g a := by field_simp
    _ ≤ 70000 * C ^ 4 * U ^ (N + 3) / s * T + 70000 * C ^ 4 * U ^ (N + 3) / s * (F.G a * ρ ^ 2 / s ^ 2) + 70000 * C ^ 4 * U ^ (N + 3) / s * F.g a := by
        have c4 : 0 < C ^ 4 := by positivity
        gcongr <;> nlinarith
    _ = _ := by ring

/-- **The reduction with the cut-off, by absolute values.** -/
theorem redL (x : F.Site a) {Φ : F.Fld a → ℝ} (hΦ : ContDiff ℝ 1 Φ) (i0 : Integrable Φ (F.law a t)) (i1 : Integrable (fun χ => fderiv ℝ Φ χ (u x)) (F.law a t)) :
    |∫ χ, (χ x ^ 3 - 3 * F.C1 a 0 0 * χ x - (∑ y, J x y * χ y) ^ 3) * (Φ χ * Θ χ) ∂F.law a t| ≤
      600000 * C ^ 5 * sh_u (4 * M) (F.g a) ^ (N + 5) * ((1 / (ρ ^ 2 * smb_s F a) + 1 / (smb_s F a : ℝ) ^ 3 * (F.G a * ρ ^ 2 / (smb_s F a : ℝ) ^ 2 + F.g a + (a * ρ) ^ 2 * (F.g a + F.th a x))) * ∫ χ, |Φ χ| ∂F.law a t
        + 1 / (smb_s F a : ℝ) ^ 2 * ∫ χ, |fderiv ℝ Φ χ (u x)| ∂F.law a t + 1 / (smb_s F a : ℝ) ^ 3 * ∫ χ, |Φ χ| * (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ.indicator 1 χ ∂F.law a t) := by
  have := W.A.pr
  have U1 := W.U1; have s1 := W.s1'; have C1 := W.C1; have g0 := W.Z.g0; have G0 := W.G0; have t0 := W.th0 x; have ρ1 := W.ρ1
  have mT : MeasurableSet (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ := (sh_Typ_ok (F.par a) (F.m a) M (F.g a)).1.measurableSet.compl
  set I := (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ.indicator (1 : F.Fld a → ℝ) with hI
  set U := sh_u (4 * M) (F.g a)
  set s : ℝ := (smb_s F a : ℝ)
  set T := F.G a * ρ ^ 2 / s ^ 2 + F.g a + (a * ρ) ^ 2 * (F.g a + F.th a x)
  have T0 : 0 ≤ T := by positivity
  have s0 : 0 < s := by linarith
  have aΘ : ∀ χ, |Θ χ| ≤ 1 := fun χ => by rw [abs_of_nonneg (W.Θ0 χ)]; exact W.Θ1 χ
  set c := 600000 * C ^ 5 * U ^ (N + 5) with hc
  have c0 : 0 < c := by positivity
  have UU : ∀ n ≤ N + 5, U ^ n ≤ U ^ (N + 5) := fun n hn => pow_le_pow_right₀ U1 hn
  have CC : ∀ n ≤ 5, C ^ n ≤ C ^ 5 := fun n hn => pow_le_pow_right₀ C1 hn
  have I0 : ∀ χ, 0 ≤ I χ := fun χ => Set.indicator_nonneg (fun _ _ => zero_le_one) χ
  have iI : Integrable (fun χ => |Φ χ| * I χ) (F.law a t) := by
    refine i0.abs.mono (i0.abs.1.mul (measurable_one.indicator mT).aestronglyMeasurable) (ae_of_all _ fun χ => ?_)
    rw [norm_mul]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rcases smb_01 (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ χ with h | h <;> rw [hI, h] <;> norm_num
  -- the four terms
  have b1 : |∫ χ, ((3 * (u x x - F.C1 a 0 0) + ∑ y, J x y * u x y) * χ x + 2 * (∑ y, J x y * u x y) * ∑ y, J x y * χ y) * (Φ χ * Θ χ) ∂F.law a t| ≤ c * (1 / (ρ ^ 2 * s)) * ∫ χ, |Φ χ| ∂F.law a t := by
    refine (smb_absint (i0.abs.const_mul (c * (1 / (ρ ^ 2 * s)))) fun χ => ?_).trans_eq (integral_const_mul _ _)
    by_cases h0 : Θ χ = 0
    · rw [h0, mul_zero, mul_zero, abs_zero]; positivity
    have h := W.nvle (W.Θs χ h0) x
    rw [abs_mul, abs_mul]
    calc _ ≤ 90000 * C ^ 4 * (1 / ρ ^ 2 * (U / s)) * (|Φ χ| * 1) := by gcongr; exact aΘ χ
      _ = 90000 * C ^ 4 * U ^ 1 * (1 / (ρ ^ 2 * s)) * |Φ χ| := by field_simp
      _ ≤ 600000 * C ^ 5 * U ^ (N + 5) * (1 / (ρ ^ 2 * s)) * |Φ χ| := by gcongr <;> first | exact U1 | exact C1 | omega | norm_num
      _ = _ := by rw [hc]
  have b2 : |∫ χ, smb_qq (J x) x (u x x) χ * (fderiv ℝ Φ χ (u x) * Θ χ) ∂F.law a t| ≤ c * (1 / s ^ 2) * ∫ χ, |fderiv ℝ Φ χ (u x)| ∂F.law a t := by
    refine (smb_absint (i1.abs.const_mul (c * (1 / s ^ 2))) fun χ => ?_).trans_eq (integral_const_mul _ _)
    by_cases h0 : Θ χ = 0
    · rw [h0, mul_zero, mul_zero, abs_zero]; positivity
    have h := W.qle (W.Θs χ h0) x
    rw [abs_mul, abs_mul]
    calc _ ≤ 8 * C * (U / s) ^ 2 * (|fderiv ℝ Φ χ (u x)| * 1) := by gcongr; exact aΘ χ
      _ = 8 * C ^ 1 * U ^ 2 * (1 / s ^ 2) * |fderiv ℝ Φ χ (u x)| := by field_simp
      _ ≤ 600000 * C ^ 5 * U ^ (N + 5) * (1 / s ^ 2) * |fderiv ℝ Φ χ (u x)| := by gcongr <;> first | exact U1 | exact C1 | omega | norm_num
      _ = _ := by rw [hc]
  have b3 : |∫ χ, smb_qq (J x) x (u x x) χ * (Φ χ * fderiv ℝ Θ χ (u x)) ∂F.law a t| ≤ c * (1 / s ^ 3) * ∫ χ, |Φ χ| * I χ ∂F.law a t := by
    refine (smb_absint (iI.const_mul (c * (1 / s ^ 3))) fun χ => ?_).trans_eq (integral_const_mul _ _)
    by_cases h0 : fderiv ℝ Θ χ (u x) = 0
    · rw [h0, mul_zero, mul_zero, abs_zero]; have := I0 χ; positivity
    have h := W.qle (W.Θds x χ h0) x
    have hI1 : I χ = 1 := Set.indicator_of_mem (s := (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) (fun hh => h0 (W.Θd0 x χ hh)) 1
    rw [abs_mul, abs_mul, hI1, mul_one]
    calc _ ≤ 8 * C * (U / s) ^ 2 * (|Φ χ| * (C / s)) := by gcongr; exact W.Θd x χ
      _ = 8 * C ^ 2 * U ^ 2 * (1 / s ^ 3) * |Φ χ| := by field_simp
      _ ≤ 600000 * C ^ 5 * U ^ (N + 5) * (1 / s ^ 3) * |Φ χ| := by gcongr <;> first | exact U1 | exact C1 | omega | norm_num
      _ = _ := by rw [hc]
  have b4 : |∫ χ, smb_qq (J x) x (u x x) χ * (Φ χ * Θ χ) * ℓ x χ ∂F.law a t| ≤ c * (1 / s ^ 3 * T) * ∫ χ, |Φ χ| ∂F.law a t := by
    refine (smb_absint (i0.abs.const_mul (c * (1 / s ^ 3 * T))) fun χ => ?_).trans_eq (integral_const_mul _ _)
    by_cases h0 : Θ χ = 0
    · rw [h0, mul_zero, mul_zero, zero_mul, abs_zero]; positivity
    have h := W.qle (W.Θs χ h0) x
    have h' := W.ℓle (W.Θs χ h0) x
    rw [abs_mul, abs_mul, abs_mul]
    calc _ ≤ 8 * C * (U / s) ^ 2 * (|Φ χ| * 1) * (70000 * C ^ 4 * U ^ (N + 3) / s * T) := by gcongr; exact aΘ χ
      _ = 560000 * C ^ 5 * U ^ (N + 5) * (1 / s ^ 3 * T) * |Φ χ| := by field_simp; ring
      _ ≤ 600000 * C ^ 5 * U ^ (N + 5) * (1 / s ^ 3 * T) * |Φ χ| := by gcongr; norm_num
      _ = _ := by rw [hc]
  rw [W.core x hΦ]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)) b4).trans (le_of_eq ?_))
  ring
end smb_St
end Rg
