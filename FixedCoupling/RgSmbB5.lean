import FixedCoupling.RgSmbB3
import FixedCoupling.RgSmbB4
/-!
# P5, part 5: everything at one spacing, `smb_St`; the reduction of the cube with the cut-off, by absolute values: `smb_redL`
-/
open MeasureTheory Filter Topology Finset
open scoped Matrix
set_option linter.unusedVariables false
namespace Rg

/-- The cubic part of the force. -/
noncomputable def smb_f4 (F : sm_Fam) (a : ℝ) (u : F.Site a → F.Site a → ℝ) (x : F.Site a) (χ : F.Fld a) : ℝ := ∑ y, F.G a * (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) * u x y
/-- The gradient part. -/
noncomputable def smb_f2 (F : sm_Fam) (a zb : ℝ) (u : F.Site a → F.Site a → ℝ) (x : F.Site a) (χ : F.Fld a) : ℝ := zb * ∑ y, χ y * ∑ μ : Fin 4, st_L μ (u x) y

/-- **One spacing.** `ℓ x χ = D log Z₁(χ)[u_x]` on typical fields; `U = u(4M)`; `C ≥ 1`, `N` do not depend on `a`, `t`. -/
structure smb_St (F : sm_Fam) (a t : ℝ) (k N : ℕ) (C M ρ : ℝ) (J u : F.Site a → F.Site a → ℝ) (Θ : F.Fld a → ℝ) (ℓ : F.Site a → F.Fld a → ℝ) (zb : ℝ) : Prop where
  A : smb_At F a t k
  Z : smb_Sz F a
  H : smb_Lq F a C ρ J u
  M1 : 1 ≤ M
  U1 : 1 ≤ sh_u (4 * M) (F.g a)
  ρs : (200 * smb_s F a : ℝ) ≤ ρ
  aρ : a * ρ ≤ 1
  c1 : |F.C1 a 0 0| ≤ C / (smb_s F a : ℝ) ^ 2
  zbb : |zb| ≤ C * F.g a
  Θc : Continuous Θ
  Θk : HasCompactSupport Θ
  Θ0 : ∀ χ, 0 ≤ Θ χ
  Θ1 : ∀ χ, Θ χ ≤ 1
  Θo : ∀ χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a), Θ χ = 1
  Θs : ∀ χ, Θ χ ≠ 0 → χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a)
  Θd : ∀ x χ, |fderiv ℝ Θ χ (u x)| ≤ C / smb_s F a
  Θd0 : ∀ x, ∀ χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a), fderiv ℝ Θ χ (u x) = 0
  Θds : ∀ x χ, fderiv ℝ Θ χ (u x) ≠ 0 → χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a)
  Θdc : ∀ x, Continuous fun χ => fderiv ℝ Θ χ (u x)
  ci : ∀ {f : F.Fld a → ℝ}, Continuous f → HasCompactSupport f → Integrable f (F.law a t)
  ℓi : ∀ x {f : F.Fld a → ℝ}, Continuous f → Integrable (fun χ => f χ * Θ χ * ℓ x χ) (F.law a t)
  core : ∀ x {Φ : F.Fld a → ℝ}, ContDiff ℝ 1 Φ → ∫ χ, (χ x ^ 3 - 3 * F.C1 a 0 0 * χ x - (∑ y, J x y * χ y) ^ 3) * (Φ χ * Θ χ) ∂F.law a t =
      ∫ χ, ((3 * (u x x - F.C1 a 0 0) + ∑ y, J x y * u x y) * χ x + 2 * (∑ y, J x y * u x y) * ∑ y, J x y * χ y) * (Φ χ * Θ χ) ∂F.law a t
      + ∫ χ, smb_qq (J x) x (u x x) χ * (fderiv ℝ Φ χ (u x) * Θ χ) ∂F.law a t + ∫ χ, smb_qq (J x) x (u x x) χ * (Φ χ * fderiv ℝ Θ χ (u x)) ∂F.law a t
      + ∫ χ, smb_qq (J x) x (u x x) χ * (Φ χ * Θ χ) * ℓ x χ ∂F.law a t
  frc : ∀ x, ∀ χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a), |ℓ x χ + smb_f4 F a u x χ - smb_f2 F a zb u x χ| ≤
      sh_u (4 * M) (F.g a) / smb_s F a * (C * sh_u (4 * M) (F.g a) ^ N) * ((a * ρ) ^ 2 * (F.g a + F.th a x))

variable {F : sm_Fam} {a t : ℝ} {k N : ℕ} {C M ρ zb : ℝ} {J u : F.Site a → F.Site a → ℝ} {Θ : F.Fld a → ℝ} {ℓ : F.Site a → F.Fld a → ℝ}

lemma smb_Typ_le {F : sm_Fam} {a M : ℝ} (u0 : 0 < sh_u M (F.g a)) (s1 : 1 ≤ smb_s F a) {χ : F.Fld a} (hχ : χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a)) (x : F.Site a) : |χ x| ≤ sh_u M (F.g a) / smb_s F a := by
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast s1
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  have A0 : 0 < sh_u M (F.g a) / sh_S (F.par a) (F.m a) := by rw [es]; positivity
  have h := (norm_Phi_le_iff (Real.toNNReal_pos.2 A0).ne' χ zero_le_one).1 (le_of_lt hχ) 0 (Nat.zero_le _) Fin.elim0 x
  rw [Real.coe_toNNReal _ A0.le, one_mul, es] at h
  simpa [norm_diffs] using h

namespace smb_St
variable (W : smb_St F a t k N C M ρ J u Θ ℓ zb)
include W

lemma s1 : 1 ≤ smb_s F a := W.A.K.s1
lemma s1' : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast W.s1
lemma C1 : 1 ≤ C := W.H.C1
lemma ρ1 : 1 ≤ ρ := W.H.ρ1
lemma G0 : 0 < F.G a := by
  have h1 := W.Z.G1; have h2 := W.Z.l1
  by_contra h; push Not at h; nlinarith
lemma th0 (x : F.Site a) : 0 ≤ F.th a x := by
  have l := W.Z.l1
  have n0 : 0 ≤ F.nr a x := Real.sqrt_nonneg _
  have m0 : 0 ≤ min 1 (F.nr a x / bx_LL a ^ F.pw) := le_min zero_le_one (by positivity)
  unfold sm_Fam.th; positivity

/-- The averages `Y = χ(J_x)` on typical fields. -/
lemma Yle {χ : F.Fld a} (hχ : χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a)) (x : F.Site a) : |∑ y, J x y * χ y| ≤ 2 * (sh_u (4 * M) (F.g a) / smb_s F a) := by
  have U1 := W.U1
  have h := smb_Typ_le (by linarith) W.s1 hχ
  calc _ ≤ ∑ y, J x y * (sh_u (4 * M) (F.g a) / smb_s F a) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (W.H.J0 x y)]; exact mul_le_mul_of_nonneg_left (h y) (W.H.J0 x y))
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (W.H.J1 x) (by positivity)

/-- `𝔮` on typical fields. -/
lemma qle {χ : F.Fld a} (hχ : χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a)) (x : F.Site a) : |smb_qq (J x) x (u x x) χ| ≤ 8 * C * (sh_u (4 * M) (F.g a) / smb_s F a) ^ 2 := by
  have U1 := W.U1; have s1 := W.s1'; have C1 := W.C1
  set U := sh_u (4 * M) (F.g a)
  set A := U / smb_s F a with hA
  have A0 : 0 < A := by positivity
  have h1 := smb_Typ_le (by linarith) W.s1 hχ x
  have h2 := W.Yle hχ x
  have h3 : |u x x| ≤ C * A ^ 2 := (W.H.u_sup W.s1 x x).trans (by
    rw [hA, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by linarith) (one_le_pow₀ U1)) (by positivity))
  unfold smb_qq
  set Y := ∑ y, J x y * χ y
  have a1 : |χ x ^ 2| ≤ A ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have a2 : |χ x * Y| ≤ A * (2 * A) := by rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) A0.le
  have a3 : |Y ^ 2| ≤ (2 * A) ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  calc _ ≤ |χ x ^ 2| + |χ x * Y| + |Y ^ 2| + |u x x| := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ A ^ 2 + A * (2 * A) + (2 * A) ^ 2 + C * A ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg A, mul_nonneg (sub_nonneg.2 C1) (sq_nonneg A)]

/-- The cubic part of the force on typical fields. -/
lemma f4le {χ : F.Fld a} (hχ : χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a)) (x : F.Site a) : |smb_f4 F a u x χ| ≤ 64000 * C ^ 4 * (F.G a * (sh_u (4 * M) (F.g a) / smb_s F a) ^ 3 * ρ ^ 2) := by
  have U1 := W.U1; have s1 := W.s1'; have C1 := W.C1
  have G0 := W.G0
  set U := sh_u (4 * M) (F.g a)
  set A := U / smb_s F a with hA
  have A0 : 0 < A := by positivity
  have h1 := smb_Typ_le (by linarith) W.s1 hχ
  have h3 : |F.C1 a 0 0| ≤ C * A ^ 2 := W.c1.trans (by
    rw [hA, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by linarith) (one_le_pow₀ U1)) (by positivity))
  have t : ∀ y, |F.G a * (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) * u x y| ≤ F.G a * (4 * C * A ^ 3) * |u x y| := fun y => by
    rw [abs_mul, abs_mul, abs_of_pos G0]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ G0.le) (abs_nonneg _)
    calc _ ≤ |χ y| ^ 3 + 3 * |F.C1 a 0 0| * |χ y| := (abs_sub _ _).trans (by rw [abs_pow, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)])
      _ ≤ A ^ 3 + 3 * (C * A ^ 2) * A := by gcongr; exacts [h1 y, h1 y]
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.2 C1) (pow_nonneg A0.le 3)]
  unfold smb_f4
  calc _ ≤ ∑ y, F.G a * (4 * C * A ^ 3) * |u x y| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => t y)
    _ ≤ F.G a * (4 * C * A ^ 3) * (16000 * C ^ 3 * ρ ^ 2) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (W.H.u_row W.s1 x) (by positivity)
    _ = _ := by ring

/-- The gradient part on typical fields. -/
lemma f2le {χ : F.Fld a} (hχ : χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a)) (x : F.Site a) : |smb_f2 F a zb u x χ| ≤ C ^ 2 * (F.g a * (sh_u (4 * M) (F.g a) / smb_s F a)) := by
  have U1 := W.U1; have s1 := W.s1'; have C1 := W.C1; have g0 := W.Z.g0
  set A := sh_u (4 * M) (F.g a) / smb_s F a with hA
  have A0 : 0 < A := by positivity
  have h1 := smb_Typ_le (by linarith) W.s1 hχ
  unfold smb_f2
  rw [abs_mul]
  calc _ ≤ C * F.g a * ∑ y, A * |∑ μ : Fin 4, st_L μ (u x) y| := mul_le_mul W.zbb ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h1 y) (abs_nonneg _))) (abs_nonneg _) (by positivity)
    _ ≤ C * F.g a * (A * C) := by rw [← mul_sum]; gcongr; exact W.H.ul x
    _ = _ := by ring
end smb_St
end Rg
