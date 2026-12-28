import FixedCoupling.RgSmbB21
import FixedCoupling.RgSmbB20
import FixedCoupling.RgSmbB10
/-!
# P5, part 22: constants of the summed form: `smb_szs`, `smb_Rs`, `smb_atX`, `smb_mkCx`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k N : ℕ}

/-- Sizes that depend on `a` only. -/
lemma smb_szs (B : sm_Base F) (Z : smb_Sz F a) : (a * smb_s F a : ℝ)⁻¹ ≤ 2 * F.L ^ 2 * smb_y a ^ 51 ∧ sm_Rb a ^ 2 = 1 / smb_y a ^ 8 ∧ F.G a ≤ 9 / smb_y a ^ 200 ∧ F.g a ≤ 9 / smb_y a ^ 200 ∧ bx_LL a ^ (-2 * sh_e) = 1 / smb_y a ^ 4 := by
  have l1 := Z.l1; have g0 := Z.g0; have a0 := Z.a0
  have l0 : 0 < bx_LL a := by linarith
  have y1 := smb_y1 l1
  have L1 : (1 : ℝ) ≤ F.L := by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)
  have hR : ∀ n : ℕ, 1 / smb_y a ^ n = bx_LL a ^ (-((n : ℝ) / 200)) := fun n => by rw [smb_y_pow l1, Real.rpow_neg l0.le, one_div]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have ek : 1 - sh_k = 0.51 := by unfold sh_k sh_e; norm_num
    have h1 : bx_LL a ^ (-0.51 : ℝ) ≤ 2 * F.L ^ 2 * (a * smb_s F a) ^ 2 := by
      refine le_trans ?_ Z.s2
      rw [ek, Real.rpow_neg l0.le, ← Real.inv_rpow l0.le]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [inv_le_iff_one_le_mul₀ l0]; linarith [Z.g1]
    have h2 : 0 < 2 * (F.L : ℝ) ^ 2 * (a * smb_s F a) ^ 2 := lt_of_lt_of_le (Real.rpow_pos_of_pos l0 _) h1
    have s0 : (a * smb_s F a : ℝ) ≠ 0 := by intro h; rw [h] at h2; norm_num at h2
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have e : (smb_y a ^ 51) ^ 2 = (bx_LL a ^ (-0.51 : ℝ))⁻¹ := by rw [← pow_mul, smb_y_pow l1, Real.rpow_neg l0.le, inv_inv]; norm_num
    calc _ = 2 * (F.L : ℝ) ^ 2 * (2 * (F.L : ℝ) ^ 2 * (a * smb_s F a) ^ 2)⁻¹ := by field_simp
      _ ≤ 2 * (F.L : ℝ) ^ 2 * (bx_LL a ^ (-0.51 : ℝ))⁻¹ := by gcongr
      _ ≤ (2 * (F.L : ℝ) ^ 2) ^ 2 * (bx_LL a ^ (-0.51 : ℝ))⁻¹ := by
          have : (1 : ℝ) ≤ 2 * (F.L : ℝ) ^ 2 := by nlinarith
          gcongr; exact le_self_pow₀ this (by norm_num)
      _ = _ := by rw [← e]; ring
  · unfold sm_Rb; rw [Real.sq_sqrt (by unfold sh_Rb2; exact Real.rpow_nonneg l0.le _), hR]; unfold sh_Rb2 sh_e; congr 1; norm_num
  · rw [smb_y200 l1, le_div_iff₀ l0]; exact Z.G2
  · rw [smb_y200 l1, le_div_iff₀ l0]; exact Z.g2
  · rw [hR]; unfold sh_e; congr 1; norm_num

lemma smb_nrm_one (A : smb_At F a t k) {p : ℝ} : F.nrm a t p (fun _ => 1) = 1 := by
  have := A.pr
  unfold sm_Fam.nrm; simp

/-- The data for the pairings. -/
lemma smb_mkCx {C M ρ zb c β : ℝ} {J u : F.Site a → F.Site a → ℝ} {Θ : F.Fld a → ℝ} {ℓ : F.Site a → F.Fld a → ℝ} (B : sm_Base F) (hD : (F.DD a).PosSemidef) (H : smb_New F a t) (S : smb_St F a t k N C M ρ J u Θ ℓ zb)
    (c1 : 1 ≤ c) (β1 : 1 ≤ β) (hb : ∀ x : F.Site a, F.GGk a t (smb_dl x) (smb_dl x) ≤ c / (smb_s F a : ℝ) ^ 2) (hX : F.GGk a t (smb_hX F a) (smb_hX F a) ≤ β ^ 2) : smb_Cx F a t k c C β J u (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ Θ where
  B := B
  A := S.A
  hD := hD
  H := H
  c1 := c1
  C1 := S.C1
  β1 := β1
  hb := hb
  hX := hX
  J0 := S.H.J0
  J1 := S.H.J1
  uu x := S.H.tosmb_LPl.u_sup S.s1 x x
  cc := S.c1
  hT := (sh_Typ_ok (F.par a) (F.m a) M (F.g a)).1.measurableSet.compl
  cΘ := S.Θc
  Θ0 := S.Θ0
  Θ1 := S.Θ1
  ΘT χ h := S.Θo χ (not_not.1 h)

/-- The second norm of `X^D`. -/
lemma smb_nrmX {c C β : ℝ} {J u : F.Site a → F.Site a → ℝ} {T : Set (F.Fld a)} {Θ : F.Fld a → ℝ} (W : smb_Cx F a t k c C β J u T Θ) (D : ℕ) : F.nrm a t 2 (fun χ => F.lin a (F.O3 a) χ ^ D) ≤ β ^ D * smb_c9 (2 * D) := by
  have β0 : 0 < β := by linarith [W.β1]
  have c9 := smb_c9_1 (2 * D)
  have h := W.XE (2 * D)
  unfold sm_Fam.nrm
  have e : ∀ χ : F.Fld a, |F.lin a (F.O3 a) χ ^ D| ^ (2 : ℝ) = |F.lin a (F.O3 a) χ ^ (2 * D)| := fun χ => by
    rw [Real.rpow_two, ← abs_pow, ← pow_mul, mul_comm D 2]
  simp only [e]
  rw [← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.2 ⟨by positivity, h.trans ?_⟩
  calc _ = (β ^ D) ^ 2 * smb_c9 (2 * D) := by ring
    _ ≤ (β ^ D) ^ 2 * smb_c9 (2 * D) ^ 2 := by gcongr; exact le_self_pow₀ c9 (by norm_num)
    _ = _ := by ring
end Rg
