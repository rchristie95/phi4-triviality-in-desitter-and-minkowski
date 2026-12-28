import FixedCoupling.RgSmcC18
import FixedCoupling.RgSmbB7
/-!
# Prop. A, part C19: the data of Prop. L (`smb_St`) with the cut-off of `smc_Cx`; existence of `smc_Cx`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

/-- The constant of `smb_St`. -/
noncomputable def smc_cS (F : sm_Fam) (C₀ Cj CΘ Cω : ℝ) : ℝ := max C₀ 1 + Cj + CΘ * max C₀ 1 + smb_c6 Cj (6 * F.Ct) * smb_c7 (max C₀ 1) (max Cω 1) F.q.P * (2 * F.L ^ 2 + F.Ct)

set_option maxHeartbeats 1000000 in
theorem smc_St0 {M Cj CΘ C₀ Cω : ℝ} {c' : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ} (X : smc_Cx F K0 M Cj CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ)
    (C₀0 : 0 < C₀) (lC : max C₀ 1 ≤ bx_LL a) (Rb1 : sm_Rb a ≤ 1) (Rb : 200 * (a * smb_s F a) ≤ sm_Rb a) (hl : fl_Lump (F.par a) a Cω (F.tl a t) (F.om a))
    (lu : 0 < F.p a ∧ ∀ x : F.Site a, 0 ≤ F.p a * F.om a x ∧ F.p a * F.om a x ≤ 6 * F.Ct * a ^ 2) {J u : F.Site a → F.Site a → ℝ} (HL : sm_LP F a (sm_Rb a) C₀ J u) :
    smb_St F a t k (c' + 9) (smc_cS F C₀ Cj CΘ Cω) M (sm_Rb a / a) J u Θ (fun x χ => fderiv ℝ (smb_lZ F a t QW Q3 EY) χ (u x)) zb := by
  have B := X.Y.B
  have M1 := X.M1; have L := X.L; have T := X.T; have Co := X.Co; have cΘ := X.cΘ; have oΘ := X.oΘ; have sΘ := X.sΘ; have hK := X.hK
  have A := X.Y.A; have Z := X.Y.Z; have gS := X.Y.gS; have pom := X.Y.pom
  have Ct := B.Ct
  have Cj0 := X.C0; have CΘ0 := X.T0
  unfold smc_cS
  set C1 := max C₀ 1 with hC1
  have C11 : 1 ≤ C1 := le_max_right _ _
  set Cω' := max Cω 1 with hCω
  have Cω1 : 1 ≤ Cω' := le_max_right _ _
  have c6 : 0 ≤ smb_c6 Cj (6 * F.Ct) := by unfold smb_c6; positivity
  have c7 : 0 ≤ smb_c7 C1 Cω' F.q.P := by unfold smb_c7 smb_c4; positivity
  set C := C1 + Cj + CΘ * C1 + smb_c6 Cj (6 * F.Ct) * smb_c7 C1 Cω' F.q.P * (2 * F.L ^ 2 + F.Ct) with hC
  have q0 : 0 ≤ smb_c6 Cj (6 * F.Ct) * smb_c7 C1 Cω' F.q.P * (2 * F.L ^ 2 + F.Ct) := by positivity
  have q1 : 0 ≤ CΘ * C1 := by positivity
  have a0 := Z.a0; have g0 := Z.g0; have g3 := Z.g3
  have s1 := A.K.s1
  have s1' : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast s1
  have as0 : 0 < a * smb_s F a := by positivity
  have R0 : 0 < sm_Rb a := by linarith
  have aR : a ≤ sm_Rb a := by nlinarith
  have l1 := Z.l1
  have sd1' : bx_LL a ≤ F.side a := le_trans (le_self_pow₀ (by linarith) (by omega)) X.Y.sd
  have sd1 : 1 ≤ F.side a := by linarith
  have sd2 : C1 * sm_Rb a ^ 2 ≤ F.side a ^ 2 := by
    calc _ ≤ bx_LL a * 1 := mul_le_mul lC (pow_le_one₀ R0.le Rb1) (by positivity) (by linarith)
      _ ≤ F.side a := by rw [mul_one]; exact sd1'
      _ ≤ _ := by nlinarith
  have P2 : 2 ≤ F.q.P := by have := B.P8; omega
  have H1 := smb_lq (smb_LP_mono HL (le_max_left C₀ 1) a0 R0) P2 a0 s1 aR C11 sd2 (by linarith)
  set ρ := sm_Rb a / a with hρ
  have ρ1 := H1.ρ1
  have aρ : a * ρ = sm_Rb a := by rw [hρ]; field_simp
  have ρs : (200 * smb_s F a : ℝ) ≤ ρ := by rw [hρ, le_div_iff₀ a0]; linarith
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  have es' : sh_S (F.par a) (F.mm sh_k a) = smb_s F a := es
  have U1 := smb_u1 Z M1
  have U4 := smb_u1 Z (show 1 ≤ 4 * M by linarith)
  have Z1 : ContDiff ℝ 1 (F.Z1 a t) := L.smooth.of_le (by norm_cast)
  have Θ1 : ContDiff ℝ 1 Θ := cΘ.smooth.of_le (by norm_cast)
  have ci : ∀ {f : F.Fld a → ℝ}, Continuous f → HasCompactSupport f → Integrable f (F.law a t) := fun hf hc => sh1_coarse_int Z1.continuous hf hc
  have cd : ∀ {f : F.Fld a → ℝ} (x), ContDiff ℝ 1 f → Continuous fun χ => fderiv ℝ f χ (u x) := fun x hf => (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cC : C1 ≤ C := by rw [hC]; linarith
  have L1 : (1 : ℝ) ≤ F.L := by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)
  refine { A := A, Z := Z, H := H1.mono cC, M1 := M1, U1 := U4, ρs := ρs, aρ := aρ.trans_le Rb1
           c1 := by
             have h := Co.c1
             change _ ≤ Cj / sh_S (F.par a) (F.m a) ^ 2 at h; rw [es] at h
             exact (show |F.C1 a 0 0| ≤ _ from h).trans (div_le_div_of_nonneg_right (by rw [hC]; linarith) (by positivity))
           zbb := Co.zbb.trans (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) g0.le)
           Θc := Θ1.continuous, Θk := cΘ.comp, Θ0 := cΘ.nn, Θ1 := cΘ.le, Θo := oΘ, Θs := fun χ h => sΘ (subset_tsupport Θ h)
           Θd := fun x χ => by
             refine (cΘ.d χ (u x)).trans ?_
             have h := H1.u_ph s1 x (v := sh_u M (F.g a)) (by linarith)
             rw [es]
             calc _ ≤ CΘ * (C1 / (sh_u M (F.g a) * smb_s F a)) := mul_le_mul_of_nonneg_left h X.T0
               _ ≤ CΘ * (C1 / (1 * smb_s F a)) := by gcongr
               _ = CΘ * C1 / smb_s F a := by ring
               _ ≤ _ := div_le_div_of_nonneg_right (by rw [hC]; linarith) (by positivity)
           Θd0 := fun x χ h => cΘ.d0 χ (u x) (le_of_lt h)
           Θds := fun x χ h => sΘ (support_fderiv_subset ℝ (fun h0 => h (by rw [h0]; rfl)))
           Θdc := fun x => cd x Θ1
           ci := ci
           ℓi := fun x {f} hf => by
             have h : Integrable (fun χ => f χ * Θ χ * (fderiv ℝ (F.Z1 a t) χ (u x) / F.Z1 a t χ)) (F.law a t) :=
               ci ((hf.mul Θ1.continuous).mul ((cd x Z1).div Z1.continuous fun χ => (L.pos χ).ne')) (cΘ.comp.mul_left.mul_right)
             refine h.congr (ae_of_all _ fun χ => ?_)
             dsimp only
             by_cases h0 : Θ χ = 0
             · simp only [h0, mul_zero, zero_mul]
             · rw [smb_dlog L (sΘ (subset_tsupport Θ h0))]
           core := fun x {Φ} hΦ => smb_core hK L cΘ sΘ (H1.eq x) hΦ (F.C1 a 0 0)
           frc := fun x χ hχ => ?_ }
  have p0 := lu.1
  have po : ∀ x, 0 ≤ F.p a * F.om a x := fun x => (lu.2 x).1
  have hd := H1.u_dir s1 ρs x
  have LJ1 : (1 : ℝ) ≤ (F.L : ℝ) ^ F.J a := one_le_pow₀ L1
  have LS : (F.L : ℝ) ^ F.J a ≤ smb_s F a := by unfold smb_s; push_cast; exact pow_le_pow_right₀ L1 (by omega)
  have f := smb_force2 (Cs := 6 * F.Ct) P2 L T Co X.C0 g0.le (by linarith) a0.le ((mul_le_mul_of_nonneg_left LS a0.le).trans Z.hs) LJ1 (by rw [es]; exact LS) (by rw [es]; exact gS) po
    (fun x => by rw [abs_mul, abs_of_pos p0]; exact mul_le_mul_of_nonneg_left (hl.le x) p0.le) (by positivity)
    (fun x => by
      rw [es]
      calc _ ≤ (smb_s F a : ℝ) ^ 2 * (6 * F.Ct * a ^ 2) := mul_le_mul_of_nonneg_left (lu.2 x).2 (by positivity)
        _ = 6 * F.Ct * (a * smb_s F a) ^ 2 := by ring
        _ ≤ 6 * F.Ct * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ as0.le Z.hs) (by positivity)
        _ = _ := mul_one _) U4 hχ hd
  rw [es] at f
  change |fderiv ℝ (smb_lZ F a t QW Q3 EY) χ (u x) + smb_f4 F a u x χ - smb_f2 F a zb u x χ| ≤ _ at f
  refine f.trans ?_
  set W : F.Site a → ℝ := fun y => F.g a ^ 2 / (F.L : ℝ) ^ (2 * F.J a) + F.p a * F.om a y with hW
  have g2 : 0 ≤ F.g a ^ 2 / (F.L : ℝ) ^ (2 * F.J a) := by positivity
  have hs := smb_Hw (P := F.q.P) (by linarith : 0 ≤ C1) a0 ρ1 (aρ.trans_le Rb1) s1 (by linarith : 0 ≤ Cω') (W := W) (fun y => add_nonneg g2 (po y)) (fun x y => by
    have d1 : 0 ≤ a * (cov_len (y - x) : ℝ) := by positivity
    have d0 : 1 ≤ (1 + a * (cov_len (y - x) : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
    have h1 : F.p a * F.om a y ≤ Cω' * (1 + a * (cov_len (y - x) : ℝ)) ^ 4 * (F.p a * F.om a x) := by
      calc _ ≤ F.p a * (Cω * (1 + a * (cov_len (y - x) : ℝ)) ^ 4 * F.om a x) := mul_le_mul_of_nonneg_left (hl.slow x y) p0.le
        _ = Cω * ((1 + a * (cov_len (y - x) : ℝ)) ^ 4 * (F.p a * F.om a x)) := by ring
        _ ≤ Cω' * ((1 + a * (cov_len (y - x) : ℝ)) ^ 4 * (F.p a * F.om a x)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (by positivity) (po x))
        _ = _ := by ring
    have h2 : F.g a ^ 2 / (F.L : ℝ) ^ (2 * F.J a) ≤ Cω' * (1 + a * (cov_len (y - x) : ℝ)) ^ 4 * (F.g a ^ 2 / (F.L : ℝ) ^ (2 * F.J a)) := le_mul_of_one_le_left g2 (one_le_mul_of_one_le_of_one_le Cω1 d0)
    simp only [hW]; rw [mul_add]; exact add_le_add h2 h1) x
  have hWx : W x ≤ (2 * F.L ^ 2 + F.Ct) * (a ^ 2 * (F.g a + F.th a x)) := by
    have t0 : 0 ≤ F.th a x := by have := po x; rw [pom x] at this; exact nonneg_of_mul_nonneg_right this (by positivity)
    have h1 : F.g a ^ 2 / (F.L : ℝ) ^ (2 * F.J a) ≤ 2 * F.L ^ 2 * a ^ 2 * F.g a := by
      rw [div_le_iff₀ (by positivity)]
      calc _ = F.g a * F.g a := by ring
        _ ≤ F.g a * (2 * F.L ^ 2 * (a ^ 2 * (F.L : ℝ) ^ (2 * F.J a))) := mul_le_mul_of_nonneg_left Z.J2 g0.le
        _ = _ := by ring
    simp only [hW]; rw [pom x]
    have e1 : 0 ≤ 2 * (F.L : ℝ) ^ 2 * (a ^ 2 * F.th a x) := by positivity
    have e2 : 0 ≤ F.Ct * (a ^ 2 * F.g a) := by positivity
    nlinarith
  have f0 : 0 ≤ sh_u (4 * M) (F.g a) / smb_s F a * (smb_c6 Cj (6 * F.Ct) * sh_u (4 * M) (F.g a) ^ (c' + 9)) := by positivity
  have t0 : 0 ≤ F.th a x := by have := po x; rw [pom x] at this; exact nonneg_of_mul_nonneg_right this (by positivity)
  calc _ ≤ sh_u (4 * M) (F.g a) / smb_s F a * (smb_c6 Cj (6 * F.Ct) * sh_u (4 * M) (F.g a) ^ (c' + 9)) * (smb_c7 C1 Cω' F.q.P * ρ ^ 2 * ((2 * F.L ^ 2 + F.Ct) * (a ^ 2 * (F.g a + F.th a x)))) :=
        mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hWx (by positivity))) f0
    _ = sh_u (4 * M) (F.g a) / smb_s F a * (smb_c6 Cj (6 * F.Ct) * smb_c7 C1 Cω' F.q.P * (2 * F.L ^ 2 + F.Ct) * sh_u (4 * M) (F.g a) ^ (c' + 9)) * ((a * ρ) ^ 2 * (F.g a + F.th a x)) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) (by positivity)
      rw [hC]; linarith
end Rg
