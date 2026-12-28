import FixedCoupling.RgSmbB2
import FixedCoupling.RgSmbB6
import FixedCoupling.RgSmbA25
/-!
# P5, part 7: `smb_St` holds for `a → 0`: `smb_st_ev`
-/
open MeasureTheory Filter Topology Finset
open scoped Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ}

/-- The derivative of `log Z₁` on typical fields. -/
lemma smb_dlog {C M : ℝ} {V₀ : (F.par a).Pot} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ}
    (H : sh_LastStep' (F.par a) (F.m a) C M (F.g a) V₀ (F.fl a t).1 (F.fl a t).2 QW Q3 EY) {χ : F.Fld a} (hχ : χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a)) (U : F.Site a → ℝ) :
    fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ = fderiv ℝ (smb_lZ F a t QW Q3 EY) χ U := by
  obtain ⟨c, hc⟩ := H.log_eq
  have Z1 : ContDiff ℝ 1 (F.Z1 a t) := H.smooth.of_le (by norm_cast)
  have U4 := (sh_Typ_ok (F.par a) (F.m a) M (F.g a)).1.mem_nhds hχ
  have h1 : fderiv ℝ (fun χ => Real.log (F.Z1 a t χ)) χ = (F.Z1 a t χ)⁻¹ • fderiv ℝ (F.Z1 a t) χ := ((Z1.differentiable one_ne_zero χ).hasFDerivAt.log (H.pos χ).ne').fderiv
  have h2 : (fun χ => Real.log (F.Z1 a t χ)) =ᶠ[𝓝 χ] fun χ => c + smb_lZ F a t QW Q3 EY χ := by
    filter_upwards [U4] with ψ hψ
    refine (hc ψ hψ).trans ?_
    unfold smb_lZ sh_Q sh_EE; ring
  have h3 := h2.fderiv_eq (𝕜 := ℝ)
  rw [h1, fderiv_const_add] at h3
  rw [← h3]; simp [div_eq_inv_mul]

lemma smb_Lq.mono {C C' ρ : ℝ} {J u : F.Site a → F.Site a → ℝ} (H : smb_Lq F a C ρ J u) (h : C ≤ C') : smb_Lq F a C' ρ J u := by
  have C1 := H.C1; have ρ1 := H.ρ1
  exact { C1 := C1.trans h, ρ1 := ρ1, eq := H.eq, jb := fun x y => (H.jb x y).trans (by gcongr), js := fun x y hh => (H.js x y hh).trans (by gcongr), tru := H.tru,
          us := fun x y hh => (H.us x y hh).trans (by gcongr), ud := fun n hn w x y => (H.ud n hn w x y).trans (by gcongr), J0 := H.J0, J1 := H.J1, trJ := H.trJ, uc := fun x => (H.uc x).trans (by gcongr), ul := fun x => (H.ul x).trans h }

/-- The lump against the majorant `ϑ`. -/
lemma smb_pom (B : sm_Base F) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ x, F.p a * F.om a x = F.Ct * a ^ 2 * F.th a x := by
  obtain ⟨c, C, c0, hz⟩ := B.zs
  filter_upwards [hz, smb_sz B] with a hz Z x
  have l0 : 0 < bx_LL a := by linarith [Z.l1]
  have z0 : 0 < F.zs a := lt_of_lt_of_le (by positivity) hz.1
  have p0 : 0 < F.p a := by unfold sm_Fam.zs at z0; exact inv_pos.1 z0
  have pz : F.p a * F.zs a = 1 := mul_inv_cancel₀ p0.ne'
  unfold sm_Fam.om; linear_combination (F.Ct * a ^ 2 * F.th a x) * pz

lemma smb_gS (B : sm_Base F) : ∀ᶠ a : ℝ in 𝓝[>] 0, F.g a * smb_s F a ≤ (F.L : ℝ) ^ F.J a := by
  filter_upwards [smb_sz B, sm_LL.eventually_ge_atTop (18 * (F.L : ℝ) ^ 4)] with a Z l
  have a0 := Z.a0; have g0 := Z.g0; have g3 := Z.g3
  have l0 : 0 < bx_LL a := by linarith [Z.l1]
  have L0 : (1 : ℝ) ≤ F.L := by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)
  have h1 : F.g a ^ (1 - sh_k) ≤ 1 := Real.rpow_le_one g0.le (by linarith) (by linarith [smb_k.2])
  have h2 : F.g a * (2 * (F.L : ℝ) ^ 4) ≤ 1 := by
    have := Z.g2
    have h3 : F.g a * (18 * (F.L : ℝ) ^ 4) ≤ F.g a * bx_LL a := mul_le_mul_of_nonneg_left l g0.le
    linarith
  have h4 := Z.s1
  have h5 := Z.J2
  have p2 : (F.L : ℝ) ^ (2 * F.J a) = ((F.L : ℝ) ^ F.J a) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [p2] at h5
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  have h6 : (a * smb_s F a) ^ 2 ≤ (F.L : ℝ) ^ 2 := h4.trans (mul_le_of_le_one_right (by positivity) h1)
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * (F.L : ℝ) ^ 2 * a ^ 2)
  calc _ = 2 * (F.L : ℝ) ^ 2 * F.g a ^ 2 * (a * smb_s F a) ^ 2 := by ring
    _ ≤ 2 * (F.L : ℝ) ^ 2 * F.g a ^ 2 * (F.L : ℝ) ^ 2 := by gcongr
    _ = F.g a * (F.g a * (2 * (F.L : ℝ) ^ 4)) := by ring
    _ ≤ F.g a := mul_le_of_le_one_right g0.le h2
    _ ≤ _ := by linarith

lemma smb_u1 (Z : smb_Sz F a) {M : ℝ} (M1 : 1 ≤ M) : 1 ≤ sh_u M (F.g a) := by
  have l1 : 1 ≤ Real.log (F.g a)⁻¹ := by
    have h3 := Z.logg; have : 2 ≤ Real.log (bx_LL a) := by
      rw [Real.le_log_iff_exp_le (by linarith [Z.l1])]
      have := Real.exp_one_lt_d9
      calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ 3 ^ 2 := by have := Real.exp_pos 1; gcongr; linarith
        _ ≤ _ := by linarith [Z.l1]
    linarith
  unfold sh_u; rw [Real.one_le_sqrt]; nlinarith

theorem smb_st_ev (B : sm_Base F) (D : sm_Dict F) : ∃ k : ℕ, ∀ C₀ M : ℝ, 0 < C₀ → 1 ≤ M → ∃ (C : ℝ) (N : ℕ), ∀ᶠ a in 𝓝[>] 0, ∀ t, F.Rng a t → ∀ J u, sm_LP F a (sm_Rb a) C₀ J u →
    ∃ Θ ℓ zb, smb_St F a t k N C M (sm_Rb a / a) J u Θ ℓ zb := by
  obtain ⟨k, hA⟩ := smb_at_ev B D
  refine ⟨k, fun C₀ M C₀0 M1 => ?_⟩
  obtain ⟨CΘ, CΘ0, hΘ⟩ := sh1_Typ_cut
  obtain ⟨C', c', C'0, hlast⟩ := B.last sh_k (4 * M) smb_k.1 smb_k.2 (by linarith)
  obtain ⟨Cω, hl⟩ := B.lump
  obtain ⟨Cc, hc1⟩ := D.c1
  have Ct := B.Ct
  set C1 := max C₀ 1 with hC1
  have C11 : 1 ≤ C1 := le_max_right _ _
  set Cω' := max Cω 1 with hCω
  have Cω1 : 1 ≤ Cω' := le_max_right _ _
  have c6 : 0 ≤ smb_c6 C' (6 * F.Ct) := by unfold smb_c6; positivity
  have c7 : 0 ≤ smb_c7 C1 Cω' F.q.P := by unfold smb_c7 smb_c4; positivity
  set C := C1 + C' + CΘ * C1 + smb_c6 C' (6 * F.Ct) * smb_c7 C1 Cω' F.q.P * (2 * F.L ^ 2 + F.Ct) with hC
  have q0 : 0 ≤ smb_c6 C' (6 * F.Ct) * smb_c7 C1 Cω' F.q.P * (2 * F.L ^ 2 + F.Ct) := by positivity
  have q1 : 0 ≤ CΘ * C1 := by positivity
  refine ⟨C, c' + 9, ?_⟩
  filter_upwards [hA, hlast, hl, hc1, smb_sz B, smb_Rb_ev one_pos, smb_Rb_big B (show (0 : ℝ) ≤ 200 by norm_num), smb_lump B, smb_pom B, smb_gS B, B.side, sm_LL.eventually_ge_atTop C1]
    with a A last hl c1 Z Rb1 Rb lu pom gS sd lC t ht J u HL
  have A := A t ht
  have a0 := Z.a0; have g0 := Z.g0; have g3 := Z.g3
  have s1 := A.K.s1
  have s1' : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast s1
  have as0 : 0 < a * smb_s F a := by positivity
  have R0 : 0 < sm_Rb a := by linarith
  have aR : a ≤ sm_Rb a := by nlinarith
  have l1 := Z.l1
  have sd1 : 1 ≤ F.side a := (one_le_pow₀ (by linarith)).trans sd.1
  have sd2 : C1 * sm_Rb a ^ 2 ≤ F.side a ^ 2 := by
    calc _ ≤ bx_LL a * 1 := mul_le_mul lC (pow_le_one₀ R0.le Rb1) (by positivity) (by linarith)
      _ ≤ bx_LL a ^ (F.pw + 3) := by rw [mul_one]; exact le_self_pow₀ (by linarith) (by omega)
      _ ≤ F.side a := sd.1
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
  obtain ⟨⟨QW, Q3, EY, L, ωQ, Ker, T⟩, ϖ, zb, Co⟩ := last t ht
  obtain ⟨Θ, cΘ, oΘ, sΘ⟩ := hΘ (F.par a) (F.m a) M (F.g a) (by linarith) g0 (by linarith)
  have sC := c1.2.1
  have hK : (F.C1 a)⁻¹.IsSymm := by unfold Matrix.IsSymm; rw [Matrix.transpose_nonsing_inv, sC]
  have Z1 : ContDiff ℝ 1 (F.Z1 a t) := L.smooth.of_le (by norm_cast)
  have Θ1 : ContDiff ℝ 1 Θ := cΘ.smooth.of_le (by norm_cast)
  have ci : ∀ {f : F.Fld a → ℝ}, Continuous f → HasCompactSupport f → Integrable f (F.law a t) := fun hf hc => sh1_coarse_int Z1.continuous hf hc
  have cd : ∀ {f : F.Fld a → ℝ} (x), ContDiff ℝ 1 f → Continuous fun χ => fderiv ℝ f χ (u x) := fun x hf => (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cC : C1 ≤ C := by rw [hC]; linarith
  have L1 : (1 : ℝ) ≤ F.L := by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)
  refine ⟨Θ, fun x χ => fderiv ℝ (smb_lZ F a t QW Q3 EY) χ (u x), zb, ?_⟩
  refine { A := A, Z := Z, H := H1.mono cC, M1 := M1, U1 := U4, ρs := ρs, aρ := aρ.trans_le Rb1
           c1 := by
             have h := Co.c1
             change _ ≤ C' / sh_S (F.par a) (F.m a) ^ 2 at h; rw [es] at h
             exact (show |F.C1 a 0 0| ≤ _ from h).trans (div_le_div_of_nonneg_right (by rw [hC]; linarith) (by positivity))
           zbb := Co.zbb.trans (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) g0.le)
           Θc := Θ1.continuous, Θk := cΘ.comp, Θ0 := cΘ.nn, Θ1 := cΘ.le, Θo := oΘ, Θs := fun χ h => sΘ (subset_tsupport Θ h)
           Θd := fun x χ => by
             refine (cΘ.d χ (u x)).trans ?_
             have h := H1.u_ph s1 x (v := sh_u M (F.g a)) (by linarith)
             rw [es]
             calc _ ≤ CΘ * (C1 / (sh_u M (F.g a) * smb_s F a)) := mul_le_mul_of_nonneg_left h CΘ0.le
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
  have p0 := (lu t ht).1
  have po : ∀ x, 0 ≤ F.p a * F.om a x := fun x => ((lu t ht).2 x).1.1
  have hd := H1.u_dir s1 ρs x
  have LJ1 : (1 : ℝ) ≤ (F.L : ℝ) ^ F.J a := one_le_pow₀ L1
  have LS : (F.L : ℝ) ^ F.J a ≤ smb_s F a := by unfold smb_s; push_cast; exact pow_le_pow_right₀ L1 (by omega)
  have f := smb_force2 (Cs := 6 * F.Ct) P2 L T Co C'0.le g0.le (by linarith) a0.le ((mul_le_mul_of_nonneg_left LS a0.le).trans Z.hs) LJ1 (by rw [es']; exact LS) (by rw [es']; exact gS) po
    (fun x => by rw [abs_mul, abs_of_pos p0]; exact mul_le_mul_of_nonneg_left ((hl t ht).le x) p0.le) (by positivity)
    (fun x => by
      rw [es']
      calc _ ≤ (smb_s F a : ℝ) ^ 2 * (6 * F.Ct * a ^ 2) := mul_le_mul_of_nonneg_left ((lu t ht).2 x).1.2 (by positivity)
        _ = 6 * F.Ct * (a * smb_s F a) ^ 2 := by ring
        _ ≤ 6 * F.Ct * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ as0.le Z.hs) (by positivity)
        _ = _ := mul_one _) U4 hχ hd
  rw [es'] at f
  change |fderiv ℝ (smb_lZ F a t QW Q3 EY) χ (u x) + smb_f4 F a u x χ - smb_f2 F a zb u x χ| ≤ _ at f
  refine f.trans ?_
  set W : F.Site a → ℝ := fun y => F.g a ^ 2 / (F.L : ℝ) ^ (2 * F.J a) + F.p a * F.om a y with hW
  have g2 : 0 ≤ F.g a ^ 2 / (F.L : ℝ) ^ (2 * F.J a) := by positivity
  have hs := smb_Hw (P := F.q.P) (by linarith : 0 ≤ C1) a0 ρ1 (aρ.trans_le Rb1) s1 (by linarith : 0 ≤ Cω') (W := W) (fun y => add_nonneg g2 (po y)) (fun x y => by
    have d1 : 0 ≤ a * (cov_len (y - x) : ℝ) := by positivity
    have d0 : 1 ≤ (1 + a * (cov_len (y - x) : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
    have h1 : F.p a * F.om a y ≤ Cω' * (1 + a * (cov_len (y - x) : ℝ)) ^ 4 * (F.p a * F.om a x) := by
      calc _ ≤ F.p a * (Cω * (1 + a * (cov_len (y - x) : ℝ)) ^ 4 * F.om a x) := mul_le_mul_of_nonneg_left ((hl t ht).slow x y) p0.le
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
  have f0 : 0 ≤ sh_u (4 * M) (F.g a) / smb_s F a * (smb_c6 C' (6 * F.Ct) * sh_u (4 * M) (F.g a) ^ (c' + 9)) := by positivity
  have t0 : 0 ≤ F.th a x := by have := po x; rw [pom x] at this; exact nonneg_of_mul_nonneg_right this (by positivity)
  calc _ ≤ sh_u (4 * M) (F.g a) / smb_s F a * (smb_c6 C' (6 * F.Ct) * sh_u (4 * M) (F.g a) ^ (c' + 9)) * (smb_c7 C1 Cω' F.q.P * ρ ^ 2 * ((2 * F.L ^ 2 + F.Ct) * (a ^ 2 * (F.g a + F.th a x)))) :=
        mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hWx (by positivity))) f0
    _ = sh_u (4 * M) (F.g a) / smb_s F a * (smb_c6 C' (6 * F.Ct) * smb_c7 C1 Cω' F.q.P * (2 * F.L ^ 2 + F.Ct) * sh_u (4 * M) (F.g a) ^ (c' + 9)) * ((a * ρ) ^ 2 * (F.g a + F.th a x)) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) (by positivity)
      rw [hC]; linarith
end Rg
