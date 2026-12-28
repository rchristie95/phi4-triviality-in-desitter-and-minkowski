import FixedCoupling.RgSmbB11
/-!
# P5, part 12: Prop. L in the `L^p` form: `smb_L : sm_L F K`
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ}

/-- The reduction without cut-off, by absolute values. -/
theorem smb_redA {k N : ℕ} {C M ρ zb K' q NΦ : ℝ} {J u : F.Site a → F.Site a → ℝ} {Θ : F.Fld a → ℝ} {ℓ : F.Site a → F.Fld a → ℝ} (W : smb_St F a t k N C M ρ J u Θ ℓ zb) (x : F.Site a) {Φ : F.Fld a → ℝ} (hΦ : smb_pg Φ)
    (cd : ContDiff ℝ 1 Φ) (pd : Integrable (fun χ => fderiv ℝ Φ χ (u x)) (F.law a t)) (K1 : 1 ≤ K') (q0 : 0 ≤ q) (N0 : 0 ≤ NΦ)
    (hI : Integrable (fun χ => |Φ χ| * (|smb_gg F a J x χ| * (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ.indicator 1 χ)) (F.law a t))
    (hA : ∫ χ, |Φ χ| * (|smb_gg F a J x χ| * (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ.indicator 1 χ) ∂F.law a t ≤ NΦ * (K' * q)) :
    |∫ χ, smb_cb F a J x χ * Φ χ ∂F.law a t| ≤ 2 * K' * ((600000 * C ^ 5 + 1) * sh_u (4 * M) (F.g a) ^ (N + 5)) *
      ((1 / (ρ ^ 2 * smb_s F a) + 1 / (smb_s F a : ℝ) ^ 3 * (F.G a * ρ ^ 2 / (smb_s F a : ℝ) ^ 2 + F.g a + (a * ρ) ^ 2 * (F.g a + F.th a x))) * ∫ χ, |Φ χ| ∂F.law a t
        + 1 / (smb_s F a : ℝ) ^ 2 * ∫ χ, |fderiv ℝ Φ χ (u x)| ∂F.law a t + 1 / (smb_s F a : ℝ) ^ 3 * (NΦ * q)) := by
  have g0 := W.Z.g0
  have G0 := W.G0
  have C1 := W.C1
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast W.s1
  have red := W.redL x cd (hΦ.int W.A) pd
  have unc := smb_uncut W x hΦ hI
  set I := (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ.indicator (1 : F.Fld a → ℝ) with hId
  have I0 : ∀ χ, 0 ≤ I χ := fun χ => Set.indicator_nonneg (fun _ _ => zero_le_one) χ
  have g1 : ∀ χ, 1 ≤ |smb_gg F a J x χ| := fun χ => le_trans (by unfold smb_gg; linarith [abs_nonneg ((smb_s F a : ℝ) ^ 3 * smb_cb F a J x χ)]) (le_abs_self _)
  have e3 : ∫ χ, |Φ χ| * I χ ∂F.law a t ≤ NΦ * (K' * q) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun χ => mul_nonneg (abs_nonneg _) (I0 χ)) hI (ae_of_all _ fun χ => ?_)).trans hA
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (I0 χ) (g1 χ)) (abs_nonneg _)
  have U1 := W.U1
  set U := sh_u (4 * M) (F.g a) ^ (N + 5) with hU
  have U1' : 1 ≤ U := one_le_pow₀ U1
  set c5 := 600000 * C ^ 5 with hc5
  have c50 : 0 ≤ c5 := by positivity
  set E1 := ∫ χ, |Φ χ| ∂F.law a t with hE1
  have E10 : 0 ≤ E1 := integral_nonneg fun χ => abs_nonneg _
  set P2 := ∫ χ, |fderiv ℝ Φ χ (u x)| ∂F.law a t with hP2
  have P20 : 0 ≤ P2 := integral_nonneg fun χ => abs_nonneg _
  set T1 := 1 / (ρ ^ 2 * smb_s F a) + 1 / (smb_s F a : ℝ) ^ 3 * (F.G a * ρ ^ 2 / (smb_s F a : ℝ) ^ 2 + F.g a + (a * ρ) ^ 2 * (F.g a + F.th a x)) with hT1
  have t0 := W.th0 x
  have T10 : 0 ≤ T1 := by positivity
  have h3 : |∫ χ, smb_cb F a J x χ * Φ χ ∂F.law a t| ≤ |∫ χ, smb_cb F a J x χ * (Φ χ * Θ χ) ∂F.law a t| + 1 / (smb_s F a : ℝ) ^ 3 * (NΦ * (K' * q)) := by
    have := (abs_sub_abs_le_abs_sub _ _).trans (unc.trans (mul_le_mul_of_nonneg_left hA (by positivity)))
    linarith
  have h4 : |∫ χ, smb_cb F a J x χ * (Φ χ * Θ χ) ∂F.law a t| ≤ c5 * U * (T1 * E1 + 1 / (smb_s F a : ℝ) ^ 2 * P2 + 1 / (smb_s F a : ℝ) ^ 3 * (NΦ * (K' * q))) :=
    red.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left e3 (by positivity))) (by positivity))
  set z := 1 / (smb_s F a : ℝ) ^ 3 * (NΦ * q) with hz
  have z0 : 0 ≤ z := by positivity
  set y := T1 * E1 + 1 / (smb_s F a : ℝ) ^ 2 * P2 with hy
  have y0 : 0 ≤ y := by positivity
  have ez : 1 / (smb_s F a : ℝ) ^ 3 * (NΦ * (K' * q)) = K' * z := by rw [hz]; ring
  rw [ez] at h3 h4
  have a1 : c5 * U * (y + K' * z) ≤ K' * (c5 * U * (y + z)) := by
    have : y ≤ K' * y := le_mul_of_one_le_left y0 K1
    calc _ ≤ c5 * U * (K' * y + K' * z) := by gcongr
      _ = _ := by ring
  have a2 : K' * z ≤ K' * (U * (y + z)) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have a3 : 0 ≤ K' * ((c5 + 1) * U * (y + z)) := by positivity
  linarith

theorem smb_L (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HD : sm_D F K) (HT : sm_Ty F K) : sm_L F K := fun C₀ p n C₀0 p1 => by
  obtain ⟨M, K', M1, K1, hat⟩ := smb_aty B D HD HT p1 1
  obtain ⟨k, hst⟩ := smb_st_ev B D
  obtain ⟨C, N, hst⟩ := hst C₀ M C₀0 M1
  set c := (600000 * |C| ^ 5 + 1) * (4 * M) ^ (N + 5) with hc
  have c0 : 0 ≤ c := by positivity
  refine ⟨2 * K' * (c * (1 + 3 * (2 * F.L ^ 2))), N + 5, ?_⟩
  filter_upwards [hat, hst, smb_sz B, smb_Rb_ev one_pos] with a hat hst Z R1 t ht J u HL x f hx
  obtain ⟨Θ, ℓ, zb, W⟩ := hst t ht.1 J u HL
  have a0 := Z.a0; have g0 := Z.g0; have l1 := Z.l1
  have G0 := W.G0
  have C1 := W.C1
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast W.s1
  have R0 : 0 < sm_Rb a := by have := W.ρ1; by_contra h; have := div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) a0.le; linarith
  have La : F.Lam a = (a * smb_s F a)⁻¹ := by unfold sm_Fam.Lam sm_Fam.Li smb_s; push_cast; rfl
  have pΦ : smb_pg (F := F) (a := a) fun χ => ∏ i, F.lin a (f i) χ := smb_pg.prod _ fun i _ => smb_flin_pg _
  have cd : ContDiff ℝ 1 fun χ => ∏ i, F.lin a (f i) χ := contDiff_prod fun i _ => by unfold sm_Fam.lin; fun_prop
  obtain ⟨pd, e2⟩ := smb_prod_dI W.A p1 f (u x)
  obtain ⟨hI, hA⟩ := hat t ht J W.H.J0 W.H.J1 x _ pΦ
  have N0 : 0 ≤ F.nrm a t p (fun χ => ∏ i, F.lin a (f i) χ) := smb_nrm_nn _
  have q0 : 0 < (bx_LL a ^ 1)⁻¹ := by positivity
  have h2 := smb_redA W x pΦ cd pd K1 q0.le N0 hI hA
  have jen := smb_jen W.A p1 pΦ
  have e0 : F.G a * ∫ χ, sm_q3 J x χ * ∏ i, F.lin a (f i) χ ∂F.law a t = F.G a / a ^ 3 * ∫ χ, smb_cb F a J x χ * ∏ i, F.lin a (f i) χ ∂F.law a t := by
    have : ∀ χ, sm_q3 J x χ * ∏ i, F.lin a (f i) χ = (a ^ 3)⁻¹ * (smb_cb F a J x χ * ∏ i, F.lin a (f i) χ) := fun χ => by rw [smb_q3_cb a0]; ring
    simp only [this]; rw [integral_const_mul]; ring
  have Up := smb_upl Z (show 1 ≤ 4 * M by linarith) (N + 5)
  have U0 : 0 ≤ sh_u (4 * M) (F.g a) ^ (N + 5) := pow_nonneg (Real.sqrt_nonneg _) _
  have E10 : 0 ≤ ∫ χ, |∏ i, F.lin a (f i) χ| ∂F.law a t := integral_nonneg fun χ => abs_nonneg _
  have P20 : 0 ≤ ∫ χ, |fderiv ℝ (fun χ => ∏ i, F.lin a (f i) χ) χ (u x)| ∂F.law a t := integral_nonneg fun χ => abs_nonneg _
  have t0 := W.th0 x
  have L2 : F.g a ≤ 2 * F.L ^ 2 * (a * smb_s F a) ^ 2 := smb_lg B Z
  have q2 : (bx_LL a ^ 1)⁻¹ ≤ 2 * F.L ^ 2 * (a * smb_s F a) ^ 2 := by
    have := Z.lam B
    rw [pow_one, inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  rw [e0, abs_mul, abs_of_pos (by positivity : 0 < F.G a / a ^ 3)]
  unfold sm_Fam.eta
  rw [La]
  change _ ≤ 2 * K' * (c * (1 + 3 * (2 * F.L ^ 2))) * sm_pl a (N + 5) * (_ + F.G a * (a * smb_s F a : ℝ)⁻¹ ^ 2 * F.I a fun y => |u x y| / a ^ 2 * F.nrm a t p (smb_δ F a f y))
  generalize sh_u (4 * M) (F.g a) ^ (N + 5) = U at h2 Up U0
  generalize (bx_LL a ^ 1)⁻¹ = q at h2 q0 q2
  generalize (∫ χ, |∏ i, F.lin a (f i) χ| ∂F.law a t) = E1 at h2 jen E10
  generalize (∫ χ, |fderiv ℝ (fun χ => ∏ i, F.lin a (f i) χ) χ (u x)| ∂F.law a t) = P2 at h2 e2 P20
  generalize F.nrm a t p (fun χ => ∏ i, F.lin a (f i) χ) = NΦ at h2 jen N0 ⊢
  generalize (F.I a fun y => |u x y| / a ^ 2 * F.nrm a t p (smb_δ F a f y)) = Y at e2 ⊢
  generalize |∫ χ, smb_cb F a J x χ * ∏ i, F.lin a (f i) χ ∂F.law a t| = Z0 at h2 ⊢
  set c5 := 600000 * C ^ 5 with hc5
  have c50 : 0 ≤ c5 := by positivity
  have alg := smb_L_alg (P2 := P2) (U := (c5 + 1) * U) a0 s0 R0 R1 G0 g0 L2 q2 q0.le t0 (by positivity) N0 (by positivity) jen E10
  set Y1 := NΦ * (F.G a * (sm_Rb a)⁻¹ ^ 2 + (F.G a * (a * smb_s F a : ℝ)⁻¹ ^ 2) ^ 2 * sm_Rb a ^ 2 + F.G a * (a * smb_s F a : ℝ)⁻¹ ^ 2 * sm_Rb a ^ 2 * F.th a x) * (a * smb_s F a : ℝ)⁻¹ with hY1
  have Y10 : 0 ≤ Y1 := by positivity
  set Y2 := F.G a * (a * smb_s F a : ℝ)⁻¹ ^ 2 * Y with hY2
  have Y20 : F.G a * (a * smb_s F a : ℝ)⁻¹ ^ 2 * (P2 / a) ≤ Y2 := mul_le_mul_of_nonneg_left e2 (by positivity)
  have Y21 : 0 ≤ Y2 := le_trans (by positivity) Y20
  have cU : (c5 + 1) * U ≤ c * sm_pl a (N + 5) := by
    calc _ ≤ (c5 + 1) * ((4 * M) ^ (N + 5) * sm_pl a (N + 5)) := mul_le_mul_of_nonneg_left Up (by positivity)
      _ = _ := by rw [hc, hc5, abs_of_nonneg (by linarith : 0 ≤ C)]; ring
  have LL0 : (0 : ℝ) ≤ 3 * (2 * F.L ^ 2) := by positivity
  generalize (3 * (2 * F.L ^ 2) : ℝ) = L3 at alg LL0 ⊢
  generalize (c5 + 1) * U = V at h2 alg cU
  have V0 : 0 ≤ V ∨ V < 0 := le_or_gt 0 V
  calc _ ≤ F.G a / a ^ 3 * (2 * K' * V * _) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * K' * (F.G a / a ^ 3 * (V * _)) := by ring
    _ ≤ 2 * K' * (V * (1 + L3) * Y1 + V * (F.G a * (a * smb_s F a : ℝ)⁻¹ ^ 2 * (P2 / a))) := mul_le_mul_of_nonneg_left alg (by positivity)
    _ ≤ 2 * K' * (c * sm_pl a (N + 5) * (1 + L3) * Y1 + c * sm_pl a (N + 5) * (F.G a * (a * smb_s F a : ℝ)⁻¹ ^ 2 * (P2 / a))) := by gcongr
    _ ≤ 2 * K' * (c * sm_pl a (N + 5) * (1 + L3) * Y1 + c * sm_pl a (N + 5) * (1 + L3) * Y2) := by
        have cp : 0 ≤ c * sm_pl a (N + 5) := mul_nonneg c0 (pow_nonneg (Real.log_nonneg (by linarith)) _)
        have h5 : c * sm_pl a (N + 5) * (F.G a * (a * smb_s F a : ℝ)⁻¹ ^ 2 * (P2 / a)) ≤ c * sm_pl a (N + 5) * (1 + L3) * Y2 := mul_le_mul (le_mul_of_one_le_right cp (by linarith)) Y20 (by positivity) (by positivity)
        gcongr
    _ = _ := by ring
end Rg
