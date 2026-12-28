import FixedCoupling.RgSmcC13
import FixedCoupling.RgSmcC9
/-!
# Prop. A, part C14: all data at one `(a, t)`: `smc_Cx`; the row of `Q`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

/-- Sizes, last step, Theorem J, coefficients, cut-off. -/
structure smc_Cx (F : sm_Fam) (K0 M C CΘ : ℝ) (k Pl c' : ℕ) (a t : ℝ) (QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ) (ωQ : F.Site a → ℝ)
    (Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ) (ϖ : F.Site a → ℝ) (zb : ℝ) (Θ : F.Fld a → ℝ) : Prop where
  Y : smc_Yy F K0 k Pl a t
  M1 : 1 ≤ M
  C0 : 0 ≤ C
  T0 : 0 ≤ CΘ
  hc : c' + 20 ≤ Pl
  y4 : 10 ^ 4 ≤ smb_y a
  hK : (F.C1 a)⁻¹.IsSymm
  L : sh_LastStep' (F.par a) (F.m a) C (4 * M) (F.g a) (fl_V0 (F.Vb a 0) (F.tl a t)) (F.fl a t).1 (F.fl a t).2 QW Q3 EY
  T : sh_J (F.par a) (F.m a) C c' (4 * M) (F.g a) (F.p a) (F.om a) (sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3) (sh_EE (F.par a) (F.m a) EY) ωQ Ker
  Co : sh_Coef (F.par a) (F.m a) a C (F.g a) (F.G a) (F.p a) (F.tl a t) (F.om a) (F.fl a t).1 ϖ zb
  cΘ : sh1_Cut (sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a))) CΘ Θ
  oΘ : ∀ χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a), Θ χ = 1
  sΘ : tsupport Θ ⊆ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a)
  q : √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) ≤ (bx_LL a ^ 10)⁻¹

variable {M C CΘ : ℝ} {c' : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}

set_option maxRecDepth 20000 in
lemma smc_yL (l1 : 100 ≤ bx_LL a) {n : ℕ} (hn : n ≤ 2000) : smb_y a ^ n ≤ bx_LL a ^ 10 := by
  have e : bx_LL a ^ 10 = smb_y a ^ 2000 := by rw [← smb_y200 l1, ← pow_mul]
  rw [e]; exact pow_le_pow_right₀ (smb_y1 l1) hn
lemma smc_Cx.yq (X : smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ) {n : ℕ} (hn : n ≤ 2000) :
    smb_y a ^ n * √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) ≤ 1 := by
  have l1 := X.Y.Z.l1
  have : 0 < bx_LL a ^ 10 := by positivity
  calc _ ≤ bx_LL a ^ 10 * (bx_LL a ^ 10)⁻¹ := mul_le_mul (smc_yL l1 hn) X.q (Real.sqrt_nonneg _) this.le
    _ = 1 := mul_inv_cancel₀ this.ne'
lemma smc_Cx.mT (X : smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ) : MeasurableSet (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ := (sh_Typ_ok (F.par a) (F.m a) M (F.g a)).1.measurableSet.compl
lemma smc_Cx.u (X : smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ) {n : ℕ} (hn : n ≤ Pl) : sh_u (4 * M) (F.g a) ^ n ≤ (4 * M) ^ n * smb_y a ∧ sh_u M (F.g a) ^ n ≤ M ^ n * smb_y a := by
  have := X.M1
  constructor
  · exact (smb_upl X.Y.Z (by linarith) n).trans (mul_le_mul_of_nonneg_left (X.Y.pl n hn) (by positivity))
  · exact (smb_upl X.Y.Z X.M1 n).trans (mul_le_mul_of_nonneg_left (X.Y.pl n hn) (by positivity))
/-- `a⁴ ∑ Ω ζ ≤ K0 y^201`. -/
lemma smc_Yy.sΩζ (Y : smc_Yy F K0 k Pl a t) : a ^ 4 * ∑ x : F.Site a, F.Om a x * smc_ζz F a x ≤ K0 * smb_y a * bx_LL a := by
  have l1 := Y.Z.l1
  have l0 : 0 < bx_LL a := by linarith
  have a0 := Y.a0
  calc _ ≤ a ^ 4 * ∑ x : F.Site a, bx_LL a * F.Om a x ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
        exact (mul_le_mul_of_nonneg_left (smc_ζO (by linarith) x) (smb_Om_pos x).le).trans (le_of_eq (by ring))
    _ = (a ^ 4 * ∑ x : F.Site a, F.Om a x ^ 2) * bx_LL a := by rw [← mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right Y.O2 l0.le

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The row of `Q`**: relative size `y⁻¹`. -/
theorem smc_rowQ (F : sm_Fam) (K0 M C : ℝ) (k c' m : ℕ) : ∃ Cr : ℝ, ∀ {a t CΘ : ℝ} {Pl : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}, smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ →
    ∀ g : F.Site a → ℝ, (∀ y, |g y| ≤ F.Om a y) → (∀ y, g y ≠ 0 → F.nr a y ≤ 3 * √(bx_LL a)) →
    |∫ χ, fderiv ℝ (sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3) χ (smc_U F a g) * (smc_X F a χ ^ (2 * m + 1) * Θ χ) ∂F.law a t| ≤ Cr * (smb_y a)⁻¹ * (1 + F.S a t) ^ m := by
  set B := C * (4 * M) ^ c' * smc_cU k F.q.P K0 * (18 * F.L ^ 2 + 45 * |F.Ct| + 16 * |F.Ct| ^ 2 * K0 ^ 2) with hB
  set cl := smc_cL k (k + (F.q.P + 6)) K0 K0 with hcl
  refine ⟨smc_cJ k F.q.P K0 m * K0 ^ m * (65 * (C * (B * cl * (1 + K0))) + √(smc_c3 (k + (F.q.P + 6)) K0) * K0 * K0 * (B * (K0 + 40000))), ?_⟩
  intro a t CΘ Pl QW Q3 EY ωQ Ker ϖ zb Θ X g g0 g3
  have Y := X.Y
  have a0 := Y.a0; have s1 := Y.s1; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have C0 := X.C0
  have l0 : 0 < bx_LL a := by linarith
  have y0 : 0 < smb_y a := by linarith
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have M0 : 0 ≤ 4 * M := by linarith [X.M1]
  have cU0 : 0 ≤ smc_cU k F.q.P K0 := by unfold smc_cU; positivity
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have S0 := Y.S0
  have hU := smc_U_sm Y X.y4 g0 g3
  have ω0 := X.T.ω0
  have Wle := smc_wQ_le Y (cH := smc_cU k F.q.P K0) (p := F.p a) (by have := X.hc; omega : c' ≤ Pl) (by linarith [X.M1] : 1 ≤ 4 * M) C0 cU0 (ωQ := ωQ) (fun x => by
    refine (X.T.ωb x).trans (le_of_eq ?_)
    have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
    rw [es])
  rw [← hB] at Wle
  have W0 : ∀ z, 0 ≤ smc_wQ F a B z := fun z => by
    have := smb_Om_pos (F := F) z; have := (smc_ζz0 (F := F) l0 z).1; have := smb_O3_pos (F := F) z
    unfold smc_wQ; positivity
  have cl0 : 0 ≤ cl := by
    rw [hcl]; unfold smc_cL
    have := smb_c10_1 Y.A.K.k1
    positivity
  have sw : ∀ f : F.Site a → ℝ, ∑ z, smc_wQ F a B z * f z = B * smb_y a * ((a ^ 3 * ∑ z, F.Om a z * smc_ζz F a z * f z) / smb_y a ^ 200 + (a ^ 3 * ∑ z, F.O3 a z * f z) / smb_y a ^ 102) := fun f => by
    rw [mul_sum, mul_sum, sum_div, sum_div, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun z _ => by unfold smc_wQ; ring
  have hA : ∑ x, ωQ x * (a * smc_cU k F.q.P K0 * (F.Om a x * smc_ζz F a x)) ≤ B * (K0 + 40000) * smb_y a ^ 2 / a := by
    refine (sum_le_sum fun x _ => Wle x).trans ?_
    have h := sw fun _ => 1
    simp only [mul_one] at h
    rw [h]
    have h1 := Y.sΩζ
    have h2 := smb_O3_sum (F := F) a0 (by linarith [Y.a4])
    have e1 : (a ^ 3 * ∑ z, F.Om a z * smc_ζz F a z) / smb_y a ^ 200 ≤ K0 * smb_y a / a := by
      rw [smb_y200 l1, div_le_div_iff₀ l0 a0]
      calc _ = a ^ 4 * ∑ x : F.Site a, F.Om a x * smc_ζz F a x := by ring
        _ ≤ _ := h1
    have e2 : (a ^ 3 * ∑ z, F.O3 a z) / smb_y a ^ 102 ≤ 40000 * smb_y a / a := by
      have h3 : a ^ 3 * ∑ z, F.O3 a z ≤ 40000 / a := by
        rw [le_div_iff₀ a0]
        have : a ^ 4 * ∑ z, F.O3 a z ≤ 40000 := by rw [le_div_iff₀ (by positivity)] at h2; linarith
        linarith
      calc _ ≤ (40000 / a) / 1 := div_le_div₀ (by positivity) h3 one_pos (one_le_pow₀ y1)
        _ ≤ 40000 * smb_y a / a := by rw [div_one]; gcongr; linarith
    calc _ ≤ B * smb_y a * (K0 * smb_y a / a + 40000 * smb_y a / a) := by gcongr
      _ = _ := by ring
  have hBB : ∀ b : sh_Di F.q.P, ∑ z, smc_wQ F a B z * F.GGk a t (smc_eL F a b z) (smb_hX F a) ≤ B * cl * (1 + K0) * (smb_y a)⁻¹ := fun b => by
    rw [sw]
    obtain ⟨h1, h2, -⟩ := smc_sums Y (by linarith) (by omega) (smc_eL_Le Y b)
    rw [← hcl] at h1 h2
    have e1 : (a ^ 3 * ∑ z, F.Om a z * smc_ζz F a z * F.GGk a t (smc_eL F a b z) (smb_hX F a)) / smb_y a ^ 200 ≤ cl / smb_y a ^ 2 := by
      calc _ ≤ cl * smb_y a ^ 168 / smb_y a ^ 200 := by gcongr
        _ = cl / smb_y a ^ 32 := by rw [show 200 = 168 + 32 by norm_num, pow_add]; field_simp
        _ ≤ _ := div_le_div_of_nonneg_left cl0 (by positivity) (pow_le_pow_right₀ y1 (by norm_num))
    have e2 : (a ^ 3 * ∑ z, F.O3 a z * F.GGk a t (smc_eL F a b z) (smb_hX F a)) / smb_y a ^ 102 ≤ cl * K0 / smb_y a ^ 2 := by
      calc _ ≤ cl * (K0 * smb_y a ^ 100) / smb_y a ^ 102 := by
            refine div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left Y.S1 cl0)) (by positivity)
        _ = _ := by rw [show 102 = 100 + 2 by norm_num, pow_add]; field_simp
    calc _ ≤ B * smb_y a * (cl / smb_y a ^ 2 + cl * K0 / smb_y a ^ 2) := by gcongr
      _ = _ := by field_simp
  have key := smc_J1a Y X.T hU (fun x => by have := smb_Om_pos (F := F) x; have := (smc_ζz0 (F := F) l0 x).1; positivity) (W := smc_wQ F a B)
    (fun x z => (Wle x).trans (smc_wQ_slow Y X.y4 B0 x z)) W0 hA hBB X.mT (Θ := Θ) (X.cΘ.smooth.continuous) X.cΘ.comp X.cΘ.nn X.cΘ.le (fun χ hχ => X.oΘ χ (Set.notMem_compl_iff.1 hχ)) m
  refine key.trans ?_
  have cJ0 : 0 ≤ smc_cJ k F.q.P K0 m := by
    unfold smc_cJ smc_c3
    have := smc_c9_1 (2 * m + 1)
    positivity
  set q := √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) with hq
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have βp := Y.βp m
  have b0 : 0 ≤ smc_β F K0 a t := by linarith [Y.β1]
  have t2 : √(smc_c3 (k + (F.q.P + 6)) K0) / smb_s F a * smc_β F K0 a t ^ (2 * m + 1) * q * (B * (K0 + 40000) * smb_y a ^ 2 / a) ≤ smc_β F K0 a t ^ (2 * m) * (√(smc_c3 (k + (F.q.P + 6)) K0) * K0 * K0 * (B * (K0 + 40000)) * (smb_y a)⁻¹) := by
    have h1 : smc_β F K0 a t * (a * smb_s F a)⁻¹ * smb_y a ^ 2 * q ≤ K0 * K0 * (smb_y a)⁻¹ := by
      calc _ ≤ (K0 * smb_y a ^ 50) * (K0 * smb_y a ^ 51) * smb_y a ^ 2 * q := by gcongr; exact Y.βy; exact Y.li
        _ = K0 * K0 * (smb_y a ^ 104 * q) * (smb_y a)⁻¹ := by field_simp
        _ ≤ K0 * K0 * 1 * (smb_y a)⁻¹ := by gcongr; exact X.yq (by norm_num)
        _ = _ := by ring
    calc _ = smc_β F K0 a t ^ (2 * m) * (√(smc_c3 (k + (F.q.P + 6)) K0) * (B * (K0 + 40000)) * (smc_β F K0 a t * (a * smb_s F a)⁻¹ * smb_y a ^ 2 * q)) := by rw [pow_succ]; field_simp
      _ ≤ smc_β F K0 a t ^ (2 * m) * (√(smc_c3 (k + (F.q.P + 6)) K0) * (B * (K0 + 40000)) * (K0 * K0 * (smb_y a)⁻¹)) := by gcongr
      _ = _ := by ring
  calc _ ≤ smc_cJ k F.q.P K0 m * (smc_β F K0 a t ^ (2 * m) * (65 * (C * (B * cl * (1 + K0) * (smb_y a)⁻¹))) + smc_β F K0 a t ^ (2 * m) * (√(smc_c3 (k + (F.q.P + 6)) K0) * K0 * K0 * (B * (K0 + 40000)) * (smb_y a)⁻¹)) := by gcongr
    _ = _ := by rw [βp]; ring
end Rg
