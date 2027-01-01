import FixedCoupling.RgSmcC14
import FixedCoupling.RgSmcC15
import FixedCoupling.RgSmcC16
import RealTime.MassND
/-!
# Negative `t` (added bare mass): the row of `Q`, the error of the force

Copies of the statements of `FixedCoupling/RgSmcC14, RgSmcC15, RgSmcC16` for `-3/2 ≤ τ ≤ 0`; second moments are bounded by their values at `t = 0` (`MassNMono`).
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.Mass.N
open Rg

section
open MeasureTheory Filter Topology Finset FlatTriviality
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
    |∫ χ, fderiv ℝ (sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3) χ (smc_U F a g) * (smc_X F a χ ^ (2 * m + 1) * Θ χ) ∂F.law a t| ≤ Cr * (smb_y a)⁻¹ * (1 + F.S a 0) ^ m := by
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
  have b0 : 0 ≤ smc_β F K0 a 0 := by linarith [Y.β1]
  have t2 : √(smc_c3 (k + (F.q.P + 6)) K0) / smb_s F a * smc_β F K0 a 0 ^ (2 * m + 1) * q * (B * (K0 + 40000) * smb_y a ^ 2 / a) ≤ smc_β F K0 a 0 ^ (2 * m) * (√(smc_c3 (k + (F.q.P + 6)) K0) * K0 * K0 * (B * (K0 + 40000)) * (smb_y a)⁻¹) := by
    have h1 : smc_β F K0 a 0 * (a * smb_s F a)⁻¹ * smb_y a ^ 2 * q ≤ K0 * K0 * (smb_y a)⁻¹ := by
      calc _ ≤ (K0 * smb_y a ^ 50) * (K0 * smb_y a ^ 51) * smb_y a ^ 2 * q := by gcongr; exact Y.βy; exact Y.li
        _ = K0 * K0 * (smb_y a ^ 104 * q) * (smb_y a)⁻¹ := by field_simp
        _ ≤ K0 * K0 * 1 * (smb_y a)⁻¹ := by gcongr; exact X.yq (by norm_num)
        _ = _ := by ring
    calc _ = smc_β F K0 a 0 ^ (2 * m) * (√(smc_c3 (k + (F.q.P + 6)) K0) * (B * (K0 + 40000)) * (smc_β F K0 a 0 * (a * smb_s F a)⁻¹ * smb_y a ^ 2 * q)) := by rw [pow_succ]; field_simp
      _ ≤ smc_β F K0 a 0 ^ (2 * m) * (√(smc_c3 (k + (F.q.P + 6)) K0) * (B * (K0 + 40000)) * (K0 * K0 * (smb_y a)⁻¹)) := by gcongr
      _ = _ := by ring
  calc _ ≤ smc_cJ k F.q.P K0 m * (smc_β F K0 a 0 ^ (2 * m) * (65 * (C * (B * cl * (1 + K0) * (smb_y a)⁻¹))) + smc_β F K0 a 0 ^ (2 * m) * (√(smc_c3 (k + (F.q.P + 6)) K0) * K0 * K0 * (B * (K0 + 40000)) * (smb_y a)⁻¹)) := by gcongr
    _ = _ := by rw [βp]; ring

end

section
open MeasureTheory Filter Topology Finset FlatTriviality
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}
variable {M C CΘ : ℝ} {c' : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}
lemma smc_Yy.pw (Y : smc_Yy F K0 k Pl a t) (x : F.Site a) : 0 ≤ F.p a * F.om a x ∧ F.p a * F.om a x ≤ F.Ct * a ^ 2 * (F.Om a x ^ 2 + 2 / smb_y a ^ 200) ∧ F.p a * F.om a x ≤ 5 * F.Ct * a ^ 2 := by
  obtain ⟨t0, t1, t2⟩ := Y.th x
  have Ct0 := Y.B.Ct.le
  rw [Y.pom, smb_y200 Y.Z.l1]
  refine ⟨by positivity, by gcongr, ?_⟩
  calc _ ≤ F.Ct * a ^ 2 * 5 := by gcongr
    _ = _ := by ring

/-- `ĝ²/L^{2J} ≤ 18 L² a²/y^200`, `ĝ/L^J ≤ 5 L a/y^100`, `a L^J ≤ 3/y^100`. -/
lemma smc_Yy.LJ (Y : smc_Yy F K0 k Pl a t) : F.g a ^ 2 / (F.L : ℝ) ^ (2 * F.J a) ≤ a ^ 2 * (18 * F.L ^ 2 / smb_y a ^ 200) ∧ F.g a / (F.L : ℝ) ^ F.J a ≤ a * (5 * F.L / smb_y a ^ 100) ∧ a * (F.L : ℝ) ^ F.J a ≤ 3 / smb_y a ^ 100 := by
  have a0 := Y.a0; have y1 := Y.y1; have g0 := Y.Z.g0
  have y0 : 0 < smb_y a := by linarith
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs Y.B Y.Z
  have L0 : (0 : ℝ) < F.L := by have := Y.B.L1; exact_mod_cast (by omega : 0 < F.L)
  have e : (F.L : ℝ) ^ (2 * F.J a) = ((F.L : ℝ) ^ F.J a) ^ 2 := by rw [← pow_mul, mul_comm]
  have e2 : smb_y a ^ 200 = (smb_y a ^ 100) ^ 2 := by rw [← pow_mul]
  have h1 : F.g a ^ 2 / (F.L : ℝ) ^ (2 * F.J a) ≤ a ^ 2 * (18 * F.L ^ 2 / smb_y a ^ 200) := by
    rw [div_le_iff₀ (by positivity)]
    calc F.g a ^ 2 = F.g a * F.g a := sq _
      _ ≤ (2 * F.L ^ 2 * (a ^ 2 * (F.L : ℝ) ^ (2 * F.J a))) * (9 / smb_y a ^ 200) := mul_le_mul Y.Z.J2 i4 g0.le (by positivity)
      _ = _ := by ring
  refine ⟨h1, abs_le_of_sq_le_sq' ?_ (by positivity) |>.2, abs_le_of_sq_le_sq' ?_ (by positivity) |>.2⟩
  · rw [div_pow, ← e]
    refine h1.trans ?_
    rw [mul_pow, div_pow, ← e2]
    gcongr
    nlinarith [sq_nonneg (F.L : ℝ)]
  · rw [mul_pow, ← e, div_pow, ← e2]
    refine Y.Z.J1.trans (i4.trans (le_of_eq (by norm_num)))

set_option maxRecDepth 20000 in
lemma smc_Cx.ϖs (X : smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ) (x : F.Site a) :
    |ϖ x| ≤ C * (18 * F.L ^ 2 + 24 * F.Ct) * a ^ 2 * (1 / smb_y a ^ 200 + F.Om a x ^ 2 / smb_y a ^ 100) := by
  have Y := X.Y
  have a0 := Y.a0; have y1 := Y.y1; have C0 := X.C0; have Ct0 := Y.B.Ct.le
  have y0 : 0 < smb_y a := by linarith
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs Y.B Y.Z
  obtain ⟨j1, j2, j3⟩ := Y.LJ
  obtain ⟨p0, p1, p2⟩ := Y.pw x
  have yy : smb_y a ^ 100 ≤ smb_y a ^ 200 := pow_le_pow_right₀ y1 (by norm_num)
  have y1' : 1 ≤ smb_y a ^ 100 := one_le_pow₀ y1
  set z := smb_y a ^ 100 with hz
  set w := smb_y a ^ 200 with hw
  have z0 : 0 < z := by linarith
  have w0 : 0 < w := by linarith
  have h1 : a * (F.L : ℝ) ^ F.J a + F.g a ≤ 12 / z := by
    have : 9 / w ≤ 9 / z := div_le_div_of_nonneg_left (by norm_num) z0 yy
    calc _ ≤ 3 / z + 9 / z := by linarith
      _ = _ := by ring
  have h := X.Co.ϖb x
  have o := sq_nonneg (F.Om a x)
  calc _ ≤ C * (a ^ 2 * (18 * F.L ^ 2 / w)) + C * (12 / z) * (F.Ct * a ^ 2 * (F.Om a x ^ 2 + 2 / w)) := by
        refine h.trans (add_le_add ?_ ?_)
        · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left j1 C0
        · exact mul_le_mul (mul_le_mul_of_nonneg_left h1 C0) p1 p0 (by positivity)
    _ = C * a ^ 2 * (18 * F.L ^ 2 * (1 / w) + 12 * F.Ct * (F.Om a x ^ 2 / z) + 24 * F.Ct * (1 / w * (1 / z))) := by ring
    _ ≤ C * a ^ 2 * (18 * F.L ^ 2 * (1 / w) + 12 * F.Ct * (F.Om a x ^ 2 / z) + 24 * F.Ct * (1 / w * 1)) := by
        gcongr; rw [div_le_one z0]; exact y1'
    _ ≤ C * a ^ 2 * ((18 * F.L ^ 2 + 24 * F.Ct) * (1 / w) + (18 * F.L ^ 2 + 24 * F.Ct) * (F.Om a x ^ 2 / z)) := by
        have q : 0 ≤ F.Om a x ^ 2 / z := by positivity
        have q2 : (0 : ℝ) ≤ (F.L : ℝ) ^ 2 * (F.Om a x ^ 2 / z) := by positivity
        have q3 : 0 ≤ F.Ct * (F.Om a x ^ 2 / z) := by positivity
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = _ := by ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The error of the force on typical fields. -/
theorem smc_r0 (F : sm_Fam) (K0 M C : ℝ) (k c' : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t CΘ : ℝ} {Pl : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}, smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ →
    ∑ x : F.Site a, (a * smc_cU k F.q.P K0 * (F.Om a x * smc_ζz F a x)) * (C * sh_u (4 * M) (F.g a) ^ 9 * F.g a ^ 3 / ((F.L : ℝ) ^ F.J a) ^ 3 + sh_u (4 * M) (F.g a) / smb_s F a *
      (27 * (C * F.g a * ((F.L : ℝ) ^ F.J a) ^ 2 * ((sh_u (4 * M) (F.g a) / smb_s F a) ^ 2 + 2 / ((F.L : ℝ) ^ F.J a * smb_s F a) + 2 / (smb_s F a : ℝ) ^ 2))) * (F.p a * F.om a x)) ≤ Cr / smb_y a ^ 60 := by
  refine ⟨smc_cU k F.q.P K0 * (C * (4 * M) ^ 9 * 90 * F.L ^ 3 * K0 + 27 * C * 5 * (4 * M) ^ 3 * 9 * F.Ct * K0 * (4 * 40000 + 2 * K0)) * (if 0 ≤ C ∧ 1 ≤ M ∧ 1 ≤ K0 ∧ 0 ≤ F.Ct then 1 else 0), ?_, ?_⟩
  · split_ifs with h
    · obtain ⟨h1, h2, h3, h4⟩ := h
      have cU0 : 0 ≤ smc_cU k F.q.P K0 := by unfold smc_cU; positivity
      positivity
    · simp
  intro a t CΘ Pl QW Q3 EY ωQ Ker ϖ zb Θ X
  have Y := X.Y
  have a0 := Y.a0; have s1 := Y.s1; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have C0 := X.C0; have Ct0 := Y.B.Ct.le; have g0 := Y.Z.g0
  rw [ite_eq_left ⟨C0, X.M1, K1, Ct0⟩, mul_one]
  have l0 : 0 < bx_LL a := by linarith
  have y0 : 0 < smb_y a := by linarith
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have M0 : 0 ≤ 4 * M := by linarith [X.M1]
  have cU0 : 0 ≤ smc_cU k F.q.P K0 := by unfold smc_cU; positivity
  have L0 : (0 : ℝ) < F.L := by have := Y.B.L1; exact_mod_cast (by omega : 0 < F.L)
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs Y.B Y.Z
  obtain ⟨j1, j2, j3⟩ := Y.LJ
  have hP := X.hc
  have u9 := (X.u (n := 9) (by omega)).1
  have u3 := (X.u (n := 3) (by omega)).1
  have u1 : 1 ≤ sh_u (4 * M) (F.g a) := smb_u1 Y.Z (by linarith [X.M1])
  set u := sh_u (4 * M) (F.g a) with hu
  set J := (F.L : ℝ) ^ F.J a with hJ
  have J0 : 0 < J := by positivity
  have JS : J ≤ smb_s F a := Y.LS
  set S : ℝ := (smb_s F a : ℝ) with hS
  have w0 : ∀ x : F.Site a, 0 ≤ F.Om a x * smc_ζz F a x := fun x => mul_nonneg (smb_Om_pos x).le (smc_ζz0 l0 x).1.le
  -- first part
  have e1 : C * u ^ 9 * F.g a ^ 3 / J ^ 3 ≤ C * (4 * M) ^ 9 * 90 * F.L ^ 3 * (a ^ 3 * smb_y a / smb_y a ^ 300) := by
    have j1' : F.g a ^ 2 / J ^ 2 ≤ a ^ 2 * (18 * F.L ^ 2 / smb_y a ^ 200) := by rw [hJ, ← pow_mul, mul_comm (F.J a)]; exact j1
    calc _ = C * u ^ 9 * ((F.g a ^ 2 / J ^ 2) * (F.g a / J)) := by field_simp
      _ ≤ C * ((4 * M) ^ 9 * smb_y a) * ((a ^ 2 * (18 * F.L ^ 2 / smb_y a ^ 200)) * (a * (5 * F.L / smb_y a ^ 100))) := by gcongr
      _ = _ := by rw [show 300 = 200 + 100 by norm_num, pow_add]; field_simp; ring
  -- second part
  have e2 : u / S * (27 * (C * F.g a * J ^ 2 * ((u / S) ^ 2 + 2 / (J * S) + 2 / S ^ 2))) ≤ 27 * C * 5 * (4 * M) ^ 3 * 9 * (smb_y a / smb_y a ^ 200 / S) := by
    have h1 : J ^ 2 * ((u / S) ^ 2 + 2 / (J * S) + 2 / S ^ 2) ≤ 5 * u ^ 2 := by
      have h2 : J / S ≤ 1 := (div_le_one s0).2 JS
      have h3 : 0 ≤ J / S := by positivity
      have h4 : (J / S) ^ 2 ≤ 1 := pow_le_one₀ h3 h2
      have h5 : 1 ≤ u ^ 2 := one_le_pow₀ u1
      calc _ = u ^ 2 * (J / S) ^ 2 + 2 * (J / S) + 2 * (J / S) ^ 2 := by field_simp
        _ ≤ u ^ 2 * 1 + 2 * 1 + 2 * 1 := by gcongr
        _ ≤ _ := by linarith
    calc _ = 27 * C * F.g a * (J ^ 2 * ((u / S) ^ 2 + 2 / (J * S) + 2 / S ^ 2)) * (u / S) := by ring
      _ ≤ 27 * C * F.g a * (5 * u ^ 2) * (u / S) := by gcongr
      _ = 27 * C * 5 * F.g a * u ^ 3 / S := by ring
      _ ≤ 27 * C * 5 * (9 / smb_y a ^ 200) * ((4 * M) ^ 3 * smb_y a) / S := by gcongr
      _ = _ := by ring
  set A1 := C * (4 * M) ^ 9 * 90 * F.L ^ 3 with hA1
  set A2 := 27 * C * 5 * (4 * M) ^ 3 * 9 with hA2
  have A10 : 0 ≤ A1 := by positivity
  have A20 : 0 ≤ A2 := by positivity
  have sO := Y.sΩζ
  have sO3 : a ^ 4 * ∑ x : F.Site a, F.O3 a x ≤ 40000 := by
    have h2 := smb_O3_sum (F := F) a0 (by linarith [Y.a4])
    rw [le_div_iff₀ (by positivity)] at h2; linarith
  have loc : ∀ x : F.Site a, F.Om a x * smc_ζz F a x * (F.Om a x ^ 2 + 2 / smb_y a ^ 200) ≤ 4 * F.O3 a x + 2 * (F.Om a x * smc_ζz F a x) / smb_y a ^ 200 := fun x => by
    have h1 : F.Om a x ^ 3 * smc_ζz F a x ≤ 4 * F.Om a x ^ 3 := by
      have := smb_Om_pos (F := F) x
      calc _ ≤ F.Om a x ^ 3 * 1 := by gcongr; exact (smc_ζz0 l0 x).2
        _ ≤ _ := by have : 0 ≤ F.Om a x ^ 3 := by positivity
                    linarith
    unfold sm_Fam.O3
    calc _ = F.Om a x ^ 3 * smc_ζz F a x + 2 * (F.Om a x * smc_ζz F a x) / smb_y a ^ 200 := by ring
      _ ≤ _ := by linarith
  have e3 : ∀ x : F.Site a, (a * smc_cU k F.q.P K0 * (F.Om a x * smc_ζz F a x)) * (C * u ^ 9 * F.g a ^ 3 / J ^ 3 + u / S * (27 * (C * F.g a * J ^ 2 * ((u / S) ^ 2 + 2 / (J * S) + 2 / S ^ 2))) * (F.p a * F.om a x)) ≤
      smc_cU k F.q.P K0 * (A1 * (smb_y a / smb_y a ^ 300) * (a ^ 4 * (F.Om a x * smc_ζz F a x)) + A2 * F.Ct * (smb_y a / smb_y a ^ 200 / (a * S)) * (4 * (a ^ 4 * F.O3 a x) + 2 * (a ^ 4 * (F.Om a x * smc_ζz F a x)) / smb_y a ^ 200)) := fun x => by
    obtain ⟨p0, p1, p2⟩ := Y.pw x
    have w := w0 x
    calc _ ≤ (a * smc_cU k F.q.P K0 * (F.Om a x * smc_ζz F a x)) * (A1 * (a ^ 3 * smb_y a / smb_y a ^ 300) + A2 * (smb_y a / smb_y a ^ 200 / S) * (F.Ct * a ^ 2 * (F.Om a x ^ 2 + 2 / smb_y a ^ 200))) := by gcongr
      _ = smc_cU k F.q.P K0 * (A1 * (smb_y a / smb_y a ^ 300) * (a ^ 4 * (F.Om a x * smc_ζz F a x)) + A2 * F.Ct * (smb_y a / smb_y a ^ 200 / (a * S)) * a ^ 4 * (F.Om a x * smc_ζz F a x * (F.Om a x ^ 2 + 2 / smb_y a ^ 200))) := by field_simp
      _ ≤ smc_cU k F.q.P K0 * (A1 * (smb_y a / smb_y a ^ 300) * (a ^ 4 * (F.Om a x * smc_ζz F a x)) + A2 * F.Ct * (smb_y a / smb_y a ^ 200 / (a * S)) * a ^ 4 * (4 * F.O3 a x + 2 * (F.Om a x * smc_ζz F a x) / smb_y a ^ 200)) := by gcongr; exact loc x
      _ = _ := by ring
  refine (sum_le_sum fun x _ => e3 x).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib, ← sum_div, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
  have li : (a * S)⁻¹ ≤ K0 * smb_y a ^ 51 := Y.li
  rw [← smb_y200 l1] at sO
  have n1 : 0 ≤ ∑ i : F.Site a, F.O3 a i := sum_nonneg fun i _ => (smb_O3_pos i).le
  have n2 : 0 ≤ ∑ i : F.Site a, F.Om a i * smc_ζz F a i := sum_nonneg fun i _ => w0 i
  have K00 : 0 ≤ K0 := by linarith
  calc _ ≤ smc_cU k F.q.P K0 * (A1 * (smb_y a / smb_y a ^ 300) * (K0 * smb_y a * smb_y a ^ 200) + A2 * F.Ct * (smb_y a / smb_y a ^ 200 * (K0 * smb_y a ^ 51)) * (4 * 40000 + 2 * (K0 * smb_y a * smb_y a ^ 200) / smb_y a ^ 200)) := by
        rw [div_eq_mul_inv _ (a * S)]; gcongr
    _ = smc_cU k F.q.P K0 * (A1 * K0 * (1 / smb_y a ^ 98) + A2 * F.Ct * K0 * (4 * 40000 * (1 / smb_y a ^ 148) + 2 * K0 * (1 / smb_y a ^ 147))) := by
        rw [show 300 = 200 + 2 + 98 by norm_num, pow_add, pow_add, show smb_y a ^ 200 = smb_y a ^ 51 * smb_y a * smb_y a ^ 148 by rw [← pow_succ, ← pow_add], show smb_y a ^ 148 = smb_y a * smb_y a ^ 147 by rw [← pow_succ']]
        field_simp
    _ ≤ smc_cU k F.q.P K0 * (A1 * K0 * (1 / smb_y a ^ 60) + A2 * F.Ct * K0 * (4 * 40000 * (1 / smb_y a ^ 60) + 2 * K0 * (1 / smb_y a ^ 60))) := by
        have h : ∀ n : ℕ, 60 ≤ n → 1 / smb_y a ^ n ≤ 1 / smb_y a ^ 60 := fun n hn => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ y1 hn)
        have h1 := h 98 (by norm_num); have h2 := h 148 (by norm_num); have h3 := h 147 (by norm_num)
        gcongr
    _ = _ := by ring

end

section
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}
lemma smc_L2sum (A : smb_At F a t k) {ι : Type*} [Fintype ι] (c : ι → ℝ) {f : ι → F.Fld a → ℝ} (hf : ∀ i, smc_Po (f i)) {B : ℝ} (hB : ∀ i, ∫ χ, f i χ ^ 2 ∂F.law a t ≤ B ^ 2) :
    ∫ χ, (∑ i, c i * f i χ) ^ 2 ∂F.law a t ≤ ((∑ i, |c i|) * B) ^ 2 := by
  set S := ∑ i, |c i| with hS
  have S0 : 0 ≤ S := sum_nonneg fun i _ => abs_nonneg _
  have pt : ∀ χ, (∑ i, c i * f i χ) ^ 2 ≤ S * ∑ i, |c i| * f i χ ^ 2 := fun χ => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => √|c i|) fun i => √|c i| * |f i χ|
    have e1 : ∀ i, √|c i| ^ 2 = |c i| := fun i => Real.sq_sqrt (abs_nonneg _)
    simp only [mul_pow, e1, sq_abs] at h
    refine le_trans ?_ h
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))) 2
    rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
  have i1 : ∀ i, Integrable (fun χ => |c i| * f i χ ^ 2) (F.law a t) := fun i => (((hf i).pow 2).intN A).const_mul _
  calc _ ≤ ∫ χ, S * ∑ i, |c i| * f i χ ^ 2 ∂F.law a t :=
        integral_mono (((smc_Po.sum univ fun i _ => (hf i).cmul (c i)).pow 2).intN A) ((integrable_finsetSum _ fun i _ => i1 i).const_mul _) pt
    _ = S * ∑ i, |c i| * ∫ χ, f i χ ^ 2 ∂F.law a t := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => i1 i]; simp only [integral_const_mul]
    _ ≤ S * ∑ i, |c i| * B ^ 2 := by gcongr with i _; exact hB i
    _ = _ := by rw [← sum_mul, mul_pow, sq S]; ring

/-- One field and its cube against `X^D`. -/
lemma smc_Yy.pt (Y : smc_Yy F K0 k Pl a t) (p D : ℕ) (x : F.Site a) :
    ∫ χ, (χ x ^ p * smc_X F a χ ^ D) ^ 2 ∂F.law a t ≤ (√((p + D + (p + D) - 1)‼ : ℝ) * ((√K0 / smb_s F a) ^ p * smc_β F K0 a 0 ^ D)) ^ 2 := by
  have s0 : (0 : ℝ) < smb_s F a := by linarith [Y.s1]
  have h := smc_mom Y.mm (smb_dl x) (v := √K0 / smb_s F a) (by positivity) (by rw [div_pow, Real.sq_sqrt (by linarith [Y.K1])]; exact Y.al x) p D
  have e : ∀ χ : F.Fld a, ∑ z, smb_dl x z * χ z = χ x := fun χ => smb_dl_ap x χ
  simp only [e] at h
  rw [mul_pow (√_), Real.sq_sqrt (by positivity)]; exact h

lemma smc_Yy.w1 (Y : smc_Yy F K0 k Pl a t) (hy : 10 ^ 4 ≤ smb_y a) : 4 * √(bx_LL a) + 1 ≤ bx_LL a := by
  have l1 := Y.Z.l1
  have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
  have q1 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
  nlinarith

variable {M C CΘ : ℝ} {c' : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}
lemma smc_Yy.tl' (Y : smc_Yy F K0 k Pl a t) (x : F.Site a) (hx : F.nr a x ≤ bx_LL a) : |F.p a * F.tl a t x| ≤ a ^ 2 * (12 + K0) := by
  have l1 := Y.Z.l1; have K1 := Y.K1
  obtain ⟨τ0, τ1⟩ := Y.tau
  have h := Y.tl x hx
  have o := smb_Om_pos x; have o2 := smb_Om2 x
  have h2 : bx_LL a ^ 3 / F.side a ^ 2 ≤ 1 := by
    have : bx_LL a ^ 2 ≤ F.side a := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) Y.sd
    rw [div_le_one (by have : 0 < bx_LL a ^ 2 := by positivity
                       have : 0 < F.side a := by linarith
                       positivity)]
    calc _ ≤ (bx_LL a ^ 2) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ _ := by gcongr
  have h3 : a ^ 2 * (-(2 * F.tau a t) * F.Om a x ^ 2) ≤ a ^ 2 * 12 := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
    have : -(2 * F.tau a t) * F.Om a x ^ 2 ≤ 3 * 2 ^ 2 := by gcongr; linarith
    linarith
  have h4 : 0 ≤ a ^ 2 * (-(2 * F.tau a t) * F.Om a x ^ 2) := mul_nonneg (sq_nonneg a) (mul_nonneg (by linarith) (sq_nonneg _))
  have h5 : a ^ 2 * (K0 * (bx_LL a ^ 3 / F.side a ^ 2)) ≤ a ^ 2 * K0 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by linarith) h2) (sq_nonneg a)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
lemma smc_lcb (F : sm_Fam) (K0 M C Cd : ℝ) (k c' : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t CΘ : ℝ} {Pl : ℕ} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : F.Site a → ℝ}
    {Ker : ∀ i : Fin 33, F.Site a → (Fin (2 * i + 1) → F.Site a) → ℝ} {ϖ : F.Site a → ℝ} {zb : ℝ} {Θ : F.Fld a → ℝ}, smc_Cx F K0 M C CΘ k Pl c' a t QW Q3 EY ωQ Ker ϖ zb Θ →
    ∀ {g : F.Site a → ℝ}, smc_Dir F a √(bx_LL a) Cd g → ∀ x, |smc_lc F a t ϖ zb g x - 3 * F.G a * F.C1 a 0 0 * smc_U F a g x| ≤ Cr * a ^ 3 * smb_y a ^ 102 * (if F.nr a x ≤ bx_LL a then F.Om a x else 0) ∧
      |smc_U F a g x| ≤ Cr * a * (if F.nr a x ≤ bx_LL a then F.Om a x else 0) := by
  refine ⟨|Cd| * (2 + (12 + |K0|) + 5 * (|C| * (18 * F.L ^ 2 + 24 * |F.Ct|)) + 9 * |C| + 27 * |K0| ^ 3), by positivity, ?_⟩
  intro a t CΘ Pl QW Q3 EY ωQ Ker ϖ zb Θ X g R x
  have Y := X.Y
  have a0 := Y.a0; have s1 := Y.s1; have y1 := Y.y1; have l1 := Y.Z.l1; have K1 := Y.K1; have C0 := X.C0; have Ct0 := Y.B.Ct.le; have g0 := Y.Z.g0
  rw [abs_of_nonneg (by linarith [R.C1] : 0 ≤ Cd), abs_of_nonneg C0, abs_of_nonneg Ct0, abs_of_nonneg (by linarith : 0 ≤ K0)]
  have Cd1 := R.C1
  have w1 := Y.w1 X.y4
  have y0 : 0 < smb_y a := by linarith
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs Y.B Y.Z
  have o := smb_Om_pos x; have o2 := smb_Om2 x
  have G0 : 0 ≤ F.G a := by by_contra h; nlinarith [Y.Z.G1]
  have y2 : 1 ≤ smb_y a ^ 102 := one_le_pow₀ y1
  have G9 : F.G a ≤ 9 := i3.trans (div_le_self (by norm_num) (one_le_pow₀ y1))
  have g9 : F.g a ≤ 9 := i4.trans (div_le_self (by norm_num) (one_le_pow₀ y1))
  have bU : F.nr a x ≤ bx_LL a ∨ smc_U F a g x = 0 := by
    by_cases h : smc_U F a g x = 0
    · exact Or.inr h
    · exact Or.inl ((R.Us x h).trans (by linarith))
  set A : ℝ := 2 + (12 + K0) + 5 * (C * (18 * F.L ^ 2 + 24 * F.Ct)) + 9 * C + 27 * K0 ^ 3 with hA
  have A1 : 1 ≤ A := by
    have : 0 ≤ C * (18 * F.L ^ 2 + 24 * F.Ct) := by positivity
    have : 0 ≤ K0 ^ 3 := by positivity
    linarith
  by_cases hx : F.nr a x ≤ bx_LL a
  · rw [ite_eq_left hx]
    have b := R.Ub x
    constructor
    · have t1 : |a * smc_H g x| ≤ a ^ 3 * (Cd * F.Om a x) * 1 := by
        rw [abs_mul, abs_of_pos a0]
        calc _ ≤ a * (Cd * a ^ 2 * F.Om a x) := mul_le_mul_of_nonneg_left (R.Hb x) a0.le
          _ = _ := by ring
      have t2 : |F.p a * F.tl a t x * smc_U F a g x| ≤ a ^ 3 * (Cd * F.Om a x) * (12 + K0) := by
        rw [abs_mul]
        calc _ ≤ (a ^ 2 * (12 + K0)) * (a * (Cd * F.Om a x)) := mul_le_mul (Y.tl' x hx) b (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have t3 : |ϖ x * smc_U F a g x| ≤ a ^ 3 * (Cd * F.Om a x) * (5 * (C * (18 * F.L ^ 2 + 24 * F.Ct))) := by
        have h1 : |ϖ x| ≤ C * (18 * F.L ^ 2 + 24 * F.Ct) * a ^ 2 * 5 := by
          refine (X.ϖs x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have e1 : 1 / smb_y a ^ 200 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ y1
          have e2 : F.Om a x ^ 2 / smb_y a ^ 100 ≤ F.Om a x ^ 2 := div_le_self (by positivity) (one_le_pow₀ y1)
          nlinarith
        rw [abs_mul]
        calc _ ≤ (C * (18 * F.L ^ 2 + 24 * F.Ct) * a ^ 2 * 5) * (a * (Cd * F.Om a x)) := mul_le_mul h1 b (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have t4 : |zb * ∑ μ, st_L μ (smc_U F a g) x| ≤ a ^ 3 * (Cd * F.Om a x) * (9 * C) := by
        have h1 : |zb| ≤ C * 9 := X.Co.zbb.trans (mul_le_mul_of_nonneg_left g9 C0)
        rw [abs_mul]
        calc _ ≤ (C * 9) * (a ^ 3 * (Cd * F.Om a x)) := mul_le_mul h1 (R.Lb x) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have t5 : |3 * F.G a * F.C1 a 0 0 * smc_U F a g x| ≤ a ^ 3 * (Cd * F.Om a x) * (27 * K0 ^ 3 * smb_y a ^ 102) := by
        have h1 : |F.C1 a 0 0| ≤ K0 ^ 3 * a ^ 2 * smb_y a ^ 102 := by
          calc _ ≤ K0 / (smb_s F a : ℝ) ^ 2 := Y.c1
            _ = K0 * a ^ 2 * (a * smb_s F a)⁻¹ ^ 2 := by field_simp
            _ ≤ K0 * a ^ 2 * (K0 * smb_y a ^ 51) ^ 2 := by gcongr; exact Y.li
            _ = _ := by rw [mul_pow, ← pow_mul]; ring
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * F.G a)]
        calc _ ≤ (3 * 9) * (K0 ^ 3 * a ^ 2 * smb_y a ^ 102) * (a * (Cd * F.Om a x)) := by gcongr
          _ = _ := by ring
      have tri : ∀ p1 p2 p3 p4 p5 : ℝ, |p1 + (p2 + p3) - p4 - p5| ≤ |p1| + |p2| + |p3| + |p4| + |p5| := fun p1 p2 p3 p4 p5 => by
        rw [abs_le]; constructor <;> linarith [neg_abs_le p1, neg_abs_le p2, neg_abs_le p3, neg_abs_le p4, neg_abs_le p5, le_abs_self p1, le_abs_self p2, le_abs_self p3, le_abs_self p4, le_abs_self p5]
      unfold smc_lc
      rw [add_mul]
      refine (tri _ _ _ _ _).trans ((add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5).trans ?_)
      have w0 : 0 ≤ a ^ 3 * (Cd * F.Om a x) := by positivity
      calc _ = a ^ 3 * (Cd * F.Om a x) * ((1 + (12 + K0) + 5 * (C * (18 * F.L ^ 2 + 24 * F.Ct)) + 9 * C) * 1 + 27 * K0 ^ 3 * smb_y a ^ 102) := by ring
        _ ≤ a ^ 3 * (Cd * F.Om a x) * ((2 + (12 + K0) + 5 * (C * (18 * F.L ^ 2 + 24 * F.Ct)) + 9 * C) * smb_y a ^ 102 + 27 * K0 ^ 3 * smb_y a ^ 102) := by gcongr; norm_num
        _ = _ := by rw [hA]; ring
    · calc _ ≤ a * (Cd * F.Om a x) := b
        _ ≤ a * (Cd * F.Om a x) * A := le_mul_of_one_le_right (by positivity) A1
        _ = _ := by ring
  · rw [ite_eq_right hx, mul_zero, mul_zero]
    have hU := bU.resolve_left hx
    push Not at hx
    have h1 : smc_H g x = 0 := R.Hs x (by linarith)
    have h2 : ∑ μ, st_L μ (smc_U F a g) x = 0 := by by_contra h; have := R.Ls x h; linarith
    unfold smc_lc
    rw [hU, h1, h2]; simp

end
end RealTime.Mass.N
