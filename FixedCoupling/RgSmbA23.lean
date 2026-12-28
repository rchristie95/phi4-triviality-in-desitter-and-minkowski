import FixedCoupling.RgSmbA22
/-!
# P4, part 23: one spacing: from the last step and the local propagator to the bound of the average, `smb_scale1`
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ} {C ρ : ℝ} {J u : F.Site a → F.Site a → ℝ} {r : ℕ}

lemma smb_KU (H : smb_LPl F a C ρ J u) (r : ℕ) (y : F.Site a) : (F.C1 a)⁻¹.mulVec (smb_U r u) y = smb_β r y - ∑ x, smb_β r x * J x y := by
  have e : smb_U r u = ∑ x, smb_β r x • u x := by funext y; simp [smb_U, Finset.sum_apply]
  rw [e, Matrix.mulVec_sum, Finset.sum_apply]
  calc _ = ∑ x, smb_β r x * ((if y = x then 1 else 0) - J x y) := sum_congr rfl fun x _ => by rw [Matrix.mulVec_smul, Pi.smul_apply, H.eq, smul_eq_mul]
    _ = _ := by simp [mul_sub, sum_sub_distrib]

/-- The force error for the direction `U`. -/
lemma smb_scale_f {M Cw C' : ℝ} {c' : ℕ} (M1 : 1 ≤ M) (Z : smb_Sz F a) (B : sm_Base F) (s1 : 1 ≤ smb_s F a) (H : smb_LPl F a C ρ J u) (as : a * smb_s F a ≤ 1 / 200) (hρ : a * ρ ≤ 1) (r1 : 1 ≤ r) (C'0 : 0 < C')
    (lu : 0 < F.p a ∧ ∀ x, (0 ≤ F.p a * F.om a x ∧ F.p a * F.om a x ≤ Cw * a ^ 2) ∧ |F.p a * F.tl a t x| ≤ Cw * a ^ 2)
    {V₀ : (F.par a).Pot} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ} {ωQ : (F.par a).Site → ℝ} {Ker : ∀ i : Fin 33, (F.par a).Site → (Fin (2 * i + 1) → (F.par a).Site) → ℝ}
    {ϖ : (F.par a).Site → ℝ} {zb : ℝ}
    (L : sh_LastStep' (F.par a) (F.m a) C' (4 * M) (F.g a) V₀ (F.fl a t).1 (F.fl a t).2 QW Q3 EY) (T : sh_J (F.par a) (F.m a) C' c' (4 * M) (F.g a) (F.p a) (F.om a) (sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3) (sh_EE (F.par a) (F.m a) EY) ωQ Ker)
    (Co : sh_Coef (F.par a) (F.m a) a C' (F.g a) (F.G a) (F.p a) (F.tl a t) (F.om a) (F.fl a t).1 ϖ zb)
    (er : smb_err ((F.L : ℝ) ^ F.J a) (smb_s F a) C' c' (sh_u (4 * M) (F.g a)) (F.G a) (F.g a) a (Cw * a ^ 2) ≤ (smb_c4 C F.q.P 1 * (1.25 * 10 ^ 10))⁻¹ * a ^ 3) :
    ∀ χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a), |fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ (smb_U r u) +
      ∑ x, F.p a * F.tl a t x * smb_U r u x * χ x| ≤ a := fun χ hχ => by
  have a0 := Z.a0
  have C1 := H.C1
  have P2 : 2 ≤ (F.par a).q.P := by have := B.P8; change 2 ≤ F.q.P; omega
  have g0 := Z.g0
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  have u0 : 0 < sh_u (4 * M) (F.g a) := by
    refine Real.sqrt_pos.2 (mul_pos (by linarith) (Real.log_pos ((one_lt_inv₀ g0).2 (by linarith [Z.g3]))))
  obtain ⟨hU, hH⟩ := H.U_dir a0 Z.a1 s1 as hρ r1
  have f := smb_force1 P2 L T Co C'0.le g0.le a0.le (fun x => (lu.2 x).1) u0 (by rw [es]; exact_mod_cast s1) hχ hU
  rw [es] at f
  have e : ∑ x, F.p a * F.tl a t x * smb_U r u x * χ x = ∑ x, F.p a * F.tl a t x * χ x * smb_U r u x := sum_congr rfl fun x _ => by ring
  rw [e]
  have c0 : 0 < smb_c4 C F.q.P 1 := by unfold smb_c4; positivity
  have H0 : 0 ≤ ∑ y : F.Site a, smb_c4 C F.q.P 1 * ∑ x : F.Site a, smb_β r x * smb_h a (smb_s F a) (y - x) := sum_nonneg fun y _ => mul_nonneg c0.le (sum_nonneg fun x _ => mul_nonneg (smb_β_nn x) (smb_h_nn _ _ _))
  refine f.trans ?_
  calc _ ≤ (smb_c4 C F.q.P 1 * (1.25 * 10 ^ 10))⁻¹ * a ^ 3 * (smb_c4 C F.q.P 1 * (1.25 * 10 ^ 10) / a ^ 2) := mul_le_mul er hH H0 (by positivity)
    _ = a := by field_simp

/-- The bound at one spacing. -/
theorem smb_scale1 (B : sm_Base F) (A : smb_At F a t k) (Lw : smb_Law F a t) (hK : (F.C1 a)⁻¹.IsSymm) (Z : smb_Sz F a) {η : ℝ} (col : ∀ u : F.Site a, |∑ x, F.kk a x u - 1| ≤ η) (H : smb_LPl F a C ρ J u)
    {R Cw C' M C₀ : ℝ} {c' : ℕ} (R0 : 0 < R) (hρ : ρ = R / a) (hC : C * R ≤ 1) (hs : a * smb_s F a ≤ R) (as : a * smb_s F a ≤ 1 / 200) (Cw0 : 0 ≤ Cw) (M1 : 1 ≤ M) (C'0 : 0 < C') (C₀0 : 0 < C₀)
    (lu : 0 < F.p a ∧ ∀ x, (0 ≤ F.p a * F.om a x ∧ F.p a * F.om a x ≤ Cw * a ^ 2) ∧ |F.p a * F.tl a t x| ≤ Cw * a ^ 2)
    {V₀ : (F.par a).Pot} (LO : sh_LastOut (F.par a) (F.m a) a C' c' (4 * M) (F.g a) (F.G a) (F.p a) (F.tl a t) (F.om a) V₀ (F.fl a t).1 (F.fl a t).2)
    (er : smb_err ((F.L : ℝ) ^ F.J a) (smb_s F a) C' c' (sh_u (4 * M) (F.g a)) (F.G a) (F.g a) a (Cw * a ^ 2) ≤ (smb_c4 C F.q.P 1 * (1.25 * 10 ^ 10))⁻¹ * a ^ 3)
    (cΘ : ∃ Θ : (F.par a).Fld → ℝ, sh1_Cut (sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a))) C₀ Θ ∧ (∀ χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a), Θ χ = 1) ∧ tsupport Θ ⊆ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a))
    (r1 : 1 ≤ r) (kr : k * smb_s F a ≤ r) (hr : a * r ≤ 4) (hθ : 81 * (k : ℝ) ^ 6 * smb_s F a / r + η ≤ 1 / 2 ^ 17)
    {P : ℝ} (hP : (F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ ≤ P ^ 2) (P0 : 0 ≤ P) (P1 : P * r ≤ smb_s F a)
    (hκ : 16 * (smb_c1 k * (16000 * Cw * C ^ 3 * R ^ 2) ^ 2) * 429981696 ≤ 1 / 4) (hc1 : 8 * (2 * smb_c1 k * P) * 429981696 ≤ 1 / 4) :
    a ^ 2 * smb_Q F a t r / (r : ℝ) ^ 8 ≤ (32 * (smb_c1 k * (625 * C) ^ 2 / R ^ 8 * 10 ^ 19) + 32) * (a ^ 2 * (1 + F.S a t)) + (32 * (625 * C₀ * C) ^ 2 + 16 * (10 ^ 9 * C) + 3072) / (r : ℝ) ^ 2 := by
  have a0 := Z.a0
  have C1 := H.C1
  have r0 : (0 : ℝ) < r := by exact_mod_cast r1
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast A.K.s1
  have c10 := smb_c1_pos A.K.k1
  have k1 := A.K.k1
  have S0 := smb_S_nn B A
  have sr : smb_s F a ≤ 2 * r := by nlinarith
  have aρ : a * ρ = R := by rw [hρ]; field_simp
  have R1 : R ≤ 1 := (le_mul_of_one_le_left R0.le C1).trans hC
  obtain ⟨⟨QW, Q3, EY, L, ωQ, Ker, T⟩, ϖ, zb, Co⟩ := LO
  obtain ⟨Θ, h1, h2, h3⟩ := cΘ
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  have lg : 1 ≤ Real.log (F.g a)⁻¹ := by
    have : 2 ≤ Real.log (bx_LL a) := by
      rw [Real.le_log_iff_exp_le (by linarith [Z.l1])]
      have := Real.exp_one_lt_d9
      have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [e]; nlinarith [Z.l1, Real.exp_pos 1]
    linarith [Z.logg]
  have v1 : 1 ≤ sh_u M (F.g a) := by unfold sh_u; exact Real.one_le_sqrt.2 (by nlinarith)
  have sc := smb_score1 (β := smb_β r) (h := fun y => ∑ x, smb_β r x * J x y) (τ := fun x => F.p a * F.tl a t x * smb_U r u x) (U := smb_U r u) B A hK L C₀0.le h1 h2 h3 (smb_KU H r) a0.le
    (smb_scale_f M1 Z B A.K.s1 H as (by linarith) r1 C'0 lu L T Co er)
  have sP : √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) ≤ P := (Real.sqrt_le_sqrt hP).trans_eq (Real.sqrt_sq P0)
  have ph := H.U_ph A.K.s1 r1 (by linarith : 0 < sh_u M (F.g a))
  rw [es] at sc
  have D0 := smb_D_nn B A.O (r := r)
  have t3 := smb_tβ B A r1 sr hr
  have n0 := smb_N_nn (F := F) (a := a) (t := t) (smb_β r)
  have f1 : C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / smb_s F a) (smb_U r u) * √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) ≤ 625 * C₀ * C / r := by
    calc _ ≤ C₀ * (625 * C / (sh_u M (F.g a) * smb_s F a)) * P := mul_le_mul (mul_le_mul_of_nonneg_left ph C₀0.le) sP (Real.sqrt_nonneg _) (by positivity)
      _ ≤ C₀ * (625 * C / (1 * smb_s F a)) * P := by gcongr
      _ = 625 * C₀ * C * (P / smb_s F a) := by field_simp
      _ ≤ 625 * C₀ * C * (1 / r) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ s0 r0]; linarith
      _ = _ := by ring
  have f2 : √3 * F.GGk a t (smb_β r) (smb_β r) * √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) ≤ 2 * smb_c1 k * P * smb_D F a t r := by
    have s3 : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc _ ≤ 2 * (smb_c1 k * smb_D F a t r) * P := by
          have := smb_GGk_nn B (t := t) (by linarith [A.O.r1]) (smb_β r) (smb_β r)
          gcongr
      _ = _ := by ring
  have key : smb_N F a t (smb_β r) ^ 2 ≤ smb_N F a t (smb_β r) * (smb_N F a t (fun y => ∑ x, smb_β r x * J x y) + smb_N F a t (fun x => F.p a * F.tl a t x * smb_U r u x) + a + 625 * C₀ * C / r)
      + 10 ^ 9 * C / (r : ℝ) ^ 2 + 2 * smb_c1 k * P * smb_D F a t r :=
    sc.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl f1) n0) (H.U_β A.K.s1 r1)) f2)
  have lo := smb_low B A Lw col r1 kr (by linarith) hθ
  have tU := smb_tU B A H r1 sr hr hρ Cw0 (q := fun x => F.p a * F.tl a t x) fun x => (lu.2 x).2
  have tJ := smb_tJ B A H r1 R0 hρ hC hs
  have A0 : 0 ≤ a ^ 2 * smb_Q F a t r / (r : ℝ) ^ 8 := by have := smb_Q_nn B (t := t) (by linarith [A.O.r1]) r; positivity
  have fin := smb_arith n0 (smb_N_nn _) (smb_N_nn _) a0.le (by positivity) lo key (smb_D_le B A r1 (by linarith)) (by positivity) tU (by positivity) hκ hc1 A0
  set κ := smb_c1 k * (16000 * Cw * C ^ 3 * R ^ 2) ^ 2 with hκd
  set c1' := 2 * smb_c1 k * P with hcd
  have k2 : 32 * κ + 16 * c1' ≤ 48 := by nlinarith
  have k3 : (32 * κ + 16 * c1') * (64 / (r : ℝ) ^ 2) ≤ 48 * (64 / (r : ℝ) ^ 2) := mul_le_mul_of_nonneg_right k2 (by positivity)
  have k4 : a ^ 2 ≤ a ^ 2 * (1 + F.S a t) := le_mul_of_one_le_right (by positivity) (by linarith)
  refine fin.trans ?_
  calc _ ≤ 32 * (smb_c1 k * (625 * C) ^ 2 / R ^ 8 * 10 ^ 19 * (a ^ 2 * (1 + F.S a t)) + a ^ 2 * (1 + F.S a t) + (625 * C₀ * C / r) ^ 2) + 16 * (10 ^ 9 * C / (r : ℝ) ^ 2) + 48 * (64 / (r : ℝ) ^ 2) := by linarith
    _ = _ := by ring
end Rg
