import FixedCoupling.RgSmcC14
/-!
# Prop. A, part C15: sizes of `pω`, `ϖ`; the error of the force on typical fields
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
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
end Rg
