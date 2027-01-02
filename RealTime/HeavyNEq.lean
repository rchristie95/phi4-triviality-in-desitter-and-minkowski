import RealTime.MassNEq
import RealTime.HeavyNI
/-!
# Negative `t`: the equation for the second moment

If `S` at `t = 0` is bounded, then `2(1-τ) S_t/r_a → 𝗏` uniformly in `-C_t/4 ≤ τ ≤ 0` (`sm_eqN`). The cubic row and the row of `ϖ` are small by Newman's inequality alone, because `ĝ Λ² → 0`.
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace RealTime.Heavy.N
open RealTime.Mass.N RealTime.Heavy
open Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

/-- **The cubic row by Newman's inequality**: relative size `ĝ Λ²`. -/
lemma cu_row (Y : smc_Yy F K0 k Pl a t) (G0 : 0 ≤ F.G a) {Cd : ℝ} {g : F.Site a → ℝ} (R : smc_Dir F a √(bx_LL a) Cd g) :
    |∫ χ, smc_cu F a g χ * smc_X F a χ ^ (2 * 0 + 1) ∂F.law a t| ≤ F.G a * (4 * smc_c9 (2 * 0 + 1) * K0 * Cd * ((a * smb_s F a : ℝ)⁻¹) ^ 2 * smb_T F a t (4 * √(bx_LL a))) := by
  have a0 := Y.a0; have K1 := Y.K1
  have s0 : (0 : ℝ) < smb_s F a := by linarith [Y.s1]
  have Cd0 : 0 ≤ Cd := by linarith [R.C1]
  have c0 := smc_c9_1 (2 * 0 + 1)
  have r0 : 0 ≤ F.ra a := by linarith [Y.A.O.r1]
  have κ0 : ∀ x : F.Site a, 0 ≤ smb_κ F a t x := fun x => smb_GGk_nn Y.B r0 _ _
  have v2 : (√K0 / smb_s F a) ^ 2 = K0 / (smb_s F a : ℝ) ^ 2 := by rw [div_pow, Real.sq_sqrt (by linarith)]
  have h3 : ∀ x, |∫ χ, χ x ^ 3 * smc_X F a χ ^ (2 * 0 + 1) ∂F.law a t| ≤ smc_c9 (2 * 0 + 1) * (K0 / (smb_s F a : ℝ) ^ 2) * smb_κ F a t x := fun x => by
    have h := Mass.N.smc_letters0 Y.mm (n := 2) (m := 0) (by norm_num) (by decide) (e := fun _ => smb_dl x) (v := √K0 / smb_s F a) (by positivity) (fun _ => by rw [v2]; exact Y.al x) (κ0 x) fun _ => le_rfl
    simp only [smb_dl_ap, prod_const, card_univ, Fintype.card_fin, v2, mul_zero, pow_zero, mul_one] at h
    simpa using h
  have h1 : ∀ x, |∫ χ, χ x * smc_X F a χ ^ (2 * 0 + 1) ∂F.law a t| ≤ smc_c9 (2 * 0 + 1) * smb_κ F a t x := fun x => by
    have h := Mass.N.smc_letters0 Y.mm (n := 0) (m := 0) (by norm_num) (by decide) (e := fun _ => smb_dl x) (v := √K0 / smb_s F a) (by positivity) (fun _ => by rw [v2]; exact Y.al x) (κ0 x) fun _ => le_rfl
    simp only [smb_dl_ap, prod_const, card_univ, Fintype.card_fin, mul_zero, pow_zero, mul_one] at h
    simpa using h
  have pX := (smc_X_Po (F := F) (a := a)).pow (2 * 0 + 1)
  have i3 : ∀ x, Integrable (fun χ : F.Fld a => χ x ^ 3 * smc_X F a χ ^ (2 * 0 + 1)) (F.law a t) := fun x => (((smc_Po.coord x).pow 3).mul pX).intN Y.A
  have i1 : ∀ x, Integrable (fun χ : F.Fld a => χ x * smc_X F a χ ^ (2 * 0 + 1)) (F.law a t) := fun x => ((smc_Po.coord x).mul pX).intN Y.A
  have e : ∫ χ, smc_cu F a g χ * smc_X F a χ ^ (2 * 0 + 1) ∂F.law a t =
      F.G a * ∑ x, smc_U F a g x * (∫ χ, χ x ^ 3 * smc_X F a χ ^ (2 * 0 + 1) ∂F.law a t - 3 * F.C1 a 0 0 * ∫ χ, χ x * smc_X F a χ ^ (2 * 0 + 1) ∂F.law a t) := by
    have q : ∀ x, smc_U F a g x * (∫ χ, χ x ^ 3 * smc_X F a χ ^ (2 * 0 + 1) ∂F.law a t - 3 * F.C1 a 0 0 * ∫ χ, χ x * smc_X F a χ ^ (2 * 0 + 1) ∂F.law a t) =
        ∫ χ, smc_U F a g x * (χ x ^ 3 * smc_X F a χ ^ (2 * 0 + 1) - 3 * F.C1 a 0 0 * (χ x * smc_X F a χ ^ (2 * 0 + 1))) ∂F.law a t := fun x => by
      rw [integral_const_mul, integral_sub (i3 x) ((i1 x).const_mul _), integral_const_mul]
    simp only [q]
    have i4 : ∀ x ∈ (univ : Finset (F.Site a)), Integrable (fun χ : F.Fld a => smc_U F a g x * (χ x ^ 3 * smc_X F a χ ^ (2 * 0 + 1) - 3 * F.C1 a 0 0 * (χ x * smc_X F a χ ^ (2 * 0 + 1)))) (F.law a t) :=
      fun x _ => ((i3 x).sub ((i1 x).const_mul _)).const_mul _
    rw [← integral_finsetSum _ i4, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun χ => ?_)
    dsimp only
    unfold smc_cu
    rw [mul_assoc, sum_mul]
    congr 1
    exact sum_congr rfl fun x _ => by ring
  rw [e, abs_mul, abs_of_nonneg G0]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) G0
  have one : ∀ x, |smc_U F a g x * (∫ χ, χ x ^ 3 * smc_X F a χ ^ (2 * 0 + 1) ∂F.law a t - 3 * F.C1 a 0 0 * ∫ χ, χ x * smc_X F a χ ^ (2 * 0 + 1) ∂F.law a t)| ≤
      (4 * smc_c9 (2 * 0 + 1) * K0 * Cd * (a / (smb_s F a : ℝ) ^ 2)) * ((if F.nr a x ≤ 4 * √(bx_LL a) + 1 then F.Om a x else 0) * smb_κ F a t x) := fun x => by
    have o := smb_Om_pos x
    rw [abs_mul]
    have b : |∫ χ, χ x ^ 3 * smc_X F a χ ^ (2 * 0 + 1) ∂F.law a t - 3 * F.C1 a 0 0 * ∫ χ, χ x * smc_X F a χ ^ (2 * 0 + 1) ∂F.law a t| ≤ 4 * smc_c9 (2 * 0 + 1) * (K0 / (smb_s F a : ℝ) ^ 2) * smb_κ F a t x := by
      have c : |3 * F.C1 a 0 0 * ∫ χ, χ x * smc_X F a χ ^ (2 * 0 + 1) ∂F.law a t| ≤ 3 * (K0 / (smb_s F a : ℝ) ^ 2) * (smc_c9 (2 * 0 + 1) * smb_κ F a t x) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left Y.c1 (by norm_num)) (h1 x) (abs_nonneg _) (by positivity)
      refine (abs_sub _ _).trans ((add_le_add (h3 x) c).trans (le_of_eq (by ring)))
    by_cases h : smc_U F a g x = 0
    · rw [h, abs_zero, zero_mul]
      have := κ0 x
      refine mul_nonneg (by positivity) (mul_nonneg ?_ this)
      split_ifs; exacts [o.le, le_rfl]
    · rw [ite_eq_left (by linarith [R.Us x h] : F.nr a x ≤ 4 * √(bx_LL a) + 1)]
      refine (mul_le_mul (R.Ub x) b (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
  refine (sum_le_sum fun x _ => one x).trans (le_of_eq ?_)
  unfold smb_T
  rw [← mul_sum]
  field_simp

/-- **The row of `ϖ` by Newman's inequality.** -/
lemma w_row (Y : smc_Yy F K0 k Pl a t) {Cd c : ℝ} (c0 : 0 ≤ c) {g : F.Site a → ℝ} (R : smc_Dir F a √(bx_LL a) Cd g) (ϖ : F.Site a → ℝ) {Kb : ℝ} (hb : smc_β F K0 a 0 ≤ Kb) :
    |∫ χ, (∑ x, smc_ϖ2 F a c ϖ x * smc_U F a g x * χ x) * smc_X F a χ ^ (2 * 0 + 1) ∂F.law a t| ≤ smc_c9 (2 * 0 + 1) * (c * Cd * 40000 * (K0 ^ 2 * Kb)) * (smb_y a)⁻¹ := by
  have a0 := Y.a0; have K1 := Y.K1; have y1 := Y.y1
  have y0 : 0 < smb_y a := by linarith
  have s0 : (0 : ℝ) < smb_s F a := by linarith [Y.s1]
  have Cd0 : 0 ≤ Cd := by linarith [R.C1]
  have c9 := smc_c9_1 (2 * 0 + 1)
  have b1 := Y.β1
  have Kb0 : 0 ≤ Kb := by linarith
  have h := Mass.N.smc_lin1 Y.mm (fun x => smc_ϖ2 F a c ϖ x * smc_U F a g x) 0
  simp only [mul_zero, pow_zero, mul_one] at h
  refine h.trans ?_
  rw [mul_assoc]
  have c9' : 1 ≤ smc_c9 (0 + 1) := c9
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have sq : √K0 ≤ K0 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have kb : ∀ x, smb_κ F a t x ≤ a * (K0 ^ 2 * Kb * smb_y a ^ 51) := fun x => by
    have h := Y.cs (e := smb_dl x) (v := √K0 / smb_s F a) (by positivity) (by rw [div_pow, Real.sq_sqrt (by linarith)]; exact Y.al x)
    refine h.trans ?_
    calc _ = a * (√K0 * (a * smb_s F a)⁻¹ * smc_β F K0 a 0) := by field_simp
      _ ≤ a * (K0 * (K0 * smb_y a ^ 51) * Kb) := by
          have := Y.li
          gcongr
      _ = _ := by ring
  have hs : ∑ x, |smc_ϖ2 F a c ϖ x * smc_U F a g x| ≤ c * Cd * 40000 / (a * smb_y a ^ 100) := by
    have h := Y.O34
    have e : ∀ x, |smc_ϖ2 F a c ϖ x * smc_U F a g x| ≤ c * Cd * a ^ 3 / smb_y a ^ 100 * F.O3 a x := fun x => by
      have o := smb_Om_pos x
      rw [abs_mul]
      refine (mul_le_mul (smc_ϖ2_b c0 y0 ϖ x) (R.Ub x) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      unfold sm_Fam.O3; ring
    refine (sum_le_sum fun x _ => e x).trans ?_
    rw [← mul_sum]
    calc _ = c * Cd / (a * smb_y a ^ 100) * (a ^ 4 * ∑ x : F.Site a, F.O3 a x) := by field_simp
      _ ≤ c * Cd / (a * smb_y a ^ 100) * 40000 := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ x, |smc_ϖ2 F a c ϖ x * smc_U F a g x| * (a * (K0 ^ 2 * Kb * smb_y a ^ 51)) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (kb x) (abs_nonneg _)
    _ ≤ c * Cd * 40000 / (a * smb_y a ^ 100) * (a * (K0 ^ 2 * Kb * smb_y a ^ 51)) := by rw [← sum_mul]; gcongr
    _ = c * Cd * 40000 * (K0 ^ 2 * Kb) * (smb_y a ^ 51 / smb_y a ^ 100) := by field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ y0, ← pow_succ]
        exact pow_le_pow_right₀ y1 (by norm_num)

/-- The kernel of `X` against `Ω` up to radius `𝖫^{1/2}` is at most `C y^69` if `S` is bounded at `t = 0`. -/
lemma T_ev (B : sm_Base F) (D : sm_Dict F) {K K' : ℝ} (Hd : Rg.sm_dec F K) (K0 : ℝ) (k : ℕ) (hS : ∀ᶠ a in 𝓝[>] 0, F.S a 0 ≤ K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] 0, ∀ t Pl, PathH F K a t → Rg.smc_Yy F K0 k Pl a 0 → smb_T F a t (4 * √(bx_LL a)) ≤ C * smb_y a ^ 68 := by
  obtain ⟨Cd, n, hd⟩ := Hd
  set CT : ℝ := 2049 * smb_c10 k ^ 2 * (2 ^ 31 * |Cd| * 3) + 2 * (40000 * (81 * k ^ 5)) with hCT
  have CT0 : 0 ≤ CT := by positivity
  refine ⟨CT * (1 + |K0| * |K'|), by positivity, ?_⟩
  filter_upwards [hd, hS, B.side, smb_pl_ev (n + 1), sm_ev B] with a hd hS sd pl e t Pl ht Y
  have y1 := Y.y1; have l1 := Y.Z.l1
  have y0 : 0 < smb_y a := by linarith
  have S0 := Y.S0
  have z0 : 0 ≤ F.zs a := e.2.2.2.2.1.le
  have p0 := path0 z0 ht
  have kr : 4 * (a * (k * smb_s F a)) ≤ 1 := by
    have := Y.hr; have a0 := Y.a0; have := Y.s1
    have h : a * (k * smb_s F a) ≤ a * ((k + F.q.P + 6) * smb_s F a) := by gcongr; linarith [(Nat.cast_nonneg F.q.P : (0 : ℝ) ≤ _)]
    linarith
  obtain ⟨-, h⟩ := Rg.smb_TT B Y.A Y.Z kr sd.1 (abs_nonneg Cd) z0 fun x f h h' => (hd 0 p0 x f h h').trans (by
    have : 0 ≤ sm_pl a n := pow_nonneg (Real.log_nonneg (by linarith)) _
    have h2 : 0 ≤ min (1 + F.S a 0) ((1 + F.zs a * F.S a 0) / (1 + F.nr a x ^ 2)) := le_min (by linarith) (by positivity)
    gcongr; exact le_abs_self Cd)
  refine (T_le B e.1 (by linarith [e.2.2.1]) ht.1.1 _).trans (h.trans ?_)
  rw [← hCT, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ CT0
  have h1 : F.zs a * F.S a 0 ≤ (|K0| * smb_y a ^ 67) * |K'| := mul_le_mul (Y.z2.trans (by gcongr; exact le_abs_self _)) (hS.trans (le_abs_self _)) S0 (by positivity)
  have y67 : 1 ≤ smb_y a ^ 67 := one_le_pow₀ y1
  calc _ ≤ smb_y a * ((1 + |K0| * |K'|) * smb_y a ^ 67) := by
        refine mul_le_mul pl ?_ (by positivity) y0.le
        linarith
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **The second moment for negative `t`**, if `S` is bounded at `t = 0`: `2(1-τ) S_t/r_a = 𝗏 + o(1)`, uniformly in `-C_t/4 ≤ τ ≤ 0`. -/
theorem sm_eqN (B : sm_Base F) (D : sm_Dict F) (BN : sm_BaseH F) {K K' : ℝ} (K00 : 0 < K) (HD : Rg.sm_D F K) (Hd : Rg.sm_dec F K) (hS : ∀ᶠ a in 𝓝[>] 0, F.S a 0 ≤ K') :
    ∃ C : ℝ, ∀ᶠ a in 𝓝[>] 0, ∀ t, RngH F a t → |2 * (1 - F.tau a t) * (F.S a t / F.ra a) - bx_vv| ≤ C * (smb_y a)⁻¹ := by
  obtain ⟨K0, M, Cj, CΘ, k, c', K1, Cj0, hcx⟩ := smc_cx_ev B D BN HD Hd
  obtain ⟨Cd, hd⟩ := smc_dir B (by linarith : 0 ≤ K0) k
  obtain ⟨C1, C10, h1⟩ := smc_main F K0 M Cj CΘ Cd k c' 0
  obtain ⟨C2, C20, h2⟩ := smc_lin F K0 M Cj Cd k c' 0
  obtain ⟨C3, C30, h3⟩ := smc_hU F K0 Cd
  obtain ⟨C4, C40, h4⟩ := smc_tr F K0 k 0
  obtain ⟨CT, CT0, hT⟩ := T_ev B D Hd K0 k hS
  have cc0 : 0 ≤ smc_cc F Cj := by unfold smc_cc; have := B.Ct; positivity
  have c9 := smc_c9_1 (2 * 0 + 1)
  set Kb := √(K0 * (1 + |K'|)) with hKb
  have Kb0 : 0 ≤ Kb := Real.sqrt_nonneg _
  set CA := 9 * (4 * smc_c9 (2 * 0 + 1) * K0 * |Cd| * K0 ^ 2 * CT) with hCA
  set CB := smc_c9 (2 * 0 + 1) * (smc_cc F Cj * |Cd| * 40000 * (K0 ^ 2 * Kb)) with hCB
  refine ⟨C1 + C2 + C3 + CA + CB + (2 + F.Ct) * (C4 * Kb), ?_⟩
  have big : ∀ᶠ a : ℝ in 𝓝[>] 0, |K'| ≤ K * √(bx_LL a) :=
    ((Real.tendsto_sqrt_atTop.comp sm_LL).const_mul_atTop K00).eventually_ge_atTop _
  filter_upwards [hcx (c' + 20) le_rfl, hT, hS, big, sm_lawN B BN] with a hcx hT hS big hlaw t ht
  have P : PathH F K a t := ⟨ht, (hS.trans (le_abs_self _)).trans big⟩
  obtain ⟨QW, Q3, EY, ωQ, Ker, ϖ, zb, Θ, X, Y0⟩ := hcx t P
  have Y := X.Y
  have hT := hT t _ P Y0
  have a0 := Y.a0; have y1 := Y.y1; have l1 := Y.Z.l1; have S0 := Y.S0
  have y0 : 0 < smb_y a := by linarith
  have s0 : (0 : ℝ) < smb_s F a := by linarith [Y.s1]
  have q1 : 1 ≤ √(bx_LL a) := Real.one_le_sqrt.2 (by linarith)
  have R : smc_Dir F a √(bx_LL a) Cd (smc_gA a √(bx_LL a)) := (smc_dirY Y0 hd).1
  have g3 := (smc_dirY Y0 hd).2
  have Cd0 : 0 ≤ Cd := by linarith [R.C1]
  have G0 : 0 ≤ F.G a := by
    by_contra h
    have := Y.Z.G1
    nlinarith
  obtain ⟨i1, i2, i3, i4, i5⟩ := smb_szs B Y.Z
  have hb : smc_β F K0 a 0 ≤ Kb := by
    unfold smc_β; rw [hKb]; exact Real.sqrt_le_sqrt (by have := hS.trans (le_abs_self _); gcongr)
  have e1 := h1 X R g3
  have e2 := h2 X R g3
  have e3 := h3 Y R
  have e4 := h4 Y (hlaw t ht).2
  have e5 := cu_row Y G0 R
  have e6 := w_row Y cc0 R ϖ hb
  have pr := Y.A.pr
  have x0 : ∫ χ, smc_X F a χ ^ (2 * 0) ∂F.law a t = 1 := by simp
  rw [x0] at e1
  simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_add, one_mul] at e1 e2 e4
  simp only [mul_zero, zero_add] at e5 e6
  have e5' : F.G a * (4 * smc_c9 1 * K0 * Cd * ((a * smb_s F a : ℝ)⁻¹) ^ 2 * smb_T F a t (4 * √(bx_LL a))) ≤ CA * (smb_y a)⁻¹ := by
    calc _ ≤ 9 / smb_y a ^ 200 * (4 * smc_c9 1 * K0 * Cd * (K0 * smb_y a ^ 51) ^ 2 * (CT * smb_y a ^ 68)) := by
          have := Y.li; have := Y.T0
          have c9' : 0 ≤ smc_c9 1 := by simpa using (by linarith [smc_c9_1 1] : 0 ≤ smc_c9 1)
          gcongr
      _ = CA * (smb_y a ^ 170 / smb_y a ^ 200) := by rw [hCA, abs_of_nonneg Cd0]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by rw [hCA]; positivity)
          rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ y0, ← pow_succ]
          exact pow_le_pow_right₀ y1 (by norm_num)
  have e5 := e5.trans e5'
  have e6 : _ ≤ CB * (smb_y a)⁻¹ := e6.trans (le_of_eq (by rw [hCB, abs_of_nonneg Cd0]))
  -- the coarse field
  have pX := (smc_X_Po (F := F) (a := a)).pow 1
  have j1 := ((smc_Po.lin (smc_lc F a t ϖ zb (smc_gA a √(bx_LL a)))).mul pX).intN Y.A
  have pcu : smc_Po (smc_cu F a (smc_gA a √(bx_LL a))) := by
    have h : ∀ x, smc_Po fun χ : F.Fld a => χ x ^ 3 * smc_U F a (smc_gA a √(bx_LL a)) x + χ x * (-(3 * F.C1 a 0 0 * smc_U F a (smc_gA a √(bx_LL a)) x)) := fun x => (((smc_Po.coord x).pow 3).mul (smc_Po.const _)).add ((smc_Po.coord x).mul (smc_Po.const _))
    have hs : ∀ s : Finset (F.Site a), smc_Po fun χ : F.Fld a => ∑ x ∈ s, (χ x ^ 3 * smc_U F a (smc_gA a √(bx_LL a)) x + χ x * (-(3 * F.C1 a 0 0 * smc_U F a (smc_gA a √(bx_LL a)) x))) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (smc_Po.const (0 : ℝ) : smc_Po fun _ : F.Fld a => (0 : ℝ))
      | insert x s hx ih => simp only [sum_insert hx]; exact (h x).add ih
    have := (smc_Po.const (F.G a)).mul (hs univ)
    refine (congrArg smc_Po (funext fun χ => ?_)).mp this
    unfold smc_cu; congr 1; exact sum_congr rfl fun x _ => by ring
  have j2 := (pcu.mul pX).intN Y.A
  have sp : ∫ χ, ((∑ x, smc_lc F a t ϖ zb (smc_gA a √(bx_LL a)) x * χ x) + smc_cu F a (smc_gA a √(bx_LL a)) χ) * smc_X F a χ ^ 1 ∂F.law a t =
      ∫ χ, (∑ x, smc_lc F a t ϖ zb (smc_gA a √(bx_LL a)) x * χ x) * smc_X F a χ ^ 1 ∂F.law a t + ∫ χ, smc_cu F a (smc_gA a √(bx_LL a)) χ * smc_X F a χ ^ 1 ∂F.law a t := by
    rw [← integral_add j1 j2]; exact integral_congr_ae (ae_of_all _ fun χ => by dsimp only; ring)
  rw [sp] at e1
  -- the spins
  have mo : F.Mo a t 1 = F.S a t / F.ra a := by unfold sm_Fam.Mo sm_Fam.S bx_Sys.S; simp only [mul_one, pow_one]
  rw [mo] at e4
  change |∫ χ, smc_X F a χ ^ 2 ∂F.law a t - _| ≤ _ at e4
  have e4' : |∫ χ, smc_X F a χ ^ 2 ∂F.law a t - F.S a t / F.ra a| ≤ C4 * Kb * (smb_y a)⁻¹ := by
    refine e4.trans ?_
    rw [pow_one]
    calc _ ≤ C4 / smb_y a ^ 51 * Kb := by gcongr
      _ = C4 * Kb * (smb_y a ^ 51)⁻¹ := by ring
      _ ≤ _ := by gcongr; exact le_self_pow₀ y1 (by norm_num)
  have τb : |2 * (1 - F.tau a t)| ≤ 2 + F.Ct := by have := B.Ct; exact abs_le.2 ⟨by linarith [Y.tau.1, Y.tau.2], by linarith [Y.tau.1, Y.tau.2]⟩
  have e7 : |2 * (1 - F.tau a t) * (∫ χ, smc_X F a χ ^ 2 ∂F.law a t - F.S a t / F.ra a)| ≤ (2 + F.Ct) * (C4 * Kb * (smb_y a)⁻¹) := by
    rw [abs_mul]; exact mul_le_mul τb e4' (abs_nonneg _) (by have := B.Ct; positivity)
  have ccd : smc_cc F Cj = Cj * (18 * F.L ^ 2 + 24 * F.Ct) := rfl
  rw [ccd] at e6
  rw [abs_le] at e1 e2 e3 e5 e6 e7 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e5.1, e5.2, e6.1, e6.2, e7.1, e7.2]
end RealTime.Heavy.N
