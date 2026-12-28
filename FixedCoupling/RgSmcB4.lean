import FixedCoupling.RgSmcB3
/-!
# Prop. S, part B4: sizes as powers of `𝖫 = log (1/a)`, and `smc_V`: averages of the coarse field on the scale `R_b`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- Powers of `log 𝖫` against powers of `𝖫`. -/
lemma smc_small (C : ℝ) (k : ℕ) {e η : ℝ} (e0 : 0 < e) (η0 : 0 < η) : ∀ᶠ a : ℝ in 𝓝[>] 0, C * sm_pl a k * bx_LL a ^ (-e) ≤ η := by
  have h2 := (isLittleO_log_rpow_rpow_atTop (k : ℝ) e0).bound (show 0 < η / (|C| + 1) by positivity)
  filter_upwards [sm_LL.eventually h2, sm_LL.eventually_ge_atTop 1] with a h l
  have l0 : 0 < bx_LL a := by linarith
  have p : 0 ≤ Real.log (bx_LL a) := Real.log_nonneg l
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
  unfold sm_pl
  calc _ ≤ (|C| + 1) * Real.log (bx_LL a) ^ k * bx_LL a ^ (-e) := by gcongr; linarith [le_abs_self C]
    _ ≤ (|C| + 1) * (η / (|C| + 1) * bx_LL a ^ e) * bx_LL a ^ (-e) := by gcongr
    _ = η * (bx_LL a ^ e * bx_LL a ^ (-e)) := by field_simp
    _ = η := by rw [← Real.rpow_add l0]; simp

lemma smc_pl1 : ∀ᶠ a : ℝ in 𝓝[>] 0, 1 ≤ Real.log (bx_LL a) := by
  filter_upwards [sm_LL.eventually_ge_atTop (Real.exp 1)] with a h
  rwa [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h)]
lemma smc_pl_mono {a : ℝ} (h : 1 ≤ Real.log (bx_LL a)) {k k' : ℕ} (hk : k ≤ k') : sm_pl a k ≤ sm_pl a k' := pow_le_pow_right₀ h hk
lemma smc_pl_one {a : ℝ} (h : 1 ≤ Real.log (bx_LL a)) (k : ℕ) : 1 ≤ sm_pl a k := one_le_pow₀ h

lemma smc_Rb_eq {a : ℝ} (l : 1 ≤ bx_LL a) : sm_Rb a = bx_LL a ^ (-(1 / 50) : ℝ) := by
  unfold sm_Rb sh_Rb2 sh_e
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; norm_num
lemma smc_A_eq {a : ℝ} (l : 1 ≤ bx_LL a) : sm_A a = bx_LL a ^ (5 / 16 : ℝ) := by
  unfold sm_A sh_A2
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; norm_num

/-- The sizes at one spacing, `c` a constant of the family. -/
structure smc_Q (F : sm_Fam) (c a : ℝ) : Prop where
  Z : smb_Sz F a
  s1 : 1 ≤ smb_s F a
  as1 : a * smb_s F a ≤ c * bx_LL a ^ (-(51 / 200) : ℝ)
  as2 : (a * smb_s F a)⁻¹ ≤ c * bx_LL a ^ (51 / 200 : ℝ)
  z1 : 1 ≤ F.zs a
  z2 : F.zs a ≤ c * bx_LL a ^ (1 / 3 : ℝ)
  P1 : bx_LL a ^ (13 : ℕ) ≤ F.side a
  P2 : F.side a ≤ c * bx_LL a ^ (F.pw + 3)
  lg : 1 ≤ Real.log (bx_LL a)
  r1 : 1 / 4 ≤ F.ra a
  r2 : F.ra a ≤ 4

lemma smc_Q_ev (B : sm_Base F) : ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, smc_Q F c a := by
  obtain ⟨c0, C0, c00, hz⟩ := B.zs
  have L1 : (1 : ℝ) ≤ F.L := by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)
  have big := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp sm_LL).const_mul_atTop c00
  refine ⟨9 * F.L + |C0| + 1, by linarith [abs_nonneg C0], ?_⟩
  filter_upwards [smb_sz B, hz, B.side, smc_pl1, big.eventually_ge_atTop 1, sm_ev B] with a Z hz sd lg big ev
  have l1 : 1 ≤ bx_LL a := by linarith [Z.l1]
  have l0 : 0 < bx_LL a := by linarith
  have g0 := Z.g0
  have a0 := Z.a0
  have s1 : 1 ≤ smb_s F a := Nat.one_le_pow _ _ (by have := B.L1; omega)
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast s1
  have x0 : 0 < a * smb_s F a := by positivity
  have ek : 1 - sh_k = 51 / 100 := by unfold sh_k sh_e; norm_num
  have g1 : F.g a ≤ 9 * (bx_LL a)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ l0]; exact Z.g2
  have g2 : (bx_LL a)⁻¹ ≤ F.g a := by rw [← one_div, div_le_iff₀ l0]; linarith [Z.g1]
  have e2 : (bx_LL a ^ (-(51 / 200) : ℝ)) ^ 2 = (bx_LL a)⁻¹ ^ (51 / 100 : ℝ) := by
    rw [Real.inv_rpow l0.le, ← Real.rpow_neg l0.le, ← Real.rpow_natCast, ← Real.rpow_mul l0.le]; norm_num
  have p1 : 0 < bx_LL a ^ (-(51 / 200) : ℝ) := by positivity
  have up : a * smb_s F a ≤ 3 * F.L * bx_LL a ^ (-(51 / 200) : ℝ) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h := Z.s1
    rw [ek] at h
    refine h.trans ?_
    calc _ ≤ (F.L : ℝ) ^ 2 * (9 * (bx_LL a)⁻¹) ^ (51 / 100 : ℝ) := by gcongr
      _ = (F.L : ℝ) ^ 2 * (9 ^ (51 / 100 : ℝ) * (bx_LL a)⁻¹ ^ (51 / 100 : ℝ)) := by rw [Real.mul_rpow (by norm_num) (by positivity)]
      _ ≤ (F.L : ℝ) ^ 2 * (9 ^ (1 : ℝ) * (bx_LL a)⁻¹ ^ (51 / 100 : ℝ)) := by gcongr <;> norm_num
      _ = _ := by rw [mul_pow, e2, Real.rpow_one]; ring
  have lo : bx_LL a ^ (-(51 / 200) : ℝ) ≤ 2 * F.L * (a * smb_s F a) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h := Z.s2
    rw [ek] at h
    rw [e2]
    calc _ ≤ F.g a ^ (51 / 100 : ℝ) := by gcongr
      _ ≤ _ := h
      _ ≤ _ := by rw [mul_pow (2 * (F.L : ℝ))]; nlinarith [sq_nonneg ((F.L : ℝ) * (a * smb_s F a))]
  have cL : 3 * (F.L : ℝ) ≤ 9 * F.L + |C0| + 1 := by linarith [abs_nonneg C0]
  refine ⟨Z, s1, up.trans (by gcongr), ?_, big.trans hz.1, hz.2.trans ?_, (pow_le_pow_right₀ l1 (by have := B.pw; omega)).trans sd.1, sd.2.trans ?_, lg, ev.2.2.1, ev.2.2.2.1⟩
  · have e3 : bx_LL a ^ (51 / 200 : ℝ) = (bx_LL a ^ (-(51 / 200) : ℝ))⁻¹ := by rw [Real.rpow_neg l0.le, inv_inv]
    rw [e3, ← div_eq_mul_inv, inv_le_comm₀ x0 (by positivity), inv_div, div_le_iff₀ (by positivity)]
    refine lo.trans ?_
    rw [mul_comm]; gcongr; linarith [abs_nonneg C0]
  · gcongr; linarith [le_abs_self C0]
  · gcongr; linarith [abs_nonneg C0]

/-- What is used about the lengths, with a free constant `c`. -/
lemma smc_len_ev (B : sm_Base F) (c : ℝ) : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < sm_Rb a ∧ c * (a * smb_s F a) ≤ sm_Rb a ∧ c * sm_Rb a ≤ 1 ∧ c * sm_A a ≤ F.side a ∧ 1 ≤ sm_A a ∧ c ≤ F.side a := by
  obtain ⟨c0, _, h0⟩ := smc_Q_ev B
  filter_upwards [h0, smc_small (|c| * c0) 0 (show (0 : ℝ) < 47 / 200 by norm_num) one_pos, smc_small c 0 (show (0 : ℝ) < 1 / 50 by norm_num) one_pos, sm_LL.eventually_ge_atTop |c|] with a Q h1 h2 h3
  have l1 : 1 ≤ bx_LL a := by linarith [Q.Z.l1]
  have l0 : 0 < bx_LL a := by linarith
  rw [smc_Rb_eq l1, smc_A_eq l1]
  unfold sm_pl at h1 h2
  rw [pow_zero, mul_one] at h1 h2
  have p13 : bx_LL a ≤ bx_LL a ^ 12 := le_self_pow₀ l1 (by norm_num)
  have A1 : bx_LL a ^ (5 / 16 : ℝ) ≤ bx_LL a := by
    have := Real.rpow_le_rpow_of_exponent_le l1 (show (5 / 16 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have big : |c| * bx_LL a ≤ F.side a := by
    refine le_trans ?_ Q.P1
    calc _ ≤ bx_LL a * bx_LL a ^ 12 := by gcongr
      _ = _ := by ring
  refine ⟨by positivity, ?_, h2, ?_, Real.one_le_rpow l1 (by norm_num), ?_⟩
  · calc _ ≤ |c| * (c0 * bx_LL a ^ (-(51 / 200) : ℝ)) := mul_le_mul (le_abs_self c) Q.as1 (by have := Q.Z.a0; positivity) (abs_nonneg _)
      _ = (|c| * c0 * bx_LL a ^ (-(47 / 200) : ℝ)) * bx_LL a ^ (-(1 / 50) : ℝ) := by rw [mul_assoc (|c| * c0), ← Real.rpow_add l0]; norm_num; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) h1
  · refine le_trans ?_ big
    exact mul_le_mul (le_abs_self c) A1 (by positivity) (abs_nonneg _)
  · exact (le_abs_self c).trans ((le_mul_of_one_le_right (abs_nonneg _) l1).trans big)

/-- The bound of the second moment of an average on the scale `R_b`. -/
noncomputable def smc_Vx (F : sm_Fam) (a t : ℝ) (x : F.Site a) : ℝ := (sm_Rb a)⁻¹ ^ 2 + (1 + F.S a t) * min 1 (F.zs a ^ 2 / (1 + F.nr a x) ^ 4)
lemma smc_nr_nn (x : F.Site a) : 0 ≤ F.nr a x := smc_r_nn x
lemma smc_Vx_nn (x : F.Site a) : 0 ≤ smc_Vx F a t x := by
  have := sm_S_nn (F := F) a t; have := smc_nr_nn x
  unfold smc_Vx; positivity

/-- One ball of radius `R_b` near `x`. -/
lemma smc_Vz (B : sm_Base F) (O : smb_Ok F a t) {C5 C₀ : ℝ} {n : ℕ} (c0 : 0 < C₀) (pl0 : 1 ≤ sm_pl a n) (R0 : 0 < sm_Rb a) {x z : F.Site a} (hz : F.dst a x z ≤ C₀ + 2) (nz : F.nr a z ≤ F.side a / 4)
    (h5 : ∀ (x : F.Site a) (f : F.Site a → ℝ), F.nr a x ≤ F.side a / 4 → (∀ y, |f y| ≤ (sm_Rb a)⁻¹ ^ 4 ∧ (f y ≠ 0 → F.dst a x y ≤ sm_Rb a)) →
      F.GG a t f f ≤ C5 * sm_pl a n * ((sm_Rb a)⁻¹ ^ 2 + (1 + F.S a t) * min 1 (F.zs a ^ 2 / (1 + F.nr a x) ^ 4))) :
    F.GG a t (fun y => if F.dst a z y ≤ sm_Rb a then 1 else 0) (fun y => if F.dst a z y ≤ sm_Rb a then 1 else 0) ≤ (sm_Rb a ^ 4) ^ 2 * (|C5| * sm_pl a n * ((C₀ + 3) ^ 4 * smc_Vx F a t x)) := by
  classical
  have a0 := O.a0
  have S0 := sm_S_nn (F := F) a t
  have r2 := smc_r_tri' a0 x z
  change F.nr a x ≤ F.nr a z + F.dst a x z at r2
  have rz := smc_nr_nn z
  have rx := smc_nr_nn x
  set R := sm_Rb a with hR
  set q : F.Site a → ℝ := fun y => if F.dst a z y ≤ R then 1 else 0 with hq
  have h := h5 z (fun y => R⁻¹ ^ 4 * q y) nz fun y => by
    simp only [hq]; split_ifs with c
    · exact ⟨by rw [mul_one, abs_of_nonneg (by positivity)], fun _ => c⟩
    · exact ⟨by rw [mul_zero, abs_zero]; positivity, fun h => absurd (mul_zero _) h⟩
  rw [smc_GG_smul] at h
  have cmp : min 1 (F.zs a ^ 2 / (1 + F.nr a z) ^ 4) ≤ (C₀ + 3) ^ 4 * min 1 (F.zs a ^ 2 / (1 + F.nr a x) ^ 4) := by
    have c1 : 1 ≤ (C₀ + 3) ^ 4 := one_le_pow₀ (by linarith)
    rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
    refine min_le_min c1 ?_
    have : (1 + F.nr a x) ^ 4 ≤ (C₀ + 3) ^ 4 * (1 + F.nr a z) ^ 4 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) 4
    rw [div_le_iff₀ (by positivity), mul_comm ((C₀ + 3) ^ 4), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (F.zs a))]
  have cmp2 : R⁻¹ ^ 2 + (1 + F.S a t) * min 1 (F.zs a ^ 2 / (1 + F.nr a z) ^ 4) ≤ (C₀ + 3) ^ 4 * smc_Vx F a t x := by
    unfold smc_Vx
    rw [mul_add]
    refine add_le_add (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))) ?_
    calc _ ≤ (1 + F.S a t) * ((C₀ + 3) ^ 4 * min 1 (F.zs a ^ 2 / (1 + F.nr a x) ^ 4)) := by gcongr
      _ = _ := by ring
  have u0 : 0 ≤ R⁻¹ ^ 2 + (1 + F.S a t) * min 1 (F.zs a ^ 2 / (1 + F.nr a z) ^ 4) := by positivity
  have h' : (R⁻¹ ^ 4) ^ 2 * F.GG a t q q ≤ |C5| * sm_pl a n * ((C₀ + 3) ^ 4 * smc_Vx F a t x) := h.trans (by
    calc _ ≤ |C5| * sm_pl a n * (R⁻¹ ^ 2 + (1 + F.S a t) * min 1 (F.zs a ^ 2 / (1 + F.nr a z) ^ 4)) := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr)
  calc F.GG a t q q = (R ^ 4) ^ 2 * ((R⁻¹ ^ 4) ^ 2 * F.GG a t q q) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)

/-- The function smeared by `𝔨` lives on a slightly larger ball. -/
lemma smc_sm_supp (K : smb_Kn F a k) (a0 : 0 < a) {x : F.Site a} {f : F.Site a → ℝ} {r : ℝ} (hf : ∀ y, f y ≠ 0 → F.dst a x y ≤ r) (u : F.Site a) (hu : smc_sm F a f u ≠ 0) : F.dst a x u ≤ r + 4 * k * (a * smb_s F a) := by
  obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero hu
  have h1 : f y ≠ 0 := fun h => hy (by rw [h, abs_zero, zero_mul])
  have h2 : F.kk a y u ≠ 0 := fun h => hy (by rw [h, abs_zero, mul_zero])
  have h3 := smb_len_cu (K.ks y u h2)
  have h4 : F.dst a y u ≤ 4 * k * (a * smb_s F a) := by
    have : (cov_len (u - y) : ℝ) ≤ 4 * (k * smb_s F a) := by exact_mod_cast h3
    unfold sm_Fam.dst; calc _ ≤ a * (4 * (k * smb_s F a)) := by gcongr
      _ = _ := by ring
  have h5 := smc_d_tri a0.le x y u
  change F.dst a x u ≤ F.dst a x y + F.dst a y u at h5
  linarith [hf y h1]

/-- The integral of a bump. -/
lemma smc_bump_int (a0 : 0 < a) {R C₀ : ℝ} (aR : a ≤ R) (C1 : 1 ≤ C₀) {x : F.Site a} {f : F.Site a → ℝ} (hf : ∀ y, |f y| ≤ C₀ * (R ^ 4)⁻¹ ∧ (f y ≠ 0 → F.dst a x y ≤ C₀ * R)) : a ^ 4 * ∑ y, |f y| ≤ 81 * C₀ ^ 5 :=
  smc_b1 (b := fun y => |f y|) (x := x) (fun y => ⟨abs_nonneg _, (hf y).1, fun h => (hf y).2 (abs_ne_zero.1 h)⟩) a0 C1 (lt_of_lt_of_le a0 aR) aR

theorem smc_V (B : sm_Base F) {K : ℝ} (h52 : sm_52 F K) {k : ℕ} (hA : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Rng a t → smb_At F a t k) (C₀ : ℝ) (C1 : 1 ≤ C₀) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ (x : F.Site a) (f : F.Site a → ℝ), F.nr a x ≤ F.side a / 8 →
      (∀ y, |f y| ≤ C₀ * (sm_Rb a ^ 4)⁻¹ ∧ (f y ≠ 0 → F.dst a x y ≤ C₀ * sm_Rb a)) → F.GGk a t (fun x => a ^ 3 * f x) (fun x => a ^ 3 * f x) ≤ C * sm_pl a n * smc_Vx F a t x := by
  obtain ⟨C5, n, h5⟩ := h52
  set m0 := 81 * (k : ℝ) ^ 5 * C₀ with hm0
  set X := 20736 * (C₀ + 1 + 1) ^ 4 * m0 with hX
  have c0 : 0 < C₀ := by linarith
  refine ⟨X ^ 2 * (|C5| * (C₀ + 3) ^ 4) + 81 * (k : ℝ) ^ 5 * C₀ * (81 * C₀ ^ 5), n, by positivity, ?_⟩
  filter_upwards [h5, hA, smc_len_ev B (4 * k + 1), smc_len_ev B (C₀ + 3), smc_len_ev B (8 * (C₀ + 3)), smc_pl1] with a h5 hA l1 l2 l3 pl t ht x f hx hf
  have A := hA t ht.1
  have a0 : 0 < a := A.O.a0
  obtain ⟨R0, lk, _, _, _, _⟩ := l1
  obtain ⟨_, _, lR, _, _, _⟩ := l2
  obtain ⟨_, _, _, _, _, lP⟩ := l3
  have h5 := h5 t ht
  have key0 := fun z => smc_Vz (F := F) (x := x) (z := z) (C5 := C5) B A.O c0 (smc_pl_one pl n) R0
  set R := sm_Rb a with hR
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast A.K.s1
  have as : a ≤ a * smb_s F a := le_mul_of_one_le_right a0.le s1
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have p0 : 0 ≤ a * smb_s F a := by positivity
  have asR : a * smb_s F a ≤ R := by nlinarith [mul_nonneg k0 p0]
  have ksR : 4 * k * (a * smb_s F a) ≤ R := by nlinarith
  have aR : a ≤ R := as.trans asR
  have R1 : R ≤ 1 := by nlinarith
  have pl0 : 1 ≤ sm_pl a n := smc_pl_one pl n
  have eP : F.side a = a * (F.L ^ F.N a : ℕ) := by unfold sm_Fam.side; push_cast; rfl
  have sm1 : ∀ u, smc_sm F a f u ≤ m0 * (R ^ 4)⁻¹ := fun u => by
    refine (smc_near A.K u f (c := C₀ * (R ^ 4)⁻¹) fun x _ => (hf x).1).trans (le_of_eq ?_); rw [hm0]; ring
  have Vn := smc_Vx_nn (t := t) x
  set β := |C5| * sm_pl a n * ((C₀ + 3) ^ 4 * smc_Vx F a t x) with hβ
  have β0 : 0 ≤ β := by positivity
  have key := smc_cover (F := F) (a := a) (t := t) B A.O (R := R) (c₁ := C₀ + 1) (b := R ^ 4 * √β) aR (by rw [← eP]; nlinarith) (by linarith) (by positivity) x (f := smc_sm F a f) (m := m0 * (R ^ 4)⁻¹) (by positivity)
    (fun y => ⟨by rw [abs_of_nonneg (smc_sm_nn f y)]; exact sm1 y, fun h => (smc_sm_supp A.K a0 (fun y => (hf y).2) y h).trans (by linarith)⟩) (fun z hz => by
      have r1 := smc_r_tri a0 x z
      change F.nr a z ≤ F.nr a x + F.dst a x z at r1
      have zz : (C₀ + 1 + 1) * R ≤ C₀ + 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt β0]
      exact key0 z (hz.trans zz) (by linarith) h5)
  have g := smc_GGk A.K B A.O (f := f) (ψ := smc_sm F a f) (fun _ => le_rfl) fun x => (hf x).1
  have i1 := smc_bump_int a0 aR C1 hf
  have e1 : (20736 * (C₀ + 1 + 1) ^ 4 * (m0 * (R ^ 4)⁻¹) * (R ^ 4 * √β)) ^ 2 = X ^ 2 * β := by
    have : 20736 * (C₀ + 1 + 1) ^ 4 * (m0 * (R ^ 4)⁻¹) * (R ^ 4 * √β) = X * √β := by rw [hX]; field_simp
    rw [this, mul_pow, Real.sq_sqrt β0]
  rw [e1] at key
  have V1 : (R ^ 2)⁻¹ ≤ smc_Vx F a t x := by
    have := sm_S_nn (F := F) a t; have := smc_nr_nn x
    unfold smc_Vx; rw [inv_pow]; exact le_add_of_nonneg_right (by positivity)
  have t2 : 81 * (k : ℝ) ^ 5 * (a * smb_s F a) ^ 2 * (C₀ * (R ^ 4)⁻¹) * (a ^ 4 * ∑ x, |f x|) ≤ 81 * (k : ℝ) ^ 5 * C₀ * (81 * C₀ ^ 5) * sm_pl a n * smc_Vx F a t x := by
    calc _ ≤ 81 * (k : ℝ) ^ 5 * R ^ 2 * (C₀ * (R ^ 4)⁻¹) * (81 * C₀ ^ 5) := by gcongr
      _ = 81 * (k : ℝ) ^ 5 * C₀ * (81 * C₀ ^ 5) * 1 * (R ^ 2)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  refine g.trans ((add_le_add key t2).trans (le_of_eq ?_))
  rw [hβ]; ring
end Rg
