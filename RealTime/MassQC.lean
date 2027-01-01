import RealTime.MassQB
import FixedCoupling.RgSmcC50
import FixedCoupling.RgSmcC51
/-!
# The full field for `t ≤ 0`, part 3: crude moments and the cubic row

`cub_le`: the cubic term of the score equation against `∑ a³ f χ`, `|f| ≤ c Ω³`, is at most a multiple of `y^{-30} log`.
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace RealTime.Mass.N
open Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

lemma smc_momV (B : sm_Base F) (A : smb_At F a t k) {β : F.Site a → ℝ} {V : ℝ} (h : F.GGk a t β β ≤ V) (p : ℕ) : ∫ χ, (∑ x, β x * χ x) ^ (2 * p) ∂F.law a t ≤ ((2 * p - 1)‼ : ℝ) * V ^ p :=
  (A.nm β p).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (smb_GGk_nn B (by linarith [A.O.r1]) β β) h p) (by positivity))

lemma smc_Pq4 (B : sm_Base F) (A : smb_At F a t k) {V G c1 : ℝ} (hv : ∀ x : F.Site a, F.GGk a t (smb_dl x) (smb_dl x) ≤ V) (V0 : 0 ≤ V) (hc : |c1| ≤ V) (U : F.Site a → ℝ) :
    ∫ χ, (G * ∑ y, (χ y ^ 3 - 3 * c1 * χ y) * U y) ^ 4 ∂F.law a t ≤ G ^ 4 * ((∑ y, |U y|) ^ 4 * (85104 * V ^ 6)) := by
  have := A.pr
  have U0 : 0 ≤ ∑ y, |U y| := sum_nonneg fun _ _ => abs_nonneg _
  have pq : ∀ y, smc_Po fun χ : F.Fld a => χ y ^ 3 - 3 * c1 * χ y := fun y => ((smc_Po.coord y).pow 3).sub ((smc_Po.coord y).cmul _)
  have pL : smc_Po fun χ : F.Fld a => (G * ∑ y, (χ y ^ 3 - 3 * c1 * χ y) * U y) ^ 4 := ((smc_Po.sum univ fun y _ => (pq y).mul (smc_Po.const (U y))).cmul G).pow 4
  have pR : smc_Po fun χ : F.Fld a => G ^ 4 * ((∑ y, |U y|) ^ 3 * ∑ y, |U y| * (χ y ^ 3 - 3 * c1 * χ y) ^ 4) := ((smc_Po.sum univ fun y _ => ((pq y).pow 4).cmul (|U y|)).cmul _).cmul _
  have c4 : c1 ^ 4 ≤ V ^ 4 := by
    rw [← Even.pow_abs ⟨2, rfl⟩ c1]; exact pow_le_pow_left₀ (abs_nonneg _) hc 4
  have one : ∀ y : F.Site a, ∫ χ, (χ y ^ 3 - 3 * c1 * χ y) ^ 4 ∂F.law a t ≤ 85104 * V ^ 6 := fun y => by
    have m6 := smc_momV B A (hv y) 6
    have m2 := smc_momV B A (hv y) 2
    simp only [smc_dl_lin] at m6 m2
    norm_num [Nat.doubleFactorial] at m6 m2
    have i12 := ((smc_Po.coord (V := F.Site a) y).pow 12).intN A
    have i4 := ((smc_Po.coord (V := F.Site a) y).pow 4).intN A
    refine (integral_mono (((pq y).pow 4).intN A) ((i12.const_mul 8).add (i4.const_mul (8 * 81 * c1 ^ 4))) fun χ => ?_).trans ?_
    · dsimp only [Pi.add_apply]
      have h : ∀ p q : ℝ, (p - q) ^ 4 ≤ 8 * (p ^ 4 + q ^ 4) := fun p q => by
        have h1 : (p - q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by nlinarith [sq_nonneg (p + q)]
        have h2 : (p - q) ^ 4 ≤ (2 * (p ^ 2 + q ^ 2)) ^ 2 := by
          calc _ = ((p - q) ^ 2) ^ 2 := by ring
            _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h1 2
        nlinarith [sq_nonneg (p ^ 2 - q ^ 2)]
      refine (h _ _).trans (le_of_eq (by ring))
    · rw [integral_add' (i12.const_mul 8) (i4.const_mul _), integral_const_mul, integral_const_mul]
      have j4 : 0 ≤ ∫ χ : F.Fld a, χ y ^ 4 ∂F.law a t := integral_nonneg fun χ => by positivity
      calc _ ≤ 8 * (10395 * V ^ 6) + 8 * 81 * V ^ 4 * (3 * V ^ 2) := by gcongr
        _ = _ := by ring
  refine (integral_mono (pL.intN A) (pR.intN A) fun χ => ?_).trans ?_
  · dsimp only; rw [mul_pow]; exact mul_le_mul_of_nonneg_left (smc_jen univ U _) (by positivity)
  · rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun y _ => (((pq y).pow 4).intN A).const_mul _]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ (∑ y, |U y|) ^ 3 * ∑ y, |U y| * (85104 * V ^ 6) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (one y) (abs_nonneg _)
      _ = _ := by rw [← sum_mul]; ring

lemma smc_pr4 (A : smb_At F a t k) {X Y : F.Fld a → ℝ} (pX : smc_Po X) (pY : smc_Po Y) : ∫ χ, (X χ * Y χ) ^ 2 ∂F.law a t ≤ ∫ χ, X χ ^ 4 ∂F.law a t + ∫ χ, Y χ ^ 4 ∂F.law a t := by
  rw [← integral_add ((pX.pow 4).intN A) ((pY.pow 4).intN A)]
  refine integral_mono (((pX.mul pY).pow 2).intN A) (((pX.pow 4).add (pY.pow 4)).intN A) fun χ => ?_
  dsimp only; nlinarith [sq_nonneg (X χ ^ 2 - Y χ ^ 2), sq_nonneg (X χ ^ 2), sq_nonneg (Y χ ^ 2)]

set_option maxHeartbeats 2000000 in
/-- Crude second moments, `t ≤ 0`. -/
theorem smc_crT (B : sm_Base F) (D : sm_Dict F) (BN : sm_BaseN F) {K : ℝ} (K0 : 0 < K) (HD : Rg.sm_D F K) {C2 Cf Cv : ℝ} (C20 : 0 ≤ C2) (Cf0 : 0 ≤ Cf) (Cv0 : 0 ≤ Cv) (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.PathN K a t →
    ∀ (f v g : F.Site a → ℝ), (∀ y, |f y| ≤ Cf * F.O3 a y) → (∀ y, |v y| ≤ Cv * bx_LL a ^ 2 * F.O3 a y) → smc_Uq F a (C2 * sm_pl a 1) g →
      √(∫ χ, ((∑ z, a ^ 3 * f z * χ z) ^ n * ∑ z, a ^ 3 * v z * χ z) ^ 2 ∂F.law a t) ≤ c * bx_LL a ^ (2 * n + 14) ∧
      √(∫ χ, (n * (∑ z, a ^ 3 * f z * χ z) ^ (n - 1) * ∑ y, a ^ 3 * f y * smc_U F a g y) ^ 2 ∂F.law a t) ≤ c * bx_LL a ^ (2 * n + 14) ∧
      √(∫ χ, ((∑ z, a ^ 3 * f z * χ z) ^ n * smc_Pq F a g χ) ^ 2 ∂F.law a t) ≤ c * bx_LL a ^ (2 * n + 14) ∧
      √(∫ χ, ((∑ z, a ^ 3 * f z * χ z) ^ n) ^ 2 ∂F.law a t) ≤ c * bx_LL a ^ (2 * n + 14) := by
  obtain ⟨k, hA0⟩ := Rg.smb_at_ev B D
  have hA := smb_at_ev B D BN hA0
  obtain ⟨Cc, Cc1, hcr⟩ := smc_crude B D HD 1 le_rfl
  obtain ⟨vf, hvf⟩ : ∃ z : ℝ, z = Cf ^ 2 * smc_Xc k * (1 + K) := ⟨_, rfl⟩
  obtain ⟨vv, hvv⟩ : ∃ z : ℝ, z = Cv ^ 2 * smc_Xc k * (1 + K) := ⟨_, rfl⟩
  have X0 := smc_Xc0 k
  have vf0 : 0 ≤ vf := by rw [hvf]; positivity
  have vv0 : 0 ≤ vv := by rw [hvv]; positivity
  obtain ⟨c4, hc4⟩ : ∃ z : ℝ, z = ((2 * (2 * n) - 1)‼ : ℝ) * vf ^ (2 * n) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ z : ℝ, z = c4 + 3 * vv ^ 2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ z : ℝ, z = (n * (4 * Cf * C2)) ^ 2 * (((2 * (n - 1) - 1)‼ : ℝ) * vf ^ (n - 1)) := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ z : ℝ, z = c4 + C2 ^ 4 * (85104 * Cc ^ 6) := ⟨_, rfl⟩
  obtain ⟨c5, hc5⟩ : ∃ z : ℝ, z = ((2 * n - 1)‼ : ℝ) * vf ^ n := ⟨_, rfl⟩
  have c40 : 0 ≤ c4 := by rw [hc4]; positivity
  have c10 : 0 ≤ c1 := by rw [hc1]; positivity
  have c20 : 0 ≤ c2 := by rw [hc2]; positivity
  have c30 : 0 ≤ c3 := by rw [hc3]; positivity
  have c50 : 0 ≤ c5 := by rw [hc5]; positivity
  refine ⟨1 + (c1 + c2 + c3 + c5), by positivity, ?_⟩
  filter_upwards [hA, hA0, sm_ev B, hcr, smb_sz B, smc_len_ev B (4 * k), smc_pl1, smc_small 1 1 (show (0 : ℝ) < 1 / 100 by norm_num) one_pos] with a hA hA0 ev hcr Z l1 pl sp t ht f v g hf hv Us
  have A := hA t ht.1
  have p0 := path0 ev.2.2.2.2.1.le ht
  have A0 := hA0 0 p0.1
  have r0 : 0 ≤ F.ra a := by linarith [ev.2.2.1]
  obtain ⟨v10, c1b, -⟩ := hcr 0 p0
  have v1 : ∀ x : F.Site a, F.GGk a t (smb_dl x) (smb_dl x) ≤ Cc * a ^ 2 * bx_LL a := fun x => (GGk_le B r0 ht.1.1 _ _).trans (v10 x)
  have a0 := Z.a0
  have L1 : 1 ≤ bx_LL a := by linarith [Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have h8 : 4 * k * (a * smb_s F a) ≤ 1 := l1.2.1.trans (by
    have h1 := l1.2.2.1
    by_cases hk : k = 0
    · have := A.K.k1; omega
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
      have := l1.1; nlinarith)
  have G0 : 0 ≤ F.G a := by by_contra h; nlinarith [Z.G1]
  have G1 : F.G a ≤ 1 := by by_contra h; nlinarith [Z.G2, Z.l1]
  have sL := smc_LS K0 L1 p0
  have S0 := sm_S_nn (F := F) a 0
  have Vf : F.GGk a t (fun z => a ^ 3 * f z) (fun z => a ^ 3 * f z) ≤ vf * bx_LL a := by
    refine ((GGk_le B r0 ht.1.1 _ _).trans (smc_GG3 B A0 h8 Cf0 hf)).trans ?_
    rw [hvf]; calc _ ≤ Cf ^ 2 * smc_Xc k * ((1 + K) * bx_LL a) := by gcongr
      _ = _ := by ring
  have Vv : F.GGk a t (fun z => a ^ 3 * v z) (fun z => a ^ 3 * v z) ≤ vv * bx_LL a ^ 5 := by
    refine ((GGk_le B r0 ht.1.1 _ _).trans (smc_GG3 B A0 h8 (by positivity) hv)).trans ?_
    rw [hvv]; calc _ ≤ (Cv * bx_LL a ^ 2) ^ 2 * smc_Xc k * ((1 + K) * bx_LL a) := by gcongr
      _ = _ := by ring
  have pX := smc_Po.lin fun z : F.Site a => a ^ 3 * f z
  have pV := smc_Po.lin fun z : F.Site a => a ^ 3 * v z
  have pP : smc_Po (smc_Pq F a g) := (smc_Po.sum univ fun y _ => (((smc_Po.coord y).pow 3).sub ((smc_Po.coord y).cmul (3 * F.C1 a 0 0))).mul (smc_Po.const (smc_U F a g y))).cmul (F.G a)
  have pw : ∀ {p m : ℕ}, p ≤ m → bx_LL a ^ p ≤ bx_LL a ^ m := fun h => pow_le_pow_right₀ L1 h
  have M4 : ∫ χ, ((∑ z, a ^ 3 * f z * χ z) ^ n) ^ 4 ∂F.law a t ≤ c4 * bx_LL a ^ (2 * n + 14) := by
    have h := smc_momV B A Vf (2 * n)
    have e : ∀ χ : F.Fld a, ((∑ z, a ^ 3 * f z * χ z) ^ n) ^ 4 = (∑ z, a ^ 3 * f z * χ z) ^ (2 * (2 * n)) := fun χ => by rw [← pow_mul]; congr 1; ring
    simp only [e]
    refine h.trans ?_
    rw [hc4, mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (pw (by omega)) (by positivity)
  have plL : sm_pl a 1 ≤ bx_LL a := by
    have h1 : bx_LL a ^ (-(1 / 100) : ℝ) * bx_LL a ^ (1 / 100 : ℝ) = 1 := by rw [← Real.rpow_add L0]; norm_num
    have h2 : bx_LL a ^ (1 / 100 : ℝ) ≤ bx_LL a := by
      have := Real.rpow_le_rpow_of_exponent_le L1 (show (1 / 100 : ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
    have h3 : 0 < bx_LL a ^ (1 / 100 : ℝ) := by positivity
    calc _ = (1 * sm_pl a 1 * bx_LL a ^ (-(1 / 100) : ℝ)) * bx_LL a ^ (1 / 100 : ℝ) := by rw [mul_assoc, h1]; ring
      _ ≤ 1 * bx_LL a ^ (1 / 100 : ℝ) := by gcongr
      _ ≤ _ := by linarith
  have p10 : 0 ≤ sm_pl a 1 := by have := smc_pl_one pl 1; linarith
  have A2 : sm_A a ^ 2 ≤ bx_LL a := by
    have : sm_A a ^ 2 = bx_LL a ^ (5 / 8 : ℝ) := by rw [smc_A_eq L1, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
    rw [this]; have := Real.rpow_le_rpow_of_exponent_le L1 (show (5 / 8 : ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
  have U1 : ∑ y, |smc_U F a g y| ≤ C2 * bx_LL a ^ 2 / a ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    calc _ = a ^ 3 * ∑ y, |smc_U F a g y| := mul_comm _ _
      _ ≤ C2 * sm_pl a 1 * sm_A a ^ 2 := Us.s0
      _ ≤ C2 * bx_LL a * bx_LL a := by gcongr
      _ = _ := by ring
  have U0 : 0 ≤ ∑ y, |smc_U F a g y| := sum_nonneg fun _ _ => abs_nonneg _
  have I1 : |∑ y, a ^ 3 * f y * smc_U F a g y| ≤ 4 * Cf * C2 * bx_LL a := by
    calc _ ≤ ∑ y, a ^ 3 * (|smc_U F a g y| * F.Om a y) * (4 * Cf) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
          have o0 : 0 < F.Om a y := smc_O_pos (a := a) y
          have o2 : F.Om a y ≤ 2 := smc_O_le (a := a) y
          have o3 : F.O3 a y ≤ 4 * F.Om a y := by unfold sm_Fam.O3; nlinarith [mul_pos o0 o0]
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]
          calc _ ≤ a ^ 3 * (Cf * (4 * F.Om a y)) * |smc_U F a g y| := by gcongr; exact (hf y).trans (by gcongr)
            _ = _ := by ring)
      _ = (a ^ 3 * ∑ y, |smc_U F a g y| * F.Om a y) * (4 * Cf) := by rw [← sum_mul, mul_sum]
      _ ≤ C2 * bx_LL a * (4 * Cf) := mul_le_mul_of_nonneg_right (Us.s1.trans (mul_le_mul_of_nonneg_left plL C20)) (by positivity)
      _ = _ := by ring
  have up : ∀ c, c ≤ 1 + (c1 + c2 + c3 + c5) → c * bx_LL a ^ (2 * n + 14) ≤ (1 + (c1 + c2 + c3 + c5)) * bx_LL a ^ (2 * n + 14) := fun c h => mul_le_mul_of_nonneg_right h (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (smc_sqY c10 L1 le_rfl ((smc_pr4 A (pX.pow n) pV).trans ?_)).trans (up _ (by linarith))
    have h := smc_momV B A Vv 2
    norm_num [Nat.doubleFactorial] at h
    calc _ ≤ c4 * bx_LL a ^ (2 * n + 14) + 3 * vv ^ 2 * bx_LL a ^ (2 * n + 14) := by
          refine add_le_add M4 (h.trans ?_)
          calc _ = 3 * vv ^ 2 * bx_LL a ^ 10 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (pw (by omega)) (by positivity)
      _ = _ := by rw [hc1]; ring
  · refine (smc_sqY c20 L1 le_rfl ?_).trans (up _ (by linarith))
    have h := smc_momV B A Vf (n - 1)
    have e : ∀ χ : F.Fld a, (n * (∑ z, a ^ 3 * f z * χ z) ^ (n - 1) * ∑ y, a ^ 3 * f y * smc_U F a g y) ^ 2 = (n * ∑ y, a ^ 3 * f y * smc_U F a g y) ^ 2 * (∑ z, a ^ 3 * f z * χ z) ^ (2 * (n - 1)) := fun χ => by ring
    simp only [e]
    rw [integral_const_mul]
    have h2 : (n * ∑ y, a ^ 3 * f y * smc_U F a g y) ^ 2 ≤ (n * (4 * Cf * C2)) ^ 2 * bx_LL a ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      calc _ ≤ (n * (4 * Cf * C2 * bx_LL a)) ^ 2 := by gcongr
        _ = _ := by ring
    calc _ ≤ (n * (4 * Cf * C2)) ^ 2 * bx_LL a ^ 2 * (((2 * (n - 1) - 1)‼ : ℝ) * (vf * bx_LL a) ^ (n - 1)) := mul_le_mul h2 h (integral_nonneg fun χ => Even.pow_nonneg ⟨n - 1, two_mul _⟩ _) (by positivity)
      _ = c2 * bx_LL a ^ (2 + (n - 1)) := by rw [hc2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw (by omega)) c20
  · refine (smc_sqY c30 L1 le_rfl ((smc_pr4 A (pX.pow n) pP).trans ?_)).trans (up _ (by linarith))
    have h := smc_Pq4 B A v1 (by positivity) c1b (G := F.G a) (smc_U F a g)
    calc _ ≤ c4 * bx_LL a ^ (2 * n + 14) + C2 ^ 4 * (85104 * Cc ^ 6) * bx_LL a ^ (2 * n + 14) := by
          refine add_le_add M4 (h.trans ?_)
          calc _ ≤ 1 ^ 4 * ((C2 * bx_LL a ^ 2 / a ^ 3) ^ 4 * (85104 * (Cc * a ^ 2 * bx_LL a) ^ 6)) := by gcongr
            _ = C2 ^ 4 * (85104 * Cc ^ 6) * bx_LL a ^ 14 := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (pw (by omega)) (by positivity)
      _ = _ := by rw [hc3]; ring
  · refine (smc_sqY c50 L1 le_rfl ?_).trans (up _ (by linarith))
    have h := smc_momV B A Vf n
    have e : ∀ χ : F.Fld a, ((∑ z, a ^ 3 * f z * χ z) ^ n) ^ 2 = (∑ z, a ^ 3 * f z * χ z) ^ (2 * n) := fun χ => by rw [← pow_mul, mul_comm n 2]
    simp only [e]
    refine h.trans ?_
    rw [hc5, mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (pw (by omega)) (by positivity)

/-- **The cubic row.** -/
theorem cub_le (B : sm_Base F) {K0 : ℝ} {Pl : ℕ} (Y0 : Rg.smc_Yy F K0 k Pl a 0) {k' : ℕ} (A : smb_At F a t k') (N : smb_New F a t) (t0 : t ≤ 0) (G0 : 0 ≤ F.G a) {κ : ℝ} (κ0 : 0 ≤ κ) {g : F.Site a → ℝ} (Us : smc_Uq F a κ g) (sA : 16 * sm_A a ≤ 4 * √(bx_LL a) + 1)
    {f : F.Site a → ℝ} {c : ℝ} (c0 : 0 ≤ c) (hf : ∀ y, |f y| ≤ c * F.O3 a y) :
    |∫ χ, (∑ x, a ^ 3 * f x * χ x) * smc_Pq F a g χ ∂F.law a t| ≤ F.G a * (6 * K0 * κ * c * ((a * smb_s F a : ℝ)⁻¹) ^ 2 * Th F a k) := by
  have a0 := Y0.a0
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have K00 : 0 ≤ K0 := by linarith [Y0.K1]
  have s1 := Y0.s1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  set X : F.Fld a → ℝ := fun χ => ∑ x, a ^ 3 * f x * χ x with hX
  have pX : smc_Po X := smc_Po.lin _
  have k8 : a * (k * smb_s F a) ≤ 8 := by
    have := Y0.hr
    have h : a * (k * smb_s F a) ≤ a * ((k + F.q.P + 6) * smb_s F a) := by gcongr; linarith [(Nat.cast_nonneg F.q.P : (0 : ℝ) ≤ _)]
    linarith
  have kh0 : ∀ z, 0 ≤ kh F a k z := fun z => by
    unfold kh
    have := smb_c10_1 Y0.A.K.k1
    have G2 := sm_G2_nn B (t := 0) r0
    refine add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (mul_nonneg (abs_nonneg _) (G2 u v)) (mul_nonneg (by linarith) (mul_nonneg (by positivity) (smb_O3_pos v).le)))) (sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) ?_)
    unfold smb_hX; exact (mul_pos (by positivity) (smb_O3_pos y)).le
  have one : ∀ y, |∫ χ, X χ * (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) ∂F.law a t| ≤ 6 * (K0 / (smb_s F a : ℝ) ^ 2) * (c * kh F a k y) := fun y => by
    have w := wick4 B r0 Y0.hD N y (fun x => a ^ 3 * f x)
    have kk := kh_le B Y0.A k8 t0 c0 hf y
    have al := (GGk_le B r0 t0 (smb_dl y) (smb_dl y)).trans (Y0.al y)
    have g0 := smb_GGk_nn (t := t) B r0 (smb_dl y) (fun x => a ^ 3 * f x)
    have g1 := smb_GGk_nn (t := t) B r0 (smb_dl y) (smb_dl y)
    have i1 := (((smc_Po.coord y).pow 3).mul pX).intN A
    have i2 := ((smc_Po.coord y).mul pX).intN A
    have e : ∫ χ, X χ * (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) ∂F.law a t = ∫ χ, χ y ^ 3 * X χ ∂F.law a t - 3 * F.C1 a 0 0 * ∫ χ, χ y * X χ ∂F.law a t := by
      rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]; exact integral_congr_ae (ae_of_all _ fun χ => by dsimp only; ring)
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have V0 : 0 ≤ K0 / (smb_s F a : ℝ) ^ 2 := by positivity
    have h1 : 3 * F.GGk a t (smb_dl y) (smb_dl y) * F.GGk a t (smb_dl y) (fun x => a ^ 3 * f x) ≤ 3 * (K0 / (smb_s F a : ℝ) ^ 2) * (c * kh F a k y) := by gcongr
    have h2 : 3 * |F.C1 a 0 0| * |∫ χ, χ y * X χ ∂F.law a t| ≤ 3 * (K0 / (smb_s F a : ℝ) ^ 2) * (c * kh F a k y) := by
      have := Y0.c1
      have := w.2.trans kk
      gcongr
    linarith [w.1.trans h1]
  have ii : ∀ y ∈ (univ : Finset (F.Site a)), Integrable (fun χ => X χ * (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) * smc_U F a g y) (F.law a t) := fun y _ =>
    ((pX.mul (((smc_Po.coord y).pow 3).sub ((smc_Po.coord y).cmul (3 * F.C1 a 0 0)))).mul (smc_Po.const _)).intN A
  have e : ∫ χ, X χ * smc_Pq F a g χ ∂F.law a t = F.G a * ∑ y, (∫ χ, X χ * (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) ∂F.law a t) * smc_U F a g y := by
    simp only [← integral_mul_const]
    rw [← integral_finsetSum _ ii, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun χ => ?_)
    dsimp only
    unfold smc_Pq; rw [mul_left_comm, mul_sum]; congr 1; exact sum_congr rfl fun y _ => by ring
  rw [e, abs_mul, abs_of_nonneg G0]
  refine mul_le_mul_of_nonneg_left ?_ G0
  calc _ ≤ ∑ y, (6 * (K0 / (smb_s F a : ℝ) ^ 2) * (c * kh F a k y)) * (a * (κ * (if F.nr a y ≤ 4 * √(bx_LL a) + 1 then F.Om a y else 0))) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        rw [abs_mul]
        have := kh0 y
        refine mul_le_mul (one y) ?_ (abs_nonneg _) (by positivity)
        by_cases h : smc_U F a g y = 0
        · rw [h, abs_zero]; split_ifs
          · have := smb_Om_pos (F := F) y; positivity
          · simp
        · rw [if_pos ((Us.sp y h).trans sA)]; exact Us.bd y
    _ = _ := by unfold Th; simp only [mul_sum]; exact sum_congr rfl fun y _ => by field_simp
end RealTime.Mass.N
