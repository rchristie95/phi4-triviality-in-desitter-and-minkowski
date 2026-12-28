import FixedCoupling.RgSmcC46
import FixedCoupling.RgSmcC47
/-!
# The other modes, part C50: crude second moments, polynomial in `𝖫`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

lemma smc_jen {ι : Type*} (s : Finset ι) (U q : ι → ℝ) : (∑ y ∈ s, q y * U y) ^ 4 ≤ (∑ y ∈ s, |U y|) ^ 3 * ∑ y ∈ s, |U y| * q y ^ 4 := by
  have h1 : (∑ y ∈ s, q y * U y) ^ 2 ≤ (∑ y ∈ s, |U y|) * ∑ y ∈ s, |U y| * q y ^ 2 := sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => abs_nonneg _) (fun _ _ => by positivity) fun y _ => by
    refine le_of_eq ?_; rw [mul_pow, ← sq_abs (U y)]; ring
  have h2 : (∑ y ∈ s, |U y| * q y ^ 2) ^ 2 ≤ (∑ y ∈ s, |U y|) * ∑ y ∈ s, |U y| * q y ^ 4 := sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => abs_nonneg _) (fun _ _ => by positivity) fun y _ => le_of_eq (by ring)
  have U0 : 0 ≤ ∑ y ∈ s, |U y| := sum_nonneg fun _ _ => abs_nonneg _
  calc _ = ((∑ y ∈ s, q y * U y) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ y ∈ s, |U y|) * ∑ y ∈ s, |U y| * q y ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ y ∈ s, |U y|) ^ 2 * (∑ y ∈ s, |U y| * q y ^ 2) ^ 2 := by ring
    _ ≤ (∑ y ∈ s, |U y|) ^ 2 * ((∑ y ∈ s, |U y|) * ∑ y ∈ s, |U y| * q y ^ 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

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
    have i12 := ((smc_Po.coord (V := F.Site a) y).pow 12).int A
    have i4 := ((smc_Po.coord (V := F.Site a) y).pow 4).int A
    refine (integral_mono (((pq y).pow 4).int A) ((i12.const_mul 8).add (i4.const_mul (8 * 81 * c1 ^ 4))) fun χ => ?_).trans ?_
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
  refine (integral_mono (pL.int A) (pR.int A) fun χ => ?_).trans ?_
  · dsimp only; rw [mul_pow]; exact mul_le_mul_of_nonneg_left (smc_jen univ U _) (by positivity)
  · rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun y _ => (((pq y).pow 4).int A).const_mul _]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ (∑ y, |U y|) ^ 3 * ∑ y, |U y| * (85104 * V ^ 6) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (one y) (abs_nonneg _)
      _ = _ := by rw [← sum_mul]; ring

lemma smc_sqY {T c Y : ℝ} {p m : ℕ} (c0 : 0 ≤ c) (Y1 : 1 ≤ Y) (pm : p ≤ m) (h : T ≤ c * Y ^ p) : √T ≤ (1 + c) * Y ^ m := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, h.trans ?_⟩
  have h1 : (1 : ℝ) ≤ Y ^ m := one_le_pow₀ Y1
  have h2 : Y ^ p ≤ Y ^ m := pow_le_pow_right₀ Y1 pm
  calc c * Y ^ p ≤ (1 + c) ^ 2 * (Y ^ m * Y ^ m) := by
        refine mul_le_mul (by nlinarith) (h2.trans (le_mul_of_one_le_left (by positivity) h1)) (by positivity) (by positivity)
    _ = _ := by ring

lemma smc_pr4 (A : smb_At F a t k) {X Y : F.Fld a → ℝ} (pX : smc_Po X) (pY : smc_Po Y) : ∫ χ, (X χ * Y χ) ^ 2 ∂F.law a t ≤ ∫ χ, X χ ^ 4 ∂F.law a t + ∫ χ, Y χ ^ 4 ∂F.law a t := by
  rw [← integral_add ((pX.pow 4).int A) ((pY.pow 4).int A)]
  refine integral_mono (((pX.mul pY).pow 2).int A) (((pX.pow 4).add (pY.pow 4)).int A) fun χ => ?_
  dsimp only; nlinarith [sq_nonneg (X χ ^ 2 - Y χ ^ 2), sq_nonneg (X χ ^ 2), sq_nonneg (Y χ ^ 2)]

lemma smc_LS {K : ℝ} (K0 : 0 < K) (L1 : 1 ≤ bx_LL a) (ht : F.Path K a t) : 1 + F.S a t ≤ (1 + K) * bx_LL a := by
  have h1 := ht.2
  have h2 : √(bx_LL a) ≤ bx_LL a := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
theorem smc_crT (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (K0 : 0 < K) (HD : sm_D F K) {C2 Cf Cv : ℝ} (C20 : 0 ≤ C2) (Cf0 : 0 ≤ Cf) (Cv0 : 0 ≤ Cv) (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t →
    ∀ (f v g : F.Site a → ℝ), (∀ y, |f y| ≤ Cf * F.O3 a y) → (∀ y, |v y| ≤ Cv * bx_LL a ^ 2 * F.O3 a y) → smc_Uq F a (C2 * sm_pl a 1) g →
      √(∫ χ, ((∑ z, a ^ 3 * f z * χ z) ^ n * ∑ z, a ^ 3 * v z * χ z) ^ 2 ∂F.law a t) ≤ c * bx_LL a ^ (2 * n + 14) ∧
      √(∫ χ, (n * (∑ z, a ^ 3 * f z * χ z) ^ (n - 1) * ∑ y, a ^ 3 * f y * smc_U F a g y) ^ 2 ∂F.law a t) ≤ c * bx_LL a ^ (2 * n + 14) ∧
      √(∫ χ, ((∑ z, a ^ 3 * f z * χ z) ^ n * smc_Pq F a g χ) ^ 2 ∂F.law a t) ≤ c * bx_LL a ^ (2 * n + 14) ∧
      √(∫ χ, ((∑ z, a ^ 3 * f z * χ z) ^ n) ^ 2 ∂F.law a t) ≤ c * bx_LL a ^ (2 * n + 14) := by
  obtain ⟨k, hA⟩ := smb_at_ev B D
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
  filter_upwards [hA, hcr, smb_sz B, smc_len_ev B (4 * k), smc_pl1, smc_small 1 1 (show (0 : ℝ) < 1 / 100 by norm_num) one_pos] with a hA hcr Z l1 pl sp t ht f v g hf hv Us
  have A := hA t ht.1
  obtain ⟨v1, c1b, -⟩ := hcr t ht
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
  have sL := smc_LS K0 L1 ht
  have S0 := sm_S_nn (F := F) a t
  have Vf : F.GGk a t (fun z => a ^ 3 * f z) (fun z => a ^ 3 * f z) ≤ vf * bx_LL a := by
    refine (smc_GG3 B A h8 Cf0 hf).trans ?_
    rw [hvf]; calc _ ≤ Cf ^ 2 * smc_Xc k * ((1 + K) * bx_LL a) := by gcongr
      _ = _ := by ring
  have Vv : F.GGk a t (fun z => a ^ 3 * v z) (fun z => a ^ 3 * v z) ≤ vv * bx_LL a ^ 5 := by
    refine (smc_GG3 B A h8 (by positivity) hv).trans ?_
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
end Rg
