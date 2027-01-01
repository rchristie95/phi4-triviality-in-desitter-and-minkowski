import FixedCoupling.RgSmcC8
import FixedCoupling.RgSmcC10
import FixedCoupling.RgSmcC11
import RealTime.MassNB
/-!
# Negative `t` (added bare mass): sums over letters, moments with cut-off

Copies of the statements of `FixedCoupling/RgSmcC8, RgSmcC10, RgSmcC11` for `-3/2 ≤ τ ≤ 0`; second moments are bounded by their values at `t = 0` (`MassNMono`).
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.Mass.N
open Rg

section
open MeasureTheory Filter Topology Finset FlatTriviality
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}
section
variable (Y : smc_Yy F K0 k Pl a t)
include Y
lemma smc_Yy.a0 : 0 < a := Y.Z.a0

lemma smc_Yy.y1 : 1 ≤ smb_y a := smb_y1 Y.Z.l1

lemma smc_Yy.s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast Y.A.K.s1

lemma smc_Yy.β2 : smc_β F K0 a 0 ^ 2 = K0 * (1 + F.S a 0) := Real.sq_sqrt (mul_nonneg (by linarith [Y.K1]) (by linarith [Y.S0]))

lemma smc_Yy.β1 : 1 ≤ smc_β F K0 a 0 := Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le Y.K1 (by linarith [Y.S0]))

lemma smc_Yy.βp (m : ℕ) : smc_β F K0 a 0 ^ (2 * m) = K0 ^ m * (1 + F.S a 0) ^ m := by rw [pow_mul, Y.β2, mul_pow]

lemma smc_Yy.βy : smc_β F K0 a 0 ≤ K0 * smb_y a ^ 50 := by
  have := Y.y1; have := Y.K1
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ ≤ K0 * (K0 * smb_y a ^ 100) := mul_le_mul_of_nonneg_left Y.S1 (by linarith)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

lemma smc_Yy.mm : smc_Mm F a t k (smc_β F K0 a 0) := ⟨Y.B, Y.A, Y.hD, Y.N, Y.β1, by rw [Y.β2]; exact Y.hX⟩

lemma smc_Yy.ls' : a * smb_s F a ≤ 1 := by have := Y.hr'; have := mul_pos Y.a0 (zero_lt_one.trans_le Y.s1); linarith

lemma smc_Yy.krs : a * (k * smb_s F a) ≤ 8 := by
  have := Y.hr; have a0 := Y.a0; have := Y.s1
  have h : a * (k * smb_s F a) ≤ a * ((k + F.q.P + 6) * smb_s F a) := by gcongr; linarith [(Nat.cast_nonneg F.q.P : (0 : ℝ) ≤ _)]
  linarith

lemma smc_Yy.near {r : ℕ} (hr : r ≤ k + F.q.P + 6) {z u : F.Site a} (h : u ∈ smb_cu z (r * smb_s F a)) : F.dst a z u ≤ 1 := by
  have a0 := Y.a0; have := Y.s1
  have h1 := smb_len_cu h
  unfold sm_Fam.dst
  calc a * (cov_len (u - z) : ℝ) ≤ a * ((4 * (r * smb_s F a) : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast h1) a0.le
    _ ≤ a * ((4 * ((k + F.q.P + 6) * smb_s F a) : ℕ) : ℝ) := by gcongr
    _ ≤ 1 := by refine le_trans (le_of_eq ?_) Y.hr; push_cast; ring

lemma smc_Yy.nearO {r : ℕ} (hr : r ≤ k + F.q.P + 6) {z u : F.Site a} (h : u ∈ smb_cu z (r * smb_s F a)) : F.Om a z ≤ 8 * F.Om a u ∧ F.nr a u ≤ F.nr a z + 1 := by
  have d := Y.near hr h
  refine ⟨smc_O_near Y.a0 ?_, (smc_r_tri Y.a0 z u).trans (add_le_add_right d _)⟩
  exact le_trans (le_of_eq (smc_d_symm u z)) d

/-- Size of a letter and of its kernel with `X`. -/
lemma smc_Yy.le_sz {c : ℝ} {r : ℕ} (c0 : 0 ≤ c) {e : F.Site a → F.Site a → ℝ} (H : smc_Le F a c r e) (z : F.Site a) :
    F.GGk a t (e z) (e z) ≤ (256 * (c * (2 * (r + 1) + 1) ^ 4) ^ 2 * K0 + c) / (smb_s F a : ℝ) ^ 2 := smc_Le_sz Y.B Y.A Y.ls' c0 (by linarith [Y.K1]) Y.qs H z

lemma smc_Yy.cs {v : ℝ} (v0 : 0 ≤ v) {e : F.Site a → ℝ} (h : F.GGk a t e e ≤ v ^ 2) : F.GGk a t e (smb_hX F a) ≤ v * smc_β F K0 a 0 := by
  have r0 := Y.mm.r0
  refine (smb_GGk_cs Y.B r0 Y.hD _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) v0)
  · exact Real.sqrt_le_iff.2 ⟨v0, h⟩
  · exact Real.sqrt_le_iff.2 ⟨by linarith [Y.β1], Y.mm.hX⟩

end
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem smc_sums (Y : smc_Yy F K0 k Pl a t) {c : ℝ} {r : ℕ} (c0 : 0 ≤ c) (hr : r ≤ k + F.q.P + 6) {e : F.Site a → F.Site a → ℝ} (H : smc_Le F a c r e) :
    a ^ 3 * ∑ z, F.O3 a z * F.GGk a t (e z) (smb_hX F a) ≤ smc_cL k r K0 c * (1 + F.S a 0) ∧
    a ^ 3 * ∑ z, F.Om a z * smc_ζz F a z * F.GGk a t (e z) (smb_hX F a) ≤ smc_cL k r K0 c * smb_y a ^ 168 ∧
    ∀ R, 0 < R → a ^ 3 * ∑ z, (if R < F.nr a z then F.O3 a z else 0) * F.GGk a t (e z) (smb_hX F a) ≤ smc_cL k r K0 c * (smb_y a ^ 102 / R ^ 2) := by
  have a0 := Y.a0; have s1 := Y.s1; have K1 := Y.K1; have S0 := Y.S0; have y1 := Y.y1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have l0 : 0 < bx_LL a := by linarith [Y.Z.l1]
  have r0 := Y.mm.r0
  have G0 := sm_G2_nn Y.B (t := t) r0
  have k10 := smb_c10_1 Y.A.K.k1
  have on := fun x : F.Site a => smb_Om_pos x
  have o2 := fun x : F.Site a => smb_Om2 x
  have g0 := fun z => smb_GGk_nn Y.B r0 (t := t) (e z) (smb_hX F a)
  set q := 81 * ((r : ℝ) + 1) ^ 4 * c with hq
  have q0 : 0 ≤ q := by positivity
  set v := 256 * (c * (2 * ((r : ℝ) + 1) + 1) ^ 4) ^ 2 * K0 + c with hv
  have v0 : 0 ≤ v := by positivity
  have hC : smc_cL k r K0 c = (1 + 512) * 4 * (q * smb_c10 k + 40000 * q) * (1 + K0) + (1 + 2 * K0 ^ 4) * (1 + v) := rfl
  have P1 : 0 ≤ q * smb_c10 k := by positivity
  have P2 : 0 ≤ v * K0 := by positivity
  -- crude bound of the kernel
  have cr : ∀ z, a ^ 3 * F.GGk a t (e z) (smb_hX F a) ≤ a ^ 4 * ((1 + v) * K0 ^ 2 * smb_y a ^ 101) := fun z => by
    have h := Y.cs (e := e z) (v := √v / smb_s F a) (by positivity) (by rw [div_pow, Real.sq_sqrt v0]; exact Y.le_sz c0 H z)
    have sv : √v ≤ 1 + v := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    calc _ ≤ a ^ 3 * (√v / smb_s F a * smc_β F K0 a 0) := by gcongr
      _ = a ^ 4 * (√v * (a * smb_s F a)⁻¹ * smc_β F K0 a 0) := by field_simp
      _ ≤ a ^ 4 * ((1 + v) * (K0 * smb_y a ^ 51) * (K0 * smb_y a ^ 50)) := by
          have := Y.β1
          gcongr
          · exact Y.li
          · exact Y.βy
      _ = _ := by rw [show (101 : ℕ) = 51 + 50 from rfl, pow_add (smb_y a) 51]; ring
  have crs : ∀ w : F.Site a → ℝ, (∀ z, 0 ≤ w z) → a ^ 3 * ∑ z, w z * F.GGk a t (e z) (smb_hX F a) ≤ (a ^ 4 * ∑ z, w z) * ((1 + v) * K0 ^ 2 * smb_y a ^ 101) := fun w w0 => by
    rw [mul_sum, mul_sum, sum_mul]
    refine sum_le_sum fun z _ => ?_
    calc _ = w z * (a ^ 3 * F.GGk a t (e z) (smb_hX F a)) := by ring
      _ ≤ w z * (a ^ 4 * ((1 + v) * K0 ^ 2 * smb_y a ^ 101)) := mul_le_mul_of_nonneg_left (cr z) (w0 z)
      _ = _ := by ring
  have O2 := Y.O2
  refine ⟨?_, ?_, fun R R0 => ?_⟩
  · have h := smc_Le_sum Y.B Y.A Y.krs Y.ls' c0 H (w := F.O3 a) (W := fun u => 512 * F.O3 a u) (b := 8) (by norm_num) (fun z => (smb_O3_pos z).le)
      (fun z => by unfold sm_Fam.O3; calc F.Om a z ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (on z).le (o2 z) 3
                                     _ = 8 := by norm_num) (fun u => by have := smb_O3_pos u; positivity)
      (fun z u hu => by
        unfold sm_Fam.O3
        calc F.Om a z ^ 3 ≤ (8 * F.Om a u) ^ 3 := pow_le_pow_left₀ (on z).le (Y.nearO hr hu).1 3
          _ = _ := by ring)
    have e1 : F.GG a t (fun u => 512 * F.O3 a u) (F.O3 a) = 512 * F.GG a t (F.O3 a) (F.O3 a) := by
      unfold sm_Fam.GG; simp only [mul_sum]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 512)]; ring
    have e2 : F.GG a t (F.O3 a) (F.O3 a) ≤ 4 * F.S a 0 := by
      have e := smb_S_GG Y.B Y.A.O
      have g0 : 0 ≤ F.GG a t (F.O3 a) (F.O3 a) := by unfold sm_Fam.GG; exact mul_nonneg (by positivity) (sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (mul_nonneg (abs_nonneg _) (G0 u v)) (abs_nonneg _))
      nlinarith [Y.A.O.r1]
    rw [e1] at h
    refine h.trans ?_
    calc _ ≤ q * smb_c10 k * (512 * (4 * F.S a 0)) + 8 * (40000 * q) * 1 := by rw [mul_one]; gcongr
      _ ≤ (1 + 512) * 4 * (q * smb_c10 k + 40000 * q) * (1 + F.S a 0) := by nlinarith [mul_nonneg P1 S0, mul_nonneg q0 S0]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          rw [hC]
          have : (1 + 512) * 4 * (q * smb_c10 k + 40000 * q) ≤ (1 + 512) * 4 * (q * smb_c10 k + 40000 * q) * (1 + K0) := le_mul_of_one_le_right (by positivity) (by linarith)
          have : 0 ≤ (1 + 2 * K0 ^ 4) * (1 + v) := by positivity
          linarith
  · have zz := fun z : F.Site a => smc_ζz0 (F := F) l0 z
    have h1 := smc_Le_sum Y.B Y.A Y.krs Y.ls' c0 H (w := fun z => if F.nr a z ≤ bx_LL a then F.Om a z else 0) (W := fun u => 8 * if F.nr a u ≤ bx_LL a + 1 then F.Om a u else 0) (b := 2) (by norm_num)
      (fun z => by split_ifs; exacts [(on z).le, le_rfl]) (fun z => by split_ifs; exacts [o2 z, by norm_num]) (fun u => by have := (on u).le; split_ifs <;> positivity)
      (fun z u hu => by
        obtain ⟨n1, n2⟩ := Y.nearO hr hu
        have := (on u).le
        by_cases hz : F.nr a z ≤ bx_LL a
        · rw [ite_eq_left hz, ite_eq_left (by linarith)]; exact n1
        · rw [ite_eq_right hz]; split_ifs <;> positivity)
    have e1 : F.GG a t (fun u => 8 * if F.nr a u ≤ bx_LL a + 1 then F.Om a u else 0) (F.O3 a) = 8 * F.GG a t (fun u => if F.nr a u ≤ bx_LL a + 1 then F.Om a u else 0) (F.O3 a) := by
      unfold sm_Fam.GG; simp only [mul_sum]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; ring
    rw [e1] at h1
    have h2 := crs (fun z => if bx_LL a < F.nr a z then F.Om a z * smc_ζz F a z else 0) (fun z => by split_ifs; exacts [mul_nonneg (on z).le (zz z).1.le, le_rfl])
    have h3 : a ^ 4 * ∑ z : F.Site a, (if bx_LL a < F.nr a z then F.Om a z * smc_ζz F a z else 0) ≤ K0 * smb_y a := by
      refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)) O2
      split_ifs with hz
      · have b1 : 1 ≤ 1 + F.nr a z ^ 2 / bx_LL a := by have : 0 ≤ F.nr a z ^ 2 / bx_LL a := by positivity
                                                       linarith
        have b2 : bx_LL a ≤ 1 + F.nr a z ^ 2 / bx_LL a := by
          have : bx_LL a ≤ F.nr a z ^ 2 / bx_LL a := by rw [le_div_iff₀ l0]; nlinarith
          linarith
        have b3 : 1 + F.nr a z ^ 2 ≤ bx_LL a * (1 + F.nr a z ^ 2 / bx_LL a) := by
          rw [mul_add, mul_div_cancel₀ _ l0.ne']; linarith [Y.Z.l1]
        have b4 : smc_ζz F a z ≤ F.Om a z := by
          rw [smb_Om_eq]; unfold smc_ζz
          set w := 1 + F.nr a z ^ 2 / bx_LL a with hw
          have w0 : 0 < w := by linarith
          rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : bx_LL a * w ≤ w ^ 4 := by
            calc _ ≤ w * w := by gcongr
              _ = w ^ 2 := by ring
              _ ≤ _ := pow_le_pow_right₀ b1 (by norm_num)
          have : 0 < w ^ 4 := by positivity
          linarith
        rw [sq]; exact mul_le_mul_of_nonneg_left b4 (on z).le
      · positivity
    have sp : a ^ 3 * ∑ z, F.Om a z * smc_ζz F a z * F.GGk a t (e z) (smb_hX F a) ≤ a ^ 3 * ∑ z, (if F.nr a z ≤ bx_LL a then F.Om a z else 0) * F.GGk a t (e z) (smb_hX F a)
        + a ^ 3 * ∑ z, (if bx_LL a < F.nr a z then F.Om a z * smc_ζz F a z else 0) * F.GGk a t (e z) (smb_hX F a) := by
      rw [← mul_add, ← sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
      by_cases hz : F.nr a z ≤ bx_LL a
      · rw [ite_eq_left hz, ite_eq_right (not_lt.2 hz), zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (on z).le (zz z).2) (g0 z)
      · rw [ite_eq_right hz, ite_eq_left (not_le.1 hz), zero_mul, zero_add]
    have y168 : 1 ≤ smb_y a ^ 168 := one_le_pow₀ y1
    have y102 : smb_y a ^ 102 ≤ smb_y a ^ 168 := pow_le_pow_right₀ y1 (by norm_num)
    have k3 : K0 ^ 3 ≤ K0 ^ 4 := pow_le_pow_right₀ K1 (by norm_num)
    refine sp.trans ((add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))).trans ?_)
    calc _ ≤ q * smb_c10 k * (8 * (K0 * smb_y a ^ 168)) + 2 * (40000 * q) * smb_y a ^ 168 + (1 + v) * K0 ^ 4 * smb_y a ^ 168 := by
          refine add_le_add (add_le_add ?_ (le_mul_of_one_le_right (by positivity) y168)) ?_
          · gcongr; exact Y.Gl
          · calc _ = (1 + v) * K0 ^ 3 * smb_y a ^ 102 := by rw [show (102 : ℕ) = 101 + 1 from rfl, pow_succ (smb_y a)]; ring
              _ ≤ _ := by gcongr
      _ = (8 * (q * smb_c10 k) * K0 + 2 * (40000 * q) + K0 ^ 4 * (1 + v)) * smb_y a ^ 168 := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          rw [hC]
          have : 0 ≤ q * smb_c10 k * K0 := by positivity
          have : 0 ≤ q * K0 := by positivity
          have : 0 ≤ K0 ^ 4 * (1 + v) := by positivity
          nlinarith
  · have h2 := crs (fun z => if R < F.nr a z then F.O3 a z else 0) (fun z => by have := (smb_O3_pos z).le; split_ifs <;> positivity)
    have h3 : a ^ 4 * ∑ z : F.Site a, (if R < F.nr a z then F.O3 a z else 0) ≤ 2 / R ^ 2 * (K0 * smb_y a) := by
      calc _ ≤ a ^ 4 * ∑ z : F.Site a, 2 / R ^ 2 * F.Om a z ^ 2 := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
            split_ifs with hz
            · unfold sm_Fam.O3
              have : F.Om a z ≤ 2 / R ^ 2 := by rw [smb_Om_eq]; gcongr; nlinarith
              calc F.Om a z ^ 3 = F.Om a z * F.Om a z ^ 2 := by ring
                _ ≤ _ := by gcongr
            · positivity
        _ = 2 / R ^ 2 * (a ^ 4 * ∑ z : F.Site a, F.Om a z ^ 2) := by rw [← mul_sum]; ring
        _ ≤ _ := by gcongr
    refine h2.trans ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_)
    have k3 : K0 ^ 3 ≤ K0 ^ 4 := pow_le_pow_right₀ K1 (by norm_num)
    calc _ = 2 * K0 ^ 3 * (1 + v) * (smb_y a ^ 102 / R ^ 2) := by rw [show (102 : ℕ) = 101 + 1 from rfl, pow_succ (smb_y a)]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hC]
          have : 0 ≤ (1 + 512) * 4 * (q * smb_c10 k + 40000 * q) * (1 + K0) := by positivity
          have : 2 * K0 ^ 3 * (1 + v) ≤ 2 * K0 ^ 4 * (1 + v) := by gcongr
          nlinarith

end

section
open MeasureTheory Filter Topology Finset
open scoped Matrix Nat
variable {F : sm_Fam} {a t : ℝ} {k : ℕ} {β : ℝ}
section
variable (W : smc_Mm F a t k β)
include W
lemma smc_XE2 (D : ℕ) : √(∫ χ, (smc_X F a χ ^ D) ^ 2 ∂F.law a t) ≤ smc_cM D * β ^ D := by
  have b0 : 0 < β := by linarith [W.β1]
  have z0 : F.GGk a t (fun _ => 0) (fun _ => 0) ≤ 1 ^ 2 := by unfold sm_Fam.GGk sm_Fam.kf; simp
  have h := smc_mom W (fun _ => 0) (v := 1) zero_le_one z0 0 D
  simp only [pow_zero, one_mul] at h
  refine Real.sqrt_le_iff.2 ⟨by have := smc_cM1 D; positivity, h.trans ?_⟩
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have q : (0 : ℝ) ≤ ((0 + D + (0 + D) - 1)‼ : ℝ) := by positivity
  unfold smc_cM
  nlinarith [Real.sq_sqrt q, Real.sqrt_nonneg ((0 + D + (0 + D) - 1)‼ : ℝ)]

lemma smc_XE1 (D : ℕ) : ∫ χ, |smc_X F a χ ^ D| ∂F.law a t ≤ smc_cM D * β ^ D := by
  have := W.A.pr
  have h := smc_tail W.A ((smc_X_Po (F := F) (a := a)).pow D).abs (w := fun _ => 1) aestronglyMeasurable_const (T := Set.univ) MeasurableSet.univ (by simp) (by simp)
  simp only [mul_one, sq_abs, probReal_univ, Real.sqrt_one] at h
  exact (le_abs_self _).trans (h.trans (smc_XE2 W D))

theorem smc_sc (hK : (F.C1 a)⁻¹.IsSymm) {C C₀ M : ℝ} {V₀ : (F.par a).Pot} {QW Q3 EY : Finset ((F.par a).Blk ((F.par a).J + F.m a)) → (F.par a).Fld → ℝ}
    (H : sh_LastStep' (F.par a) (F.m a) C (4 * M) (F.g a) V₀ (F.fl a t).1 (F.fl a t).2 QW Q3 EY) (C0 : 0 ≤ C₀) {Θ : F.Fld a → ℝ}
    (hΘ : sh1_Cut (sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a))) C₀ Θ) (oΘ : ∀ χ ∈ sh_Typ (F.par a) (F.m a) M (F.g a), Θ χ = 1) (sΘ : tsupport Θ ⊆ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a))
    {h U : F.Site a → ℝ} (hU : ∀ y, (F.C1 a)⁻¹.mulVec U y = h y) {r0 : ℝ} (r00 : 0 ≤ r0) {P R : F.Fld a → ℝ} (hP : smc_Po P) (mR : Measurable R)
    (hf : ∀ χ ∈ sh_Typ (F.par a) (F.m a) (4 * M) (F.g a), |fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ U + P χ - R χ| ≤ r0) (m : ℕ) :
    |∫ χ, ((∑ x, h x * χ x) + P χ) * smc_X F a χ ^ (2 * m + 1) ∂F.law a t - (2 * m + 1) * (∑ y, smb_hX F a y * U y) * ∫ χ, smc_X F a χ ^ (2 * m) ∂F.law a t| ≤
      |∫ χ, R χ * (smc_X F a χ ^ (2 * m + 1) * Θ χ) ∂F.law a t| + r0 * (smc_cM (2 * m + 1) * β ^ (2 * m + 1)) +
      (C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U * (smc_cM (2 * m + 1) * β ^ (2 * m + 1)) + √(∫ χ, (((∑ x, h x * χ x) + P χ) * smc_X F a χ ^ (2 * m + 1)) ^ 2 ∂F.law a t)
        + (2 * m + 1) * |∑ y, smb_hX F a y * U y| * (smc_cM (2 * m) * β ^ (2 * m))) * √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) := by
  have A := W.A
  have := A.pr
  have b0 : 0 < β := by linarith [W.β1]
  set μ := F.law a t with hμ
  set Ty := sh_Typ (F.par a) (F.m a) M (F.g a) with hTy
  have mT : MeasurableSet Tyᶜ := (sh_Typ_ok (F.par a) (F.m a) M (F.g a)).1.measurableSet.compl
  set q := √(μ.real Tyᶜ) with hq
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  set X : F.Fld a → ℝ := smc_X F a with hX
  set Y : F.Fld a → ℝ := fun χ => ∑ x, h x * χ x with hY
  have pX : smc_Po X := smc_X_Po
  have pY : smc_Po Y := smc_Po.lin h
  have dX0 : ContDiff ℝ 1 X := by rw [hX]; unfold smc_X; fun_prop
  have dX : ContDiff ℝ 1 fun χ => X χ ^ (2 * m + 1) := dX0.pow _
  set hu := ∑ y, smb_hX F a y * U y with hhu
  have fX : ∀ χ, fderiv ℝ (fun χ => X χ ^ (2 * m + 1)) χ U = (2 * m + 1) * hu * X χ ^ (2 * m) := fun χ => by
    have h1 : HasFDerivAt X (∑ x, smb_hX F a x • (ContinuousLinearMap.proj x : F.Fld a →L[ℝ] ℝ)) χ := HasFDerivAt.fun_sum fun x _ => (ContinuousLinearMap.proj x : F.Fld a →L[ℝ] ℝ).hasFDerivAt.const_mul (smb_hX F a x)
    have h2 : (∑ x, smb_hX F a x • (ContinuousLinearMap.proj x : F.Fld a →L[ℝ] ℝ)) U = hu := by simp [hhu]
    rw [(h1.pow (2 * m + 1)).fderiv, FunLike.coe_smul, Pi.smul_apply, h2, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    push_cast; ring
  have Z1 : ContDiff ℝ 1 (F.Z1 a t) := H.smooth.of_le (by norm_cast)
  have Θ1 : ContDiff ℝ 1 Θ := hΘ.smooth.of_le (by norm_cast)
  have cΘ := Θ1.continuous
  have ci : ∀ {f : F.Fld a → ℝ}, Continuous f → HasCompactSupport f → Integrable f μ := fun hf hc => sh1_coarse_int Z1.continuous hf hc
  obtain ⟨c, hc⟩ := H.log_eq
  have main := sh1_score_cut hK H.pos Z1 Θ1 hΘ.comp dX U
  change ∫ χ, (χ ⬝ᵥ (F.C1 a)⁻¹.mulVec U) * (X χ ^ (2 * m + 1) * Θ χ) ∂μ = ∫ χ, fderiv ℝ (fun χ => X χ ^ (2 * m + 1)) χ U * Θ χ ∂μ + ∫ χ, X χ ^ (2 * m + 1) * fderiv ℝ Θ χ U ∂μ + ∫ χ, X χ ^ (2 * m + 1) * Θ χ * (fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ) ∂μ at main
  have e1 : ∀ χ : F.Fld a, (χ ⬝ᵥ (F.C1 a)⁻¹.mulVec U) = Y χ := fun χ => by
    rw [hY]; unfold dotProduct; exact sum_congr rfl fun y _ => by rw [hU]; ring
  simp only [e1, fX] at main
  have aΘ : ∀ χ, |Θ χ| ≤ 1 := fun χ => abs_le.2 ⟨by linarith [hΘ.nn χ], hΘ.le χ⟩
  have bd : ∀ {f : F.Fld a → ℝ}, smc_Po f → Integrable (fun χ => f χ * Θ χ) μ := fun hf => ci (hf.1.mul cΘ) hΘ.comp.mul_left
  set G : F.Fld a → ℝ := fun χ => fderiv ℝ (F.Z1 a t) χ U / F.Z1 a t χ with hG
  have cG : Continuous G := ((Z1.continuous_fderiv one_ne_zero).clm_apply continuous_const).div Z1.continuous fun χ => (H.pos χ).ne'
  have pD : smc_Po fun χ => X χ ^ (2 * m + 1) := pX.pow _
  have iG : Integrable (fun χ => X χ ^ (2 * m + 1) * Θ χ * G χ) μ := ci ((pD.1.mul cΘ).mul cG) (hΘ.comp.mul_left.mul_right)
  -- typical fields
  have typ : ∀ χ, |X χ ^ (2 * m + 1) * Θ χ * (G χ + P χ - R χ)| ≤ r0 * |X χ ^ (2 * m + 1)| := fun χ => by
    by_cases h0 : Θ χ = 0
    · simp only [h0, mul_zero, zero_mul, abs_zero]; positivity
    have hχ := sΘ (subset_tsupport Θ h0)
    have U4 := (sh_Typ_ok (F.par a) (F.m a) (4 * M) (F.g a)).1.mem_nhds hχ
    have d : G χ = fderiv ℝ (fun χ => -sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) χ U := by
      have h1 : fderiv ℝ (fun χ => Real.log (F.Z1 a t χ)) χ = (F.Z1 a t χ)⁻¹ • fderiv ℝ (F.Z1 a t) χ := fderiv.log (Z1.differentiable one_ne_zero χ) (H.pos χ).ne'
      have h2 : (fun χ => Real.log (F.Z1 a t χ)) =ᶠ[𝓝 χ] fun χ => c + (-sh_V1 (F.par a) (F.m a) (F.fl a t).1 χ + sh_Q (F.par a) (F.m a) (F.fl a t).1 QW Q3 χ + sh_EE (F.par a) (F.m a) EY χ) := by
        filter_upwards [U4] with ψ hψ
        refine (hc ψ hψ).trans ?_
        unfold sh_Q sh_EE; ring
      have h3 := h2.fderiv_eq (𝕜 := ℝ)
      rw [h1, fderiv_const_add] at h3
      rw [← h3]; simp [hG, div_eq_inv_mul]
    rw [d, abs_mul, abs_mul, mul_comm r0]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (aΘ χ)) (hf χ hχ) (abs_nonneg _) (abs_nonneg _)
  have iP : Integrable (fun χ => X χ ^ (2 * m + 1) * Θ χ * P χ) μ := ((bd (pD.mul hP)).congr (ae_of_all _ fun χ => by ring))
  have iD : Integrable (fun χ => |X χ ^ (2 * m + 1)|) μ := pD.abs.intN A
  have iE : Integrable (fun χ => X χ ^ (2 * m + 1) * Θ χ * (G χ + P χ - R χ)) μ :=
    (iD.const_mul r0).mono' (((pD.1.mul cΘ).measurable.mul ((cG.add hP.1).measurable.sub mR)).aestronglyMeasurable) (ae_of_all _ typ)
  have iR : Integrable (fun χ => R χ * (X χ ^ (2 * m + 1) * Θ χ)) μ := (((iG.add iP).sub iE).congr (ae_of_all _ fun χ => by simp only [Pi.add_apply, Pi.sub_apply]; ring))
  have b4 : |∫ χ, X χ ^ (2 * m + 1) * Θ χ * (G χ + P χ - R χ) ∂μ| ≤ r0 * (smc_cM (2 * m + 1) * β ^ (2 * m + 1)) := by
    refine (smb_absint (iD.const_mul r0) typ).trans ?_
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (smc_XE1 W _) r00
  have s4 : ∫ χ, X χ ^ (2 * m + 1) * Θ χ * (G χ + P χ - R χ) ∂μ = ∫ χ, X χ ^ (2 * m + 1) * Θ χ * G χ ∂μ + ∫ χ, X χ ^ (2 * m + 1) * Θ χ * P χ ∂μ - ∫ χ, R χ * (X χ ^ (2 * m + 1) * Θ χ) ∂μ := by
    have i12 : Integrable (fun χ => X χ ^ (2 * m + 1) * Θ χ * G χ + X χ ^ (2 * m + 1) * Θ χ * P χ) μ := iG.add iP
    rw [← integral_add iG iP, ← integral_sub i12 iR]
    exact integral_congr_ae (ae_of_all _ fun χ => by ring)
  -- the derivative of the cut-off
  have b3 : |∫ χ, X χ ^ (2 * m + 1) * fderiv ℝ Θ χ U ∂μ| ≤ C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U * (smc_cM (2 * m + 1) * β ^ (2 * m + 1)) * q := by
    set p := C₀ * sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) U with hp
    have p0 : 0 ≤ p := mul_nonneg C0 (apply_nonneg _ _)
    have mI : AEStronglyMeasurable (Tyᶜ.indicator (1 : F.Fld a → ℝ)) μ := (measurable_one.indicator mT).aestronglyMeasurable
    have h1 := smc_tail A pD.abs (w := Tyᶜ.indicator 1) mI mT (fun χ => by rcases smb_01 Tyᶜ χ with c | c <;> rw [c] <;> norm_num) (fun χ h => Set.indicator_of_notMem h _)
    simp only [sq_abs] at h1
    have iI : Integrable (fun χ => |X χ ^ (2 * m + 1)| * Tyᶜ.indicator 1 χ) μ := iD.mono' (pD.abs.1.aestronglyMeasurable.mul mI) (ae_of_all _ fun χ => by
      rw [Real.norm_eq_abs, abs_mul, abs_abs]; refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rcases smb_01 Tyᶜ χ with c | c <;> rw [c] <;> norm_num)
    refine (smb_absint (iI.const_mul p) fun χ => ?_).trans ?_
    · rw [abs_mul]
      by_cases hχ : χ ∈ Ty
      · rw [hΘ.d0 χ U (le_of_lt hχ), abs_zero, mul_zero]
        have : 0 ≤ Tyᶜ.indicator (1 : F.Fld a → ℝ) χ := by rcases smb_01 Tyᶜ χ with c | c <;> rw [c] <;> norm_num
        positivity
      · have : (Tyᶜ).indicator (1 : F.Fld a → ℝ) χ = 1 := Set.indicator_of_mem (s := Tyᶜ) hχ 1
        rw [this, mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_right (hΘ.d χ U) (abs_nonneg _)
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right (smc_XE2 W _) q0))) p0).trans (le_of_eq (by ring))
  have drop : ∀ {f : F.Fld a → ℝ}, smc_Po f → |∫ χ, f χ ∂μ - ∫ χ, f χ * Θ χ ∂μ| ≤ √(∫ χ, f χ ^ 2 ∂μ) * q := fun {f} hf => by
    rw [← integral_sub (hf.intN A) (bd hf)]
    have : (fun χ => f χ - f χ * Θ χ) = fun χ => f χ * (1 - Θ χ) := by funext χ; ring
    rw [this]
    refine smc_tail (w := fun χ => 1 - Θ χ) A hf (continuous_const.sub cΘ).aestronglyMeasurable mT (fun χ => abs_le.2 ⟨by linarith [hΘ.le χ], by linarith [hΘ.nn χ]⟩) fun χ hχ => ?_
    rw [oΘ χ (Set.notMem_compl_iff.1 hχ), sub_self]
  have b5 := drop ((pY.add hP).mul pD)
  have b6 := (drop (pX.pow (2 * m))).trans (mul_le_mul_of_nonneg_right (smc_XE2 W (2 * m)) q0)
  have s1 : ∫ χ, (Y χ + P χ) * X χ ^ (2 * m + 1) * Θ χ ∂μ = ∫ χ, Y χ * (X χ ^ (2 * m + 1) * Θ χ) ∂μ + ∫ χ, X χ ^ (2 * m + 1) * Θ χ * P χ ∂μ := by
    rw [← integral_add ((bd (pY.mul pD)).congr (ae_of_all _ fun χ => by ring)) iP]
    exact integral_congr_ae (ae_of_all _ fun χ => by ring)
  have s2 : ∫ χ, (2 * m + 1) * hu * X χ ^ (2 * m) * Θ χ ∂μ = (2 * m + 1) * hu * ∫ χ, X χ ^ (2 * m) * Θ χ ∂μ := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun χ => by ring)
  rw [s2] at main
  have b6' : |(2 * m + 1) * hu * (∫ χ, X χ ^ (2 * m) ∂μ - ∫ χ, X χ ^ (2 * m) * Θ χ ∂μ)| ≤ (2 * m + 1) * |hu| * (smc_cM (2 * m) * β ^ (2 * m)) * q := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * m + 1), mul_assoc _ (_ * _) q]
    exact mul_le_mul_of_nonneg_left b6 (by positivity)
  set j1 := ∫ χ, R χ * (X χ ^ (2 * m + 1) * Θ χ) ∂μ
  have id : ∫ χ, (Y χ + P χ) * X χ ^ (2 * m + 1) ∂μ - (2 * m + 1) * hu * ∫ χ, X χ ^ (2 * m) ∂μ = (∫ χ, (Y χ + P χ) * X χ ^ (2 * m + 1) ∂μ - ∫ χ, (Y χ + P χ) * X χ ^ (2 * m + 1) * Θ χ ∂μ)
      + ∫ χ, X χ ^ (2 * m + 1) * fderiv ℝ Θ χ U ∂μ + ∫ χ, X χ ^ (2 * m + 1) * Θ χ * (G χ + P χ - R χ) ∂μ + j1 - (2 * m + 1) * hu * (∫ χ, X χ ^ (2 * m) ∂μ - ∫ χ, X χ ^ (2 * m) * Θ χ ∂μ) := by
    rw [s1, s4, main]; ring
  rw [id]
  have tri : ∀ p1 p2 p3 p4 p5 : ℝ, |p1 + p2 + p3 + p4 - p5| ≤ |p1| + |p2| + |p3| + |p4| + |p5| := fun p1 p2 p3 p4 p5 => by
    rw [abs_le]; constructor <;> linarith [neg_abs_le p1, neg_abs_le p2, neg_abs_le p3, neg_abs_le p4, neg_abs_le p5, le_abs_self p1, le_abs_self p2, le_abs_self p3, le_abs_self p4, le_abs_self p5]
  refine (tri _ _ _ _ _).trans ?_
  change _ ≤ |j1| + r0 * _ + (_ + √(∫ χ, ((Y χ + P χ) * X χ ^ (2 * m + 1)) ^ 2 ∂μ) + _) * q
  refine (add_le_add (add_le_add (add_le_add (add_le_add b5 b3) b4) (le_refl |j1|)) b6').trans (le_of_eq ?_)
  ring

end
end

section
open MeasureTheory Filter Topology Finset FlatTriviality
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}
theorem smc_U_sm (Y : smc_Yy F K0 k Pl a t) (hy : 10 ^ 4 ≤ smb_y a) {g : F.Site a → ℝ} (g0 : ∀ y, |g y| ≤ F.Om a y) (g3 : ∀ y, g y ≠ 0 → F.nr a y ≤ 3 * √(bx_LL a)) :
    sh_SmDir (F.par a) (F.m a) (smc_U F a g) fun x => a * smc_cU k F.q.P K0 * (F.Om a x * smc_ζz F a x) := by
  have a0 := Y.a0; have s1 := Y.s1; have K1 := Y.K1; have y1 := Y.y1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have l1 := Y.Z.l1
  have l0 : 0 < bx_LL a := by linarith
  have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
  have C0 : 0 ≤ smc_cU k F.q.P K0 := by unfold smc_cU; positivity
  have as : 1000 * (a * smb_s F a) ≤ 1 := by
    have h := Y.ls
    have h2 : K0 / smb_y a ^ 51 ≤ 1 / smb_y a := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have := pow_le_pow_right₀ y1 (show 2 ≤ 51 by norm_num)
      nlinarith [Y.yb]
    have h3 : 1 / smb_y a ≤ 1 / 10 ^ 4 := one_div_le_one_div_of_le (by norm_num) hy
    linarith
  constructor
  · intro x y
    rw [es]
    have h := (smc_slowW (F := F) a0 (by linarith) x y).1
    have h2 : Real.exp (10 * F.dst a x y) ≤ Real.exp ((cov_len (x - y) : ℝ) / (100 * smb_s F a)) := by
      refine Real.exp_le_exp.2 ?_
      have e : F.dst a x y = a * cov_len (x - y) := smc_d_symm x y
      rw [e, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right as (Nat.cast_nonneg (cov_len (x - y)) : (0 : ℝ) ≤ _)
      linarith
    have w0 : 0 ≤ F.Om a y * smc_ζz F a y := mul_nonneg (smb_Om_pos y).le (smc_ζz0 l0 y).1.le
    calc _ ≤ a * smc_cU k F.q.P K0 * (Real.exp ((cov_len (x - y) : ℝ) / (100 * smb_s F a)) * (F.Om a y * smc_ζz F a y)) := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right h2 w0)) (by positivity)
      _ = _ := by ring
  · intro n hn w x
    rw [es]
    change n ≤ F.q.P at hn
    have e : norm_diffs w (smc_U F a g) x = a * ∑ z, norm_diffs w (fun y => F.kk a y z) x * g z := by
      rw [smb_dw_eq w (smc_U F a g) x]
      simp only [smb_dw_eq w (fun y => F.kk a y _) x]
      unfold smc_U
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
    have b : ∀ z, |norm_diffs w (fun y => F.kk a y z) x * g z| ≤ if z ∈ smb_cu x ((k + F.q.P) * smb_s F a) then K0 / (smb_s F a : ℝ) ^ (4 + n) * (8 * 17 ^ 4 * (F.Om a x * smc_ζz F a x)) else 0 := fun z => by
      by_cases h0 : norm_diffs w (fun y => F.kk a y z) x * g z = 0
      · rw [h0, abs_zero]; have := (smb_Om_pos x).le; have := (smc_ζz0 (F := F) l0 x).1.le; split_ifs <;> positivity
      obtain ⟨v, hv, h2⟩ := smb_diffs_loc w _ x (left_ne_zero_of_mul h0)
      have hz : z ∈ smb_cu x ((k + F.q.P) * smb_s F a) := smb_cu_mono (by have := Y.A.K.s1; nlinarith) (smb_cu_tri hv (Y.A.K.ks v z h2))
      rw [ite_eq_left hz, abs_mul]
      refine mul_le_mul ((Y.kd n (by omega) 0 (Nat.zero_le _) w Fin.elim0 x z).1) ?_ (abs_nonneg _) (by positivity)
      have nr := Y.near (r := k + F.q.P) (by omega) hz
      have hx : F.nr a x ≤ 3 * √(bx_LL a) + 1 := by
        have h3 := g3 z (right_ne_zero_of_mul h0)
        have h4 : F.nr a x ≤ F.nr a z + F.dst a x z := smc_r_tri' a0 x z
        linarith
      have oz : F.Om a z ≤ 8 * F.Om a x := smc_O_near a0 nr
      have q1 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
      have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
      have hz1 : 1 ≤ 17 ^ 4 * smc_ζz F a x := by
        have h5 : 1 + F.nr a x ^ 2 / bx_LL a ≤ 17 := by
          have : F.nr a x ^ 2 / bx_LL a ≤ 16 := by
            rw [div_le_iff₀ l0, ← q2]
            have := pow_le_pow_left₀ (smb_nr0 x) (hx.trans (show _ ≤ 4 * √(bx_LL a) by linarith)) 2
            linarith
          linarith
        have p : 0 < 1 + F.nr a x ^ 2 / bx_LL a := by positivity
        unfold smc_ζz
        rw [← mul_pow]; refine one_le_pow₀ ?_
        rw [← div_eq_mul_inv, le_div_iff₀ p]; linarith
      calc _ ≤ 8 * F.Om a x := (g0 z).trans oz
        _ ≤ 8 * F.Om a x * (17 ^ 4 * smc_ζz F a x) := le_mul_of_one_le_right (by have := smb_Om_pos x; positivity) hz1
        _ = _ := by ring
    have w0 : 0 ≤ F.Om a x * smc_ζz F a x := mul_nonneg (smb_Om_pos x).le (smc_ζz0 l0 x).1.le
    rw [e, abs_mul, abs_of_pos a0]
    calc _ ≤ (smb_s F a : ℝ) ^ n * (a * (81 * (((k + F.q.P : ℕ) : ℝ) + 1) ^ 4 * (smb_s F a : ℝ) ^ 4 * (K0 / (smb_s F a : ℝ) ^ (4 + n) * (8 * 17 ^ 4 * (F.Om a x * smc_ζz F a x))))) := by
          gcongr
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => b z).trans ?_)
          rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
          exact mul_le_mul_of_nonneg_right (smc_near2 x Y.A.K.s1 _) (by positivity)
      _ = _ := by unfold smc_cU; rw [pow_add]; field_simp

end
end RealTime.Mass.N
