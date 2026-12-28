import FixedCoupling.RgSmcC7
/-!
# Prop. A, part C8: `β`; the sums of `K(letter, X)` against `Ω³`, `Ωζ`, and the tails
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

noncomputable def smc_β (F : sm_Fam) (K0 a t : ℝ) : ℝ := √(K0 * (1 + F.S a t))
/-- The cut-off of the majorants. -/
noncomputable def smc_ζz (F : sm_Fam) (a : ℝ) (x : F.Site a) : ℝ := (1 + F.nr a x ^ 2 / bx_LL a)⁻¹ ^ 4

section
variable (Y : smc_Yy F K0 k Pl a t)
include Y
lemma smc_Yy.a0 : 0 < a := Y.Z.a0
lemma smc_Yy.y1 : 1 ≤ smb_y a := smb_y1 Y.Z.l1
lemma smc_Yy.s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast Y.A.K.s1
lemma smc_Yy.β2 : smc_β F K0 a t ^ 2 = K0 * (1 + F.S a t) := Real.sq_sqrt (mul_nonneg (by linarith [Y.K1]) (by linarith [Y.S0]))
lemma smc_Yy.β1 : 1 ≤ smc_β F K0 a t := Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le Y.K1 (by linarith [Y.S0]))
lemma smc_Yy.βp (m : ℕ) : smc_β F K0 a t ^ (2 * m) = K0 ^ m * (1 + F.S a t) ^ m := by rw [pow_mul, Y.β2, mul_pow]
lemma smc_Yy.βy : smc_β F K0 a t ≤ K0 * smb_y a ^ 50 := by
  have := Y.y1; have := Y.K1
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ ≤ K0 * (K0 * smb_y a ^ 100) := mul_le_mul_of_nonneg_left Y.S1 (by linarith)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring
lemma smc_Yy.mm : smc_Mm F a t k (smc_β F K0 a t) := ⟨Y.B, Y.A, Y.hD, Y.N, Y.β1, by rw [Y.β2]; exact Y.hX⟩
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
lemma smc_Yy.cs {v : ℝ} (v0 : 0 ≤ v) {e : F.Site a → ℝ} (h : F.GGk a t e e ≤ v ^ 2) : F.GGk a t e (smb_hX F a) ≤ v * smc_β F K0 a t := by
  have r0 := Y.mm.r0
  refine (smb_GGk_cs Y.B r0 Y.hD _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) v0)
  · exact Real.sqrt_le_iff.2 ⟨v0, h⟩
  · exact Real.sqrt_le_iff.2 ⟨by linarith [Y.β1], Y.mm.hX⟩
end

lemma smc_ζz0 (a0 : 0 < bx_LL a) (x : F.Site a) : 0 < smc_ζz F a x ∧ smc_ζz F a x ≤ 1 := by
  have : 0 ≤ F.nr a x ^ 2 / bx_LL a := by positivity
  unfold smc_ζz
  exact ⟨by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩

/-- `C`-constants of a letter family. -/
noncomputable def smc_cL (k r : ℕ) (K0 c : ℝ) : ℝ := (1 + 512) * 4 * (81 * ((r : ℝ) + 1) ^ 4 * c * smb_c10 k + 40000 * (81 * ((r : ℝ) + 1) ^ 4 * c)) * (1 + K0) + (1 + 2 * K0 ^ 4) * (1 + (256 * (c * (2 * (r + 1) + 1) ^ 4) ^ 2 * K0 + c))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem smc_sums (Y : smc_Yy F K0 k Pl a t) {c : ℝ} {r : ℕ} (c0 : 0 ≤ c) (hr : r ≤ k + F.q.P + 6) {e : F.Site a → F.Site a → ℝ} (H : smc_Le F a c r e) :
    a ^ 3 * ∑ z, F.O3 a z * F.GGk a t (e z) (smb_hX F a) ≤ smc_cL k r K0 c * (1 + F.S a t) ∧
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
    calc _ ≤ a ^ 3 * (√v / smb_s F a * smc_β F K0 a t) := by gcongr
      _ = a ^ 4 * (√v * (a * smb_s F a)⁻¹ * smc_β F K0 a t) := by field_simp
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
    have e2 : F.GG a t (F.O3 a) (F.O3 a) ≤ 4 * F.S a t := by
      have e := smb_S_GG Y.B Y.A.O
      have g0 : 0 ≤ F.GG a t (F.O3 a) (F.O3 a) := by unfold sm_Fam.GG; exact mul_nonneg (by positivity) (sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (mul_nonneg (abs_nonneg _) (G0 u v)) (abs_nonneg _))
      nlinarith [Y.A.O.r1]
    rw [e1] at h
    refine h.trans ?_
    calc _ ≤ q * smb_c10 k * (512 * (4 * F.S a t)) + 8 * (40000 * q) * 1 := by rw [mul_one]; gcongr
      _ ≤ (1 + 512) * 4 * (q * smb_c10 k + 40000 * q) * (1 + F.S a t) := by nlinarith [mul_nonneg P1 S0, mul_nonneg q0 S0]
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
end Rg
