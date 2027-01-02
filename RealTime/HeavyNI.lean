import RealTime.MassNI
import RealTime.HeavyNH
/-!
# Negative `t` (added bare mass): from the coarse field to the spins

Copies of the statements of `FixedCoupling/RgSmcC33, RgSmcC34, RgSmcC35, RgSmcC36` for `-C_t/4 ≤ τ ≤ 0`; second moments are bounded by their values at `t = 0` (`MassNMono`).
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.Heavy.N
open RealTime.Mass.N RealTime.Heavy
open Rg

section
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

end

section
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}
set_option maxRecDepth 20000 in
lemma smc_Yy.sdL (Y : smc_Yy F K0 k Pl a t) : smb_y a ^ 200 ≤ F.side a := by
  have l1 := Y.Z.l1
  rw [smb_y200 l1]
  exact (le_self_pow₀ (by linarith) (by omega)).trans Y.sd

set_option maxRecDepth 20000 in
lemma smc_Yy.farO (Y : smc_Yy F K0 k Pl a t) : a ^ 4 * ∑ x : F.Site a, (if F.side a / 32 < F.nr a x then F.O3 a x else 0) ≤ 2048 * K0 / smb_y a ^ 102 := by
  have a0 := Y.a0; have y1 := Y.y1; have K1 := Y.K1
  have y0 : 0 < smb_y a := by linarith
  have sd := Y.sdL
  have s0 : 0 < F.side a := lt_of_lt_of_le (by positivity) sd
  have e : ∀ x : F.Site a, (if F.side a / 32 < F.nr a x then F.O3 a x else 0) ≤ 2048 / F.side a ^ 2 * F.Om a x ^ 2 := fun x => by
    have o := smb_Om_pos x
    split_ifs with h
    · have : F.Om a x ≤ 2048 / F.side a ^ 2 := by
        rw [smb_Om_eq, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (F.side a / 32) ^ 2 ≤ F.nr a x ^ 2 := by gcongr
        nlinarith
      calc F.O3 a x = F.Om a x * F.Om a x ^ 2 := by unfold sm_Fam.O3; ring
        _ ≤ _ := by gcongr
    · positivity
  calc _ ≤ a ^ 4 * ∑ x : F.Site a, 2048 / F.side a ^ 2 * F.Om a x ^ 2 := by gcongr with x _; exact e x
    _ = 2048 / F.side a ^ 2 * (a ^ 4 * ∑ x : F.Site a, F.Om a x ^ 2) := by rw [← mul_sum]; ring
    _ ≤ 2048 / (smb_y a ^ 200) ^ 2 * (K0 * smb_y a) := mul_le_mul (by gcongr) Y.O2 (by positivity) (by positivity)
    _ = 2048 * K0 * (smb_y a ^ 1 / smb_y a ^ 400) := by rw [← pow_mul]; ring
    _ ≤ 2048 * K0 * (1 / smb_y a ^ 102) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]; exact pow_le_pow_right₀ y1 (by norm_num)
    _ = _ := by ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem smc_ZV (F : sm_Fam) (K0 : ℝ) (k : ℕ) : ∃ Cz : ℝ, 0 ≤ Cz ∧ ∀ {a t : ℝ} {Pl : ℕ}, smc_Yy F K0 k Pl a t → smc_JV F a t (fun u => F.kf a (smb_hX F a) u - smb_hX F a u) (smb_hX F a) ≤ Cz / smb_y a ^ 102 := by
  set c' := |smb_c10 k| + 1 with hc'
  set Cη := 256000000 * |K0| ^ 3 * 40000 + c' * (2048 * |K0|) with hη
  set Cn := (81 * k ^ 5 * 2049 ^ 3 * 8 * 40000 : ℝ) with hCn
  refine ⟨1024 * (2049 / 2) ^ 6 * (2049 ^ 3 * Cη) ^ 2 * |K0| + Cn * |K0| ^ 2, by positivity, ?_⟩
  intro a t Pl Y
  have a0 := Y.a0; have y1 := Y.y1; have K1 := Y.K1; have s1 := Y.s1; have S0 := Y.S0
  have y0 : 0 < smb_y a := by linarith
  have K00 : 0 ≤ K0 := by linarith
  rw [abs_of_nonneg K00] at hη ⊢
  have c0 : 0 ≤ c' := by positivity
  have η0 : 0 ≤ Cη := by positivity
  have sd := Y.sdL
  have y256 : 256 ≤ F.side a := by
    have l1 := Y.Z.l1
    calc (256 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ bx_LL a ^ 2 := by gcongr
      _ ≤ bx_LL a ^ (F.pw + 3) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := Y.sd
  have as0 : 0 ≤ a * smb_s F a := by positivity
  have as2 : (a * smb_s F a) ^ 2 ≤ K0 ^ 2 / smb_y a ^ 102 := by
    calc _ ≤ (K0 / smb_y a ^ 51) ^ 2 := by gcongr; exact Y.ls
      _ = _ := by rw [div_pow, ← pow_mul]
  set δ := 256000000 * K0 * (a * smb_s F a) ^ 2 with hδ
  have δ0 : 0 ≤ δ := by positivity
  set f : F.Site a → ℝ := fun u => (F.kf a (smb_hX F a) u - smb_hX F a u) / a ^ 3 with hf
  have ef : (fun u => F.kf a (smb_hX F a) u - smb_hX F a u) = fun u => a ^ 3 * f u := by funext u; rw [hf]; field_simp
  have o := fun x : F.Site a => smb_O3_pos x
  have fb : ∀ y, |f y| ≤ δ * F.O3 a y + c' * (if F.side a / 16 < F.nr a y then F.O3 a y else 0) := fun y => by
    rw [hf]; dsimp only
    rw [abs_div, abs_of_pos (by positivity : 0 < a ^ 3), div_le_iff₀ (by positivity)]
    have oy := o y
    split_ifs with h
    · have h1 := Mass.N.smb_kf_hX Y.A Y.krs y
      have h2 : |smb_hX F a y| = a ^ 3 * F.O3 a y := abs_of_pos (by unfold smb_hX; positivity)
      have h3 := abs_sub (F.kf a (smb_hX F a) y) (smb_hX F a y)
      have h4 : smb_c10 k * (a ^ 3 * F.O3 a y) ≤ |smb_c10 k| * (a ^ 3 * F.O3 a y) := by gcongr; exact le_abs_self _
      have h5 : 0 ≤ δ * F.O3 a y * a ^ 3 := by positivity
      rw [hc']; linarith
    · push Not at h
      have h1 := smc_kf_O3 Y.B Y.ok a0 Y.a4 Y.A.K.s1 Y.ls' (by linarith) Y.tr K00 Y.W y (by linarith)
      change |F.kf a (smb_hX F a) y - smb_hX F a y| ≤ _ at h1
      refine h1.trans (le_of_eq (by rw [hδ]; ring))
  have hG := Mass.N.smc_GGw (t := t) Y.B Y.A.O Y.A.a1 Y.A.sd (f := f) (w := fun y => δ * F.O3 a y + c' * (if F.side a / 16 < F.nr a y then F.O3 a y else 0)) (w' := fun y => δ * F.O3 a y + c' * (if F.side a / 32 < F.nr a y then F.O3 a y else 0)) (c := 2049 ^ 3) (by positivity)
    (fun x => by have := o x; split_ifs <;> positivity) fb fun r y z hr hz => by
      have oy := o y; have oz := o z
      have h1 : F.O3 a y ≤ 2049 ^ 3 * F.O3 a z := by
        have := pow_le_pow_left₀ (smb_Om_pos y).le (smb_Om_slow a0 (by linarith) hz) 3
        rwa [mul_pow] at this
      have h2 := smb_nr_cu a0 (smb_cu_symm.1 hz)
      have h3 : (if F.side a / 16 < F.nr a y then F.O3 a y else 0) ≤ 2049 ^ 3 * (if F.side a / 32 < F.nr a z then F.O3 a z else 0) := by
        split_ifs with q1 q2
        · exact h1
        · exfalso; apply q2; linarith
        · positivity
        · simp
      calc _ ≤ δ * (2049 ^ 3 * F.O3 a z) + c' * (2049 ^ 3 * (if F.side a / 32 < F.nr a z then F.O3 a z else 0)) := by gcongr
        _ = _ := by ring
  have ms : a ^ 4 * ∑ x : F.Site a, (δ * F.O3 a x + c' * (if F.side a / 32 < F.nr a x then F.O3 a x else 0)) ≤ Cη / smb_y a ^ 102 := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    calc _ = δ * (a ^ 4 * ∑ x : F.Site a, F.O3 a x) + c' * (a ^ 4 * ∑ x : F.Site a, (if F.side a / 32 < F.nr a x then F.O3 a x else 0)) := by ring
      _ ≤ 256000000 * K0 * (K0 ^ 2 / smb_y a ^ 102) * 40000 + c' * (2048 * K0 / smb_y a ^ 102) := by
          refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left as2 (by positivity)) Y.O34 (mul_nonneg (by positivity) (sum_nonneg fun x _ => (o x).le)) (by positivity)) (mul_le_mul_of_nonneg_left Y.farO c0)
      _ = _ := by rw [hη]; ring
  have m0 : 0 ≤ a ^ 4 * ∑ x : F.Site a, (δ * F.O3 a x + c' * (if F.side a / 32 < F.nr a x then F.O3 a x else 0)) := mul_nonneg (by positivity) (sum_nonneg fun x _ => by have := o x; split_ifs <;> positivity)
  rw [ef, smc_GG_JV a0]
  have n1 := (Mass.N.smc_ns Y.A Y.krs).trans (mul_le_mul_of_nonneg_left as2 (by positivity))
  have g1 : F.GG a t f f ≤ 1024 * (2049 / 2) ^ 6 * (2049 ^ 3 * Cη) ^ 2 * K0 / smb_y a ^ 102 := by
    calc _ ≤ 1024 * (2049 / 2) ^ 6 * (2049 ^ 3 * (Cη / smb_y a ^ 102)) ^ 2 * (K0 * smb_y a ^ 100) := by
          refine hG.trans ?_
          have : F.S a 0 ≤ K0 * smb_y a ^ 100 := by linarith [Y.S1]
          gcongr
      _ = 1024 * (2049 / 2) ^ 6 * (2049 ^ 3 * Cη) ^ 2 * K0 * (smb_y a ^ 100 / smb_y a ^ 204) := by rw [show 204 = 102 * 2 by norm_num, pow_mul]; ring
      _ ≤ 1024 * (2049 / 2) ^ 6 * (2049 ^ 3 * Cη) ^ 2 * K0 * (1 / smb_y a ^ 102) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]; exact pow_le_pow_right₀ y1 (by norm_num)
      _ = _ := by ring
  refine (add_le_add g1 n1).trans (le_of_eq ?_)
  rw [hCn]; ring

end

section
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The moments agree up to `y^-51 β^(2j+1)`.** -/
theorem smc_tr (F : sm_Fam) (K0 : ℝ) (k j : ℕ) : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ {a t : ℝ} {Pl : ℕ}, smc_Yy F K0 k Pl a t → smb_Law F a t → |smc_EX F a t (2 * j + 2) - F.Mo a t (j + 1)| ≤ Cr / smb_y a ^ 51 * smc_β F K0 a 0 ^ (2 * j + 1) := by
  obtain ⟨Cz, Cz0, hz⟩ := smc_ZV F K0 k
  set n := 2 * j + 1 with hn
  set T0 := √(((2 * n - 1)‼ : ℝ) * 4 ^ n) with hT0
  refine ⟨(n + 1) * (√Cz * (2 * T0)), by positivity, ?_⟩
  intro a t Pl Y Lw
  have a0 := Y.a0; have y1 := Y.y1; have K1 := Y.K1; have b1 := Y.β1; have S0 := Y.S0
  have y0 : 0 < smb_y a := by linarith
  have r1 := Y.A.O.r1
  have r0 : 0 < F.ra a := by linarith
  have := smc_jP_prob (F := F) (a := a) (t := t) Y.B
  set b := smc_β F K0 a 0 with hb
  have b0 : 0 ≤ b := by linarith
  have V1 : smc_JV F a t (F.kf a (smb_hX F a)) (smb_hX F a) ≤ 4 * b ^ 2 := by
    have h := Y.mm.hX
    change smc_JV F a t (F.kf a (smb_hX F a)) (smb_hX F a) ≤ b ^ 2 at h
    nlinarith [sq_nonneg b]
  have g0 : 0 ≤ F.GG a t (F.O3 a) (F.O3 a) := by
    unfold sm_Fam.GG
    exact mul_nonneg (by positivity) (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (abs_nonneg _) (sm_G2_nn Y.B r0.le x y)) (abs_nonneg _))
  have V2 : smc_JV F a t (smb_hX F a) (fun _ => 0) ≤ 4 * b ^ 2 := by
    have e : smc_JV F a t (smb_hX F a) (fun _ => 0) = F.GG a t (F.O3 a) (F.O3 a) := by
      have := smc_GG_JV (F := F) (t := t) a0 (F.O3 a) fun _ => 0
      simp only [zero_mul, mul_zero, sum_const_zero, abs_zero, add_zero] at this
      exact this
    rw [e, Y.β2]
    have h := Mass.N.smb_S_GG (t := t) Y.B Y.A.O
    nlinarith [mul_le_mul_of_nonneg_right r1 g0, mul_nonneg (sub_nonneg.2 K1) (by linarith : 0 ≤ 1 + F.S a 0)]
  have jv0 : ∀ c h : F.Site a → ℝ, 0 ≤ smc_JV F a t c h := fun c h => by
    unfold smc_JV
    exact add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (abs_nonneg _) (sm_G2_nn Y.B r0.le x y)) (abs_nonneg _))) (abs_nonneg _)
  have T2 : (T0 * b ^ n) ^ 2 = ((2 * n - 1)‼ : ℝ) * (4 * b ^ 2) ^ n := by
    rw [mul_pow, hT0, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2, mul_assoc]
  have bd : ∀ c h : F.Site a → ℝ, smc_JV F a t c h ≤ 4 * b ^ 2 → ∫ o, smc_jl F a c h o ^ (2 * n) ∂smc_jP F a t ≤ (T0 * b ^ n) ^ 2 := fun c h H => by
    rw [T2]; exact (smc_jm Y.B r0 a0 Y.hD c h n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (jv0 c h) H n) (by positivity))
  have es : (√Cz / smb_y a ^ 51) ^ 2 = Cz / smb_y a ^ 102 := by rw [div_pow, Real.sq_sqrt Cz0, ← pow_mul]
  have hZ : ∫ o, (smc_jl F a (F.kf a (smb_hX F a)) (smb_hX F a) o - smc_jl F a (smb_hX F a) (fun _ => 0) o) ^ 2 ∂smc_jP F a t ≤ (√Cz / smb_y a ^ 51) ^ 2 := by
    simp only [smc_jl_sub]
    have h := smc_jm (t := t) Y.B r0 a0 Y.hD (fun u => F.kf a (smb_hX F a) u - smb_hX F a u) (smb_hX F a) 1
    rw [es]
    simp only [mul_one, pow_one] at h
    norm_num at h
    exact h.trans (hz Y)
  have iZ : Integrable (fun o => (smc_jl F a (F.kf a (smb_hX F a)) (smb_hX F a) o - smc_jl F a (smb_hX F a) (fun _ => 0) o) ^ 2) (smc_jP F a t) := by
    simp only [smc_jl_sub]; exact smc_jint Y.B _ _ 2
  have h := smc_pcmp (smc_jc _ _) (smc_jc _ _) (fun n => smc_jint Y.B _ _ n) (fun n => smc_jint Y.B _ _ n) iZ (by positivity) (T := T0 * b ^ n) (by positivity) hZ (bd _ _ V1) (bd _ _ V2)
  rw [smc_EX_j Y.B Lw, smc_Mo_j Y.B r0, show 2 * (j + 1) = n + 1 by omega, show 2 * j + 2 = n + 1 by omega]
  refine h.trans (le_of_eq ?_)
  ring

end

section
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}
end
end RealTime.Heavy.N
