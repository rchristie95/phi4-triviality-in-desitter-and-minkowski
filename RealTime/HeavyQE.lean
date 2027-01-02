import RealTime.MassQE
import RealTime.HeavyQD
/-!
# The full field for `t ≤ 0`, part 5: the equation of motion in continuum form
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace RealTime.Heavy.N
open RealTime.Mass.N RealTime.Heavy
open Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

lemma tau3 {a t : ℝ} (r0 : 0 ≤ F.ra a) (z0 : 0 < F.zs a) (Ct0 : 0 ≤ F.Ct) (ht : RngH F a t) : |2 * F.tau a t| ≤ F.Ct := by
  have h2 : 2 * F.tau a t = F.ra a * t / F.zs a := by unfold sm_Fam.tau; field_simp
  rw [h2, abs_le]
  have h := ht.2
  have h3 : F.ra a * t / F.zs a ≤ F.Ct := (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos r0 ht.1) z0.le).trans Ct0
  exact ⟨by rw [le_div_iff₀ z0]; nlinarith [mul_nonneg Ct0 z0.le], h3⟩

set_option maxHeartbeats 1000000 in
/-- **The equation of motion in continuum form**, uniformly in `-C_t/4 ≤ τ ≤ 0`. -/
theorem smc_mas1 (B : sm_Base F) (D : sm_Dict F) (BN : sm_BaseH F) {K K' : ℝ} (K0 : 0 < K) (HD : Rg.sm_D F K) (Hd : Rg.sm_dec F K) (h53 : sm_53 F K) (hS : ∀ᶠ a in 𝓝[>] 0, F.S a 0 ≤ K')
    {G h0 : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {κ : ℝ} (e : ∀ p : S4, h0 p = -sphLap G p + (2 - κ) * G p) (hh : Continuous h0)
    {Cf : ℝ} (Cf0 : 0 ≤ Cf) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, RngH F a t →
    ∀ f : F.Site a → ℝ, (∀ y, |f y| ≤ Cf * F.O3 a y) →
      |∫ χ, F.lin a f χ * F.lin a (smc_w3 F h0 a) χ ∂F.law a t - (F.I a fun y => f y * (F.Om a y * G (stereo (bx_torY a y))))
        - (2 * F.tau a t - κ) * ∫ χ, F.lin a f χ * F.lin a (smc_w3 F G a) χ ∂F.law a t| ≤ ε := by
  have Ct0 := B.Ct.le
  obtain ⟨Cκ, Cκ1, hdq⟩ := dqN B D hG e hh
  obtain ⟨⟨Cv, Cv0, hv⟩, hR⟩ := smc_Rem B D K0 h53 hG e hh
  obtain ⟨Cg, Cg0, hg0⟩ := smc_w3b (F := F) hG.continuous
  obtain ⟨k, hA0⟩ := Rg.smb_at_ev B D
  have hA := smb_at_ev B D BN hA0
  obtain ⟨Cm, hCm⟩ : ∃ z : ℝ, z = Cf ^ 2 * smc_Xc k * (1 + |K'|) := ⟨_, rfl⟩
  have Cm0 : 0 ≤ Cm := by rw [hCm]; have := smc_Xc0 k; positivity
  have δ0 : 0 < ε / (4 * (Cm + 1)) := by positivity
  have hη : 0 < (ε / (4 * (Cm + 1))) ^ 2 / (1 + (F.Ct * Cg) ^ 2) := by positivity
  have big : ∀ᶠ a : ℝ in 𝓝[>] 0, |K'| ≤ K * √(bx_LL a) :=
    ((Real.tendsto_sqrt_atTop.comp sm_LL).const_mul_atTop K0).eventually_ge_atTop _
  filter_upwards [hdq, hv, hR ((ε / (4 * (Cm + 1))) ^ 2) (by positivity), hA0, hA, smc_cen1 B D BN K0 HD Hd hS Cκ1 Cf0 (by positivity : 0 ≤ Cv + F.Ct * Cκ) (show 0 < ε / 4 by positivity), smc_Ig B hG.continuous Cf0 (show 0 < ε / 4 by positivity),
      smc_tailG B D K0 hη, smc_len_ev B (4 * k), smb_sz B, sm_ev B, hS, big]
    with a hdq hv hR hA0 hA hcen hIg hT l1k Z ev hS big t ht f hf
  have A := hA t ht
  have pr := A.pr
  have a0 := Z.a0
  have L1 : 1 ≤ bx_LL a := by linarith [Z.l1]
  have r0 : 0 ≤ F.ra a := by linarith [ev.2.2.1]
  have z0 := ev.2.2.2.2.1
  have p0 : F.Path K a 0 := path0 z0.le ⟨ht, (hS.trans (le_abs_self _)).trans big⟩
  have A0 := hA0 0 p0.1
  have τ3 := tau3 r0 z0 Ct0 ht
  have h8 : 4 * k * (a * smb_s F a) ≤ 1 := l1k.2.1.trans (by
    have h1 := l1k.2.2.1
    have : (1 : ℝ) ≤ k := by exact_mod_cast A.K.k1
    exact cen_ar2 this l1k.1.le h1)
  have Vf : F.GGk a t (fun z => a ^ 3 * f z) (fun z => a ^ 3 * f z) ≤ Cm := by
    refine ((GGk_le B r0 ht.1 _ _).trans (smc_GG3 B A0 h8 Cf0 hf)).trans ?_
    rw [hCm]
    have := smc_Xc0 k
    gcongr
    exact hS.trans (le_abs_self _)
  have R := hdq t
  have vt : ∀ y, |smc_vG F G a t y| ≤ (Cv + F.Ct * Cκ) * bx_LL a ^ 2 * F.O3 a y := fun y => by
    have o := smb_Om_pos (F := F) y
    have e1 : smc_vG F G a t y = smc_vG F G a 0 y - 2 * F.tau a t * (F.Om a y ^ 2 * smc_gG F G a y) := by
      unfold smc_vG sm_Fam.tau; simp; ring
    have h1 : |2 * F.tau a t * (F.Om a y ^ 2 * smc_gG F G a y)| ≤ F.Ct * Cκ * bx_LL a ^ 2 * F.O3 a y := by
      rw [abs_mul (2 * F.tau a t), abs_mul (F.Om a y ^ 2), abs_of_pos (by positivity : 0 < F.Om a y ^ 2)]
      calc _ ≤ F.Ct * (F.Om a y ^ 2 * (Cκ * F.Om a y)) := by gcongr; exact R.bg y
        _ = F.Ct * Cκ * 1 * F.O3 a y := by unfold sm_Fam.O3; ring
        _ ≤ _ := by have := (smb_O3_pos (F := F) y).le; gcongr; exact one_le_pow₀ L1
    rw [e1]
    refine (abs_sub _ _).trans ((add_le_add (hv 0 p0.1 y) h1).trans (le_of_eq (by ring)))
  have c1 := hcen t ht f _ _ hf vt R
  have c3 := hIg f hf
  -- the two remainders
  set T : F.Site a → ℝ := fun y => 2 * F.tau a t * (F.Om a y ^ 2 * (smc_gG F G a y - F.Om a y * G (stereo (bx_torY a y)))) with hTd
  have bT : ∀ y, |T y| ≤ F.Ct * Cg * if 4 * sm_A a ≤ F.nr a y then F.O3 a y else 0 := fun y => by
    have o := smb_Om_pos (F := F) y
    have g := smc_gd (F := F) (fun a y => (hg0 a y).2) (by linarith [l1k.2.2.2.2.1] : 0 < sm_A a) y
    rw [hTd]; dsimp only
    rw [abs_mul (2 * F.tau a t), abs_mul (F.Om a y ^ 2), abs_of_pos (by positivity : 0 < F.Om a y ^ 2)]
    calc _ ≤ F.Ct * (F.Om a y ^ 2 * (Cg * if 4 * sm_A a ≤ F.nr a y then F.Om a y else 0)) := by gcongr
      _ = _ := by unfold sm_Fam.O3; split_ifs <;> ring
  have g1 : F.GGk a t (fun y => a ^ 3 * T y) (fun y => a ^ 3 * T y) ≤ (ε / (4 * (Cm + 1))) ^ 2 := by
    refine ((GGk_le B r0 ht.1 _ _).trans (hT 0 p0 (F.Ct * Cg) (by positivity) T bT)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have g2 := (GGk_le B r0 ht.1 _ _).trans (hR 0 p0)
  have s1 := lin_small A δ0 Vf g1
  have s2 := lin_small A δ0 Vf g2
  have eδ : ε / (4 * (Cm + 1)) * (Cm + 1) = ε / 4 := by field_simp
  rw [eδ] at s1 s2
  simp only [← smc_linE] at s1 s2
  have pf : smc_Po (F.lin a f) := by have := smc_Po.lin fun z : F.Site a => a ^ 3 * f z; simpa only [← smc_linE] using this
  have pl : ∀ g : F.Site a → ℝ, smc_Po (F.lin a g) := fun g => by have := smc_Po.lin fun z : F.Site a => a ^ 3 * g z; simpa only [← smc_linE] using this
  have e1 : ∀ χ : F.Fld a, F.lin a f χ * F.lin a (smc_w3 F h0 a) χ = F.lin a f χ * F.lin a (smc_vG F G a t) χ + (2 * F.tau a t - κ) * (F.lin a f χ * F.lin a (smc_w3 F G a) χ) + (F.lin a f χ * F.lin a (smc_RR F G h0 κ a 0) χ + F.lin a f χ * F.lin a T χ) := fun χ => by
    have : F.lin a (smc_w3 F h0 a) χ = F.lin a (smc_vG F G a t) χ + (2 * F.tau a t - κ) * F.lin a (smc_w3 F G a) χ + (F.lin a (smc_RR F G h0 κ a 0) χ + F.lin a T χ) := by
      unfold sm_Fam.lin
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      have t0 : F.tau a 0 = 0 := by unfold sm_Fam.tau; simp
      rw [hTd]; unfold smc_RR smc_vG smc_w3 sm_Fam.O3; simp only [t0]; ring
    rw [this]; ring
  have i1 := (pf.mul (pl (smc_vG F G a t))).intN A
  have i2 := ((pf.mul (pl (smc_w3 F G a))).cmul (2 * F.tau a t - κ)).intN A
  have i3 := (pf.mul (pl (smc_RR F G h0 κ a 0))).intN A
  have i4 := (pf.mul (pl T)).intN A
  have i12 : Integrable (fun χ => F.lin a f χ * F.lin a (smc_vG F G a t) χ + (2 * F.tau a t - κ) * (F.lin a f χ * F.lin a (smc_w3 F G a) χ)) (F.law a t) := i1.add i2
  have i34 : Integrable (fun χ => F.lin a f χ * F.lin a (smc_RR F G h0 κ a 0) χ + F.lin a f χ * F.lin a T χ) (F.law a t) := i3.add i4
  simp only [e1]
  rw [integral_add i12 i34, integral_add i1 i2, integral_add i3 i4, integral_const_mul]
  have d1 := abs_integral_le_integral_abs.trans s1
  have d2 := abs_integral_le_integral_abs.trans s2
  rw [abs_le] at c1 c3 d1 d2 ⊢
  constructor <;> linarith [c1.1, c1.2, d1.1, d1.2, d2.1, d2.2, c3.1, c3.2]
end RealTime.Heavy.N
