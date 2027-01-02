import RealTime.AdsMVd
/-!
# A bounded potential, a function of the distance from a plane: the equation of motion in continuum form, the coarse field and the spins
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.AdsM.V
open Rg RealTime.Mass
open RealTime.Mass.N (form_le cen_ar cen_ar2 kh kh_sum kh_TT Th_ev)
open MeasureTheory ProbabilityTheory Filter Topology Finset FlatTriviality
open scoped ENNReal NNReal Matrix
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {Pv : Prof} {a t : ℝ} {k k' : ℕ}
open scoped Nat

/-- A small linear form against another one. -/
lemma lin_small (A : smb_At F Pv a t k) {m β : F.Site a → ℝ} {C δ : ℝ} (δ0 : 0 < δ) (hβ : (GGkV F Pv a t) β β ≤ C) (hm : (GGkV F Pv a t) m m ≤ δ ^ 2) :
    ∫ χ, |(∑ x, β x * χ x) * ∑ x, m x * χ x| ∂(lawV F Pv a t) ≤ δ * (C + 1) := by
  have pX := smc_Po.lin β
  have pM := smc_Po.lin m
  have d1 : ((2 * 1 - 1).doubleFactorial : ℝ) = 1 := by norm_num
  have m1 := A.nm β 1
  have m2 := A.nm m 1
  rw [pow_one, d1, one_mul, mul_one] at m1 m2
  have j1 : 0 ≤ ∫ χ, (∑ x, β x * χ x) ^ 2 ∂(lawV F Pv a t) := integral_nonneg fun χ => sq_nonneg _
  have j2 : 0 ≤ ∫ χ, (∑ x, m x * χ x) ^ 2 ∂(lawV F Pv a t) := integral_nonneg fun χ => sq_nonneg _
  refine (integral_mono ((pX.mul pM).abs.intW A) ((((pX.pow 2).cmul δ).add ((pM.pow 2).cmul δ⁻¹)).intW A) fun χ => ?_).trans ?_
  · dsimp only
    set x := ∑ x, β x * χ x
    set y := ∑ x, m x * χ x
    have h : 0 ≤ (δ * |x| - |y|) ^ 2 := sq_nonneg _
    have e : δ * x ^ 2 + δ⁻¹ * y ^ 2 = (δ ^ 2 * |x| ^ 2 + |y| ^ 2) / δ := by rw [sq_abs, sq_abs]; field_simp
    rw [e, abs_mul, le_div_iff₀ δ0]
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg x) (abs_nonneg y)) δ0.le]
  · rw [integral_add (((pX.pow 2).cmul δ).intW A) (((pM.pow 2).cmul δ⁻¹).intW A), integral_const_mul, integral_const_mul]
    calc _ ≤ δ * C + δ⁻¹ * δ ^ 2 := by
          have := m1.trans hβ; have := m2.trans hm
          gcongr
      _ = _ := by field_simp

/-- The weight `Hg/a² - 2τ Ω² v g`. -/
noncomputable def vGV (F : sm_Fam) (Pv : Prof) (G : R5 → ℝ) (a t : ℝ) (y : F.Site a) : ℝ := smc_H (smc_gG F G a) y / a ^ 2 - 2 * F.tau a t * Wq F Pv a y * smc_gG F G a y

/-- The direction for `t ≤ 0`. -/
lemma dqV (B : sm_Base F) (D : sm_Dict F) {G h0 : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {κ : ℝ} (e : ∀ p : S4, h0 p = -sphLap G p + (2 - κ) * G p) (hh : Continuous h0)
    {R₀ : ℝ} (R0 : 0 ≤ R₀) (hR : ∀ y : Fin 4 → ℝ, R₀ ≤ bx_nr y → G (stereo y) = 0) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, DqV F Pv R₀ a C (2 * F.tau a t) (vGV F Pv G a t) (smc_gG F G a) := by
  obtain ⟨C, C1, h⟩ := smc_dq B D hG e hh
  refine ⟨C, C1, ?_⟩
  filter_upwards [h, sm_ev B] with a h ev t
  have R := h 0 ⟨le_rfl, by rw [mul_zero]; have := ev.2.2.2.2.1; positivity⟩
  have nn : 0 ≤ C * bx_LL a ^ (-(5 / 8) : ℝ) := by
    have := ev.2.1
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  refine ⟨R0, fun y hy => by show _ * (_ ^ 1 * G (stereo (bx_torY a y))) = 0; rw [hR _ hy]; simp, R.sg, R.bg, R.g1, R.g2, R.Hg, ?_, nn⟩
  have z : ∀ y, smc_H (smc_gG F G a) y / a ^ 2 - 2 * F.tau a t * Wq F Pv a y * smc_gG F G a y - vGV F Pv G a t y - 0 = 0 := fun y => by unfold vGV; ring
  simp only [z, abs_zero, sum_const_zero, mul_zero]
  exact nn

lemma tau3 {a t : ℝ} (r0 : 0 ≤ F.ra a) (z0 : 0 < F.zs a) (ht : RngV F Pv a t) : |2 * F.tau a t| ≤ Pv.Λ := by
  have h2 : 2 * F.tau a t = F.ra a * t / F.zs a := by unfold sm_Fam.tau; field_simp
  rw [h2, abs_le]
  have h := ht.2
  have := Pv.Λ1
  have h3 : F.ra a * t / F.zs a ≤ Pv.Λ := (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos r0 ht.1) z0.le).trans (by linarith)
  exact ⟨by rw [le_div_iff₀ z0]; linarith, h3⟩

set_option maxHeartbeats 1000000 in
/-- **The equation of motion in continuum form**, uniformly in `-3/2 ≤ τ ≤ 0`. -/
theorem smc_mas1 (B : sm_Base F) (D : sm_Dict F) (BN : BaseV F Pv) {K K' : ℝ} (K0 : 0 < K) (HD : Rg.sm_D F K) (Hd : Rg.sm_dec F K) (h53 : sm_53 F K) (hS : ∀ᶠ a in 𝓝[>] 0, F.S a 0 ≤ K')
    {G h0 : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (e : ∀ p : S4, h0 p = -sphLap G p + (2 - 0) * G p) (hh : Continuous h0)
    {R₀ : ℝ} (hR0 : 0 ≤ R₀) (hRG : ∀ y : Fin 4 → ℝ, R₀ ≤ bx_nr y → G (stereo y) = 0) {vG : R5 → ℝ} (hvG : ∀ y : Fin 4 → ℝ, conf y ^ 2 * vG (stereo y) = Pv.q (y 3) * G (stereo y))
    {Cf : ℝ} (Cf0 : 0 ≤ Cf) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, RngV F Pv a t →
    ∀ f : F.Site a → ℝ, (∀ y, |f y| ≤ Cf * F.O3 a y) →
      |∫ χ, F.lin a f χ * F.lin a (smc_w3 F h0 a) χ ∂(lawV F Pv a t) - (F.I a fun y => f y * (F.Om a y * G (stereo (bx_torY a y))))
        - (2 * F.tau a t) * ∫ χ, F.lin a f χ * F.lin a (smc_w3 F vG a) χ ∂(lawV F Pv a t)| ≤ ε := by
  obtain ⟨Cκ, Cκ1, hdq⟩ := dqV (Pv := Pv) B D hG e hh hR0 hRG
  obtain ⟨⟨Cv, Cv0, hv⟩, hR⟩ := smc_Rem B D K0 h53 hG e hh
  obtain ⟨Cg, Cg0, hg0⟩ := smc_w3b (F := F) hG.continuous
  obtain ⟨k, hA0⟩ := Rg.smb_at_ev B D
  have hA := smb_at_ev B D BN hA0
  obtain ⟨Cm, hCm⟩ : ∃ z : ℝ, z = Cf ^ 2 * smc_Xc k * (1 + |K'|) := ⟨_, rfl⟩
  have Cm0 : 0 ≤ Cm := by rw [hCm]; have := smc_Xc0 k; positivity
  have δ0 : 0 < ε / (4 * (Cm + 1)) := by positivity
  have Λ1 := Pv.Λ1
  have Λ0 : 0 < Pv.Λ := by linarith
  have kR0 := kR1 R₀
  have hη : 0 < (ε / (4 * (Cm + 1))) ^ 2 / (1 + (Pv.Λ * kR R₀ * Cg) ^ 2) := by positivity
  have big : ∀ᶠ a : ℝ in 𝓝[>] 0, |K'| ≤ K * √(bx_LL a) :=
    ((Real.tendsto_sqrt_atTop.comp sm_LL).const_mul_atTop K0).eventually_ge_atTop _
  filter_upwards [hdq, hv, hR ((ε / (4 * (Cm + 1))) ^ 2) (by positivity), hA0, hA, smc_cen1 B D BN K0 HD Hd hS hR0 Cκ1 Cf0 (by positivity : 0 ≤ Cv + Pv.Λ * kR R₀ * Cκ) (show 0 < ε / 4 by positivity), smc_Ig B hG.continuous Cf0 (show 0 < ε / 4 by positivity),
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
  have τ3 := tau3 r0 z0 ht
  have h8 : 4 * k * (a * smb_s F a) ≤ 1 := l1k.2.1.trans (by
    have h1 := l1k.2.2.1
    have : (1 : ℝ) ≤ k := by exact_mod_cast A.K.k1
    exact cen_ar2 this l1k.1.le h1)
  have Vf : (GGkV F Pv a t) (fun z => a ^ 3 * f z) (fun z => a ^ 3 * f z) ≤ Cm := by
    refine ((GGk_le (Pv := Pv) B r0 ht.1 _ _).trans (smc_GG3 B A0 h8 Cf0 hf)).trans ?_
    rw [hCm]
    have := smc_Xc0 k
    gcongr
    exact hS.trans (le_abs_self _)
  have R := hdq t
  have vt : ∀ y, |vGV F Pv G a t y| ≤ (Cv + Pv.Λ * kR R₀ * Cκ) * bx_LL a ^ 2 * F.O3 a y := fun y => by
    have o := smb_Om_pos (F := F) y
    have e1 : vGV F Pv G a t y = smc_vG F G a 0 y - 2 * F.tau a t * (Wq F Pv a y * smc_gG F G a y) := by
      unfold vGV smc_vG sm_Fam.tau; simp; ring
    have h1 : |2 * F.tau a t * (Wq F Pv a y * smc_gG F G a y)| ≤ Pv.Λ * kR R₀ * Cκ * bx_LL a ^ 2 * F.O3 a y := by
      rw [abs_mul (2 * F.tau a t), abs_mul (Wq F Pv a y), abs_of_nonneg (Wq_nn Pv y)]
      have h0 : Wq F Pv a y * |smc_gG F G a y| ≤ kR R₀ * F.Om a y ^ 2 * (Cκ * F.Om a y) := by
        by_cases q : F.nr a y ≤ R₀ + 1
        · exact mul_le_mul (Wq_le Pv q) (R.bg y) (abs_nonneg _) (by positivity)
        · rw [R.sR y (by linarith [not_le.1 q])]; simp; positivity
      calc _ ≤ Pv.Λ * (kR R₀ * F.Om a y ^ 2 * (Cκ * F.Om a y)) := mul_le_mul τ3 h0 (mul_nonneg (Wq_nn Pv y) (abs_nonneg _)) Λ0.le
        _ = Pv.Λ * kR R₀ * Cκ * 1 * F.O3 a y := by unfold sm_Fam.O3; ring
        _ ≤ _ := by have := (smb_O3_pos (F := F) y).le; gcongr; exact one_le_pow₀ L1
    rw [e1]
    refine (abs_sub _ _).trans ((add_le_add (hv 0 p0.1 y) h1).trans (le_of_eq (by ring)))
  have c1 := hcen t ht f _ _ hf vt R
  have c3 := hIg f hf
  -- the two remainders
  set T : F.Site a → ℝ := fun y => 2 * F.tau a t * (Wq F Pv a y * (smc_gG F G a y - F.Om a y * G (stereo (bx_torY a y)))) with hTd
  have bT : ∀ y, |T y| ≤ Pv.Λ * kR R₀ * Cg * if 4 * sm_A a ≤ F.nr a y then F.O3 a y else 0 := fun y => by
    have o := smb_Om_pos (F := F) y
    have g := smc_gd (F := F) (fun a y => (hg0 a y).2) (by linarith [l1k.2.2.2.2.1] : 0 < sm_A a) y
    rw [hTd]; dsimp only
    rw [abs_mul (2 * F.tau a t), abs_mul (Wq F Pv a y), abs_of_nonneg (Wq_nn Pv y)]
    have i0 : 0 ≤ if 4 * sm_A a ≤ F.nr a y then F.Om a y else 0 := by split_ifs <;> positivity
    have h0 : Wq F Pv a y * |smc_gG F G a y - F.Om a y * G (stereo (bx_torY a y))| ≤ kR R₀ * F.Om a y ^ 2 * (Cg * if 4 * sm_A a ≤ F.nr a y then F.Om a y else 0) := by
      by_cases q : F.nr a y ≤ R₀ + 1
      · exact mul_le_mul (Wq_le Pv q) g (abs_nonneg _) (by positivity)
      · have z : G (stereo (bx_torY a y)) = 0 := hRG _ (by have : F.nr a y = bx_nr (bx_torY a y) := rfl
                                                           linarith [not_le.1 q])
        rw [R.sR y (by linarith [not_le.1 q]), z]; simp only [mul_zero, sub_zero, abs_zero]; positivity
    calc _ ≤ Pv.Λ * (kR R₀ * F.Om a y ^ 2 * (Cg * if 4 * sm_A a ≤ F.nr a y then F.Om a y else 0)) := mul_le_mul τ3 h0 (mul_nonneg (Wq_nn Pv y) (abs_nonneg _)) Λ0.le
      _ = _ := by unfold sm_Fam.O3; split_ifs <;> ring
  have g1 : (GGkV F Pv a t) (fun y => a ^ 3 * T y) (fun y => a ^ 3 * T y) ≤ (ε / (4 * (Cm + 1))) ^ 2 := by
    refine ((GGk_le (Pv := Pv) B r0 ht.1 _ _).trans (hT 0 p0 (Pv.Λ * kR R₀ * Cg) (by positivity) T bT)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have g2 := (GGk_le (Pv := Pv) B r0 ht.1 _ _).trans (hR 0 p0)
  have s1 := lin_small A δ0 Vf g1
  have s2 := lin_small A δ0 Vf g2
  have eδ : ε / (4 * (Cm + 1)) * (Cm + 1) = ε / 4 := by field_simp
  rw [eδ] at s1 s2
  simp only [← smc_linE] at s1 s2
  have pf : smc_Po (F.lin a f) := by have := smc_Po.lin fun z : F.Site a => a ^ 3 * f z; simpa only [← smc_linE] using this
  have pl : ∀ g : F.Site a → ℝ, smc_Po (F.lin a g) := fun g => by have := smc_Po.lin fun z : F.Site a => a ^ 3 * g z; simpa only [← smc_linE] using this
  have e1 : ∀ χ : F.Fld a, F.lin a f χ * F.lin a (smc_w3 F h0 a) χ = F.lin a f χ * F.lin a (vGV F Pv G a t) χ + (2 * F.tau a t) * (F.lin a f χ * F.lin a (smc_w3 F vG a) χ) + (F.lin a f χ * F.lin a (smc_RR F G h0 0 a 0) χ + F.lin a f χ * F.lin a T χ) := fun χ => by
    have : F.lin a (smc_w3 F h0 a) χ = F.lin a (vGV F Pv G a t) χ + (2 * F.tau a t) * F.lin a (smc_w3 F vG a) χ + (F.lin a (smc_RR F G h0 0 a 0) χ + F.lin a T χ) := by
      unfold sm_Fam.lin
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      have t0 : F.tau a 0 = 0 := by unfold sm_Fam.tau; simp
      have hv : F.Om a y ^ 2 * vG (stereo (bx_torY a y)) = Wq F Pv a y * G (stereo (bx_torY a y)) := hvG _
      rw [hTd]; unfold smc_RR vGV smc_vG smc_w3 sm_Fam.O3; simp only [t0]
      linear_combination (-(2 * F.tau a t) * a ^ 3 * F.Om a y * χ y) * hv
    rw [this]; ring
  have i1 := (pf.mul (pl (vGV F Pv G a t))).intW A
  have i2 := ((pf.mul (pl (smc_w3 F vG a))).cmul (2 * F.tau a t)).intW A
  have i3 := (pf.mul (pl (smc_RR F G h0 0 a 0))).intW A
  have i4 := (pf.mul (pl T)).intW A
  have i12 : Integrable (fun χ => F.lin a f χ * F.lin a (vGV F Pv G a t) χ + (2 * F.tau a t) * (F.lin a f χ * F.lin a (smc_w3 F vG a) χ)) ((lawV F Pv a t)) := i1.add i2
  have i34 : Integrable (fun χ => F.lin a f χ * F.lin a (smc_RR F G h0 0 a 0) χ + F.lin a f χ * F.lin a T χ) ((lawV F Pv a t)) := i3.add i4
  simp only [e1]
  rw [integral_add i12 i34, integral_add i1 i2, integral_add i3 i4, integral_const_mul]
  have d1 := abs_integral_le_integral_abs.trans s1
  have d2 := abs_integral_le_integral_abs.trans s2
  rw [abs_le] at c1 c3 d1 d2 ⊢
  constructor <;> linarith [c1.1, c1.2, d1.1, d1.2, d2.1, d2.2, c3.1, c3.2]

/-- Its variance bound. -/
noncomputable def smc_JV (F : sm_Fam) (Pv : Prof) (a t : ℝ) (c h : F.Site a → ℝ) : ℝ := a ^ 2 * (∑ u, ∑ v, |c u| * (G2V F Pv a t) u v * |c v|) + |∑ x, ∑ y, h x * F.DD a x y * h y|

/-- The joint law. -/
noncomputable def smc_jP (F : sm_Fam) (Pv : Prof) (a t : ℝ) : Measure (F.Fld a × EuclideanSpace ℝ (F.Site a)) := ((muV F Pv a t)).prod (st_P (F.DD a))

lemma smc_jP_prob (B : sm_Base F) : IsProbabilityMeasure (smc_jP F Pv a t) := by
  have := (sm_mu_new (Pv := Pv) B a t).prob
  have := (nw_wick_gauss (F.DD a)).prob
  unfold smc_jP
  change IsProbabilityMeasure (((muV F Pv a t)).prod (multivariateGaussian 0 (F.DD a)))
  infer_instance

lemma smc_jint (B : sm_Base F) (c h : F.Site a → ℝ) (n : ℕ) : Integrable (fun o => smc_jl F a c h o ^ n) (smc_jP F Pv a t) := by
  have := (sm_mu_new (Pv := Pv) B a t).prob
  have := (nw_wick_gauss (F.DD a)).prob
  have h1 := (sm_mu_new (Pv := Pv) B a t).int.lin (s := fun _ : Unit => univ) (w := fun _ u => (√(F.ra a))⁻¹ * c u)
  have h2 := (nw_wick_gauss (F.DD a)).int.lin (s := fun _ : Unit => univ) (w := fun _ => h)
  exact smc_ji (f := fun f : F.Fld a => ∑ u, (√(F.ra a))⁻¹ * c u * f u) (g := fun ξ : EuclideanSpace ℝ (F.Site a) => ∑ x, h x * ξ x) (fun n => by simpa [nw_Y] using h1 n fun _ => ()) (fun n => by simpa [nw_Y] using h2 n fun _ => ()) n

lemma smc_jm (B : sm_Base F) (r0 : 0 < F.ra a) (a0 : 0 < a) (hD : (F.DD a).PosSemidef) (c h : F.Site a → ℝ) (p : ℕ) : ∫ o, smc_jl F a c h o ^ (2 * p) ∂smc_jP F Pv a t ≤ ((2 * p - 1)‼ : ℝ) * smc_JV F Pv a t c h ^ p := by
  have hW := (nw_wick_gauss (F.DD a)).lin (s := fun _ : ℕ => univ) (w := fun _ => h)
  have key := nw_local_mom (sm_mu_new (Pv := Pv) B a t) hW univ (fun u => (√(F.ra a))⁻¹ * c u) (M := smc_JV F Pv a t c h) ?_ (2 * p)
  · rw [ite_eq_left (even_two_mul p), Nat.mul_div_cancel_left p two_pos] at key
    exact (le_abs_self _).trans key
  · refine le_of_eq ?_
    change _ + |∫ ω, nw_Y (fun (v : F.Site a) (x : EuclideanSpace ℝ (F.Site a)) => x v) (fun _ : ℕ => univ) (fun _ => h) 0 ω * nw_Y (fun (v : F.Site a) (x : EuclideanSpace ℝ (F.Site a)) => x v) (fun _ : ℕ => univ) (fun _ => h) 0 ω ∂multivariateGaussian 0 (F.DD a)| = _
    rw [nw_two_lin (nw_wick_gauss (F.DD a)).int]
    simp only [nw_cov_gauss hD]
    unfold smc_JV G2V
    congr 1
    · rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 r0))]
      have : (√(F.ra a))⁻¹ * (√(F.ra a))⁻¹ = (F.ra a)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt r0.le]
      calc _ = ((√(F.ra a))⁻¹ * (√(F.ra a))⁻¹) * (|c u| * |c v| * ∫ ω, ω u * ω v ∂(muV F Pv a t)) := by ring
        _ = _ := by rw [this]; field_simp
    · congr 1
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

/-- The law of the coarse field. -/
def smb_Law (F : sm_Fam) (Pv : Prof) (a t : ℝ) : Prop := (lawV F Pv a t) = (((muV F Pv a t)).prod (st_P (F.DD a))).map fun o => (F.kk a).mulVec ((√(F.ra a))⁻¹ • o.1) + WithLp.ofLp o.2

lemma smc_xj (Lw : smb_Law F Pv a t) (g : F.Site a → ℝ) (n : ℕ) : ∫ χ, F.lin a g χ ^ n ∂(lawV F Pv a t) = ∫ o, smc_jl F a (F.kf a (fun x => a ^ 3 * g x)) (fun x => a ^ 3 * g x) o ^ n ∂smc_jP F Pv a t := by
  have mg : Measurable fun o : F.Fld a × EuclideanSpace ℝ (F.Site a) => (F.kk a).mulVec ((√(F.ra a))⁻¹ • o.1) + WithLp.ofLp o.2 := by unfold Matrix.mulVec dotProduct; fun_prop
  have co : Continuous fun χ : F.Fld a => F.lin a g χ ^ n := ((smc_PoL g).pow n).1
  rw [Lw, integral_map mg.aemeasurable co.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun o => ?_)
  dsimp only
  congr 1
  rw [smc_linE]
  unfold smc_jl sm_Fam.kf
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by ring

lemma smc_yj (B : sm_Base F) (g : F.Site a → ℝ) (n : ℕ) : ∫ ω, smc_ys F a g ω ^ n ∂(muV F Pv a t) = ∫ o, smc_jl F a (fun x => a ^ 3 * g x) (fun _ => 0) o ^ n ∂smc_jP F Pv a t := by
  have p1 := (sm_mu_new (Pv := Pv) B a t).prob
  have p2 : IsProbabilityMeasure (st_P (F.DD a)) := (nw_wick_gauss (F.DD a)).prob
  have e : ∀ o : F.Fld a × EuclideanSpace ℝ (F.Site a), smc_jl F a (fun x => a ^ 3 * g x) (fun _ => 0) o ^ n = smc_ys F a g o.1 ^ n * (1 : ℝ) := fun o => by
    rw [mul_one]; congr 1
    unfold smc_jl smc_ys; simp only [zero_mul, sum_const_zero, add_zero]
    rw [smc_linE, mul_sum]; exact sum_congr rfl fun x _ => by ring
  simp only [e]
  unfold smc_jP
  have h := integral_prod_mul (μ := (muV F Pv a t)) (ν := st_P (F.DD a)) (fun f : F.Fld a => smc_ys F a g f ^ n) (fun _ => (1 : ℝ))
  rw [h, integral_const, probReal_univ, one_smul, mul_one]

/-- `1 + ⟨X^{2i+2}⟩`. -/
noncomputable def smc_E (F : sm_Fam) (Pv : Prof) (a t : ℝ) (i : ℕ) (β : F.Site a → ℝ) : ℝ := 1 + ∫ χ, (∑ x, β x * χ x) ^ (2 * (i + 1)) ∂(lawV F Pv a t)

lemma JV_le (B : sm_Base F) (r0 : 0 ≤ F.ra a) (t0 : t ≤ 0) (c h : F.Site a → ℝ) : smc_JV F Pv a t c h ≤ Rg.smc_JV F a 0 c h := by
  unfold smc_JV Rg.smc_JV
  exact add_le_add (mul_le_mul_of_nonneg_left (form_le (G2_le (Pv := Pv) B r0 t0) (fun _ => abs_nonneg _) fun _ => abs_nonneg _) (by positivity)) le_rfl

/-- **The coarse field and the spins**, `t ≤ 0`. -/
theorem smc_t1 (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (BN : BaseV F Pv) (HD : Rg.sm_D F K) (Hd : Rg.sm_dec F K) (i : ℕ) {c : ℝ} (c0 : 0 ≤ c) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, PathV F Pv K a t → ∀ g, smc_slo F a c g → ∀ n ≤ 2 * i + 2,
    |∫ χ, F.lin a g χ ^ n ∂(lawV F Pv a t) - ∫ ω, smc_ys F a g ω ^ n ∂(muV F Pv a t)| ≤ ε * smc_E F Pv a t i fun z => a ^ 3 * g z := by
  obtain ⟨K0, k, _, hY⟩ := Rg.smc_Yy_ev B D HD Hd
  obtain ⟨Cz, Cz0, hz⟩ := smc_ZVf F K0 k
  set dd := ((2 * (i + 1) - 1)‼ : ℝ) with hdd
  have dd0 : 0 ≤ dd := by positivity
  have cn0 : 0 < smc_cn i := by unfold smc_cn; positivity
  obtain ⟨v, hv⟩ : ∃ v, v = min 1 (ε / (smc_cn i * (1 + dd))) := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; positivity
  have v1 : v ≤ 1 := by rw [hv]; exact min_le_left _ _
  have v2 : v * (smc_cn i * (1 + dd)) ≤ ε := by rw [← le_div_iff₀ (by positivity), hv]; exact min_le_right _ _
  filter_upwards [hY 1 le_rfl, sm_lawN B BN, sm_ev B, smc_Yv F B (c ^ 2 * Cz) (show 0 < v ^ 2 by positivity)] with a hY hl ev hy t ht g hg n hn
  have Y := hY 0 (path0 ev.2.2.2.2.1.le ht)
  have Lw : smb_Law F Pv a t := (hl t ht.1).2
  have r0 : 0 < F.ra a := by linarith [Y.A.O.r1]
  have := smc_jP_prob (F := F) (Pv := Pv) (a := a) (t := t) B
  rw [smc_yj B, smc_xj Lw]
  have eE : smc_E F Pv a t i (fun z => a ^ 3 * g z) = 1 + ∫ o, smc_jl F a (F.kf a (fun x => a ^ 3 * g x)) (fun x => a ^ 3 * g x) o ^ (2 * (i + 1)) ∂smc_jP F Pv a t := by
    rw [← smc_xj Lw]; unfold smc_E; simp only [← smc_linE]
  rw [eE]
  set x := smc_jl F a (F.kf a (fun x => a ^ 3 * g x)) (fun x => a ^ 3 * g x) with hx
  set y := smc_jl F a (fun x => a ^ 3 * g x) (fun _ => 0) with hyd
  set d := smc_jl F a (fun u => F.kf a (fun x => a ^ 3 * g x) u - a ^ 3 * g u) (fun x => a ^ 3 * g x) with hd
  have eq : ∀ o, y o = x o - v * (d o / v) := fun o => by
    rw [mul_div_cancel₀ _ v0.ne', hd, ← smc_jl_sub]; ring
  have dm : ∫ o, (d o / v) ^ (2 * (i + 1)) ∂smc_jP F Pv a t ≤ dd := by
    simp only [div_pow]
    rw [integral_div, div_le_iff₀ (by positivity)]
    have jv0 : 0 ≤ smc_JV F Pv a t (fun u => F.kf a (fun x => a ^ 3 * g x) u - a ^ 3 * g u) (fun x => a ^ 3 * g x) := by
      unfold smc_JV
      exact add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (abs_nonneg _) (sm_G2_nn (Pv := Pv) B r0.le x y)) (abs_nonneg _))) (abs_nonneg _)
    refine (smc_jm (Pv := Pv) B r0 Y.a0 Y.hD _ _ (i + 1)).trans ?_
    rw [pow_mul v]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ jv0 ((((JV_le (Pv := Pv) B r0.le ht.1.1 _ _).trans (hz Y c c0 g hg)).trans (le_of_eq (mul_div_assoc _ _ _).symm)).trans hy) _) dd0
  have ix : ∀ n : ℕ, Integrable (fun o => x o ^ n) (smc_jP F Pv a t) := fun n => smc_jint (Pv := Pv) B _ _ n
  have iy : ∀ n : ℕ, Integrable (fun o => y o ^ n) (smc_jP F Pv a t) := fun n => smc_jint (Pv := Pv) B _ _ n
  have id : Integrable (fun o => (d o / v) ^ (2 * (i + 1))) (smc_jP F Pv a t) := by simp only [div_pow]; exact (smc_jint (Pv := Pv) B _ _ _).div_const _
  have i1 : Integrable (fun o => 1 + (d o / v) ^ (2 * (i + 1))) (smc_jP F Pv a t) := (integrable_const _).add id
  have i2 : Integrable (fun o => 1 + (d o / v) ^ (2 * (i + 1)) + x o ^ (2 * (i + 1))) (smc_jP F Pv a t) := i1.add (ix _)
  have X0 : 0 ≤ ∫ o, x o ^ (2 * (i + 1)) ∂smc_jP F Pv a t := integral_nonneg fun o => Even.pow_nonneg ⟨i + 1, two_mul _⟩ _
  rw [← integral_sub (ix n) (iy n)]
  refine abs_integral_le_integral_abs.trans ((integral_mono ((ix n).sub (iy n)).abs (i2.const_mul (v * smc_cn i)) fun o => ?_).trans ?_)
  · change |x o ^ n - y o ^ n| ≤ _
    rw [eq o]; exact smc_xy v0.le v1 i n hn
  · rw [integral_const_mul, integral_add i1 (ix _), integral_add (integrable_const _) id]
    simp only [integral_const, probReal_univ, one_smul]
    calc _ ≤ v * smc_cn i * ((1 + dd) * (1 + ∫ o, x o ^ (2 * (i + 1)) ∂smc_jP F Pv a t)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity); exact smc_al1 dm X0 dd0
      _ = v * (smc_cn i * (1 + dd)) * (1 + ∫ o, x o ^ (2 * (i + 1)) ∂smc_jP F Pv a t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right v2 (by linarith)
end RealTime.AdsM.V
