import RealTime.SoftVe
/-!
# A potential with a profile: the limit two-point function on the torus
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.Soft.V
open Rg RealTime.Mass
open RealTime.Mass.N (form_le cen_ar cen_ar2 kh kh_sum kh_TT Th_ev)
open MeasureTheory ProbabilityTheory Filter Topology Finset FlatTriviality
open scoped ENNReal NNReal Matrix
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {Pv : Prof} {a t : ℝ} {k k' : ℕ}
open scoped Nat

/-- The forms of the spins are square integrable. -/
lemma muV_int (B : sm_Base F) (w : F.Site a → ℝ) (n : ℕ) : Integrable (fun ω => F.lin a w ω ^ n) (muV F Pv a t) := by
  have h1 := (sm_mu_new (Pv := Pv) B a t).int.lin (s := fun _ : Fin n => univ) (w := fun _ u => a ^ 3 * w u)
  have := h1 n id
  refine this.congr (Eventually.of_forall fun ω => ?_)
  show _ = F.lin a w ω ^ n
  rw [smc_linE]
  exact Fin.prod_const n (∑ z, a ^ 3 * w z * ω z)

lemma lin_add (f g : F.Site a → ℝ) (χ : F.Fld a) : F.lin a (fun y => f y + g y) χ = F.lin a f χ + F.lin a g χ := by
  simp only [smc_linE, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
lemma lin_smul (c : ℝ) (g : F.Site a → ℝ) (χ : F.Fld a) : F.lin a (fun y => c * g y) χ = c * F.lin a g χ := by
  simp only [smc_linE, mul_sum]; exact sum_congr rfl fun y _ => by ring

/-- **The limit two-point function on the torus with a potential**: if `H = -Δ_S G + 2G - 2τ v G`, then `⟨Φ(H) Φ(h)⟩ → r ∫ G h` for every smooth `h`. -/
theorem tor_bil (B : sm_Base F) (BN : BaseV F Pv) {G H h : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hh : ContDiff ℝ (⊤ : ℕ∞) h) {τ : ℝ}
    (e : ∀ p : S4, H p = -sphLap G p + 2 * G p - 2 * τ * (Pv.f p * G p)) {a t : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (τ0 : τ ≤ 0) (τ1 : -Pv.Λ ≤ 2 * τ)
    (hτ : ∀ᶠ n in atTop, F.tau (a n) (t n) = τ) :
    Tendsto (fun n => ∫ ω, F.lin (a n) (smc_w3 F H (a n)) ω * F.lin (a n) (smc_w3 F h (a n)) ω ∂muV F Pv (a n) (t n)) atTop (𝓝 (F.r * ∫ p : S4, h p * G p ∂area)) := by
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  have D := sma_dict B
  obtain ⟨K', hS⟩ := smb_S0 B
  have HD := smb_propD B D (sma_LPex B) one_pos
  have Hd := sma_cdec B 1
  set h0 : R5 → ℝ := fun p => H p + 2 * τ * (Pv.f p * G p) with hh0
  have ch0 : Continuous h0 := (hH.continuous).add (continuous_const.mul (Pv.smooth.continuous.mul hG.continuous))
  have e0 : ∀ p : S4, h0 p = -sphLap G p + (2 - 0) * G p := fun p => by simp only [hh0]; rw [e p]; ring
  obtain ⟨CH, CH0, hCH⟩ := smc_w3b (F := F) hH.continuous
  obtain ⟨Cf, Cf0, hCf⟩ := smc_w3b (F := F) hh.continuous
  obtain ⟨CV, CV0, hCV⟩ := smc_w3b (F := F) (Pv.smooth.continuous.mul hG.continuous)
  obtain ⟨k, hA0⟩ := Rg.smb_at_ev B D
  have hA := smb_at_ev B D BN hA0
  obtain ⟨K0, ky, -, hY⟩ := Rg.smc_Yy_ev B D HD Hd
  have hP : ContDiff ℝ (⊤ : ℕ∞) fun p => H p + h p := hH.add hh
  have hM : ContDiff ℝ (⊤ : ℕ∞) fun p => H p + (-1) * h p := hH.add (contDiff_const.mul hh)
  obtain ⟨c1, c10, hs1⟩ := smc_slH hP F K0 ky
  obtain ⟨c2, c20, hs2⟩ := smc_slH hM F K0 ky
  obtain ⟨CX, hCX⟩ : ∃ z : ℝ, z = (CH + Cf) ^ 2 * (smc_Xc k * (1 + |K'|)) := ⟨_, rfl⟩
  have CX0 : 0 ≤ CX := by rw [hCX]; have := smc_Xc0 k; positivity
  have big : ∀ᶠ a : ℝ in 𝓝[>] 0, |K'| ≤ 1 * √(bx_LL a) :=
    ((Real.tendsto_sqrt_atTop.comp sm_LL).const_mul_atTop one_pos).eventually_ge_atTop _
  have IL := smc_Ilim B hh.continuous hG.continuous a0 ha
  have rl : Tendsto (fun n => F.ra (a n)) atTop (𝓝 F.r) := B.ra.comp ha'
  have key : Tendsto (fun n => ∫ ω, smc_ys F (a n) (smc_w3 F H (a n)) ω * smc_ys F (a n) (smc_w3 F h (a n)) ω ∂muV F Pv (a n) (t n)) atTop (𝓝 (∫ p : S4, h p * G p ∂area)) := by
    refine Metric.tendsto_nhds.2 fun ε e0' => ?_
    have δ0 : 0 < ε / (4 * (1 + CX)) := by positivity
    filter_upwards [ha'.eventually (smc_mas1 B D BN one_pos HD Hd (sma_c53 B 1) hS hG e0 ch0 Cf0 (show 0 < ε / 4 by positivity)), ha'.eventually (smc_t1 B D BN HD Hd 0 c10 δ0), ha'.eventually (smc_t1 B D BN HD Hd 0 c20 δ0),
      ha'.eventually (sm_ev B), ha'.eventually hA, ha'.eventually hA0,
      ha'.eventually (hY 1 le_rfl), ha'.eventually hS, ha'.eventually big, ha'.eventually (smc_len_ev B (4 * k)), hτ,
      IL.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))] with n hm h1 h2 ev hA hA0 hY hS big l1k hτn hI
    have z0 := ev.2.2.2.2.1
    have r0 : 0 < F.ra (a n) := by linarith [ev.2.2.1]
    have et : F.ra (a n) * t n = 2 * τ * F.zs (a n) := by rw [← hτn]; unfold sm_Fam.tau; field_simp
    have rg : RngV F Pv (a n) (t n) := by
      refine ⟨?_, by rw [et]; nlinarith⟩
      have : F.ra (a n) * t n ≤ 0 := by rw [et]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) z0.le
      by_contra q; push Not at q; linarith [mul_pos r0 q]
    have P : PathV F Pv 1 (a n) (t n) := ⟨rg, (hS.trans (le_abs_self _)).trans big⟩
    have p0 := path0 z0.le P
    have A := hA _ rg
    have A0 := hA0 0 p0.1
    have Y := hY 0 p0
    have m := hm _ rg (smc_w3 F h (a n)) fun y => (hCf _ y).1
    have h8 : 4 * k * (a n * smb_s F (a n)) ≤ 1 := l1k.2.1.trans (by
      have h1 := l1k.2.2.1
      have : (1 : ℝ) ≤ k := by exact_mod_cast A.K.k1
      exact cen_ar2 this l1k.1.le h1)
    have d1 : ((2 * 1 - 1).doubleFactorial : ℝ) = 1 := by norm_num
    have mom : ∀ {f : F.Site (a n) → ℝ}, (∀ y, |f y| ≤ (CH + Cf) * F.O3 (a n) y) → ∫ χ, F.lin (a n) f χ ^ 2 ∂lawV F Pv (a n) (t n) ≤ CX := fun {f} hf => by
      have m := A.nm (fun z => a n ^ 3 * f z) 1
      rw [pow_one, d1, one_mul, mul_one] at m
      simp only [← smc_linE] at m
      refine m.trans ((GGk_le (Pv := Pv) B r0.le rg.1 _ _).trans ((smc_GG3 B A0 h8 (by positivity) hf).trans ?_))
      have X0 := smc_Xc0 k
      rw [hCX, mul_assoc]; gcongr; exact hS.trans (le_abs_self _)
    have XE : ∀ {f : F.Site (a n) → ℝ}, (∀ y, |f y| ≤ (CH + Cf) * F.O3 (a n) y) → smc_E F Pv (a n) (t n) 0 (fun z => a n ^ 3 * f z) ≤ 1 + CX := fun {f} hf => by
      unfold smc_E; simp only [← smc_linE]
      norm_num; exact mom hf
    have O0 : ∀ y, 0 ≤ F.O3 (a n) y := fun y => (smb_O3_pos y).le
    have b1 : ∀ y, |smc_w3 F (fun p => H p + h p) (a n) y| ≤ (CH + Cf) * F.O3 (a n) y := fun y => by
      have : smc_w3 F (fun p => H p + h p) (a n) y = smc_w3 F H (a n) y + smc_w3 F h (a n) y := by unfold smc_w3; ring
      rw [this, add_mul]; exact (abs_add_le _ _).trans (add_le_add (hCH _ y).1 (hCf _ y).1)
    have b2 : ∀ y, |smc_w3 F (fun p => H p + (-1) * h p) (a n) y| ≤ (CH + Cf) * F.O3 (a n) y := fun y => by
      have : smc_w3 F (fun p => H p + (-1) * h p) (a n) y = smc_w3 F H (a n) y + -smc_w3 F h (a n) y := by unfold smc_w3; ring
      rw [this, add_mul]; exact (abs_add_le _ _).trans (add_le_add (hCH _ y).1 (by rw [abs_neg]; exact (hCf _ y).1))
    have eδ : ε / (4 * (1 + CX)) * (1 + CX) = ε / 4 := by field_simp
    have s1 := (h1 _ P (smc_w3 F (fun p => H p + h p) (a n)) (hs1 Y) 2 (by norm_num)).trans (mul_le_mul_of_nonneg_left (XE b1) δ0.le)
    have s2 := (h2 _ P (smc_w3 F (fun p => H p + (-1) * h p) (a n)) (hs2 Y) 2 (by norm_num)).trans (mul_le_mul_of_nonneg_left (XE b2) δ0.le)
    rw [eδ] at s1 s2
    have pl : ∀ g : F.Site (a n) → ℝ, smc_Po (F.lin (a n) g) := fun g => smc_PoL g
    have l1 : ∀ χ, F.lin (a n) (smc_w3 F (fun p => H p + h p) (a n)) χ = F.lin (a n) (smc_w3 F H (a n)) χ + F.lin (a n) (smc_w3 F h (a n)) χ := fun χ => by
      rw [← lin_add]; congr 1; funext y; unfold smc_w3; ring
    have l2 : ∀ χ, F.lin (a n) (smc_w3 F (fun p => H p + (-1) * h p) (a n)) χ = F.lin (a n) (smc_w3 F H (a n)) χ - F.lin (a n) (smc_w3 F h (a n)) χ := fun χ => by
      rw [show ∀ x y : ℝ, x - y = x + (-1) * y from fun x y => by ring, ← lin_smul, ← lin_add]; congr 1; funext y; unfold smc_w3; ring
    have l3 : ∀ χ, F.lin (a n) (smc_w3 F h0 (a n)) χ = F.lin (a n) (smc_w3 F H (a n)) χ + 2 * τ * F.lin (a n) (smc_w3 F (fun p => Pv.f p * G p) (a n)) χ := fun χ => by
      rw [← lin_smul, ← lin_add]; congr 1; funext y; unfold smc_w3; simp only [hh0]; ring
    -- the law of the coarse field
    have q1 : ∫ χ, F.lin (a n) (smc_w3 F h (a n)) χ * F.lin (a n) (smc_w3 F h0 (a n)) χ ∂lawV F Pv (a n) (t n) - 2 * τ * ∫ χ, F.lin (a n) (smc_w3 F h (a n)) χ * F.lin (a n) (smc_w3 F (fun p => Pv.f p * G p) (a n)) χ ∂lawV F Pv (a n) (t n)
        = ∫ χ, F.lin (a n) (smc_w3 F H (a n)) χ * F.lin (a n) (smc_w3 F h (a n)) χ ∂lawV F Pv (a n) (t n) := by
      rw [← integral_const_mul, ← integral_sub (((pl _).mul (pl _)).intV A) ((((pl _).mul (pl _)).intV A).const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun χ => by dsimp only; rw [l3]; ring)
    have q2 : ∫ χ, F.lin (a n) (smc_w3 F (fun p => H p + h p) (a n)) χ ^ 2 ∂lawV F Pv (a n) (t n) - ∫ χ, F.lin (a n) (smc_w3 F (fun p => H p + (-1) * h p) (a n)) χ ^ 2 ∂lawV F Pv (a n) (t n)
        = 4 * ∫ χ, F.lin (a n) (smc_w3 F H (a n)) χ * F.lin (a n) (smc_w3 F h (a n)) χ ∂lawV F Pv (a n) (t n) := by
      rw [← integral_const_mul, ← integral_sub (((pl _).pow 2).intV A) (((pl _).pow 2).intV A)]
      exact integral_congr_ae (Eventually.of_forall fun χ => by dsimp only; rw [l1, l2]; ring)
    have iy : ∀ f : F.Site (a n) → ℝ, Integrable (fun ω => smc_ys F (a n) f ω ^ 2) (muV F Pv (a n) (t n)) := fun f => by
      unfold smc_ys; simp only [mul_pow]; exact (muV_int B f 2).const_mul _
    have q3 : ∫ χ, smc_ys F (a n) (smc_w3 F (fun p => H p + h p) (a n)) χ ^ 2 ∂muV F Pv (a n) (t n) - ∫ χ, smc_ys F (a n) (smc_w3 F (fun p => H p + (-1) * h p) (a n)) χ ^ 2 ∂muV F Pv (a n) (t n)
        = 4 * ∫ χ, smc_ys F (a n) (smc_w3 F H (a n)) χ * smc_ys F (a n) (smc_w3 F h (a n)) χ ∂muV F Pv (a n) (t n) := by
      rw [← integral_const_mul, ← integral_sub (iy _) (iy _)]
      exact integral_congr_ae (Eventually.of_forall fun χ => by dsimp only; unfold smc_ys; rw [l1, l2]; ring)
    have hI : |_ - _| < ε / 4 := hI
    rw [hτn, sub_right_comm, q1] at m
    rw [Real.dist_eq]
    rw [abs_le] at m s1 s2
    rw [abs_lt] at hI ⊢
    constructor <;> linarith [m.1, m.2, s1.1, s1.2, s2.1, s2.2, hI.1, hI.2, q2, q3]
  refine (rl.mul key).congr' ?_
  filter_upwards [ha'.eventually (sm_ev B)] with n ev
  have r0 : 0 < F.ra (a n) := by linarith [ev.2.2.1]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  unfold smc_ys
  have : (√(F.ra (a n)))⁻¹ * (√(F.ra (a n)))⁻¹ = (F.ra (a n))⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt r0.le]
  calc _ = F.ra (a n) * ((√(F.ra (a n)))⁻¹ * (√(F.ra (a n)))⁻¹) * (F.lin (a n) (smc_w3 F H (a n)) ω * F.lin (a n) (smc_w3 F h (a n)) ω) := by ring
    _ = _ := by rw [this, mul_inv_cancel₀ r0.ne', one_mul]
end RealTime.Soft.V
