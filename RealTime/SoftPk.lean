import RealTime.SoftLc
/-!
# A potential whose strength converges: the limit two-point function on the torus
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

/-- **The limit two-point function on the torus with a potential**, if the strength converges: if `H = -Δ_S G + 2G - 2τ v G`, then `⟨Φ(H) Φ(h)⟩ → r ∫ G h` for every smooth `h`. -/
theorem tor_bil' (B : sm_Base F) (BN : BaseV F Pv) {G H h : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hH : ContDiff ℝ (⊤ : ℕ∞) H) (hh : ContDiff ℝ (⊤ : ℕ∞) h) {τ : ℝ}
    (e : ∀ p : S4, H p = -sphLap G p + 2 * G p - 2 * τ * (Pv.f p * G p)) {a t : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (τ0 : τ ≤ 0) (τ1 : -Pv.Λ < 2 * τ) (t0 : ∀ᶠ n in atTop, t n ≤ 0)
    (hτ : Tendsto (fun n => F.tau (a n) (t n)) atTop (𝓝 τ)) :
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
  obtain ⟨CX, hCX⟩ : ∃ z : ℝ, z = (CH + Cf + CV) ^ 2 * (smc_Xc k * (1 + |K'|)) := ⟨_, rfl⟩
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
      ha'.eventually (hY 1 le_rfl), ha'.eventually hS, ha'.eventually big, ha'.eventually (smc_len_ev B (4 * k)), (hτ.eventually (lt_mem_nhds (show -Pv.Λ / 2 < τ by linarith))).and (t0.and (Metric.tendsto_nhds.1 hτ (ε / (8 * (1 + CX))) (by positivity))),
      IL.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))] with n hm h1 h2 ev hA hA0 hY hS big l1k ⟨hτn, tn, hτd⟩ hI
    have z0 := ev.2.2.2.2.1
    have r0 : 0 < F.ra (a n) := by linarith [ev.2.2.1]
    have rg : RngV F Pv (a n) (t n) := by
      refine ⟨tn, ?_⟩
      have et : F.ra (a n) * t n = 2 * F.tau (a n) (t n) * F.zs (a n) := by unfold sm_Fam.tau; field_simp
      rw [et]; nlinarith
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
    have mom : ∀ {f : F.Site (a n) → ℝ}, (∀ y, |f y| ≤ (CH + Cf + CV) * F.O3 (a n) y) → ∫ χ, F.lin (a n) f χ ^ 2 ∂lawV F Pv (a n) (t n) ≤ CX := fun {f} hf => by
      have m := A.nm (fun z => a n ^ 3 * f z) 1
      rw [pow_one, d1, one_mul, mul_one] at m
      simp only [← smc_linE] at m
      refine m.trans ((GGk_le (Pv := Pv) B r0.le rg.1 _ _).trans ((smc_GG3 B A0 h8 (by positivity) hf).trans ?_))
      have X0 := smc_Xc0 k
      rw [hCX, mul_assoc]; gcongr; exact hS.trans (le_abs_self _)
    have XE : ∀ {f : F.Site (a n) → ℝ}, (∀ y, |f y| ≤ (CH + Cf + CV) * F.O3 (a n) y) → smc_E F Pv (a n) (t n) 0 (fun z => a n ^ 3 * f z) ≤ 1 + CX := fun {f} hf => by
      unfold smc_E; simp only [← smc_linE]
      norm_num; exact mom hf
    have O0 : ∀ y, 0 ≤ F.O3 (a n) y := fun y => (smb_O3_pos y).le
    have b1 : ∀ y, |smc_w3 F (fun p => H p + h p) (a n) y| ≤ (CH + Cf + CV) * F.O3 (a n) y := fun y => by
      have : smc_w3 F (fun p => H p + h p) (a n) y = smc_w3 F H (a n) y + smc_w3 F h (a n) y := by unfold smc_w3; ring
      rw [this]; exact ((abs_add_le _ _).trans (add_le_add (hCH _ y).1 (hCf _ y).1)).trans (by have := mul_nonneg CV0 (O0 y); linarith)
    have b2 : ∀ y, |smc_w3 F (fun p => H p + (-1) * h p) (a n) y| ≤ (CH + Cf + CV) * F.O3 (a n) y := fun y => by
      have : smc_w3 F (fun p => H p + (-1) * h p) (a n) y = smc_w3 F H (a n) y + -smc_w3 F h (a n) y := by unfold smc_w3; ring
      rw [this]; exact ((abs_add_le _ _).trans (add_le_add (hCH _ y).1 ((abs_neg _).trans_le (hCf _ y).1))).trans (by have := mul_nonneg CV0 (O0 y); linarith)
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
    -- the error of the strength
    have b3 : ∀ y, |smc_w3 F h (a n) y| ≤ (CH + Cf + CV) * F.O3 (a n) y := fun y => (hCf _ y).1.trans (by
      have := mul_nonneg CV0 (O0 y); have := mul_nonneg CH0 (O0 y); linarith)
    have b4 : ∀ y, |smc_w3 F (fun p => Pv.f p * G p) (a n) y| ≤ (CH + Cf + CV) * F.O3 (a n) y := fun y => (hCV _ y).1.trans (by
      have := mul_nonneg Cf0 (O0 y); have := mul_nonneg CH0 (O0 y); linarith)
    set Z := ∫ χ, F.lin (a n) (smc_w3 F h (a n)) χ * F.lin (a n) (smc_w3 F (fun p => Pv.f p * G p) (a n)) χ ∂lawV F Pv (a n) (t n) with hZ
    have i1 := ((pl (smc_w3 F h (a n))).pow 2).intV A
    have i2 := ((pl (smc_w3 F (fun p => Pv.f p * G p) (a n))).pow 2).intV A
    have i3 := ((pl (smc_w3 F h (a n))).mul (pl (smc_w3 F (fun p => Pv.f p * G p) (a n)))).intV A
    have z1 : 2 * Z ≤ CX + CX := by
      refine le_trans ?_ (add_le_add (mom b3) (mom b4))
      rw [hZ, ← integral_const_mul, ← integral_add i1 i2]
      exact integral_mono (i3.const_mul _) (i1.add i2) fun χ => by dsimp only [Pi.add_apply, Pi.pow_apply]; nlinarith [sq_nonneg (F.lin (a n) (smc_w3 F h (a n)) χ - F.lin (a n) (smc_w3 F (fun p => Pv.f p * G p) (a n)) χ)]
    have z2 : -(CX + CX) ≤ 2 * Z := by
      have : -(2 * Z) ≤ CX + CX := by
        refine le_trans ?_ (add_le_add (mom b3) (mom b4))
        rw [hZ, ← integral_const_mul, ← integral_neg, ← integral_add i1 i2]
        exact integral_mono (i3.const_mul _).neg (i1.add i2) fun χ => by dsimp only [Pi.add_apply, Pi.pow_apply, Pi.neg_apply]; nlinarith [sq_nonneg (F.lin (a n) (smc_w3 F h (a n)) χ + F.lin (a n) (smc_w3 F (fun p => Pv.f p * G p) (a n)) χ)]
      linarith
    have z3 : |2 * (F.tau (a n) (t n) - τ) * Z| ≤ ε / 4 := by
      rw [Real.dist_eq] at hτd
      have z4 : |Z| ≤ 1 + CX := abs_le.2 ⟨by linarith, by linarith⟩
      have := mul_le_mul hτd.le z4 (abs_nonneg _) (by positivity)
      rw [show ε / (8 * (1 + CX)) * (1 + CX) = ε / 8 by field_simp] at this
      rw [abs_mul, abs_mul, abs_two]; linarith
    have z5 := abs_le.1 z3
    have q1 : ∫ χ, F.lin (a n) (smc_w3 F h (a n)) χ * F.lin (a n) (smc_w3 F h0 (a n)) χ ∂lawV F Pv (a n) (t n) - 2 * F.tau (a n) (t n) * Z
        = ∫ χ, F.lin (a n) (smc_w3 F H (a n)) χ * F.lin (a n) (smc_w3 F h (a n)) χ ∂lawV F Pv (a n) (t n) - 2 * (F.tau (a n) (t n) - τ) * Z := by rw [← q1]; ring
    rw [sub_right_comm, q1] at m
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
section
open DSTriviality.S4
/-- **The limit for continuous functions**, if the strength converges. -/
theorem tor_cont' {F : sm_Fam} {Pv : Prof} (B : sm_Base F) (BN : BaseV F Pv) {τ : ℝ} (τ0 : τ ≤ 0) (τ1 : -Pv.Λ < 2 * τ) {v : R5 → ℝ} (sv : ContDiff ℝ (⊤ : ℕ∞) v) (hv : ∀ p : S4, v p = -2 * τ * Pv.f p) {J H G : C(S4, ℝ)} (e : G = grC (J - res v sv.continuous * G))
    {a t : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ᶠ n in atTop, t n ≤ 0) (hτ : Tendsto (fun n => F.tau (a n) (t n)) atTop (𝓝 τ)) :
    Tendsto (fun n => TT2 F Pv (a n) (t n) (hc J) (hc H)) atTop (𝓝 (F.r * ∫ p : S4, H p * G p ∂area)) := by
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  obtain ⟨K, K0, hK⟩ := tor_bound B Pv
  have rp : 0 < F.r := by linarith [B.r0.1]
  set N := ‖J‖ + ‖H‖ + ‖G‖ + 1 with hN
  have n1 := norm_nonneg J; have n2 := norm_nonneg H; have n3 := norm_nonneg G
  have N1 : 1 ≤ N := by linarith
  set U := area.real (Set.univ : Set S4)
  have U0 : 0 ≤ U := measureReal_nonneg
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  set D := 4 * K * N + 4 * F.r * N * U + 1 with hD
  have D0 : 0 < D := by positivity
  set η := min 1 (ε / 4 / D) with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 := min_le_left _ _
  have ηD : η * D ≤ ε / 4 := by rw [← le_div_iff₀ D0]; exact min_le_right _ _
  obtain ⟨G', J', sG, sJ, hJ, dG, dJ⟩ := sph_app sv e η0
  have m : H ∈ smA.topologicalClosure := by rw [smA_top]; trivial
  obtain ⟨_, ⟨H', sH, rfl⟩, dH⟩ := Metric.mem_closure_iff.1 m _ η0
  have dH : ∀ p : S4, |H p - H' p| ≤ η := fun p => by rw [dist_eq_norm] at dH; exact ((H - res H' sH.continuous).norm_coe_le_norm p).trans dH.le
  have L := tor_bil' B BN sG sJ sH (τ := τ) (fun p => by rw [hJ, hv]; ring) a0 ha τ0 τ1 t0 hτ
  have bH : ∀ p : S4, |H p| ≤ N := fun p => (H.norm_coe_le_norm p).trans (by linarith)
  have bJ : ∀ p : S4, |J p| ≤ N - 1 := fun p => (J.norm_coe_le_norm p).trans (by linarith)
  have bG : ∀ p : S4, |G p| ≤ N := fun p => (G.norm_coe_le_norm p).trans (by linarith)
  have bJ' : ∀ p : S4, |J' p| ≤ N := fun p => by
    have := abs_le.1 (dJ p); have := abs_le.1 (bJ p); rw [abs_le]; constructor <;> linarith
  have bH' : ∀ p : S4, |H' p| ≤ 2 * N := fun p => by
    have := abs_le.1 (dH p); have := abs_le.1 (bH p); rw [abs_le]; constructor <;> linarith
  have lim : |F.r * ∫ p : S4, H' p * G' p ∂area - F.r * ∫ p : S4, H p * G p ∂area| ≤ F.r * (4 * N * η * U) := by
    rw [← mul_sub, abs_mul, abs_of_pos rp]
    refine mul_le_mul_of_nonneg_left ?_ rp.le
    rw [← integral_sub (f := fun p : S4 => H' p * G' p) (g := fun p : S4 => H p * G p) (intS ((c_sphere sH).mul (c_sphere sG))) (intS (H.continuous.mul G.continuous))]
    refine norm_integral_le_of_norm_le_const (μ := area) (f := fun p : S4 => H' p * G' p - H p * G p) (C := 4 * N * η) (ae_of_all _ fun p => ?_)
    have e1 : H' p * G' p - H p * G p = H' p * (G' p - G p) - (H p - H' p) * G p := by ring
    rw [e1, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul (bH' p) (dG p) (abs_nonneg _) (by positivity)
    have a2 := mul_le_mul (dH p) (bG p) (abs_nonneg _) η0.le
    nlinarith [mul_pos (show 0 < N by linarith) η0]
  filter_upwards [(Metric.tendsto_nhds.1 L (ε / 4) (by positivity)), ha'.eventually hK, t0] with n hn hk t0
  have hk := hk (t n) t0
  have d := TT2_sub B Pv (a n) (t n) (hc J) (hc H) J' H'
  have k1 := hk (fun x => hc J x - J' x) (hc H) η N (fun p => by rw [hc_sph, abs_sub_comm]; exact dJ p) (fun p => by rw [hc_sph]; exact bH p)
  have k2 := hk J' (fun x => hc H x - H' x) N η bJ' (fun p => by rw [hc_sph]; exact dH p)
  have k : |TT2 F Pv (a n) (t n) (hc J) (hc H) - TT2 F Pv (a n) (t n) J' H'| ≤ 2 * (K * N * η) := by
    rw [d]; refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq (by ring)))
  rw [Real.dist_eq] at hn ⊢
  have hn : |TT2 F Pv (a n) (t n) J' H' - F.r * ∫ p : S4, H' p * G' p ∂area| < ε / 4 := hn
  have big : 2 * (K * N * η) + F.r * (4 * N * η * U) ≤ η * D := by rw [hD]; nlinarith [mul_pos (mul_pos K0 (show 0 < N by linarith)) η0]
  have s : TT2 F Pv (a n) (t n) (hc J) (hc H) - F.r * ∫ p : S4, H p * G p ∂area = (TT2 F Pv (a n) (t n) (hc J) (hc H) - TT2 F Pv (a n) (t n) J' H') + (TT2 F Pv (a n) (t n) J' H' - F.r * ∫ p : S4, H' p * G' p ∂area) + (F.r * ∫ p : S4, H' p * G' p ∂area - F.r * ∫ p : S4, H p * G p ∂area) := by ring
  rw [s]
  refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans_lt ?_
  linarith
end
end RealTime.Soft.V
