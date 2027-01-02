import RealTime.AdsMLe
import RealTime.SoftBd
/-!
# A soft wall behind the boundary

`wall_pot`: for test functions `ρ, h ≥ 0` in the half-space there is a smooth potential `P ≥ 0` with compact support in `{y₃ ≤ 0}` such that the two-point function on `ℤ⁴` with this potential is at most `r (∬ ρ h greenDir + ε)` in the limit.
-/
set_option linter.unusedVariables false
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.AdsM
open Rg RealTime.Mass RealTime.Soft DSTriviality DSTriviality.Flat
open DSTriviality.Current (Z4)
open RealTime.Soft.V (tor_bil tor_sum cg_le muV sma_cg massV Wq BaseV)

/-- The family of tori for potentials with compact support. -/
def FamS (F : sm_Fam) : Prop := ∀ Pv : Soft.V.Prof, ∃ C₁, sm_Base { F with Ct := C₁ } ∧ Soft.V.BaseV { F with Ct := C₁ } Pv

/-- The bound on the torus; the proof is the one in `V.half_le`. -/
lemma tor_wall {F : sm_Fam} {Pv : Soft.V.Prof} (B : sm_Base F) (BN : BaseV F Pv) {G G' A A' E : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hG' : ContDiff ℝ (⊤ : ℕ∞) G') (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hA' : ContDiff ℝ (⊤ : ℕ∞) A')
    (hE : ContDiff ℝ (⊤ : ℕ∞) E) {τ : ℝ} (e : ∀ p : S4, A p = -sphLap G p + 2 * G p - 2 * τ * (Pv.f p * G p) + E p) (e' : ∀ p : S4, A' p = -sphLap G' p + 2 * G' p)
    (τ0 : τ ≤ 0) (τ1 : -Pv.Λ ≤ 2 * τ) (A0' : ∀ p : S4, 0 ≤ A' p) (E0 : ∀ p : S4, 0 ≤ E p)
    {a t : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (ht0 : ∀ᶠ n in atTop, t n ≤ 0) (hτ : ∀ᶠ n in atTop, F.tau (a n) (t n) = τ) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ n in atTop, ∫ ω, F.lin (a n) (smc_w3 F A (a n)) ω * F.lin (a n) (smc_w3 F A' (a n)) ω ∂muV F Pv (a n) (t n) ≤ F.r * (∫ p : S4, A' p * G p ∂area + ∫ p : S4, E p * G' p ∂area) + ε := by
  have hA1 : ContDiff ℝ (⊤ : ℕ∞) fun p => A p - E p := hA.sub hE
  have L1 := tor_bil B BN hG hA1 hA' (τ := τ) (fun p => by rw [e p]; ring) a0 ha τ0 τ1 hτ
  have L2 := tor_bil B BN hG' hA' hE (τ := 0) (fun p => by rw [e' p]; ring) (t := fun _ => 0) a0 ha le_rfl (by linarith [Pv.Λ1]) (Eventually.of_forall fun n => by unfold sm_Fam.tau; simp)
  have L := L1.add L2
  rw [← mul_add] at L
  filter_upwards [L.eventually (Iic_mem_nhds (show _ < F.r * (∫ p : S4, A' p * G p ∂area + ∫ p : S4, E p * G' p ∂area) + ε by linarith)), ht0] with n hn t0
  refine le_trans ?_ hn
  have an := a0 n
  rw [← tor_sum B Pv (a n) (t n) A A', ← tor_sum B Pv (a n) (t n) (fun p => A p - E p) A', ← tor_sum B Pv (a n) 0 A' E, Finset.sum_comm (f := fun z z' => A' (stereo (bx_torY (a n) z)) * E (stereo (bx_torY (a n) z')) * _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z' _ => ?_
  have c0 := cg_le (Pv := Pv) B t0 z z'
  have c1 : Rg.sma_cg F (a n) 0 z z' = sma_cg F Pv (a n) 0 z' z := by
    unfold Rg.sma_cg RealTime.Soft.V.sma_cg smb_G
    have : (F.T 0).mass F.νc (a n) 0 = massV F Pv (a n) 0 := by ext x; show F.νc - 0 * a n ^ 2 * F.Om (a n) x ^ 2 * 1 + a n ^ 2 * F.w (a n) x = F.νc - 0 * a n ^ 2 * Wq F Pv (a n) x + a n ^ 2 * F.w (a n) x; ring
    rw [this]; simp only [mul_comm]
  rw [c1] at c0
  have w := mul_nonneg (bxS_w_nn an (bxS_c z)) (bxS_w_nn an (bxS_c z'))
  have k := mul_le_mul_of_nonneg_left c0 (mul_nonneg (mul_nonneg (E0 (stereo (bx_torY (a n) z))) (A0' (stereo (bx_torY (a n) z')))) w)
  nlinarith [k]

/-- **The wall.** -/
theorem wall_pot {F : sm_Fam} {b : ℝ} (C : Ctx F b) (HS' : FamS F) {ρ h : E4 → ℝ} (hρ : Inside ρ) (hh : Inside h) (ρ0 : ∀ y, 0 ≤ ρ y) (h0 : ∀ y, 0 ≤ h y) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ P : E4 → ℝ, ContDiff ℝ (⊤ : ℕ∞) P ∧ HasCompactSupport P ∧ (∀ y, 0 ≤ P y) ∧ (∀ y : E4, 0 < y 3 → P y = 0) ∧
      ∀ (a : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, StateK (phiSpin (F.l / 4) b) (potK (a n) (scl F (a n)) P) (σ n)) →
        ∀ᶠ n in atTop, A2 (σ n) (a n) ρ h ≤ F.r * (form greenDir ρ h + ε) := by
  have r0 := C.r0
  obtain ⟨Pv, τ, G, G', A, A', E, wall, sG, sG', sA, sA', sE, e, e', τ0, τ1, A0, A0', E0, fA, hA, fin⟩ := wall_data hρ hh ρ0 h0 (ε := ε / 2) (by positivity)
  obtain ⟨C₁, B, BN⟩ := HS' Pv
  set F' : sm_Fam := { F with Ct := C₁ } with hF'
  have hb' : Critical (phiSpin (F'.l / 4) b) 1 := C.hb
  have sc : ContDiff ℝ (⊤ : ℕ∞) conf := by
    unfold conf
    exact contDiff_const.div (by fun_prop) fun y => by have : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _; positivity
  have sP : ContDiff ℝ (⊤ : ℕ∞) fun y : E4 => Pv.f (stereo y) := Pv.smooth.comp Soft.V.stereo_smooth
  refine ⟨fun y => -2 * τ * (conf y ^ 2 * Pv.f (stereo y)), contDiff_const.mul ((sc.pow 2).mul sP), cmul_cpt Pv.cpt.mul_left _, fun y => ?_, fun y hy => by simp [wall y hy], fun a σ a0 ha hσ => ?_⟩
  · exact mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (Pv.nn _))
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  set t : ℕ → ℝ := fun n => 2 * τ * scl F (a n) with ht
  have ev := ha'.eventually (sm_ev B)
  have hτ : ∀ᶠ n in atTop, F'.tau (a n) (t n) = τ := by
    filter_upwards [ev] with n ev
    have r0 : 0 < F.ra (a n) := lt_of_lt_of_le (by norm_num) (show 1 / 4 ≤ F.ra (a n) from ev.2.2.1)
    have z0 : 0 < F.zs (a n) := ev.2.2.2.2.1
    show F.ra (a n) * t n / (2 * F.zs (a n)) = τ
    simp only [ht, scl]; field_simp
  have ht0 : ∀ᶠ n in atTop, t n ≤ 0 := by
    filter_upwards [ev] with n ev
    have r0 : 0 < F.ra (a n) := lt_of_lt_of_le (by norm_num) (show 1 / 4 ≤ F.ra (a n) from ev.2.2.1)
    have z0 : 0 < F.zs (a n) := ev.2.2.2.2.1
    have : 0 < scl F (a n) := div_pos z0 r0
    simp only [ht]; nlinarith
  have T := tor_wall B BN sG sG' sA sA' sE e e' τ0 τ1 A0' E0 a0 ha ht0 hτ (show 0 < F.r * ε / 4 by positivity)
  obtain ⟨J', hJ'⟩ := lift_test ⟨⟨ρ, hρ.1⟩, hρ.2.1⟩
  obtain ⟨H', hH'⟩ := lift_test ⟨⟨h, hh.1⟩, hh.2.1⟩
  have hJ' : ∀ y, S4.W y ^ 3 * J' (S4.sp y) = ρ y := hJ'
  have hH' : ∀ y, S4.W y ^ 3 * H' (S4.sp y) = h y := hH'
  set N := max ‖J'‖ ‖H'‖ with hN
  filter_upwards [ha'.eventually (Soft.V.lat_near_pot B Pv hb' C.eν C.hq (show 0 < F.r * ε / 4 / (1 + N ^ 2) by positivity)), ht0, T] with n hn t0 T
  have D := (hn (t n) t0 (scl F (a n)) (fun y => -2 * τ * (conf y ^ 2 * Pv.f (stereo y))) (fun y => by simp only [ht]; ring) (σ n) (hσ n) (S4.hc J') (S4.hc H') N (fun p => by rw [S4.hc_sph]; exact (J'.norm_coe_le_norm p).trans (le_max_left _ _)) (fun p => by rw [S4.hc_sph]; exact (H'.norm_coe_le_norm p).trans (le_max_right _ _))
      ρ h hρ.2.1 hh.2.1 (fun y => by rw [S4.hc_sph]; exact (hJ' y).symm) fun y => by rw [S4.hc_sph]; exact (hH' y).symm).2
  have mono : ∫ ω, F'.lin (a n) (smc_w3 F' (S4.hc J') (a n)) ω * F'.lin (a n) (smc_w3 F' (S4.hc H') (a n)) ω ∂muV F' Pv (a n) (t n) ≤ ∫ ω, F'.lin (a n) (smc_w3 F' A (a n)) ω * F'.lin (a n) (smc_w3 F' A' (a n)) ω ∂muV F' Pv (a n) (t n) := by
    rw [← tor_sum B, ← tor_sum B]
    refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => ?_
    have cn := (cg_le (Pv := Pv) B t0 z z')
    have W0 : ∀ y, 0 < S4.W y ^ 3 := fun y => pow_pos (S4.W_pos y) 3
    have b1 : ∀ y, 0 ≤ S4.hc J' (stereo y) ∧ S4.hc J' (stereo y) ≤ A (stereo y) := fun y => by
      have h1 := hJ' y; have h2 := fA y; have h3 := ρ0 y
      rw [← h1] at h2 h3
      rw [show S4.hc J' (stereo y) = J' (S4.sp y) from S4.hc_sph J' (S4.sp y)]
      exact ⟨nonneg_of_mul_nonneg_right h3 (W0 y), le_of_mul_le_mul_left h2 (W0 y)⟩
    have b2 : ∀ y, 0 ≤ S4.hc H' (stereo y) ∧ S4.hc H' (stereo y) ≤ A' (stereo y) := fun y => by
      have h1 := hH' y; have h2 := hA y; have h3 := h0 y
      rw [← h1] at h2 h3
      rw [show S4.hc H' (stereo y) = H' (S4.sp y) from S4.hc_sph H' (S4.sp y)]
      exact ⟨nonneg_of_mul_nonneg_right h3 (W0 y), le_of_mul_le_mul_left h2 (W0 y)⟩
    have w := mul_nonneg (bxS_w_nn (a0 n) (bxS_c z)) (bxS_w_nn (a0 n) (bxS_c z'))
    have cc : 0 ≤ sma_cg F' Pv (a n) (t n) z z' := by
      have := Soft.V.sma_cg_S2 F' Pv (a n) (t n) (fun _ => 0) z z'
      rw [this, show (Matrix.diagonal fun _ : F'.Site (a n) => (0 : ℝ)) = 0 from Matrix.diagonal_zero, add_zero]
      exact DSTriviality.PhiFour.S2_nonneg (fun _ => B.l0) bx_tK_nn _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul (b1 _).2 (b2 _).2 (b2 _).1 ((b1 _).1.trans (b1 _).2)) (mul_nonneg w cc)
  have D2 := (abs_le.1 D).2
  have q : F.r * ε / 4 / (1 + N ^ 2) * N ^ 2 ≤ F.r * ε / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [show 0 ≤ F.r * ε / 4 by positivity]
  have T : _ ≤ F.r * (∫ p : S4, A' p * G p ∂area + ∫ p : S4, E p * G' p ∂area) + F.r * ε / 4 := T
  have f' := mul_le_mul_of_nonneg_left fin r0.le
  show ∫ φ, aver (a n) ρ φ * aver (a n) h φ ∂(σ n : Measure (Site → ℝ)) ≤ _
  linarith

end RealTime.AdsM
