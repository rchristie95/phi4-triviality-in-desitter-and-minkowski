import RealTime.AdsMLa
import RealTime.AdsMCa
import RealTime.SoftLe
import RealTime.SoftPk
/-!
# The local equation of the limits with a potential `m q(y₃)` on `ℝ⁴`

`loc_eq`: for states on `ℤ⁴` with the site term `½ a² m_n q(a x₃) φ_x²`, where `q` is even, smooth, Lipschitz and `0 ≤ q ≤ 1`, and `m_n` over the scale tends to `m`: `⟨φ((−Δ + m q) u) φ(h)⟩ → r ∫ u h`, for all smooth `u`, `h` with compact support.  The potential need not decay.
-/
set_option linter.unusedVariables false
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.AdsM
open Rg RealTime.Mass RealTime.Soft DSTriviality DSTriviality.Flat

/-- An even smooth profile. -/
structure Wave (q : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) q
  even : ∀ s, q (-s) = q s
  nn : ∀ s, 0 ≤ q s
  le : ∀ s, q s ≤ 1
  lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ s t, |q s - q t| ≤ C * |s - t|

lemma far_zero {u : (Fin 4 → ℝ) → ℝ} (ku : HasCompactSupport u) : ∃ R : ℝ, 0 ≤ R ∧ ∀ y, R ≤ bx_nr y → u y = 0 := by
  obtain ⟨R0, hR0⟩ := ku.isCompact.isBounded.exists_norm_le
  refine ⟨2 * |R0| + 1, by positivity, fun y hy => ?_⟩
  by_contra k
  have h1 : ‖y‖ ≤ |R0| := (hR0 y (subset_tsupport _ k)).trans (le_abs_self _)
  have h2 : bx_nr y ≤ 2 * |R0| := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ∑ i, y i ^ 2 ≤ ∑ _i : Fin 4, |R0| ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs (y i)]; exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm y i).trans h1) 2
      _ = _ := by simp; rw [mul_pow, sq_abs]; ring
  linarith

/-- The family of tori that is used. -/
def Fam (F : sm_Fam) : Prop := ∀ Pv : V.Prof, ∃ C₁, sm_Base { F with Ct := C₁ } ∧ V.BaseV { F with Ct := C₁ } Pv

theorem loc_eq {F : sm_Fam} {b : ℝ} (hb : Critical (phiSpin (F.l / 4) b) 1) (eν : F.νc = 2 * b - 8) (hq : 12 ≤ F.pw) (HF : Fam F) {q : ℝ → ℝ} (Q : Wave q) {m : ℝ} (m0 : 0 ≤ m)
    {a M : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (M0 : ∀ n, 0 ≤ M n) (hM : Tendsto (fun n => M n / (F.zs (a n) / F.ra (a n))) atTop (𝓝 m))
    (hσ : ∀ n, StateK (phiSpin (F.l / 4) b) (potK (a n) (M n) fun y => q (y 3)) (σ n)) {u h : (Fin 4 → ℝ) → ℝ} (su : ContDiff ℝ (⊤ : ℕ∞) u) (ku : HasCompactSupport u) (sh : ContDiff ℝ (⊤ : ℕ∞) h) (kh : HasCompactSupport h) :
    Tendsto (fun n => ∫ φ, aver (a n) (fun y => -lap u y + m * q (y 3) * u y) φ * aver (a n) h φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (F.r * ∫ x, h x * u x)) := by
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  set Pv : V.Prof := ⟨q, Q.even, Q.nn, Q.le, Q.lip, m + 1, by linarith⟩ with hP
  obtain ⟨C₁, B, BN⟩ := HF Pv
  set F' : sm_Fam := { F with Ct := C₁ } with hF'
  have hb' : Critical (phiSpin (F'.l / 4) b) 1 := hb
  obtain ⟨G, sG, hG, -⟩ := lift_smooth su ku 1
  have kv : HasCompactSupport fun y : Fin 4 → ℝ => q (y 3) * u y := ku.mul_left
  obtain ⟨vG, svG, hvG, -⟩ := lift_smooth ((Q.smooth.comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun y : Fin 4 → ℝ => y 3)).mul su) kv 3
  obtain ⟨H', sH', hH', -⟩ := lift_smooth sh kh 3
  obtain ⟨D, sD, hD⟩ := lap_ext sG
  set H : R5 → ℝ := fun p => -D p + 2 * G p - 2 * (-m / 2) * vG p with hH
  have sH : ContDiff ℝ (⊤ : ℕ∞) H := (sD.neg.add (contDiff_const.mul sG)).sub (contDiff_const.mul svG)
  have eu : u = fun y => S4.W y * G (stereo y) := by funext y; rw [← hG y, pow_one]
  have hJ : ∀ y, -lap u y + m * q (y 3) * u y = conf y ^ 3 * H (stereo y) := fun y => by
    have h1 := lap_line sG y
    rw [← eu] at h1
    have h2 : conf y ^ 3 * vG (stereo y) = q (y 3) * u y := hvG y
    have h3 : conf y = S4.W y := rfl
    rw [h1, ← h3]; simp only [hH]; rw [hD]
    linear_combination -m * h2
  obtain ⟨R, R0, hR⟩ := far_zero ku
  have hRG : ∀ y : Fin 4 → ℝ, R ≤ bx_nr y → G (stereo y) = 0 := fun y hy => by
    have := hG y
    rw [pow_one, hR y hy] at this
    exact (mul_eq_zero.1 this).resolve_left (S4.W_pos y).ne'
  set t : ℕ → ℝ := fun n => -M n with ht
  have t0 : ∀ n, t n ≤ 0 := fun n => neg_nonpos.2 (M0 n)
  have hτ : Tendsto (fun n => F'.tau (a n) (t n)) atTop (𝓝 (-m / 2)) := by
    refine ((hM.neg.div_const 2)).congr' ?_
    filter_upwards [ha'.eventually (sm_ev B)] with n ev
    have h1 : 0 < F.zs (a n) := ev.2.2.2.2.1
    have h2 : 0 < F.ra (a n) := by have : 1 / 4 ≤ F.ra (a n) := ev.2.2.1; linarith
    show _ = F.ra (a n) * t n / (2 * F.zs (a n))
    simp only [ht]; field_simp
  have T := V.tor_bil (h := H') B BN R0 hRG svG.continuous (fun y => by
      have h1 : conf y ^ 3 * vG (stereo y) = q (y 3) * u y := hvG y
      have h2 : u y = conf y * G (stereo y) := by rw [← hG y, pow_one]; rfl
      have h3 : conf y ≠ 0 := (S4.W_pos y).ne'
      show _ = q (y 3) * _
      refine mul_left_cancel₀ h3 ?_
      rw [h2] at h1; linear_combination h1) sG sH sH' (τ := -m / 2) (fun p => by simp only [hH]; rw [hD]) a0 ha (by linarith) (by show -(m + 1) < _; linarith) (Eventually.of_forall t0) hτ
  have er : ∫ p : S4, H' p * G p ∂area = ∫ x, h x * u x := by
    rw [S4.area_chart (h := fun p : S4 => H' p * G p) ((sH'.continuous.comp continuous_subtypeVal).mul (sG.continuous.comp continuous_subtypeVal)).measurable]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [← hH', ← hG y]
    show _ = S4.W y ^ 3 * H' (stereo y) * (S4.W y ^ 1 * G (stereo y))
    show S4.W y ^ 4 * (H' (stereo y) * G (stereo y)) = _
    ring
  rw [er] at T
  obtain ⟨N1, -, hN1⟩ := bdS sH
  obtain ⟨N2, -, hN2⟩ := bdS sH'
  set N := max N1 N2 with hN
  have d : Tendsto (fun n => ∫ φ, aver (a n) (fun y => -lap u y + m * q (y 3) * u y) φ * aver (a n) h φ ∂(σ n : Measure (Site → ℝ)) - ∫ ω, F'.lin (a n) (smc_w3 F' H (a n)) ω * F'.lin (a n) (smc_w3 F' H' (a n)) ω ∂V.muV F' Pv (a n) (t n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
    filter_upwards [ha'.eventually (V.lat_near_pot B Pv hb' eν hq (show 0 < ε / 2 / (1 + N ^ 2) by positivity))] with n hn
    have kJ : HasCompactSupport fun y => -lap u y + m * q (y 3) * u y := by
      refine HasCompactSupport.add ?_ ku.mul_left
      exact (lap_cpt ku).neg
    have := (hn (t n) (t0 n) (M n) (fun y => q (y 3)) (fun y => by show _ = -(-M n) * q (y 3); ring) (σ n) (hσ n) H H' N (fun p => (hN1 p).trans (le_max_left _ _)) (fun p => (hN2 p).trans (le_max_right _ _))
      _ h kJ kh hJ fun y => (hH' y).symm).2
    rw [Real.dist_eq, sub_zero]
    refine this.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg N]
  have := d.add T
  rw [zero_add] at this
  exact this.congr fun n => by ring

end RealTime.AdsM
