import RealTime.SoftPk
import RealTime.SoftLe
import RealTime.MassStatement
/-!
# Soft walls, for every scale that is asymptotic to the one of the tori
-/
set_option linter.unusedVariables false
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.Soft
open Rg RealTime.Mass DSTriviality DSTriviality.Flat

open Classical in
/-- **One potential**, for every scale that is asymptotic to the one of the tori. -/
theorem soft_one' {F : sm_Fam} {b : ℝ} (hb : Critical (phiSpin (F.l / 4) b) 1) (eν : F.νc = 2 * b - 8) (hq : 12 ≤ F.pw) (HF : ∀ Pv : Soft.V.Prof, ∃ C₁, sm_Base { F with Ct := C₁ } ∧ Soft.V.BaseV { F with Ct := C₁ } Pv) {V : (Fin 4 → ℝ) → ℝ}
    (sV : ContDiff ℝ (⊤ : ℕ∞) V) (cV : HasCompactSupport V) (V0 : ∀ y, 0 ≤ V y) {a : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} {Zs : ℝ → ℝ} (z0 : ∀ a, 0 ≤ Zs a) (hZ : Tendsto (fun a => Zs a * F.ra a / F.zs a) (𝓝[>] 0) (𝓝 1)) (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0))
    (hσ : ∀ n, StateK (phiSpin (F.l / 4) b) (potK (a n) (Zs (a n)) V) (σ n)) {J h u : (Fin 4 → ℝ) → ℝ} (cJ : Continuous J) (kJ : HasCompactSupport J) (ch : Continuous h) (kh : HasCompactSupport h) (e : Solves V J u) :
    Tendsto (fun n => ∫ φ, aver (a n) J φ * aver (a n) h φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (F.r * ∫ x, h x * u x)) := by
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  obtain ⟨v, sv, hv, v0⟩ := lift_smooth sV cV 2
  obtain ⟨M, M1, hM⟩ := bdS sv
  have M0 : 0 < M := by linarith
  have cp : HasCompactSupport fun y => v (stereo y) / M := by
    refine cV.mono fun y hy k => hy ?_
    have q := hv y
    rw [k] at q
    have := (mul_eq_zero.1 q).resolve_left (pow_pos (S4.W_pos y) 2).ne'
    dsimp only
    rw [this, zero_div]
  set Pv : Soft.V.Prof := ⟨fun x => v x / M, sv.div_const M, fun p => div_nonneg (v0 V0 p) M0.le, fun p => by rw [div_le_one M0]; exact (le_abs_self _).trans (hM p), cp, M + 1, by linarith⟩ with hP
  obtain ⟨C₁, B, BN⟩ := HF Pv
  set F' : sm_Fam := { F with Ct := C₁ } with hF'
  have hb' : Critical (phiSpin (F'.l / 4) b) 1 := hb
  obtain ⟨J', hJ'⟩ := lift_test ⟨⟨J, cJ⟩, kJ⟩
  obtain ⟨H', hH'⟩ := lift_test ⟨⟨h, ch⟩, kh⟩
  have hJ' : ∀ y, S4.W y ^ 3 * J' (S4.sp y) = J y := hJ'
  have hH' : ∀ y, S4.W y ^ 3 * H' (S4.sp y) = h y := hH'
  have L : Lifted V J (S4.res v sv.continuous) J' := ⟨hv, hJ'⟩
  obtain ⟨G, hG, uG⟩ := of_flat L cJ kJ sV.continuous cV e
  set t : ℕ → ℝ := fun n => -M * Zs (a n) with ht
  have ev := ha'.eventually (sm_ev B)
  have zz : ∀ᶠ n in atTop, 0 < F'.zs (a n) ∧ 0 < F'.ra (a n) := ev.mono fun n ev => ⟨ev.2.2.2.2.1, by linarith [ev.2.2.1]⟩
  have t0 : ∀ᶠ n in atTop, t n ≤ 0 := Eventually.of_forall fun n => by
    simp only [ht]; nlinarith [mul_nonneg M0.le (z0 (a n))]
  have hτ : Tendsto (fun n => F'.tau (a n) (t n)) atTop (𝓝 (-M / 2)) := by
    have := (hZ.comp ha').const_mul (-M / 2)
    rw [mul_one] at this
    refine this.congr fun n => ?_
    show -M / 2 * (Zs (a n) * F.ra (a n) / F.zs (a n)) = F.ra (a n) * t n / (2 * F.zs (a n))
    simp only [ht]
    ring
  have T := Soft.V.tor_cont' (H := H') B BN (τ := -M / 2) (by linarith) (by show -(M + 1) < 2 * (-M / 2); linarith) sv (fun p => by show v p = -2 * (-M / 2) * (v p / M); field_simp) hG a0 ha t0 hτ
  have er : ∫ p : S4, H' p * G p ∂area = ∫ x, h x * u x := by
    rw [S4.area_chart (h := fun p : S4 => H' p * G p) (H'.continuous.mul G.continuous).measurable]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [← hH', uG]; ring
  rw [er] at T
  have T : Tendsto (fun n => Soft.V.TT2 F' Pv (a n) (t n) (S4.hc J') (S4.hc H')) atTop (𝓝 (F.r * ∫ x, h x * u x)) := T
  set N := max ‖J'‖ ‖H'‖ with hN
  have d : Tendsto (fun n => ∫ φ, aver (a n) J φ * aver (a n) h φ ∂(σ n : Measure (Site → ℝ)) - Soft.V.TT2 F' Pv (a n) (t n) (S4.hc J') (S4.hc H')) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
    filter_upwards [ha'.eventually (Soft.V.lat_near_pot B Pv hb' eν hq (show 0 < ε / 2 / (1 + N ^ 2) by positivity)), t0] with n hn t0
    have := (hn (t n) t0 (Zs (a n)) V (fun y => by
      have h2 : S4.W y ^ 2 * v (stereo y) = V y := hv y
      have h3 : conf y = S4.W y := rfl
      show _ = -(-M * _) * (conf y ^ 2 * (v (stereo y) / M))
      rw [← h2, h3]; field_simp) (σ n) (hσ n) (S4.hc J') (S4.hc H') N (fun p => by rw [S4.hc_sph]; exact (J'.norm_coe_le_norm p).trans (le_max_left _ _)) (fun p => by rw [S4.hc_sph]; exact (H'.norm_coe_le_norm p).trans (le_max_right _ _))
      J h kJ kh (fun y => by rw [S4.hc_sph]; exact (hJ' y).symm) fun y => by rw [S4.hc_sph]; exact (hH' y).symm).2
    rw [Real.dist_eq, sub_zero]
    refine this.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg N]
  have := d.add T
  rw [zero_add] at this
  exact this.congr fun n => by ring


/-- **The law for all potentials with a given scale.** -/
theorem soft_at {F : sm_Fam} {b r : ℝ} (l0' : 0 < F.l) (hb : Critical (phiSpin (F.l / 4) b) 1) (eν : F.νc = 2 * b - 8) (hq : 12 ≤ F.pw) (HF : ∀ Pv : Soft.V.Prof, ∃ C₁, sm_Base { F with Ct := C₁ } ∧ Soft.V.BaseV { F with Ct := C₁ } Pv)
    (r0 : 0 < r) (er' : F.r = r) (near : Scale.SphereNearAll (phiSpin (F.l / 4) b) r siteK) {Zs : ℝ → ℝ} (z0 : ∀ a, 0 ≤ Zs a) (hZ : Tendsto (fun a => Zs a * F.ra a / F.zs a) (𝓝[>] 0) (𝓝 1)) (third : Mass.OneThird Zs) : SoftLawAt F.l b r Zs := by
  have g4 : 0 < F.l / 4 := by positivity
  have two : ∀ V : (Fin 4 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) V → HasCompactSupport V → (∀ y, 0 ≤ V y) →
    ∀ (a : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, StateK (phiSpin (F.l / 4) b) (potK (a n) (Zs (a n)) V) (σ n)) →
    ∀ J h u : (Fin 4 → ℝ) → ℝ, Continuous J → HasCompactSupport J → Continuous h → HasCompactSupport h → Solves V J u →
      Tendsto (fun n => ∫ φ, aver (a n) J φ * aver (a n) h φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * ∫ x, h x * u x)) := fun V sV cV V0 a σ a0 ha hσ J h u cJ kJ ch kh e => by
    have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
    rw [← er']
    exact soft_one' hb eν hq HF sV cV V0 z0 hZ a0 ha hσ cJ kJ ch kh e
  refine ⟨third, fun V J sV cV V0 cJ kJ => ?_, fun V F _ sF cF => solves_classical sF cF, fun a m V m0 V0 => pot_exist g4 a m m0 V0, two, fun V sV cV V0 a σ a0 ha hσ J u cJ kJ e => ?_⟩
  · obtain ⟨v, sv, hv, v0⟩ := lift_smooth sV cV 2
    obtain ⟨J', hJ'⟩ := lift_test ⟨⟨J, cJ⟩, kJ⟩
    have L : Lifted V J (S4.res v sv.continuous) J' := ⟨hv, hJ'⟩
    obtain ⟨G, hG, un⟩ := sph_sol (v := S4.res v sv.continuous) (v0 V0) J'
    refine ⟨_, flat_of L hG, fun u hu => ?_⟩
    obtain ⟨G', hG', uG⟩ := of_flat L cJ kJ sV.continuous cV hu
    rw [un G' hG'] at uG
    exact funext uG
  · have z0 : ∀ n, 0 ≤ Zs (a n) := fun n => z0 _
    have tw := two V sV cV V0 a σ a0 ha hσ J J u cJ kJ cJ kJ e
    exact soft_gauss (l := F.l) l0' hb r0 near V0 a0 ha z0 hσ cJ kJ tw

end RealTime.Soft
