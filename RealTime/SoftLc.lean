import RealTime.SoftLa
import RealTime.SoftLb
/-!
# The limit on the torus for continuous functions
-/
set_option linter.unusedVariables false
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.Soft.V
open Rg RealTime.Mass DSTriviality DSTriviality.S4

/-- The two-point function on the torus. -/
noncomputable def TT2 (F : sm_Fam) (Pv : Prof) (a t : ℝ) (A A' : R5 → ℝ) : ℝ := ∫ ω, F.lin a (smc_w3 F A a) ω * F.lin a (smc_w3 F A' a) ω ∂muV F Pv a t

lemma TT2_sub {F : sm_Fam} (B : sm_Base F) (Pv : Prof) (a t : ℝ) (A A' C C' : R5 → ℝ) : TT2 F Pv a t A A' - TT2 F Pv a t C C' = TT2 F Pv a t (fun x => A x - C x) A' + TT2 F Pv a t C fun x => A' x - C' x := by
  unfold TT2
  rw [← tor_sum B, ← tor_sum B, ← tor_sum B, ← tor_sum B, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z' _ => by ring

/-- **The limit for continuous functions.** -/
theorem tor_cont {F : sm_Fam} {Pv : Prof} (B : sm_Base F) (BN : BaseV F Pv) {τ : ℝ} (τ0 : τ ≤ 0) (τ1 : -Pv.Λ ≤ 2 * τ) {v : R5 → ℝ} (sv : ContDiff ℝ (⊤ : ℕ∞) v) (hv : ∀ p : S4, v p = -2 * τ * Pv.f p) {J H G : C(S4, ℝ)} (e : G = grC (J - res v sv.continuous * G))
    {a t : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ᶠ n in atTop, t n ≤ 0) (hτ : ∀ᶠ n in atTop, F.tau (a n) (t n) = τ) :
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
  have L := tor_bil B BN sG sJ sH (τ := τ) (fun p => by rw [hJ, hv]; ring) a0 ha τ0 τ1 hτ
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
end RealTime.Soft.V
