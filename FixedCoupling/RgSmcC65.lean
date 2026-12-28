import FixedCoupling.RgSmcC39
import FixedCoupling.RgSmcC63
import FixedCoupling.RgSmcC64
/-!
# P8: the other modes (`sm_M0`) and the bound M1 (`sm_M1`): `Rg.smc_P8 : sm_P8`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam}

lemma smc_fld (F : sm_Fam) (a t : ℝ) (h : C(S4, ℝ)) {H : R5 → ℝ} (e : ∀ p : S4, h p = H p) (ω : F.Fld a) : ((F.T 0).sys F.l F.νc a t).fld h ω = F.lin a (smc_w3 F H a) ω := by
  change bx_tfld a h ω = _
  unfold bx_tfld sm_Fam.lin smc_w3
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [e]; rfl

lemma smc_2 {f : R5 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ 2 f := by first | exact_mod_cast contDiff_infty.1 h 2 | exact h.of_le (by norm_num) | exact h.of_le (by simp)

/-- The law of the spins as a system. -/
lemma smc_int {a t : ℝ} (Φ : F.Fld a → ℝ) (Ψ : ((F.T 0).sys F.l F.νc a t).Ω → ℝ) (h : ∀ ω : F.Fld a, Φ ω = Ψ ω) : ∫ ω, Φ ω ∂F.mu a t = ∫ o, Ψ o ∂((F.T 0).sys F.l F.νc a t).P :=
  integral_congr_ae (μ := F.mu a t) (Eventually.of_forall h)

/-- `-Δ G = H`, both of mean zero. -/
lemma smc_mz {H : R5 → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) (m : ∫ p : S4, H p ∂area = 0) : ∃ G : R5 → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ ∫ p : S4, G p ∂area = 0 ∧ ∀ p : S4, H p = -sphLap G p := by
  obtain ⟨G, hG, c, hc⟩ := DSTriviality.S4.lap_onto (n := (⊤ : ℕ∞)) le_top hH
  have G2 := smc_2 hG
  have ap := DSTriviality.S4.area_pos
  have c0 : c = 0 := by
    have h1 : Continuous fun p : S4 => sphLap G p := DSTriviality.S4.lap_cont G2
    have i1 : Integrable (fun p : S4 => -sphLap G p) area := h1.neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have := m
    simp only [hc] at this
    rw [integral_add i1 (integrable_const _), lap_mean G2, integral_const, smul_eq_mul, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left ap.ne'
  set d := (∫ p : S4, G p ∂area) / area.real Set.univ with hd
  refine ⟨fun x => G x + -d, hG.add contDiff_const, ?_, fun p => ?_⟩
  · have i1 : Integrable (fun p : S4 => G p) area := (hG.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add i1 (integrable_const _), integral_const, smul_eq_mul, hd]; field_simp; ring
  · rw [lap_add G2 contDiff_const, lap_const, hc p, c0]; ring

set_option maxHeartbeats 3000000 in
theorem smc_M1 (B : sm_Base F) (D : sm_Dict F) (HLP : sm_LPex F) (H : smc_HK F 1) : sm_M1 F := by
  intro τ τ1 h₀ hh₀ k h hh a t a0 ha ht hτ hS
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  have τ0 : 0 ≤ τ := by
    refine ge_of_tendsto hτ ?_
    filter_upwards [ha'.eventually (smb_ok B)] with n O
    have O := O (t n) (ht n)
    have := O.r1; have := O.z0; have := ht n
    change 0 ≤ F.ra (a n) * t n / (2 * F.zs (a n)); positivity
  have hP : ∀ᶠ n in atTop, F.Path 1 (a n) (t n) := by
    filter_upwards [ha'.eventually (smb_ok B), hS, hτ.eventually (Iio_mem_nhds (show τ < 3 / 2 by linarith))] with n O hs h1
    have O := O (t n) (ht n)
    have z := O.z0
    refine ⟨⟨ht n, ?_⟩, ?_⟩
    · have h1 : F.ra (a n) * t n / (2 * F.zs (a n)) < 3 / 2 := h1
      rw [div_lt_iff₀ (by positivity)] at h1; linarith
    · rw [one_mul, Real.sqrt_eq_rpow]
      exact hs.trans (Real.rpow_le_rpow_of_exponent_le O.l0 (by norm_num))
  obtain ⟨CS, hCS⟩ := (smc_mss B D one_pos H.2.2.2.2.2.2.2.2).2 ((1 - τ) / 2) (by linarith)
  have hS2 : ∀ᶠ n in atTop, F.S (a n) (t n) ≤ CS := by
    filter_upwards [ha'.eventually hCS, hP, hτ.eventually (Iio_mem_nhds (show τ < τ + (1 - τ) / 2 by linarith))] with n h1 h2 h3
    have h3 : F.tau (a n) (t n) < τ + (1 - τ) / 2 := h3
    exact h1 _ h2 (by linarith)
  obtain ⟨H0, sH0, eH0⟩ := hh₀
  choose Hj sHj eHj using hh
  have M0 : 0 < 2 * (1 - τ) := by linarith
  have M2 : 2 * (1 - τ) ≤ 2 := by linarith
  obtain ⟨G, sG, eG⟩ := smc_reso M0 M2 sH0
  choose Gj sGj eGj using fun j => smc_reso M0 M2 (sHj j)
  have EE : ∀ g : R5 → ℝ, Continuous g → ∃ M, ∀ᶠ n in atTop, smc_E F (a n) (t n) k (fun z => a n ^ 3 * smc_w3 F g (a n) z) ≤ M := fun g hg => by
    obtain ⟨C, C0, hC⟩ := smc_w3b (F := F) hg
    obtain ⟨M, hM⟩ := smc_ES B D k C (1 + CS)
    refine ⟨M, ?_⟩
    filter_upwards [ha'.eventually hM, hP, hS2] with n h1 h2 h3
    exact h1 _ h2.1 1 _ zero_le_one (fun y => by rw [one_mul]; exact (hC (a n) y).1) (by linarith)
  have m := smc_seq (ι := Fin k) B D HLP one_pos H sG (κ := 2 * τ) (h0 := H0) (fun p => by rw [eG p]; ring) sH0 sHj k (by rw [Fintype.card_fin]; omega) a0 ha hP (s := fun _ _ => 1)
    (Eventually.of_forall fun n j => by simp) (fun j => by simpa only [one_mul] using EE _ (sHj j).continuous) (EE _ sH0.continuous) (EE _ sG.continuous) (hτ.const_mul 2) (Lm := fun _ => 1) fun j => tendsto_const_nhds
  refine m.congr fun n => ?_
  have sb : ∀ j, sh_soboB (2 * (1 - τ)) h₀ (h j) = 1 * ∫ p : S4, Hj j p * G p ∂area := fun j => by
    rw [smc_sob M0.le (smc_2 sG) (smc_2 (sGj j)) (fun p => by rw [eH0 p]; exact eG p) (fun p => by rw [eHj j p]; exact eGj j p), one_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => by dsimp only; rw [eHj j p, mul_comm])
  refine congrArg₂ (· - ·) (smc_int _ _ fun ω => ?_) (congrArg (F.r * ·) (sum_congr rfl fun j _ => congrArg₂ (· * ·) (sb j).symm (smc_int _ _ fun ω => ?_)))
  · dsimp only
    rw [smc_fld F (a n) (t n) h₀ eH0, mul_comm]
    exact congrArg _ (prod_congr rfl fun j _ => by rw [one_mul]; exact (smc_fld F (a n) (t n) (h j) (eHj j) ω).symm)
  · exact prod_congr rfl fun j _ => by rw [one_mul]; exact (smc_fld F (a n) (t n) (h j) (eHj j) ω).symm

end Rg
