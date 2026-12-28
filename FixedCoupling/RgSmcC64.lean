import FixedCoupling.RgSmcC61
import FixedCoupling.RgSmcC56
/-!
# The other modes, part C64: Wick's rule along sequences
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam}

lemma smc_Ilim (B : sm_Base F) {H G : R5 → ℝ} (hH : Continuous H) (hG : Continuous G) {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => F.I (a n) fun y => smc_w3 F H (a n) y * (F.Om (a n) y * G (stereo (bx_torY (a n) y)))) atTop (𝓝 (∫ p : S4, H p * G p ∂area)) := by
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  have hn : Tendsto (fun n => a n * ((F.L ^ F.N (a n) : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (sm_LL.comp ha')
    filter_upwards [ha'.eventually B.side, ha'.eventually (smb_sz B)] with n h Z
    have l1 := Z.l1
    have : bx_LL (a n) ≤ bx_LL (a n) ^ (F.pw + 3) := le_self_pow₀ (by linarith) (by omega)
    have e : F.side (a n) = a n * ((F.L ^ F.N (a n) : ℕ) : ℝ) := by unfold sm_Fam.side; push_cast; rfl
    rw [← e]; exact this.trans h.1
  have h := smc_riem (Φ := fun x => H x * G x) (hH.mul hG) (n := fun m => F.L ^ F.N (a m)) a0 ha hn
  refine h.congr fun n => ?_
  unfold sm_Fam.I
  congr 1
  refine sum_congr rfl fun y _ => ?_
  change F.Om (a n) y ^ 4 * _ = _
  unfold smc_w3 sm_Fam.O3; ring

lemma smc_bz {f g : ℕ → ℝ} {M : ℝ} (hf : Tendsto f atTop (𝓝 0)) (hg : ∀ᶠ n in atTop, |g n| ≤ M) : Tendsto (fun n => f n * g n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => |f n| * M) atTop (𝓝 0) := by simpa using hf.abs.mul_const M
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hg] with n h
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem smc_seq {ι : Type*} [Fintype ι] [DecidableEq ι] (B : sm_Base F) (D : sm_Dict F) (HLP : sm_LPex F) {K : ℝ} (K0 : 0 < K) (H : smc_HK F K) {G h0 : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {κ : ℝ} (e : ∀ p : S4, h0 p = -sphLap G p + (2 - κ) * G p) (hh : ContDiff ℝ (⊤ : ℕ∞) h0)
    {Hf : ι → R5 → ℝ} (hH : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Hf j)) (i : ℕ) (hn : Fintype.card ι ≤ 2 * i + 1) {a t : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (hP : ∀ᶠ n in atTop, F.Path K (a n) (t n))
    {s : ι → ℕ → ℝ} (hs : ∀ᶠ n in atTop, ∀ j, |s j n| ≤ 1) (hE : ∀ j, ∃ M, ∀ᶠ n in atTop, smc_E F (a n) (t n) i (fun z => a n ^ 3 * (s j n * smc_w3 F (Hf j) (a n) z)) ≤ M)
    (hE0 : ∃ M, ∀ᶠ n in atTop, smc_E F (a n) (t n) i (fun z => a n ^ 3 * smc_w3 F h0 (a n) z) ≤ M) (hEG : ∃ M, ∀ᶠ n in atTop, smc_E F (a n) (t n) i (fun z => a n ^ 3 * smc_w3 F G (a n) z) ≤ M)
    (hτ : Tendsto (fun n => 2 * F.tau (a n) (t n)) atTop (𝓝 κ)) {Lm : ι → ℝ} (hL : ∀ j, Tendsto (s j) atTop (𝓝 (Lm j))) :
    Tendsto (fun n => ∫ ω, (∏ j, s j n * F.lin (a n) (smc_w3 F (Hf j) (a n)) ω) * F.lin (a n) (smc_w3 F h0 (a n)) ω ∂F.mu (a n) (t n)
      - F.r * ∑ j, (Lm j * ∫ p : S4, Hf j p * G p ∂area) * ∫ ω, ∏ l ∈ univ.erase j, s l n * F.lin (a n) (smc_w3 F (Hf l) (a n)) ω ∂F.mu (a n) (t n)) atTop (𝓝 0) := by
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  obtain ⟨HD, _, _, _, _, Hd, _, _, _⟩ := id H
  obtain ⟨K0', k', _, hY⟩ := smc_Yy_ev B D HD Hd
  choose cj cj0 hcj using fun j => smc_slH (hH j) F K0' k'
  set c := ∑ j, cj j with hc
  have c0 : 0 ≤ c := sum_nonneg fun j _ => cj0 j
  obtain ⟨k, hA⟩ := smb_at_ev B D
  choose Mj hMj using hE
  obtain ⟨M0, hM0⟩ := hE0
  obtain ⟨MG, hMG⟩ := hEG
  set N := Fintype.card ι with hN
  let f : ι → (n : ℕ) → F.Site (a n) → ℝ := fun j n y => s j n * smc_w3 F (Hf j) (a n) y
  set BM := 1 + ∑ j, Mj j with hBM
  have hBB : ∀ᶠ n in atTop, smc_BB F (a n) (t n) i (fun j => f j n) ≤ BM := by
    filter_upwards [eventually_all.2 hMj] with n h
    unfold smc_BB; rw [hBM]
    have := sum_le_sum fun j (_ : j ∈ univ) => h j
    linarith
  have hsl : ∀ᶠ n in atTop, ∀ j, smc_slo F (a n) c (f j n) := by
    filter_upwards [ha'.eventually (hY 1 le_rfl), hP, hs] with n h1 h2 h3 j
    exact smc_sl_mono (smc_sl_smul (hcj j (h1 _ h2)) (h3 j)) (single_le_sum (f := cj) (fun j _ => cj0 j) (mem_univ j)) (a0 n)
  -- the forms
  set ρ : ℕ → ℝ := fun n => √(F.ra (a n)) with hρ
  have hr : Tendsto ρ atTop (𝓝 √F.r) := (Real.continuous_sqrt.tendsto _).comp (B.ra.comp ha')
  have r0 : 0 < F.r := by linarith [B.r0.1]
  have hρ0 : ∀ᶠ n in atTop, 0 < ρ n := hr.eventually (Ioi_mem_nhds (Real.sqrt_pos.2 r0))
  set T0 : ℕ → ℝ := fun n => ∫ ω, (∏ j, smc_ys F (a n) (f j n) ω) * smc_ys F (a n) (smc_w3 F h0 (a n)) ω ∂F.mu (a n) (t n) with hT0
  set J : ι → ℕ → ℝ := fun j n => ∫ ω, ∏ l ∈ univ.erase j, smc_ys F (a n) (f l n) ω ∂F.mu (a n) (t n) with hJ
  set I0 : ι → ℕ → ℝ := fun j n => F.I (a n) fun y => f j n y * (F.Om (a n) y * G (stereo (bx_torY (a n) y))) with hI0
  have hI : ∀ j, Tendsto (I0 j) atTop (𝓝 (Lm j * ∫ p : S4, Hf j p * G p ∂area)) := fun j => by
    refine ((hL j).mul (smc_Ilim B (hH j).continuous hG.continuous a0 ha)).congr fun n => ?_
    rw [hI0]; unfold sm_Fam.I; simp only [f]
    rw [← mul_assoc, mul_comm (s j n), mul_assoc, mul_sum]; congr 1; exact sum_congr rfl fun y _ => by ring
  have hJb : ∀ j, ∀ᶠ n in atTop, |J j n| ≤ 2 * BM := fun j => by
    filter_upwards [ha'.eventually (smc_tPs (ι := ι) B D HD Hd i (hn.trans (by omega)) c0 one_pos (univ.erase j)), ha'.eventually hA, hP, hsl, hBB] with n h1 h2 h3 h4 h5
    have q1 := h1 _ h3 (fun j => f j n) h4
    have q2 := smc_prodB (h2 _ h3.1) i (fun j => f j n) (univ.erase j) ((card_le_univ _).trans (by omega))
    rw [one_mul] at q1
    rw [abs_le] at q1 q2 ⊢
    constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
  have hu : Tendsto (fun n => T0 n - ∑ j, I0 j n * J j n) atTop (𝓝 0) := by
    set Q := |BM + M0 + MG| + 1 with hQ
    have Q0 : 0 < Q := by positivity
    rw [Metric.tendsto_nhds]
    intro ε ε0
    have t1 : ∀ᶠ n in atTop, |2 * F.tau (a n) (t n) - κ| ≤ ε / (4 * Q) := by
      have := (hτ.sub_const κ).abs
      rw [sub_self, abs_zero] at this
      exact (this.eventually (Iio_mem_nhds (show 0 < ε / (4 * Q) by positivity))).mono fun n h => le_of_lt h
    filter_upwards [t1, ha'.eventually (smc_fiw (ι := ι) B D HLP K0 H hG e hh c0 i hn (show 0 < ε / (4 * Q) by positivity)), hP, hsl, hBB, hM0, hMG] with n h1 h2 h3 h4 h5 h6 h7
    rw [Real.dist_eq, sub_zero]
    refine (h2 _ h3 (fun j => f j n) h4).trans_lt ?_
    have E0 := smc_E1 (F := F) (a := a n) (t := t n) i fun z => a n ^ 3 * smc_w3 F h0 (a n) z
    have EG := smc_E1 (F := F) (a := a n) (t := t n) i fun z => a n ^ 3 * smc_w3 F G (a n) z
    have B1 := smc_BB1 (F := F) (a := a n) (t := t n) (fun j => f j n) i
    have b := le_abs_self (BM + M0 + MG)
    calc _ ≤ (ε / (4 * Q) + ε / (4 * Q)) * Q := mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = ε / 2 := by field_simp; norm_num
      _ < ε := by linarith
  have hc1 : ∀ j, Tendsto (fun n => (ρ n ^ (N + 1) * I0 j n - F.r * (Lm j * ∫ p : S4, Hf j p * G p ∂area) * ρ n ^ (N - 1)) * J j n) atTop (𝓝 0) := fun j => by
    refine smc_bz ?_ (hJb j)
    have h := ((hr.pow (N + 1)).mul (hI j)).sub ((hr.pow (N - 1)).const_mul (F.r * (Lm j * ∫ p : S4, Hf j p * G p ∂area)))
    have N1 : 1 ≤ N := Fintype.card_pos_iff.2 ⟨j⟩
    have z : √F.r ^ (N + 1) * (Lm j * ∫ p : S4, Hf j p * G p ∂area) - F.r * (Lm j * ∫ p : S4, Hf j p * G p ∂area) * √F.r ^ (N - 1) = 0 := by
      have : √F.r ^ (N + 1) = F.r * √F.r ^ (N - 1) := by
        rw [show N + 1 = 2 + (N - 1) by omega, pow_add, Real.sq_sqrt r0.le]
      rw [this]; ring
    rwa [z] at h
  have tot := ((((hr.pow (N + 1)).mul hu)).add (tendsto_finsetSum univ fun j _ => hc1 j))
  simp only [mul_zero, sum_const_zero, add_zero] at tot
  refine tot.congr' ?_
  filter_upwards [hρ0] with n h
  have ly : ∀ (j : ι) ω, s j n * F.lin (a n) (smc_w3 F (Hf j) (a n)) ω = ρ n * smc_ys F (a n) (f j n) ω := fun j ω => by
    have : F.lin (a n) (f j n) ω = s j n * F.lin (a n) (smc_w3 F (Hf j) (a n)) ω := by
      unfold sm_Fam.lin; simp only [f, mul_sum]; exact sum_congr rfl fun y _ => by ring
    unfold smc_ys; rw [this, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
  have l0 : ∀ ω, F.lin (a n) (smc_w3 F h0 (a n)) ω = ρ n * smc_ys F (a n) (smc_w3 F h0 (a n)) ω := fun ω => by
    unfold smc_ys; rw [← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
  have p1 : ∫ ω, (∏ j, s j n * F.lin (a n) (smc_w3 F (Hf j) (a n)) ω) * F.lin (a n) (smc_w3 F h0 (a n)) ω ∂F.mu (a n) (t n) = ρ n ^ (N + 1) * T0 n := by
    rw [hT0, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    simp only [ly, prod_mul_distrib, prod_const, card_univ]; rw [l0, ← hN]; ring
  have p2 : ∀ j, ∫ ω, ∏ l ∈ univ.erase j, s l n * F.lin (a n) (smc_w3 F (Hf l) (a n)) ω ∂F.mu (a n) (t n) = ρ n ^ (N - 1) * J j n := fun j => by
    rw [hJ, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    simp only [ly, prod_mul_distrib, prod_const]; rw [card_erase_of_mem (mem_univ j), card_univ]
  rw [p1]; simp only [p2]
  rw [mul_sub, mul_sum, mul_sum]
  have : ∑ j, (ρ n ^ (N + 1) * I0 j n - F.r * (Lm j * ∫ p : S4, Hf j p * G p ∂area) * ρ n ^ (N - 1)) * J j n = ∑ j, ρ n ^ (N + 1) * (I0 j n * J j n) - ∑ j, F.r * ((Lm j * ∫ p : S4, Hf j p * G p ∂area) * (ρ n ^ (N - 1) * J j n)) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [this]; ring
end Rg
