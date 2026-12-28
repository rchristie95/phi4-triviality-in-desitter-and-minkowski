import FixedCoupling.RgSmcC60
/-!
# The other modes, part C61: Wick's rule for forms of the spins : `smc_fiw`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

lemma smc_BBsub {ι : Type*} [Fintype ι] (T : Finset ι) (f : ι → F.Site a → ℝ) (i : ℕ) : smc_BB F a t i (fun j : T => f j) ≤ smc_BB F a t i f := by
  unfold smc_BB
  have h0 : ∀ j, 0 ≤ smc_E F a t i fun z => a ^ 3 * f j z := fun j => by linarith [smc_E1 (F := F) (a := a) (t := t) i fun z => a ^ 3 * f j z]
  have := sum_coe_sort T fun j => smc_E F a t i fun z => a ^ 3 * f j z
  rw [this]
  linarith [sum_le_sum_of_subset_of_nonneg (subset_univ T) fun j _ _ => h0 j]

/-- Partial products. -/
theorem smc_tPs {ι : Type*} [Fintype ι] [DecidableEq ι] (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HD : sm_D F K) (Hd : sm_dec F K) (i : ℕ) (hn : Fintype.card ι ≤ 2 * i + 2) {c : ℝ} (c0 : 0 ≤ c) {ε : ℝ} (ε0 : 0 < ε) (T : Finset ι) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → ∀ f : ι → F.Site a → ℝ, (∀ j, smc_slo F a c (f j)) →
    |∫ χ, ∏ j ∈ T, F.lin a (f j) χ ∂F.law a t - ∫ ω, ∏ j ∈ T, smc_ys F a (f j) ω ∂F.mu a t| ≤ ε * smc_BB F a t i f := by
  filter_upwards [smc_tP (ι := T) B D HD Hd i (by rw [Fintype.card_coe]; exact (card_le_univ T).trans hn) c0 ε0] with a h t ht f hf
  have h := h t ht (fun j => f j) fun j => hf j
  have e1 : ∀ χ : F.Fld a, ∏ j : T, F.lin a (f j) χ = ∏ j ∈ T, F.lin a (f j) χ := fun χ => prod_coe_sort T fun j => F.lin a (f j) χ
  have e2 : ∀ χ : F.Fld a, ∏ j : T, smc_ys F a (f j) χ = ∏ j ∈ T, smc_ys F a (f j) χ := fun χ => prod_coe_sort T fun j => smc_ys F a (f j) χ
  simp only [e1, e2] at h
  exact h.trans (mul_le_mul_of_nonneg_left (smc_BBsub T f i) ε0.le)

lemma smc_Ibd (B : sm_Base F) {G : R5 → ℝ} (hG : Continuous G) {Cf : ℝ} (Cf0 : 0 ≤ Cf) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ f : F.Site a → ℝ, (∀ y, |f y| ≤ Cf * F.O3 a y) → |F.I a fun y => f y * (F.Om a y * G (stereo (bx_torY a y)))| ≤ C := by
  obtain ⟨Cg, Cg0, hg0⟩ := smc_w3b (F := F) hG
  refine ⟨Cf * (2 * Cg) * 40000, by positivity, ?_⟩
  filter_upwards [smb_sz B, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a Z a1 f hf
  have a0 := Z.a0
  have O34 := smb_O3_sum (F := F) a0 a1.2.le
  rw [le_div_iff₀ (by positivity)] at O34
  unfold sm_Fam.I
  rw [abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ a ^ 4 * ∑ y : F.Site a, Cf * (2 * Cg) * F.O3 a y := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)) (by positivity)
        have o3 := smb_O3_pos y; have o := smb_Om_pos y; have o2 := smb_Om2 y
        rw [abs_mul, abs_mul, abs_of_pos o]
        calc _ ≤ Cf * F.O3 a y * (2 * Cg) := mul_le_mul (hf y) (mul_le_mul o2 (hg0 a y).2 (abs_nonneg _) (by norm_num)) (by positivity) (by positivity)
          _ = _ := by ring
    _ = Cf * (2 * Cg) * ((∑ y : F.Site a, F.O3 a y) * a ^ 4) := by rw [← mul_sum]; ring
    _ ≤ _ := by gcongr

/-- **Wick's rule for forms of the spins**, with the last term as an error. -/
theorem smc_fiw {ι : Type*} [Fintype ι] [DecidableEq ι] (B : sm_Base F) (D : sm_Dict F) (HLP : sm_LPex F) {K : ℝ} (K0 : 0 < K) (H : smc_HK F K) {G h0 : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {κ : ℝ} (e : ∀ p : S4, h0 p = -sphLap G p + (2 - κ) * G p) (hh : ContDiff ℝ (⊤ : ℕ∞) h0)
    {c : ℝ} (c0 : 0 ≤ c) (i : ℕ) (hn : Fintype.card ι ≤ 2 * i + 1) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t →
    ∀ f : ι → F.Site a → ℝ, (∀ j, smc_slo F a c (f j)) →
      |∫ ω, (∏ j, smc_ys F a (f j) ω) * smc_ys F a (smc_w3 F h0 a) ω ∂F.mu a t - ∑ j, (F.I a fun y => f j y * (F.Om a y * G (stereo (bx_torY a y)))) * ∫ ω, ∏ l ∈ univ.erase j, smc_ys F a (f l) ω ∂F.mu a t|
        ≤ (ε + |2 * F.tau a t - κ|) * (smc_BB F a t i f + smc_E F a t i (fun z => a ^ 3 * smc_w3 F h0 a z) + smc_E F a t i (fun z => a ^ 3 * smc_w3 F G a z)) := by
  have H' := H
  obtain ⟨HD, _, _, _, _, Hd, _, _, _⟩ := H'
  obtain ⟨K0', k', _, hY⟩ := smc_Yy_ev B D HD Hd
  obtain ⟨c1, c10, hc1⟩ := smc_slH hh F K0' k'
  obtain ⟨CI, CI0, hI⟩ := smc_Ibd B hG.continuous c0
  obtain ⟨k, hA⟩ := smb_at_ev B D
  set n := Fintype.card ι with hnd
  have ht2 := eventually_all.2 fun j : ι => smc_tPs (ι := ι) B D HD Hd i (hn.trans (by omega)) c0 (show 0 < ε / (3 * (n * CI + 1)) by positivity) (univ.erase j)
  have oc : Fintype.card (Option ι) ≤ 2 * i + 2 := by rw [Fintype.card_option]; omega
  filter_upwards [hY 1 le_rfl, hI, hA, ht2, smc_tP (ι := Option ι) B D HD Hd i oc (c := c + c1) (by positivity) (show 0 < ε / 3 by positivity), smc_masP B D HLP K0 H hG e hh.continuous c0 i hn (show 0 < ε / 3 by positivity), self_mem_nhdsWithin]
    with a hY hI hA ht2 ht3 hm a0 t ht f hf
  have a0 : 0 < a := a0
  have A := hA t ht.1
  have := A.pr
  have m := hm t ht f fun j => (hf j).1
  have hE0 := smc_E1 (F := F) (a := a) (t := t) i fun z => a ^ 3 * smc_w3 F h0 a z
  have hEG := smc_E1 (F := F) (a := a) (t := t) i fun z => a ^ 3 * smc_w3 F G a z
  have B1 := smc_BB1 (F := F) (a := a) (t := t) f i
  set E0 := smc_E F a t i fun z => a ^ 3 * smc_w3 F h0 a z
  set EG := smc_E F a t i fun z => a ^ 3 * smc_w3 F G a z
  set BB := smc_BB F a t i f with hBB
  -- the family with `h₀`, the family with `G`
  have bo : ∀ g : F.Site a → ℝ, smc_BB F a t i (fun j : Option ι => j.elim g f) = BB + smc_E F a t i fun z => a ^ 3 * g z := fun g => by
    rw [hBB]; unfold smc_BB; rw [Fintype.sum_option]; simp only [Option.elim_none, Option.elim_some]; ring
  have t3 := ht3 t ht (fun j : Option ι => j.elim (smc_w3 F h0 a) f) fun j => by
    cases j with
    | none => exact smc_sl_mono (hc1 (hY t ht)) (by linarith) a0
    | some j => exact smc_sl_mono (hf j) (by linarith) a0
  simp only [Fintype.prod_option, Option.elim_none, Option.elim_some, bo] at t3
  have pG := smc_prodB A i (fun j : Option ι => j.elim (smc_w3 F G a) f) univ (by rw [card_univ]; omega)
  simp only [Fintype.prod_option, Option.elim_none, Option.elim_some, bo] at pG
  simp only [mul_comm (F.lin a (smc_w3 F h0 a) _), mul_comm (smc_ys F a (smc_w3 F h0 a) _)] at t3
  simp only [mul_comm (F.lin a (smc_w3 F G a) _)] at pG
  have t2 : |∑ j, (F.I a fun y => f j y * (F.Om a y * G (stereo (bx_torY a y)))) * ∫ χ, ∏ l ∈ univ.erase j, F.lin a (f l) χ ∂F.law a t - ∑ j, (F.I a fun y => f j y * (F.Om a y * G (stereo (bx_torY a y)))) * ∫ ω, ∏ l ∈ univ.erase j, smc_ys F a (f l) ω ∂F.mu a t| ≤ ε / 3 * BB := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => CI * (ε / (3 * (n * CI + 1)) * BB)) fun j _ => ?_).trans ?_)
    · rw [← mul_sub, abs_mul]
      exact mul_le_mul (hI _ (hf j).1) (ht2 j t ht f hf) (abs_nonneg _) CI0
    · rw [sum_const, card_univ, nsmul_eq_mul, ← hnd]
      calc _ = ε / 3 * BB * ((n * CI) / (n * CI + 1)) := by field_simp
        _ ≤ ε / 3 * BB * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_one (by positivity)]; linarith
        _ = _ := mul_one _
  have t4 : |(2 * F.tau a t - κ) * ∫ χ, (∏ j, F.lin a (f j) χ) * F.lin a (smc_w3 F G a) χ ∂F.law a t| ≤ |2 * F.tau a t - κ| * (BB + EG) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left pG (abs_nonneg _)
  set P1 := ∫ χ, (∏ j, F.lin a (f j) χ) * F.lin a (smc_w3 F h0 a) χ ∂F.law a t
  set P2 := ∑ j, (F.I a fun y => f j y * (F.Om a y * G (stereo (bx_torY a y)))) * ∫ χ, ∏ l ∈ univ.erase j, F.lin a (f l) χ ∂F.law a t
  set P3 := (2 * F.tau a t - κ) * ∫ χ, (∏ j, F.lin a (f j) χ) * F.lin a (smc_w3 F G a) χ ∂F.law a t
  have T0 := abs_nonneg (2 * F.tau a t - κ)
  have : (ε + |2 * F.tau a t - κ|) * (BB + E0 + EG) = ε / 3 * BB + ε / 3 * BB + ε / 3 * (BB + E0) + ε / 3 * (2 * E0 + 3 * EG) + |2 * F.tau a t - κ| * (BB + EG) + |2 * F.tau a t - κ| * E0 := by ring
  rw [this]
  have w1 : 0 ≤ ε / 3 * (2 * E0 + 3 * EG) := mul_nonneg (by positivity) (by linarith)
  have w2 : 0 ≤ |2 * F.tau a t - κ| * E0 := mul_nonneg T0 (by linarith)
  rw [abs_le] at m t2 t3 t4 ⊢
  constructor <;> linarith [m.1, m.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]
end Rg
