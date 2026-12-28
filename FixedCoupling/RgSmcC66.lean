import FixedCoupling.RgSmcC65
/-!
# P8, conclusion: the other modes (`sm_M0`) : `Rg.smc_P8 : sm_P8`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam}

set_option maxHeartbeats 3000000 in
theorem smc_M0 (B : sm_Base F) (D : sm_Dict F) (HLP : sm_LPex F) {K : ℝ} (K0 : 0 < K) (H : smc_HK F K) : sm_M0 F K := by
  intro h₀ hh₀ m₀ i k h hh a t a0 ha hP hS
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  have S1 := hS.eventually_ge_atTop 1
  -- `τ → 1`
  obtain ⟨C, hC⟩ := (smc_mss B D K0 H.2.2.2.2.2.2.2.2).1
  have hτ : Tendsto (fun n => 2 * F.tau (a n) (t n)) atTop (𝓝 2) := by
    have h1 : Tendsto (fun n => C / F.S (a n) (t n)) atTop (𝓝 0) := hS.const_div_atTop C
    have h2 : Tendsto (fun n => (1 - F.tau (a n) (t n)) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _) ?_ h1
      filter_upwards [ha'.eventually hC, hP, S1] with n h3 h4 h5
      have := h3 _ h4 h5
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (1 - F.tau (a n) (t n))]
    have h3 : Tendsto (fun n => |1 - F.tau (a n) (t n)|) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto _).comp h2
      rw [Real.sqrt_zero] at this
      exact this.congr fun n => Real.sqrt_sq_eq_abs _
    have h4 := (tendsto_zero_iff_abs_tendsto_zero _).2 h3
    have h5 := (h4.const_mul 2).const_sub 2
    rw [mul_zero, sub_zero] at h5
    exact h5.congr fun n => by ring
  obtain ⟨H0, sH0, eH0⟩ := hh₀
  choose Hj sHj eHj using fun j => (hh j).1
  have mz0 : ∫ p : S4, H0 p ∂area = 0 := by rw [← m₀]; exact integral_congr_ae (Eventually.of_forall fun p => (eH0 p).symm)
  have mzj : ∀ j, ∫ p : S4, Hj j p ∂area = 0 := fun j => by rw [← (hh j).2]; exact integral_congr_ae (Eventually.of_forall fun p => (eHj j p).symm)
  obtain ⟨G, sG, mG, eG⟩ := smc_mz sH0 mz0
  choose Gj sGj mGj eGj using fun j => smc_mz (sHj j) (mzj j)
  have EE : ∀ g : R5 → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → ∫ p : S4, g p ∂area = 0 → ∃ M, ∀ᶠ n in atTop, smc_E F (a n) (t n) (i + k) (fun z => a n ^ 3 * smc_w3 F g (a n) z) ≤ M := fun g hg mg => by
    obtain ⟨G', sG', _, eG'⟩ := smc_mz hg mg
    obtain ⟨M, hM⟩ := smc_boot B D HLP K0 H sG' eG' hg (i + k)
    refine ⟨M, ?_⟩
    filter_upwards [ha'.eventually hM, hP, S1] with n h1 h2 h3 using h1 _ h2 h3
  have s0 : Tendsto (fun n => 1 / √(F.S (a n) (t n))) atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp hS).const_div_atTop 1
  let s : Fin i ⊕ Fin k → ℕ → ℝ := Sum.elim (fun _ n => 1 / √(F.S (a n) (t n))) fun _ _ => 1
  let Hf : Fin i ⊕ Fin k → R5 → ℝ := Sum.elim (fun _ _ => 1) Hj
  have m := smc_seq (ι := Fin i ⊕ Fin k) B D HLP K0 H sG (κ := 2) (h0 := H0) (fun p => by rw [eG p]; ring) sH0 (Hf := Hf) (fun j => by
      rcases j with j | j
      · exact contDiff_const
      · exact sHj j) (i + k) (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega) a0 ha hP (s := s) (by
      filter_upwards [S1] with n h j
      rcases j with j | j
      · change |1 / √(F.S (a n) (t n))| ≤ 1
        have h1 : 1 ≤ √(F.S (a n) (t n)) := Real.one_le_sqrt.2 h
        rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; exact h1
      · change |(1 : ℝ)| ≤ 1; simp) (fun j => by
      rcases j with j | j
      · obtain ⟨M, hM⟩ := smc_ES B D (i + k) 1 2
        refine ⟨M, ?_⟩
        filter_upwards [ha'.eventually hM, hP, S1] with n h1 h2 h3
        refine h1 _ h2.1 (1 / √(F.S (a n) (t n))) _ (by positivity) (fun y => ?_) ?_
        · change |1 / √(F.S (a n) (t n)) * (F.O3 (a n) y * 1)| ≤ _
          rw [mul_one, mul_one, abs_mul, abs_of_pos (smb_O3_pos y), abs_of_nonneg (by positivity)]
        · rw [div_pow, one_pow, Real.sq_sqrt (by linarith), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
      · obtain ⟨M, hM⟩ := EE _ (sHj j) (mzj j)
        refine ⟨M, hM.mono fun n h => ?_⟩
        change smc_E F (a n) (t n) (i + k) (fun z => a n ^ 3 * (1 * smc_w3 F (Hj j) (a n) z)) ≤ M
        simpa only [one_mul] using h) (EE _ sH0 mz0) (EE _ sG mG) hτ (Lm := Sum.elim (fun _ => 0) fun _ => 1) (fun j => by
      rcases j with j | j
      · exact s0
      · exact tendsto_const_nhds)
  refine m.congr fun n => ?_
  have sb : ∀ j, sh_soboB 0 h₀ (h j) = 1 * ∫ p : S4, Hj j p * G p ∂area := fun j => by
    rw [smc_sob le_rfl (smc_2 sG) (smc_2 (sGj j)) (fun p => by rw [eH0 p, zero_mul, add_zero]; exact eG p) (fun p => by rw [eHj j p, zero_mul, add_zero]; exact eGj j p), one_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => by dsimp only; rw [eHj j p, mul_comm])
  have e1 : ∀ ω : F.Fld (a n), ((F.T 0).sys F.l F.νc (a n) (t n)).fld 1 ω = F.lin (a n) (smc_w3 F (fun _ => 1) (a n)) ω := fun ω => smc_fld F (a n) (t n) 1 (fun p => rfl) ω
  have er : ∀ j : Fin k, (univ : Finset (Fin i ⊕ Fin k)).erase (Sum.inr j) = (univ : Finset (Fin i)).disjSum (univ.erase j) := fun j => by
    ext x; rcases x with x | x <;> simp
  have dv : ∀ x : ℝ, 1 / √(F.S (a n) (t n)) * x = x / √(F.S (a n) (t n)) := fun x => by ring
  have hs : ((F.T 0).sys F.l F.νc (a n) (t n)).S = F.S (a n) (t n) := rfl
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, zero_add]
  have pin : ∀ ω : F.Fld (a n), ∏ x : Fin i, s (Sum.inl x) n * F.lin (a n) (smc_w3 F (Hf (Sum.inl x)) (a n)) ω = (((F.T 0).sys F.l F.νc (a n) (t n)).fld 1 ω / √(F.S (a n) (t n))) ^ i := fun ω => by
    rw [e1, ← dv]
    change ∏ x : Fin i, 1 / √(F.S (a n) (t n)) * F.lin (a n) (smc_w3 F (fun _ => 1) (a n)) ω = _
    rw [prod_const, card_univ, Fintype.card_fin]
  have pinr : ∀ (T : Finset (Fin k)) (ω : F.Fld (a n)), ∏ x ∈ T, s (Sum.inr x) n * F.lin (a n) (smc_w3 F (Hf (Sum.inr x)) (a n)) ω = ∏ x ∈ T, ((F.T 0).sys F.l F.νc (a n) (t n)).fld (h x) ω := fun T ω =>
    prod_congr rfl fun x _ => (one_mul _).trans (smc_fld F (a n) (t n) (h x) (eHj x) ω).symm
  refine congrArg₂ (· - ·) (smc_int _ _ fun ω => ?_) (congrArg (F.r * ·) (sum_congr rfl fun j _ => congrArg₂ (· * ·) (sb j).symm (smc_int _ _ fun ω => ?_)))
  · rw [Fintype.prod_sum_type, pin, pinr, ← smc_fld F (a n) (t n) h₀ eH0, mul_comm, ← mul_assoc]; rfl
  · rw [er, prod_disjSum, pin, pinr]; rfl

/-- **P8.** -/
theorem smc_P8 : sm_P8 := fun Nc L q Cp CR Cg Ct => ⟨1, one_pos, fun F _ _ _ _ _ _ _ _ B D HLP H => ⟨fun K K0 => smc_M0 B D HLP K0 (H K K0), smc_M1 B D HLP (H 1 one_pos)⟩⟩
end Rg
