import RealTime.AdsMWa
/-!
# The barrier `W(y) = Ω(y)² y₃`

`-ΔW = 6 Ω⁴ y₃`.  With `F = Ph δ (W)` in the half-space: `ΔF = -Ph'(W) 6 Ω⁴ y₃ + ρ`, `ρ = Ph''(W) |∇W|² ≥ 0`, and `∬ ρ h greenDir ≤ C δ`.
-/
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.AdsM
open RealTime.Mass RealTime.Soft DSTriviality
open Light (greenA)

noncomputable def Wg (y : E4) : ℝ := S4.W y * (S4.W y * y 3)
noncomputable def Jg (y : E4) : ℝ := 6 * S4.W y ^ 4 * y 3
noncomputable def uW (y : E4) : ℝ := open Classical in if 0 < y 3 then Wg y else 0

lemma W_smooth : ContDiff ℝ (⊤ : ℕ∞) S4.W := by
  unfold S4.W
  exact contDiff_const.div (by fun_prop) fun y => by have : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _; positivity

lemma Wg_smooth : ContDiff ℝ (⊤ : ℕ∞) Wg := W_smooth.mul (W_smooth.mul (by fun_prop))
lemma Jg_smooth : ContDiff ℝ (⊤ : ℕ∞) Jg := (contDiff_const.mul (W_smooth.pow 4)).mul (by fun_prop)

lemma st4 (y : E4) : ((stereo y : S4) : R5) 4 = S4.W y * y 3 := by
  show conf y * y 3 = _; rfl

lemma Wg_lap (y : E4) : lap Wg y = -Jg y := by
  have e : Wg = fun x => S4.W x * (fun p : R5 => p 4) (stereo x) := by funext x; show Wg x = S4.W x * ((stereo x : S4) : R5) 4; rw [st4]; rfl
  have s : ContDiff ℝ (⊤ : ℕ∞) fun p : R5 => p 4 := by fun_prop
  rw [e, lap_line s, lap_s]
  dsimp only
  rw [st4]; unfold Jg; ring

lemma uW_eq {y : E4} (y0 : 0 < y 3) : uW y = Wg y := ite_eq_left y0
lemma uW_out {y : E4} (y0 : y 3 ≤ 0) : uW y = 0 := ite_eq_right (not_lt.2 y0)
lemma uW_near {y : E4} (y0 : 0 < y 3) : uW =ᶠ[𝓝 y] Wg := by
  filter_upwards [(isOpen_lt continuous_const (continuous_apply 3)).mem_nhds (show y ∈ {y : E4 | 0 < y 3} from y0)] with z hz using uW_eq hz
lemma uW_cd (y : E4) (y0 : 0 < y 3) : ContDiffAt ℝ (⊤ : ℕ∞) uW y := Wg_smooth.contDiffAt.congr_of_eventuallyEq (uW_near y0)
lemma uW_wb {y : E4} (y0 : 0 < y 3) : uW y = 4 * wb y := by
  rw [uW_eq y0]; unfold Wg wb S4.W
  have : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  field_simp; norm_num
lemma uW_nn (y : E4) : 0 ≤ uW y := by
  by_cases y0 : 0 < y 3
  · rw [uW_wb y0]; have := wb_pos y0; positivity
  · rw [uW_out (not_lt.1 y0)]

/-- A smooth function of a potential that vanishes for small values. -/
lemma co_comp {φ : ℝ → ℝ} (sφ : ContDiff ℝ (⊤ : ℕ∞) φ) {δ : ℝ} (δ0 : 0 < δ) (z : ∀ s, s ≤ δ → φ s = 0) : ContDiff ℝ (⊤ : ℕ∞) fun y => φ (uW y) := by
  obtain ⟨d, R, d0, -, H, -, -⟩ := Ph_comp uW_cd (by norm_num : (0 : ℝ) ≤ 4) (fun y y0 => (uW_wb y0).le) (fun y hy => uW_out hy) δ0
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases y0 : 0 < y 3
  · exact sφ.contDiffAt.comp y (uW_cd y y0)
  · have : (fun y => φ (uW y)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt (continuous_apply 3) continuous_const).mem_nhds (show y ∈ {y : E4 | y 3 < d} by show y 3 < d; linarith [not_lt.1 y0])] with w hw
      refine z _ ?_
      by_contra k
      have := (H w (not_le.1 k).le).1
      have hw : w 3 < d := hw
      linarith
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- The cutoff barrier. -/
noncomputable def Fb (δ : ℝ) (y : E4) : ℝ := Ph δ (uW y)
/-- Its error. -/
noncomputable def rb (δ : ℝ) (y : E4) : ℝ := lap (Fb δ) y + dPh δ (uW y) * Jg y

variable {δ : ℝ}

lemma Fb_in (δ0 : 0 < δ) : ∃ d R : ℝ, 0 < d ∧ 0 < R ∧ (∀ y : E4, δ ≤ uW y → d ≤ y 3 ∧ ∑ i, y i ^ 2 ≤ R) ∧ ContDiff ℝ (⊤ : ℕ∞) (Fb δ) ∧ Inside (Fb δ) :=
  Ph_comp uW_cd (by norm_num : (0 : ℝ) ≤ 4) (fun y y0 => (uW_wb y0).le) (fun y hy => uW_out hy) δ0

lemma rb_eq {y : E4} (y0 : 0 < y 3) : rb δ y = ddPh δ (uW y) * ∑ i, pd i uW y ^ 2 := by
  have l := lap_Ph (δ := δ) uW_cd y0
  unfold rb
  rw [show lap (Fb δ) y = _ from l, lap_near (uW_near y0), Wg_lap]; ring

lemma near_zero (δ0 : 0 < δ) {y : E4} (y0 : y 3 ≤ 0) : ∀ᶠ z in 𝓝 y, uW z < δ := by
  obtain ⟨d, R, d0, -, H, -, -⟩ := Fb_in δ0
  filter_upwards [(isOpen_lt (continuous_apply 3) continuous_const).mem_nhds (show y ∈ {y : E4 | y 3 < d} by show y 3 < d; linarith)] with w hw
  by_contra k
  have := (H w (not_lt.1 k)).1
  have hw : w 3 < d := hw
  linarith

lemma rb_out (δ0 : 0 < δ) {y : E4} (y0 : y 3 ≤ 0) : rb δ y = 0 := by
  have n := near_zero δ0 y0
  have : Fb δ =ᶠ[𝓝 y] fun _ => 0 := by filter_upwards [n] with z hz using Ph_zero δ0 hz.le
  unfold rb
  rw [lap_near this, lap_zero, dPh_zero δ0 n.self_of_nhds.le]; ring

lemma rb_nn (δ0 : 0 < δ) (y : E4) : 0 ≤ rb δ y := by
  by_cases y0 : 0 < y 3
  · rw [rb_eq y0]; exact mul_nonneg (ddPh_nn δ0 _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [rb_out δ0 (not_lt.1 y0)]

lemma dJ_in (δ0 : 0 < δ) : ContDiff ℝ (⊤ : ℕ∞) (fun y => dPh δ (uW y) * Jg y) ∧ Inside fun y => dPh δ (uW y) * Jg y := by
  obtain ⟨d, R, d0, R0, H, -, -⟩ := Fb_in δ0
  have s : ContDiff ℝ (⊤ : ℕ∞) (fun y => dPh δ (uW y) * Jg y) := (co_comp (dPh_smooth δ) δ0 fun s hs => dPh_zero δ0 hs).mul Jg_smooth
  have cl : IsClosed {y : E4 | d ≤ y 3 ∧ ∑ i, y i ^ 2 ≤ R} := (isClosed_le continuous_const (continuous_apply 3)).inter (isClosed_le (show Continuous fun y : E4 => ∑ i, y i ^ 2 by fun_prop) continuous_const)
  have sup : ∀ y, dPh δ (uW y) * Jg y ≠ 0 → d ≤ y 3 ∧ ∑ i, y i ^ 2 ≤ R := fun y hy => H y (by by_contra k; exact hy (by rw [dPh_zero δ0 (not_le.1 k).le, zero_mul]))
  have ts : tsupport (fun y => dPh δ (uW y) * Jg y) ⊆ {y : E4 | d ≤ y 3 ∧ ∑ i, y i ^ 2 ≤ R} := closure_minimal (fun y hy => sup y hy) cl
  refine ⟨s, s.continuous, (bump_cpt R 1).mono fun y hy => ?_, fun y hy => d0.trans_le (ts hy).1⟩
  rw [Function.mem_support, bump_eq (sup y hy).2]; norm_num

lemma rb_in (δ0 : 0 < δ) : ContDiff ℝ (⊤ : ℕ∞) (rb δ) ∧ Inside (rb δ) := by
  obtain ⟨d, R, d0, R0, H, sF, iF⟩ := Fb_in δ0
  obtain ⟨s2, i2⟩ := dJ_in δ0
  have i1 := sm_in sF iF
  have s : ContDiff ℝ (⊤ : ℕ∞) (rb δ) := (lap_smooth sF).add s2
  exact ⟨s, s.continuous, i1.2.1.add i2.2.1, (tsupport_add _ _).trans (Set.union_subset i1.2.2 i2.2.2)⟩

lemma Jg_int : Integrable Jg := by
  have h := (integrable_one_add_norm (E := E4) (μ := volume) (r := 5) (by simp; norm_num)).const_mul (96 * 32)
  refine h.mono' Jg_smooth.continuous.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  set N := ∑ i, y i ^ 2 with hN
  set n := ‖y‖ with hn
  have n0 : 0 ≤ n := norm_nonneg y
  have nN : n ^ 2 ≤ N := by
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖y i‖
    have : n ≤ ‖y i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi
    calc n ^ 2 ≤ ‖y i‖ ^ 2 := by gcongr
      _ = y i ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ _ := Finset.single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have y3 : |y 3| ≤ 1 + n := by have := norm_le_pi_norm y 3; rw [Real.norm_eq_abs] at this; linarith
  have q : (1 + n) ^ 2 ≤ 2 * (1 + N) := by nlinarith [sq_nonneg (1 - n)]
  have W1 : S4.W y ≤ 4 / (1 + n) ^ 2 := by
    unfold S4.W; rw [← hN, div_le_div_iff₀ (by nlinarith [sq_nonneg n]) (by positivity)]; linarith
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  unfold Jg
  rw [abs_mul, abs_of_nonneg (by have := S4.W_pos y; positivity)]
  calc _ ≤ 6 * (4 / (1 + n) ^ 2) ^ 4 * (1 + n) := by have := (S4.W_pos y).le; gcongr
    _ = 1536 * (((1 + n) ^ 5)⁻¹ * ((1 + n) ^ 2)⁻¹) := by field_simp; norm_num
    _ ≤ 1536 * (((1 + n) ^ 5)⁻¹ * 1) := by gcongr; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    _ ≤ _ := by rw [mul_one]; gcongr; norm_num

/-- **The weight of the error.** -/
lemma rb_wt (δ0 : 0 < δ) : ∫ y, uW y * rb δ y ≤ 2 * δ * ∫ y, |Jg y| := by
  obtain ⟨d, R, d0, R0, H, sF, iF⟩ := Fb_in δ0
  obtain ⟨s2, i2⟩ := dJ_in δ0
  have z : ∀ y, uW y * rb δ y = lap (Fb δ) y * Wg y + dPh δ (uW y) * Jg y * Wg y := fun y => by
    by_cases y0 : 0 < y 3
    · rw [uW_eq y0]; unfold rb; rw [uW_eq y0]; ring
    · have n := near_zero δ0 (not_lt.1 y0)
      have : Fb δ =ᶠ[𝓝 y] fun _ => 0 := by filter_upwards [n] with z hz using Ph_zero δ0 hz.le
      rw [rb_out δ0 (not_lt.1 y0), lap_near this, lap_zero, dPh_zero δ0 n.self_of_nhds.le]; ring
  have j1 : Integrable fun y => lap (Fb δ) y * Wg y := ((lap_smooth sF).continuous.mul Wg_smooth.continuous).integrable_of_hasCompactSupport (lap_cpt iF.2.1).mul_right
  have j2 : Integrable fun y => dPh δ (uW y) * Jg y * Wg y := (s2.continuous.mul Wg_smooth.continuous).integrable_of_hasCompactSupport i2.2.1.mul_right
  have j3 : Integrable fun y => Fb δ y * lap Wg y := (sF.continuous.mul (lap_smooth Wg_smooth).continuous).integrable_of_hasCompactSupport iF.2.1.mul_right
  simp only [z]
  rw [integral_add j1 j2, ← lap_parts sF iF.2.1 Wg_smooth, ← integral_add j3 j2, ← integral_const_mul]
  refine integral_mono (j3.add j2) (Jg_int.abs.const_mul _) fun y => ?_
  show Fb δ y * lap Wg y + dPh δ (uW y) * Jg y * Wg y ≤ 2 * δ * |Jg y|
  rw [Wg_lap]
  by_cases y0 : 0 < y 3
  · rw [← uW_eq y0]
    have J0 : 0 ≤ Jg y := by unfold Jg; have := (S4.W_pos y).le; positivity
    rw [abs_of_nonneg J0]
    have un := uW_nn y
    have a := Ph_low δ0 (uW y)
    have b := mul_le_of_le_one_right un (dPh_le δ (uW y))
    have : uW y * dPh δ (uW y) - Fb δ y ≤ 2 * δ := by unfold Fb; linarith
    nlinarith
  · have n := (near_zero δ0 (not_lt.1 y0)).self_of_nhds
    rw [show Fb δ y = 0 from Ph_zero δ0 n.le, dPh_zero δ0 n.le]
    have := abs_nonneg (Jg y)
    simp only [zero_mul, zero_add, add_zero]; positivity

/-- The Dirichlet form is `TG 1`. -/
lemma form_TG {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) : Soft.form greenDir f h = TG 1 f h := by
  unfold Soft.form TG
  refine integral_congr_ae ?_
  filter_upwards [diag_null] with z ne
  by_cases k : f z.1 = 0 ∨ h z.2 = 0
  · rcases k with k | k <;> simp [k]
  obtain ⟨k1, k2⟩ := not_or.1 k
  have y0 : 0 < z.1 3 := hf.2.2 (subset_tsupport _ k1)
  have w0 : 0 < z.2 3 := hh.2.2 (subset_tsupport _ k2)
  rw [← (dir_eq y0 w0 ne).2]
  have c := cosh_one y0 w0 ne
  have := (greenA_zero_one (Real.arcosh (coshD z.1 z.2)) (Real.arcosh_pos c)).2
  rw [Real.cosh_arcosh c.le] at this
  unfold KA; rw [this]

/-- **The error is of order `δ`.** -/
theorem rb_dir {h : E4 → ℝ} (sh : ContDiff ℝ (⊤ : ℕ∞) h) (hh : Inside h) : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → Soft.form greenDir (rb δ) h ≤ C * δ := by
  obtain ⟨C, C0, hC⟩ := uG_le le_rfl sh hh
  have I0 : 0 ≤ ∫ y, |Jg y| := integral_nonneg fun _ => abs_nonneg _
  refine ⟨C / 4 * (2 * ∫ y, |Jg y|), by positivity, fun δ δ0 => ?_⟩
  obtain ⟨sr, ir⟩ := rb_in δ0
  rw [form_TG ir hh, TG_symm, uG_TG le_rfl hh ir]
  have j1 : Integrable fun y => uG 1 h y * rb δ y := by
    have s := cut_smooth sr ir.2.2 fun y y0 => uG_smooth le_rfl sh hh.2.1 y0
    exact (s.continuous.integrable_of_hasCompactSupport ir.2.1.mul_right).congr (ae_of_all _ fun y => mul_comm _ _)
  have j2 : Integrable fun y => uW y * rb δ y := by
    have s := cut_smooth sr ir.2.2 uW_cd
    exact (s.continuous.integrable_of_hasCompactSupport ir.2.1.mul_right).congr (ae_of_all _ fun y => mul_comm _ _)
  calc ∫ y, uG 1 h y * rb δ y ≤ ∫ y, C / 4 * (uW y * rb δ y) := by
        refine integral_mono j1 (j2.const_mul _) fun y => ?_
        by_cases y0 : 0 < y 3
        · have a := (le_abs_self _).trans (hC y y0)
          have b := mul_le_mul_of_nonneg_right a (rb_nn δ0 y)
          show uG 1 h y * rb δ y ≤ C / 4 * (uW y * rb δ y)
          rw [uW_wb y0]; linarith
        · show uG 1 h y * rb δ y ≤ C / 4 * (uW y * rb δ y)
          rw [rb_out δ0 (not_lt.1 y0)]; simp
    _ = C / 4 * ∫ y, uW y * rb δ y := integral_const_mul _ _
    _ ≤ C / 4 * (2 * δ * ∫ y, |Jg y|) := by gcongr; exact rb_wt δ0
    _ = _ := by ring

end RealTime.AdsM
