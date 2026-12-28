import FixedCoupling.RgSmbA6
import FixedCoupling.RgSmGl4
/-!
# P4, part 7: `S` against `Q` at the unit scale, `sm_S0`
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm zb_card)
variable {F : sm_Fam} {a t : ℝ}

lemma smb_Om_eq (x : F.Site a) : F.Om a x = 2 / (1 + F.nr a x ^ 2) := smb_conf_nr _
lemma smb_Om_pos (x : F.Site a) : 0 < F.Om a x := bx_conf_pos _

/-- `S = r_a ∬ Ω³ G Ω³`. -/
lemma smb_S_GG (B : sm_Base F) (O : smb_Ok F a t) : F.S a t = F.ra a * F.GG a t (F.O3 a) (F.O3 a) := by
  have r0 : 0 < F.ra a := by linarith [O.r1]
  have a0 := O.a0
  have e : F.S a t = ∫ φ, (∑ x : F.Site a, (a ^ 3 * F.O3 a x) * φ x) ^ 2 ∂F.mu a t := by
    unfold sm_Fam.S bx_Sys.S
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    exact (congrArg (· ^ 2) (bx_tfld_one (a := a) φ))
  rw [e, smb_quad B]
  unfold sm_Fam.GG
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have h := fun x : F.Site a => pow_pos (smb_Om_pos x) 3
  unfold sm_Fam.G2 sm_Fam.O3
  rw [abs_of_pos (h x), abs_of_pos (h y)]
  field_simp

lemma smb_nr_cu (a0 : 0 < a) {x y : F.Site a} {r : ℕ} (h : y ∈ smb_cu x r) : F.nr a y ≤ F.nr a x + 4 * (a * r) := by
  have h1 := sm_nr_tri a0 x y
  have h2 : cov_len (y - x) ≤ 4 * r := by
    unfold cov_len
    calc _ ≤ ∑ i : Fin 4, r := sum_le_sum fun i _ => by
          have := (smb_cu_mem.1 h) i
          rw [← smb_ab_neg, neg_sub] at this; exact this
      _ = _ := by simp
  have h3 : (cov_len (y - x) : ℝ) ≤ 4 * r := by exact_mod_cast h2
  have := mul_le_mul_of_nonneg_left h3 a0.le
  unfold sm_Fam.nr
  linarith

/-- `Ω` varies slowly. -/
lemma smb_Om_slow (a0 : 0 < a) {x y : F.Site a} {r : ℕ} (hr : a * r ≤ 8) (h : y ∈ smb_cu x r) : F.Om a x ≤ 2049 * F.Om a y := by
  rw [smb_Om_eq, smb_Om_eq]
  have h1 := smb_nr_cu a0 h
  have n0 : 0 ≤ F.nr a x := Real.sqrt_nonneg _
  have n1 : 0 ≤ F.nr a y := Real.sqrt_nonneg _
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (F.nr a x - 32), pow_le_pow_left₀ n1 (show F.nr a y ≤ F.nr a x + 32 by linarith) 2]

lemma smb_O3_sum (a0 : 0 < a) (a1 : a ≤ 1) : ∑ x : F.Site a, F.O3 a x ≤ 40000 / a ^ 4 := by
  have h := bxS_w_tor (n := F.L ^ F.N a) a0 a1
  have e : ∑ x : Tor (F.L ^ F.N a), bxS_w a (bxS_c x) = a ^ 3 * ∑ x : F.Site a, F.O3 a x := by
    rw [mul_sum]; rfl
  rw [e] at h
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ a0] at h
  linarith

/-- `S ≤ C a⁸ Q(r)`, `r ≍ 1/a`. -/
lemma smb_S_le (B : sm_Base F) (O : smb_Ok F a t) (a1 : a ≤ 1) {r : ℕ} (h1 : 1 ≤ a * r) (h2 : a * r ≤ 8) (hr : 2 * r < F.L ^ F.N a) :
    F.S a t ≤ 1024 * (2049 ^ 3 * 40000) ^ 2 * (a ^ 8 * smb_Q F a t r) := by
  classical
  have a0 := O.a0
  have r0 : (0 : ℝ) < r + 1 := by positivity
  have p0 : ∀ x : F.Site a, 0 ≤ F.O3 a x := fun x => (pow_pos (smb_Om_pos x) 3).le
  have key := smb_cov B O (f := F.O3 a) (p := fun x => 2049 ^ 3 / (r + 1) ^ 4 * F.O3 a x) (fun x => mul_nonneg (by positivity) (p0 x)) (r := r) (fun y => by
    rw [abs_of_nonneg (p0 y)]
    have h1 : ∑ z ∈ smb_cu y r, F.O3 a y / ((r : ℝ) + 1) ^ 4 ≤ ∑ z, 2049 ^ 3 / ((r : ℝ) + 1) ^ 4 * F.O3 a z * if y ∈ smb_cu z r then 1 else 0 := by
      refine (sum_le_sum fun z hz => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ (smb_cu y r)) fun z _ _ => mul_nonneg (mul_nonneg (by positivity) (p0 z)) (by split_ifs <;> norm_num))
      rw [ite_eq_left (smb_cu_symm.1 hz), mul_one]
      have := pow_le_pow_left₀ (smb_Om_pos y).le (smb_Om_slow a0 h2 hz) 3
      rw [mul_pow] at this
      calc _ ≤ 2049 ^ 3 * F.Om a z ^ 3 / ((r : ℝ) + 1) ^ 4 := div_le_div_of_nonneg_right this (by positivity)
        _ = _ := by unfold sm_Fam.O3; ring
    refine le_trans ?_ h1
    rw [sum_const, nsmul_eq_mul]
    have := smb_cu_card_ge y hr
    calc F.O3 a y = (r + 1 : ℝ) ^ 4 * (F.O3 a y / (r + 1) ^ 4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right this (div_nonneg (p0 y) (by positivity)))
  have s : ∑ x : F.Site a, 2049 ^ 3 / ((r : ℝ) + 1) ^ 4 * F.O3 a x ≤ 2049 ^ 3 * 40000 := by
    rw [← mul_sum]
    calc _ ≤ 2049 ^ 3 / ((r : ℝ) + 1) ^ 4 * (40000 / a ^ 4) := mul_le_mul_of_nonneg_left (smb_O3_sum a0 a1) (by positivity)
      _ = 2049 ^ 3 * 40000 * (1 / (a * (r + 1)) ^ 4) := by field_simp
      _ ≤ 2049 ^ 3 * 40000 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]
          exact one_le_pow₀ (by linarith)
      _ = _ := mul_one _
  have s0 : 0 ≤ ∑ x : F.Site a, 2049 ^ 3 / ((r : ℝ) + 1) ^ 4 * F.O3 a x := sum_nonneg fun x _ => mul_nonneg (by positivity) (p0 x)
  have Q0 := smb_Q_nn B (t := t) (by linarith [O.r1]) r
  rw [smb_S_GG B O]
  have r2 := O.r2
  have r1 := O.r1
  calc _ ≤ 4 * (256 * a ^ 8 * (2049 ^ 3 * 40000) ^ 2 * smb_Q F a t r) := by
        refine mul_le_mul r2 (key.trans (by gcongr)) ?_ (by norm_num)
        unfold sm_Fam.GG
        exact mul_nonneg (by positivity) (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (abs_nonneg _) (sm_G2_nn B (by linarith) x y)) (abs_nonneg _))
    _ = _ := by ring

/-- `a⁸ Q(r) ≤ C S` for `r ≤ 2/a`. -/
lemma smb_Q_le_S (B : sm_Base F) (O : smb_Ok F a t) {r : ℕ} (h2 : a * r ≤ 8) : a ^ 8 * smb_Q F a t r ≤ 4 * (2049 / 2) ^ 6 * F.S a t := by
  classical
  have a0 := O.a0
  have r1 := O.r1
  have r0 : 0 < F.ra a := by linarith
  have G0 := fun x y => sm_G2_nn B (t := t) r0.le x y
  have O0 : F.Om a 0 = 2 := by
    rw [smb_Om_eq]
    have : F.nr a 0 = 0 := by unfold sm_Fam.nr bx_nr bx_torY; simp
    rw [this]; norm_num
  have one : ∀ y : F.Site a, |if y ∈ smb_cu (0 : F.Site a) r then (1 : ℝ) else 0| ≤ (2049 / 2) ^ 3 * |F.O3 a y| := fun y => by
    split_ifs with h
    · have := smb_Om_slow a0 h2 h
      rw [O0] at this
      have := pow_le_pow_left₀ zero_le_one (show 1 ≤ 2049 / 2 * F.Om a y by linarith) 3
      rw [abs_one, show F.O3 a y = F.Om a y ^ 3 from rfl, abs_of_pos (pow_pos (smb_Om_pos y) 3)]
      rw [mul_pow] at this; linarith
    · rw [abs_zero]; positivity
  rw [← smb_GG_cu B, smb_S_GG B O]
  have h : F.GG a t (fun y => if y ∈ smb_cu (0 : F.Site a) r then 1 else 0) (fun y => if y ∈ smb_cu (0 : F.Site a) r then 1 else 0) ≤ (2049 / 2) ^ 6 * F.GG a t (F.O3 a) (F.O3 a) := by
    unfold sm_Fam.GG
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum]; refine sum_le_sum fun x _ => ?_
    rw [mul_sum]; refine sum_le_sum fun y _ => ?_
    calc _ ≤ (2049 / 2) ^ 3 * |F.O3 a x| * F.G2 a t x y * ((2049 / 2) ^ 3 * |F.O3 a y|) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (one x) (G0 x y)) (one y) (abs_nonneg _) (mul_nonneg (by positivity) (G0 x y))
      _ = _ := by ring
  have g0 : 0 ≤ F.GG a t (F.O3 a) (F.O3 a) := by
    unfold sm_Fam.GG
    exact mul_nonneg (by positivity) (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (abs_nonneg _) (G0 x y)) (abs_nonneg _))
  refine h.trans ?_
  nlinarith [mul_le_mul_of_nonneg_right r1 g0]

/-- The scales are far below the side. -/
lemma smb_side (B : sm_Base F) (c : ℝ) : ∀ᶠ a : ℝ in 𝓝[>] 0, a ≤ 1 ∧ ∀ r : ℕ, a * r ≤ c → 2 * r < F.L ^ F.N a := by
  have h1 : ∀ᶠ a : ℝ in 𝓝[>] 0, a ≤ 1 := by filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a h using h.2
  filter_upwards [h1, sm_ev B, B.side, sm_LL.eventually_gt_atTop (2 * c)] with a a1 ev s l
  refine ⟨a1, fun r hr => ?_⟩
  have a0 := ev.1
  have h : bx_LL a ≤ F.side a := (le_self_pow₀ ev.2.1 (by omega)).trans s.1
  have : (2 * r : ℝ) < (F.L ^ F.N a : ℕ) := by
    have e : F.side a = a * ((F.L ^ F.N a : ℕ) : ℝ) := by push_cast; rfl
    rw [e] at h
    by_contra k
    push Not at k
    nlinarith
  exact_mod_cast this

/-- An integer scale. -/
lemma smb_unit (a0 : 0 < a) (a1 : a ≤ 1) {c : ℝ} (c1 : 1 ≤ c) : ∃ r : ℕ, 1 ≤ r ∧ c ≤ a * r ∧ a * r ≤ 2 * c := by
  refine ⟨⌈c / a⌉₊, Nat.one_le_ceil_iff.2 (by positivity), ?_, ?_⟩
  · have := Nat.le_ceil (c / a)
    rw [div_le_iff₀ a0] at this; linarith
  · have := (Nat.ceil_lt_add_one (show 0 ≤ c / a by positivity)).le
    have h := mul_le_mul_of_nonneg_left this a0.le
    rw [mul_add, mul_div_cancel₀ _ a0.ne'] at h; linarith

/-- **`S(0) ≤ C`.** -/
theorem smb_S0 (B : sm_Base F) : sm_S0 F := by
  obtain ⟨C, C0, hC⟩ := smb_ir0 B
  refine ⟨1024 * (2049 ^ 3 * 40000) ^ 2 * (C * 64), ?_⟩
  filter_upwards [hC, smb_ok B, smb_side B 8] with a hC ok ⟨a1, sd⟩
  have O := ok 0 le_rfl
  have a0 := O.a0
  obtain ⟨r, r1, h1, h2⟩ := smb_unit a0 a1 le_rfl
  refine (smb_S_le B O a1 h1 (by linarith) (sd r (by linarith))).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc a ^ 8 * smb_Q F a 0 r ≤ a ^ 8 * (C * r ^ 6 / a ^ 2) := mul_le_mul_of_nonneg_left (hC r r1 (by linarith)) (by positivity)
    _ = C * (a * r) ^ 6 := by field_simp
    _ ≤ C * 2 ^ 6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 6) C0
    _ = _ := by norm_num
end Rg
