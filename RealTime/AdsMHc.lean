import RealTime.AdsMHb
import RealTime.WallSoft
/-!
# Bounds for the Green function

`KA_le`: `0 < KA α y w ≤ C · greenDir y w` for `α ≥ 1` and points of the half-space.  `uG α f = ∫ KA(·, w) f(w) dw`, `uG_TG`: `TG α f h = ∫ (uG α f) h`.
-/
open Filter Topology MeasureTheory FlatTriviality
open Light (greenA)
namespace RealTime.AdsM
open RealTime.Soft

lemma greenA_pos' {α : ℝ} (α1 : 1 ≤ α) {c : ℝ} (hc : 1 < c) : 0 < greenA α c := greenA_pos (by linarith) hc

/-- `greenA α ≤ C green2` for `α ≥ 1`. -/
lemma gA_le {α : ℝ} (α1 : 1 ≤ α) : ∃ C : ℝ, 0 < C ∧ ∀ c, 1 < c → greenA α c ≤ C * green2 c := by
  have hα : -(1 / 2) < α := by linarith
  obtain ⟨-, s0, c, c0, s1, -⟩ := (greenA_only hα).1
  have pi0 := Real.pi_pos
  set R : ℝ → ℝ := fun d => greenA α (Real.cosh d) * Real.sinh d ^ 2 with hR
  have r0 : Tendsto R (𝓝[>] 0) (𝓝 (1 / (4 * Real.pi ^ 2) / 1)) := by
    refine (s0.div sq_sinh one_ne_zero).congr' (eventually_nhdsWithin_of_forall fun d (hd : 0 < d) => ?_)
    have : 0 < Real.sinh d := Real.sinh_pos_iff.2 hd
    show d ^ 2 * greenA α (Real.cosh d) / (d ^ 2 / Real.sinh d ^ 2) = _
    simp only [hR]; field_simp
  rw [div_one] at r0
  obtain ⟨ε, ε0, h1⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ d, 0 < d → d < ε → R d ≤ 1 / (4 * Real.pi ^ 2) + 1 := by
    obtain ⟨ε, ε0, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (r0.eventually (ge_mem_nhds (show 1 / (4 * Real.pi ^ 2) < 1 / (4 * Real.pi ^ 2) + 1 by linarith)))
    exact ⟨ε, ε0, fun d d0 d1 => h ⟨d0, d1⟩⟩
  obtain ⟨D, h2⟩ := eventually_atTop.1 (s1.eventually (ge_mem_nhds (show c < c + 1 by linarith)))
  have cR : ContinuousOn R (Set.Icc ε (max ε D)) := fun d hd => by
    have d0 : 0 < d := ε0.trans_le hd.1
    exact (((AdsT.greenA_cont hα (Real.one_lt_cosh.2 d0.ne')).comp (f := Real.cosh) Real.continuous_cosh.continuousAt).mul (Real.continuous_sinh.pow 2).continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cR
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM ε ⟨le_rfl, le_max_left _ _⟩)
  have b : ∀ d, 0 < d → R d ≤ 1 / (4 * Real.pi ^ 2) + 1 + (c + 1) + M := fun d d0 => by
    have p : 0 < 1 / (4 * Real.pi ^ 2) := by positivity
    rcases lt_or_ge d ε with h | h
    · linarith [h1 d d0 h]
    · rcases le_or_gt d (max ε D) with h' | h'
      · linarith [hM d ⟨h, h'⟩, le_abs_self (R d), Real.norm_eq_abs (R d)]
      · have q := h2 d ((le_max_right _ _).trans h'.le)
        have g0 := greenA_pos hα (Real.one_lt_cosh.2 d0.ne')
        have : R d ≤ Real.exp ((α + 1) * d) * greenA α (Real.cosh d) := by
          simp only [hR]
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ g0.le
          have s : Real.sinh d ≤ Real.exp d := by rw [Real.sinh_eq]; linarith [Real.exp_pos d, Real.exp_pos (-d)]
          calc _ ≤ Real.exp d ^ 2 := pow_le_pow_left₀ (Real.sinh_pos_iff.2 d0).le s 2
            _ = Real.exp (2 * d) := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
        linarith
  set C := 1 / (4 * Real.pi ^ 2) + 1 + (c + 1) + M
  have C0 : 0 < C := by positivity
  refine ⟨4 * Real.pi ^ 2 * C, by positivity, fun c hc => ?_⟩
  have d0 : 0 < Real.arcosh c := Real.arcosh_pos hc
  have e : Real.cosh (Real.arcosh c) = c := Real.cosh_arcosh hc.le
  have := b _ d0
  simp only [hR] at this
  rw [Real.sinh_sq, e] at this
  have p : 0 < c ^ 2 - 1 := by nlinarith
  unfold green2
  rw [show 4 * Real.pi ^ 2 * C * (1 / (4 * Real.pi ^ 2 * (c ^ 2 - 1))) = C / (c ^ 2 - 1) by field_simp, le_div_iff₀ p]
  exact this

lemma dist_pos {y w : E4} (h : y ≠ w) : 0 < ∑ i, (y i - w i) ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by have := sub_ne_zero.2 hi; positivity⟩

lemma cosh_one {y w : E4} (y0 : 0 < y 3) (w0 : 0 < w 3) (h : y ≠ w) : 1 < coshD y w := by
  unfold coshD
  have := dist_pos h
  have : 0 < (∑ i, (y i - w i) ^ 2) / (2 * y 3 * w 3) := by positivity
  linarith

lemma dir_eq {y w : E4} (y0 : 0 < y 3) (w0 : 0 < w 3) (h : y ≠ w) : greenDir y w = y 3 * w 3 / (Real.pi ^ 2 * ((∑ i, (y i - w i) ^ 2) * (∑ i, (y i - w i) ^ 2 + 4 * y 3 * w 3))) ∧ green2 (coshD y w) / (y 3 * w 3) = greenDir y w := by
  have s0 := dist_pos h
  have e : ∑ i, (y i - refl3 w i) ^ 2 = ∑ i, (y i - w i) ^ 2 + 4 * y 3 * w 3 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [refl3]; ring
  unfold greenDir greenFlat green2 coshD
  rw [e]
  have pi0 := Real.pi_pos
  generalize ∑ i, (y i - w i) ^ 2 = s at *
  generalize y 3 = x at *
  generalize w 3 = y at *
  have q : (1 + s / (2 * x * y)) ^ 2 - 1 = s * (s + 4 * x * y) / (4 * x ^ 2 * y ^ 2) := by field_simp; ring
  rw [q]
  have : 0 < s + 4 * x * y := by positivity
  constructor
  · field_simp; ring
  · field_simp; ring

/-- **The bound by the Dirichlet Green function.** -/
lemma KA_le {α : ℝ} (α1 : 1 ≤ α) : ∃ C : ℝ, 0 < C ∧ ∀ y w : E4, 0 < y 3 → 0 < w 3 → y ≠ w → 0 < KA α y w ∧ KA α y w ≤ C * greenDir y w := by
  obtain ⟨C, C0, h⟩ := gA_le α1
  refine ⟨C, C0, fun y w y0 w0 ne => ?_⟩
  have c := cosh_one y0 w0 ne
  refine ⟨div_pos (greenA_pos' α1 c) (by positivity), ?_⟩
  rw [← (dir_eq y0 w0 ne).2, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h _ c) (by positivity)

lemma coshD_symm (y w : E4) : coshD y w = coshD w y := by
  unfold coshD
  rw [show ∑ i, (y i - w i) ^ 2 = ∑ i, (w i - y i) ^ 2 from Finset.sum_congr rfl fun i _ => by ring, mul_right_comm]

lemma KA_symm (α : ℝ) (y w : E4) : KA α y w = KA α w y := by unfold KA; rw [coshD_symm, mul_comm (y 3)]

lemma KA_cont {α : ℝ} (α1 : 1 ≤ α) {z : E4 × E4} (y0 : 0 < z.1 3) (w0 : 0 < z.2 3) (h : z.1 ≠ z.2) : ContinuousAt (fun z : E4 × E4 => KA α z.1 z.2) z := by
  have c1 : ContinuousAt (fun z : E4 × E4 => z.1 3 * z.2 3) z := by fun_prop
  have c2 : ContinuousAt (fun z : E4 × E4 => ∑ i, (z.1 i - z.2 i) ^ 2) z := by fun_prop
  have c3 : ContinuousAt (fun z : E4 × E4 => 2 * z.1 3 * z.2 3) z := by fun_prop
  have c4 : ContinuousAt (fun z : E4 × E4 => coshD z.1 z.2) z := continuousAt_const.add (c2.div c3 (by have := mul_pos (mul_pos two_pos y0) w0; exact this.ne'))
  exact (ContinuousAt.comp (f := fun z : E4 × E4 => coshD z.1 z.2) (AdsT.greenA_cont (by linarith) (cosh_one y0 w0 h)) c4).div c1 (mul_pos y0 w0).ne'

/-- The kernel cut off outside the half-space. -/
noncomputable def KH (α : ℝ) (z : E4 × E4) : ℝ := {z : E4 × E4 | 0 < z.1 3 ∧ 0 < z.2 3 ∧ z.1 ≠ z.2}.indicator (fun z => KA α z.1 z.2) z

lemma KH_meas {α : ℝ} (α1 : 1 ≤ α) : Measurable (KH α) := by
  have o : IsOpen {z : E4 × E4 | 0 < z.1 3 ∧ 0 < z.2 3 ∧ z.1 ≠ z.2} := by
    have a : Continuous fun z : E4 × E4 => z.1 3 := by fun_prop
    have b : Continuous fun z : E4 × E4 => z.2 3 := by fun_prop
    have h1 : IsOpen {z : E4 × E4 | 0 < z.1 3} := isOpen_lt continuous_const a
    have h2 : IsOpen {z : E4 × E4 | 0 < z.2 3} := isOpen_lt continuous_const b
    have h3 : IsOpen {z : E4 × E4 | z.1 ≠ z.2} := isOpen_ne_fun continuous_fst continuous_snd
    exact h1.inter (h2.inter h3)
  classical
  unfold KH
  have : (fun z : E4 × E4 => {z : E4 × E4 | 0 < z.1 3 ∧ 0 < z.2 3 ∧ z.1 ≠ z.2}.indicator (fun z => KA α z.1 z.2) z) = {z : E4 × E4 | 0 < z.1 3 ∧ 0 < z.2 3 ∧ z.1 ≠ z.2}.piecewise (fun z => KA α z.1 z.2) 0 := (Set.piecewise_eq_indicator).symm
  rw [this]
  exact ContinuousOn.measurable_piecewise (fun z hz => (KA_cont α1 hz.1 hz.2.1 hz.2.2).continuousWithinAt) continuousOn_const o.measurableSet

lemma KH_eq {α : ℝ} {z : E4 × E4} (y0 : 0 < z.1 3) (w0 : 0 < z.2 3) (h : z.1 ≠ z.2) : KH α z = KA α z.1 z.2 := Set.indicator_of_mem (s := {z : E4 × E4 | 0 < z.1 3 ∧ 0 < z.2 3 ∧ z.1 ≠ z.2}) ⟨y0, w0, h⟩ _

lemma greenDir_le {y w : E4} (y0 : 0 < y 3) (w0 : 0 < w 3) : greenDir y w ≤ 1 / (4 * Real.pi ^ 2) * ‖y - w‖ ^ (-(2 : ℝ)) := by
  have pi0 := Real.pi_pos
  unfold greenDir greenFlat
  have p : 0 ≤ 1 / (4 * Real.pi ^ 2 * ∑ i, (y i - refl3 w i) ^ 2) := by positivity
  refine (sub_le_self _ p).trans ?_
  by_cases h : y = w
  · subst h; simp
  have n : 0 < ‖y - w‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have e : ‖y - w‖ ^ (2 : ℝ) = ‖y - w‖ ^ 2 := by norm_cast
  rw [Real.rpow_neg n.le, e, one_div, one_div, mul_inv]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖(y - w) i‖
  have : ‖y - w‖ ≤ ‖(y - w) i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi
  calc ‖y - w‖ ^ 2 ≤ ‖(y - w) i‖ ^ 2 := by gcongr
    _ = (y i - w i) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; rfl
    _ ≤ _ := Finset.single_le_sum (f := fun i => (y i - w i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- `KH(y, ·)` is locally integrable. -/
lemma KH_loc {α : ℝ} (α1 : 1 ≤ α) (y : E4) : LocallyIntegrable fun w => KH α (y, w) := by
  obtain ⟨C, C0, h⟩ := KA_le α1
  have pi0 := Real.pi_pos
  have L : LocallyIntegrable fun w : E4 => KH α (y, y + w) := by
    refine locallyIntegrable_of_norm_le_rpow (C := C * (1 / (4 * Real.pi ^ 2))) (α := 2) (by simp) (by simp; norm_num) (ae_of_all _ fun w => ?_) ((KH_meas α1).comp (by fun_prop)).aestronglyMeasurable
    by_cases k : 0 < y 3 ∧ 0 < (y + w) 3 ∧ y ≠ y + w
    · rw [KH_eq k.1 k.2.1 k.2.2]
      obtain ⟨h1, h2⟩ := h _ _ k.1 k.2.1 k.2.2
      rw [Real.norm_eq_abs, abs_of_pos h1, mul_assoc]
      refine h2.trans (mul_le_mul_of_nonneg_left ((greenDir_le k.1 k.2.1).trans (le_of_eq ?_)) C0.le)
      rw [show y - (y + w) = -w by abel, norm_neg]
    · rw [show KH α (y, y + w) = 0 from Set.indicator_of_notMem (by exact k) _, norm_zero]; positivity
  have mp : Measure.map (Homeomorph.addLeft y) (volume : Measure E4) = volume := (measurePreserving_add_left volume y).map_eq
  rw [← mp, locallyIntegrable_map_homeomorph]
  exact L

/-- The potential of `f`. -/
noncomputable def uG (α : ℝ) (f : E4 → ℝ) (y : E4) : ℝ := ∫ w, KH α (y, w) * f w

lemma KH_nn {α : ℝ} (α1 : 1 ≤ α) (z : E4 × E4) : 0 ≤ KH α z := by
  obtain ⟨C, C0, h⟩ := KA_le α1
  exact Set.indicator_nonneg (s := {z : E4 × E4 | 0 < z.1 3 ∧ 0 < z.2 3 ∧ z.1 ≠ z.2}) (fun z hz => (h _ _ hz.1 hz.2.1 hz.2.2).1.le) z

lemma KH_symm (α : ℝ) (y w : E4) : KH α (y, w) = KH α (w, y) := by
  unfold KH Set.indicator
  by_cases k : 0 < y 3 ∧ 0 < w 3 ∧ y ≠ w
  · rw [ite_eq_left (by exact k), ite_eq_left (by exact ⟨k.2.1, k.1, k.2.2.symm⟩)]; exact KA_symm α y w
  · rw [ite_eq_right (by exact k), ite_eq_right (by exact fun q => k ⟨q.2.1, q.1, q.2.2.symm⟩)]

lemma uG_int {α : ℝ} (α1 : 1 ≤ α) {f : E4 → ℝ} (cf : Continuous f) (kf : HasCompactSupport f) (y : E4) : Integrable fun w => KH α (y, w) * f w := by
  have := (KH_loc α1 y).integrable_smul_left_of_hasCompactSupport cf kf
  simpa only [smul_eq_mul, mul_comm] using this

lemma abs_in {f : E4 → ℝ} (hf : Inside f) : Inside fun y => |f y| := ⟨hf.1.abs, hf.2.1.abs, by rw [tsupport, show Function.support (fun y => |f y|) = Function.support f by ext; simp]; exact hf.2.2⟩

lemma KH_TG {α : ℝ} {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) : ∀ᵐ z : E4 × E4, f z.1 * h z.2 * KA α z.1 z.2 = f z.1 * h z.2 * KH α z := by
  filter_upwards [diag_null] with z ne
  by_cases k : f z.1 = 0 ∨ h z.2 = 0
  · rcases k with k | k <;> simp [k]
  obtain ⟨k1, k2⟩ := not_or.1 k
  rw [KH_eq (hf.2.2 (subset_tsupport _ k1)) (hh.2.2 (subset_tsupport _ k2)) ne]

lemma TG_int {α : ℝ} (α1 : 1 ≤ α) {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) : Integrable fun z : E4 × E4 => f z.1 * h z.2 * KH α z := by
  obtain ⟨C, C0, H⟩ := KA_le α1
  have I := ((greens.2.2.2 _ _ (cube_in (abs_in hf)) (cube_in (abs_in hh))).2).const_mul C
  refine I.mono' (((hf.1.comp continuous_fst).mul (hh.1.comp continuous_snd)).aestronglyMeasurable.mul (KH_meas α1).aestronglyMeasurable) ?_
  filter_upwards [diag_null] with z ne
  by_cases k : f z.1 = 0 ∨ h z.2 = 0
  · rcases k with k | k <;> simp [k, dens]
  obtain ⟨k1, k2⟩ := not_or.1 k
  have y0 : 0 < z.1 3 := hf.2.2 (subset_tsupport _ k1)
  have w0 : 0 < z.2 3 := hh.2.2 (subset_tsupport _ k2)
  obtain ⟨h1, h2⟩ := H _ _ y0 w0 ne
  rw [KH_eq y0 w0 ne, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1]
  have e : dens green2 (fun y => |f y| * y 3 ^ 3) (fun y => |h y| * y 3 ^ 3) z = |f z.1| * |h z.2| * greenDir z.1 z.2 := by
    rw [← (dir_eq y0 w0 ne).2]; unfold dens; field_simp
  rw [e]
  calc _ ≤ |f z.1| * |h z.2| * (C * greenDir z.1 z.2) := by gcongr
    _ = _ := by ring

/-- **`TG` as an integral of the potential.** -/
lemma uG_TG {α : ℝ} (α1 : 1 ≤ α) {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) : TG α f h = ∫ y, uG α f y * h y := by
  unfold TG
  rw [integral_congr_ae (KH_TG hf hh), Measure.volume_eq_prod, integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact TG_int α1 hf hh)]
  congr 1; ext w
  unfold uG
  rw [← integral_mul_const]
  congr 1; ext y
  rw [KH_symm]; ring

lemma TG_symm (α : ℝ) (f h : E4 → ℝ) : TG α f h = TG α h f := by
  unfold TG
  rw [Measure.volume_eq_prod, ← integral_prod_swap]
  congr 1; ext z
  simp only [Prod.fst_swap, Prod.snd_swap]; rw [KA_symm]; ring

lemma uG_nn {α : ℝ} (α1 : 1 ≤ α) {f : E4 → ℝ} (f0 : ∀ y, 0 ≤ f y) (y : E4) : 0 ≤ uG α f y := integral_nonneg fun w => mul_nonneg (KH_nn α1 _) (f0 w)

end RealTime.AdsM
