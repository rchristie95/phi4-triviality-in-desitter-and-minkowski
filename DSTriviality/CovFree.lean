module

public import DSTriviality.PosLim

/-!
# The massless free covariance as the limit

`free f g = ∬ f(x) g(y)/|x - y|² / ∬_{[-1,1]⁸} 1/|x - y|²`, and `cov_free`: covariances of the smeared fields converge to it if the block averages do.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal CompactlySupported

namespace DSTriviality.Flat

open Current Hankel FlatTriviality

/-- The covariance of the massless free field, normalised on the cube `[-1,1]⁴`. -/
noncomputable def free (f g : Test) : ℝ := (∫ z, f z.1 * g z.2 ∂kmu) / (kmu (bx 1)).toReal

lemma bx_iff {R : ℝ} (hR : 0 ≤ R) (z : PP) : z ∈ bx R ↔ ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hR, pi_norm_le_iff_of_nonneg hR]; exact forall_and

lemma bx_meas (R : ℝ) : MeasurableSet (bx R) := by
  have : bx R = ⋂ i : Fin 4, {z : PP | |z.1 i| ≤ R} ∩ {z : PP | |z.2 i| ≤ R} := by ext z; simp [bx, forall_and]
  rw [this]
  exact MeasurableSet.iInter fun i => (measurableSet_le (by fun_prop) measurable_const).inter (measurableSet_le (by fun_prop) measurable_const)

lemma bx_pos : 0 < (kmu (bx 1)).toReal := by
  refine ENNReal.toReal_pos (fun h => ?_) (kmu_bx 1).ne
  unfold kmu at h
  rw [withDensity_apply_eq_zero kf_meas.ennreal_ofReal] at h
  have o : IsOpen {z : PP | ∀ i, z.1 i ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ z.2 i ∈ Set.Ioo (-1 : ℝ) (-(1 / 2))} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : PP => z.1 i)).inter (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : PP => z.2 i))
  refine (o.measure_pos vp ⟨(fun _ => 3 / 4, fun _ => -(3 / 4)), fun i => by constructor <;> constructor <;> norm_num⟩).ne' (measure_mono_null (t := {z | ENNReal.ofReal (kf z) ≠ 0} ∩ bx 1) (fun z hz => ⟨?_, fun i => ?_⟩) h)
  · change ENNReal.ofReal (kf z) ≠ 0
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    have : 0 < ∑ j, (z.1 j - z.2 j) ^ 2 := sum_pos (fun j _ => by
      have := (hz j).1.1; have := (hz j).2.2
      exact pow_pos (by linarith) 2) univ_nonempty
    unfold kf; have := Real.pi_pos; positivity
  · have a := hz i
    exact ⟨abs_le.2 ⟨by linarith [a.1.1], a.1.2.le⟩, abs_le.2 ⟨a.2.1.le, by linarith [a.2.2]⟩⟩

/-- The function `min 1 (c + j (1 - |y|))₊`. -/
noncomputable def bump (c : ℝ) (hc : c ≤ 1) (j : ℕ) : Test :=
  ⟨⟨fun y => max 0 (min 1 (c + (j + 1) * (1 - ‖y‖))), by fun_prop⟩, HasCompactSupport.intro (isCompact_closedBall 0 2) fun y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    have : c + ((j : ℝ) + 1) * (1 - ‖y‖) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact max_eq_left ((min_le_right _ _).trans this)⟩

lemma bump_eq {c : ℝ} (hc : c ≤ 1) (j : ℕ) (y : Fin 4 → ℝ) : bump c hc j y = max 0 (min 1 (c + (j + 1) * (1 - ‖y‖))) := rfl

lemma bump_nonneg {c : ℝ} (hc : c ≤ 1) (j : ℕ) (y : Fin 4 → ℝ) : 0 ≤ bump c hc j y := le_max_left _ _

lemma bump_le {c : ℝ} (hc : c ≤ 1) (j : ℕ) (y : Fin 4 → ℝ) : bump c hc j y ≤ 1 := by
  rw [bump_eq]; exact max_le zero_le_one (min_le_left _ _)

lemma bump_mul {c : ℝ} (hc : c ≤ 1) (j : ℕ) (y z : Fin 4 → ℝ) : bump c hc j y * bump c hc j z ≤ 1 :=
  (mul_le_of_le_one_right (bump_nonneg hc j y) (bump_le hc j z)).trans (bump_le hc j y)

lemma bump_out {c : ℝ} (hc : c ≤ 1) (j : ℕ) {y : Fin 4 → ℝ} (hy : 2 < ‖y‖) : bump c hc j y = 0 := by
  have : c + ((j : ℝ) + 1) * (1 - ‖y‖) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rw [bump_eq]; exact max_eq_left ((min_le_right _ _).trans this)

lemma bump_lim {c : ℝ} (hc : c ≤ 1) {y : Fin 4 → ℝ} (hy : ‖y‖ ≠ 1) : Tendsto (fun j => bump c hc j y) atTop (𝓝 ((Metric.closedBall 0 1).indicator 1 y)) := by
  have J : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  rcases lt_or_gt_of_ne hy with h | h
  · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 h.le)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(J.atTop_mul_const (by linarith : 0 < 1 - ‖y‖)).eventually_ge_atTop (1 - c)] with j hj
    rw [bump_eq, min_eq_left (by linarith), max_eq_right zero_le_one]; rfl
  · rw [Set.indicator_of_notMem fun k => not_le.2 h (mem_closedBall_zero_iff.1 k)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(J.atTop_mul_const (by linarith : 0 < ‖y‖ - 1)).eventually_ge_atTop c] with j hj
    rw [bump_eq, max_eq_left ((min_le_right _ _).trans (by nlinarith))]

lemma ae_kmu {p : PP → Prop} (h : ∀ᵐ z ∂vp, p z) : ∀ᵐ z ∂kmu, p z := (withDensity_absolutelyContinuous _ _).ae_le h

lemma sph_ae : ∀ᵐ z ∂kmu, ‖z.1‖ ≠ 1 ∧ ‖z.2‖ ≠ 1 := by
  have a : ∀ᵐ y : Fin 4 → ℝ, ‖y‖ ≠ 1 := by
    rw [ae_iff]
    have : {y : Fin 4 → ℝ | ¬‖y‖ ≠ 1} = Metric.sphere 0 1 := by ext y; simp
    rw [this]; exact Measure.addHaar_sphere _ _ _
  refine ae_kmu ?_
  have b := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Fin 4 → ℝ))) (ν := (volume : Measure (Fin 4 → ℝ)))).ae a
  have c := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Fin 4 → ℝ))) (ν := (volume : Measure (Fin 4 → ℝ)))).ae a
  exact b.and c

lemma bump_int {c : ℝ} (hc : c ≤ 1) : Tendsto (fun j => ∫ z, bump c hc j z.1 * bump c hc j z.2 ∂kmu) atTop (𝓝 (kmu (bx 1)).toReal) := by
  have e : (kmu (bx 1)).toReal = ∫ z, (bx 1).indicator 1 z ∂kmu := by rw [integral_indicator_one (bx_meas 1)]; rfl
  rw [e]
  refine tendsto_integral_of_dominated_convergence ((bx 2).indicator 1) (fun j => ?_) ((integrable_indicator_iff (bx_meas 2)).2 (integrableOn_const (kmu_bx 2).ne)) (fun j => ae_of_all _ fun z => ?_) ?_
  · exact (((bump c hc j).continuous.comp continuous_fst).mul ((bump c hc j).continuous.comp continuous_snd)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (bump_nonneg _ _ _) (bump_nonneg _ _ _))]
    by_cases h : z ∈ bx 2
    · rw [Set.indicator_of_mem h]; exact bump_mul _ _ _ _
    · rw [Set.indicator_of_notMem h]
      rw [bx_iff zero_le_two, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · rw [bump_out hc j h, zero_mul]
      · rw [bump_out hc j h, mul_zero]
  · filter_upwards [sph_ae] with z hz
    have := (bump_lim hc hz.1).mul (bump_lim hc hz.2)
    convert this using 2
    by_cases h : z ∈ bx 1
    · obtain ⟨a, b⟩ := (bx_iff zero_le_one z).1 h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem (mem_closedBall_zero_iff.2 a), Set.indicator_of_mem (mem_closedBall_zero_iff.2 b)]; simp
    · rw [Set.indicator_of_notMem h]
      rw [bx_iff zero_le_one, not_and_or] at h
      rcases h with h | h
      · rw [Set.indicator_of_notMem fun k => h (mem_closedBall_zero_iff.1 k), zero_mul]
      · rw [Set.indicator_of_notMem (a := z.2) fun k => h (mem_closedBall_zero_iff.1 k), mul_zero]



lemma pt_norm {L : ℕ} (hL : 1 ≤ L) (x : Z4) : ‖pt L x‖ ≤ 1 ↔ x ∈ zb L := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [pi_norm_le_iff_of_nonneg zero_le_one, mem_zb, nrm_le]
  refine forall_congr' fun i => ?_
  unfold pt
  rw [Real.norm_eq_abs, abs_div, abs_of_pos L0, div_le_one L0, ← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast Iff.rfl

lemma nu_sum {S : Z4 → ℝ} {L : ℕ} {V : Finset Z4} {f g : Test} (hf : ∀ x ∉ V, f (pt L x) = 0) (hg : ∀ x ∉ V, g (pt L x) = 0) :
    nu S L f g = ∑ x ∈ V, ∑ y ∈ V, f (pt L x) * g (pt L y) * S (x - y) := by
  unfold nu
  rw [tsum_eq_sum (s := V) fun x hx => by simp [hf x hx]]
  exact sum_congr rfl fun x _ => tsum_eq_sum fun y hy => by rw [hg y hy, mul_zero, zero_mul]

lemma sg_low {S : Z4 → ℝ} (S0 : ∀ x, 0 ≤ S x) {L : ℕ} (hL : 1 ≤ L) (j : ℕ) : nu S L (bump 0 zero_le_one j) (bump 0 zero_le_one j) ≤ sg S L := by
  have v : ∀ x ∉ zb L, bump 0 zero_le_one j (pt L x) = 0 := fun x hx => by
    have : 1 < ‖pt L x‖ := not_le.1 fun k => hx ((pt_norm hL x).1 k)
    rw [bump_eq]
    exact max_eq_left ((min_le_right _ _).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) j]))
  rw [nu_sum v v]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_of_le_one_left (S0 _) (bump_mul _ _ _ _)

lemma sg_up {S : Z4 → ℝ} (S0 : ∀ x, 0 ≤ S x) {L : ℕ} (hL : 1 ≤ L) (j : ℕ) : sg S L ≤ nu S L (bump 1 le_rfl j) (bump 1 le_rfl j) := by
  classical
  obtain ⟨V, hV⟩ := supp hL (bump 1 le_rfl j)
  have v : ∀ x ∉ V ∪ zb L, bump 1 le_rfl j (pt L x) = 0 := fun x hx => hV x fun k => hx (mem_union_left _ k)
  have o : ∀ x ∈ zb L, bump 1 le_rfl j (pt L x) = 1 := fun x hx => by
    have := (pt_norm hL x).2 hx
    rw [bump_eq, min_eq_left (by nlinarith [Nat.cast_nonneg (α := ℝ) j]), max_eq_right zero_le_one]
  rw [nu_sum v v]
  have nn : ∀ x y, 0 ≤ bump 1 le_rfl j (pt L x) * bump 1 le_rfl j (pt L y) * S (x - y) := fun x y => mul_nonneg (mul_nonneg (bump_nonneg _ _ _) (bump_nonneg _ _ _)) (S0 _)
  calc sg S L = ∑ x ∈ zb L, ∑ y ∈ zb L, bump 1 le_rfl j (pt L x) * bump 1 le_rfl j (pt L y) * S (x - y) :=
        sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [o x hx, o y hy, one_mul, one_mul]
    _ ≤ ∑ x ∈ zb L, ∑ y ∈ V ∪ zb L, bump 1 le_rfl j (pt L x) * bump 1 le_rfl j (pt L y) * S (x - y) :=
        sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg subset_union_right fun y _ _ => nn x y
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset_union_right fun x _ _ => sum_nonneg fun y _ => nn x y

/-- The variance of the sum over a box. -/
theorem sg_lim {S : ℕ → Z4 → ℝ} (S0 : ∀ n x, 0 ≤ S n x) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {N : ℕ → ℝ} (N0 : ∀ n, 0 < N n)
    (hb : ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB (S n) (L n / m) k / N n) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j))) :
    Tendsto (fun n => sg (S n) (L n) / N n) atTop (𝓝 (kmu (bx 1)).toReal) := by
  have P := fun f g => pos_lim S0 hL N0 hb f g
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨j, hj⟩ := ((bump_int zero_le_one).eventually_const_lt ha).exists
    filter_upwards [(P (bump 0 zero_le_one j) (bump 0 zero_le_one j)).eventually_const_lt hj, hL.eventually_ge_atTop 1] with n hn l1
    exact hn.trans_le (div_le_div_of_nonneg_right (sg_low (S0 n) l1 j) (N0 n).le)
  · obtain ⟨j, hj⟩ := ((bump_int le_rfl).eventually_lt_const ha).exists
    filter_upwards [(P (bump 1 le_rfl j) (bump 1 le_rfl j)).eventually_lt_const hj, hL.eventually_ge_atTop 1] with n hn l1
    exact (div_le_div_of_nonneg_right (sg_up (S0 n) l1 j) (N0 n).le).trans_lt hn

/-- **Convergence to the massless free covariance.** -/
theorem cov_free {S : ℕ → Z4 → ℝ} (S0 : ∀ n x, 0 ≤ S n x) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {N : ℕ → ℝ} (N0 : ∀ n, 0 < N n)
    (hb : ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB (S n) (L n / m) k / N n) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j))) (f g : Test) :
    Tendsto (fun n => cov (S n) (L n) f g) atTop (𝓝 (free f g)) := by
  have P := fun f g => pos_lim S0 hL N0 hb f g
  have s := sg_lim S0 hL N0 hb
  refine ((P f g).div s bx_pos.ne').congr fun n => ?_
  change nu _ _ _ _ / N n / (_ / N n) = nu _ _ _ _ / _
  rw [div_div_div_cancel_right₀ (N0 n).ne']

end DSTriviality.Flat
