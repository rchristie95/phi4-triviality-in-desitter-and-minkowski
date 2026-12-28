import FixedCoupling.RgAuB1
/-! Audit, part 2: for every continuous `F` of polynomial growth, `⟨F(c X, φ(h₁), …, φ(h_k))⟩` in the boxes converges, along all cubes, to the integral in the state. -/
open MeasureTheory Filter Topology FlatTriviality
namespace RgAu
open Rg DSTriviality DSTriviality.PhiFour
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)

variable {l b a t : ℝ} {σ : ProbabilityMeasure (Site → ℝ)}

/-- The average against `h`. -/
noncomputable def fl (a : ℝ) (h : C(S4, ℝ)) (φ : Site → ℝ) : ℝ := a ^ 3 * sphField a h φ
/-- The vector. -/
noncomputable def vec (a c : ℝ) {k : ℕ} (h : Fin k → C(S4, ℝ)) (φ : Site → ℝ) : ℝ × (Fin k → ℝ) := (c * fl a 1 φ, fun i => fl a (h i) φ)

noncomputable def wt (a : ℝ) (h : C(S4, ℝ)) (x : Z4) : ℝ := bxS_w a x * h (stereo fun i => a * x i)

lemma fl_eq (h : C(S4, ℝ)) (φ : Site → ℝ) : fl a h φ = ∑' x : Z4, wt a h x * φ x := by
  unfold fl sphField
  rw [← tsum_mul_left]
  exact tsum_congr fun x => by unfold wt bxS_w cf; ring

lemma fl_meas (h : C(S4, ℝ)) : Measurable (fl a h) := by
  unfold fl sphField
  exact (Measurable.tsum fun x => (measurable_const.mul (measurable_pi_apply x))).const_mul _

lemma vec_meas (c : ℝ) {k : ℕ} (h : Fin k → C(S4, ℝ)) : Measurable (vec a c h) :=
  ((fl_meas 1).const_mul _).prodMk (Measurable.of_eval fun i => fl_meas (h i))

lemma fl_ext (n : ℕ) (h : C(S4, ℝ)) (φ : zb n → ℝ) : fl a h (Phi4.ext (zb n) φ) = lin (fun x : zb n => wt a h x) φ := by
  rw [fl_eq, tsum_eq_sum (s := zb n) fun x hx => by rw [Phi4.ext_out φ hx, mul_zero], ← Finset.sum_coe_sort]
  unfold lin
  exact Finset.sum_congr rfl fun x _ => by rw [Phi4.ext_in]

/-- Averages of the finite-volume law. -/
lemma law_bE (hl : 0 < l) (n : ℕ) {F : (Site → ℝ) → ℝ} (hF : Measurable F) :
    ∫ φ, F φ ∂(Phi4.law (2 * b) 1 (0, t) a (show 0 < l / 4 by positivity) (zb n) : Measure (Site → ℝ)) = bE l b a t n fun φ => F (Phi4.ext (zb n) φ) := by
  have hl4 : 0 < l / 4 := by positivity
  rw [Phi4.law_ev hl4 (zb n) hF fun φ => rfl]
  have q := GS.ev_avg (mu := 2 * b) hl4 (Matrix.of fun x y : zb n => GS.cp 1 (0, t) a x y) fun φ => F (Phi4.ext (zb n) φ)
  rw [show 4 * (l / 4) = l by ring] at q
  refine q.trans ?_
  unfold bE
  congr 1
  ext x y
  rw [bx_KL_apply, Matrix.of_apply]
  have := siteK_cp 1 t a x y
  simpa using this.symm

lemma wt_le (a0 : 0 < a) {C : ℝ} (C0 : 0 < C) {h : C(S4, ℝ)} (hC : ∀ p, |h p| ≤ C) (x : Z4) : |C⁻¹ * wt a h x| ≤ bxS_w a x := by
  unfold wt
  have w := bxS_w_nn a0 x
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 C0), abs_of_nonneg w]
  have := hC (stereo fun i => a * x i)
  rw [inv_mul_le_iff₀ C0, mul_comm C]
  exact mul_le_mul_of_nonneg_left this w

/-- Mixed moments. -/
lemma mom_lim (hl : 0 < l) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : 0 ≤ t) (h : bx_IsSt l b a t σ) {m : ℕ} (g : Fin m → C(S4, ℝ)) :
    Tendsto (fun n => bE l b a t n fun φ => ∏ i, fl a (g i) (Phi4.ext (zb n) φ)) atTop (𝓝 (∫ φ : Site → ℝ, ∏ i, fl a (g i) φ ∂(σ : Measure (Site → ℝ)))) := by
  obtain ⟨C, C1, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ i p, |g i p| ≤ C := by
    refine ⟨1 + ∑ i, ‖g i‖, by positivity, fun i p => ?_⟩
    have := Finset.single_le_sum (f := fun i => ‖g i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have h2 := (g i).norm_coe_le_norm p
    rw [Real.norm_eq_abs] at h2
    linarith
  have L := (box_lim (b := b) hl a0 a1 t0 h (g := fun i x => C⁻¹ * wt a (g i) x) fun i x => wt_le a0 C1 (hC i) x).const_mul (C ^ m)
  have C0 := C1.ne'
  have e : ∀ i φ, fl a (g i) φ = C * ∑' x : Z4, C⁻¹ * wt a (g i) x * φ x := fun i φ => by
    rw [fl_eq, ← tsum_mul_left]; exact tsum_congr fun x => by field_simp
  have e2 : ∀ i n (φ : zb n → ℝ), fl a (g i) (Phi4.ext (zb n) φ) = C * lin (fun x : zb n => C⁻¹ * wt a (g i) x) φ := fun i n φ => by
    rw [fl_ext]; unfold lin; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by field_simp
  have p : ∀ f : Fin m → ℝ, ∏ i, (C * f i) = C ^ m * ∏ i, f i := fun f => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [e2, p]
  simp only [e, p]
  rw [integral_const_mul]
  refine L.congr fun n => ?_
  unfold bE
  exact (avg_smul' _ _ _).symm

lemma fl_le (a0 : 0 < a) (a1 : a ≤ 1) (t0 : 0 ≤ t) (hl : 0 < l) (h : bx_IsSt l b a t σ) {C : ℝ} {g : C(S4, ℝ)} (hC : ∀ p, |g p| ≤ C) :
    ∀ᵐ φ ∂(σ : Measure (Site → ℝ)), |fl a g φ| ≤ C * Phi4.NN a φ := by
  filter_upwards [Phi4.good_ae a0 a1 (show (0 : ℝ × ℝ) ≤ (0, t) from ⟨le_rfl, t0⟩) (bxS_isSt hl h)] with φ hφ
  have hs : Summable fun x : Z4 => Spin.Om a x ^ 3 * |φ x| := hφ
  rw [fl_eq, ← Real.norm_eq_abs]
  unfold Phi4.NN
  rw [← tsum_mul_left]
  refine tsum_of_norm_bounded (hs.mul_left C).hasSum fun x => ?_
  have o := pow_pos (Spin.Om_pos a x) 3
  have a3 : a ^ 3 ≤ 1 := pow_le_one₀ a0.le a1
  have a30 : 0 < a ^ 3 := by positivity
  have := hC (stereo fun i => a * x i)
  have C0 := (abs_nonneg _).trans this
  rw [Real.norm_eq_abs, abs_mul]
  unfold wt bxS_w
  rw [cf_Om, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3 * Spin.Om a x ^ 3)]
  calc _ ≤ 1 * Spin.Om a x ^ 3 * C * |φ x| := by gcongr
    _ = _ := by ring

/-- **The boxes converge to the state**, for all continuous functions of polynomial growth. -/
theorem G_lim (hl : 0 < l) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : 0 ≤ t) (h : bx_IsSt l b a t σ) (c : ℝ) {k : ℕ} (g : Fin k → C(S4, ℝ))
    {F : ℝ × (Fin k → ℝ) → ℝ} (cF : Continuous F) {A : ℝ} {m : ℕ} (hF : ∀ x, |F x| ≤ A * (1 + ‖x‖) ^ m) :
    Tendsto (fun n => bE l b a t n fun φ => F (vec a c g (Phi4.ext (zb n) φ))) atTop (𝓝 (∫ φ, F (vec a c g φ) ∂(σ : Measure (Site → ℝ)))) := by
  have hl4 : 0 < l / 4 := by positivity
  have mv : Measurable (vec a c g) := vec_meas c g
  let P : ℕ → Measure (Site → ℝ) := fun n => (Phi4.law (2 * b) 1 (0, t) a hl4 (zb n) : Measure (Site → ℝ))
  have pP : ∀ n, IsProbabilityMeasure (P n) := fun n => inferInstanceAs (IsProbabilityMeasure (Phi4.law (2 * b) 1 (0, t) a hl4 (zb n) : Measure (Site → ℝ)))
  have p1 : ∀ n, IsProbabilityMeasure ((P n).map (vec a c g)) := fun n => (Measure.isProbabilityMeasure_map_iff mv.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure ((σ : Measure (Site → ℝ)).map (vec a c g)) := (Measure.isProbabilityMeasure_map_iff mv.aemeasurable).2 inferInstance
  have hE : ∀ u : ℝ, Integrable (fun x : ℝ × (Fin k → ℝ) => Real.exp (u * ‖x‖)) ((σ : Measure (Site → ℝ)).map (vec a c g)) := fun u => by
    have cc : Continuous fun x : ℝ × (Fin k → ℝ) => Real.exp (u * ‖x‖) := by fun_prop
    rw [integrable_map_measure cc.aestronglyMeasurable mv.aemeasurable]
    set B : ℝ := |c| + ∑ i, ‖g i‖ with hB
    have B0 : 0 ≤ B := by positivity
    refine (Phi4.NN_exp a0 a1 (show (0 : ℝ × ℝ) ≤ (0, t) from ⟨le_rfl, t0⟩) (bxS_isSt hl h) (|u| * B)).mono' (cc.measurable.comp mv).aestronglyMeasurable ?_
    have h1 := fl_le a0 a1 t0 hl h (g := 1) (C := 1) fun p => by simp
    have h2 : ∀ᵐ φ ∂(σ : Measure (Site → ℝ)), ∀ i, |fl a (g i) φ| ≤ ‖g i‖ * Phi4.NN a φ := ae_all_iff.2 fun i => fl_le a0 a1 t0 hl h fun p => (g i).norm_coe_le_norm p
    filter_upwards [h1, h2] with φ e1 e2
    have N0 : 0 ≤ Phi4.NN a φ := Phi4.NN_nonneg φ
    have n : ‖vec a c g φ‖ ≤ B * Phi4.NN a φ := by
      refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
      · change |c * fl a 1 φ| ≤ _
        rw [abs_mul]
        have : |c| ≤ B := le_add_of_nonneg_right (by positivity)
        calc _ ≤ |c| * (1 * Phi4.NN a φ) := by gcongr
          _ ≤ B * Phi4.NN a φ := by rw [one_mul]; gcongr
      · change |fl a (g i) φ| ≤ _
        have : ‖g i‖ ≤ B := (Finset.single_le_sum (f := fun i => ‖g i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (abs_nonneg c))
        exact (e2 i).trans (by gcongr)
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    calc _ ≤ |u| * ‖vec a c g φ‖ := by gcongr; exact le_abs_self u
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have cv : ∀ (m e : ℕ) (i : Fin m → Fin k), bx_Cv (fun n => (P n).map (vec a c g)) ((σ : Measure (Site → ℝ)).map (vec a c g)) fun x => x.1 ^ e * ∏ j, x.2 (i j) := fun m e i => by
    have cc := bx_mono_cont e i
    let g' : Fin (e + m) → C(S4, ℝ) := Fin.append (fun _ => 1) fun j => g (i j)
    have eq : ∀ φ : Site → ℝ, (vec a c g φ).1 ^ e * ∏ j, (vec a c g φ).2 (i j) = c ^ e * ∏ j, fl a (g' j) φ := fun φ => by
      rw [Fin.prod_univ_add]
      simp only [g', Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      change (c * fl a 1 φ) ^ e * ∏ j, fl a (g (i j)) φ = _
      rw [mul_pow]; ring
    refine ⟨fun n => ?_, ?_, ?_⟩
    · refine (integrable_map_measure cc.aestronglyMeasurable mv.aemeasurable).2 ?_
      refine Phi4.law_int hl4 (zb n) (cc.measurable.comp mv) ?_
      simp only [Function.comp_apply, eq, fl_ext]
      unfold lin
      exact (Spin.Tm.const _).mul (Spin.Tm.prod _ fun j => GS.tm_lin _)
    · refine ((hE 1).const_mul (((e + m).factorial : ℝ) * Real.exp 1)).mono' cc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      have p := Real.pow_div_factorial_le_exp (1 + ‖x‖) (by positivity) (e + m)
      rw [div_le_iff₀ (by positivity), Real.exp_add] at p
      have := bx_mono_le e i x
      rw [Real.norm_eq_abs, one_mul]
      linarith
    · rw [integral_map mv.aemeasurable cc.aestronglyMeasurable]
      simp only [eq]
      rw [integral_const_mul]
      refine ((mom_lim hl a0 a1 t0 h g').const_mul (c ^ e)).congr fun n => ?_
      rw [integral_map mv.aemeasurable cc.aestronglyMeasurable]
      have := law_bE (b := b) (a := a) (t := t) hl n (cc.measurable.comp mv)
      simp only [Function.comp_apply, eq] at this
      simp only [eq]
      refine Eq.trans ?_ this.symm
      unfold bE
      exact (avg_smul' _ _ _).symm
  have key := (bx_mom_method cv hE cF hF).l
  rw [integral_map mv.aemeasurable cF.aestronglyMeasurable] at key
  refine key.congr fun n => ?_
  rw [integral_map mv.aemeasurable cF.aestronglyMeasurable]
  exact law_bE hl n (cF.measurable.comp mv)
end RgAu
