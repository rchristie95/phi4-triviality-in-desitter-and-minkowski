import FixedCoupling.RgBxDef
import FixedCoupling.BridgeSphereLaw
import FixedCoupling.RgLat13

/-!
# F0 of `final.md`, the function `c(κ)`, and "the three cases exclude each other"

`bx_quartP_prob`, `bx_sobo_eq`, `bx_sobo_one`, `bx_sobo_invL`; `bx_cκ_anti`; `bx_cases_excl`.
-/

open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality

namespace Rg

/-! ### F0: sanity lemmas -/

theorem bx_quartP_prob (κ : ℝ) : IsProbabilityMeasure (quartP κ) := inferInstance

lemma bx_vv_pos : 0 < bx_vv := by unfold bx_vv; positivity

lemma bx_vv_I4 : bx_vv = I4 := vol_val.symm

/-- The area of the sphere is `8π²/3`. -/
lemma bx_area : area.real Set.univ = bx_vv := by
  unfold bx_vv area
  rw [measureReal_def, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball]
  have G : Real.Gamma (5 / 2 + 1) = 15 / 8 * √Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have p := Real.pi_pos
  have sp : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt p.le
  have s0 : 0 < √Real.pi := Real.sqrt_pos.2 p
  simp [ENNReal.toReal_mul]
  rw [G]
  have : √Real.pi ^ 5 = Real.pi ^ 2 * √Real.pi := by
    calc √Real.pi ^ 5 = (√Real.pi ^ 2) ^ 2 * √Real.pi := by ring
      _ = _ := by rw [sp]
  rw [ENNReal.toReal_ofReal (by positivity), this]; field_simp; norm_num

lemma bx_form_cont {M2 : ℝ} {F G : R5 → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) : Continuous fun p : S4 => F p * (-sphLap G p + M2 * G p) :=
  (c_sph hF).mul ((DSTriviality.S4.lap_cont hG).neg.add (continuous_const.mul (c_sph hG)))

/-- For `h = -ΔF + M²F` the supremum is attained at `F`. -/
theorem bx_sobo_eq {M2 : ℝ} (hM : 0 ≤ M2) {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) :
    bx_sobo M2 (fun p => -sphLap F p + M2 * F p) = ∫ p : S4, F p * (-sphLap F p + M2 * F p) ∂area := by
  have cF := c_sph hF
  have lF : Continuous fun p : S4 => sphLap F p := DSTriviality.S4.lap_cont hF
  have key : ∀ G : R5 → ℝ, ContDiff ℝ 2 G → 2 * ∫ p : S4, (-sphLap F p + M2 * F p) * G p ∂area - ∫ p : S4, G p * (-sphLap G p + M2 * G p) ∂area
      = ∫ p : S4, F p * (-sphLap F p + M2 * F p) ∂area - ∫ p : S4, (F p + (-1) * G p) * (-sphLap (fun x => F x + (-1) * G x) p + M2 * (F p + (-1) * G p)) ∂area := fun G hG => by
    have cG := c_sph hG
    have lG : Continuous fun p : S4 => sphLap G p := DSTriviality.S4.lap_cont hG
    have s := lap_symm hF hG
    have e : ∀ p : S4, (F p + (-1) * G p) * (-sphLap (fun x => F x + (-1) * G x) p + M2 * (F p + (-1) * G p))
        = F p * (-sphLap F p + M2 * F p) + (G p * (-sphLap G p + M2 * G p) + ((-1) * (F p * -sphLap G p) + ((-1) * (G p * -sphLap F p) + (-2 * M2) * (F p * G p)))) := fun p => by
      rw [lap_add hF (contDiff_const.mul hG), lap_smul hG]; ring
    have e' : ∀ p : S4, (-sphLap F p + M2 * F p) * G p = G p * -sphLap F p + M2 * (F p * G p) := fun p => by ring
    simp only [e, e']
    rw [int_ad (g := fun p : S4 => F p * (-sphLap F p + M2 * F p)) (by fun_prop) (by fun_prop), int_ad (g := fun p : S4 => G p * (-sphLap G p + M2 * G p)) (by fun_prop) (by fun_prop),
      int_ad (g := fun p : S4 => (-1) * (F p * -sphLap G p)) (by fun_prop) (by fun_prop), int_ad (g := fun p : S4 => (-1) * (G p * -sphLap F p)) (by fun_prop) (by fun_prop),
      int_ad (g := fun p : S4 => G p * -sphLap F p) (by fun_prop) (by fun_prop)]
    simp only [integral_const_mul]
    rw [s]; ring
  have nn : ∀ G : R5 → ℝ, ContDiff ℝ 2 G → 0 ≤ ∫ p : S4, G p * (-sphLap G p + M2 * G p) ∂area := fun G hG => by
    have cG := c_sph hG
    have lG : Continuous fun p : S4 => sphLap G p := DSTriviality.S4.lap_cont hG
    have e : ∀ p : S4, G p * (-sphLap G p + M2 * G p) = G p * -sphLap G p + M2 * G p ^ 2 := fun p => by ring
    simp only [e]
    rw [int_ad (g := fun p : S4 => G p * -sphLap G p) (by fun_prop) (by fun_prop), integral_const_mul]
    exact add_nonneg (lap_pos hG) (mul_nonneg hM (integral_nonneg fun p => sq_nonneg _))
  refine IsGreatest.csSup_eq ⟨⟨F, hF, ?_⟩, ?_⟩
  · have : ∀ p : S4, (-sphLap F p + M2 * F p) * F p = F p * (-sphLap F p + M2 * F p) := fun p => mul_comm _ _
    simp only [this]; ring
  · rintro v ⟨G, hG, rfl⟩
    rw [key G hG]
    have := nn _ (hF.add ((contDiff_const (c := (-1 : ℝ))).mul hG))
    linarith

theorem bx_sobo_one {M2 : ℝ} (hM : 0 < M2) : bx_sobo M2 (fun _ => 1) = bx_vv / M2 := by
  have h := bx_sobo_eq hM.le (F := fun _ => 1 / M2) contDiff_const
  have e : ∀ p : S4, -sphLap (fun _ => 1 / M2) p + M2 * (1 / M2) = 1 := fun p => by
    rw [lap_const, neg_zero, zero_add, mul_one_div_cancel hM.ne']
  simp only [e] at h
  rw [h, mul_one, integral_const, smul_eq_mul, bx_area]; ring

/-- The covariance of the massless field is that of `LightAll`. -/
theorem bx_sobo_invL {f : R5 → ℝ} (hf : ContDiff ℝ 2 f) (h0 : ∫ p : S4, f p ∂area = 0) : bx_sobo 0 (fun p => f p) = invL (fun p => f p) fun p => f p := by
  obtain ⟨F, hF, c, hc⟩ := DSTriviality.S4.lap_onto (n := 2) le_rfl hf
  have hF' : ContDiff ℝ 2 F := hF
  have c0 : c = 0 := by
    have := solve_c (f := fun p => f p) hF' hc
    rw [h0] at this
    exact (mul_eq_zero.1 this.symm).resolve_right area_p.ne'
  have S : Solves (fun p => f p) F := ⟨hF', c, hc⟩
  have h := bx_sobo_eq (M2 := 0) le_rfl hF'
  have e : ∀ p : S4, -sphLap F p + 0 * F p = f p := fun p => by rw [hc p, c0]; ring
  rw [invL_eq S S]
  simp only [e] at h
  rw [h]
  exact integral_congr_ae (ae_of_all _ fun p => by simp only [hc p, c0, add_zero])

/-! ### The function `c(κ)` -/

lemma bx_cκ_eq (cg κ : ℝ) : bx_cκ cg κ = bx_vv ^ 2 / √cg * DSTriviality.PhiFour.qav I4 (κ * I4) fun y => y ^ 2 := by
  unfold bx_cκ; rw [meanL_eq]

/-- `c(κ)` is strictly decreasing, so `κ` can be read off from `S`; it takes all positive values. -/
theorem bx_cκ_anti {cg : ℝ} (h : 0 < cg) : StrictAnti (bx_cκ cg) ∧ Tendsto (bx_cκ cg) atBot atTop ∧ Tendsto (bx_cκ cg) atTop (𝓝 0) ∧ ∀ κ, 0 < bx_cκ cg κ := by
  have I0 := I4_pos
  have A : 0 < bx_vv ^ 2 / √cg := by have := bx_vv_pos; positivity
  have e : bx_cκ cg = fun κ => bx_vv ^ 2 / √cg * DSTriviality.PhiFour.qav I4 (κ * I4) fun y => y ^ 2 := funext fun κ => bx_cκ_eq cg κ
  have an : StrictAnti (bx_cκ cg) := fun x y hxy => by
    rw [bx_cκ_eq, bx_cκ_eq]
    exact mul_lt_mul_of_pos_left (DSTriviality.PhiFour.qav_anti I0 (mul_lt_mul_of_pos_right hxy I0)) A
  have lt : Tendsto (bx_cκ cg) atTop (𝓝 0) := by
    rw [e]
    have := ((lat_c_zero I0).comp (tendsto_id.atTop_mul_const I0)).const_mul (bx_vv ^ 2 / √cg)
    rwa [mul_zero] at this
  refine ⟨an, ?_, lt, fun κ => ?_⟩
  · rw [e]
    exact ((lat_c_top I0).comp (tendsto_id.atBot_mul_const I0)).const_mul_atTop A
  · have g : 0 ≤ bx_cκ cg (κ + 1) := by
      rw [bx_cκ_eq]
      refine mul_nonneg A.le (div_nonneg (integral_nonneg fun y => ?_) (integral_nonneg fun y => ?_))
      · exact mul_nonneg (sq_nonneg y) (Real.exp_pos _).le
      · exact (Real.exp_pos _).le
    exact g.trans_lt (an (lt_add_one κ))

/-- `c(κ)` takes every positive value exactly once. -/
theorem bx_cκ_onto {cg : ℝ} (h : 0 < cg) {s : ℝ} (hs : 0 < s) : ∃! κ, bx_cκ cg κ = s := by
  have I0 := I4_pos
  obtain ⟨an, l1, l2, -⟩ := bx_cκ_anti h
  have c : Continuous (bx_cκ cg) := by
    have e : bx_cκ cg = fun κ => bx_vv ^ 2 / √cg * DSTriviality.PhiFour.qav I4 (κ * I4) fun y => y ^ 2 := funext fun κ => bx_cκ_eq cg κ
    rw [e]
    exact continuous_const.mul ((lat_c_cont I0).comp (continuous_id.mul continuous_const))
  obtain ⟨x, hx⟩ := (l1.eventually (eventually_ge_atTop s)).exists
  obtain ⟨y, hy⟩ := (l2.eventually (gt_mem_nhds hs)).exists
  obtain ⟨κ, hκ⟩ := mem_range_of_exists_le_of_exists_ge c ⟨y, hy.le⟩ ⟨x, hx⟩
  exact ⟨κ, hκ, fun κ' h' => an.injective (h'.trans hκ.symm)⟩

/-- **Exactly one**: the cases exclude each other, and `M²`, `κ` are determined. -/
theorem bx_cases_excl {r cg : ℝ} (r0 : 0 < r) (g0 : 0 < cg) {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) {s : ℕ → bx_Sys} :
    (∀ M2, 0 < M2 → bx_Case1 r M2 s → ¬ bx_Case2 r a s ∧ (∀ κ, ¬ bx_Case3 r cg κ a s) ∧ ∀ M2', 0 < M2' → bx_Case1 r M2' s → M2' = M2) ∧
    (∀ κ, bx_Case3 r cg κ a s → ¬ bx_Case2 r a s ∧ ∀ κ', bx_Case3 r cg κ' a s → κ' = κ) := by
  obtain ⟨anti, -, -, pos⟩ := bx_cκ_anti g0
  have hL : Tendsto (fun n => √(bx_LL (a n))) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ?_)
    simp only [one_div]
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩)
  have v0 : 0 < bx_vv := by exact bx_vv_pos
  refine ⟨fun M2 hM h1 => ⟨fun h2 => not_tendsto_nhds_of_tendsto_atTop h2.1 _ h1.1, fun κ h3 => ?_, fun M' hM' h1' => ?_⟩, fun κ h3 => ⟨fun h2 => ?_, fun κ' h3' => ?_⟩⟩
  · exact (pos κ).ne' (tendsto_nhds_unique h3.1 (h1.1.div_atTop hL))
  · have e := tendsto_nhds_unique h1'.1 h1.1
    have rv : r * bx_vv ≠ 0 := (mul_pos r0 v0).ne'
    rw [div_eq_div_iff hM'.ne' hM.ne'] at e
    exact (mul_left_cancel₀ rv e).symm
  · exact (pos κ).ne' (tendsto_nhds_unique h3.1 h2.2.1)
  · exact anti.injective (tendsto_nhds_unique h3'.1 h3.1)

end Rg
