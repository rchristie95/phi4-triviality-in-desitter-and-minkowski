module

public import DSTriviality.RefSph

/-!
# The quartic law for the reference models on the sphere

`vol_val`: the volume of the sphere is `8π²/3`.  `diagE`: a sequence of errors that tends to zero.  `offs`: at a fixed second moment the offset tends to `2`, that is `M² → 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.Propagator
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero)
open DSTriviality.S4 (W W_pos W_two W_cont)
open GS (nphi nphi_law)

namespace FlatTriviality

lemma vol_val : I4 = 8 * Real.pi ^ 2 / 3 := by
  have i : Integrable fun x : Fin 4 → ℝ => W x ^ 4 := g_int (W_cont.pow 4) (by norm_num) (W_dec' 4)
  have h := congrArg (fun μ : Measure _ => μ Set.univ) S4.st_map
  rw [Measure.map_apply S4.sp_cont.measurable MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun x => (pow_pos (W_pos x) 4).le), Measure.toSphere_apply_univ, EuclideanSpace.volume_ball] at h
  have G : Real.Gamma (5 / 2 + 1) = 15 / 8 * √Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg fun x => (pow_pos (W_pos x) 4).le)] at h'
  have p := Real.pi_pos
  have sp : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt p.le
  have s0 : 0 < √Real.pi := Real.sqrt_pos.2 p
  unfold I4
  rw [h']
  simp [ENNReal.toReal_mul]
  rw [G]
  have : √Real.pi ^ 5 = Real.pi ^ 2 * √Real.pi := by
    calc √Real.pi ^ 5 = (√Real.pi ^ 2) ^ 2 * √Real.pi := by ring
      _ = _ := by rw [sp]
  rw [ENNReal.toReal_ofReal (by positivity), this]; field_simp; norm_num

/-- A diagonal sequence. -/
lemma diagE {P : ℕ → ℝ → Prop} {e₀ : ℝ} (e0 : 0 < e₀) (h : ∀ η, 0 < η → η ≤ e₀ → ∀ᶠ n in atTop, P n η) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, P n (e n) := by
  classical
  have h' : ∀ k : ℕ, ∀ᶠ n in atTop, P n (e₀ / (k + 1)) := fun k => h _ (by positivity) (div_le_self e0.le (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                                                                                                              linarith))
  set k : ℕ → ℕ := fun n => Nat.findGreatest (fun k => P n (e₀ / (k + 1))) n with hk
  have kt : Tendsto k atTop atTop := tendsto_atTop.2 fun j => by
    filter_upwards [h' j, eventually_ge_atTop j] with n h1 h2
    exact Nat.le_findGreatest h2 h1
  refine ⟨fun n => e₀ / (k n + 1), (tendsto_const_div_atTop_nhds_zero_nat e₀).comp ((tendsto_add_atTop_nat 1).comp kt) |>.congr fun n => by simp [Function.comp], ?_⟩
  filter_upwards [h' 0] with n h1
  exact Nat.findGreatest_spec (P := fun k => P n (e₀ / (k + 1))) (Nat.zero_le n) h1

section seq
variable {B κ V1 V2 V : ℝ} (B0 : 0 ≤ B) (hV1 : 0 < V1) (R : ℕ → Ref.{0} B κ V1 V2)
  (h1 : Tendsto (fun n => (R n).lam) atTop (𝓝 0)) (h2 : Tendsto (fun n => (R n).lam * Qq (R n).m (R n).G0) atTop (𝓝 0))
  (h3 : Tendsto (fun n => (R n).e) atTop (𝓝 0))
include B0 hV1 h1 h2 h3

/-- At a fixed second moment the offset tends to `2`. -/
lemma offs {S : ℝ} (S0 : 0 < S) {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ 5 / 2 ∧ (R n).s (a n) = S) : Tendsto a atTop (𝓝 2) := by
  have hr : Tendsto (fun n => √(R n).lam) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  set g : ℝ → ℝ := fun r => Model.gg B V2 r S with hg
  have gc : Continuous g := by rw [hg]; unfold Model.gg; fun_prop
  set o : ℝ × ℝ × ℝ → ℝ := fun p => (6 * (p.1 + 5 * g p.1) * (p.2.1 / V1 + B * (p.1 * (12 * p.1 + 27 * g p.1))) + p.2.2 * (p.1 + 3 * g p.1) + p.1) / (S * V1) with ho
  have oc : Continuous o := by rw [ho]; fun_prop
  have ot : Tendsto (fun n => o (√(R n).lam, (R n).lam * Qq (R n).m (R n).G0, (R n).e)) atTop (𝓝 0) := by
    have := (oc.tendsto (0, 0, 0)).comp (hr.prodMk_nhds (h2.prodMk_nhds h3))
    simpa [Function.comp_def, ho] using this
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ ot)
  filter_upwards [ha] with n ⟨a0, a5, hs⟩
  obtain ⟨-, w⟩ := (R n).ward_s B0 hV1 (a n) a0 (by linarith)
  rw [hs] at w
  have vV : V1 ≤ (R n).V := (R n).vol1
  have r0 : 0 ≤ √(R n).lam := Real.sqrt_nonneg _
  have k : |2 - a n| * (S * V1) ≤ |(2 - a n) * (S * (R n).V) - √(R n).lam| + √(R n).lam := by
    have k1 := abs_sub_abs_le_abs_sub ((2 - a n) * (S * (R n).V)) (√(R n).lam)
    rw [abs_mul, abs_of_pos (mul_pos S0 (hV1.trans_le vV)), abs_of_nonneg r0] at k1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vV S0.le) (abs_nonneg (2 - a n))
    linarith
  rw [Real.dist_eq, abs_sub_comm, ho]
  simp only [hg]
  rw [le_div_iff₀ (mul_pos S0 hV1)]
  linarith

end seq

/-- The diagonal sums of the bubble for the reference model. -/
lemma Qq_le {B κ V1 V2 l mu C : ℝ} {J : ℝ≥0} {a : ℝ} {V : Finset Z4} {N : ℕ} {e : ℝ} {ρ : V → ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (a1 : a ≤ 1) (H : Ok B κ V1 V2 l mu J a V e ρ) (I : IR l mu J C) (hN : 1 ≤ N) (hV : V ⊆ zb N) :
    0 ≤ Qq (mkRef hl J0 a0 H).m (mkRef hl J0 a0 H).G0 ∧ Qq (mkRef hl J0 a0 H).m (mkRef hl J0 a0 H).G0 ≤ V2 * (2 ^ 25 * C ^ 2 * (1 + Real.log (1 + 2 * N))) ∧
    0 ≤ Q2 (mkRef hl J0 a0 H).m (mkRef hl J0 a0 H).G0 ∧ Q2 (mkRef hl J0 a0 H).m (mkRef hl J0 a0 H).G0 ≤ V2 * (2 ^ 25 * C ^ 2 * (1 + Real.log (1 + 2 * N))) ^ 2 := by
  have e : (mkRef hl J0 a0 H).G0 = fun x y : V => Gs l mu J a V x.1 y.1 := by ext x y; exact S2S hl J0 a0 V x y
  rw [e]
  set X := 2 ^ 25 * C ^ 2 * (1 + Real.log (1 + 2 * N)) with hX
  have L0 : 0 ≤ Real.log (1 + 2 * N) := Real.log_nonneg (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
                                                            linarith)
  have X0 : 0 ≤ X := by positivity
  have b0 : ∀ w : V, 0 ≤ Propagator.cmp (fun x : V => ms a x.1) (fun x y : V => Gs l mu J a V x.1 y.1) (fun x y : V => Gs l mu J a V x.1 y.1) w w := fun w =>
    Finset.sum_nonneg fun z _ => mul_nonneg (ms_pos a0 _).le (mul_nonneg (Gs_nn hl _ _ _ _) (Gs_nn hl _ _ _ _))
  have b1 : ∀ w : V, Propagator.cmp (fun x : V => ms a x.1) (fun x y : V => Gs l mu J a V x.1 y.1) (fun x y : V => Gs l mu J a V x.1 y.1) w w ≤ X := fun w => by
    unfold Propagator.cmp
    rw [Finset.sum_coe_sort V fun z => ms a z * (Gs l mu J a V w.1 z * Gs l mu J a V z w.1)]
    exact bub_sum hl I a0 a1 hN hV w.2
  have m0 : ∀ w : V, 0 ≤ ms a w.1 := fun w => (ms_pos a0 _).le
  have v := H.vol2
  refine ⟨Finset.sum_nonneg fun w _ => mul_nonneg (m0 w) (b0 w), ?_, Finset.sum_nonneg fun w _ => mul_nonneg (m0 w) (sq_nonneg _), ?_⟩
  · refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (b1 w) (m0 w)).trans ?_
    exact (le_of_eq (Finset.sum_mul (Finset.univ : Finset V) (fun w => ms a w.1) X).symm).trans (mul_le_mul_of_nonneg_right v X0)
  · refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (b0 w) (b1 w) 2) (m0 w)).trans ?_
    exact (le_of_eq (Finset.sum_mul (Finset.univ : Finset V) (fun w => ms a w.1) (X ^ 2)).symm).trans (mul_le_mul_of_nonneg_right v (sq_nonneg X))

end FlatTriviality
