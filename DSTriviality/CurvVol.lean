module

public import DSTriviality.CurvVec

/-!
# The invariant volume of the curved spaces

The measure `vol S` is invariant under isometries (`vol_inv`), finite on compact sets (`vol_fin`), and in the coordinates of Minkowski space it is `|ℓ(x)|⁻⁴ dx`, where `ℓ` is
the conformal factor (`vol_chart`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal Matrix

namespace DSTriviality.Mink

open FlatTriviality

/-- The conformal factor at real points. -/
def rel (S : Space) (x : Fin 4 → ℝ) : ℝ := match S with
  | .dS => -x 0
  | .adS => x 3

/-- The point of the curved space with Minkowski coordinates `x`. -/
noncomputable def rhc (S : Space) (x : Fin 4 → ℝ) : Fin 5 → ℝ := match S with
  | .dS => ![(-1 / x 0 - (-x 0 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / x 0)) / 2, -x 1 / x 0, -x 2 / x 0, -x 3 / x 0, (-1 / x 0 + (-x 0 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / x 0)) / 2]
  | .adS => ![x 0 / x 3, x 1 / x 3, x 2 / x 3, (1 / x 3 + (-x 3 + (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) / x 3)) / 2, (1 / x 3 - (-x 3 + (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) / x 3)) / 2]

/-- Real points as complex points. -/
def cx {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ := fun i => (x i : ℂ)

lemma el_cx (S : Space) (x) : el S (cx x) = rel S x := by cases S <;> simp [el, rel, cx]

lemma hc_cx (S : Space) (x) : hc S (cx x) = cx (rhc S x) := by
  funext i; cases S <;> fin_cases i <;> simp [hc, rhc, cx]

lemma formC_cx (S : Space) (X Y) : formC S (cx X) (cx Y) = form S X Y := by simp [formC, form, cx]

lemma rhc_pt {S : Space} {x : Fin 4 → ℝ} (h : rel S x ≠ 0) : Pt S (rhc S x) := by
  have := hc_form (S := S) (w := cx x) (by rw [el_cx]; exact_mod_cast h)
  rw [hc_cx, formC_cx] at this; exact_mod_cast this

lemma rhc_meas (S : Space) : Measurable (rhc S) := by
  refine measurable_pi_iff.2 fun i => ?_
  cases S <;> fin_cases i <;> simp only [rhc] <;> (try simp) <;> fun_prop

lemma rel_cont (S : Space) : Continuous (rel S) := by
  cases S
  · exact (continuous_apply 0).neg
  · exact continuous_apply 3

/-! ### Polynomial coordinates of the cone over the space -/

/-- The point `aℓ(x) · rhc x` for `t = (a, x)`. -/
noncomputable def Ph (S : Space) (t : Fin 5 → ℝ) : Fin 5 → ℝ := match S with
  | .dS => ![t 0 * (1 - (t 1 ^ 2 - t 2 ^ 2 - t 3 ^ 2 - t 4 ^ 2)) / 2, t 0 * t 2, t 0 * t 3, t 0 * t 4, t 0 * (1 + (t 1 ^ 2 - t 2 ^ 2 - t 3 ^ 2 - t 4 ^ 2)) / 2]
  | .adS => ![t 0 * t 1, t 0 * t 2, t 0 * t 3, t 0 * (1 + (t 1 ^ 2 - t 2 ^ 2 - t 3 ^ 2 - t 4 ^ 2)) / 2, t 0 * (1 - (t 1 ^ 2 - t 2 ^ 2 - t 3 ^ 2 - t 4 ^ 2)) / 2]

/-- Its derivative. -/
noncomputable def PhJ (S : Space) (t : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ := match S with
  | .dS => !![(1 - (t 1 ^ 2 - t 2 ^ 2 - t 3 ^ 2 - t 4 ^ 2)) / 2, -(t 0 * t 1), t 0 * t 2, t 0 * t 3, t 0 * t 4;
      t 2, 0, t 0, 0, 0; t 3, 0, 0, t 0, 0; t 4, 0, 0, 0, t 0;
      (1 + (t 1 ^ 2 - t 2 ^ 2 - t 3 ^ 2 - t 4 ^ 2)) / 2, t 0 * t 1, -(t 0 * t 2), -(t 0 * t 3), -(t 0 * t 4)]
  | .adS => !![t 1, t 0, 0, 0, 0; t 2, 0, t 0, 0, 0; t 3, 0, 0, t 0, 0;
      (1 + (t 1 ^ 2 - t 2 ^ 2 - t 3 ^ 2 - t 4 ^ 2)) / 2, t 0 * t 1, -(t 0 * t 2), -(t 0 * t 3), -(t 0 * t 4);
      (1 - (t 1 ^ 2 - t 2 ^ 2 - t 3 ^ 2 - t 4 ^ 2)) / 2, -(t 0 * t 1), t 0 * t 2, t 0 * t 3, t 0 * t 4]

lemma Ph_der (S : Space) (t : Fin 5 → ℝ) : HasFDerivAt (Ph S) (LinearMap.toContinuousLinearMap (Matrix.toLin' (PhJ S t))) t := by
  have p : ∀ i : Fin 5, HasFDerivAt (fun f : Fin 5 → ℝ => f i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) t := fun i => hasFDerivAt_apply i t
  have q := ((((p 1).pow 2).sub ((p 2).pow 2)).sub ((p 3).pow 2)).sub ((p 4).pow 2)
  have a := ((p 0).mul (q.const_add 1)).mul_const (2⁻¹ : ℝ)
  have b := ((p 0).mul (q.const_sub 1)).mul_const (2⁻¹ : ℝ)
  refine hasFDerivAt_pi'' fun i => ?_
  cases S <;> fin_cases i
  · refine (b.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_fderiv ?_
    · simp [Ph, div_eq_mul_inv]
    · ext v; simp [PhJ, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
  · refine ((p 0).mul (p 2)).congr_fderiv ?_
    ext v; simp [PhJ, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
  · refine ((p 0).mul (p 3)).congr_fderiv ?_
    ext v; simp [PhJ, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
  · refine ((p 0).mul (p 4)).congr_fderiv ?_
    ext v; simp [PhJ, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
  · refine (a.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_fderiv ?_
    · simp [Ph, div_eq_mul_inv]
    · ext v; simp [PhJ, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
  · refine ((p 0).mul (p 1)).congr_fderiv ?_
    ext v; simp [PhJ, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
  · refine ((p 0).mul (p 2)).congr_fderiv ?_
    ext v; simp [PhJ, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
  · refine ((p 0).mul (p 3)).congr_fderiv ?_
    ext v; simp [PhJ, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
  · refine (a.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_fderiv ?_
    · simp [Ph, div_eq_mul_inv]
    · ext v; simp [PhJ, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
  · refine (b.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_fderiv ?_
    · simp [Ph, div_eq_mul_inv]
    · ext v; simp [PhJ, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring

/-- The coordinates `x` of `t = (a, x)`. -/
def tl (t : Fin 5 → ℝ) : Fin 4 → ℝ := fun i => t i.succ

lemma Ph_det (S : Space) (t : Fin 5 → ℝ) : |(PhJ S t).det| = |t 0| ^ 4 * |rel S (tl t)| := by
  cases S
  · have : (PhJ .dS t).det = -(t 0 ^ 4 * t 1) := by
      simp [PhJ, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; ring
    rw [this, abs_neg, abs_mul, abs_pow]; simp [rel, tl]
  · have : (PhJ .adS t).det = -(t 0 ^ 4 * t 4) := by
      simp [PhJ, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; ring
    rw [this, abs_neg, abs_mul, abs_pow]; simp [rel, tl]

/-- The light-cone coordinate at real points. -/
def rlc (S : Space) (X : Fin 5 → ℝ) : ℝ := match S with
  | .dS => X 0 + X 4
  | .adS => X 3 + X 4

lemma Ph_eq (S : Space) {t : Fin 5 → ℝ} (h : rel S (tl t) ≠ 0) : Ph S t = (t 0 * rel S (tl t)) • rhc S (tl t) := by
  cases S
  · have h : t 1 ≠ 0 := fun k => h (by simp [rel, tl, k])
    funext i; fin_cases i <;> simp [Ph, rhc, rel, tl] <;> field_simp <;> ring
  · have h : t 4 ≠ 0 := h
    funext i; fin_cases i <;> simp [Ph, rhc, rel, tl] <;> field_simp <;> ring

lemma Ph_form (S : Space) (t : Fin 5 → ℝ) : S.sgn * form S (Ph S t) (Ph S t) = (t 0 * rel S (tl t)) ^ 2 := by
  cases S <;> simp [Ph, form, Space.sgn, rel, tl] <;> ring

lemma Ph_rlc (S : Space) (t : Fin 5 → ℝ) : rlc S (Ph S t) = t 0 := by cases S <;> simp [Ph, rlc] <;> ring

/-- The domain of the coordinates. -/
def Dm (S : Space) : Set (Fin 5 → ℝ) := {t | 0 < t 0 * rel S (tl t) ∧ t 0 * rel S (tl t) < 1}

/-- The part of the cone where they are defined. -/
def Cn (S : Space) : Set (Fin 5 → ℝ) := {Y | 0 < S.sgn * form S Y Y ∧ S.sgn * form S Y Y < 1}

lemma band_meas {X : Type*} [MeasurableSpace X] {f : X → ℝ} (h : Measurable f) : MeasurableSet {x | 0 < f x ∧ f x < 1} := by
  have : {x | 0 < f x ∧ f x < 1} = f ⁻¹' Set.Ioo 0 1 := Set.ext fun _ => Iff.rfl
  rw [this]; exact h measurableSet_Ioo

lemma tl_cont : Continuous tl := by unfold tl; fun_prop

lemma Dm_meas (S : Space) : MeasurableSet (Dm S) := by
  have c : Continuous fun t : Fin 5 → ℝ => t 0 * rel S (tl t) := (continuous_apply 0).mul ((rel_cont S).comp tl_cont)
  exact band_meas c.measurable

lemma form_cont (S : Space) : Continuous fun Y => form S Y Y := by unfold form; fun_prop

lemma Cn_meas (S : Space) : MeasurableSet (Cn S) := by
  have c : Continuous fun Y => S.sgn * form S Y Y := continuous_const.mul (form_cont S)
  exact band_meas c.measurable

lemma Ph_inj (S : Space) : Set.InjOn (Ph S) (Dm S) := by
  intro s hs t ht e
  have e0 : s 0 = t 0 := by rw [← Ph_rlc S s, e, Ph_rlc]
  have t0 : t 0 ≠ 0 := left_ne_zero_of_mul ht.1.ne'
  have r : t 0 * rel S (tl s) = t 0 * rel S (tl t) := by
    have := Ph_form S s
    rw [e, Ph_form, e0] at this
    have a := hs.1; rw [e0] at a
    exact ((sq_eq_sq₀ ht.1.le a.le).1 this).symm
  have r := mul_left_cancel₀ t0 r
  have k := fun i => congrFun e i
  cases S
  · have k1 := k 1; have k2 := k 2; have k3 := k 3
    simp [Ph, e0, t0] at k1 k2 k3
    simp [rel, tl] at r
    funext i; fin_cases i
    exacts [e0, r, k1, k2, k3]
  · have k1 := k 0; have k2 := k 1; have k3 := k 2
    simp [Ph, e0, t0] at k1 k2 k3
    funext i; fin_cases i
    exacts [e0, k1, k2, k3, r]

/-- The inverse coordinates. -/
lemma Ph_surj (S : Space) {Y : Fin 5 → ℝ} (h : Y ∈ Cn S) (u : rlc S Y ≠ 0) : Y ∈ Ph S '' Dm S := by
  set r := √(S.sgn * form S Y Y) with hr
  have r2 : r ^ 2 = S.sgn * form S Y Y := Real.sq_sqrt h.1.le
  have r0 : 0 < r := Real.sqrt_pos.2 h.1
  have r1 : r < 1 := by have := h.2; rw [← r2] at this; nlinarith
  cases S
  · have u : Y 0 + Y 4 ≠ 0 := u
    simp only [form, Space.sgn, one_mul] at r2
    refine ⟨![Y 0 + Y 4, -r / (Y 0 + Y 4), Y 1 / (Y 0 + Y 4), Y 2 / (Y 0 + Y 4), Y 3 / (Y 0 + Y 4)], ?_, ?_⟩
    · have : (Y 0 + Y 4) * (-(-r / (Y 0 + Y 4))) = r := by field_simp
      simp only [Dm, rel, tl, Set.mem_ofPred_eq]
      exact ⟨by simpa [this] using r0, by simpa [this] using r1⟩
    · funext i; fin_cases i <;> simp [Ph] <;> field_simp
      · linear_combination -r2
      · linear_combination r2
  · have u : Y 3 + Y 4 ≠ 0 := u
    simp only [form, Space.sgn] at r2
    refine ⟨![Y 3 + Y 4, Y 0 / (Y 3 + Y 4), Y 1 / (Y 3 + Y 4), Y 2 / (Y 3 + Y 4), r / (Y 3 + Y 4)], ?_, ?_⟩
    · have : (Y 3 + Y 4) * (r / (Y 3 + Y 4)) = r := by field_simp
      simp only [Dm, rel, tl, Set.mem_ofPred_eq]
      exact ⟨by simpa [this] using r0, by simpa [this] using r1⟩
    · funext i; fin_cases i <;> simp [Ph] <;> field_simp
      · linear_combination -r2
      · linear_combination r2

/-- The hyperplane where the coordinates are not defined is a null set. -/
lemma rlc_null (S : Space) : ∀ᵐ Y : Fin 5 → ℝ, rlc S Y ≠ 0 := by
  let L : (Fin 5 → ℝ) →ₗ[ℝ] ℝ := match S with
    | .dS => (LinearMap.proj 0 : (Fin 5 → ℝ) →ₗ[ℝ] ℝ) + (LinearMap.proj 4 : (Fin 5 → ℝ) →ₗ[ℝ] ℝ)
    | .adS => (LinearMap.proj 3 : (Fin 5 → ℝ) →ₗ[ℝ] ℝ) + (LinearMap.proj 4 : (Fin 5 → ℝ) →ₗ[ℝ] ℝ)
  have e : ∀ Y, L Y = rlc S Y := fun Y => by cases S <;> simp [L, rlc]
  have n : LinearMap.ker L ≠ ⊤ := fun h => by
    have : L ![1, 1, 1, 1, 1] = 0 := by rw [← LinearMap.mem_ker, h]; trivial
    rw [e] at this; cases S <;> simp [rlc] at this <;> norm_num at this
  have := Measure.addHaar_submodule volume (LinearMap.ker L) n
  rw [ae_iff]
  convert this using 2
  ext Y; simp [← e]

lemma inner_a {l : ℝ} (h : l ≠ 0) : ∫⁻ a : ℝ, Set.indicator {a | 0 < a * l ∧ a * l < 1} (fun a => 5 * ENNReal.ofReal (|a| ^ 4 * |l|)) a = ENNReal.ofReal ((|l| ^ 4)⁻¹) := by
  have key : ∀ l : ℝ, 0 < l → ∫⁻ a : ℝ, Set.indicator {a | 0 < a * l ∧ a * l < 1} (fun a => 5 * ENNReal.ofReal (|a| ^ 4 * |l|)) a = ENNReal.ofReal ((|l| ^ 4)⁻¹) := fun l l0 => by
    have s : {a | 0 < a * l ∧ a * l < 1} = Set.Ioo 0 l⁻¹ := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
      rw [mul_pos_iff_of_pos_right l0, ← lt_div_iff₀ l0, one_div]
    rw [s, lintegral_indicator measurableSet_Ioo]
    have li : 0 < l⁻¹ := inv_pos.2 l0
    have e : ∫⁻ a in Set.Ioo 0 l⁻¹, 5 * ENNReal.ofReal (|a| ^ 4 * |l|) = ∫⁻ a in Set.Ioo 0 l⁻¹, ENNReal.ofReal (5 * a ^ 4 * l) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun a ha => ?_
      rw [abs_of_pos ha.1, abs_of_pos l0, mul_assoc 5, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5), ENNReal.ofReal_ofNat]
    have c : Continuous fun a : ℝ => 5 * a ^ 4 * l := by fun_prop
    rw [e, ← ofReal_integral_eq_lintegral_ofReal ((c.integrableOn_Icc (a := 0) (b := l⁻¹)).mono_set Set.Ioo_subset_Icc_self) (ae_of_all _ fun a => by positivity),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le li.le]
    congr 1
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow, abs_of_pos l0]
    field_simp; norm_num
    have e5 := mul_inv_cancel₀ (pow_ne_zero 5 l0.ne')
    linear_combination 5 * e5
  rcases lt_or_gt_of_ne h with n | n
  · have k := key (-l) (neg_pos.2 n)
    rw [abs_neg] at k
    rw [← k, ← (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
    simp [Set.indicator]
  · exact key l n

/-- **The volume in the coordinates of Minkowski space.** -/
theorem vol_chart (S : Space) : vol S = (volume.withDensity fun x => ENNReal.ofReal ((|rel S x| ^ 4)⁻¹)).map (rhc S) := by
  have dm : Measurable fun x => ENNReal.ofReal ((|rel S x| ^ 4)⁻¹) := by have := (rel_cont S).measurable; fun_prop
  have nm : Measurable fun Y => (√(S.sgn * form S Y Y))⁻¹ • Y := by have := (form_cont S).measurable; fun_prop
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg (rhc_meas S), lintegral_withDensity_eq_lintegral_mul _ dm (g := fun x => g (rhc S x)) (hg.comp (rhc_meas S)), vol, lintegral_map hg nm, lintegral_smul_measure]
  change (5 : ℝ≥0∞) • ∫⁻ Y in Cn S, _ = _
  have a : ∫⁻ Y in Cn S, g ((√(S.sgn * form S Y Y))⁻¹ • Y) = ∫⁻ Y in Ph S '' Dm S, g ((√(S.sgn * form S Y Y))⁻¹ • Y) := by
    refine setLIntegral_congr ?_
    filter_upwards [rlc_null S] with Y hY
    refine ⟨fun h => Ph_surj S h hY, ?_⟩
    rintro ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩ <;> rw [Ph_form]
    · exact pow_pos ht.1 2
    · nlinarith [ht.1, ht.2]
  rw [a, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (Dm_meas S) (fun t _ => (Ph_der S t).hasFDerivWithinAt) (Ph_inj S), ← lintegral_indicator (Dm_meas S), smul_eq_mul,
    ← lintegral_const_mul' _ _ (by norm_num)]
  have b : ∀ t, 5 * (Dm S).indicator (fun t => ENNReal.ofReal |(LinearMap.toContinuousLinearMap (Matrix.toLin' (PhJ S t))).det| * g ((√(S.sgn * form S (Ph S t) (Ph S t)))⁻¹ • Ph S t)) t
      = Set.indicator {a | 0 < a * rel S (tl t) ∧ a * rel S (tl t) < 1} (fun a => 5 * ENNReal.ofReal (|a| ^ 4 * |rel S (tl t)|)) (t 0) * g (rhc S (tl t)) := fun t => by
    by_cases h : t ∈ Dm S
    · have h' : t 0 ∈ {a | 0 < a * rel S (tl t) ∧ a * rel S (tl t) < 1} := h
      have n : rel S (tl t) ≠ 0 := right_ne_zero_of_mul h.1.ne'
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h', Ph_form, Real.sqrt_sq h.1.le, Ph_eq S n, smul_smul, inv_mul_cancel₀ h.1.ne', one_smul, mul_assoc]
      congr 3
      rw [← Ph_det]; congr 1
      change LinearMap.det _ = _
      rw [LinearMap.coe_toContinuousLinearMap, Matrix.toLin'_apply', Matrix.det_mulVecLin]
    · have h' : t 0 ∉ {a | 0 < a * rel S (tl t) ∧ a * rel S (tl t) < 1} := h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h', mul_zero, zero_mul]
  simp only [b]
  set G : ℝ × (Fin 4 → ℝ) → ℝ≥0∞ := fun z => Set.indicator {a | 0 < a * rel S z.2 ∧ a * rel S z.2 < 1} (fun a => 5 * ENNReal.ofReal (|a| ^ 4 * |rel S z.2|)) z.1 * g (rhc S z.2) with hG
  have Gm : Measurable G := by
    have r := (rel_cont S).measurable
    refine Measurable.mul ?_ (hg.comp ((rhc_meas S).comp measurable_snd))
    have : (fun z : ℝ × (Fin 4 → ℝ) => Set.indicator {a | 0 < a * rel S z.2 ∧ a * rel S z.2 < 1} (fun a => 5 * ENNReal.ofReal (|a| ^ 4 * |rel S z.2|)) z.1)
        = Set.indicator {z : ℝ × (Fin 4 → ℝ) | 0 < z.1 * rel S z.2 ∧ z.1 * rel S z.2 < 1} fun z => 5 * ENNReal.ofReal (|z.1| ^ 4 * |rel S z.2|) := by
      funext z; simp only [Set.indicator, Set.mem_ofPred_eq]
    rw [this]
    refine Measurable.indicator (by fun_prop) ?_
    exact band_meas (by fun_prop)
  have mp := volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) 0
  have c : ∀ t, G (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) 0 t) = Set.indicator {a | 0 < a * rel S (tl t) ∧ a * rel S (tl t) < 1} (fun a => 5 * ENNReal.ofReal (|a| ^ 4 * |rel S (tl t)|)) (t 0) * g (rhc S (tl t)) := fun t => by
    have : MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) 0 t = (t 0, tl t) := rfl
    rw [this]
  simp only [← c]
  rw [mp.lintegral_comp Gm]
  change ∫⁻ z, G z ∂(volume.prod volume) = _
  rw [lintegral_prod_symm' _ Gm]
  refine lintegral_congr_ae ?_
  have ne : ∀ᵐ x : Fin 4 → ℝ, rel S x ≠ 0 := by
    have : ∀ i : Fin 4, ∀ᵐ x : Fin 4 → ℝ, x i ≠ 0 := fun i => by
      have h := (Measure.quasiMeasurePreserving_eval (fun _ : Fin 4 => (volume : Measure ℝ)) i).ae (p := fun y : ℝ => y ≠ 0) (by simp [ae_iff, measure_singleton])
      exact h
    cases S
    · filter_upwards [this 0] with x hx using neg_ne_zero.2 hx
    · exact this 3
  filter_upwards [ne] with x hx
  have m : Measurable fun a : ℝ => Set.indicator {a | 0 < a * rel S x ∧ a * rel S x < 1} (fun a => 5 * ENNReal.ofReal (|a| ^ 4 * |rel S x|)) a := by
    refine Measurable.indicator (by fun_prop) ?_
    exact band_meas (by fun_prop)
  simp only [hG]
  rw [lintegral_mul_const _ m, inner_a hx]; rfl

/-- The measure is carried by the hyperboloid. -/
lemma vol_pt (S : Space) : ∀ᵐ X ∂vol S, Pt S X := by
  have m : MeasurableSet {X | Pt S X} := (isClosed_eq (form_cont S) continuous_const).measurableSet
  have dm : Measurable fun x => ENNReal.ofReal ((|rel S x| ^ 4)⁻¹) := by have := (rel_cont S).measurable; fun_prop
  rw [vol_chart, ae_map_iff (rhc_meas S).aemeasurable m, ae_withDensity_iff dm]
  refine ae_of_all _ fun x hx => rhc_pt fun k => hx ?_
  rw [k]; simp

/-- Compact sets have finite volume. -/
lemma vol_fin (S : Space) {K : Set (Fin 5 → ℝ)} (h : IsCompact K) : vol S K < ⊤ := by
  have nm : Measurable fun Y => (√(S.sgn * form S Y Y))⁻¹ • Y := by have := (form_cont S).measurable; fun_prop
  obtain ⟨R, hR⟩ := h.isBounded.exists_norm_le
  rw [vol, Measure.map_apply nm h.measurableSet, smul_apply, smul_eq_mul]
  refine ENNReal.mul_lt_top (by norm_num) ?_
  rw [Measure.restrict_apply (nm h.measurableSet)]
  refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall 0 |R|) fun Y hY => ?_) (isCompact_closedBall (0 : Fin 5 → ℝ) |R|).measure_lt_top
  have a := hR _ hY.1
  have q0 : 0 < √(S.sgn * form S Y Y) := Real.sqrt_pos.2 hY.2.1
  have q1 : √(S.sgn * form S Y Y) ≤ 1 := Real.sqrt_le_one.2 hY.2.2.le
  rw [norm_smul, norm_inv, Real.norm_of_nonneg q0.le, inv_mul_le_iff₀ q0] at a
  rw [mem_closedBall_zero_iff]
  calc _ ≤ √(S.sgn * form S Y Y) * R := a
    _ ≤ √(S.sgn * form S Y Y) * |R| := mul_le_mul_of_nonneg_left (le_abs_self R) q0.le
    _ ≤ |R| := mul_le_of_le_one_left (abs_nonneg R) q1

/-- **Invariance of the volume.** -/
theorem vol_inv {S : Space} {Λ : Matrix (Fin 5) (Fin 5) ℝ} (h : Isom S Λ) : MeasurePreserving (fun X => Λ *ᵥ X) (vol S) (vol S) := by
  have nm : Measurable fun Y => (√(S.sgn * form S Y Y))⁻¹ • Y := by have := (form_cont S).measurable; fun_prop
  have lm : Measurable fun X : Fin 5 → ℝ => Λ *ᵥ X := by fun_prop
  have dt : |Λ.det| = 1 := by
    have := congrArg Matrix.det h.1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
    have e : (gm S).det ≠ 0 := fun k => by have := congrArg Matrix.det (gm_mul S); rw [Matrix.det_mul, k] at this; simp at this
    have : Λ.det * Λ.det = 1 := mul_right_cancel₀ e (by linarith)
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg Λ.det) two_ne_zero).1 (by rw [sq_abs, sq]; exact this)
  have d0 : Λ.det ≠ 0 := fun k => by rw [k] at dt; simp at dt
  have leb : (volume : Measure (Fin 5 → ℝ)).map (fun X => Λ *ᵥ X) = volume := by
    have := Real.map_matrix_volume_pi_eq_smul_volume_pi d0
    rw [abs_inv, dt, inv_one, ENNReal.ofReal_one, one_smul] at this
    exact this
  refine ⟨lm, ?_⟩
  rw [vol, Measure.map_map lm nm]
  have e : (fun X => Λ *ᵥ X) ∘ (fun Y => (√(S.sgn * form S Y Y))⁻¹ • Y) = (fun Y => (√(S.sgn * form S Y Y))⁻¹ • Y) ∘ fun X => Λ *ᵥ X := by
    funext Y; simp only [Function.comp, iso_form h, Matrix.mulVec_smul]
  rw [e, ← Measure.map_map nm lm]
  congr 1
  rw [Measure.map_smul]
  congr 1
  have r := (Measure.restrict_map (μ := (volume : Measure (Fin 5 → ℝ))) lm (Cn_meas S))
  rw [leb] at r
  have pre : (fun X => Λ *ᵥ X) ⁻¹' Cn S = Cn S := by ext Y; simp only [Cn, Set.mem_preimage, Set.mem_ofPred_eq, iso_form h]
  rw [pre] at r
  exact r.symm
  exact lm.aemeasurable

end DSTriviality.Mink
