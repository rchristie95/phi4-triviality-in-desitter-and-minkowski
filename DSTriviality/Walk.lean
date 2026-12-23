import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sums over walks and their local times

`wk J n x y F` is the sum over walks `x → y` with `n` steps, with weight the product of the step weights `J`, of the integral
of `F(t)` against the local-time measure of the note (`t^(n_w - 1) dt / (n_w - 1)!` at each visited site).  It is defined by
recursion on the first step.  `wks` is the sum over all walks.  All values are in `[0, ∞]`, so no convergence is assumed.

We prove the cutting lemma and the decomposition at the first `v`-step.
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Walk

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Integral over the time `s > 0` spent at `x`. -/
noncomputable def stay (x : ι) (F : (ι → ℝ) → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ s in Ioi (0:ℝ), F (Pi.single x s)

/-- Walks with `n` steps from `x` to `y`. -/
noncomputable def wk (J : ι → ι → ℝ≥0∞) : ℕ → ι → ι → ((ι → ℝ) → ℝ≥0∞) → ℝ≥0∞
  | 0, x, y, F => if x = y then stay x F else 0
  | n + 1, x, y, F => ∑ z, J x z * stay x (fun t => wk J n z y (fun t' => F (t + t')))

/-- All walks from `x` to `y`. -/
noncomputable def wks (J : ι → ι → ℝ≥0∞) (x y : ι) (F : (ι → ℝ) → ℝ≥0∞) : ℝ≥0∞ := ∑' n, wk J n x y F

variable {α : Type u} [MeasurableSpace α]

@[fun_prop] lemma meas_single (x : ι) : Measurable (fun s : ℝ => (Pi.single x s : ι → ℝ)) :=
  measurable_pi_iff.2 fun i => by
    by_cases h : i = x
    · subst h; simp only [Pi.single_eq_same]; exact measurable_id
    · simp only [Pi.single_eq_of_ne h]; exact measurable_const

lemma stay_meas (x : ι) {F : α → (ι → ℝ) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun a => stay x (F a)) := by
  unfold stay
  exact Measurable.lintegral_prod_right' (f := fun p : α × ℝ => F p.1 (Pi.single x p.2))
    (hF.comp (measurable_fst.prodMk ((meas_single x).comp measurable_snd)))

lemma wk_meas (J : ι → ι → ℝ≥0∞) (n : ℕ) : ∀ {α : Type u} [MeasurableSpace α] (x y : ι) {F : α → (ι → ℝ) → ℝ≥0∞},
    Measurable (Function.uncurry F) → Measurable (fun a => wk J n x y (F a)) := by
  induction n with
  | zero =>
    intro α _ x y F hF
    unfold wk
    split_ifs
    · exact stay_meas x hF
    · exact measurable_const
  | succ n ih =>
    intro α _ x y F hF
    unfold wk
    refine Finset.measurable_fun_sum _ fun z _ => Measurable.const_mul ?_ _
    refine stay_meas x (F := fun a t => wk J n z y (fun t' => F a (t + t'))) ?_
    refine ih (α := α × (ι → ℝ)) z y (F := fun p t' => F p.1 (p.2 + t')) ?_
    exact hF.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd))

lemma wks_meas (J : ι → ι → ℝ≥0∞) {α : Type u} [MeasurableSpace α] (x y : ι) {F : α → (ι → ℝ) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) : Measurable (fun a => wks J x y (F a)) :=
  Measurable.tsum fun n => wk_meas J n x y hF

lemma shift_meas {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (Function.uncurry fun (t t' : ι → ℝ) => F (t + t')) := hF.comp (measurable_fst.add measurable_snd)

lemma shift_meas' {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) (t : ι → ℝ) : Measurable (fun t' => F (t + t')) :=
  hF.comp (measurable_const.add measurable_id)

/-! ### Linearity and monotonicity -/

lemma stay_mono (x : ι) {F F' : (ι → ℝ) → ℝ≥0∞} (h : ∀ t, 0 ≤ t → F t ≤ F' t) : stay x F ≤ stay x F' :=
  setLIntegral_mono' measurableSet_Ioi fun s hs => h _ (by
    intro i; by_cases h : i = x
    · subst h; simpa using (mem_Ioi.1 hs).le
    · simp [h])

lemma wk_mono (J : ι → ι → ℝ≥0∞) (n : ℕ) : ∀ (x y : ι) {F F' : (ι → ℝ) → ℝ≥0∞}, (∀ t, 0 ≤ t → F t ≤ F' t) →
    wk J n x y F ≤ wk J n x y F' := by
  induction n with
  | zero => intro x y F F' h; unfold wk; split_ifs; exacts [stay_mono x h, le_rfl]
  | succ n ih =>
    intro x y F F' h
    unfold wk
    refine Finset.sum_le_sum fun z _ => mul_le_mul_right (stay_mono x fun t ht => ih z y fun t' ht' => h _ (add_nonneg ht ht')) _

lemma wks_mono (J : ι → ι → ℝ≥0∞) (x y : ι) {F F' : (ι → ℝ) → ℝ≥0∞} (h : ∀ t, 0 ≤ t → F t ≤ F' t) :
    wks J x y F ≤ wks J x y F' := tsum_le_tsum fun n => wk_mono J n x y h

lemma wks_congr (J : ι → ι → ℝ≥0∞) (x y : ι) {F F' : (ι → ℝ) → ℝ≥0∞} (h : ∀ t, 0 ≤ t → F t = F' t) :
    wks J x y F = wks J x y F' :=
  le_antisymm (wks_mono J x y fun t ht => (h t ht).le) (wks_mono J x y fun t ht => (h t ht).ge)

lemma stay_tsum (x : ι) {F : ℕ → (ι → ℝ) → ℝ≥0∞} (hF : ∀ k, Measurable (F k)) :
    stay x (fun t => ∑' k, F k t) = ∑' k, stay x (F k) :=
  lintegral_tsum fun k => ((hF k).comp (meas_single x)).aemeasurable

lemma stay_add (x : ι) {F F' : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    stay x (fun t => F t + F' t) = stay x F + stay x F' := lintegral_add_left (hF.comp (meas_single x)) _

lemma stay_mul (x : ι) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) (c : ℝ≥0∞) :
    stay x (fun t => c * F t) = c * stay x F := lintegral_const_mul c (hF.comp (meas_single x))

lemma stay_sum (x : ι) {κ : Type*} (s : Finset κ) {F : κ → (ι → ℝ) → ℝ≥0∞} (hF : ∀ k, Measurable (F k)) :
    stay x (fun t => ∑ k ∈ s, F k t) = ∑ k ∈ s, stay x (F k) :=
  lintegral_finsetSum _ fun k _ => (hF k).comp (meas_single x)

lemma wk_tsum (J : ι → ι → ℝ≥0∞) (n : ℕ) : ∀ (x y : ι) {F : ℕ → (ι → ℝ) → ℝ≥0∞}, (∀ k, Measurable (F k)) →
    wk J n x y (fun t => ∑' k, F k t) = ∑' k, wk J n x y (F k) := by
  induction n with
  | zero => intro x y F hF; unfold wk; split_ifs; exacts [stay_tsum x hF, by simp]
  | succ n ih =>
    intro x y F hF
    unfold wk
    have : ∀ z, stay x (fun t => wk J n z y (fun t' => ∑' k, F k (t + t')))
        = ∑' k, stay x (fun t => wk J n z y (fun t' => F k (t + t'))) := fun z => by
      rw [← stay_tsum x fun k => wk_meas J n z y (shift_meas (hF k))]
      congr 1; ext t
      exact ih z y fun k => shift_meas' (hF k) t
    simp only [this, ← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]

lemma wk_add (J : ι → ι → ℝ≥0∞) (n : ℕ) : ∀ (x y : ι) {F F' : (ι → ℝ) → ℝ≥0∞}, Measurable F → Measurable F' →
    wk J n x y (fun t => F t + F' t) = wk J n x y F + wk J n x y F' := by
  induction n with
  | zero => intro x y F F' hF _; unfold wk; split_ifs; exacts [stay_add x hF, by simp]
  | succ n ih =>
    intro x y F F' hF hF'
    unfold wk
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_add, ← stay_add x (wk_meas J n z y (shift_meas hF))]
    congr 2; ext t
    exact ih z y (shift_meas' hF t) (shift_meas' hF' t)

lemma wk_mul (J : ι → ι → ℝ≥0∞) (n : ℕ) : ∀ (x y : ι) {F : (ι → ℝ) → ℝ≥0∞}, Measurable F → ∀ c : ℝ≥0∞,
    wk J n x y (fun t => c * F t) = c * wk J n x y F := by
  induction n with
  | zero => intro x y F hF c; unfold wk; split_ifs; exacts [stay_mul x hF c, by simp]
  | succ n ih =>
    intro x y F hF c
    unfold wk
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_left_comm, ← stay_mul x (wk_meas J n z y (shift_meas hF))]
    congr 2; ext t
    exact ih z y (shift_meas' hF t) c

lemma wks_add (J : ι → ι → ℝ≥0∞) (x y : ι) {F F' : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) (hF' : Measurable F') :
    wks J x y (fun t => F t + F' t) = wks J x y F + wks J x y F' := by
  unfold wks
  rw [← tsum_add]
  exact tsum_congr fun n => wk_add J n x y hF hF'

/-- As `wks_add`, with only the first function measurable. -/
lemma wk_add' (J : ι → ι → ℝ≥0∞) (n : ℕ) : ∀ (x y : ι) {F F' : (ι → ℝ) → ℝ≥0∞}, Measurable F →
    wk J n x y (fun t => F t + F' t) = wk J n x y F + wk J n x y F' := by
  induction n with
  | zero => intro x y F F' hF; unfold wk; split_ifs; exacts [stay_add x hF, by simp]
  | succ n ih =>
    intro x y F F' hF
    unfold wk
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_add, ← stay_add x (wk_meas J n z y (shift_meas hF))]
    congr 2; ext t
    exact ih z y (shift_meas' hF t)

lemma wks_add' (J : ι → ι → ℝ≥0∞) (x y : ι) {F F' : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    wks J x y (fun t => F t + F' t) = wks J x y F + wks J x y F' := by
  unfold wks
  rw [← tsum_add]
  exact tsum_congr fun n => wk_add' J n x y hF

lemma stay_add_le (x : ι) (F F' : (ι → ℝ) → ℝ≥0∞) : stay x F + stay x F' ≤ stay x (fun t => F t + F' t) :=
  le_lintegral_add _ _

lemma wk_add_le (J : ι → ι → ℝ≥0∞) (n : ℕ) : ∀ (x y : ι) (F F' : (ι → ℝ) → ℝ≥0∞),
    wk J n x y F + wk J n x y F' ≤ wk J n x y (fun t => F t + F' t) := by
  induction n with
  | zero => intro x y F F'; unfold wk; split_ifs; exacts [stay_add_le x F F', by simp]
  | succ n ih =>
    intro x y F F'
    unfold wk
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← mul_add]
    exact mul_le_mul_right ((stay_add_le x _ _).trans (stay_mono x fun t _ => ih z y _ _)) _

/-- No measurability is needed for this direction. -/
lemma wks_add_le (J : ι → ι → ℝ≥0∞) (x y : ι) {F F' : (ι → ℝ) → ℝ≥0∞} :
    wks J x y F + wks J x y F' ≤ wks J x y (fun t => F t + F' t) := by
  unfold wks
  rw [← tsum_add]
  exact tsum_le_tsum fun n => wk_add_le J n x y F F'

lemma wks_mul (J : ι → ι → ℝ≥0∞) (x y : ι) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) (c : ℝ≥0∞) :
    wks J x y (fun t => c * F t) = c * wks J x y F := by
  unfold wks
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => wk_mul J n x y hF c

lemma wks_zero (J : ι → ι → ℝ≥0∞) (x y : ι) : wks J x y (fun _ => 0) = 0 := by
  have := wks_mul J x y (F := fun _ => 0) measurable_const 0
  simpa using this

lemma wks_sum (J : ι → ι → ℝ≥0∞) (x y : ι) {κ : Type*} [DecidableEq κ] (s : Finset κ) {F : κ → (ι → ℝ) → ℝ≥0∞}
    (hF : ∀ k, Measurable (F k)) : wks J x y (fun t => ∑ k ∈ s, F k t) = ∑ k ∈ s, wks J x y (F k) := by
  induction s using Finset.induction_on with
  | empty => simpa using wks_zero J x y
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [wks_add J x y (hF a) (Finset.measurable_fun_sum _ fun k _ => hF k), ih]

/-! ### The cutting lemma -/

/-- `s ds` is the convolution of `ds` with itself. -/
lemma stay_stay (x : ι) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    stay x (fun t => stay x (fun t' => F (t + t'))) = stay x (fun t => ENNReal.ofReal (t x) * F t) := by
  set f : ℝ → ℝ≥0∞ := fun s => F (Pi.single x s) with hf
  have mf : Measurable f := hF.comp (meas_single x)
  have e : ∀ s s' : ℝ, F (Pi.single x s + Pi.single x s') = f (s + s') := fun s s' => by rw [← Pi.single_add]
  unfold stay
  simp only [e, Pi.single_eq_same]
  -- substitute `u = s + s'`
  have sub : ∀ s : ℝ, ∫⁻ s' in Ioi (0:ℝ), f (s + s') = ∫⁻ u, (Ioi s).indicator f u := fun s => by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_add_left_eq_self (fun u => (Ioi s).indicator f u) s]
    refine lintegral_congr fun s' => ?_
    by_cases h : 0 < s'
    · rw [indicator_of_mem (mem_Ioi.2 h), indicator_of_mem (mem_Ioi.2 (by linarith))]
    · rw [indicator_of_notMem (by simpa using h), indicator_of_notMem (by simpa using h)]
  simp only [sub]
  have mi : Measurable (Function.uncurry fun s u : ℝ => (Ioi s).indicator f u) := by
    have : (Function.uncurry fun s u : ℝ => (Ioi s).indicator f u)
        = {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => f p.2) := by
      ext p; simp [Function.uncurry, indicator]
    rw [this]
    exact (mf.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
  rw [lintegral_lintegral_swap mi.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun u => ?_
  have e2 : ∀ s, (Ioi s).indicator f u = (Iio u).indicator (fun _ => f u) s := fun s => by simp [indicator]
  simp only [e2]
  rw [lintegral_indicator measurableSet_Iio, setLIntegral_const, Measure.restrict_apply measurableSet_Iio,
    Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
  by_cases h : 0 < u
  · rw [indicator_of_mem (mem_Ioi.2 h), mul_comm]
  · rw [indicator_of_notMem (by simpa using h), ENNReal.ofReal_of_nonpos (not_lt.1 h), mul_zero]

lemma stay_time_ne {x w : ι} (h : x ≠ w) (F : (ι → ℝ) → ℝ≥0∞) : stay x (fun t => ENNReal.ofReal (t w) * F t) = 0 := by
  unfold stay
  simp [Pi.single_eq_of_ne h.symm]

lemma time_meas (w : ι) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun t : ι → ℝ => ENNReal.ofReal (t w) * F t) := (measurable_pi_apply w).ennreal_ofReal.mul hF

/-- Cutting at each visit to `w`, for walks with `n` steps. -/
lemma wk_cut (J : ι → ι → ℝ≥0∞) (w y : ι) (n : ℕ) : ∀ (x : ι) {F : (ι → ℝ) → ℝ≥0∞}, Measurable F →
    wk J n x y (fun t => ENNReal.ofReal (t w) * F t)
      = ∑ p ∈ Finset.antidiagonal n, wk J p.1 x w (fun t => wk J p.2 w y (fun t' => F (t + t'))) := by
  induction n with
  | zero =>
    intro x F hF
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    by_cases hxw : x = w
    · subst hxw
      by_cases hxy : x = y
      · subst hxy
        simp only [wk, ite_true]
        exact (stay_stay x hF).symm
      · simp [wk, hxy, stay]
    · by_cases hxy : x = y
      · subst hxy
        simp only [wk, if_neg hxw, ite_true]
        exact stay_time_ne hxw F
      · simp [wk, hxw, hxy]
  | succ n ih =>
    intro x F hF
    rw [Finset.Nat.sum_antidiagonal_succ]
    -- split the local time at `w` into the first stay and the rest
    have split : ∀ z, stay x (fun t => wk J n z y (fun t' => ENNReal.ofReal ((t + t') w) * F (t + t')))
        = stay x (fun t => ENNReal.ofReal (t w) * wk J n z y (fun t' => F (t + t')))
          + stay x (fun t => wk J n z y (fun t' => ENNReal.ofReal (t' w) * F (t + t'))) := fun z => by
      rw [← stay_add x (time_meas w (wk_meas J n z y (shift_meas hF)))]
      have h : ∀ t : ι → ℝ, 0 ≤ t → wk J n z y (fun t' => ENNReal.ofReal ((t + t') w) * F (t + t'))
          = ENNReal.ofReal (t w) * wk J n z y (fun t' => F (t + t'))
            + wk J n z y (fun t' => ENNReal.ofReal (t' w) * F (t + t')) := fun t ht => by
        rw [← wk_mul J n z y (shift_meas' hF t), ← wk_add J n z y ((shift_meas' hF t).const_mul _)
          (time_meas w (shift_meas' hF t))]
        refine le_antisymm (wk_mono J n z y fun t' ht' => le_of_eq ?_) (wk_mono J n z y fun t' ht' => le_of_eq ?_) <;>
          rw [Pi.add_apply, ENNReal.ofReal_add (ht w) (ht' w), add_mul]
      exact le_antisymm (stay_mono x fun t ht => (h t ht).le) (stay_mono x fun t ht => (h t ht).ge)
    have unf : wk J (n + 1) x y (fun t => ENNReal.ofReal (t w) * F t)
        = ∑ z, J x z * stay x (fun t => wk J n z y (fun t' => ENNReal.ofReal ((t + t') w) * F (t + t'))) := rfl
    rw [unf]
    simp only [split, mul_add, Finset.sum_add_distrib]
    congr 1
    · by_cases hxw : x = w
      · subst hxw
        simp only [wk, ite_true]
        rw [stay_sum x _ fun z => (stay_meas x (F := fun t t' => wk J n z y (fun t'' => F (t + (t' + t''))))
          (by
            refine wk_meas J n z y (α := (ι → ℝ) × (ι → ℝ)) (F := fun p t'' => F (p.1 + (p.2 + t''))) ?_
            exact hF.comp ((measurable_fst.comp measurable_fst).add
              ((measurable_snd.comp measurable_fst).add measurable_snd)))).const_mul _]
        refine Finset.sum_congr rfl fun z _ => ?_
        have m := wk_meas J n z y (shift_meas hF)
        rw [stay_mul x (stay_meas x (F := fun t t' => wk J n z y (fun t'' => F (t + (t' + t''))))
          (by
            refine wk_meas J n z y (α := (ι → ℝ) × (ι → ℝ)) (F := fun p t'' => F (p.1 + (p.2 + t''))) ?_
            exact hF.comp ((measurable_fst.comp measurable_fst).add
              ((measurable_snd.comp measurable_fst).add measurable_snd))))]
        rw [← stay_stay x m]
        simp only [add_assoc]
      · simp only [wk, hxw, ite_false]
        exact Finset.sum_eq_zero fun z _ => by rw [stay_time_ne hxw, mul_zero]
    · simp only [wk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum, ← stay_sum x _ fun p : ℕ × ℕ => wk_meas J p.1 z w (α := ι → ℝ)
        (F := fun t t' => wk J p.2 w y (fun t'' => F (t + t' + t'')))
        (wk_meas J p.2 w y (α := (ι → ℝ) × (ι → ℝ)) (F := fun q t'' => F (q.1 + q.2 + t''))
          (hF.comp (((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)).add measurable_snd)))]
      congr 2; ext t
      rw [ih z (shift_meas' hF t)]
      simp only [add_assoc]

lemma tsum_antidiag (f : ℕ → ℕ → ℝ≥0∞) : ∑' n, ∑ p ∈ Finset.antidiagonal n, f p.1 p.2 = ∑' k, ∑' m, f k m := by
  rw [← tsum_prod, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq, tsum_sigma']
  exact tsum_congr fun n => by rw [← Finset.tsum_subtype]; rfl

lemma tsum_fsum {κ : Type*} (s : Finset κ) (f : κ → ℕ → ℝ≥0∞) : ∑' k, ∑ i ∈ s, f i k = ∑ i ∈ s, ∑' k, f i k :=
  Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable

/-- **The cutting lemma.** -/
theorem wks_cut (J : ι → ι → ℝ≥0∞) (x w y : ι) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    wks J x y (fun t => ENNReal.ofReal (t w) * F t) = wks J x w (fun t => wks J w y (fun t' => F (t + t'))) := by
  unfold wks
  simp only [wk_cut J w y _ x hF]
  rw [tsum_antidiag fun k m => wk J k x w (fun t => wk J m w y (fun t' => F (t + t')))]
  exact tsum_congr fun k => (wk_tsum J k x w fun m => wk_meas J m w y (shift_meas hF)).symm

/-! ### Decomposition at the first `v`-step -/

lemma wk_step (J v : ι → ι → ℝ≥0∞) (y : ι) (n : ℕ) : ∀ (x : ι) {F : (ι → ℝ) → ℝ≥0∞}, Measurable F →
    wk (fun a b => J a b + v a b) (n + 1) x y F = wk J (n + 1) x y F
      + ∑ p ∈ Finset.antidiagonal n, ∑ z, ∑ z', v z z'
        * wk J p.1 x z (fun t => wk (fun a b => J a b + v a b) p.2 z' y (fun t' => F (t + t'))) := by
  have m3 : ∀ {F : (ι → ℝ) → ℝ≥0∞}, Measurable F → ∀ (k m : ℕ) (a z z' : ι), Measurable (fun t : ι → ℝ =>
      wk J k a z (fun t' => wk (fun a b => J a b + v a b) m z' y (fun t'' => F (t + t' + t'')))) :=
    fun {F} hF k m a z z' => wk_meas J k a z (α := ι → ℝ)
      (F := fun t t' => wk (fun a b => J a b + v a b) m z' y (fun t'' => F (t + t' + t'')))
      (wk_meas _ m z' y (α := (ι → ℝ) × (ι → ℝ)) (F := fun q t'' => F (q.1 + q.2 + t''))
        (hF.comp (((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)).add measurable_snd)))
  have first : ∀ (n : ℕ) (x : ι) {F : (ι → ℝ) → ℝ≥0∞}, 
      ∑ z, ∑ z', v z z' * wk J 0 x z (fun t => wk (fun a b => J a b + v a b) n z' y (fun t' => F (t + t')))
        = ∑ z', v x z' * stay x (fun t => wk (fun a b => J a b + v a b) n z' y (fun t' => F (t + t'))) := by
    intro n x F
    rw [Finset.sum_eq_single x (fun z _ hz => Finset.sum_eq_zero fun z' _ => by simp [wk, hz.symm]) (by simp)]
    simp [wk]
  induction n with
  | zero =>
    intro x F hF
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    rw [first 0 x]
    change ∑ z, (J x z + v x z) * _ = ∑ z, J x z * _ + _
    simp only [add_mul, Finset.sum_add_distrib]
    rfl
  | succ n ih =>
    intro x F hF
    rw [Finset.Nat.sum_antidiagonal_succ]
    dsimp only
    rw [first (n + 1) x]
    change ∑ z, (J x z + v x z) * stay x (fun t => wk (fun a b => J a b + v a b) (n + 1) z y (fun t' => F (t + t'))) = _
    simp only [add_mul, Finset.sum_add_distrib]
    rw [add_comm (∑ z', v x z' * _), ← add_assoc]
    congr 1
    have e : ∀ z, stay x (fun t => wk (fun a b => J a b + v a b) (n + 1) z y (fun t' => F (t + t')))
        = stay x (fun t => wk J (n + 1) z y (fun t' => F (t + t')))
          + ∑ p ∈ Finset.antidiagonal n, ∑ a, ∑ a', v a a' * stay x (fun t => wk J p.1 z a
              (fun t' => wk (fun a b => J a b + v a b) p.2 a' y (fun t'' => F (t + t' + t'')))) := fun z => by
      simp only [ih z (shift_meas' hF _)]
      rw [stay_add x (wk_meas J (n + 1) z y (shift_meas hF))]
      congr 1
      simp only [← add_assoc]
      rw [stay_sum x _ fun p => Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun a' _ =>
        (m3 hF p.1 p.2 z a a').const_mul _]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [stay_sum x _ fun a => Finset.measurable_fun_sum _ fun a' _ => (m3 hF p.1 p.2 z a a').const_mul _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [stay_sum x _ fun a' => (m3 hF p.1 p.2 z a a').const_mul _]
      exact Finset.sum_congr rfl fun a' _ => stay_mul x (m3 hF p.1 p.2 z a a') _
    simp only [e, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    change _ = v a a' * ∑ z, J x z * _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _

/-- **Decomposition at the first `v`-step.** -/
theorem wks_step (J v : ι → ι → ℝ≥0∞) (x y : ι) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    wks (fun a b => J a b + v a b) x y F = wks J x y F
      + ∑ z, ∑ z', v z z' * wks J x z (fun t => wks (fun a b => J a b + v a b) z' y (fun t' => F (t + t'))) := by
  have m2 : ∀ (m : ℕ) (z' : ι), Measurable fun t : ι → ℝ => wk (fun a b => J a b + v a b) m z' y (fun t' => F (t + t')) :=
    fun m z' => wk_meas _ m z' y (shift_meas hF)
  unfold wks
  rw [tsum_eq_zero_add' CompleteLattice.summable, tsum_eq_zero_add' (f := fun n => wk J n x y F) CompleteLattice.summable]
  simp only [wk_step J v y _ x hF]
  have h0 : wk (fun a b => J a b + v a b) 0 x y F = wk J 0 x y F := rfl
  rw [tsum_add, add_assoc, h0]
  congr 2
  rw [tsum_antidiag fun k m => ∑ z, ∑ z', v z z'
    * wk J k x z (fun t => wk (fun a b => J a b + v a b) m z' y (fun t' => F (t + t')))]

  simp only [tsum_fsum, ENNReal.tsum_mul_left]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  congr 1
  exact tsum_congr fun k => (wk_tsum J k x z fun m => m2 m z').symm

end DSTriviality.Walk
