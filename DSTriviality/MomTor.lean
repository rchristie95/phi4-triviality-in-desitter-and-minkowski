module

public import DSTriviality.MomOde
public import DSTriviality.BFFin

/-!
# The flow in the coupling on a finite commutative group

`φ⁴` on a finite commutative group with the couplings `s a(y - x)`.  `mom_flow`: `1/Ĝ(c) - 1/Ĝ(1) ≤ J (∑ a - ∑ a c)` up to an error of second order in the vertex, for the real part `c` of a character.
-/

@[expose] public section

open Finset MeasureTheory

namespace DSTriviality.Mom

open PhiFour

section
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {l mu : ℝ} (hl : 0 < l) {a : A → ℝ} (a0 : ∀ x, 0 ≤ a x) (ae : ∀ x, a (-x) = a x)

/-- The matrix of couplings. -/
def Vm (a : A → ℝ) : Matrix A A ℝ := Matrix.of fun x y => a (y - x)

/-- The two-point function. -/
noncomputable def gg (l mu : ℝ) (a : A → ℝ) (s : ℝ) (y : A) : ℝ := S2 (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 y

/-- Minus the four-point function with two ends summed against `a`. -/
noncomputable def Wm (l mu : ℝ) (a : A → ℝ) (s : ℝ) (y : A) : ℝ := -∑ u, ∑ u', a (u' - u) * U4 (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 y u u'

include hl

lemma S2_gg (s : ℝ) (x y : A) : S2 (fun _ => 4 * l) (fun _ => mu) (s • Vm a) x y = gg l mu a s (y - x) := by
  unfold gg
  rw [← Dom.G_S2 hl, ← Dom.G_S2 hl]
  have h := Spin.ev_equiv (GS.nphi_law (mu := mu) hl) (Equiv.addRight x) (s • Vm a) fun φ => φ 0 * φ (y - x)
  have k : (fun u v => (s • Vm a) (Equiv.addRight x u) (Equiv.addRight x v)) = s • Vm a := by
    ext u v; simp [Vm]
  rw [k] at h
  unfold Spin.G
  rw [← h]
  simp

lemma gg_even (s : ℝ) (y : A) : gg l mu a s (-y) = gg l mu a s y := by
  have h := S2_gg (mu := mu) (a := a) hl s y 0
  rw [zero_sub] at h
  rw [← h, S2_symm]; rfl

include a0 in
lemma nnV {s : ℝ} (s0 : 0 ≤ s) : EntryNonneg (s • Vm a) := fun x y => mul_nonneg s0 (a0 _)

omit hl [Fintype A] [DecidableEq A] in
include ae in
lemma symV (s : ℝ) : (s • Vm a).IsSymm := by
  ext x y; simp only [Matrix.transpose_apply, Matrix.smul_apply, Vm, Matrix.of_apply]; rw [← ae, neg_sub]

include a0 in
lemma gg_nn {s : ℝ} (s0 : 0 ≤ s) (y : A) : 0 ≤ gg l mu a s y := S2_nonneg (fun _ => by positivity) (nnV hl a0 s0) _ _

omit hl [DecidableEq A] in
lemma pair_sum {g : A → ℝ} (ge : ∀ x, g (-x) = g x) (w z : A) : ∑ u, ∑ u', a (u' - u) * (g (w - u) * g (z - u')) = cv g (cv a g) (z - w) := by
  unfold cv
  rw [← Equiv.sum_comp (Equiv.addRight w)]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight (p + w))]
  refine sum_congr rfl fun q _ => ?_
  simp only [Equiv.coe_addRight]
  have e1 : w - (p + w) = -p := by abel
  have e2 : q + (p + w) - (p + w) = q := by abel
  have e3 : z - (q + (p + w)) = z - w - p - q := by abel
  rw [e1, e2, e3, ge]; ring

omit hl [DecidableEq A] in
lemma two_sum {g : A → ℝ} (ge : ∀ x, g (-x) = g x) (y : A) : ∑ w, g w * g (w - y) = cv g g y := by
  unfold cv; exact sum_congr rfl fun w _ => by rw [← ge (w - y), neg_sub]

include a0 ae in
lemma dat {s : ℝ} (s0 : 0 ≤ s) : Dat (4 * l) (gg l mu a s) a (Wm l mu a s) := by
  have hl' : ∀ _ : A, 0 < 4 * l := fun _ => by positivity
  have nn := nnV hl a0 s0
  have sy := symV (a := a) ae s
  set g := gg l mu a s with hg
  have ge := gg_even (mu := mu) (a := a) hl s
  have S : ∀ x y, S2 (fun _ => 4 * l) (fun _ => mu) (s • Vm a) x y = g (y - x) := S2_gg hl s
  have g0 : ∀ x, 0 ≤ g x := gg_nn hl a0 s0
  have ps : ∀ w z, ∑ u, ∑ u', a (u' - u) * (g (w - u) * g (z - u')) = cv g (cv a g) (z - w) := fun w z => pair_sum ge w z
  -- the tree
  have tree : ∀ y, ∑ u, ∑ u', a (u' - u) * ∑ w, 6 * (4 * l) * (g (w - 0) * g (w - y) * g (w - u) * g (w - u')) = 6 * (4 * l) * cv g (cv a g) 0 * cv g g y := fun y => by
    calc _ = ∑ w, 6 * (4 * l) * (g w * g (w - y)) * ∑ u, ∑ u', a (u' - u) * (g (w - u) * g (w - u')) := by
          simp only [mul_sum, sub_zero]
          rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [sum_congr rfl fun w _ => by first | rw [ps w w] | exact sum_congr rfl fun z _ => by rw [ps z z]]
          simp only [sub_self]
          rw [← sum_mul, ← mul_sum, two_sum ge]; ring
  -- the bubbles
  have b1 : ∀ y, ∑ u, ∑ u', a (u' - u) * bub (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 y u u' = (4 * l) ^ 2 * (cv g (cv a g) 0 * (∑ y, g y ^ 2) * cv g g y) := fun y => by
    unfold bub
    simp only [S, sub_zero]
    calc _ = ∑ w, ∑ z, (4 * l) ^ 2 * g (z - w) ^ 2 * (g w * g (w - y)) * ∑ u, ∑ u', a (u' - u) * (g (z - u) * g (z - u')) := by
          simp only [mul_sum]
          rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
          refine sum_congr rfl fun w _ => ?_
          rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = ∑ w, (g w * g (w - y)) * ((4 * l) ^ 2 * cv g (cv a g) 0 * ∑ z, g (z - w) ^ 2) := by
          rw [sum_congr rfl fun w _ => by first | rw [ps w w] | exact sum_congr rfl fun z _ => by rw [ps z z]]
          simp only [sub_self]
          exact sum_congr rfl fun w _ => by rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
          have e : ∀ w, ∑ z, g (z - w) ^ 2 = ∑ y, g y ^ 2 := fun w => Equiv.sum_comp (Equiv.subRight w) fun y => g y ^ 2
          simp only [e]
          rw [← sum_mul, two_sum ge]; ring
  have b2 : ∀ y, ∑ u, ∑ u', a (u' - u) * bub (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 u y u' = (4 * l) ^ 2 * cv g (cv (fun y => g y ^ 2 * cv g (cv a g) y) g) y := fun y => by
    unfold bub
    simp only [S, sub_zero]
    calc _ = ∑ w, ∑ z, (4 * l) ^ 2 * g (z - w) ^ 2 * (g w * g (z - y)) * ∑ u, ∑ u', a (u' - u) * (g (w - u) * g (z - u')) := by
          simp only [mul_sum]
          rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
          refine sum_congr rfl fun w _ => ?_
          rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [sum_congr rfl fun w _ => sum_congr rfl fun z _ => by rw [ps w z]]
          unfold cv
          rw [mul_sum]
          refine sum_congr rfl fun w _ => ?_
          rw [mul_sum, mul_sum, ← Equiv.sum_comp (Equiv.addRight w)]
          refine sum_congr rfl fun t _ => ?_
          simp only [Equiv.coe_addRight, add_sub_cancel_right]
          have k : g (y - w - t) = g (t + w - y) := by rw [show t + w - y = -(y - w - t) by abel]; exact (ge _).symm
          rw [k]; ring
  have b3 : ∀ y, ∑ u, ∑ u', a (u' - u) * bub (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 u' y u = (4 * l) ^ 2 * cv g (cv (fun y => g y ^ 2 * cv g (cv a g) y) g) y := fun y => by
    rw [← b2 y, sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun u' _ => by rw [← ae, neg_sub]
  refine ⟨by positivity, g0, ge, a0, ae, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · unfold Wm
    rw [neg_nonneg]
    exact sum_nonpos fun u _ => sum_nonpos fun u' _ => mul_nonpos_of_nonneg_of_nonpos (a0 _) (lebowitz hl' nn _ _ _ _)
  · rw [← tree]
    unfold Wm
    rw [← sum_neg_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_neg_distrib]
    refine sum_le_sum fun u' _ => ?_
    have h := walk_tree hl' nn sy (fun _ => mu) 0 y u u'
    simp only [S] at h
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left h (a0 _)
  · have h : ∑ u, ∑ u', a (u' - u) * (∑ w, 6 * (4 * l) * (g (w - 0) * g (w - y) * g (w - u) * g (w - u')) + U4 (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 y u u')
        ≤ ∑ u, ∑ u', a (u' - u) * (18 * (bub (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 y u u' + bub (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 u y u' + bub (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 u' y u)) :=
      sum_le_sum fun u _ => sum_le_sum fun u' _ => mul_le_mul_of_nonneg_left (by have := walk_S hl' nn sy (fun _ => mu) 0 y u u'; simpa only [S] using this) (a0 _)
    have e1 : ∑ u, ∑ u', a (u' - u) * (∑ w, 6 * (4 * l) * (g (w - 0) * g (w - y) * g (w - u) * g (w - u')) + U4 (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 y u u')
        = 6 * (4 * l) * cv g (cv a g) 0 * cv g g y - Wm l mu a s y := by
      rw [← tree]; unfold Wm
      rw [sub_neg_eq_add, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun u' _ => by rw [mul_add]
    have e2 : ∑ u, ∑ u', a (u' - u) * (18 * (bub (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 y u u' + bub (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 u y u' + bub (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 u' y u))
        = 18 * ((∑ u, ∑ u', a (u' - u) * bub (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 y u u') + (∑ u, ∑ u', a (u' - u) * bub (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 u y u')
          + ∑ u, ∑ u', a (u' - u) * bub (fun _ => 4 * l) (fun _ => mu) (s • Vm a) 0 u' y u) := by
      simp only [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e1, e2, b1, b2, b3] at h
    refine h.trans (le_of_eq ?_); ring

/-- The derivative of the sum against a character. -/
lemma Tr_deriv (ae : ∀ x, a (-x) = a x) {c : A → ℝ} (hc : Ch c) (s : ℝ) :
    HasDerivAt (fun s => Tr c (gg l mu a s)) (Tr c a * Tr c (gg l mu a s) ^ 2 - 1 / 2 * Tr c (Wm l mu a s)) s := by
  have hl' : ∀ _ : A, 0 < 4 * l := fun _ => by positivity
  have ge := gg_even (mu := mu) (a := a) hl s
  have d : ∀ y, HasDerivAt (fun s => gg l mu a s y) (cv (gg l mu a s) (cv a (gg l mu a s)) y - 1 / 2 * Wm l mu a s y) s := fun y => by
    have h := S2_deriv (lam := fun _ : A => 4 * l) (b := fun _ => mu) hl' 0 (Vm a) s 0 y
    simp only [zero_add] at h
    refine h.congr_deriv ?_
    have sV : (Vm a).IsSymm := by have := symV (a := a) ae 1; rwa [one_smul] at this
    rw [dG_eq _ _ _ sV]
    have e : (Gmat (fun _ => 4 * l) (fun _ => mu) (s • Vm a) * Vm a * Gmat (fun _ => 4 * l) (fun _ => mu) (s • Vm a)) 0 y = cv (gg l mu a s) (cv a (gg l mu a s)) y := by
      have ps := pair_sum (a := a) ge 0 y
      rw [sub_zero] at ps
      rw [← ps]
      simp only [Matrix.mul_apply, sum_mul, Gmat, Matrix.of_apply, S2_gg hl, sub_zero]
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun u' _ => by rw [zero_sub, ge]; unfold Vm; simp only [Matrix.of_apply]; ring
    rw [e]; unfold Wm Vm; simp only [Matrix.of_apply]; ring
  have h := HasDerivAt.fun_sum (u := univ) fun y _ => (d y).mul_const (c y)
  refine h.congr_deriv ?_
  have : ∑ y, (cv (gg l mu a s) (cv a (gg l mu a s)) y - 1 / 2 * Wm l mu a s y) * c y = Tr c (fun y => cv (gg l mu a s) (cv a (gg l mu a s)) y - 1 / 2 * Wm l mu a s y) := rfl
  rw [this, Tr_sub, Tr_mul, Tr_cv hc _ (cv_even ae ge), Tr_cv hc _ ge]; ring

/-- At zero coupling the sites are independent. -/
lemma gg_zero {y : A} (hy : y ≠ 0) : gg l mu a 0 y = 0 := by
  unfold gg; rw [zero_smul]
  have h := integral_involution (volume : Measure (A → ℝ)) (signs fun i => if i = y then 1 else 0) (fun φ => by
      ext i; change sgn _ * (sgn _ * φ i) = φ i; rw [← mul_assoc, sgn_sq, one_mul]) (fun φ => φ 0 * φ y * weight (fun _ => 4 * l) (fun _ => mu) 0 φ)
  have p : ∀ φ : A → ℝ, pair 0 φ = 0 := fun φ => by simp [pair]
  have e : ∀ φ : A → ℝ, (signs (fun i => if i = y then 1 else 0) φ) 0 * (signs (fun i => if i = y then 1 else 0) φ) y * weight (fun _ => 4 * l) (fun _ => mu) 0 (signs (fun i => if i = y then 1 else 0) φ)
      = -(φ 0 * φ y * weight (fun _ => 4 * l) (fun _ => mu) 0 φ) := fun φ => by
    unfold weight
    rw [site_signs, p, p]
    have s0 : (signs (fun i => if i = y then 1 else 0) φ) 0 = φ 0 := by change sgn (if (0 : A) = y then 1 else 0) * φ 0 = φ 0; rw [ite_eq_right hy.symm]; simp [sgn]
    have s1 : (signs (fun i => if i = y then 1 else 0) φ) y = -φ y := by change sgn (if y = y then 1 else 0) * φ y = -φ y; rw [ite_eq_left rfl]; simp [sgn]
    rw [s0, s1]; ring
  simp only [e] at h
  rw [integral_neg] at h
  unfold S2 avg
  rw [show ∫ φ : A → ℝ, φ 0 * φ y * weight (fun _ => 4 * l) (fun _ => mu) 0 φ = 0 by linarith, zero_div]

/-- The sum against a character is positive. -/
lemma Tr_pos {c : A → ℝ} (hc : Ch c) (s : ℝ) : 0 < Tr c (gg l mu a s) := by
  have hl' : ∀ _ : A, 0 < 4 * l := fun _ => by positivity
  have cs : ∀ x, c (-x) = c x := fun x => by have := hc.add 0 x; rw [zero_add, zero_sub, hc.one] at this; linarith
  -- the variance
  have T : Tame (fun φ : A → ℝ => ∑ x, c x * φ x) := by
    have : ∀ F : Finset A, Tame (fun φ : A → ℝ => ∑ x ∈ F, c x * φ x) := fun F => by
      induction F using Finset.induction_on with
      | empty => simpa using Tame.const (ι := A) 0
      | insert x F hx ih =>
        simp only [sum_insert hx]
        obtain ⟨m1, C, k, C0, h1⟩ := (Tame.const (ι := A) (c x)).mul (.coord x)
        obtain ⟨m2, C', k', C0', h2⟩ := ih
        refine ⟨m1.add m2, C + C', max k k', by positivity, fun φ => (abs_add_le _ _).trans ?_⟩
        have n := nsq_nonneg φ
        rw [add_mul]
        refine add_le_add ((h1 φ).trans ?_) ((h2 φ).trans ?_)
        · gcongr; exact le_max_left _ _
        · gcongr; exact le_max_right _ _
    exact this univ
  have v : 0 < avg (fun _ => 4 * l) (fun _ => mu) (s • Vm a) fun φ : A → ℝ => (∑ x, c x * φ x) * ∑ x, c x * φ x := by
    refine div_pos ?_ (part_pos hl' _)
    refine (integral_pos_iff_support_of_nonneg (fun φ => mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le) (tame_int hl' _ (T.mul T))).2 ?_
    refine IsOpen.measure_pos _ ?_ ⟨fun x => if x = 0 then 1 else 0, ?_⟩
    · refine Continuous.isOpen_support ?_
      simp only [site, pair]
      have cs : Continuous fun φ : A → ℝ => ∑ x, c x * φ x := continuous_finsetSum _ fun x _ => by fun_prop
      refine Continuous.mul (cs.mul cs) (Real.continuous_exp.comp ?_)
      exact (continuous_finsetSum _ fun i _ => by fun_prop).neg.add (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by fun_prop))
    · rw [Function.mem_support]
      have : ∑ x : A, c x * (if x = 0 then (1 : ℝ) else 0) = 1 := by simp [hc.one]
      rw [this]
      exact mul_ne_zero (by norm_num) (Real.exp_pos _).ne'
  have e : avg (fun _ => 4 * l) (fun _ => mu) (s • Vm a) (fun φ : A → ℝ => (∑ x, c x * φ x) * ∑ x, c x * φ x) = (∑ x, c x ^ 2) * Tr c (gg l mu a s) := by
    have e1 : (fun φ : A → ℝ => (∑ x, c x * φ x) * ∑ x, c x * φ x) = fun φ => ∑ x, ∑ y, (c x * c y) * (φ x * φ y) := by
      ext φ; rw [sum_mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have t : ∀ x y : A, Tame fun φ : A → ℝ => (c x * c y) * (φ x * φ y) := fun x y => (Tame.const _).mul ((Tame.coord x).mul (.coord y))
    have t2 : ∀ x : A, ∀ F : Finset A, Integrable fun φ : A → ℝ => (∑ y ∈ F, (c x * c y) * (φ x * φ y)) * weight (fun _ => 4 * l) (fun _ => mu) (s • Vm a) φ := fun x F => by
      simp only [sum_mul]; exact integrable_finsetSum _ fun y _ => tame_int hl' _ (t x y)
    have e2 : avg (fun _ => 4 * l) (fun _ => mu) (s • Vm a) (fun φ : A → ℝ => ∑ x, ∑ y, (c x * c y) * (φ x * φ y)) = ∑ x, ∑ y, (c x * c y) * gg l mu a s (y - x) := by
      have h1 : ∀ x, avg (fun _ => 4 * l) (fun _ => mu) (s • Vm a) (fun φ : A → ℝ => ∑ y, (c x * c y) * (φ x * φ y)) = ∑ y, (c x * c y) * gg l mu a s (y - x) := fun x => by
        rw [avg_sum hl' _ _ _ fun y => t x y]
        exact sum_congr rfl fun y _ => by rw [avg_const_mul, ← S2_gg hl]; rfl
      simp only [← h1]
      unfold avg
      simp only [sum_mul]
      rw [integral_finsetSum _ fun x _ => by simpa only [sum_mul] using t2 x univ, sum_div]
    rw [e1, e2, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    -- a sum over all sites against `c(x + z)`
    have k : ∑ y, c y * gg l mu a s (y - x) = c x * Tr c (gg l mu a s) := by
      have ge := gg_even (mu := mu) (a := a) hl s
      have h := congrFun (congrArg cv (rfl : c = c)) (gg l mu a s)
      have e1 : ∑ y, c y * gg l mu a s (y - x) = ∑ z, gg l mu a s z * c (x + z) := by
        rw [← Equiv.sum_comp (Equiv.addLeft x)]; exact sum_congr rfl fun z _ => by simp [mul_comm]
      have e2 : ∑ z, gg l mu a s z * c (x + z) = ∑ z, gg l mu a s z * c (x - z) := by
        rw [← Equiv.sum_comp (Equiv.neg A)]; exact sum_congr rfl fun z _ => by simp only [Equiv.neg_apply]; rw [ge, ← sub_eq_add_neg]
      have e3 : ∑ z, gg l mu a s z * c (x + z) + ∑ z, gg l mu a s z * c (x - z) = 2 * (c x * Tr c (gg l mu a s)) := by
        unfold Tr
        rw [← sum_add_distrib, mul_sum, mul_sum]
        exact sum_congr rfl fun z _ => by rw [← mul_add, hc.add]; ring
      linarith
    calc _ = c x * ∑ y, c y * gg l mu a s (y - x) := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [k]; ring
  rw [e] at v
  exact pos_of_mul_pos_right v (sum_nonneg fun x _ => sq_nonneg _)

omit hl in
/-- The two-point function increases with the coupling. -/
lemma gg_mono (hl : 0 < l) (a0 : ∀ x, 0 ≤ a x) (ae : ∀ x, a (-x) = a x) {s J : ℝ} (s0 : 0 ≤ s) (h : s ≤ J) (y : A) : gg l mu a s y ≤ gg l mu a J y := by
  have := S2_le_add (lam := fun _ : A => 4 * l) (fun _ => by positivity) (nnV hl a0 s0) (symV (a := a) ae s) (nnV hl a0 (sub_nonneg.2 h)) (symV (a := a) ae (J - s)) (fun _ => mu) 0 y
  rwa [← add_smul, add_sub_cancel] at this

/-- **The flow in the coupling.** -/
theorem mom_flow (a0 : ∀ x, 0 ≤ a x) (ae : ∀ x, a (-x) = a x) (α0 : 0 < ∑ x, a x) {J : ℝ} (J0 : 0 ≤ J) {c : A → ℝ} (hc : Ch c) {B m P : ℝ} (hB : ∑ y, gg l mu a J y ^ 2 ≤ B) (hm : ∀ y, gg l mu a J y * (1 - c y) ≤ m)
    (lB : 24 * l * B ≤ 1) (hP : (∑ x, a x - Tr c a) * J ≤ P)
    (small : 216 * (4 * l) ^ 2 * B ^ 2 * P ^ 2 * Tr (fun _ => 1) (gg l mu a J) + (216 * (4 * l) ^ 2 * B ^ 2 * P + 36 * (4 * l) ^ 2 * B * m) * Real.log (1 + (∑ x, a x) * J * Tr (fun _ => 1) (gg l mu a J)) < P) :
    1 / Tr c (gg l mu a J) - 1 / Tr (fun _ => 1) (gg l mu a J) ≤ (∑ x, a x - Tr c a) * J
      + (216 * (4 * l) ^ 2 * B ^ 2 * P ^ 2 * Tr (fun _ => 1) (gg l mu a J) + (216 * (4 * l) ^ 2 * B ^ 2 * P + 36 * (4 * l) ^ 2 * B * m) * Real.log (1 + (∑ x, a x) * J * Tr (fun _ => 1) (gg l mu a J))) := by
  have B0 : 0 ≤ B := (sum_nonneg fun y _ => sq_nonneg _).trans hB
  have m0 : 0 ≤ m := (mul_nonneg (gg_nn hl a0 J0 0) (sub_nonneg.2 (hc.le 0))).trans (hm 0)
  have T1 : Tr (fun _ => 1) a = ∑ x, a x := by unfold Tr; simp
  have Bs : ∀ s ∈ Set.Icc 0 J, ∑ y, gg l mu a s y ^ 2 ≤ B := fun s hs => (sum_le_sum fun y _ => pow_le_pow_left₀ (gg_nn hl a0 hs.1 y) (gg_mono hl a0 ae hs.1 hs.2 y) 2).trans hB
  have le : ∀ s ∈ Set.Icc 0 J, Tr c (gg l mu a s) ≤ Tr (fun _ => 1) (gg l mu a s) := fun s hs => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hc.le y) (gg_nn hl a0 hs.1 y)
  refine flow_ode (X := fun s => Tr (fun _ => 1) (gg l mu a s)) (Y := fun s => Tr c (gg l mu a s)) (w0 := fun s => Tr (fun _ => 1) (Wm l mu a s)) (wc := fun s => Tr c (Wm l mu a s)) J0 α0 (by positivity) B0 m0
    (fun s hs => by have := Tr_deriv (mu := mu) (a := a) hl ae ch_one s; rwa [T1] at this) (fun s hs => Tr_deriv hl ae hc s) (fun s hs => Tr_pos hl hc s) le ?_
    (fun s hs => sum_nonneg fun y _ => by rw [mul_one]; exact (dat hl a0 ae hs.1).W0 y) (fun s hs => ?_) (by linarith) (fun s hs => ?_) hP ?_ small
  · unfold Tr
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y = 0
    · rw [hy, hc.one]
    · rw [gg_zero hl hy, zero_mul, zero_mul]
  · have D := dat (mu := mu) hl a0 ae hs.1
    have X2 := Tr_cv ch_one (gg l mu a s) D.ge
    calc Tr (fun _ => 1) (Wm l mu a s) ≤ Tr (fun _ => 1) (fun y => 6 * (4 * l) * cv (gg l mu a s) (cv a (gg l mu a s)) 0 * cv (gg l mu a s) (gg l mu a s) y) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (D.up y) zero_le_one
      _ = 6 * (4 * l) * cv (gg l mu a s) (cv a (gg l mu a s)) 0 * Tr (fun _ => 1) (gg l mu a s) ^ 2 := by rw [Tr_mul, X2]; ring
      _ ≤ _ := by
          have := (D.beta 0).trans (mul_le_mul_of_nonneg_left (Bs s hs) α0.le)
          gcongr
  · refine (dat (mu := mu) hl a0 ae hs.1).err hc rfl rfl (Tr_pos hl hc s) (le s hs) (Bs s hs) fun y => ?_
    exact (mul_le_mul_of_nonneg_right (gg_mono hl a0 ae hs.1 hs.2 y) (sub_nonneg.2 (hc.le y))).trans (hm y)
  · rw [sub_nonneg]; unfold Tr; exact sum_le_sum fun y _ => mul_le_of_le_one_right (a0 y) (hc.le y)

end

end DSTriviality.Mom
