module

public import DSTriviality.CumReal

/-!
# Theorem 2 and the expansion in Proposition 3 of `notes/transport_notes.md`, for one system

`Flow`: the path (3.1).  `transport_two`: a source of size `h₀` in the lattice with the added coupling is worth a source `≥ h₀ + L` in the plain lattice, with explicit errors.
`transport_three`: the same for a local term (a change of the mass), where one term is kept.
-/

@[expose] public section

open MeasureTheory Filter Topology Real

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **The path (3.1)**: couplings `M + s Q`, `0 ≤ s ≤ τ`, and a source `H(s)` with `H' = -Q m(s)` and `H(τ) = H0`. -/
structure Flow (ρ : Measure ℝ) (M Q : Matrix ι ι ℝ) (τ : ℝ) (H0 : ι → ℝ) (H : ℝ → ι → ℝ) : Prop where
  fin : H τ = H0
  cont : ContinuousOn H (Set.Icc 0 τ)
  ge : ∀ s ∈ Set.Icc 0 τ, ∀ x, H0 x ≤ H s x
  der : ∀ s ∈ Set.Ioo 0 τ, HasDerivAt H (fun u => -∑ v, Q u v * mn (st ρ (M + s • Q) (H s)) v) s

variable {ρ : Measure ℝ} (hρ : Law ρ) (ly : LY.{u} ρ) (h4 : Four ρ) {M Q : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ M x y) (Q0 : ∀ x y, 0 ≤ Q x y) {τ : ℝ} (t0 : 0 ≤ τ)
include hρ

include h4 h0 Q0 t0 in
theorem exists_flow {H0 : ι → ℝ} (n0 : ∀ x, 0 ≤ H0 x) : ∃ H, Flow ρ M Q τ H0 H := by
  obtain ⟨H, a, b, c, d⟩ := flow hρ h4 h0 Q0 t0 n0
  exact ⟨H, a, b, c, d⟩

variable {H0 : ι → ℝ} {H : ℝ → ι → ℝ} (n0 : ∀ x, 0 ≤ H0 x) (fl : Flow ρ M Q τ H0 H)

include h0 Q0 t0 n0 fl in
/-- The source at the start of the path. -/
lemma Flow.start (x : ι) : H0 x + τ * ∑ v, Q x v * mn (st ρ M H0) v ≤ H 0 x := by
  set c := ∑ v, Q x v * mn (st ρ M H0) v
  have d : ∀ s ∈ Set.Ioo 0 τ, HasDerivAt (fun s => H s x + c * s) (-∑ v, Q x v * mn (st ρ (M + s • Q) (H s)) v + c) s := fun s hs => by
    refine (((hasDerivAt_pi.1 (fl.der s hs)) x).add ((hasDerivAt_id s).const_mul c)).congr_deriv ?_
    ring
  have A : AntitoneOn (fun s => H s x + c * s) (Set.Icc 0 τ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => -∑ v, Q x v * mn (st ρ (M + s • Q) (H s)) v + c) (convex_Icc 0 τ) ?_ (fun s hs => ?_) fun s hs => ?_
    · exact ((continuousOn_pi.1 fl.cont) x).add (by fun_prop)
    · rw [interior_Icc] at hs ⊢; exact (d s hs).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have : c ≤ ∑ v, Q x v * mn (st ρ (M + s • Q) (H s)) v := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (mn_mono hρ h0 (fun x y => by have := mul_nonneg hs.1.le (Q0 x y); simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linarith) n0 (fl.ge s (Set.Ioo_subset_Icc_self hs)) v) (Q0 x v)
      linarith
  have := A (Set.left_mem_Icc.2 t0) (Set.right_mem_Icc.2 t0) t0
  simp only [fl.fin, mul_zero, add_zero] at this
  linarith

omit hρ in
/-- Every function along the path, extended to the line. -/
lemma Flow.cont' (fl : Flow ρ M Q τ H0 H) (t0 : 0 ≤ τ) : ∃ c : ℝ → ℝ, Continuous c ∧ (∀ s ∈ Set.Icc 0 τ, c s = s) ∧ Continuous fun s => H (c s) := by
  refine ⟨fun s => max 0 (min τ s), by fun_prop, fun s hs => by simp only; rw [min_eq_right hs.2, max_eq_right hs.1], ?_⟩
  exact fl.cont.comp_continuous (by fun_prop) fun s => ⟨le_max_left _ _, max_le t0 (min_le_left _ _)⟩

lemma Flow.lg_cont (fl : Flow ρ M Q τ H0 H) (t0 : 0 ≤ τ) (F : ι → ℝ) : ContinuousOn (fun s => lg (st ρ (M + s • Q) (H s)) F) (Set.Icc 0 τ) := by
  obtain ⟨c, c1, c2, c3⟩ := fl.cont' t0
  exact (DSTriviality.Src.lg_cont hρ M Q F c1 c3).continuousOn.congr fun s hs => by simp only [c2 s hs]

lemma Flow.rhs_cont (fl : Flow ρ M Q τ H0 H) (t0 : 0 ≤ τ) (F : ι → ℝ) : ContinuousOn (fun s => rhs Q (st ρ (M + s • Q) (H s)) (st ρ (M + s • Q) (H s + F))) (Set.Icc 0 τ) := by
  obtain ⟨c, c1, c2, c3⟩ := fl.cont' t0
  have c4 : Continuous fun s => H (c s) + F := c3.add continuous_const
  have a : Continuous fun s => rhs Q (st ρ (M + c s • Q) (H (c s))) (st ρ (M + c s • Q) (H (c s) + F)) := by
    unfold rhs
    refine continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => continuous_const.mul ?_)
    have m := fun x => st_cont hρ M Q (tm_coord x) c1 c3
    have m' := fun x => st_cont hρ M Q (tm_coord x) c1 c4
    exact ((((m' x).sub (m x)).mul ((m' y).sub (m y))).add (cv_cont hρ M Q x y c1 c4)).sub (cv_cont hρ M Q x y c1 c3)
  exact a.continuousOn.congr fun s hs => by simp only [c2 s hs]

/-- **The transport identity, integrated.** -/
theorem Flow.integral (fl : Flow ρ M Q τ H0 H) (Qs : ∀ x y, Q x y = Q y x) (h0 : ∀ x y, x ≠ y → 0 ≤ M x y) (Q0 : ∀ x y, 0 ≤ Q x y) (t0 : 0 ≤ τ) (n0 : ∀ x, 0 ≤ H0 x) (F : ι → ℝ) :
    lg (st ρ (M + τ • Q) H0) F - lg (st ρ M (H 0)) F = ∫ s in (0:ℝ)..τ, rhs Q (st ρ (M + s • Q) (H s)) (st ρ (M + s • Q) (H s + F)) := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t0 (fl.lg_cont hρ t0 F)
    (fun s hs => transport_id hρ Qs h0 Q0 fl.cont (fun s hs x => (n0 x).trans (fl.ge s hs x)) fl.der F hs)
    ((fl.rhs_cont hρ t0 F).intervalIntegrable_of_Icc t0)
  rw [this, fl.fin, zero_smul, add_zero]

/-- The response of the means. -/
lemma resp (h4 : Four ρ) {N : Matrix ι ι ℝ} (hN : ∀ x y, x ≠ y → 0 ≤ N x y) {K F : ι → ℝ} (K0 : ∀ x, 0 ≤ K x) (F0 : ∀ x, 0 ≤ F x) (u : ι) :
    0 ≤ mn (st ρ N (K + F)) u - mn (st ρ N K) u ∧ mn (st ρ N (K + F)) u - mn (st ρ N K) u ≤ ∑ z, F z * cv (st ρ N K) u z := by
  have a : ∀ x, K x ≤ (K + F) x := fun x => by rw [Pi.add_apply]; linarith [F0 x]
  constructor
  · rw [sub_nonneg]; exact mn_mono hρ hN (fun _ _ => le_rfl) K0 a u
  · refine (le_abs_self _).trans ((mn_diff hρ h4 hN K0 (fun _ => le_rfl) a u).trans_eq ?_)
    exact Finset.sum_congr rfl fun z _ => by rw [Pi.add_apply, add_sub_cancel_left, abs_of_nonneg (F0 z)]

include ly h4 in
/-- **Theorem 2 for one system.** -/
theorem transport_two (h0 : ∀ x y, x ≠ y → 0 ≤ M x y) {w : ι → ℝ} (w0 : ∀ x, 0 < w x) {K : Matrix ι ι ℝ} (Ks : ∀ x y, K x y = K y x) (K0 : ∀ x y, 0 ≤ K x y) {κ : ℝ} (κ0 : 0 ≤ κ) (hK : ∀ x y, K x y ≤ κ)
    {τ h V L : ℝ} (t0 : 0 ≤ τ) (hh : 0 ≤ h) (L0 : 0 < L) (B2 : ∀ s ∈ Set.Icc 0 τ, vr (st ρ (M + s • Matrix.of fun x y => w x * w y * K x y) (h • w)) w ≤ V)
    (B3 : ∀ x, L ≤ τ * ∑ y, w y * K x y * mn (st ρ M (h • w)) y) :
    ∃ J : ι → ℝ, (∀ x, h + L ≤ J x) ∧ ∀ R : ℝ, 0 < R → ∀ f : ι → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ R) →
      |lg (st ρ (M + τ • Matrix.of fun x y => w x * w y * K x y) (h • w)) (fun x => w x * f x)
        - (∑ x, w x * f x * mn (st ρ M fun x => w x * J x) x + 1 / 2 * vr (st ρ M fun x => w x * J x) fun x => w x * f x)| ≤ 1 / 2 * (τ * κ) * (R ^ 2 * V ^ 2 + V) + 6 * R ^ 3 * V / L := by
  have w0' := fun x => (w0 x).le
  set Q : Matrix ι ι ℝ := Matrix.of fun x y => w x * w y * K x y with hQ
  have Q0 : ∀ x y, 0 ≤ Q x y := fun x y => mul_nonneg (mul_nonneg (w0' x) (w0' y)) (K0 x y)
  have Qs : ∀ x y, Q x y = Q y x := fun x y => by simp only [hQ, Matrix.of_apply, Ks x y]; ring
  have n0 : ∀ x, 0 ≤ (h • w) x := fun x => mul_nonneg hh (w0' x)
  obtain ⟨H, fl⟩ := exists_flow hρ h4 h0 Q0 t0 n0
  have Je : (fun x => w x * (H 0 x / w x)) = H 0 := by ext x; have := (w0 x).ne'; field_simp
  have hJ : ∀ x, h + L ≤ H 0 x / w x := fun x => by
    rw [le_div_iff₀ (w0 x)]
    refine le_trans ?_ (fl.start hρ h0 Q0 t0 n0 x)
    have a := mul_le_mul_of_nonneg_right (B3 x) (w0' x)
    have e : ∑ v, Q x v * mn (st ρ M (h • w)) v = (∑ y, w y * K x y * mn (st ρ M (h • w)) y) * w x := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by simp only [hQ, Matrix.of_apply]; ring
    rw [e]; simp only [Pi.smul_apply, smul_eq_mul]; linarith
  refine ⟨fun x => H 0 x / w x, hJ, fun R R0 f f0 fR => ?_⟩
  set F : ι → ℝ := fun x => w x * f x with hF
  have F0 : ∀ x, 0 ≤ F x := fun x => mul_nonneg (w0' x) (f0 x)
  have FR : ∀ x, F x ≤ w x * R := fun x => mul_le_mul_of_nonneg_left (fR x) (w0' x)
  have B2' := B2 0 ⟨le_rfl, t0⟩
  rw [zero_smul, add_zero] at B2'
  have a := start_bound hρ ly h4 h0 w0 hh L0 R0 hJ B2' f0 fR
  have V0 : 0 ≤ V := (vr_nonneg hρ h0 n0 w0').trans B2'
  -- the error of the transport
  have r : ∀ s ∈ Set.uIoc 0 τ, ‖rhs Q (st ρ (M + s • Q) (H s)) (st ρ (M + s • Q) (H s + F))‖ ≤ 1 / 2 * κ * (R ^ 2 * V ^ 2 + V) := fun s hs => by
    rw [Set.uIoc_of_le t0] at hs
    have hs' : s ∈ Set.Icc 0 τ := ⟨hs.1.le, hs.2⟩
    have hN := off_nonneg h0 Q0 hs.1.le
    have H0 : ∀ x, 0 ≤ H s x := fun x => (n0 x).trans (fl.ge s hs' x)
    set ν := st ρ (M + s • Q) (H s)
    set ν' := st ρ (M + s • Q) (H s + F)
    have c0 : ∀ x y, 0 ≤ cv ν x y := cv_nonneg hρ hN H0
    have vV : vr ν w ≤ V := (vr_mono hρ h4 hN n0 (fl.ge s hs') w0' fun _ => le_rfl).trans (B2 s hs')
    have v0 : 0 ≤ vr ν w := vr_nonneg hρ hN H0 w0'
    set χ : ι → ℝ := fun x => ∑ z, w z * cv ν x z with hχ
    have χ0 : ∀ x, 0 ≤ χ x := fun x => Finset.sum_nonneg fun z _ => mul_nonneg (w0' z) (c0 x z)
    have χs : ∑ x, w x * χ x = vr ν w := by
      unfold vr; exact Finset.sum_congr rfl fun x _ => by rw [hχ, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    have d : ∀ x, 0 ≤ mn ν' x - mn ν x ∧ mn ν' x - mn ν x ≤ R * χ x := fun x => by
      obtain ⟨d1, d2⟩ := resp hρ h4 hN H0 F0 x
      refine ⟨d1, d2.trans ?_⟩
      rw [hχ, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have := mul_le_mul_of_nonneg_right (FR z) (c0 x z)
      linarith
    have c1 : ∀ x y, 0 ≤ cv ν' x y ∧ cv ν' x y ≤ cv ν x y := fun x y =>
      ⟨cv_nonneg hρ hN (fun x => add_nonneg (H0 x) (F0 x)) x y, ghs_cov hρ h4 hN H0 (fun x => by rw [Pi.add_apply]; linarith [F0 x]) x y⟩
    have p : ∀ x y, |Q x y * ((mn ν' x - mn ν x) * (mn ν' y - mn ν y) + cv ν' x y - cv ν x y)| ≤ κ * (R ^ 2 * ((w x * χ x) * (w y * χ y)) + w x * w y * cv ν x y) := fun x y => by
      have q0 : 0 ≤ w x * w y := mul_nonneg (w0' x) (w0' y)
      have q1 : 0 ≤ (mn ν' x - mn ν x) * (mn ν' y - mn ν y) := mul_nonneg (d x).1 (d y).1
      have q2 : (mn ν' x - mn ν x) * (mn ν' y - mn ν y) ≤ (R * χ x) * (R * χ y) := mul_le_mul (d x).2 (d y).2 (d y).1 (mul_nonneg R0.le (χ0 x))
      have q3 : |(mn ν' x - mn ν x) * (mn ν' y - mn ν y) + cv ν' x y - cv ν x y| ≤ (R * χ x) * (R * χ y) + cv ν x y := by
        rw [abs_le]; constructor
        · have := mul_nonneg (mul_nonneg R0.le (χ0 x)) (mul_nonneg R0.le (χ0 y)); linarith [(c1 x y).1]
        · linarith [(c1 x y).2, c0 x y]
      rw [abs_mul, abs_of_nonneg (Q0 x y)]
      calc Q x y * _ ≤ (w x * w y * κ) * ((R * χ x) * (R * χ y) + cv ν x y) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hK x y) q0) q3 (abs_nonneg _) (mul_nonneg q0 κ0)
        _ = _ := by ring
    unfold rhs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc _ ≤ ∑ x, ∑ y, κ * (R ^ 2 * ((w x * χ x) * (w y * χ y)) + w x * w y * cv ν x y) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => p x y))
      _ = κ * (R ^ 2 * (vr ν w) ^ 2 + vr ν w) := by
          have e1 : (vr ν w) ^ 2 = ∑ x, ∑ y, (w x * χ x) * (w y * χ y) := by rw [← χs, sq, Finset.sum_mul_sum]
          rw [e1]; unfold vr
          simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ κ * (R ^ 2 * V ^ 2 + V) := by
          exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v0 vV 2) (by positivity)) vV) κ0
  have b := intervalIntegral.norm_integral_le_of_norm_le_const r
  rw [← fl.integral hρ Qs h0 Q0 t0 n0 F, sub_zero, abs_of_nonneg t0, Real.norm_eq_abs] at b
  rw [Je] at a ⊢
  have tri := abs_sub_le (lg (st ρ (M + τ • Q) (h • w)) F) (lg (st ρ M (H 0)) F) (∑ x, F x * mn (st ρ M (H 0)) x + 1 / 2 * vr (st ρ M (H 0)) F)
  linarith

/-- The term that is kept in Proposition 3: the response of the local variances. -/
noncomputable def bs (w : ι → ℝ) (ν νF : Measure (ι → ℝ)) : ℝ := ∑ x, w x * (cv ν x x - cv νF x x)

include ly h4 in
/-- **The expansion of Proposition 3 for one system.**  The added term is local: `(τ/2) ∑ w_x φ_x²`. -/
theorem transport_three (h0 : ∀ x y, x ≠ y → 0 ≤ M x y) {w : ι → ℝ} (w0 : ∀ x, 0 < w x) {τ h V L χ : ℝ} (χp : 0 ≤ χ) (t0 : 0 ≤ τ) (hh : 0 ≤ h) (L0 : 0 < L)
    (B2 : ∀ s ∈ Set.Icc 0 τ, vr (st ρ (M + s • Matrix.diagonal w) (h • w)) w ≤ V) (B3 : ∀ x, L ≤ τ * mn (st ρ M (h • w)) x) {H : ℝ → ι → ℝ} (fl : Flow ρ M (Matrix.diagonal w) τ (h • w) H)
    (Hχ : ∀ s ∈ Set.Icc 0 τ, ∀ x, ∑ z, w z * cv (st ρ (M + s • Matrix.diagonal w) (H s)) x z ≤ χ) {R : ℝ} (R0 : 0 < R) {f : ι → ℝ} (f0 : ∀ x, 0 ≤ f x) (fR : ∀ x, f x ≤ R) :
    IntervalIntegrable (fun s => bs w (st ρ (M + s • Matrix.diagonal w) (H s)) (st ρ (M + s • Matrix.diagonal w) (H s + fun x => w x * f x))) volume 0 τ ∧
    |lg (st ρ (M + τ • Matrix.diagonal w) (h • w)) (fun x => w x * f x)
        - (∑ x, w x * f x * mn (st ρ M (H 0)) x + 1 / 2 * vr (st ρ M (H 0)) (fun x => w x * f x)
          - 1 / 2 * ∫ s in (0:ℝ)..τ, bs w (st ρ (M + s • Matrix.diagonal w) (H s)) (st ρ (M + s • Matrix.diagonal w) (H s + fun x => w x * f x)))|
      ≤ 1 / 2 * τ * (R ^ 2 * χ * V) + 6 * R ^ 3 * V / L := by
  have w0' := fun x => (w0 x).le
  set Q : Matrix ι ι ℝ := Matrix.diagonal w with hQ
  have Q0 : ∀ x y, 0 ≤ Q x y := fun x y => by rw [hQ, Matrix.diagonal_apply]; split_ifs; exacts [w0' x, le_rfl]
  have Qs : ∀ x y, Q x y = Q y x := fun x y => by
    rw [hQ, Matrix.diagonal_apply, Matrix.diagonal_apply]; by_cases e : x = y
    · subst e; rfl
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
  have Qd : ∀ (g : ι → ℝ) x, ∑ y, Q x y * g y = w x * g x := fun g x => by
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [hQ, Matrix.diagonal_apply_ne' _ hy, zero_mul]) (by simp), hQ, Matrix.diagonal_apply_eq]
  have n0 : ∀ x, 0 ≤ (h • w) x := fun x => mul_nonneg hh (w0' x)
  have Je : (fun x => w x * (H 0 x / w x)) = H 0 := by ext x; have := (w0 x).ne'; field_simp
  have hJ : ∀ x, h + L ≤ H 0 x / w x := fun x => by
    rw [le_div_iff₀ (w0 x)]
    refine le_trans ?_ (fl.start hρ h0 Q0 t0 n0 x)
    have a := mul_le_mul_of_nonneg_right (B3 x) (w0' x)
    rw [Qd]; simp only [Pi.smul_apply, smul_eq_mul]; linarith
  set F : ι → ℝ := fun x => w x * f x with hF
  have F0 : ∀ x, 0 ≤ F x := fun x => mul_nonneg (w0' x) (f0 x)
  have FR : ∀ x, F x ≤ w x * R := fun x => mul_le_mul_of_nonneg_left (fR x) (w0' x)
  have B2' := B2 0 ⟨le_rfl, t0⟩
  rw [zero_smul, add_zero] at B2'
  have a := start_bound hρ ly h4 h0 w0 hh L0 R0 hJ B2' f0 fR
  rw [Je] at a
  -- the two parts of the right side
  set P : ℝ → ℝ := fun s => ∑ x, w x * (mn (st ρ (M + s • Q) (H s + F)) x - mn (st ρ (M + s • Q) (H s)) x) ^ 2 with hP
  have sp : ∀ s, rhs Q (st ρ (M + s • Q) (H s)) (st ρ (M + s • Q) (H s + F)) = 1 / 2 * P s - 1 / 2 * bs w (st ρ (M + s • Q) (H s)) (st ρ (M + s • Q) (H s + F)) := fun s => by
    unfold rhs bs
    rw [hP, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Qd fun y => (mn (st ρ (M + s • Q) (H s + F)) x - mn (st ρ (M + s • Q) (H s)) x) * (mn (st ρ (M + s • Q) (H s + F)) y - mn (st ρ (M + s • Q) (H s)) y)
      + cv (st ρ (M + s • Q) (H s + F)) x y - cv (st ρ (M + s • Q) (H s)) x y]
    ring
  have Pc : ContinuousOn P (Set.Icc 0 τ) := by
    obtain ⟨c, c1, c2, c3⟩ := fl.cont' t0
    have c4 : Continuous fun s => H (c s) + F := c3.add continuous_const
    have k : Continuous fun s => ∑ x, w x * (mn (st ρ (M + c s • Q) (H (c s) + F)) x - mn (st ρ (M + c s • Q) (H (c s))) x) ^ 2 :=
      continuous_finsetSum _ fun x _ => continuous_const.mul (((st_cont hρ M Q (tm_coord x) c1 c4).sub (st_cont hρ M Q (tm_coord x) c1 c3)).pow 2)
    exact k.continuousOn.congr fun s hs => by simp only [hP, c2 s hs]
  have Pi : IntervalIntegrable P volume 0 τ := Pc.intervalIntegrable_of_Icc t0
  have Ri := (fl.rhs_cont hρ t0 F).intervalIntegrable_of_Icc (μ := volume) t0
  have Bi : IntervalIntegrable (fun s => bs w (st ρ (M + s • Q) (H s)) (st ρ (M + s • Q) (H s + F))) volume 0 τ := by
    have := Pi.sub (Ri.const_mul 2)
    refine this.congr (fun s _ => ?_)
    simp only [sp]; ring
  have I := fl.integral hρ Qs h0 Q0 t0 n0 F
  simp only [sp] at I
  rw [intervalIntegral.integral_sub (Pi.const_mul _) (Bi.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at I
  -- the first part is small
  have r : ∀ s ∈ Set.uIoc 0 τ, ‖P s‖ ≤ R ^ 2 * χ * V := fun s hs => by
    rw [Set.uIoc_of_le t0] at hs
    have hs' : s ∈ Set.Icc 0 τ := ⟨hs.1.le, hs.2⟩
    have hN := off_nonneg h0 Q0 hs.1.le
    have H0 : ∀ x, 0 ≤ H s x := fun x => (n0 x).trans (fl.ge s hs' x)
    set ν := st ρ (M + s • Q) (H s)
    set ν' := st ρ (M + s • Q) (H s + F)
    have c0 : ∀ x y, 0 ≤ cv ν x y := cv_nonneg hρ hN H0
    have vV : vr ν w ≤ V := (vr_mono hρ h4 hN n0 (fl.ge s hs') w0' fun _ => le_rfl).trans (B2 s hs')
    set χ' : ι → ℝ := fun x => ∑ z, w z * cv ν x z with hχ
    have χ0 : ∀ x, 0 ≤ χ' x := fun x => Finset.sum_nonneg fun z _ => mul_nonneg (w0' z) (c0 x z)
    have χs : ∑ x, w x * χ' x = vr ν w := by
      unfold vr; exact Finset.sum_congr rfl fun x _ => by rw [hχ, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    have d : ∀ x, 0 ≤ mn ν' x - mn ν x ∧ mn ν' x - mn ν x ≤ R * χ' x := fun x => by
      obtain ⟨d1, d2⟩ := resp hρ h4 hN H0 F0 x
      refine ⟨d1, d2.trans ?_⟩
      rw [hχ, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have := mul_le_mul_of_nonneg_right (FR z) (c0 x z)
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (w0' x) (sq_nonneg _))]
    calc P s ≤ ∑ x, R ^ 2 * χ * (w x * χ' x) := Finset.sum_le_sum fun x _ => by
          have h1 := pow_le_pow_left₀ (d x).1 (d x).2 2
          have h2 := mul_le_mul_of_nonneg_left (Hχ s hs' x) (χ0 x)
          have h3 : (R * χ' x) ^ 2 ≤ R ^ 2 * (χ' x * χ) := by rw [mul_pow, sq (χ' x)]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
          have := mul_le_mul_of_nonneg_left (h1.trans h3) (w0' x)
          linarith
      _ = R ^ 2 * χ * vr ν w := by rw [← Finset.mul_sum, χs]
      _ ≤ _ := mul_le_mul_of_nonneg_left vV (by positivity)
  refine ⟨Bi, ?_⟩
  have b := intervalIntegral.norm_integral_le_of_norm_le_const r
  rw [sub_zero, abs_of_nonneg t0, Real.norm_eq_abs] at b
  set A := ∫ s in (0:ℝ)..τ, P s
  set B := ∫ s in (0:ℝ)..τ, bs w (st ρ (M + s • Q) (H s)) (st ρ (M + s • Q) (H s + F))
  have b' := abs_le.1 b
  have a' := abs_le.1 a
  rw [abs_le]
  constructor <;> linarith [a'.1, a'.2, b'.1, b'.2]

end DSTriviality.Src
