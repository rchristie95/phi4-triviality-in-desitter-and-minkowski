module

public import DSTriviality.UrsZero

/-!
# The two-point function in an imaginary source

`Sy y x z` is the truncated two-point function in the source `i y`.  It increases with `y`.  This gives

* `sy_le`: `∑ Sy(x,z) k_z ≤ mt_{y+k}(x) - mt_y(x)`,
* `mt_dz`: the derivative of `-mt(z)` in the mass at `x` is at most `2 λ_x mt(x) Sy(x,z)`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

namespace DSTriviality.Urs

open Src (lin)
open PhiFour

variable {V : Type} [Fintype V] [DecidableEq V] {lam b : V → ℝ} {K : Matrix V V ℝ}

/-- The truncated two-point function in the source `i y`. -/
noncomputable def Sy (lam b : V → ℝ) (K : Matrix V V ℝ) (y : V → ℝ) (x z : V) : ℝ :=
  wI lam b K (fun φ => φ x * φ z * Real.cos (lin y φ)) / wI lam b K (fun φ => Real.cos (lin y φ)) + mt lam b K y x * mt lam b K y z

lemma lin_ad (y k φ : V → ℝ) : lin (y + k) φ = lin y φ + lin k φ := by unfold Src.lin; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by simp [add_mul]

section
variable (hl : ∀ i, 0 < lam i)
include hl

lemma cos_ds (y k : V → ℝ) {p : (V → ℝ) → ℝ} (tp : Tame p) (s : ℝ) : HasDerivAt (fun s : ℝ => wI lam b K fun φ => p φ * Real.cos (lin (y + s • k) φ)) (-wI lam b K fun φ => p φ * lin k φ * Real.sin (lin (y + s • k) φ)) s := by
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t φ => p φ * Real.cos (lin (y + t • k) φ) * weight lam b K φ) (F' := fun t φ => -(p φ * lin k φ * Real.sin (lin (y + t • k) φ)) * weight lam b K φ)
    (bound := fun φ => |p φ * lin k φ| * weight lam b K φ) (Metric.ball_mem_nhds s one_pos) (Eventually.of_forall fun t => (tame_int hl K (tp.mul (tame_cos _))).aestronglyMeasurable) (tame_int hl K (tp.mul (tame_cos _)))
    ((tame_int (b := b) hl K ((Tame.const (-1)).mul ((tp.mul (tame_ln k)).mul (tame_sin (y + s • k))))).aestronglyMeasurable.congr (ae_of_all _ fun φ => by ring)) (ae_of_all _ fun φ t _ => ?_) (tame_int hl K (tp.mul (tame_ln k)).abs) (ae_of_all _ fun φ t _ => ?_)).2
  · refine this.congr_deriv ?_
    unfold wI; rw [← integral_neg]; congr 1; ext φ; ring
  · have w : 0 < weight lam b K φ := Real.exp_pos _
    rw [norm_mul, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos w]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) w.le
  · simp only [lin_ad, lin_smul]
    exact (((((hasDerivAt_id t).mul_const (lin k φ)).const_add (lin y φ)).cos.const_mul (p φ)).mul_const _).congr_deriv (by simp only [id]; ring)

lemma sin_ds (y k : V → ℝ) {p : (V → ℝ) → ℝ} (tp : Tame p) (s : ℝ) : HasDerivAt (fun s : ℝ => wI lam b K fun φ => p φ * Real.sin (lin (y + s • k) φ)) (wI lam b K fun φ => p φ * lin k φ * Real.cos (lin (y + s • k) φ)) s := by
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t φ => p φ * Real.sin (lin (y + t • k) φ) * weight lam b K φ) (F' := fun t φ => (p φ * lin k φ * Real.cos (lin (y + t • k) φ)) * weight lam b K φ)
    (bound := fun φ => |p φ * lin k φ| * weight lam b K φ) (Metric.ball_mem_nhds s one_pos) (Eventually.of_forall fun t => (tame_int hl K (tp.mul (tame_sin _))).aestronglyMeasurable) (tame_int hl K (tp.mul (tame_sin _)))
    ((tame_int (b := b) hl K ((tp.mul (tame_ln k)).mul (tame_cos (y + s • k)))).aestronglyMeasurable) (ae_of_all _ fun φ t _ => ?_) (tame_int hl K (tp.mul (tame_ln k)).abs) (ae_of_all _ fun φ t _ => ?_)).2
  · exact this
  · have w : 0 < weight lam b K φ := Real.exp_pos _
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos w]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) w.le
  · simp only [lin_ad, lin_smul]
    exact (((((hasDerivAt_id t).mul_const (lin k φ)).const_add (lin y φ)).sin.const_mul (p φ)).mul_const _).congr_deriv (by simp only [id]; ring)

/-- `∑ k_z Sy(x,z)` as one average. -/
lemma sy_sum (y k : V → ℝ) (x : V) : ∑ z, Sy lam b K y x z * k z = wI lam b K (fun φ => φ x * lin k φ * Real.cos (lin y φ)) / wI lam b K (fun φ => Real.cos (lin y φ))
    + mt lam b K y x * (wI lam b K (fun φ => lin k φ * Real.sin (lin y φ)) / wI lam b K fun φ => Real.cos (lin y φ)) := by
  have e1 : wI lam b K (fun φ => φ x * lin k φ * Real.cos (lin y φ)) = ∑ z, k z * wI lam b K fun φ => φ x * φ z * Real.cos (lin y φ) := by
    unfold wI; simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun z _ => (tame_int hl K (((Tame.coord x).mul (.coord z)).mul (tame_cos y))).const_mul _]
    congr 1; ext φ
    have : ∀ q w : ℝ, φ x * lin k φ * q * w = ∑ z, k z * (φ x * φ z * q * w) := fun q w => by unfold Src.lin; rw [mul_sum, sum_mul, sum_mul]; exact sum_congr rfl fun _ _ => by ring
    exact this _ _
  have e2 : wI lam b K (fun φ => lin k φ * Real.sin (lin y φ)) = ∑ z, k z * wI lam b K fun φ => φ z * Real.sin (lin y φ) := by
    unfold wI; simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun z _ => (tame_int hl K ((Tame.coord z).mul (tame_sin y))).const_mul _]
    congr 1; ext φ
    have : ∀ q w : ℝ, lin k φ * q * w = ∑ z, k z * (φ z * q * w) := fun q w => by unfold Src.lin; rw [sum_mul, sum_mul]; exact sum_congr rfl fun _ _ => by ring
    exact this _ _
  rw [e1, e2, sum_div, sum_div, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by unfold Sy mt; ring

/-- The derivative of the mean in the source. -/
lemma mt_ds (y k : V → ℝ) (x : V) (s : ℝ) (c0 : wI lam b K (fun φ => Real.cos (lin (y + s • k) φ)) ≠ 0) : HasDerivAt (fun s : ℝ => mt lam b K (y + s • k) x) (∑ z, Sy lam b K (y + s • k) x z * k z) s := by
  have a := sin_ds (b := b) (K := K) hl y k (Tame.coord x) s
  have c := cos_ds (b := b) (K := K) hl y k (Tame.const 1) s
  simp only [one_mul] at c
  rw [sy_sum hl]
  refine (a.div c c0).congr_deriv ?_
  unfold mt; field_simp; ring
end

variable (hl : ∀ i, 0 < lam i) (hK : EntryNonneg K) (sK : K.IsSymm) {y : V → ℝ} (y0 : ∀ x, 0 ≤ y x)
include hl hK sK y0

lemma sng (x z : V) : 0 ≤ (Pi.single x 1 : V → ℝ) z := by by_cases e : z = x <;> [(subst e; simp); simp [e]]

/-- Monotone in the source. -/
lemma sy_mono {y1 : V → ℝ} (y10 : ∀ x, 0 ≤ y1 x) (h : ∀ x, y1 x ≤ y x) (P : Pos (avg lam b K) y) (P1 : Pos (avg lam b K) y1) (x z : V) : Sy lam b K y1 x z ≤ Sy lam b K y x z := by
  have p1 : 0 < avg lam b K fun φ => Real.cos (lin y1 φ) := by have := P1 1 zero_le_one le_rfl; simpa only [one_mul] using this
  have nn := sng hl hK sK y0
  have := (cmp_t (h := y) hl hK sK y0 (t := 0) le_rfl (fun x => (abs_of_nonneg (y0 x)).le) P).chi y1 y10 h p1 (Pi.single x 1) (Pi.single z 1) (nn x) (nn z)
  simp only [lin_one, rat hl] at this
  exact this

lemma sy_nn (P : Pos (avg lam b K) y) (x z : V) : 0 ≤ Sy lam b K y x z := by
  have h := sy_mono hl hK sK y0 (y1 := 0) (fun _ => le_rfl) y0 P (fun t _ _ => by
    have : (fun φ : V → ℝ => Real.cos (t * lin 0 φ)) = fun _ => 1 := funext fun φ => by simp [Src.lin]
    rw [this, avg_eq, div_self (wI_one_pos hl b K).ne']; exact one_pos) x z
  refine le_trans ?_ h
  have e : Sy lam b K 0 x z = PhiFour.S2 lam b K x z := by
    unfold Sy mt PhiFour.S2; rw [avg_eq]
    have l : ∀ φ : V → ℝ, lin 0 φ = 0 := fun φ => by simp [Src.lin]
    simp only [l, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
    simp [wI]
  rw [e]; exact S2_nonneg hl hK x z

/-- **The two-point function in the source, smeared.** -/
theorem sy_le {k : V → ℝ} (k0 : ∀ x, 0 ≤ k x) (P : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Pos (avg lam b K) (y + s • k)) (x : V) : ∑ z, Sy lam b K y x z * k z ≤ mt lam b K (y + k) x - mt lam b K y x := by
  have ys : ∀ s : ℝ, 0 ≤ s → ∀ x, 0 ≤ (y + s • k) x := fun s s0 x => add_nonneg (y0 x) (mul_nonneg s0 (k0 x))
  have d : ∀ s, 0 ≤ s → s ≤ 1 → HasDerivAt (fun s : ℝ => mt lam b K (y + s • k) x - s * ∑ z, Sy lam b K y x z * k z) (∑ z, Sy lam b K (y + s • k) x z * k z - ∑ z, Sy lam b K y x z * k z) s := fun s s0 s1 =>
    ((mt_ds hl y k x s (cos_pos hl hK sK (ys s s0) (P s s0 s1)).ne').sub ((hasDerivAt_id s).mul_const _)).congr_deriv (by simp)
  have P0 : Pos (avg lam b K) y := by simpa using P 0 le_rfl zero_le_one
  have mono : MonotoneOn (fun s : ℝ => mt lam b K (y + s • k) x - s * ∑ z, Sy lam b K y x z * k z) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun s hs => (d s hs.1 hs.2).continuousAt.continuousWithinAt) (fun s hs => ?_) fun s hs => ?_ <;> rw [interior_Icc] at hs
    · exact (d s hs.1.le hs.2.le).differentiableAt.differentiableWithinAt
    · rw [(d s hs.1.le hs.2.le).deriv]
      refine sub_nonneg.2 (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (k0 z))
      exact sy_mono hl hK sK (ys s hs.1.le) y0 (fun x => le_add_of_nonneg_right (mul_nonneg hs.1.le (k0 x))) (P s hs.1.le hs.2.le) P0 x z
  have := mono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [zero_smul, add_zero, zero_mul, sub_zero, one_smul, one_mul] at this
  linarith

/-- The derivative of the mean in the mass at another site. -/
lemma mt_dz (P : Pos (avg lam b K) y) (yp : ∀ x, 0 < y x) (x z : V) : ∃ d, HasDerivAt (fun s : ℝ => mt lam (shb lam b (s • Pi.single x 1)) K y z) (-d) 0 ∧ d ≤ 2 * lam x * mt lam b K y x * Sy lam b K y x z := by
  have z0 : shb lam b ((0 : ℝ) • Pi.single x 1) = b := by ext i; simp [shb]
  have c0 := cos_pos hl hK sK y0 P
  have d1 := (wI_d (K := K) hl b x ((Tame.coord z).mul (tame_sin y))).div (wI_d (K := K) hl b x (tame_cos y)) (by rw [z0]; exact c0.ne')
  refine ⟨lam x * (wI lam b K (fun φ => φ x ^ 2 * (φ z * Real.sin (lin y φ))) / wI lam b K (fun φ => Real.cos (lin y φ)) - mt lam b K y z * Tq lam b K (fun φ => Real.cos (lin y φ)) x), d1.congr_deriv ?_, ?_⟩
  · rw [z0]; unfold mt Tq; field_simp; ring
  -- the derivative of `Sy(x,x)` in the source at `z`
  have e : ∀ s : ℝ, Sy lam b K (y + s • Pi.single z 1) x x = wI lam b K (fun φ => φ x ^ 2 * Real.cos (lin (y + s • Pi.single z 1) φ)) / wI lam b K (fun φ => 1 * Real.cos (lin (y + s • Pi.single z 1) φ)) + mt lam b K (y + s • Pi.single z 1) x ^ 2 := fun s => by
    unfold Sy; simp only [sq, one_mul]
  have y00 : y + (0 : ℝ) • (Pi.single z 1 : V → ℝ) = y := by simp
  have D : HasDerivAt (fun s : ℝ => Sy lam b K (y + s • Pi.single z 1) x x)
      (-(wI lam b K (fun φ => φ x ^ 2 * (φ z * Real.sin (lin y φ))) / wI lam b K (fun φ => Real.cos (lin y φ))) + mt lam b K y z * Tq lam b K (fun φ => Real.cos (lin y φ)) x + 2 * mt lam b K y x * Sy lam b K y x z) 0 := by
    simp only [e]
    have a := cos_ds (b := b) (K := K) hl y (Pi.single z 1) (show Tame fun φ : V → ℝ => φ x ^ 2 by simpa only [sq] using (Tame.coord x).mul (.coord x)) 0
    have c := cos_ds (b := b) (K := K) hl y (Pi.single z 1) (Tame.const 1) 0
    have m := mt_ds (b := b) (K := K) hl y (Pi.single z 1) x 0 (by rw [y00]; exact c0.ne')
    refine ((a.div c (by simp only [y00, one_mul]; exact c0.ne')).add (m.pow 2)).congr_deriv ?_
    have s1 : ∑ w, Sy lam b K y x w * (Pi.single z 1 : V → ℝ) w = Sy lam b K y x z := by simp [Pi.single_apply]
    simp only [y00, s1, lin_one, one_mul]
    unfold mt Tq
    simp only [mul_assoc, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have c1 := c0.ne'
    generalize wI lam b K (fun φ => Real.cos (lin y φ)) = C at c1 ⊢
    generalize wI lam b K (fun φ => φ x * Real.sin (lin y φ)) = C2
    field_simp; ring
  have nn : 0 ≤ -(wI lam b K (fun φ => φ x ^ 2 * (φ z * Real.sin (lin y φ))) / wI lam b K (fun φ => Real.cos (lin y φ))) + mt lam b K y z * Tq lam b K (fun φ => Real.cos (lin y φ)) x + 2 * mt lam b K y x * Sy lam b K y x z := by
    -- from the left
    have := (hasDerivAt_iff_tendsto_slope.1 D).mono_left (nhdsWithin_mono (0 : ℝ) (s := Set.Iio 0) fun s hs => ne_of_lt (Set.mem_Iio.1 hs))
    refine ge_of_tendsto this ?_
    have c : ContinuousAt (fun s : ℝ => wI lam b K fun φ => 1 * Real.cos (lin (y + s • Pi.single z 1) φ)) 0 := (cos_ds (b := b) (K := K) hl y (Pi.single z 1) (Tame.const 1) 0).continuousAt
    have cp : ∀ᶠ s in 𝓝[<] (0 : ℝ), 0 < wI lam b K fun φ => 1 * Real.cos (lin (y + s • Pi.single z 1) φ) :=
      (c.eventually (lt_mem_nhds (by simp only [y00, one_mul]; exact c0))).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, cp, Ioo_mem_nhdsLT (neg_lt_zero.2 (yp z))] with s hs cs hs2
    have hs : s < 0 := hs
    have y1 : ∀ w, 0 ≤ (y + s • (Pi.single z 1 : V → ℝ)) w := fun w => by
      by_cases h : w = z
      · subst h; simp; linarith [hs2.1]
      · simpa [h] using y0 w
    have y2 : ∀ w, (y + s • (Pi.single z 1 : V → ℝ)) w ≤ y w := fun w => add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hs.le (sng hl hK sK y0 z w))
    have m := (cmp_t (h := y) hl hK sK y0 (t := 0) le_rfl (fun x => (abs_of_nonneg (y0 x)).le) P).chi _ y1 y2 (by
      rw [avg_eq]; simp only [one_mul] at cs; exact div_pos cs (wI_one_pos hl b K)) (Pi.single x 1) (Pi.single x 1) (sng hl hK sK y0 x) (sng hl hK sK y0 x)
    simp only [lin_one, rat hl] at m
    have m' : Sy lam b K (y + s • Pi.single z 1) x x ≤ Sy lam b K y x x := m
    rw [slope_def_field, y00]
    exact div_nonneg_of_nonpos (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_left nn (hl x).le
  rw [mul_zero] at this
  linarith

end DSTriviality.Urs
