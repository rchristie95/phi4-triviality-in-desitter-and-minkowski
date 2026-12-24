module

public import DSTriviality.Cjn
public import DSTriviality.GhsMono
public import DSTriviality.IsingNewman
public import DSTriviality.WalkPerturb

/-!
# Means in a source, and the random walk inequalities

`avH lam b K h` is the expectation of a finite `φ⁴` model with the source `h`.  A source is a coupling to one more spin with the values `±1`, and such a spin is the limit of a `φ⁴` spin in a deep double well.
So the inequalities `walk_SL` and `walk_D` for two-point functions become inequalities for means.
-/

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Src (lin lin_meas lin_cont)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ} {K : Matrix ι ι ℝ} {h : ι → ℝ}

/-- `∫ p e^{s (h, φ)} w`. -/
noncomputable def Zs (lam b : ι → ℝ) (K : Matrix ι ι ℝ) (h : ι → ℝ) (p : (ι → ℝ) → ℝ) (s : ℝ) : ℝ := ∫ φ, p φ * exp (s * lin h φ) * weight lam b K φ

/-- Expectation in the source `h`. -/
noncomputable def avH (lam b : ι → ℝ) (K : Matrix ι ι ℝ) (h : ι → ℝ) (p : (ι → ℝ) → ℝ) : ℝ := Zs lam b K h p 1 / Zs lam b K h (fun _ => 1) 1

lemma lin_sq (h φ : ι → ℝ) : lin h φ ^ 2 ≤ (∑ i, h i ^ 2) * nsq φ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma tame_expl (h : ι → ℝ) (k : ℝ) : Tame fun φ => exp (k * |lin h φ|) := by
  refine ⟨by fun_prop, exp (k ^ 2 / 2), (∑ i, h i ^ 2) / 2, (exp_pos _).le, fun φ => ?_⟩
  rw [abs_of_pos (exp_pos _), ← exp_add]
  refine exp_le_exp.2 ?_
  have := lin_sq h φ
  have e := sq_abs (lin h φ)
  nlinarith [sq_nonneg (k - |lin h φ|)]

lemma tame_ln (h : ι → ℝ) : Tame (lin h) := by
  refine ⟨lin_meas h, 1, (∑ i, h i ^ 2) / 2, zero_le_one, fun φ => ?_⟩
  have a := add_one_le_exp ((lin h φ) ^ 2 / 2)
  have : exp (lin h φ ^ 2 / 2) ≤ exp ((∑ i, h i ^ 2) / 2 * nsq φ) := exp_le_exp.2 (by have := lin_sq h φ; linarith)
  have e := sq_abs (lin h φ)
  nlinarith [sq_nonneg (1 - |lin h φ|)]

lemma tame_exps (h : ι → ℝ) (s : ℝ) : Tame fun φ => exp (s * lin h φ) := by
  obtain ⟨m, C, c, C0, hC⟩ := tame_expl h |s|
  refine ⟨by fun_prop, C, c, C0, fun φ => le_trans ?_ (hC φ)⟩
  rw [abs_of_pos (exp_pos _), abs_of_pos (exp_pos _), ← abs_mul]
  exact exp_le_exp.2 (le_abs_self _)

section
variable (hl : ∀ i, 0 < lam i)
include hl

lemma Zs_int {p : (ι → ℝ) → ℝ} (hp : Tame p) (s : ℝ) : Integrable fun φ => p φ * exp (s * lin h φ) * weight lam b K φ := tame_int hl K (hp.mul (tame_exps h s))

lemma Zs_deriv {p : (ι → ℝ) → ℝ} (hp : Tame p) (s : ℝ) : HasDerivAt (Zs lam b K h p) (Zs lam b K h (fun φ => p φ * lin h φ) s) s := by
  have T : Tame (fun φ => |p φ| * |lin h φ| * exp ((|s| + 1) * |lin h φ|)) := (hp.abs.mul (tame_ln h).abs).mul (tame_expl h _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t φ => p φ * exp (t * lin h φ) * weight lam b K φ)
    (F' := fun t φ => p φ * lin h φ * exp (t * lin h φ) * weight lam b K φ) (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun t => (Zs_int hl hp t).aestronglyMeasurable) (Zs_int hl hp s) (Zs_int hl (hp.mul (tame_ln h)) s).aestronglyMeasurable
    (ae_of_all _ fun φ t ht => ?_) (tame_int (b := b) hl K T) (ae_of_all _ fun φ t _ => ?_)).2
  · have ht' : |t| ≤ |s| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have := abs_sub_abs_le_abs_sub t s
      linarith
    have h1 : t * lin h φ ≤ (|s| + 1) * |lin h φ| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    have w0 : 0 < weight lam b K φ := exp_pos _
    rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), abs_of_pos w0]
    gcongr
  · have : HasDerivAt (fun t => exp (t * lin h φ)) (exp (t * lin h φ) * lin h φ) t := by
      simpa using ((hasDerivAt_id t).mul_const (lin h φ)).exp
    exact ((this.const_mul (p φ)).mul_const _).congr_deriv (by ring)

lemma Zs_cont {p : (ι → ℝ) → ℝ} (hp : Tame p) : Continuous (Zs lam b K h p) := continuous_iff_continuousAt.2 fun s => (Zs_deriv hl hp s).continuousAt

lemma Zs_pos (s : ℝ) : 0 < Zs lam b K h (fun _ => 1) s := by
  have i := Zs_int (b := b) (K := K) (h := h) hl (Tame.const 1) s
  have e : ∀ φ : ι → ℝ, 1 * exp (s * lin h φ) * weight lam b K φ = exp (s * lin h φ + (-site lam b φ + pair K φ)) := fun φ => by rw [one_mul, weight, ← exp_add]
  unfold Zs
  simp only [e] at i ⊢
  exact integral_exp_pos i

lemma Zs_bd {p : (ι → ℝ) → ℝ} (hp : Tame p) : ∃ C, 0 ≤ C ∧ ∀ s, |Zs lam b K h p s| ≤ C * exp (1 / 2 * s ^ 2) := by
  have T : Tame fun φ => |p φ| * exp (1 / 2 * lin h φ ^ 2) := by
    refine hp.abs.mul ⟨by fun_prop, 1, (∑ i, h i ^ 2) / 2, zero_le_one, fun φ => ?_⟩
    rw [abs_of_pos (exp_pos _), one_mul]
    exact exp_le_exp.2 (by have := lin_sq h φ; linarith)
  have i := tame_int (b := b) hl K T
  refine ⟨∫ φ, |p φ| * exp (1 / 2 * lin h φ ^ 2) * weight lam b K φ, integral_nonneg fun φ => mul_nonneg (mul_nonneg (abs_nonneg _) (exp_pos _).le) (exp_pos _).le, fun s => ?_⟩
  rw [← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (i.mul_const _) (ae_of_all _ fun φ => ?_)
  have w0 : 0 < weight lam b K φ := exp_pos _
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), abs_of_pos w0]
  have : exp (s * lin h φ) ≤ exp (1 / 2 * lin h φ ^ 2) * exp (1 / 2 * s ^ 2) := by
    rw [← exp_add]; exact exp_le_exp.2 (by nlinarith [sq_nonneg (s - lin h φ)])
  calc _ ≤ |p φ| * (exp (1 / 2 * lin h φ ^ 2) * exp (1 / 2 * s ^ 2)) * weight lam b K φ := by gcongr
    _ = _ := by ring
end

/-! ### One more site -/

/-- The parameters with one more site in a double well of depth `B`. -/
def lE (lam : ι → ℝ) (B : ℝ) : ι ⊕ Unit → ℝ := Sum.elim lam fun _ => 4 * B
def bW (b : ι → ℝ) (B : ℝ) : ι ⊕ Unit → ℝ := Sum.elim b fun _ => -4 * B
/-- The couplings with one more site, coupled by `h`. -/
def KE (K : Matrix ι ι ℝ) (h : ι → ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := Matrix.fromBlocks K (Matrix.of fun x _ => h x) (Matrix.of fun _ y => h y) 0

lemma pair_KE (φ : ι → ℝ) (ψ : Unit → ℝ) : pair (KE K h) (Sum.elim φ ψ) = pair K φ + ψ () * lin h φ := by
  unfold pair KE lin
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply,
    Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Matrix.zero_apply, Finset.sum_add_distrib]
  have a : ∑ x, h x * φ x * ψ () = ψ () * ∑ x, h x * φ x := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have c : ∑ x, h x * ψ () * φ x = ψ () * ∑ x, h x * φ x := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [a, c]; ring

lemma weight_KE (B : ℝ) (φ : ι → ℝ) (ψ : Unit → ℝ) : weight (lE lam B) (bW b B) (KE K h) (Sum.elim φ ψ) = exp (ψ () * lin h φ) * weight lam b K φ * weight (fun _ : Unit => 4 * B) (fun _ => -4 * B) 0 ψ := by
  unfold weight
  rw [pair_KE, ← exp_add, ← exp_add]
  congr 1
  have : pair (0 : Matrix Unit Unit ℝ) ψ = 0 := by unfold pair; simp
  rw [this]
  unfold site lE bW
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]; ring

variable (hl : ∀ i, 0 < lam i)
include hl

lemma lE_pos {B : ℝ} (hB : 0 < B) : ∀ i, 0 < lE lam B i := by rintro (i | i) <;> simp [lE, hl, hB]

lemma int_KE {B : ℝ} (hB : 0 < B) {p : (ι → ℝ) → ℝ} (k : ℕ) (hp : Tame fun χ : ι ⊕ Unit → ℝ => p (fun x => χ (.inl x)) * χ (.inr ()) ^ k) :
    ∫ χ : ι ⊕ Unit → ℝ, p (fun x => χ (.inl x)) * χ (.inr ()) ^ k * weight (lE lam B) (bW b B) (KE K h) χ
      = ∫ ψ : Unit → ℝ, ψ () ^ k * Zs lam b K h p (ψ ()) * weight (fun _ : Unit => 4 * B) (fun _ => -4 * B) 0 ψ := by
  have i := tame_int (b := bW b B) (lE_pos hl hB) (KE K h) hp
  have M := volume_measurePreserving_sumPiEquivProdPi_symm fun _ : ι ⊕ Unit => ℝ
  rw [← M.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  have i' := (M.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 i
  have e : ∀ q : (ι → ℝ) × (Unit → ℝ), (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ Unit => ℝ).symm q = Sum.elim q.1 q.2 := fun q => by
    ext (x | x) <;> rfl
  simp only [Function.comp_def, e, Sum.elim_inl, Sum.elim_inr] at i' ⊢
  rw [Measure.volume_eq_prod] at i' ⊢
  rw [integral_prod_symm _ i']
  refine integral_congr_ae (ae_of_all _ fun ψ => ?_)
  unfold Zs
  simp only [weight_KE]
  rw [← integral_const_mul, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun φ => by ring)

/-- **The limit of deep wells.** -/
lemma lim_KE {p : (ι → ℝ) → ℝ} (tp : Tame p) (k : ℕ) (hp : Tame fun χ : ι ⊕ Unit → ℝ => p (fun x => χ (.inl x)) * χ (.inr ()) ^ k) :
    Tendsto (fun B => avg (lE lam B) (bW b B) (KE K h) fun χ => p (fun x => χ (.inl x)) * χ (.inr ()) ^ k) atTop
      (𝓝 ((Zs lam b K h p 1 + (-1) ^ k * Zs lam b K h p (-1)) / (Zs lam b K h (fun _ => 1) 1 + Zs lam b K h (fun _ => 1) (-1)))) := by
  have lim : ∀ {q : (ι → ℝ) → ℝ} (_ : Tame q) (k : ℕ), Tendsto (fun B : ℝ => avg (fun _ : Unit => 4 * B) (fun _ => -4 * B) 0 fun ψ => ψ () ^ k * Zs lam b K h q (ψ ())) atTop
      (𝓝 ((Zs lam b K h q 1 + (-1) ^ k * Zs lam b K h q (-1)) / 2)) := fun {q} hq k => by
    have c := Zs_cont (b := b) (K := K) (h := h) hl hq
    obtain ⟨C, C0, hC⟩ := Zs_bd (b := b) (K := K) (h := h) hl hq
    have t2 : Tame fun ψ : Unit → ℝ => Zs lam b K h q (ψ ()) := ⟨c.measurable.comp (measurable_pi_apply _), C, 1 / 2, C0, fun ψ => by simpa [nsq] using hC (ψ ())⟩
    have t1 : Tame fun ψ : Unit → ℝ => ψ () ^ k := by
      induction k with
      | zero => simpa using Tame.const 1
      | succ n ih => simpa only [pow_succ] using ih.mul (.coord ())
    refine (LeeYang.avg_lim (0 : Matrix Unit Unit ℝ) (((continuous_apply ()).pow k).mul (c.comp (continuous_apply ()))) (t1.mul t2)).trans (le_of_eq ?_)
    congr 1
    change Spin.ev (Spin.ising 1) (0 : Matrix Unit Unit ℝ) (fun ψ : Unit → ℝ => ψ () ^ k * Zs lam b K h q (ψ ())) = _
    rw [LeeYang.ev_sum (0 : Matrix Unit Unit ℝ) (f := fun ψ : Unit → ℝ => ψ () ^ k * Zs lam b K h q (ψ ())) (((continuous_apply ()).pow k).mul (c.comp (continuous_apply ()))).measurable]
    have p0 : ∀ ψ : Unit → ℝ, pair (0 : Matrix Unit Unit ℝ) ψ = 0 := fun ψ => by unfold pair; simp
    simp only [p0, exp_zero, mul_one]
    have s : ∀ F : ZMod 2 → ℝ, ∑ s : Unit → ZMod 2, F (s ()) = F 0 + F 1 := fun F => by
      rw [Fintype.sum_equiv (Equiv.funUnique Unit (ZMod 2)) (fun s => F (s ())) F fun s => rfl]
      exact Fin.sum_univ_two F
    rw [s fun z => Current.sg z ^ k * Zs lam b K h q (Current.sg z), s fun _ => 1]
    have a0 : Current.sg 0 = 1 := by unfold Current.sg; simp
    have a1 : Current.sg 1 = -1 := by unfold Current.sg; simp
    rw [a0, a1]; norm_num
  have z1 := Zs_pos (b := b) (K := K) (h := h) hl 1
  have z2 := Zs_pos (b := b) (K := K) (h := h) hl (-1)
  have L := (lim tp k).div (lim (Tame.const 1) 0) (by simp only [pow_zero, one_mul]; positivity)
  simp only [pow_zero, one_mul] at L
  rw [div_div_div_cancel_right₀ two_ne_zero] at L
  refine L.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with B hB
  have h0 : Tame fun χ : ι ⊕ Unit → ℝ => (fun _ : ι → ℝ => (1 : ℝ)) (fun x => χ (.inl x)) * χ (.inr ()) ^ 0 := by simpa using Tame.const 1
  have a := int_KE (b := b) (K := K) (h := h) hl hB k hp
  have c := int_KE (b := b) (K := K) (h := h) (p := fun _ => 1) hl hB 0 h0
  simp only [pow_zero, mul_one, one_mul] at c
  have w := (part_pos (b := fun _ : Unit => -4 * B) (lam := fun _ => 4 * B) (fun _ => by positivity) 0).ne'
  simp only [Pi.div_apply]
  unfold avg
  rw [a, c, div_div_div_cancel_right₀ w]

lemma Zs_neg (p : (ι → ℝ) → ℝ) (s : ℝ) : Zs lam b K h p (-s) = Zs lam b K h (fun φ => p (-φ)) s := by
  unfold Zs
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  have l : lin h (-φ) = -lin h φ := by unfold lin; simp
  have w : weight lam b K (-φ) = weight lam b K φ := by
    unfold weight site pair
    simp only [Pi.neg_apply, neg_mul, mul_neg, neg_neg, (by decide : Even 4).neg_pow, (by decide : Even 2).neg_pow]
  simp only [l, w, neg_mul_neg]

/-- The three two-point functions with one more site. -/
lemma lim_two (x y : ι) : Tendsto (fun B => S2 (lE lam B) (bW b B) (KE K h) (.inl x) (.inl y)) atTop (𝓝 (avH lam b K h fun φ => φ x * φ y)) := by
  have z1 := Zs_pos (b := b) (K := K) (h := h) hl 1
  have L := lim_KE (b := b) (K := K) (h := h) hl ((Tame.coord x).mul (.coord y)) 0 (by simpa using (Tame.coord (Sum.inl x)).mul (.coord (.inl y)))
  rw [Zs_neg hl, Zs_neg hl] at L
  simp only [pow_zero, mul_one, one_mul, Pi.neg_apply, neg_mul_neg] at L
  refine L.trans (le_of_eq ?_)
  congr 1; unfold avH; rw [← two_mul, ← two_mul, mul_div_mul_left _ _ two_ne_zero]

lemma lim_one (x : ι) : Tendsto (fun B => S2 (lE lam B) (bW b B) (KE K h) (.inl x) (.inr ())) atTop (𝓝 (avH lam b K h fun φ => φ x)) := by
  have z1 := Zs_pos (b := b) (K := K) (h := h) hl 1
  have L := lim_KE (b := b) (K := K) (h := h) hl (Tame.coord x) 1 (by simpa using (Tame.coord (Sum.inl x)).mul (.coord (.inr ())))
  rw [Zs_neg hl, Zs_neg hl] at L
  simp only [pow_one, Pi.neg_apply] at L
  refine L.trans (le_of_eq ?_)
  have e : Zs lam b K h (fun φ => -φ x) 1 = -Zs lam b K h (fun φ => φ x) 1 := by
    unfold Zs; rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun φ => by ring)
  congr 1; unfold avH; rw [e, neg_one_mul, neg_neg, ← two_mul, ← two_mul, mul_div_mul_left _ _ two_ne_zero]

lemma lim_none : Tendsto (fun B => S2 (lE lam B) (bW b B) (KE K h) (.inr ()) (.inr ())) atTop (𝓝 1) := by
  have z1 := Zs_pos (b := b) (K := K) (h := h) hl 1
  have L := lim_KE (b := b) (K := K) (h := h) hl (Tame.const 1) 2 (by simpa [sq] using (Tame.coord (Sum.inr ())).mul (.coord (.inr ())))
  rw [Zs_neg hl] at L
  simp only [one_mul, neg_one_sq] at L
  rw [← two_mul, div_self (by positivity)] at L
  simp only [sq] at L
  exact L

lemma avH_zero (p : (ι → ℝ) → ℝ) : avH lam b K 0 p = avg lam b K p := by
  unfold avH avg Zs
  have : ∀ φ : ι → ℝ, lin 0 φ = 0 := fun φ => by unfold lin; simp
  simp only [this, mul_zero, exp_zero, mul_one, one_mul]

/-- The limits of the two-point functions with one more site. -/
noncomputable def GE (lam b : ι → ℝ) (K : Matrix ι ι ℝ) (h : ι → ℝ) : ι ⊕ Unit → ι ⊕ Unit → ℝ
  | .inl x, .inl y => avH lam b K h fun φ => φ x * φ y
  | .inl x, .inr _ => avH lam b K h fun φ => φ x
  | .inr _, .inl x => avH lam b K h fun φ => φ x
  | .inr _, .inr _ => 1

lemma lim_GE (i j : ι ⊕ Unit) : Tendsto (fun B => S2 (lE lam B) (bW b B) (KE K h) i j) atTop (𝓝 (GE lam b K h i j)) := by
  rcases i with x | ⟨⟩ <;> rcases j with y | ⟨⟩
  · exact lim_two hl x y
  · exact lim_one hl x
  · simp only [S2_symm (x := Sum.inr ())]; exact lim_one hl y
  · exact lim_none hl

/-- Without a source the additional spin is independent. -/
lemma dec_KE {B : ℝ} (hB : 0 < B) (x : ι) : S2 (lE lam B) (bW b B) (KE K 0) (.inl x) (.inr ()) = 0 := by
  have a := int_KE (b := b) (K := K) (h := 0) (p := fun φ => φ x) hl hB 1 (by simpa using (Tame.coord (Sum.inl x)).mul (.coord (.inr ())))
  have z : ∀ s, Zs lam b K 0 (fun φ => φ x) s = 0 := fun s => by
    have o := avg_odd lam b K (p := fun φ => φ x) fun φ => rfl
    unfold avg at o
    rw [div_eq_zero_iff, or_iff_left (part_pos hl K).ne'] at o
    unfold Zs
    have : ∀ φ : ι → ℝ, lin 0 φ = 0 := fun φ => by unfold lin; simp
    simpa only [this, mul_zero, exp_zero, mul_one] using o
  simp only [z, mul_zero, zero_mul, integral_zero, pow_one] at a
  unfold S2 avg
  rw [a, zero_div]

variable {J v : Matrix ι ι ℝ} (hJ : EntryNonneg J) (hs : J.IsSymm) (hv : EntryNonneg v) (hvs : v.IsSymm) (h0 : ∀ x, 0 ≤ h x)

omit hl in
lemma KE_nn {K : Matrix ι ι ℝ} (hK : EntryNonneg K) {h : ι → ℝ} (h0 : ∀ x, 0 ≤ h x) : EntryNonneg (KE K h) := by
  rintro (x | x) (y | y)
  · exact hK x y
  · exact h0 x
  · exact h0 y
  · exact le_rfl
omit hl in
lemma KE_symm {K : Matrix ι ι ℝ} (hK : K.IsSymm) (h : ι → ℝ) : (KE K h).IsSymm := by
  ext i j
  rcases i with x | x <;> rcases j with y | y <;> simp [KE, Matrix.transpose_apply]
  exact hK.apply _ _
omit hl in
lemma KE_add (J v : Matrix ι ι ℝ) (h : ι → ℝ) : KE J 0 + KE v h = KE (J + v) h := by
  ext i j
  rcases i with x | x <;> rcases j with y | y <;> simp [KE]

/-- The mean of `φ_x` in the source `h`. -/
noncomputable def mH (lam b : ι → ℝ) (K : Matrix ι ι ℝ) (h : ι → ℝ) (x : ι) : ℝ := avH lam b K h fun φ => φ x

/-- `h + v m`. -/
noncomputable def sH (lam b : ι → ℝ) (J v : Matrix ι ι ℝ) (h : ι → ℝ) (z : ι) : ℝ := h z + ∑ z', v z z' * mH lam b (J + v) h z'

/-- `(G₀ v ⟨φ φ⟩)(w,w) + (G₀ h)(w) m_w`. -/
noncomputable def kH (lam b : ι → ℝ) (J v : Matrix ι ι ℝ) (h : ι → ℝ) (w : ι) : ℝ :=
  ∑ z, S2 lam b J w z * (∑ z', v z z' * avH lam b (J + v) h (fun φ => φ z' * φ w) + h z * mH lam b (J + v) h w)

include hJ hs hv hvs h0

/-- **The mean is at most `G₀(h + v m)`.** -/
theorem src_SL (x : ι) : mH lam b (J + v) h x ≤ ∑ z, S2 lam b J x z * sH lam b J v h z := by
  have T := fun i j => lim_GE (b := b) (K := J + v) (h := h) hl i j
  have T0 := fun i j => lim_GE (b := b) (K := J) (h := 0) hl i j
  have L := le_of_tendsto_of_tendsto (T (.inl x) (.inr ())) ((T0 (.inl x) (.inr ())).add (tendsto_finsetSum Finset.univ fun z _ => tendsto_finsetSum Finset.univ fun z' _ => ((T0 (.inl x) z).mul (tendsto_const_nhds (x := KE v h z z'))).mul (T z' (.inr ())))) ?_
  · refine L.trans (le_of_eq ?_)
    have o : avg lam b J (fun φ => φ x) = 0 := avg_odd lam b J fun φ => rfl
    simp only [Fintype.sum_sum_type, GE, avH_zero hl, o, zero_mul, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, KE, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, mul_one, add_zero, zero_add, Finset.sum_const_zero]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold sH mH S2
    rw [mul_add, Finset.mul_sum, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  · filter_upwards [eventually_gt_atTop 0] with B hB
    have := walk_SL (lE_pos hl hB) (KE_nn hJ (h := 0) fun _ => le_rfl) (KE_symm hs 0) (KE_nn hv h0) (KE_symm hvs h) (bW b B) (.inl x) (.inr ())
    rwa [KE_add] at this

/-- **The error is of the order of the coupling.** -/
theorem src_D (x : ι) : ∑ z, S2 lam b J x z * sH lam b J v h z - mH lam b (J + v) h x
    ≤ ∑ w, S2 lam b J x w * (lam w * kH lam b J v h w) * (∑ z, S2 lam b J w z * sH lam b J v h z + 2 * mH lam b (J + v) h w) := by
  have T := fun i j => lim_GE (b := b) (K := J + v) (h := h) hl i j
  have T0 := fun i j => lim_GE (b := b) (K := J) (h := 0) hl i j
  have o : ∀ x, avg lam b J (fun φ => φ x) = 0 := fun x => avg_odd lam b J fun φ => rfl
  have TS := fun w : ι => tendsto_finsetSum Finset.univ fun z _ => tendsto_finsetSum Finset.univ fun z' _ => ((T0 (.inl w) z).mul (tendsto_const_nhds (x := KE v h z z'))).mul (T z' (.inr ()))
  have TH := fun w : ι => tendsto_finsetSum Finset.univ fun z _ => tendsto_finsetSum Finset.univ fun z' _ => ((T0 (.inl w) z).mul (tendsto_const_nhds (x := KE v h z z'))).mul (T z' (.inl w))
  have eS : ∀ w : ι, ∑ z, ∑ z', GE lam b J 0 (.inl w) z * KE v h z z' * GE lam b (J + v) h z' (.inr ()) = ∑ z, S2 lam b J w z * sH lam b J v h z := fun w => by
    simp only [Fintype.sum_sum_type, GE, avH_zero hl, o, zero_mul, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, KE, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, mul_one, add_zero, zero_add, Finset.sum_const_zero]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold sH mH S2
    rw [mul_add, Finset.mul_sum, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have eH : ∀ w : ι, ∑ z, ∑ z', GE lam b J 0 (.inl w) z * KE v h z z' * GE lam b (J + v) h z' (.inl w) = kH lam b J v h w := fun w => by
    simp only [Fintype.sum_sum_type, GE, avH_zero hl, o, zero_mul, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, KE, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, add_zero, Finset.sum_const_zero]
    unfold kH mH S2
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring
  have L := le_of_tendsto_of_tendsto (((T0 (.inl x) (.inr ())).add (TS x)).sub (T (.inl x) (.inr ())))
    ((tendsto_finsetSum Finset.univ fun w _ => ((T0 (.inl x) (.inl w)).mul ((TH w).const_mul (lam w))).mul ((T0 (.inl w) (.inr ())).add (TS w))).add
      ((tendsto_finsetSum Finset.univ fun w _ => ((T0 (.inl x) (.inl w)).mul ((TH w).const_mul (lam w))).mul (T (.inl w) (.inr ()))).const_mul 2)) ?_
  · simp only [eS, eH] at L
    simp only [GE, avH_zero hl, o, zero_add] at L
    refine L.trans (le_of_eq ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold mH S2; ring
  · filter_upwards [eventually_gt_atTop 0] with B hB
    have := walk_D (lE_pos hl hB) (KE_nn hJ (h := 0) fun _ => le_rfl) (KE_symm hs 0) (KE_nn hv h0) (KE_symm hvs h) (bW b B) (.inl x) (.inr ())
    rw [KE_add] at this
    unfold hw at this
    rw [KE_add] at this
    rw [Fintype.sum_sum_type (f := fun w => S2 (lE lam B) (bW b B) (KE J 0) (.inl x) w * _ * (_ + _)), Fintype.sum_sum_type (f := fun w => S2 (lE lam B) (bW b B) (KE J 0) (.inl x) w * _ * S2 _ _ _ w _)] at this
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, dec_KE hl hB, zero_mul, add_zero] at this
    simp only [dec_KE hl hB]
    exact this

end DSTriviality.PhiFour
