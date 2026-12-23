import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# The comparison lemma for a lowered mass: the differential inequalities

This file is pure linear algebra and calculus.  `G s` and `W s` are the two-point function and minus the
connected four-point function in the potential `-s v`.  The two differential inequalities they satisfy are
hypotheses here; `DSTriviality.PhiFour` derives them for lattice `φ⁴`.
-/

open Filter Topology Set Finset

set_option linter.unusedSectionVars false

namespace DSTriviality

/-! ## A linear differential inequality with non-negative coefficients -/

/-- If `u 0 ≥ 0`, and at every time a lower bound `-e` on all components of `u` gives the lower bound `-C e` on
their derivatives, then `u ≥ 0` on `[0,1]`. -/
theorem nonneg_of_deriv_ge {κ : Type*} [Fintype κ] {u u' : ℝ → κ → ℝ} {C : ℝ}
    (hu : ∀ s ∈ Icc (0:ℝ) 1, ∀ i, HasDerivAt (fun t => u t i) (u' s i) s)
    (h' : ∀ s ∈ Icc (0:ℝ) 1, ∀ e : ℝ, 0 ≤ e → (∀ j, -e ≤ u s j) → ∀ i, -(C * e) ≤ u' s i)
    (h0 : ∀ i, 0 ≤ u 0 i) : ∀ s ∈ Icc (0:ℝ) 1, ∀ i, 0 ≤ u s i := by
  have main : ∀ ε : ℝ, 0 < ε → ∀ s ∈ Icc (0:ℝ) 1, ∀ i, 0 ≤ u s i + ε * Real.exp ((C + 1) * s) := by
    intro ε hε
    set w : ℝ → κ → ℝ := fun t i => u t i + ε * Real.exp ((C + 1) * t) with hw
    have hE : ∀ s, HasDerivAt (fun t => ε * Real.exp ((C + 1) * t)) ((C + 1) * (ε * Real.exp ((C + 1) * s))) s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => (C + 1) * t) (C + 1) s := by
        simpa using (hasDerivAt_id s).const_mul (C + 1)
      exact (h1.exp.const_mul ε).congr_deriv (by ring)
    have hd : ∀ s ∈ Icc (0:ℝ) 1, ∀ i,
        HasDerivAt (fun t => w t i) (u' s i + (C + 1) * (ε * Real.exp ((C + 1) * s))) s :=
      fun s hs i => (hu s hs i).add (hE s)
    have cont : ContinuousOn w (Icc 0 1) :=
      continuousOn_pi.2 fun i s hs => (hd s hs i).continuousAt.continuousWithinAt
    have cl : IsClosed ({t | ∀ i, 0 ≤ w t i} ∩ Icc (0:ℝ) 1) := by
      have := cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : κ → ℝ)))
      rw [inter_comm]
      exact this
    have sub : Icc (0:ℝ) 1 ⊆ {t | ∀ i, 0 ≤ w t i} := by
      refine cl.Icc_subset_of_forall_exists_gt (fun i => ?_) ?_
      · have := h0 i
        simp only [hw]; positivity
      · rintro x ⟨hx, hx1⟩ y hy
        have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hx1.1, hx1.2.le⟩
        have ev : ∀ᶠ t in 𝓝[>] x, ∀ i, 0 ≤ w t i := by
          refine eventually_all.2 fun i => ?_
          have low := h' x hxI (ε * Real.exp ((C + 1) * x)) (by positivity)
            (fun j => by have := hx j; simp only [hw] at this; linarith) i
          have pos : 0 < u' x i + (C + 1) * (ε * Real.exp ((C + 1) * x)) := by
            have : 0 < ε * Real.exp ((C + 1) * x) := by positivity
            nlinarith
          have sl := (hasDerivAt_iff_tendsto_slope.1 (hd x hxI i)).eventually (lt_mem_nhds pos)
          have sl' := sl.filter_mono (nhdsWithin_mono x (show Ioi x ⊆ {x}ᶜ from fun t (ht : x < t) => ne_of_gt ht))
          filter_upwards [sl', self_mem_nhdsWithin] with t ht (hxt : x < t)
          rw [slope_def_field] at ht
          have h2 : 0 < w t i - w x i := (div_pos_iff_of_pos_right (sub_pos.2 hxt)).1 ht
          have := hx i
          linarith
        obtain ⟨t, ht, ht2⟩ := (ev.and (Ioc_mem_nhdsGT (show x < y from hy))).exists
        exact ⟨t, ht, ht2⟩
    exact fun s hs i => sub hs i
  intro s hs i
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have := main (δ / Real.exp ((C + 1) * s)) (by positivity) s hs i
  rwa [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at this

/-! ## The resolvent -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise non-negative matrices. -/
def EntryNonneg (A : Matrix ι ι ℝ) : Prop := ∀ i j, 0 ≤ A i j

lemma EntryNonneg.mul {A B : Matrix ι ι ℝ} (hA : EntryNonneg A) (hB : EntryNonneg B) : EntryNonneg (A * B) :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

lemma EntryNonneg.pow {A : Matrix ι ι ℝ} (hA : EntryNonneg A) (n : ℕ) : EntryNonneg (A ^ n) := by
  induction n with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih => rw [pow_succ]; exact ih.mul hA

/-- `(1 - s K)⁻¹`. -/
noncomputable def res (K : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ := (1 - s • K)⁻¹

section resolvent
variable {K : Matrix ι ι ℝ} (hK : EntryNonneg K) (hsum : Summable fun n : ℕ => K ^ n)
include hK hsum

lemma summable_smul_pow {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : Summable fun n : ℕ => (s • K) ^ n := by
  refine Pi.summable.2 fun i => Pi.summable.2 fun j => ?_
  have h := Pi.summable.1 (Pi.summable.1 hsum i) j
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h
  · rw [smul_pow]; exact mul_nonneg (pow_nonneg hs.1 n) (hK.pow n i j)
  · rw [smul_pow]
    exact mul_le_of_le_one_left (hK.pow n i j) (pow_le_one₀ hs.1 hs.2)

lemma res_eq_tsum {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (1 - s • K) * (∑' n : ℕ, (s • K) ^ n) = 1 ∧ res K s = ∑' n : ℕ, (s • K) ^ n := by
  have S := summable_smul_pow hK hsum hs
  have e : (1 - s • K) * (∑' n : ℕ, (s • K) ^ n) = 1 := by
    have h1 : ∑' n : ℕ, (s • K) ^ n = 1 + (s • K) * ∑' n : ℕ, (s • K) ^ n := by
      conv_lhs => rw [S.tsum_eq_zero_add]
      rw [pow_zero, ← S.tsum_mul_left]
      simp only [pow_succ']
    rw [sub_mul, one_mul]
    nth_rewrite 1 [h1]
    abel
  exact ⟨e, Matrix.inv_eq_right_inv e⟩

lemma res_isUnit {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : IsUnit (1 - s • K).det :=
  Matrix.isUnit_det_of_right_inverse (res_eq_tsum hK hsum hs).1

lemma res_nonneg {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : EntryNonneg (res K s) := by
  intro i j
  have S := summable_smul_pow hK hsum hs
  have H : HasSum (fun n : ℕ => ((s • K) ^ n) i j) ((∑' n : ℕ, (s • K) ^ n) i j) :=
    Pi.hasSum.1 (Pi.hasSum.1 S.hasSum i) j
  rw [(res_eq_tsum hK hsum hs).2]
  refine H.nonneg fun n => ?_
  rw [smul_pow]; exact mul_nonneg (pow_nonneg hs.1 n) (hK.pow n i j)

lemma res_continuousAt {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : ContinuousAt (res K) s := by
  have c : Continuous fun t : ℝ => 1 - t • K := by fun_prop
  have hd : (1 - s • K).det ≠ 0 := (res_isUnit hK hsum hs).ne_zero
  have : res K = fun t => ((1 - t • K).det)⁻¹ • (1 - t • K).adjugate := by
    ext1 t; rw [res, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [this]
  exact (c.matrix_det.continuousAt.inv₀ hd).smul c.matrix_adjugate.continuousAt

lemma res_hasDerivAt {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (i j : ι) :
    HasDerivAt (fun t => res K t i j) ((res K s * K * res K s) i j) s := by
  have c : Continuous fun t : ℝ => 1 - t • K := by fun_prop
  have hd : (1 - s • K).det ≠ 0 := (res_isUnit hK hsum hs).ne_zero
  have ev : ∀ᶠ t in 𝓝 s, (1 - t • K).det ≠ 0 := c.matrix_det.continuousAt.eventually_ne hd
  have cr := res_continuousAt hK hsum hs
  have lim : Tendsto (fun t => (res K t * K * res K s) i j) (𝓝 s) (𝓝 ((res K s * K * res K s) i j)) := by
    have : ContinuousAt (fun t => res K t * K * res K s) s :=
      ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_const).continuousAt.comp cr
    exact ((continuous_apply_apply i j).continuousAt.tendsto).comp this.tendsto
  rw [hasDerivAt_iff_tendsto_slope]
  refine (lim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht (hts : t ≠ s)
  have ut : IsUnit (1 - t • K).det := isUnit_iff_ne_zero.2 ht
  have us := res_isUnit hK hsum hs
  have e : res K t - res K s = (t - s) • (res K t * K * res K s) := by
    have h1 : res K t * ((1 - s • K) - (1 - t • K)) * res K s = res K t - res K s := by
      rw [mul_sub, sub_mul, mul_assoc, res, res, Matrix.mul_nonsing_inv _ us, Matrix.nonsing_inv_mul _ ut,
        mul_one, one_mul]
    rw [← h1]
    have h2 : (1 - s • K) - (1 - t • K) = (t - s) • K := by rw [sub_smul]; abel
    rw [h2, Matrix.mul_smul, Matrix.smul_mul]
  have e' := congrFun (congrFun e i) j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e'
  rw [slope_def_field, e', mul_div_cancel_left₀ _ (sub_ne_zero.2 hts)]

end resolvent

lemma res_zero (K : Matrix ι ι ℝ) : res K 0 = 1 := by simp [res]

/-! ## The two comparison bounds -/

/-- An upper bound, uniform on `[0,1]`, for the entries of a continuous family of matrices. -/
lemma exists_entry_bound {A : ℝ → Matrix ι ι ℝ} (hA : ∀ s ∈ Icc (0:ℝ) 1, ∀ i j, ContinuousAt (fun t => A t i j) s) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ i j, |A s i j| ≤ C := by
  have c : ContinuousOn (fun t => ∑ i, ∑ j, |A t i j|) (Icc 0 1) := fun s hs =>
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hA s hs i j).abs).mono_left nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  refine ⟨C, (norm_nonneg _).trans (hC 0 (by simp)), fun s hs i j => ?_⟩
  calc |A s i j| ≤ ∑ j, |A s i j| := Finset.single_le_sum (f := fun j => |A s i j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    _ ≤ ∑ i, ∑ j, |A s i j| := Finset.single_le_sum (f := fun i => ∑ j, |A s i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
    _ ≤ _ := (le_abs_self _).trans (hC s hs)

/-- A sum with coefficients in `[0, C]` is at least `-(card · C · e)` if its terms are at least `-e`. -/
lemma sum_lower {C e : ℝ} (he : 0 ≤ e) {a f : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (haC : ∀ i, |a i| ≤ C)
    (hf : ∀ i, -e ≤ f i) : -(Fintype.card ι * C * e) ≤ ∑ i, a i * f i := by
  have : ∀ i ∈ Finset.univ, -(C * e) ≤ a i * f i := fun i _ => by
    have h1 := (abs_le.1 (haC i)).2
    nlinarith [mul_le_mul_of_nonneg_left (hf i) (ha i), mul_le_mul_of_nonneg_right h1 he]
  calc _ = ∑ _i : ι, -(C * e) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum this

/-- The data of the comparison lemma.  `v` is the amount by which the mass is lowered. -/
structure Flow (v : Matrix ι ι ℝ) (G G' : ℝ → Matrix ι ι ℝ) : Prop where
  v_nonneg : EntryNonneg v
  G_nonneg : ∀ s ∈ Icc (0:ℝ) 1, EntryNonneg (G s)
  deriv : ∀ s ∈ Icc (0:ℝ) 1, ∀ x y, HasDerivAt (fun t => G t x y) (G' s x y) s
  /-- consequence of Lebowitz' inequality -/
  le : ∀ s ∈ Icc (0:ℝ) 1, ∀ x y, G' s x y ≤ (G s * v * G s) x y
  /-- the spectral radius of `G₀ v` is less than one -/
  summable : Summable fun n : ℕ => (G 0 * v) ^ n

namespace Flow
variable {v : Matrix ι ι ℝ} {G G' : ℝ → Matrix ι ι ℝ}

lemma K_nonneg (h : Flow v G G') : EntryNonneg (G 0 * v) := (h.G_nonneg 0 (by simp)).mul h.v_nonneg

lemma res_mul_hasDerivAt (h : Flow v G G') {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (x y : ι) :
    HasDerivAt (fun t => (res (G 0 * v) t * G 0) x y)
      ((res (G 0 * v) s * G 0 * v * (res (G 0 * v) s * G 0)) x y) s := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (res_hasDerivAt h.K_nonneg h.summable hs x k).mul_const (G 0 k y)
  simp only [Matrix.mul_apply (M := res (G 0 * v) _) (N := G 0)]
  refine this.congr_deriv ?_
  rw [← Matrix.mul_apply]
  simp only [Matrix.mul_assoc]

/-- **Lemma 1, first bound:** `G_s ≤ (1 - s G₀ v)⁻¹ G₀`, entry by entry. -/
theorem two_point_le (h : Flow v G G') : ∀ s ∈ Icc (0:ℝ) 1, ∀ x y, G s x y ≤ (res (G 0 * v) s * G 0) x y := by
  set R : ℝ → Matrix ι ι ℝ := fun s => res (G 0 * v) s * G 0 with hR
  have dR : ∀ s ∈ Icc (0:ℝ) 1, ∀ x y, HasDerivAt (fun t => R t x y) ((R s * v * R s) x y) s :=
    fun s hs x y => h.res_mul_hasDerivAt hs x y
  have R0 : ∀ s ∈ Icc (0:ℝ) 1, EntryNonneg (R s) := fun s hs =>
    (res_nonneg h.K_nonneg h.summable hs).mul (h.G_nonneg 0 (by simp))
  have cvR : ∀ s ∈ Icc (0:ℝ) 1, ∀ i j, ContinuousAt (fun t => (v * R t) i j) s := fun s hs i j => by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ => ((dR s hs k j).continuousAt.const_mul (v i k))
  have cGv : ∀ s ∈ Icc (0:ℝ) 1, ∀ i j, ContinuousAt (fun t => (G t * v) i j) s := fun s hs i j => by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ => ((h.deriv s hs i k).continuousAt.mul_const (v k j))
  obtain ⟨C1, hC1, b1⟩ := exists_entry_bound cvR
  obtain ⟨C2, hC2, b2⟩ := exists_entry_bound cGv
  have key := nonneg_of_deriv_ge (κ := ι × ι) (u := fun t p => R t p.1 p.2 - G t p.1 p.2)
    (u' := fun s p => (R s * v * R s) p.1 p.2 - G' s p.1 p.2)
    (C := Fintype.card ι * C1 + Fintype.card ι * C2)
    (fun s hs p => (dR s hs p.1 p.2).sub (h.deriv s hs p.1 p.2)) ?_ ?_
  · intro s hs x y
    have := key s hs (x, y)
    simpa using this
  · intro s hs e he hu p
    have hD : ∀ a b, -e ≤ (R s - G s) a b := fun a b => hu (a, b)
    have e1 : (R s * v * R s) p.1 p.2 - (G s * v * G s) p.1 p.2
        = ∑ b, (v * R s) b p.2 * (R s - G s) p.1 b + ∑ a, (G s * v) p.1 a * (R s - G s) a p.2 := by
      have : R s * v * R s - G s * v * G s = (R s - G s) * (v * R s) + (G s * v) * (R s - G s) := by
        noncomm_ring
      rw [← Matrix.sub_apply, this, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have l1 := sum_lower he (fun b => (h.v_nonneg.mul (R0 s hs)) b p.2) (fun b => b1 s hs b p.2) (fun b => hD p.1 b)
    have l2 := sum_lower he (fun a => ((h.G_nonneg s hs).mul h.v_nonneg) p.1 a) (fun a => b2 s hs p.1 a)
      (fun a => hD a p.2)
    have := h.le s hs p.1 p.2
    change _ ≤ (R s * v * R s) p.1 p.2 - G' s p.1 p.2
    linarith
  · intro p
    simp [hR, res_zero]

/-- `W` with the matrix `A` acting on each of its four arguments. -/
def legs (A : Matrix ι ι ℝ) (W : ι → ι → ι → ι → ℝ) (x₁ x₂ x₃ x₄ : ι) : ℝ :=
  ∑ y₁, ∑ y₂, ∑ y₃, ∑ y₄, A x₁ y₁ * A x₂ y₂ * A x₃ y₃ * A x₄ y₄ * W y₁ y₂ y₃ y₄

/-- The matrix `A` acting on one argument at a time, summed over the four arguments. -/
def oneLeg (A : Matrix ι ι ℝ) (W : ι → ι → ι → ι → ℝ) (x₁ x₂ x₃ x₄ : ι) : ℝ :=
  ∑ u, A x₁ u * W u x₂ x₃ x₄ + ∑ u, A x₂ u * W x₁ u x₃ x₄
    + ∑ u, A x₃ u * W x₁ x₂ u x₄ + ∑ u, A x₄ u * W x₁ x₂ x₃ u

lemma legs_one (W : ι → ι → ι → ι → ℝ) : legs (1 : Matrix ι ι ℝ) W = W := by
  funext x₁ x₂ x₃ x₄
  simp [legs, Matrix.one_apply, Finset.sum_ite_eq]

lemma legs_nonneg {A : Matrix ι ι ℝ} (hA : EntryNonneg A) {W : ι → ι → ι → ι → ℝ}
    (hW : ∀ a b c d, 0 ≤ W a b c d) (a b c d : ι) : 0 ≤ legs A W a b c d := by
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => ?_
  have := hA; have := hW
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hA _ _) (hA _ _)) (hA _ _)) (hA _ _)) (hW _ _ _ _)

lemma legs_hasDerivAt {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} {s : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) ((B * A s) i j) s) (W : ι → ι → ι → ι → ℝ) (x₁ x₂ x₃ x₄ : ι) :
    HasDerivAt (fun t => legs (A t) W x₁ x₂ x₃ x₄) (oneLeg B (legs (A s) W) x₁ x₂ x₃ x₄) s := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun y₁ _ => HasDerivAt.fun_sum (u := Finset.univ) fun y₂ _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun y₃ _ => HasDerivAt.fun_sum (u := Finset.univ) fun y₄ _ =>
      ((((hA x₁ y₁).mul (hA x₂ y₂)).mul (hA x₃ y₃)).mul (hA x₄ y₄)).mul_const (W y₁ y₂ y₃ y₄)
  refine this.congr_deriv ?_
  have s1 : ∑ u, B x₁ u * legs (A s) W u x₂ x₃ x₄ = ∑ y₁, ∑ y₂, ∑ y₃, ∑ y₄,
      (B * A s) x₁ y₁ * A s x₂ y₂ * A s x₃ y₃ * A s x₄ y₄ * W y₁ y₂ y₃ y₄ := by
    simp only [legs, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have s2 : ∑ u, B x₂ u * legs (A s) W x₁ u x₃ x₄ = ∑ y₁, ∑ y₂, ∑ y₃, ∑ y₄,
      A s x₁ y₁ * (B * A s) x₂ y₂ * A s x₃ y₃ * A s x₄ y₄ * W y₁ y₂ y₃ y₄ := by
    simp only [legs, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have s3 : ∑ u, B x₃ u * legs (A s) W x₁ x₂ u x₄ = ∑ y₁, ∑ y₂, ∑ y₃, ∑ y₄,
      A s x₁ y₁ * A s x₂ y₂ * (B * A s) x₃ y₃ * A s x₄ y₄ * W y₁ y₂ y₃ y₄ := by
    simp only [legs, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have s4 : ∑ u, B x₄ u * legs (A s) W x₁ x₂ x₃ u = ∑ y₁, ∑ y₂, ∑ y₃, ∑ y₄,
      A s x₁ y₁ * A s x₂ y₂ * A s x₃ y₃ * (B * A s) x₄ y₄ * W y₁ y₂ y₃ y₄ := by
    simp only [legs, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [oneLeg, s1, s2, s3, s4]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by simp only [Pi.mul_apply]; ring

/-- **Lemma 1, second bound:** `W_s` is at most `W₀` with `(1 - s G₀ v)⁻¹` on each of its four arguments. -/
theorem four_point_le (h : Flow v G G') {W W' : ℝ → ι → ι → ι → ι → ℝ}
    (W0 : ∀ a b c d, 0 ≤ W 0 a b c d)
    (dW : ∀ s ∈ Icc (0:ℝ) 1, ∀ a b c d, HasDerivAt (fun t => W t a b c d) (W' s a b c d) s)
    (hW : ∀ s ∈ Icc (0:ℝ) 1, ∀ a b c d, W' s a b c d ≤ oneLeg (G s * v) (W s) a b c d) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ a b c d, W s a b c d ≤ legs (res (G 0 * v) s) (W 0) a b c d := by
  set A : ℝ → Matrix ι ι ℝ := res (G 0 * v) with hA
  set Z : ℝ → ι → ι → ι → ι → ℝ := fun s => legs (A s) (W 0) with hZ
  have Z0 : ∀ s ∈ Icc (0:ℝ) 1, ∀ a b c d, 0 ≤ Z s a b c d := fun s hs =>
    legs_nonneg (res_nonneg h.K_nonneg h.summable hs) W0
  have dZ : ∀ s ∈ Icc (0:ℝ) 1, ∀ a b c d,
      HasDerivAt (fun t => Z t a b c d) (oneLeg (A s * G 0 * v) (Z s) a b c d) s := fun s hs a b c d => by
    refine legs_hasDerivAt (fun i j => ?_) (W 0) a b c d
    have := res_hasDerivAt h.K_nonneg h.summable hs i j
    simpa only [hA, Matrix.mul_assoc] using this
  have cGv : ∀ s ∈ Icc (0:ℝ) 1, ∀ i j, ContinuousAt (fun t => (G t * v) i j) s := fun s hs i j => by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ => ((h.deriv s hs i k).continuousAt.mul_const (v k j))
  obtain ⟨C, hC, b⟩ := exists_entry_bound cGv
  have key := nonneg_of_deriv_ge (κ := ι × ι × ι × ι)
    (u := fun t p => Z t p.1 p.2.1 p.2.2.1 p.2.2.2 - W t p.1 p.2.1 p.2.2.1 p.2.2.2)
    (u' := fun s p => oneLeg (A s * G 0 * v) (Z s) p.1 p.2.1 p.2.2.1 p.2.2.2 - W' s p.1 p.2.1 p.2.2.1 p.2.2.2)
    (C := 4 * (Fintype.card ι * C))
    (fun s hs p => (dZ s hs _ _ _ _).sub (dW s hs _ _ _ _)) ?_ ?_
  · intro s hs x₁ x₂ x₃ x₄
    have := key s hs (x₁, x₂, x₃, x₄)
    simpa using this
  · rintro s hs e he hu ⟨x₁, x₂, x₃, x₄⟩
    have hD : ∀ a b c d, -e ≤ Z s a b c d - W s a b c d := fun a b c d => hu (a, b, c, d)
    have Gv0 := (h.G_nonneg s hs).mul h.v_nonneg
    have cmp : ∀ x u, (G s * v) x u ≤ (A s * G 0 * v) x u := fun x u => by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h.two_point_le s hs x k) (h.v_nonneg k u)
    have term : ∀ (x : ι) (z w : ι → ℝ), (∀ u, 0 ≤ z u) → (∀ u, -e ≤ z u - w u) →
        -(Fintype.card ι * C * e) ≤ ∑ u, (A s * G 0 * v) x u * z u - ∑ u, (G s * v) x u * w u := by
      intro x z w hz hzw
      have l := sum_lower he (fun u => Gv0 x u) (fun u => b s hs x u) hzw
      have l2 : ∑ u, (G s * v) x u * z u ≤ ∑ u, (A s * G 0 * v) x u * z u :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (cmp x u) (hz u)
      simp only [mul_sub, Finset.sum_sub_distrib] at l
      linarith
    have t1 := term x₁ (fun u => Z s u x₂ x₃ x₄) (fun u => W s u x₂ x₃ x₄) (fun _ => Z0 s hs _ _ _ _) fun _ => hD _ _ _ _
    have t2 := term x₂ (fun u => Z s x₁ u x₃ x₄) (fun u => W s x₁ u x₃ x₄) (fun _ => Z0 s hs _ _ _ _) fun _ => hD _ _ _ _
    have t3 := term x₃ (fun u => Z s x₁ x₂ u x₄) (fun u => W s x₁ x₂ u x₄) (fun _ => Z0 s hs _ _ _ _) fun _ => hD _ _ _ _
    have t4 := term x₄ (fun u => Z s x₁ x₂ x₃ u) (fun u => W s x₁ x₂ x₃ u) (fun _ => Z0 s hs _ _ _ _) fun _ => hD _ _ _ _
    have hw := hW s hs x₁ x₂ x₃ x₄
    simp only [oneLeg] at hw ⊢
    linarith
  · rintro ⟨x₁, x₂, x₃, x₄⟩
    simp [hZ, hA, res_zero, legs_one]

end Flow

end DSTriviality
