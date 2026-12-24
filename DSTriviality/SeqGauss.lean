module

public import DSTriviality.GaussChar
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Gaussian limits of several smeared fields

`flaw ν F c`: the joint law of `∑ F_i(x) φ_x - c_i`, `i` in a finite set.
`quad_gauss`: if the logarithms of the generating functions of a family of non-negative test functions are asymptotically quadratic, with bounded coefficients, the joint laws of their differences converge along a
subsequence to a centred Gaussian law.
-/

@[expose] public section

open MeasureTheory Filter Topology Complex ProbabilityTheory

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open LeeYang (one one_nonneg)

universe u

/-- The joint law of the smeared fields `∑ F_i(x) φ_x - c_i`. -/
noncomputable def flaw {κ ι : Type*} [Fintype κ] [Fintype ι] (ν : Measure (ι → ℝ)) (F : κ → ι → ℝ) (c : κ → ℝ) : Measure (EuclideanSpace ℝ κ) :=
  ν.map fun φ => WithLp.toLp 2 fun i => lin (F i) φ - c i

lemma flaw_meas {κ ι : Type*} [Fintype κ] [Fintype ι] (F : κ → ι → ℝ) (c : κ → ℝ) : Continuous fun φ : ι → ℝ => (WithLp.toLp 2 fun i => lin (F i) φ - c i : EuclideanSpace ℝ κ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  unfold lin; fun_prop

instance {κ ι : Type*} [Fintype κ] [Fintype ι] (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν] (F : κ → ι → ℝ) (c : κ → ℝ) : IsProbabilityMeasure (flaw ν F c) :=
  (Measure.isProbabilityMeasure_map_iff (flaw_meas F c).measurable.aemeasurable).2 inferInstance

/-- The joint law, as a probability measure. -/
noncomputable def flawP {κ ι : Type*} [Fintype κ] [Fintype ι] (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν] (F : κ → ι → ℝ) (c : κ → ℝ) : ProbabilityMeasure (EuclideanSpace ℝ κ) :=
  ⟨flaw ν F c, inferInstance⟩

/-- The centred Gaussian law with covariance `S`. -/
noncomputable def gaussP {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ) : ProbabilityMeasure (EuclideanSpace ℝ κ) := ⟨multivariateGaussian 0 S, inferInstance⟩

lemma flaw_char {κ ι : Type*} [Fintype κ] [Fintype ι] (ν : Measure (ι → ℝ)) (F : κ → ι → ℝ) (c : κ → ℝ) (t : EuclideanSpace ℝ κ) :
    charFun (flaw ν F c) t = ∫ φ, cexp (((∑ i, t i * (lin (F i) φ - c i) : ℝ) : ℂ) * I) ∂ν := by
  unfold flaw
  rw [charFun_apply, integral_map (flaw_meas F c).measurable.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  have e : inner ℝ (WithLp.toLp 2 fun i => lin (F i) φ - c i : EuclideanSpace ℝ κ) t = ∑ i, t i * (lin (F i) φ - c i) := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp
  rw [e]

lemma lin_sum {κ ι : Type*} [Fintype κ] [Fintype ι] (a : κ → ℝ) (P : κ → ι → ℝ) (φ : ι → ℝ) : lin (∑ j, a j • P j) φ = ∑ j, a j * lin (P j) φ := by
  unfold lin
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `log ⟨exp φ(k)⟩` minus the linear form `∑ k_x m_x`. -/
noncomputable def cg {ι : Type*} [Fintype ι] (ν : Measure (ι → ℝ)) (m k : ι → ℝ) : ℝ := lg ν k - lin k m

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A quadratic form. -/
def qf {J : Type*} [Fintype J] (Q : J → J → ℝ) (a b : J → ℝ) : ℝ := ∑ i, ∑ j, a i * b j * Q i j

lemma qf_add {J : Type*} [Fintype J] (Q : J → J → ℝ) (Qs : ∀ i j, Q i j = Q j i) (a b : J → ℝ) (u v : ℝ) :
    qf Q (fun j => u * a j + v * b j) (fun j => u * a j + v * b j) = qf Q a a * u ^ 2 + 2 * qf Q a b * u * v + qf Q b b * v ^ 2 := by
  have e : qf Q b a = qf Q a b := by
    unfold qf; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Qs]; ring
  have : qf Q (fun j => u * a j + v * b j) (fun j => u * a j + v * b j) = u ^ 2 * qf Q a a + u * v * qf Q a b + u * v * qf Q b a + v ^ 2 * qf Q b b := by
    unfold qf
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this, e]; ring

/-- **Asymptotically quadratic generating functions give Gaussian limits.** -/
theorem quad_gauss {ι : ℕ → Type u} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] {ν : ∀ n, Measure (ι n → ℝ)} [∀ n, IsProbabilityMeasure (ν n)]
    (g : ∀ n, ∀ c : ℝ, Integrable (fun φ => Real.exp (c * one φ)) (ν n)) (m : ∀ n, ι n → ℝ) (P : κ × Bool → ∀ n, ι n → ℝ) (Q : ℕ → κ × Bool → κ × Bool → ℝ) (Qs : ∀ n i j, Q n i j = Q n j i)
    {B : ℝ} (QB : ∀ n i j, |Q n i j| ≤ B)
    (hq : ∀ a : κ × Bool → ℝ, (∀ j, 0 ≤ a j) → Tendsto (fun n => cg (ν n) (m n) (∑ j, a j • P j n) - qf (Q n) a a / 2) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ S : Matrix κ κ ℝ, S.PosSemidef ∧
      Tendsto (fun n => flawP (ν (σ n)) (fun i => P (i, true) (σ n) - P (i, false) (σ n)) fun i => lin (P (i, true) (σ n) - P (i, false) (σ n)) (m (σ n))) atTop (𝓝 (gaussP S)) := by
  -- a subsequence on which the coefficients converge
  obtain ⟨L, -, σ, hσ, hL⟩ := (isCompact_Icc (a := fun _ _ => -B) (b := fun _ _ => B) : IsCompact (Set.Icc (fun (_ _ : κ × Bool) => -B) fun _ _ => B)).tendsto_subseq
    (x := Q) fun n => ⟨fun i j => (abs_le.1 (QB n i j)).1, fun i j => (abs_le.1 (QB n i j)).2⟩
  have hL' : ∀ i j, Tendsto (fun n => Q (σ n) i j) atTop (𝓝 (L i j)) := fun i j => (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hL) i)) j
  have Ls : ∀ i j, L i j = L j i := fun i j => tendsto_nhds_unique (hL' i j) ((hL' j i).congr fun n => Qs _ _ _)
  have qL : ∀ a b : κ × Bool → ℝ, Tendsto (fun n => qf (Q (σ n)) a b) atTop (𝓝 (qf L a b)) := fun a b =>
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hL' i j).const_mul _
  set sg : Bool → ℝ := fun s => if s then 1 else -1 with hsg
  set S : Matrix κ κ ℝ := Matrix.of fun i j => ∑ s, ∑ s', sg s * sg s' * L (i, s) (j, s') with hS
  have key : ∀ t : EuclideanSpace ℝ κ, Tendsto (fun n => charFun (flaw (ν (σ n)) (fun i => P (i, true) (σ n) - P (i, false) (σ n)) (fun i => lin (P (i, true) (σ n) - P (i, false) (σ n)) (m (σ n)))) t) atTop
      (𝓝 (cexp ((-(∑ i, ∑ j, t i * t j * S i j) / 2 : ℝ)))) := fun t => by
    set a : κ × Bool → ℝ := fun j => if j.2 then max (t j.1) 0 else max (-t j.1) 0 with ha
    set b : κ × Bool → ℝ := fun j => if j.2 then max (-t j.1) 0 else max (t j.1) 0 with hb
    have a0 : ∀ j, 0 ≤ a j := fun j => by simp only [ha]; split_ifs <;> exact le_max_right _ _
    have b0 : ∀ j, 0 ≤ b j := fun j => by simp only [hb]; split_ifs <;> exact le_max_right _ _
    have mm : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have ab : ∀ j, a j - b j = sg j.2 * t j.1 := fun j => by
      simp only [ha, hb, hsg]; split_ifs
      · rw [mm, one_mul]
      · linarith [mm (t j.1)]
    have := gauss_char (ν := fun n => ν (σ n)) (fun n => g (σ n)) (fun n => ∑ j, a j • P j (σ n)) (fun n => ∑ j, b j • P j (σ n)) (fun n => lin (∑ j, a j • P j (σ n)) (m (σ n))) (fun n => lin (∑ j, b j • P j (σ n)) (m (σ n)))
      (A := qf L a a) (B := qf L a b) (C := qf L b b) fun u v u0 v0 => by
        have h1 := (hq (fun j => u * a j + v * b j) fun j => add_nonneg (mul_nonneg u0 (a0 j)) (mul_nonneg v0 (b0 j))).comp hσ.tendsto_atTop
        have h2 := h1.add ((qL (fun j => u * a j + v * b j) fun j => u * a j + v * b j).div_const 2)
        rw [zero_add, qf_add L Ls] at h2
        refine h2.congr fun n => ?_
        have e : ∑ j, (u * a j + v * b j) • P j (σ n) = u • ∑ j, a j • P j (σ n) + v • ∑ j, b j • P j (σ n) := by
          simp only [Finset.smul_sum, ← Finset.sum_add_distrib, add_smul, mul_smul]
        simp only [Function.comp, e]
        unfold cg
        rw [lin_add, lin_smul, lin_smul]; ring
    have v : -(qf L a a - 2 * qf L a b + qf L b b) / 2 = -(∑ i, ∑ j, t i * t j * S i j) / 2 := by
      have h1 := qf_add L Ls a b 1 (-1)
      have h2 : qf L (fun j => 1 * a j + -1 * b j) (fun j => 1 * a j + -1 * b j) = ∑ i, ∑ j, t i * t j * S i j := by
        have e : (fun j => 1 * a j + -1 * b j) = fun j => sg j.2 * t j.1 := by ext j; rw [← ab]; ring
        rw [e]; unfold qf
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fintype.sum_prod_type, hS, Matrix.of_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring
      rw [← h2, h1]; ring
    rw [v] at this
    refine this.congr fun n => ?_
    rw [flaw_char, en_eq]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    have e : ∑ i, t i * (lin (P (i, true) (σ n) - P (i, false) (σ n)) φ - lin (P (i, true) (σ n) - P (i, false) (σ n)) (m (σ n)))
        = (lin (∑ j, a j • P j (σ n)) φ - lin (∑ j, a j • P j (σ n)) (m (σ n))) - (lin (∑ j, b j • P j (σ n)) φ - lin (∑ j, b j • P j (σ n)) (m (σ n))) := by
      rw [lin_sum, lin_sum, lin_sum, lin_sum]
      simp only [← Finset.sum_sub_distrib, ← mul_sub, ← sub_mul]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      refine Finset.sum_congr rfl fun i _ => ?_
      have s1 : ∀ ψ : ι (σ n) → ℝ, lin (P (i, true) (σ n) - P (i, false) (σ n)) ψ = lin (P (i, true) (σ n)) ψ - lin (P (i, false) (σ n)) ψ := fun ψ => by
        rw [sub_eq_add_neg, lin_add, ← neg_one_smul ℝ, lin_smul]; ring
      have h1 := ab (i, true)
      have h2 := ab (i, false)
      simp only [hsg, ite_true, Bool.false_eq_true, ite_false, one_mul] at h1 h2
      rw [s1, s1, h1, h2]; ring
    rw [e]; congr 1; push_cast; ring
  -- the limit covariance is positive
  have pos : ∀ t : κ → ℝ, 0 ≤ ∑ i, ∑ j, t i * t j * S i j := fun t => by
    have h1 := (key (WithLp.toLp 2 t)).norm
    have h2 := le_of_tendsto' h1 fun n => norm_charFun_le_one _
    rw [norm_exp, ofReal_re] at h2
    have := Real.exp_le_one_iff.1 h2
    change -(∑ i, ∑ j, t i * t j * S i j) / 2 ≤ 0 at this
    linarith
  have psd : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
    · ext i j
      simp only [hS, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by rw [Ls]; ring
    · refine (pos t).trans_eq ?_
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨σ, hσ, S, psd, ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_⟩
  have e : charFun (multivariateGaussian 0 S) t = cexp ((-(∑ i, ∑ j, t i * t j * S i j) / 2 : ℝ)) := by
    rw [charFun_multivariateGaussian psd]
    congr 1
    have : (t : EuclideanSpace ℝ κ).ofLp ⬝ᵥ S.mulVec t.ofLp = ∑ i, ∑ j, t i * t j * S i j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, inner_zero_right]; push_cast; ring
  change Tendsto _ atTop (𝓝 (charFun (multivariateGaussian 0 S) t))
  rw [e]
  exact key t

end DSTriviality.Src
