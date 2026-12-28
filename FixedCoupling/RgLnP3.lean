import FixedCoupling.RgLnP2
/-!
Package S4a, Lemma 2 of `laststep.md`, iterated, for sums of products of Gaussian variables (the form in which it is used):
`F = ∑_x c_x ∏_{i ∈ A} ℓ_{i,x}(ζ)` has `‖F - EF‖_q ≤ D ∑_{∅ ≠ J ⊆ A} |E D^J F|_HS`, where
`|E D^J F|²_HS = ∑_{x,y} c_x c_y m_{A∖J}(x) m_{A∖J}(y) ∏_{i ∈ J} E ℓ_{i,x} ℓ_{i,y}`, `m_B(x) = E ∏_{i ∈ B} ℓ_{i,x}`.
-/
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
local notation "ℝ≥0∞" => ENNReal
namespace Rg

/-- `D_{n+1} = c_q (n+1)(1 + D_n)`. -/
noncomputable def ln_Dn (q : ℝ) : ℕ → ℝ≥0∞
  | 0 => 0
  | n + 1 => ln_c q * ((n + 1 : ℕ) * (1 + ln_Dn q n))

lemma ln_Dn_ne (q : ℝ) : ∀ n, ln_Dn q n ≠ ⊤
  | 0 => by simp [ln_Dn]
  | n + 1 => ENNReal.mul_ne_top (ln_c_ne q) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ln_Dn_ne q n⟩))

section std
variable {ι X I κ : Type} [Fintype ι] [Fintype X] [DecidableEq I] [Fintype κ]
local notation "EE" => EuclideanSpace ℝ ι

/-- `∏_{i ∈ A} ⟨a_{i,x}, ζ⟩`. -/
noncomputable def ln_pr (a : I → X → EE) (A : Finset I) (x : X) (ζ : EE) : ℝ := ∏ i ∈ A, ⟪a i x, ζ⟫
/-- The vector valued sum. -/
noncomputable def ln_Fv (a : I → X → EE) (A : Finset I) (v : X → EuclideanSpace ℝ κ) (ζ : EE) : EuclideanSpace ℝ κ :=
  ∑ x, ln_pr a A x ζ • v x
/-- `v_x ⊗ b_x`. -/
noncomputable def ln_ten (v : X → EuclideanSpace ℝ κ) (b : X → EE) (x : X) : EuclideanSpace ℝ (κ × ι) :=
  WithLp.toLp 2 fun ki => v x ki.1 * b x ki.2

omit [DecidableEq I] [Fintype X] in
lemma ln_pr_smooth (a : I → X → EE) (A : Finset I) (x : X) : ContDiff ℝ 1 (ln_pr a A x) := by
  unfold ln_pr; exact contDiff_prod fun i _ => contDiff_const.inner ℝ contDiff_id

omit [DecidableEq I] in
lemma ln_Fv_smooth (a : I → X → EE) (A : Finset I) (v : X → EuclideanSpace ℝ κ) : ContDiff ℝ 1 (ln_Fv a A v) := by
  unfold ln_Fv; exact ContDiff.sum fun x _ => (ln_pr_smooth a A x).smul contDiff_const

omit [Fintype X] in
lemma ln_ten_inner (v : X → EuclideanSpace ℝ κ) (b : X → EE) (x y : X) :
    ⟪ln_ten v b x, ln_ten v b y⟫ = ⟪v x, v y⟫ * ⟪b x, b y⟫ := by
  simp only [PiLp.inner_apply, ln_ten, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

lemma ln_Fv_gr [DecidableEq ι] (a : I → X → EE) (A : Finset I) (v : X → EuclideanSpace ℝ κ) (ζ : EE) :
    ln_gr (ln_Fv a A v) ζ = ∑ i ∈ A, ln_Fv a (A.erase i) (ln_ten v (a i)) ζ := by
  have h1 : ∀ x, HasFDerivAt (ln_pr a A x) (∑ i ∈ A, (∏ j ∈ A.erase i, ⟪a j x, ζ⟫) • innerSL ℝ (a i x)) ζ := fun x =>
    HasFDerivAt.finsetProd fun i _ => (innerSL ℝ (a i x)).hasFDerivAt
  have h2 : HasFDerivAt (ln_Fv a A v) (∑ x, (∑ i ∈ A, (∏ j ∈ A.erase i, ⟪a j x, ζ⟫) • innerSL ℝ (a i x)).smulRight (v x)) ζ :=
    HasFDerivAt.fun_sum fun x _ => (h1 x).smul_const (v x)
  ext ⟨k, m⟩
  simp only [ln_gr, h2.fderiv, ln_Fv, ln_ten, ln_pr]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

/-- The mean `m_A(x)`. -/
noncomputable def ln_mean (a : I → X → EE) (A : Finset I) (x : X) : ℝ := ∫ ζ, ln_pr a A x ζ ∂(stdGaussian EE)

omit [DecidableEq I] [Fintype X] in
lemma ln_pr_int (a : I → X → EE) (A : Finset I) (x : X) : Integrable (ln_pr a A x) (stdGaussian EE) := by
  have h := MemLp.fun_prod (s := A) (f := fun i ζ => ⟪a i x, ζ⟫) (μ := stdGaussian EE) (p := fun _ => ((A.card + 1 : ℕ) : ℝ≥0∞))
    fun i _ => (IsGaussian.memLp_dual (stdGaussian EE) (innerSL ℝ (a i x)) _ (ENNReal.natCast_ne_top _))
  refine memLp_one_iff_integrable.1 (h.mono_exponent ?_)
  rw [sum_const, nsmul_eq_mul, ENNReal.one_le_inv]
  refine (mul_le_mul_left (b := (A.card : ℝ≥0∞)) (c := ((A.card + 1 : ℕ) : ℝ≥0∞)) (by exact_mod_cast Nat.le_succ _) _).trans (ENNReal.mul_inv_le_one _)

omit [DecidableEq I] in
lemma ln_Fv_int (a : I → X → EE) (A : Finset I) (v : X → EuclideanSpace ℝ κ) : Integrable (ln_Fv a A v) (stdGaussian EE) :=
  integrable_finsetSum _ fun x _ => (ln_pr_int a A x).smul_const _

omit [DecidableEq I] in
lemma ln_Fv_mean (a : I → X → EE) (A : Finset I) (v : X → EuclideanSpace ℝ κ) :
    ∫ ζ, ln_Fv a A v ζ ∂(stdGaussian EE) = ∑ x, ln_mean a A x • v x := by
  unfold ln_Fv
  rw [integral_finsetSum _ fun x _ => (ln_pr_int a A x).smul_const _]
  exact sum_congr rfl fun x _ => integral_smul_const _ _

/-- `|E D^J F|_HS`. -/
noncomputable def ln_R (a : I → X → EE) (B J : Finset I) (v : X → EuclideanSpace ℝ κ) : ℝ :=
  √(∑ x, ∑ y, ln_mean a B x * ln_mean a B y * ⟪v x, v y⟫ * ∏ i ∈ J, ⟪a i x, a i y⟫)

omit [DecidableEq I] in
lemma ln_R_zero (a : I → X → EE) (B : Finset I) (v : X → EuclideanSpace ℝ κ) :
    ‖∑ x, ln_mean a B x • v x‖ = ln_R a B ∅ v := by
  rw [ln_R, norm_eq_sqrt_real_inner, sum_inner]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, prod_empty]; ring

lemma ln_R_insert (a : I → X → EE) (B J : Finset I) (v : X → EuclideanSpace ℝ κ) {i : I} (hi : i ∉ J) :
    ln_R a B J (ln_ten v (a i)) = ln_R a B (insert i J) v := by
  unfold ln_R
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [prod_insert hi, ln_ten_inner]; ring

/-- **Lemma 2** for products, in standard variables. -/
theorem ln_prod_std (a : I → X → EE) {q : ℝ} (hq : 2 ≤ q) : ∀ (n : ℕ) (A : Finset I), A.card = n → ∀ (κ : Type) [Fintype κ]
    (v : X → EuclideanSpace ℝ κ),
    eLpNorm (fun ζ => ln_Fv a A v ζ - ∫ z, ln_Fv a A v z ∂(stdGaussian EE)) (ENNReal.ofReal q) (stdGaussian EE) ≤
      ln_Dn q n * ∑ J ∈ A.powerset.erase ∅, ENNReal.ofReal (ln_R a (A \ J) J v) := by
  classical
  intro n
  induction n with
  | zero =>
    intro A hA κ _ v
    obtain rfl := card_eq_zero.1 hA
    have h1 : ln_Fv a ∅ v = fun _ => ∑ x, v x := by funext ζ; simp [ln_Fv, ln_pr]
    simp [h1]
  | succ n ih =>
    intro A hA κ _ v
    refine (ln_pisier (ln_Fv_smooth a A v) (ln_Fv_int a A v) hq).trans ?_
    set S := ∑ J ∈ A.powerset.erase ∅, ENNReal.ofReal (ln_R a (A \ J) J v) with hS
    have h1 : ln_gr (ln_Fv a A v) = ∑ i ∈ A, ln_Fv a (A.erase i) (ln_ten v (a i)) := by
      funext ζ; rw [ln_Fv_gr, Finset.sum_apply]
    rw [h1, ln_Dn, mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (eLpNorm_sum_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))).trans ?_
    rw [← hA, mul_assoc, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i hi => ?_
    set G := ln_Fv a (A.erase i) (ln_ten v (a i)) with hG
    set m := ∫ z, G z ∂(stdGaussian EE) with hm
    have hGc : Continuous G := (ln_Fv_smooth a _ _).continuous
    have h2 : eLpNorm G (ENNReal.ofReal q) (stdGaussian EE) ≤
        eLpNorm (fun _ => m) (ENNReal.ofReal q) (stdGaussian EE) + eLpNorm (fun ζ => G ζ - m) (ENNReal.ofReal q) (stdGaussian EE) := by
      have h3 : G = (fun _ : EE => m) + fun ζ => G ζ - m := by funext ζ; simp
      conv_lhs => rw [h3]
      exact eLpNorm_add_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
    refine h2.trans ?_
    rw [add_mul, one_mul]
    refine add_le_add ?_ ?_
    · rw [eLpNorm_const _ (by simp; linarith) (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm,
        hm, hG, ln_Fv_mean, ln_R_zero, ln_R_insert a _ _ v (notMem_empty i)]
      have h4 : insert i ∅ ∈ A.powerset.erase ∅ := by simp [hi]
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun J => ENNReal.ofReal (ln_R a (A \ J) J v)) (fun _ _ => zero_le) h4)
      simp only [insert_empty_eq, sdiff_singleton_eq_erase]
    · refine (ih (A.erase i) (by rw [card_erase_of_mem hi, hA]; rfl) _ (ln_ten v (a i))).trans ?_
      refine mul_le_mul_right ?_ _
      have h5 : ∀ J ∈ (A.erase i).powerset.erase ∅, ENNReal.ofReal (ln_R a (A.erase i \ J) J (ln_ten v (a i))) =
          ENNReal.ofReal (ln_R a (A \ insert i J) (insert i J) v) := fun J hJ => by
        have h6 : i ∉ J := fun h => by simpa using (mem_powerset.1 (mem_of_mem_erase hJ)) h
        rw [ln_R_insert a _ _ v h6, show A.erase i \ J = A \ insert i J by ext x; simp only [mem_sdiff, mem_erase, mem_insert]; tauto]
      rw [sum_congr rfl h5, ← sum_image (f := fun J => ENNReal.ofReal (ln_R a (A \ J) J v)) (g := fun J => insert i J)]
      · refine sum_le_sum_of_subset fun K hK => ?_
        obtain ⟨J, hJ, rfl⟩ := mem_image.1 hK
        have h7 := mem_powerset.1 (mem_of_mem_erase hJ)
        exact mem_erase.2 ⟨(insert_nonempty _ _).ne_empty, mem_powerset.2 (insert_subset hi (h7.trans (erase_subset _ _)))⟩
      · intro J hJ K hK h
        have h6 : ∀ J ∈ (A.erase i).powerset.erase ∅, i ∉ J := fun J hJ h => by simpa using (mem_powerset.1 (mem_of_mem_erase hJ)) h
        have := congrArg (fun s => s.erase i) h
        simpa [erase_insert (h6 J hJ), erase_insert (h6 K hK)] using this
end std
end Rg
