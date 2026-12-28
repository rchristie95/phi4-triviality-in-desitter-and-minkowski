import FixedCoupling.RgCov8

/-!
notes/t3_covariance.md, Section 2, tools for Lemma 1 (b): the kernel of `q(λ)` on `ℤ⁴` is the Fourier integral of its
symbol, and its lattice differences are at most the integral of the symbol against `|p|^k`.
A multi-index is written as a list of steps `± eᵢ`. As the kernel depends on `y - x`, a difference in `x` is one
with the opposite step.
-/

open MeasureTheory Filter Topology Polynomial Complex
open scoped Real

namespace Rg

/-! ### Fourier coefficients on `ℤ⁴` -/

/-- The Brillouin zone `(-π, π]⁴`. -/
noncomputable def cov_box4 : Set (Fin 4 → ℝ) := Set.univ.pi fun _ => Set.Ioc (-π) π

lemma cov_box4_meas : MeasurableSet cov_box4 := MeasurableSet.univ_pi fun _ => measurableSet_Ioc

lemma cov_box4_vol : volume cov_box4 < ⊤ := by
  rw [cov_box4, Real.volume_pi_Ioc]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

/-- `p · x`. -/
noncomputable def cov_dot (p : Fin 4 → ℝ) (x : Fin 4 → ℤ) : ℝ := ∑ i, p i * x i

lemma cov_dot_add (p : Fin 4 → ℝ) (x y : Fin 4 → ℤ) : cov_dot p (x + y) = cov_dot p x + cov_dot p y := by
  simp only [cov_dot, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

/-- The symbol of a kernel at `p`, as an algebra homomorphism. -/
noncomputable def cov_chi (p : Fin 4 → ℝ) : cov_Alg (Fin 4 → ℤ) →ₐ[ℝ] ℂ :=
  AddMonoidAlgebra.lift ℝ ℂ (Fin 4 → ℤ)
    { toFun := fun a => cexp ((cov_dot p a.toAdd : ℂ) * I)
      map_one' := by simp [cov_dot]
      map_mul' := fun a b => by
        rw [toAdd_mul, cov_dot_add, ← Complex.exp_add]; congr 1; push_cast; ring }

lemma cov_chi_s (p : Fin 4 → ℝ) (x : Fin 4 → ℤ) : cov_chi p (cov_s x) = cexp ((cov_dot p x : ℂ) * I) := by
  simp [cov_chi, cov_s]

lemma cov_circle (m : ℤ) : ∫ p in Set.Ioc (-π) π, cexp (((p * m : ℝ) : ℂ) * I) =
    if m = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with hm
  · subst hm; simp; ring
  · have hc : ((m:ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hm) I_ne_zero
    have : ∀ p : ℝ, cexp (((p * m : ℝ) : ℂ) * I) = cexp (((m:ℂ) * I) * p) := fun p => by
      congr 1; push_cast; ring
    simp only [this]
    rw [integral_exp_mul_complex hc]
    have h1 : cexp ((m:ℂ) * I * (π:ℝ)) = cexp ((m:ℂ) * I * ((-π : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨m, by push_cast; ring⟩
    rw [h1, sub_self, zero_div]

lemma cov_orth (x : Fin 4 → ℤ) : ∫ p in cov_box4, cexp ((cov_dot p x : ℂ) * I) =
    if x = 0 then ((2 * π) ^ 4 : ℝ) else 0 := by
  have h1 : ∀ p : Fin 4 → ℝ, cexp ((cov_dot p x : ℂ) * I) = ∏ i, cexp (((p i * x i : ℝ) : ℂ) * I) := by
    intro p
    rw [← Complex.exp_sum, cov_dot]; congr 1; push_cast; rw [Finset.sum_mul]
  simp only [h1]
  rw [cov_box4, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun i (s : ℝ) => cexp (((s * x i : ℝ) : ℂ) * I))]
  simp only [cov_circle]
  split_ifs with hx
  · subst hx; simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hc; push Not at hc; exact hx (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma cov_chi_cont (f : cov_Alg (Fin 4 → ℤ)) : Continuous fun p => cov_chi p f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]; exact continuous_const
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | single a r =>
    have : AddMonoidAlgebra.single a r = r • cov_s a := by simp [cov_s]
    simp only [this, map_smul, cov_chi_s]
    unfold cov_dot; fun_prop

lemma cov_box_int {g : (Fin 4 → ℝ) → ℂ} (hg : Continuous g) : IntegrableOn g cov_box4 := by
  refine (hg.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := -π) (b := π))).mono_set ?_
  exact Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self

/-- Fourier inversion: `f(x) = (2π)⁻⁴ ∫ χ_p(f) e^{-ip·x} dp`. -/
theorem cov_inversion (f : cov_Alg (Fin 4 → ℤ)) (x : Fin 4 → ℤ) :
    ((f.coeff x : ℝ) : ℂ) = (((2 * π) ^ 4 : ℝ) : ℂ)⁻¹ *
      ∫ p in cov_box4, cov_chi p f * cexp (-(cov_dot p x : ℂ) * I) := by
  have hexp : Continuous fun p : Fin 4 → ℝ => cexp (-(cov_dot p x : ℂ) * I) := by
    unfold cov_dot; fun_prop
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    have hi : ∀ g, IntegrableOn (fun p => cov_chi p g * cexp (-(cov_dot p x : ℂ) * I)) cov_box4 :=
      fun g => cov_box_int ((cov_chi_cont g).mul hexp)
    rw [AddMonoidAlgebra.coeff_add, _root_.add_apply, ofReal_add, hf, hg, ← mul_add,
      ← integral_add (hi f) (hi g)]
    simp only [map_add, add_mul]
  | single a r =>
    have h1 : AddMonoidAlgebra.single a r = r • cov_s a := by simp [cov_s]
    have h2 : ∀ p, cov_chi p (r • cov_s a) * cexp (-(cov_dot p x : ℂ) * I) =
        (r:ℂ) * cexp ((cov_dot p (a - x) : ℂ) * I) := by
      intro p
      rw [map_smul, cov_chi_s, Complex.real_smul, mul_assoc, ← Complex.exp_add]
      have := cov_dot_add p (a - x) x
      rw [sub_add_cancel] at this
      rw [this]; congr 2; push_cast; ring
    rw [h1]
    simp only [h2]
    rw [integral_const_mul, cov_orth, AddMonoidAlgebra.coeff_smul, _root_.smul_apply, cov_s,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hpi : (((2 * π) ^ 4 : ℝ) : ℂ) ≠ 0 := by
      have := Real.pi_pos; exact_mod_cast (by positivity : ((2 * π) ^ 4 : ℝ) ≠ 0)
    by_cases hax : a = x
    · subst hax
      simp only [sub_self, ite_true, smul_eq_mul, mul_one]
      field_simp
    · simp [hax, sub_eq_zero]
      exact fun h => absurd h.symm hax

/-- The symbol of `λ = k(-Δ + m²)`. -/
noncomputable def cov_sym (k m2 : ℝ) (p : Fin 4 → ℝ) : ℝ := k * (∑ i, (2 - 2 * Real.cos (p i)) + m2)

lemma cov_sym_cont (k m2 : ℝ) : Continuous (cov_sym k m2) := by unfold cov_sym; fun_prop

lemma cov_chi_al (k m2 : ℝ) (p : Fin 4 → ℝ) : cov_chi p (cov_al cov_unitZ k m2) = (cov_sym k m2 p : ℂ) := by
  have h1 : ∀ i, cov_dot p (cov_unitZ i) = p i := fun i => by
    rw [cov_dot, Finset.sum_eq_single i]
    · simp [cov_unitZ]
    · intro j _ hj; simp [cov_unitZ, hj]
    · simp
  have h2 : ∀ i, cov_dot p (-cov_unitZ i) = -p i := fun i => by
    rw [← h1 i]; simp [cov_dot]
  rw [cov_al, map_smul, map_add, map_sum, map_smul, map_one, cov_sym]
  have h3 : ∀ i, cov_chi p ((2:ℝ) • 1 - cov_s (cov_unitZ i) - cov_s (-cov_unitZ i)) =
      ((2 - 2 * Real.cos (p i) : ℝ) : ℂ) := fun i => by
    rw [map_sub, map_sub, map_smul, map_one, cov_chi_s, cov_chi_s, h1, h2]
    push_cast
    rw [Complex.cos, ← sub_eq_zero]
    simp only [Complex.real_smul]; push_cast; ring
  simp only [h3, Complex.real_smul]
  push_cast; ring

lemma cov_chi_poly (k m2 : ℝ) (q : ℝ[X]) (p : Fin 4 → ℝ) :
    cov_chi p (aeval (cov_al cov_unitZ k m2) q) = ((q.eval (cov_sym k m2 p) : ℝ) : ℂ) := by
  rw [← Polynomial.aeval_algHom_apply, cov_chi_al]
  exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (cov_sym k m2 p) q

/-- The kernel of `q(λ)` on `ℤ⁴` is the Fourier integral of its symbol. -/
theorem cov_ker_fourier (k m2 : ℝ) (q : ℝ[X]) (x : Fin 4 → ℤ) :
    ((cov_ker cov_unitZ k m2 q x : ℝ) : ℂ) = (((2 * π) ^ 4 : ℝ) : ℂ)⁻¹ *
      ∫ p in cov_box4, ((q.eval (cov_sym k m2 p) : ℝ) : ℂ) * cexp (-(cov_dot p x : ℂ) * I) := by
  rw [cov_ker, cov_inversion]; simp only [cov_chi_poly]

/-! ### Differences -/

/-- The lattice difference `(δ_a g)(z) = g(z + a) - g(z)`. -/
def cov_diff {G E : Type*} [Add G] [Sub E] (a : G) (g : G → E) (z : G) : E := g (z + a) - g z

/-- Iterated differences in the directions of a list. -/
def cov_diffs {G E : Type*} [Add G] [Sub E] : List G → (G → E) → G → E
  | [], g => g
  | a :: as, g => cov_diff a (cov_diffs as g)

/-- The symbol of the iterated difference. -/
noncomputable def cov_dsym (p : Fin 4 → ℝ) (as : List (Fin 4 → ℤ)) : ℂ :=
  (as.map fun a => cexp (-(cov_dot p a : ℂ) * I) - 1).prod

lemma cov_dsym_cont (as : List (Fin 4 → ℤ)) : Continuous fun p => cov_dsym p as := by
  induction as with
  | nil => simp only [cov_dsym, List.map_nil, List.prod_nil]; exact continuous_const
  | cons a as ih =>
    simp only [cov_dsym, List.map_cons, List.prod_cons] at ih ⊢
    refine Continuous.mul ?_ ih
    unfold cov_dot; fun_prop

lemma cov_ker_diffs (k m2 : ℝ) (q : ℝ[X]) (as : List (Fin 4 → ℤ)) (x : Fin 4 → ℤ) :
    ((cov_diffs as (cov_ker cov_unitZ k m2 q) x : ℝ) : ℂ) = (((2 * π) ^ 4 : ℝ) : ℂ)⁻¹ *
      ∫ p in cov_box4, ((q.eval (cov_sym k m2 p) : ℝ) : ℂ) * cov_dsym p as *
        cexp (-(cov_dot p x : ℂ) * I) := by
  induction as generalizing x with
  | nil => simp only [cov_diffs, cov_dsym, List.map_nil, List.prod_nil, mul_one]; exact cov_ker_fourier k m2 q x
  | cons a as ih =>
    have hc : ∀ y, Continuous fun p => ((q.eval (cov_sym k m2 p) : ℝ) : ℂ) * cov_dsym p as *
        cexp (-(cov_dot p y : ℂ) * I) := fun y => by
      have h1 := cov_sym_cont k m2
      have h2 := cov_dsym_cont as
      have h3 : Continuous fun p : Fin 4 → ℝ => cexp (-(cov_dot p y : ℂ) * I) := by
        unfold cov_dot; fun_prop
      have h4 : Continuous fun p => q.eval (cov_sym k m2 p) := q.continuous.comp h1
      fun_prop
    rw [cov_diffs, cov_diff, ofReal_sub, ih, ih, ← mul_sub, ← integral_sub (cov_box_int (hc _))
      (cov_box_int (hc _))]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [cov_dsym, List.map_cons, List.prod_cons]
    rw [cov_dot_add, show -((cov_dot p x + cov_dot p a : ℝ) : ℂ) * I =
      -(cov_dot p x : ℂ) * I + -(cov_dot p a : ℂ) * I by push_cast; ring, Complex.exp_add]
    ring

/-- The steps `± eᵢ`. -/
def cov_IsStep (a : Fin 4 → ℤ) : Prop := ∃ i, a = cov_unitZ i ∨ a = -cov_unitZ i

lemma cov_step_dot {a : Fin 4 → ℤ} (ha : cov_IsStep a) (p : Fin 4 → ℝ) : |cov_dot p a| ≤ ‖p‖ := by
  obtain ⟨i, h⟩ := ha
  have h1 : cov_dot p (cov_unitZ i) = p i := by
    rw [cov_dot, Finset.sum_eq_single i]
    · simp [cov_unitZ]
    · intro j _ hj; simp [cov_unitZ, hj]
    · simp
  have h2 : cov_dot p (-cov_unitZ i) = -p i := by rw [← h1]; simp [cov_dot]
  rcases h with rfl | rfl
  · rw [h1]; exact norm_le_pi_norm p i
  · rw [h2, abs_neg]; exact norm_le_pi_norm p i

lemma cov_dsym_le {as : List (Fin 4 → ℤ)} (h : ∀ a ∈ as, cov_IsStep a) (p : Fin 4 → ℝ) :
    ‖cov_dsym p as‖ ≤ ‖p‖ ^ as.length := by
  induction as with
  | nil => simp [cov_dsym]
  | cons a as ih =>
    have h1 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h2 := cov_step_dot (h a List.mem_cons_self) p
    rw [cov_dsym, List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    refine mul_le_mul ?_ h1 (norm_nonneg _) (norm_nonneg _)
    have h3 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -cov_dot p a)
    rw [Real.norm_eq_abs, abs_neg] at h3
    refine le_trans (le_of_eq ?_) (h3.trans h2)
    congr 3; push_cast; ring

/-- The difference of the kernel is at most the integral of the symbol against `|p|^k`. -/
theorem cov_ker_diffs_le (k m2 : ℝ) (q : ℝ[X]) (as : List (Fin 4 → ℤ)) (h : ∀ a ∈ as, cov_IsStep a)
    (x : Fin 4 → ℤ) :
    |cov_diffs as (cov_ker cov_unitZ k m2 q) x| ≤ ((2 * π) ^ 4)⁻¹ *
      ∫ p in cov_box4, |q.eval (cov_sym k m2 p)| * ‖p‖ ^ as.length := by
  have hpi := Real.pi_pos
  rw [← Real.norm_eq_abs, ← Complex.norm_real, cov_ker_diffs, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun p => ?_)
  · have h1 : Continuous fun p => q.eval (cov_sym k m2 p) := q.continuous.comp (cov_sym_cont k m2)
    refine (Continuous.continuousOn (by fun_prop)).integrableOn_compact
      (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := -π) (b := π)) |>.mono_set ?_
    exact Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖cexp (-(cov_dot p x : ℂ) * I)‖ = 1 := by
      rw [← ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    rw [h2, mul_one]
    exact mul_le_mul_of_nonneg_left (cov_dsym_le h p) (abs_nonneg _)

end Rg
