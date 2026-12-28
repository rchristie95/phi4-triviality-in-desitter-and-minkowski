import FixedCoupling.RgCov13
/-!
# Package COEF, part 1: the pieces of the covariance as polynomials in `λ`

`crA_Q h f T1 T2` is the polynomial of the piece `T1 < t ≤ T2` (`a_Δ = 0`). Its kernel is `cov_Gam`, its value at `s` is
`(7c)⁻¹ ∫ t P_t(s) dt`. On a torus, sums of products of two pieces are Fourier integrals (`crA_pars`), the sum of one piece is a
value of the polynomial (`crA_sum`).
-/
open MeasureTheory Filter Topology Polynomial Matrix
open scoped Real
namespace Rg
variable {N : ℕ} {h f : ℝ → ℝ}

/-- The polynomial of the piece between `T1` and `T2`. -/
noncomputable def crA_Q (h f : ℝ → ℝ) (T1 T2 : ℝ) : ℝ[X] :=
  C (7 * cov_c f)⁻¹ * ∑ i ∈ cov_S ⌈T2⌉₊, C (∫ t in Set.Ioc T1 T2, cov_conv h h (i / t)) * cov_T i

lemma crA_Q_deg (h f : ℝ → ℝ) {T1 T2 : ℝ} (hT : 0 ≤ T2) : ((crA_Q h f T1 T2).natDegree : ℝ) ≤ T2 := by
  have h1 : (crA_Q h f T1 T2).natDegree ≤ ⌈T2⌉₊ - 1 := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
    have h2 := cov_mem_S.1 hk
    rw [cov_K, Nat.ceil_natCast] at h2
    exact (natDegree_C_mul_le _ _).trans ((cov_T_deg k).trans h2)
  have h3 := Nat.ceil_lt_add_one hT
  by_cases h0 : ⌈T2⌉₊ = 0
  · have : (crA_Q h f T1 T2).natDegree = 0 := by omega
    rw [this]; simpa using hT
  · have h4 : (crA_Q h f T1 T2).natDegree + 1 ≤ ⌈T2⌉₊ := by omega
    have h5 : ((crA_Q h f T1 T2).natDegree : ℝ) + 1 ≤ ⌈T2⌉₊ := by exact_mod_cast h4
    linarith

section grp
variable {G : Type*} [AddCommGroup G] {ι : Type*} [Fintype ι]
lemma crA_Q_ker (H : cov_Cut N h f) (e : ι → G) (a : ℝ) {T1 T2 : ℝ} (hT : 0 ≤ T1) (x : G) :
    cov_Gam h f e 0 a T1 T2 x = cov_ker e (1/7) a (crA_Q h f T1 T2) x := by
  rw [cov_Gam_sum H e 0 a hT x, cov_ker, crA_Q, ← smul_eq_C_mul, map_smul, AddMonoidAlgebra.coeff_smul, _root_.smul_apply,
    smul_eq_mul, map_sum, AddMonoidAlgebra.coeff_sum, sum_apply, add_zero, mul_one, div_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_C_mul, map_smul, AddMonoidAlgebra.coeff_smul, _root_.smul_apply, smul_eq_mul, cov_ker]
end grp

lemma crA_tP (H : cov_Cut N h f) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : t ≤ n) (s : ℝ) :
    t * (cov_P h t).eval s = ∑ i ∈ cov_S n, cov_conv h h (i / t) * (cov_T i).eval s := by
  have hsub : cov_S t ⊆ cov_S n := fun i hi => by
    rw [cov_mem_S] at hi ⊢
    exact hi.trans (Nat.sub_le_sub_right (Nat.ceil_mono hn) 1)
  rw [← Finset.sum_subset hsub, cov_P, eval_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C]; field_simp
  · intro i _ hi
    rw [H.conv_supp, zero_mul]
    rw [abs_div, abs_of_pos ht, le_div_iff₀ ht, one_mul]
    exact cov_notMem_S ht hi

lemma crA_tP_int (H : cov_Cut N h f) {T1 T2 : ℝ} (hT : 0 ≤ T1) (s : ℝ) :
    IntegrableOn (fun t => t * (cov_P h t).eval s) (Set.Ioc T1 T2) := by
  refine IntegrableOn.congr_fun ?_ (fun t ht =>
    (crA_tP H (lt_of_le_of_lt hT ht.1) (ht.2.trans (Nat.le_ceil T2)) s).symm) measurableSet_Ioc
  exact integrable_finsetSum _ fun i _ => (cov_conv_int H i).mul_const _

/-- The value of the polynomial. -/
lemma crA_Q_eval (H : cov_Cut N h f) {T1 T2 : ℝ} (hT : 0 ≤ T1) (s : ℝ) :
    (crA_Q h f T1 T2).eval s = (7 * cov_c f)⁻¹ * ∫ t in Set.Ioc T1 T2, t * (cov_P h t).eval s := by
  rw [crA_Q, eval_mul, eval_C, eval_finsetSum]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioc fun t ht =>
    crA_tP H (lt_of_le_of_lt hT ht.1) (ht.2.trans (Nat.le_ceil T2)) s,
    integral_finsetSum _ fun i _ => (cov_conv_int H i).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C]; exact (integral_mul_const _ _).symm

/-! ### Sums on the torus -/
section tor
variable {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] {ι : Type*} [Fintype ι]

lemma crA_ker_neg (e : ι → V) (k m2 : ℝ) (p : ℝ[X]) (x : V) : cov_ker e k m2 p (-x) = cov_ker e k m2 p x :=
  cov_ker_iso (AddEquiv.neg V) e (Equiv.refl ι) (fun i => Or.inr (by simp)) k m2 p x

/-- The sum of a product is the kernel of the product at zero. -/
lemma crA_conv (e : ι → V) (k m2 : ℝ) (p q : ℝ[X]) :
    ∑ x, cov_ker e k m2 p x * cov_ker e k m2 q x = cov_ker e k m2 (p * q) 0 := by
  have h1 := cov_aeval_ker e k m2 (p * q) 0 0
  rw [sub_zero, map_mul, Matrix.mul_apply] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cov_aeval_ker, cov_aeval_ker, sub_zero, zero_sub, crA_ker_neg]

/-- The sum of a kernel is the value of the polynomial at the symbol of the constants. -/
lemma crA_sum (e : ι → V) (k m2 : ℝ) (p : ℝ[X]) : ∑ x, cov_ker e k m2 p x = p.eval (k * m2) := by
  have h0 : cov_lam e k m2 *ᵥ (fun _ => (1:ℝ)) = fun _ => k * m2 := by
    funext x
    rw [cov_lam, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.add_apply,
      cov_lap_mulVec]
    norm_num
  have h1 : ∀ n : ℕ, (cov_lam e k m2 ^ n) *ᵥ (fun _ => (1:ℝ)) = fun _ => (k * m2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h0, show (fun _ : V => k * m2) = (k * m2) • fun _ => (1:ℝ) by funext; simp,
        Matrix.mulVec_smul, ih]
      funext x; simp [pow_succ, mul_comm]
  have h2 : (aeval (cov_lam e k m2) p) *ᵥ (fun _ => (1:ℝ)) = fun _ => p.eval (k * m2) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq]; funext; simp
    | monomial n a =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec, h1]
      funext; simp
  have h3 := congrFun h2 0
  rw [Matrix.mulVec, dotProduct] at h3
  rw [← h3]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cov_aeval_ker, sub_zero, mul_one]
end tor

/-- **Parseval on the torus**, for polynomials of small degree. -/
lemma crA_pars (n : ℕ) [NeZero n] (m2 : ℝ) (p q : ℝ[X]) (hd : 2 * (p.natDegree + q.natDegree) < n) :
    ∑ x, cov_ker (cov_unit n) (1/7) m2 p x * cov_ker (cov_unit n) (1/7) m2 q x =
      ((2 * π) ^ 4)⁻¹ * ∫ s in cov_box4, p.eval (cov_sym (1/7) m2 s) * q.eval (cov_sym (1/7) m2 s) := by
  have h1 := cov_ker_torus n (1/7) m2 (p * q) (lt_of_le_of_lt (Nat.mul_le_mul_left 2 natDegree_mul_le) hd) 0
    (fun i => by simpa using NeZero.pos n)
  rw [map_zero] at h1
  rw [crA_conv, h1, cov_ker_cos]
  simp [cov_dot]

end Rg
