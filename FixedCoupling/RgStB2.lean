import FixedCoupling.RgStA1
import FixedCoupling.RgStB1
/-!
# Package 2, part 2: the heat operator and `F_C[A;A']` for a general positive matrix, in the Taylor norm of a general seminorm
**Contraction bound by interpolation.** `F_{tC}[A;A']` is a polynomial in `t` that vanishes at `t = 0`. If `∫ p(ζ)² dP_C(ζ) ≤ θ ≤ 1`, it is bounded by
`C ‖A‖ ‖A'‖` for `0 ≤ t ≤ 1/θ` (`mom_eDl_T`), so at `t = 1` by `C θ ‖A‖ ‖A'‖`. No expansion in monomials is needed.
* `stB_FC_T`: `‖F_C[A;A']‖ ≤ C θ ‖A‖ ‖A'‖`, for `A`, `A'` of degree `≤ 4`.
* `stB_FC_pol`: degree `≤ 6`.  * `stB_heat_sub`: `‖e^{cΔ}F - F‖ ≤ C θ ‖F‖`.  * `stB_heat_dep`, `stB_FC_dep`, `stB_FC_zero`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

/-! ### Interpolation -/
theorem stB_interp (n : ℕ) (hn : 0 < n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∃ β : Fin (n + 1) → ℝ, (∀ i, |β i| ≤ C * θ) ∧
    ∀ k ≤ n, ∑ i, β i * (((i : ℕ) : ℝ) / n / θ) ^ k = 1 - 0 ^ k := by
  classical
  let v : Fin (n + 1) → ℝ := fun i => ((i : ℕ) : ℝ) / n
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hv : Set.InjOn v (univ : Finset (Fin (n + 1))) := fun a _ b _ h => by
    have h1 : ((a : ℕ) : ℝ) = (b : ℕ) := by simp only [v] at h; field_simp at h; exact h
    exact Fin.ext (by exact_mod_cast h1)
  let l : Fin (n + 1) → Polynomial ℝ := fun i => Lagrange.basis univ v i
  have hb : ∀ i, ∃ C, ∀ θ ∈ Set.Icc (0:ℝ) 1, ‖(l i).divX.eval θ‖ ≤ C := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn (l i).divX.continuous.continuousOn
  choose D hD using hb
  have hD0 : ∀ i, 0 ≤ D i := fun i => (norm_nonneg _).trans (hD i 0 (by simp))
  refine ⟨∑ i, D i, sum_nonneg fun i _ => hD0 i, fun θ h0 h1 => ⟨fun i => θ * (l i).divX.eval θ, fun i => ?_, fun k hk => ?_⟩⟩
  · rw [abs_mul, abs_of_pos h0, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ h0.le
    exact (hD i θ ⟨h0.le, h1⟩).trans (single_le_sum (fun i _ => hD0 i) (mem_univ i))
  · have e : (Polynomial.X : Polynomial ℝ) ^ k = ∑ i, Polynomial.C (v i ^ k) * l i := by
      have := Lagrange.eq_interpolate (s := univ) (v := v) (f := Polynomial.X ^ k) hv (by
        rw [Polynomial.degree_X_pow, card_univ, Fintype.card_fin]; exact_mod_cast Nat.lt_succ_of_le hk)
      rw [Lagrange.interpolate_apply] at this
      simpa using this
    have e2 : ∀ i, θ * (l i).divX.eval θ = (l i).eval θ - (l i).eval 0 := fun i => by
      have := congrArg (Polynomial.eval θ) (Polynomial.divX_mul_X_add (l i))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at this
      rw [Polynomial.coeff_zero_eq_eval_zero] at this
      linarith
    have a := congrArg (Polynomial.eval θ) e
    have b := congrArg (Polynomial.eval 0) e
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at a b
    have hθ : θ ^ k ≠ 0 := by positivity
    calc ∑ i, θ * (l i).divX.eval θ * (((i : ℕ) : ℝ) / n / θ) ^ k
        = (∑ i, v i ^ k * (l i).eval θ - ∑ i, v i ^ k * (l i).eval 0) / θ ^ k := by
          rw [← sum_sub_distrib, sum_div]
          refine sum_congr rfl fun i _ => ?_
          rw [e2, div_pow _ θ]; ring
      _ = (θ ^ k - 0 ^ k) / θ ^ k := by rw [← a, ← b]
      _ = 1 - 0 ^ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · rw [zero_pow hk.ne', sub_zero, sub_zero, div_self hθ]

theorem stB_T_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (p : Seminorm ℝ E) (φ : E) (s : Finset ι) {F : ι → E → ℂ}
    (hF : ∀ m ∈ s, ContDiff ℝ ∞ (F m)) : norm_T p (∑ m ∈ s, F m) φ ≤ ∑ m ∈ s, norm_T p (F m) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact (norm_T_const p (0:ℂ) φ).le.trans (by simp)
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have h2 : ContDiff ℝ ∞ (∑ m ∈ s, F m) := by
      rw [show (∑ m ∈ s, F m) = fun φ => ∑ m ∈ s, F m φ by funext φ; simp]
      exact ContDiff.sum fun m hm => hF m (mem_insert_of_mem hm)
    exact (norm_T_add_le p (hF i (mem_insert_self _ _)) h2 φ).trans (add_le_add le_rfl (ih fun m hm => hF m (mem_insert_of_mem hm)))
theorem stB_T_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Seminorm ℝ E) {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (c : ℂ) (φ : E) :
    norm_T p (c • F) φ = ‖c‖ₑ * norm_T p F φ := sd_T_csmul p hF c φ
theorem stB_T_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Seminorm ℝ E) (φ : E) : norm_T p (0 : E → ℂ) φ = 0 :=
  (norm_T_const p (0 : ℂ) φ).trans (by simp)

section lap
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Matrix V V ℝ}

theorem stB_Dl_add {F G : (V → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) : mom_Dl S (F + G) = mom_Dl S F + mom_Dl S G := by
  funext φ
  simp only [mom_Dl, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [iteratedFDeriv_add_apply (hF.contDiffAt.of_le (mom_le _)) (hG.contDiffAt.of_le (mom_le _)), _root_.add_apply, smul_add]
theorem stB_Dl_smul {F : (V → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) (c : ℝ) : mom_Dl S (c • F) = c • mom_Dl S F := by
  funext φ
  simp only [mom_Dl, Pi.smul_apply, smul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [iteratedFDeriv_const_smul_apply (hF.contDiffAt.of_le (mom_le _)), _root_.smul_apply, smul_comm]
theorem stB_Dl_z : mom_Dl S (0 : (V → ℝ) → ℂ) = 0 := by
  have := stB_Dl_smul (S := S) (F := (0 : (V → ℝ) → ℂ)) contDiff_const 0
  simpa using this
theorem stB_Dl_smooth (hS : S.PosSemidef) {F : (V → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (mom_Dl S F) := by
  have h1 : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 F) := hF.iteratedFDeriv_right (by simp)
  have e : mom_Dl S F = mom_I S 2 ∘ iteratedFDeriv ℝ 2 F := funext fun φ => mom_Dl_eq hS F φ
  rw [e]; exact (mom_I S 2).contDiff.comp h1
theorem stB_Dl_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {F : ι → (V → ℝ) → ℂ} (hF : ∀ i, ContDiff ℝ ∞ (F i)) :
    mom_Dl S (∑ i ∈ s, c i • F i) = ∑ i ∈ s, c i • mom_Dl S (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stB_Dl_z]
  | insert i s hi ih =>
    have hi1 : ContDiff ℝ ∞ (c i • F i) := by
      show ContDiff ℝ ∞ (fun y => c i • F i y)
      exact (hF i).const_smul _
    rw [sum_insert hi, sum_insert hi, stB_Dl_add hi1 ?_, stB_Dl_smul (hF i), ih]
    rw [show (∑ m ∈ s, c m • F m) = fun φ => ∑ m ∈ s, c m • F m φ by funext φ; simp]
    exact ContDiff.sum fun m _ => (hF m).const_smul _
theorem stB_Dl_iter_smooth (hS : S.PosSemidef) {F : (V → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) (a : ℕ) : ContDiff ℝ ∞ ((mom_Dl S)^[a] F) := by
  induction a with
  | zero => exact hF
  | succ a ih => rw [Function.iterate_succ_apply']; exact stB_Dl_smooth hS ih
theorem stB_Dl_iter_sum (hS : S.PosSemidef) {ι : Type*} (s : Finset ι) (c : ι → ℝ) {F : ι → (V → ℝ) → ℂ} (hF : ∀ i, ContDiff ℝ ∞ (F i)) (a : ℕ) :
    (mom_Dl S)^[a] (∑ i ∈ s, c i • F i) = ∑ i ∈ s, c i • (mom_Dl S)^[a] (F i) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, stB_Dl_sum s c fun i => stB_Dl_iter_smooth hS (hF i) a]
    simp only [Function.iterate_succ_apply']
theorem stB_eDl_eq (c : ℝ) (K : ℕ) (F : (V → ℝ) → ℂ) : mom_eDl c S K F = ∑ m ∈ range K, (c ^ m / m.factorial) • (mom_Dl S)^[m] F := by
  funext φ; simp [mom_eDl]
theorem stB_eDl_zero (K : ℕ) (F : (V → ℝ) → ℂ) : mom_eDl 0 S (K + 1) F = F := by
  rw [stB_eDl_eq, sum_range_succ', sum_eq_zero fun m _ => by rw [zero_pow (Nat.succ_ne_zero m)]; simp]; simp
theorem stB_eDl_smooth (hS : S.PosSemidef) {F : (V → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) (c : ℝ) (K : ℕ) : ContDiff ℝ ∞ (mom_eDl c S K F) :=
  ContDiff.sum fun m _ => (stB_Dl_iter_smooth hS hF m).const_smul _
theorem stB_eDl_pol (hS : S.PosSemidef) {F : (V → ℝ) → ℂ} {k : ℕ} (hF : mom_pol k F) (c : ℝ) (K : ℕ) : mom_pol k (mom_eDl c S K F) := by
  rw [stB_eDl_eq]; exact stA_pol_sum _ fun m _ => (mom_Dl_iter_pol hS hF m).smul _

/-! ### The interpolating family -/
/-- `F_{tS}[A;A'] + A A'`. -/
noncomputable def stB_fam (S : Matrix V V ℝ) (A A' : (V → ℝ) → ℂ) (t : ℝ) : (V → ℝ) → ℂ :=
  mom_eDl (t / 2) S 10 (mom_eDl (-(t / 2)) S 10 A * mom_eDl (-(t / 2)) S 10 A')
def stB_I : Finset (ℕ × ℕ × ℕ) := range 10 ×ˢ range 10 ×ˢ range 10
noncomputable def stB_c (i : ℕ × ℕ × ℕ) : ℝ :=
  ((1 / 2) ^ i.1 / i.1.factorial) * ((-(1 / 2)) ^ i.2.1 / i.2.1.factorial) * ((-(1 / 2)) ^ i.2.2 / i.2.2.factorial)
noncomputable def stB_t (S : Matrix V V ℝ) (A A' : (V → ℝ) → ℂ) (i : ℕ × ℕ × ℕ) : (V → ℝ) → ℂ :=
  (mom_Dl S)^[i.1] ((mom_Dl S)^[i.2.1] A * (mom_Dl S)^[i.2.2] A')
theorem stB_fam_eq (hS : S.PosSemidef) {A A' : (V → ℝ) → ℂ} (hA : ContDiff ℝ ∞ A) (hA' : ContDiff ℝ ∞ A') (t : ℝ) :
    stB_fam S A A' t = ∑ i ∈ stB_I, t ^ (i.1 + i.2.1 + i.2.2) • stB_c i • stB_t S A A' i := by
  have e1 : mom_eDl (-(t / 2)) S 10 A * mom_eDl (-(t / 2)) S 10 A' = ∑ i ∈ range 10 ×ˢ range 10,
      ((-(t / 2)) ^ i.1 / i.1.factorial * ((-(t / 2)) ^ i.2 / i.2.factorial)) • ((mom_Dl S)^[i.1] A * (mom_Dl S)^[i.2] A') := by
    rw [stB_eDl_eq, stB_eDl_eq, sum_mul_sum, sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [smul_mul_smul_comm]
  rw [stB_fam, e1, stB_eDl_eq]
  conv_rhs => rw [stB_I, sum_product]
  refine sum_congr rfl fun a _ => ?_
  have hm : ∀ i : ℕ × ℕ, ContDiff ℝ ∞ ((mom_Dl S)^[i.1] A * (mom_Dl S)^[i.2] A') := fun i => (stB_Dl_iter_smooth hS hA i.1).mul (stB_Dl_iter_smooth hS hA' i.2)
  rw [stB_Dl_iter_sum hS _ _ hm, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  simp only [stB_c, neg_div', div_pow, pow_add]
  rw [neg_pow t, neg_pow t]
  simp only [one_pow]
  ring
theorem stB_fam_zero (A A' : (V → ℝ) → ℂ) : stB_fam S A A' 0 = A * A' := by
  simp only [stB_fam, zero_div, neg_zero]; rw [stB_eDl_zero, stB_eDl_zero, stB_eDl_zero]
theorem stB_fam_diff (hS : S.PosSemidef) {A A' : (V → ℝ) → ℂ} (hA : ContDiff ℝ ∞ A) (hA' : ContDiff ℝ ∞ A') :
    stB_fam S A A' 1 - A * A' = ∑ i ∈ stB_I, (1 - 0 ^ (i.1 + i.2.1 + i.2.2) : ℝ) • stB_c i • stB_t S A A' i := by
  rw [← stB_fam_zero (S := S), stB_fam_eq hS hA hA', stB_fam_eq hS hA hA', ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [sub_smul, one_pow]
end lap
end Rg
