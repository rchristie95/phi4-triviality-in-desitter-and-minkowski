module

public import DSTriviality.UrsRad

/-!
# The value of the series at a source

`evp h`: put numbers `h x` for the source variables.  `val`: the sum of the coefficients, for absolutely convergent series (`AS`).
`nn_val`: a series with nonnegative coefficients that converges at `y ≥ 0` converges at all `h` with `|h| ≤ y`, and is there at most its value at `y`.
`br_val`: the values of the generating functions.  `Iv_AS`: the inverse of the generating function converges at `y` if the characteristic function is positive on the segment from `0` to `y`.
-/

@[expose] public section

open Finset Filter Topology
open scoped ComplexOrder

set_option linter.unusedSectionVars false

namespace DSTriviality.Urs

open Current (sg)

variable {V : Type} [Fintype V] [DecidableEq V]

local notation "Rr" => PowerSeries (MvPolynomial V ℂ)

/-- Numbers for the source variables. -/
noncomputable def evp (h : V → ℂ) : Rr →+* PowerSeries ℂ := PowerSeries.map (MvPolynomial.eval h)

lemma coeff_evp (h : V → ℂ) (f : Rr) (n : ℕ) : PowerSeries.coeff n (evp h f) = MvPolynomial.eval h (PowerSeries.coeff n f) := PowerSeries.coeff_map _ _ _

/-- Absolute convergence. -/
def AS (f : PowerSeries ℂ) : Prop := Summable fun n => ‖PowerSeries.coeff n f‖

/-- The sum of the coefficients. -/
noncomputable def val (f : PowerSeries ℂ) : ℂ := ∑' n, PowerSeries.coeff n f

section val
variable {f g : PowerSeries ℂ}

lemma AS.sm (hf : AS f) : Summable fun n => PowerSeries.coeff n f := Summable.of_norm hf

lemma AS.mul (hf : AS f) (hg : AS g) : AS (f * g) := by
  have := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  unfold AS; simpa only [PowerSeries.coeff_mul] using this

lemma val_mul (hf : AS f) (hg : AS g) : val (f * g) = val f * val g := by
  unfold val; rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  exact tsum_congr fun n => PowerSeries.coeff_mul _ _ _

lemma AS.add (hf : AS f) (hg : AS g) : AS (f + g) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (Summable.add hf hg)
  rw [map_add]; exact norm_add_le _ _

lemma val_add (hf : AS f) (hg : AS g) : val (f + g) = val f + val g := by
  unfold val; rw [← hf.sm.tsum_add hg.sm]; exact tsum_congr fun n => map_add _ _ _

lemma AS.neg (hf : AS f) : AS (-f) := by unfold AS at *; simpa only [map_neg, norm_neg] using hf

lemma val_neg (f : PowerSeries ℂ) : val (-f) = -val f := by unfold val; rw [← tsum_neg]; exact tsum_congr fun n => map_neg _ _

lemma AS.sub (hf : AS f) (hg : AS g) : AS (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma val_sub (hf : AS f) (hg : AS g) : val (f - g) = val f - val g := by rw [sub_eq_add_neg, val_add hf hg.neg, val_neg, ← sub_eq_add_neg]

lemma hs_C (a : ℂ) : HasSum (fun n => PowerSeries.coeff n (PowerSeries.C a : PowerSeries ℂ)) a := by
  have := hasSum_ite_eq (0 : ℕ) a
  simpa only [PowerSeries.coeff_C] using this

lemma AS_C (a : ℂ) : AS (PowerSeries.C a) := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  rw [PowerSeries.coeff_C, ite_eq_right (by simpa using hn), norm_zero]

lemma val_C (a : ℂ) : val (PowerSeries.C a) = a := (hs_C a).tsum_eq

lemma AS_X : AS PowerSeries.X := by
  refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
  rw [PowerSeries.coeff_X, ite_eq_right (by simpa using hn), norm_zero]

lemma val_X : val PowerSeries.X = 1 := by
  unfold val; simp only [PowerSeries.coeff_X]; exact tsum_ite_eq 1 fun _ => (1 : ℂ)

lemma AS_one : AS 1 := by have := AS_C 1; rwa [map_one] at this
lemma val_one : val 1 = 1 := by have := val_C 1; rwa [map_one] at this

lemma AS_sum {α : Type*} (t : Finset α) {F : α → PowerSeries ℂ} (h : ∀ a ∈ t, AS (F a)) : AS (∑ a ∈ t, F a) ∧ val (∑ a ∈ t, F a) = ∑ a ∈ t, val (F a) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; have := AS_C 0; have k := val_C 0; rw [map_zero] at this k; exact ⟨this, k⟩
  | insert a t ha ih =>
    obtain ⟨i1, i2⟩ := ih fun b hb => h b (mem_insert_of_mem hb)
    rw [sum_insert ha, sum_insert ha, val_add (h a (mem_insert_self _ _)) i1, i2]
    exact ⟨(h a (mem_insert_self _ _)).add i1, rfl⟩

end val

/-! ### Nonnegative coefficients -/

/-- All coefficients are nonnegative. -/
def Po (f : Rr) : Prop := ∀ n, Nn0 (PowerSeries.coeff n f)

lemma Po.T {f : Rr} (h : Po f) (n : ℕ) : Tn n f := fun k _ => h k
lemma Po.of {f : Rr} (h : ∀ n, Tn n f) : Po f := fun n => h n n le_rfl
lemma Po.add {f g : Rr} (hf : Po f) (hg : Po g) : Po (f + g) := .of fun n => (hf.T n).add (hg.T n)
lemma Po.mul {f g : Rr} (hf : Po f) (hg : Po g) : Po (f * g) := .of fun n => (hf.T n).mul (hg.T n)
lemma Po.kk {f : Rr} (hf : Po f) {a : ℝ} (h : 0 ≤ a) : Po (kk (a : ℂ) * f) := .of fun n => (hf.T n).kk h

lemma nn_eval {p : MvPolynomial V ℂ} (hp : Nn0 p) {h : V → ℂ} {y : V → ℝ} (hy : ∀ x, ‖h x‖ ≤ y x) :
    ‖MvPolynomial.eval h p‖ ≤ ‖MvPolynomial.eval (fun x => (y x : ℂ)) p‖ ∧ MvPolynomial.eval (fun x => (y x : ℂ)) p = ((‖MvPolynomial.eval (fun x => (y x : ℂ)) p‖ : ℝ) : ℂ) := by
  have y0 : ∀ x, 0 ≤ y x := fun x => (norm_nonneg _).trans (hy x)
  have re : ∀ d, p.coeff d = ((‖p.coeff d‖ : ℝ) : ℂ) := fun d => (Complex.norm_of_nonneg' (hp d)).symm
  have e : MvPolynomial.eval (fun x => (y x : ℂ)) p = ((∑ d ∈ p.support, ‖p.coeff d‖ * ∏ i, y i ^ d i : ℝ) : ℂ) := by
    rw [MvPolynomial.eval_eq', Complex.ofReal_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [Complex.ofReal_mul, ← re, Complex.ofReal_prod]
    simp only [Complex.ofReal_pow]
  have nn : 0 ≤ ∑ d ∈ p.support, ‖p.coeff d‖ * ∏ i, y i ^ d i := sum_nonneg fun d _ => mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ => pow_nonneg (y0 i) _)
  have n : ‖MvPolynomial.eval (fun x => (y x : ℂ)) p‖ = ∑ d ∈ p.support, ‖p.coeff d‖ * ∏ i, y i ^ d i := by rw [e, Complex.norm_real, Real.norm_of_nonneg nn]
  refine ⟨?_, by rw [n]; exact e⟩
  rw [n, MvPolynomial.eval_eq']
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  rw [norm_mul, norm_prod]
  gcongr with i
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _

/-- The real source `y` as complex numbers. -/
noncomputable def cy (y : V → ℝ) : V → ℂ := fun x => (y x : ℂ)

/-- **Domination.** -/
lemma nn_val {f : Rr} (hf : Po f) {h : V → ℂ} {y : V → ℝ} (hy : ∀ x, ‖h x‖ ≤ y x) (as : AS (evp (cy y) f)) :
    AS (evp h f) ∧ ‖val (evp h f)‖ ≤ ‖val (evp (cy y) f)‖ ∧ val (evp (cy y) f) = ((‖val (evp (cy y) f)‖ : ℝ) : ℂ) := by
  have k := fun n => nn_eval (hf n) hy
  have b : ∀ n, ‖PowerSeries.coeff n (evp h f)‖ ≤ ‖PowerSeries.coeff n (evp (cy y) f)‖ := fun n => by rw [coeff_evp, coeff_evp]; exact (k n).1
  have e : val (evp (cy y) f) = ((∑' n, ‖PowerSeries.coeff n (evp (cy y) f)‖ : ℝ) : ℂ) := by
    unfold val; rw [Complex.ofReal_tsum]
    exact tsum_congr fun n => by rw [coeff_evp]; exact (k n).2
  have n : ‖val (evp (cy y) f)‖ = ∑' n, ‖PowerSeries.coeff n (evp (cy y) f)‖ := by rw [e, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  have a : AS (evp h f) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b as
  refine ⟨a, ?_, by rw [n]; exact e⟩
  rw [n]
  exact (norm_tsum_le_tsum_norm a).trans (a.tsum_le_tsum b as)

/-- A smaller series with nonnegative coefficients converges too. -/
lemma nn_cmp {f g : Rr} (hf : Po f) (hg : Po (g - f)) {y : V → ℝ} (y0 : ∀ x, 0 ≤ y x) (as : AS (evp (cy y) g)) : AS (evp (cy y) f) := by
  have hy : ∀ x, ‖cy y x‖ ≤ y x := fun x => by unfold cy; rw [Complex.norm_real, Real.norm_of_nonneg (y0 x)]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) as
  have a := (nn_eval (hf n) hy).2
  have b := (nn_eval (hg n) hy).2
  rw [map_sub, map_sub] at b
  rw [coeff_evp, coeff_evp]
  have c : MvPolynomial.eval (cy y) (PowerSeries.coeff n g) = ((‖MvPolynomial.eval (fun x => (y x : ℂ)) (PowerSeries.coeff n f)‖ + ‖MvPolynomial.eval (fun x => (y x : ℂ)) (PowerSeries.coeff n g) - MvPolynomial.eval (fun x => (y x : ℂ)) (PowerSeries.coeff n f)‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, ← a, ← b]; unfold cy; ring
  rw [c, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact le_add_of_nonneg_right (norm_nonneg _)

/-! ### The generating functions -/

/-- `i ∑ h σ`. -/
noncomputable def sr (h : V → ℂ) (s : V → ZMod 2) : ℂ := ∑ x, Complex.I * (sg (s x) : ℂ) * h x

lemma eval_src (h : V → ℂ) (s : V → ZMod 2) : MvPolynomial.eval h (src univ s) = sr h s := by
  unfold src sr; rw [map_sum]; exact sum_congr rfl fun x _ => by rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

lemma coeff_ex (h : V → ℂ) (s : V → ZMod 2) (n : ℕ) : PowerSeries.coeff n (evp h (Ex (src univ s))) = sr h s ^ n / (n.factorial : ℂ) := by
  rw [coeff_evp]; unfold Ex
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_mul, map_pow, eval_src, IsScalarTower.algebraMap_apply ℚ ℂ (MvPolynomial V ℂ)]
  have : MvPolynomial.eval h (algebraMap ℂ (MvPolynomial V ℂ) (algebraMap ℚ ℂ (1 / (n.factorial : ℚ)))) = 1 / (n.factorial : ℂ) := by
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]; simp
  rw [this]; ring

lemma evp_kk (h : V → ℂ) (a : ℂ) : evp h (kk a) = PowerSeries.C a := by
  change PowerSeries.map _ (PowerSeries.C (MvPolynomial.C a)) = _
  rw [PowerSeries.map_C, MvPolynomial.eval_C]

lemma ex_AS (h : V → ℂ) (s : V → ZMod 2) : AS (evp h (Ex (src univ s))) ∧ val (evp h (Ex (src univ s))) = Complex.exp (sr h s) := by
  constructor
  · unfold AS; simp only [coeff_ex]
    exact NormedSpace.norm_expSeries_div_summable (sr h s)
  · unfold val; simp only [coeff_ex]
    rw [Complex.exp_eq_exp_ℂ]; exact (NormedSpace.expSeries_div_hasSum_exp (sr h s)).tsum_eq

/-- The sum with the source `h`. -/
noncomputable def Bv (J : V → V → ℝ) (f : (V → ZMod 2) → ℝ) (h : V → ℂ) : ℂ := ∑ s, ((f s * wt J univ s : ℝ) : ℂ) * Complex.exp (sr h s)

lemma br_val (J : V → V → ℝ) (f : (V → ZMod 2) → ℝ) (h : V → ℂ) : AS (evp h (br J univ f)) ∧ val (evp h (br J univ f)) = Bv J f h := by
  unfold br Bv
  rw [map_sum]
  have a : ∀ s ∈ (univ : Finset (V → ZMod 2)), AS (evp h (kk ((f s * wt J univ s : ℝ) : ℂ) * Ex (src univ s))) := fun s _ => by rw [map_mul, evp_kk]; exact (AS_C _).mul (ex_AS h s).1
  refine ⟨(AS_sum _ a).1, ?_⟩
  rw [(AS_sum _ a).2]
  exact sum_congr rfl fun s _ => by rw [map_mul, evp_kk, val_mul (AS_C _) (ex_AS h s).1, val_C, (ex_AS h s).2]

/-- The characteristic function along a ray. -/
noncomputable def ray (J : V → V → ℝ) (y : V → ℝ) (z : ℂ) : ℂ := ∑ s, ((1 * wt J univ s : ℝ) : ℂ) * Complex.exp (sr (cy y) s * z)

lemma ray_diff (J : V → V → ℝ) (y : V → ℝ) : Differentiable ℂ (ray J y) := by unfold ray; fun_prop

lemma ray_tay (J : V → V → ℝ) (y : V → ℝ) : tay (ray J y) = evp (cy y) (Ph J univ) := by
  ext n
  unfold Ph br tay ray
  rw [PowerSeries.coeff_mk, map_sum, map_sum, iteratedDeriv_fun_sum fun s _ => by fun_prop, sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [map_mul, evp_kk, PowerSeries.coeff_C_mul, coeff_ex, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
  simp [mul_div_assoc]

lemma sr_smul (y : V → ℝ) (t : ℝ) (s : V → ZMod 2) : sr (cy fun x => t * y x) s = sr (cy y) s * t := by
  unfold sr cy; rw [sum_mul]; exact sum_congr rfl fun x _ => by push_cast; ring

variable {J J' : V → V → ℝ}

lemma Lq_Po (J0 : ∀ x y, 0 ≤ J x y) (v : V) : Po (Lq J univ v) := fun n => (ursell_all n J0 (fun _ _ => le_rfl) univ v).1
lemma Ld_Po (J0 : ∀ x y, 0 ≤ J x y) (hJ : ∀ x y, J x y ≤ J' x y) (v : V) : Po (Lq J' univ v - Lq J univ v) := fun n => (ursell_all n J0 hJ univ v).2

lemma Iv_Po (J0 : ∀ x y, 0 ≤ J x y) : Po (Iv J univ) := .of fun n => Tn.of_log (g := fun v => Lq J univ v) (Dv_Iv J univ) (fun v => (Lq_Po J0 v).T n) (fun v => Lq_c0 v) fun k => by
  rw [ep_Iv]; exact C_nonneg (inv_nonneg.2 (br0_pos J univ).le) k

/-- **The inverse converges.** -/
theorem Iv_AS (J0 : ∀ x y, 0 ≤ J x y) {y : V → ℝ} (y0 : ∀ x, 0 ≤ y x) {m : ℝ} (m0 : 0 < m) (hm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ r : ℝ, m ≤ r ∧ Bv J (fun _ => 1) (cy fun x => t * y x) = r) :
    AS (evp (cy y) (Iv J univ)) := by
  have hy : ∀ x, ‖cy y x‖ ≤ y x := fun x => by unfold cy; rw [Complex.norm_real, Real.norm_of_nonneg (y0 x)]
  refine inv_sum (ray_diff J y) ?_ (fun n => ?_) m0 fun t t0 t1 => ?_
  · rw [ray_tay, ← map_mul, Ph_Iv, map_one]
  · rw [coeff_evp, show MvPolynomial.eval (cy y) (PowerSeries.coeff n (Iv J univ)) = _ from (nn_eval (Iv_Po J0 n) hy).2]
    exact Complex.zero_le_real.2 (norm_nonneg _)
  · obtain ⟨r, h1, h2⟩ := hm t t0 t1
    refine ⟨r, h1, ?_⟩
    rw [← h2]; unfold ray Bv
    exact sum_congr rfl fun s _ => by rw [sr_smul]

end DSTriviality.Urs
