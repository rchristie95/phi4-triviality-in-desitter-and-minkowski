module

public import DSTriviality.SrcState

/-!
# Griffiths' inequalities and the GHS inequality in a source

* `two_pos`: polynomials with non-negative coefficients in the sums and differences of two independent copies have non-negative mean.
  Hence the means and the covariances of the spins are non-negative, and the means increase with the source and the couplings.
* `ghs_three`: the third cumulants `⟨φ_x φ_y φ_z⟩ᵀ` are not positive (Griffiths, Hurst and Sherman), for single-site laws with the property `Four`.
  The proof is the one of Ellis and Monroe with four copies.
* `ghs_cov`: hence each covariance decreases when the source increases.
* `four_phi4`, `four_ising`: `φ⁴` laws and Ising spins have the property `Four`.
-/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Two copies -/

/-- The size of a pair of configurations. -/
def N2 (e : (ι → ℝ) × (ι → ℝ)) : ℝ := 1 + (nsq e.1 + nsq e.2)

lemma N2_nn (e : (ι → ℝ) × (ι → ℝ)) : 0 ≤ N2 e := by unfold N2; have := nsq_nonneg e.1; have := nsq_nonneg e.2; positivity

lemma N2_gauss {μ ν : Measure (ι → ℝ)} [SFinite μ] [SFinite ν] (hμ : ∀ c : ℝ, Integrable (fun φ => exp (c * nsq φ)) μ) (hν : ∀ c : ℝ, Integrable (fun φ => exp (c * nsq φ)) ν)
    (c : ℝ) : Integrable (fun e => exp (c * N2 e)) (μ.prod ν) :=
  (((hμ c).mul_prod (hν c)).const_mul (exp c)).congr (ae_of_all _ fun e => by simp only [N2, mul_add, mul_one, exp_add])

lemma tm_fst {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) : Tm (N2 (ι := ι)) fun e => f e.1 := by
  obtain ⟨m, C, c, C0, c0, h⟩ := hf
  refine ⟨m.comp measurable_fst, C, c, C0, c0, fun e => (h e.1).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ c0)) C0)⟩
  unfold N2; linarith [nsq_nonneg e.2]

lemma tm_snd {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) : Tm (N2 (ι := ι)) fun e => f e.2 := by
  obtain ⟨m, C, c, C0, c0, h⟩ := hf
  refine ⟨m.comp measurable_snd, C, c, C0, c0, fun e => (h e.2).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ c0)) C0)⟩
  unfold N2; linarith [nsq_nonneg e.1]

lemma tm_sub {E : Type*} [MeasurableSpace E] {N : E → ℝ} (hN : ∀ e, 0 ≤ N e) {f g : E → ℝ} (hf : Tm N f) (hg : Tm N g) : Tm N fun e => f e - g e := by
  simpa [sub_eq_add_neg] using Tm.add hN hf ((Tm.const (-1)).mul hg)

lemma tm_sd (k : ι × Fin 2) : Tm (N2 (ι := ι)) (sd k) := by
  unfold sd
  split_ifs
  · exact Tm.add N2_nn (tm_fst (tm_coord _)) (tm_snd (tm_coord _))
  · exact tm_sub N2_nn (tm_fst (tm_coord _)) (tm_snd (tm_coord _))

lemma sd_mom {ρ : Measure ℝ} (hρ : Law ρ) (a : ι × Fin 2 → ℕ) : 0 ≤ ∫ e, ∏ k, sd k e ^ a k ∂(free ι ρ).prod (free ι ρ) := by
  have := hρ.fin
  have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => ρ) (fun _ => ρ)
  rw [← mp.integral_comp' (f := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι)]
  have e1 : ∀ g : ι → ℝ × ℝ, ∏ k, sd k (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι g) ^ a k
      = ∏ i, (((g i).1 + (g i).2) ^ a (i, 0) * ((g i).1 - (g i).2) ^ a (i, 1)) := fun g => by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  simp only [e1]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (f := fun i (e : ℝ × ℝ) => (e.1 + e.2) ^ a (i, 0) * (e.1 - e.2) ^ a (i, 1))]
  exact Finset.prod_nonneg fun i _ => same_moments hρ _ _

/-- **Positivity for two copies**, the first with the larger couplings and the larger source. -/
theorem two_pos {ρ : Measure ℝ} (hρ : Law ρ) {K K' : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ K' x y) (hK : ∀ x y, K' x y ≤ K x y) {h h' : ι → ℝ} (n0 : ∀ x, 0 ≤ h' x)
    (hh : ∀ x, h' x ≤ h x) {q : (ι × Fin 2 → ℝ) → ℝ} (hq : Pos q) : 0 ≤ ∫ e, q (fun k => sd k e) ∂(st ρ K h).prod (st ρ K' h') := by
  obtain ⟨C, C0, hC⟩ := shift_nonneg h0
  rw [st_shift hρ C K, st_shift hρ C K']
  have hs := sh_law hρ C
  have p0 := hC C le_rfl
  have p1 : ∀ x y, (K' + (2 * C) • (1 : Matrix ι ι ℝ)) x y ≤ (K + (2 * C) • (1 : Matrix ι ι ℝ)) x y := fun x y => by
    simp only [Matrix.add_apply]; linarith [hK x y]
  generalize K' + (2 * C) • (1 : Matrix ι ι ℝ) = J' at p0 p1 ⊢
  generalize K + (2 * C) • (1 : Matrix ι ι ℝ) = J at p1 ⊢
  generalize sh C ρ = ν at hs ⊢
  have := hs.fin
  unfold st
  rw [tilted_prod (f := fun φ => pair J φ + lin h φ) (g := fun φ => pair J' φ + lin h' φ) ((measurable_pair _).add (lin_meas h)) ((measurable_pair _).add (lin_meas h'))]
  refine integral_tilted_nonneg ?_
  set p : (ι × Fin 2 → ℝ) → ℝ := fun X => 1 / 8 * ∑ x, ∑ y, ((J x y + J' x y) * (X (x, 0) * X (y, 0) + X (x, 1) * X (y, 1))
      + (J x y - J' x y) * (X (x, 0) * X (y, 1) + X (x, 1) * X (y, 0))) + 1 / 2 * ∑ x, ((h x + h' x) * X (x, 0) + (h x - h' x) * X (x, 1)) with hpd
  have hp : Pos p := ((Pos.const (by norm_num)).mul (.sum _ fun x => .sum _ fun y =>
    ((Pos.const (add_nonneg ((p0 x y).trans (p1 x y)) (p0 x y))).mul
        (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _)))).add
      ((Pos.const (sub_nonneg.2 (p1 x y))).mul (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _)))))).add
    ((Pos.const (by norm_num)).mul (.sum _ fun x => ((Pos.const (add_nonneg ((n0 x).trans (hh x)) (n0 x))).mul (.coord _)).add ((Pos.const (sub_nonneg.2 (hh x))).mul (.coord _))))
  have pe : ∀ e : (ι → ℝ) × (ι → ℝ), p (fun k => sd k e) = pair J e.1 + lin h e.1 + (pair J' e.2 + lin h' e.2) := fun e => by
    have h1 : 1 / 2 * ∑ x, ((h x + h' x) * sd (x, 0) e + (h x - h' x) * sd (x, 1) e) = lin h e.1 + lin h' e.2 := by
      unfold lin
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [sd, ite_true, one_ne_zero, ite_false]; ring
    rw [hpd]; dsimp only
    rw [h1, ← pair_sd J J' e]; ring
  have key := moments_exp_nonneg (m := (free ι ν).prod (free ι ν)) N2_nn (N2_gauss (nsq_int hs) (nsq_int hs)) tm_sd (sd_mom hs) hq hp
    (c := (∑ i, ∑ j, |J i j|) + (∑ i, |h i|) + ((∑ i, ∑ j, |J' i j|) + ∑ i, |h' i|)) (by positivity) fun e => by
    rw [pe]
    have a1 := pair_bound J e.1
    have a2 := pair_bound J' e.2
    have a3 := lin_le h e.1
    have a4 := lin_le h' e.2
    have n1 := nsq_nonneg e.1
    have n2 := nsq_nonneg e.2
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
    unfold N2
    set A := ∑ i, ∑ j, |J i j|
    set A' := ∑ i, ∑ j, |J' i j|
    set B := ∑ i, |h i|
    set B' := ∑ i, |h' i|
    have b1 : A * nsq e.1 ≤ A * (1 + (nsq e.1 + nsq e.2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have b2 : A' * nsq e.2 ≤ A' * (1 + (nsq e.1 + nsq e.2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have b3 : B * (1 + nsq e.1) ≤ B * (1 + (nsq e.1 + nsq e.2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have b4 : B' * (1 + nsq e.2) ≤ B' * (1 + (nsq e.1 + nsq e.2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  simpa only [pe] using key

/-! ## Expectations over independent copies -/

/-- Integrals of sums of products. -/
lemma bil {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν] {n : ℕ} {f : Fin n → E → ℝ} {g : Fin n → F → ℝ}
    (hf : ∀ a, Integrable (f a) μ) (hg : ∀ a, Integrable (g a) ν) : ∫ e, ∑ a, f a e.1 * g a e.2 ∂μ.prod ν = ∑ a, (∫ x, f a x ∂μ) * ∫ y, g a y ∂ν := by
  rw [integral_finsetSum _ fun a _ => (hf a).mul_prod (hg a)]
  exact Finset.sum_congr rfl fun a _ => integral_prod_mul (f a) (g a)

section copies
variable {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν] (hν : ∀ c : ℝ, Integrable (fun φ => exp (c * nsq φ)) ν)
include hν

lemma mean_sum (x : ι) : ∫ e, sd (x, 0) e ∂ν.prod ν = 2 * ∫ φ, φ x ∂ν := by
  have i1 := fun x : ι => Tm.int hν (tm_coord x)
  have := bil (μ := ν) (ν := ν) (f := ![fun φ => φ x, fun _ => 1]) (g := ![fun _ => 1, fun φ => φ x])
    (by intro a; fin_cases a; exacts [i1 x, integrable_const _]) (by intro a; fin_cases a; exacts [integrable_const _, i1 x])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul, integral_const, probReal_univ, smul_eq_mul] at this
  simp only [sd, ite_true]
  rw [this]; ring

lemma mean_diff (x : ι) : ∫ e, sd (x, 1) e ∂ν.prod ν = 0 := by
  have i1 := fun x : ι => Tm.int hν (tm_coord x)
  have := bil (μ := ν) (ν := ν) (f := ![fun φ => φ x, fun _ => -1]) (g := ![fun _ => 1, fun φ => φ x])
    (by intro a; fin_cases a; exacts [i1 x, integrable_const _]) (by intro a; fin_cases a; exacts [integrable_const _, i1 x])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, neg_mul, one_mul, integral_const, probReal_univ, smul_eq_mul] at this
  simp only [sd, one_ne_zero, ite_false, sub_eq_add_neg]
  rw [this]; ring

lemma mean_sd (x y : ι) : ∫ e, sd (x, 0) e * sd (y, 1) e ∂ν.prod ν = 0 := by
  have i1 := fun x : ι => Tm.int hν (tm_coord x)
  have i2 := fun x y : ι => Tm.int hν ((tm_coord x).mul (tm_coord y))
  have := bil (μ := ν) (ν := ν) (f := ![fun φ => φ x * φ y, fun φ => -φ x, fun φ => φ y, fun _ => -1]) (g := ![fun _ => 1, fun φ => φ y, fun φ => φ x, fun φ => φ x * φ y])
    (by intro a; fin_cases a; exacts [i2 x y, (i1 x).neg, i1 y, integrable_const _]) (by intro a; fin_cases a; exacts [integrable_const _, i1 y, i1 x, i2 x y])
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, integral_const, probReal_univ, smul_eq_mul, integral_neg] at this
  simp only [sd, ite_true, one_ne_zero, ite_false]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun e => ?_)) (this.trans ?_)
  · simp only; ring
  · ring

lemma mean_dd (y z : ι) : ∫ e, sd (y, 1) e * sd (z, 1) e ∂ν.prod ν = 2 * (∫ φ, φ y * φ z ∂ν - (∫ φ, φ y ∂ν) * ∫ φ, φ z ∂ν) := by
  have i1 := fun x : ι => Tm.int hν (tm_coord x)
  have i2 := fun x y : ι => Tm.int hν ((tm_coord x).mul (tm_coord y))
  have := bil (μ := ν) (ν := ν) (f := ![fun φ => φ y * φ z, fun φ => -φ y, fun φ => -φ z, fun _ => 1]) (g := ![fun _ => 1, fun φ => φ z, fun φ => φ y, fun φ => φ y * φ z])
    (by intro a; fin_cases a; exacts [i2 y z, (i1 y).neg, (i1 z).neg, integrable_const _]) (by intro a; fin_cases a; exacts [integrable_const _, i1 z, i1 y, i2 y z])
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, integral_const, probReal_univ, smul_eq_mul, integral_neg] at this
  simp only [sd, one_ne_zero, ite_false]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun e => ?_)) (this.trans ?_)
  · simp only; ring
  · ring

lemma mean_sdd (x y z : ι) : ∫ e, sd (x, 0) e * (sd (y, 1) e * sd (z, 1) e) ∂ν.prod ν
    = 2 * (∫ φ, φ x * (φ y * φ z) ∂ν - (∫ φ, φ x * φ y ∂ν) * (∫ φ, φ z ∂ν) - (∫ φ, φ x * φ z ∂ν) * (∫ φ, φ y ∂ν) + (∫ φ, φ x ∂ν) * ∫ φ, φ y * φ z ∂ν) := by
  have i1 := fun x : ι => Tm.int hν (tm_coord x)
  have i2 := fun x y : ι => Tm.int hν ((tm_coord x).mul (tm_coord y))
  have i3 := fun x y z : ι => Tm.int hν ((tm_coord x).mul ((tm_coord y).mul (tm_coord z)))
  have := bil (μ := ν) (ν := ν)
    (f := ![fun φ => φ x * (φ y * φ z), fun φ => -(φ x * φ y), fun φ => -(φ x * φ z), fun φ => φ x, fun φ => φ y * φ z, fun φ => -φ y, fun φ => -φ z, fun _ => 1])
    (g := ![fun _ => 1, fun φ => φ z, fun φ => φ y, fun φ => φ y * φ z, fun φ => φ x, fun φ => φ x * φ z, fun φ => φ x * φ y, fun φ => φ x * (φ y * φ z)])
    (by intro a; fin_cases a; exacts [i3 x y z, (i2 x y).neg, (i2 x z).neg, i1 x, i2 y z, (i1 y).neg, (i1 z).neg, integrable_const _])
    (by intro a; fin_cases a; exacts [integrable_const _, i1 z, i1 y, i2 y z, i1 x, i2 x z, i2 x y, i3 x y z])
  simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, integral_const, probReal_univ, smul_eq_mul, integral_neg] at this
  simp only [sd, ite_true, one_ne_zero, ite_false]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun e => ?_)) (this.trans ?_)
  · simp only; ring
  · ring

end copies

/-- The third cumulant `⟨φ_x φ_y φ_z⟩ᵀ`. -/
noncomputable def k3 (ν : Measure (ι → ℝ)) (x y z : ι) : ℝ := ∫ φ, φ x * (φ y * φ z) ∂ν - (∫ φ, φ x * φ y ∂ν) * (∫ φ, φ z ∂ν) - (∫ φ, φ x * φ z ∂ν) * (∫ φ, φ y ∂ν)
  - (∫ φ, φ x ∂ν) * (∫ φ, φ y * φ z ∂ν) + 2 * ((∫ φ, φ x ∂ν) * (∫ φ, φ y ∂ν) * ∫ φ, φ z ∂ν)

/-! ## Four copies -/

/-- The rotated combinations of four numbers; the last one has the opposite sign. -/
def r4 (k : Fin 4) (e : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ![e.1.1 + e.1.2 + (e.2.1 + e.2.2), e.1.1 + e.1.2 - (e.2.1 + e.2.2), e.1.1 - e.1.2 + (e.2.1 - e.2.2), -(e.1.1 - e.1.2 - (e.2.1 - e.2.2))] k

/-- All moments of the rotated combinations of four independent copies are non-negative. -/
def R4 (ρ : Measure ℝ) : Prop := ∀ a : Fin 4 → ℕ, 0 ≤ ∫ e, ∏ k, r4 k e ^ a k ∂(ρ.prod ρ).prod (ρ.prod ρ)

/-- The same for all Gaussian changes of the law. -/
def Four (ρ : Measure ℝ) : Prop := ∀ C, R4 (sh C ρ)

abbrev Q4 (ι : Type*) := ((ι → ℝ) × (ι → ℝ)) × ((ι → ℝ) × (ι → ℝ))

def X4 (k : ι × Fin 4) (e : Q4 ι) : ℝ := r4 k.2 ((e.1.1 k.1, e.1.2 k.1), (e.2.1 k.1, e.2.2 k.1))

def N4 (e : Q4 ι) : ℝ := N2 e.1 + N2 e.2

lemma N4_nn (e : Q4 ι) : 0 ≤ N4 e := add_nonneg (N2_nn _) (N2_nn _)

lemma tm4_fst {f : (ι → ℝ) × (ι → ℝ) → ℝ} (hf : Tm N2 f) : Tm (N4 (ι := ι)) fun e => f e.1 := by
  obtain ⟨m, C, c, C0, c0, h⟩ := hf
  refine ⟨m.comp measurable_fst, C, c, C0, c0, fun e => (h e.1).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ c0)) C0)⟩
  unfold N4; linarith [N2_nn e.2]

lemma tm4_snd {f : (ι → ℝ) × (ι → ℝ) → ℝ} (hf : Tm N2 f) : Tm (N4 (ι := ι)) fun e => f e.2 := by
  obtain ⟨m, C, c, C0, c0, h⟩ := hf
  refine ⟨m.comp measurable_snd, C, c, C0, c0, fun e => (h e.2).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ c0)) C0)⟩
  unfold N4; linarith [N2_nn e.1]

lemma X4_sd (x : ι) (e : Q4 ι) : X4 (x, 0) e = sd (x, 0) e.1 + sd (x, 0) e.2 ∧ X4 (x, 1) e = sd (x, 0) e.1 - sd (x, 0) e.2 ∧
    X4 (x, 2) e = sd (x, 1) e.1 + sd (x, 1) e.2 ∧ X4 (x, 3) e = -(sd (x, 1) e.1 - sd (x, 1) e.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [X4, r4, sd]

lemma tm_X4 (k : ι × Fin 4) : Tm (N4 (ι := ι)) (X4 k) := by
  obtain ⟨x, k⟩ := k
  have a := fun i => tm4_fst (tm_sd (x, i))
  have b := fun i => tm4_snd (tm_sd (x, i))
  fin_cases k
  · exact (funext fun e => (X4_sd x e).1 : X4 (x, 0) = _) ▸ Tm.add N4_nn (a 0) (b 0)
  · exact (funext fun e => (X4_sd x e).2.1 : X4 (x, 1) = _) ▸ tm_sub N4_nn (a 0) (b 0)
  · exact (funext fun e => (X4_sd x e).2.2.1 : X4 (x, 2) = _) ▸ Tm.add N4_nn (a 1) (b 1)
  · have := (Tm.const (N := N4 (ι := ι)) (-1)).mul (tm_sub N4_nn (a 1) (b 1))
    exact (funext fun e => by rw [(X4_sd x e).2.2.2, neg_one_mul] : X4 (x, 3) = fun e => -1 * (sd (x, 1) e.1 - sd (x, 1) e.2)) ▸ this

lemma X4_mom {ρ : Measure ℝ} (hρ : Law ρ) (h4 : R4 ρ) (a : ι × Fin 4 → ℕ) :
    0 ≤ ∫ e, ∏ k, X4 k e ^ a k ∂((free ι ρ).prod (free ι ρ)).prod ((free ι ρ).prod (free ι ρ)) := by
  have := hρ.fin
  have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => ρ) (fun _ => ρ)
  have mp2 := measurePreserving_arrowProdEquivProdArrow (ℝ × ℝ) (ℝ × ℝ) ι (fun _ => ρ.prod ρ) (fun _ => ρ.prod ρ)
  rw [← (mp.prod mp).integral_comp' (f := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).prodCongr (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι)),
    ← mp2.integral_comp' (f := MeasurableEquiv.arrowProdEquivProdArrow (ℝ × ℝ) (ℝ × ℝ) ι)]
  have e1 : ∀ g : ι → (ℝ × ℝ) × (ℝ × ℝ), ∏ k, X4 k ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).prodCongr (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι)
      (MeasurableEquiv.arrowProdEquivProdArrow (ℝ × ℝ) (ℝ × ℝ) ι g)) ^ a k = ∏ i, ∏ k, r4 k (g i) ^ a (i, k) := fun g => by
    rw [Fintype.prod_prod_type]
    rfl
  simp only [e1]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (f := fun i (e : (ℝ × ℝ) × (ℝ × ℝ)) => ∏ k, r4 k e ^ a (i, k))]
  exact Finset.prod_nonneg fun i _ => h4 _

/-- **Positivity for four copies.** -/
theorem four_pos {ρ : Measure ℝ} (hρ : Law ρ) (h4 : Four ρ) {K : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ K x y) {h : ι → ℝ} (n0 : ∀ x, 0 ≤ h x)
    {q : (ι × Fin 4 → ℝ) → ℝ} (hq : Pos q) :
    0 ≤ ∫ e, q (fun k => X4 k e) ∂((st ρ K h).prod (st ρ K h)).prod ((st ρ K h).prod (st ρ K h)) := by
  obtain ⟨C, C0, hC⟩ := shift_nonneg h0
  rw [st_shift hρ C K]
  have hs := sh_law hρ C
  have p0 := hC C le_rfl
  have r := h4 C
  generalize K + (2 * C) • (1 : Matrix ι ι ℝ) = J at p0 ⊢
  generalize sh C ρ = ν at hs r ⊢
  have := hs.fin
  unfold st
  have mm : Measurable fun φ : ι → ℝ => pair J φ + lin h φ := (measurable_pair _).add (lin_meas h)
  rw [tilted_prod mm mm, tilted_prod (by fun_prop) (by fun_prop)]
  refine integral_tilted_nonneg ?_
  set p : (ι × Fin 4 → ℝ) → ℝ := fun X => 1 / 8 * ∑ x, ∑ y, J x y * (∑ k : Fin 4, X (x, k) * X (y, k)) + ∑ x, h x * X (x, 0) with hpd
  have hp : Pos p := ((Pos.const (by norm_num)).mul (.sum _ fun x => .sum _ fun y => (Pos.const (p0 x y)).mul (.sum _ fun k => (Pos.coord _).mul (.coord _)))).add
    (.sum _ fun x => (Pos.const (n0 x)).mul (.coord _))
  have pe : ∀ e : Q4 ι, p (fun k => X4 k e) = pair J e.1.1 + lin h e.1.1 + (pair J e.1.2 + lin h e.1.2) + (pair J e.2.1 + lin h e.2.1 + (pair J e.2.2 + lin h e.2.2)) := fun e => by
    have h1 : ∑ x, h x * X4 (x, 0) e = lin h e.1.1 + lin h e.1.2 + (lin h e.2.1 + lin h e.2.2) := by
      unfold lin
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [(X4_sd x e).1]; simp only [sd, ite_true]; ring
    have h2 : 1 / 8 * ∑ x, ∑ y, J x y * (∑ k : Fin 4, X4 (x, k) e * X4 (y, k) e) = pair J e.1.1 + pair J e.1.2 + (pair J e.2.1 + pair J e.2.2) := by
      unfold pair
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [Fin.sum_univ_four]
      obtain ⟨a0, a1, a2, a3⟩ := X4_sd x e
      obtain ⟨b0, b1, b2, b3⟩ := X4_sd y e
      rw [a0, a1, a2, a3, b0, b1, b2, b3]
      simp only [sd, ite_true, one_ne_zero, ite_false]; ring
    rw [hpd]; dsimp only
    rw [h1, h2]; ring
  have key := moments_exp_nonneg (m := ((free ι ν).prod (free ι ν)).prod ((free ι ν).prod (free ι ν))) N4_nn
    (fun c => ((N2_gauss (nsq_int hs) (nsq_int hs) c).mul_prod (N2_gauss (nsq_int hs) (nsq_int hs) c)).congr (ae_of_all _ fun e => by simp only [N4, mul_add, exp_add]))
    tm_X4 (X4_mom hs r) hq hp
    (c := 2 * ((∑ i, ∑ j, |J i j|) + (∑ i, |h i|))) (by positivity) fun e => by
    rw [pe]
    set A := ∑ i, ∑ j, |J i j|
    set B := ∑ i, |h i|
    have A0 : 0 ≤ A := by positivity
    have B0 : 0 ≤ B := by positivity
    have one : ∀ φ : ι → ℝ, |pair J φ + lin h φ| ≤ (A + B) * nsq φ + B := fun φ => by
      refine (abs_add_le _ _).trans ?_
      linarith [pair_bound J φ, lin_le h φ]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (one _) (one _))) ((abs_add_le _ _).trans (add_le_add (one _) (one _))))).trans ?_
    unfold N4 N2
    have := mul_nonneg (add_nonneg A0 B0) (add_nonneg (add_nonneg (nsq_nonneg e.1.1) (nsq_nonneg e.1.2)) (add_nonneg (nsq_nonneg e.2.1) (nsq_nonneg e.2.2)))
    nlinarith
  simpa only [pe] using key

/-- **The GHS inequality**: in a non-negative source the third cumulants are not positive. -/
theorem ghs_three {ρ : Measure ℝ} (hρ : Law ρ) (h4 : Four ρ) {K : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ K x y) {h : ι → ℝ} (n0 : ∀ x, 0 ≤ h x) (x y z : ι) :
    k3 (st ρ K h) x y z ≤ 0 := by
  have := st_prob hρ K h
  have g := st_gauss hρ K h
  have key := four_pos hρ h4 h0 n0 (((Pos.coord (x, (1 : Fin 4))).mul (.coord (y, 2))).mul (.coord (z, 3)))
  set ν := st ρ K h
  have J : ∀ {f : (ι → ℝ) × (ι → ℝ) → ℝ}, Tm N2 f → Integrable f (ν.prod ν) := fun hf => Tm.int (N2_gauss g g) hf
  have s := fun k : ι × Fin 2 => tm_sd k
  have b := bil (μ := ν.prod ν) (ν := ν.prod ν)
    (f := ![fun e => -(sd (x, 0) e * (sd (y, 1) e * sd (z, 1) e)), fun e => sd (x, 0) e * sd (y, 1) e, fun e => -(sd (x, 0) e * sd (z, 1) e), sd (x, 0),
      fun e => sd (y, 1) e * sd (z, 1) e, fun e => -sd (y, 1) e, sd (z, 1), fun _ => -1])
    (g := ![fun _ => 1, sd (z, 1), sd (y, 1), fun e => sd (y, 1) e * sd (z, 1) e, sd (x, 0), fun e => sd (x, 0) e * sd (z, 1) e, fun e => sd (x, 0) e * sd (y, 1) e,
      fun e => sd (x, 0) e * (sd (y, 1) e * sd (z, 1) e)])
    (by
      intro a; fin_cases a
      exacts [(J ((s _).mul ((s _).mul (s _)))).neg, J ((s _).mul (s _)), (J ((s _).mul (s _))).neg, J (s (x, 0)), J ((s _).mul (s _)), (J (s _)).neg, J (s (z, 1)), integrable_const _])
    (by
      intro a; fin_cases a
      exacts [integrable_const _, J (s (z, 1)), J (s (y, 1)), J ((s _).mul (s _)), J (s (x, 0)), J ((s _).mul (s _)), J ((s _).mul (s _)), J ((s _).mul ((s _).mul (s _)))])
  simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, integral_const, probReal_univ, smul_eq_mul, integral_neg] at b
  rw [mean_sum g, mean_diff g, mean_diff g, mean_dd g, mean_sdd g] at b
  have e : ∫ e, X4 (x, 1) e * X4 (y, 2) e * X4 (z, 3) e ∂(ν.prod ν).prod (ν.prod ν) = -4 * k3 ν x y z := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun e => ?_)) (b.trans ?_)
    · simp only
      rw [(X4_sd x e).2.1, (X4_sd y e).2.2.1, (X4_sd z e).2.2.2]; ring
    · unfold k3; ring
  rw [e] at key
  linarith

end DSTriviality.Src
