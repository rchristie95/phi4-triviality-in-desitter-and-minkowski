import DSTriviality.Correlation

/-!
# Spin models with a general even single-site law

The bond model of `sphere_paper.tex` allows Ising spins and `φ⁴` spins.  Both are covered by a single-site measure `ρ`
that is even and has all Gaussian moments.  The site term `½ f φ²` is the diagonal of the coupling matrix.

* `compare`: if `∫∫ (s+y)^m (s-y)^n dρ dν ≥ 0` for all `m, n`, then `⟨φ_x φ_z⟩` for `ρ` with couplings `J` is at least that
  for `ν` with couplings `J' ≤ J`.
* `griffiths2`: the case `ν = ρ`, monotonicity in all couplings and in the site term.
-/

open MeasureTheory Filter Topology Real

set_option linter.unusedSectionVars false

namespace DSTriviality.Spin

open PhiFour

/-! ## Functions of Gaussian growth -/

section tm
variable {E : Type*} [MeasurableSpace E]

/-- `f` is measurable and at most `C exp(c N)`. -/
def Tm (N f : E → ℝ) : Prop := Measurable f ∧ ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ e, |f e| ≤ C * exp (c * N e)

variable {N : E → ℝ} (hN : ∀ e, 0 ≤ N e)

namespace Tm
include hN

omit [MeasurableSpace E] in
lemma grow {C c d : ℝ} (hC : 0 ≤ C) (h : c ≤ d) (e : E) : C * exp (c * N e) ≤ C * exp (d * N e) :=
  mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right h (hN e))) hC

omit hN in
lemma const (a : ℝ) : Tm N (fun _ => a) := ⟨measurable_const, |a|, 0, abs_nonneg _, le_rfl, fun e => by simp⟩

omit hN in
lemma mul {f g : E → ℝ} (hf : Tm N f) (hg : Tm N g) : Tm N (fun e => f e * g e) := by
  obtain ⟨mf, C, c, C0, c0, h⟩ := hf
  obtain ⟨mg, D, d, D0, d0, k⟩ := hg
  refine ⟨mf.mul mg, C * D, c + d, by positivity, by positivity, fun e => ?_⟩
  rw [abs_mul, add_mul, exp_add]
  calc _ ≤ (C * exp (c * N e)) * (D * exp (d * N e)) := mul_le_mul (h e) (k e) (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma add {f g : E → ℝ} (hf : Tm N f) (hg : Tm N g) : Tm N (fun e => f e + g e) := by
  obtain ⟨mf, C, c, C0, c0, h⟩ := hf
  obtain ⟨mg, D, d, D0, d0, k⟩ := hg
  refine ⟨mf.add mg, C + D, max c d, by positivity, by positivity, fun e => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add ((h e).trans (grow hN C0 (le_max_left _ _) e)) ((k e).trans (grow hN D0 (le_max_right _ _) e))

omit hN in
lemma pow {f : E → ℝ} (hf : Tm N f) (n : ℕ) : Tm N (fun e => f e ^ n) := by
  induction n with
  | zero => simpa using const (N := N) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

omit hN in
lemma prod {α : Type*} (t : Finset α) {f : α → E → ℝ} (hf : ∀ a, Tm N (f a)) : Tm N (fun e => ∏ a ∈ t, f a e) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const (N := N) 1
  | insert a t h ih => simpa only [Finset.prod_insert h] using (hf a).mul ih

lemma sum {α : Type*} (t : Finset α) {f : α → E → ℝ} (hf : ∀ a, Tm N (f a)) : Tm N (fun e => ∑ a ∈ t, f a e) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const (N := N) 0
  | insert a t h ih => simpa only [Finset.sum_insert h] using add hN (hf a) ih

omit hN in
lemma abs {f : E → ℝ} (hf : Tm N f) : Tm N (fun e => |f e|) := by
  obtain ⟨mf, C, c, C0, c0, h⟩ := hf
  exact ⟨mf.norm, C, c, C0, c0, fun e => by rw [abs_abs]; exact h e⟩

omit hN in
/-- Functions with `f² ≤ N`. -/
lemma of_sq {f : E → ℝ} (mf : Measurable f) (h : ∀ e, f e ^ 2 ≤ N e) : Tm N f := by
  refine ⟨mf, 1, 1, zero_le_one, zero_le_one, fun e => ?_⟩
  have h1 := add_one_le_exp (N e)
  have h2 := h e
  rw [one_mul, one_mul, abs_le]
  constructor <;> nlinarith [sq_nonneg (f e - 1), sq_nonneg (f e + 1)]

omit hN in
lemma exp {f : E → ℝ} (mf : Measurable f) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ e, f e ≤ c * N e) : Tm N (fun e => exp (f e)) :=
  ⟨mf.exp, 1, c, zero_le_one, c0, fun e => by rw [abs_of_pos (exp_pos _), one_mul]; exact exp_le_exp.2 (h e)⟩

/-- Polynomials of tame functions are tame. -/
lemma eval {κ : Type*} [Fintype κ] {X : κ → E → ℝ} (hX : ∀ k, Tm N (X k)) {q : (κ → ℝ) → ℝ} (hq : Pos q) :
    Tm N (fun e => q fun k => X k e) := by
  obtain ⟨p, hp⟩ := hq
  simp only [hp, MvPolynomial.eval₂_eq']
  exact sum hN _ fun m => (const _).mul (prod _ fun k => (hX k).pow _)

omit hN in
lemma int {m : Measure E} (hm : ∀ c : ℝ, Integrable (fun e => Real.exp (c * N e)) m) {f : E → ℝ} (hf : Tm N f) :
    Integrable f m := by
  obtain ⟨mf, C, c, C0, c0, h⟩ := hf
  exact ((hm c).const_mul C).mono' mf.aestronglyMeasurable (ae_of_all _ h)

end Tm

/-- If all moments of the `X k` are non-negative, so is `∫ q(X) exp(p(X))` for `q, p` with non-negative coefficients. -/
theorem moments_exp_nonneg {m : Measure E} (hN : ∀ e, 0 ≤ N e) (hm : ∀ c : ℝ, Integrable (fun e => exp (c * N e)) m)
    {κ : Type*} [Fintype κ] {X : κ → E → ℝ} (hX : ∀ k, Tm N (X k))
    (hmom : ∀ a : κ → ℕ, 0 ≤ ∫ e, ∏ k, X k e ^ a k ∂m) {q p : (κ → ℝ) → ℝ} (hq : Pos q) (hp : Pos p)
    {c : ℝ} (c0 : 0 ≤ c) (hc : ∀ e, |p fun k => X k e| ≤ c * N e) :
    0 ≤ ∫ e, q (fun k => X k e) * exp (p fun k => X k e) ∂m := by
  have base : ∀ r : (κ → ℝ) → ℝ, Pos r → 0 ≤ ∫ e, r (fun k => X k e) ∂m := by
    rintro r ⟨P, hP⟩
    simp only [hP, MvPolynomial.eval₂_eq']
    rw [integral_finsetSum _ fun a _ =>
      Tm.int hm ((Tm.const _).mul (Tm.prod _ fun k => (hX k).pow _))]
    refine Finset.sum_nonneg fun a _ => ?_
    rw [integral_const_mul]
    exact mul_nonneg (NNReal.coe_nonneg _) (hmom a)
  have tq := Tm.eval hN hX hq
  have tp := Tm.eval hN hX hp
  set Q : E → ℝ := fun e => q fun k => X k e
  set P : E → ℝ := fun e => p fun k => X k e
  have se : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (exp x) := fun x => by
    have := NormedSpace.expSeries_div_hasSum_exp x
    rwa [← Real.exp_eq_exp_ℝ] at this
  have big : Integrable (fun e => |Q e| * exp |P e|) m := Tm.int hm (tq.abs.mul (Tm.exp tp.1.norm c0 hc))
  have H := hasSum_integral_of_dominated_convergence (μ := m)
    (F := fun (n : ℕ) e => Q e * (P e ^ n / (n.factorial : ℝ))) (f := fun e => Q e * exp (P e))
    (fun n e => |Q e| * (|P e| ^ n / (n.factorial : ℝ)))
    (fun n => (tq.1.mul ((tp.1.pow_const n).div_const _)).aestronglyMeasurable)
    (fun n => ae_of_all _ fun e => by
      rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast])
    (ae_of_all _ fun e => ((se |P e|).mul_left _).summable)
    (big.congr (ae_of_all _ fun e => (((se |P e|).mul_left |Q e|).tsum_eq).symm))
    (ae_of_all _ fun e => (se (P e)).mul_left _)
  refine H.nonneg fun n => ?_
  have := base (fun y => q y * (p y ^ n * (1 / (n.factorial : ℝ)))) (hq.mul ((hp.pow n).mul (.const (by positivity))))
  simpa only [mul_one_div] using this

end tm

/-! ## The model -/

/-- An even finite single-site measure with all Gaussian moments. -/
structure Law (ρ : Measure ℝ) : Prop where
  fin : IsFiniteMeasure ρ
  ne : ρ ≠ 0
  even : MeasurePreserving (fun x : ℝ => -x) ρ ρ
  gauss : ∀ c : ℝ, Integrable (fun x : ℝ => exp (c * x ^ 2)) ρ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of the single-site measures. -/
noncomputable abbrev free (ι : Type*) [Fintype ι] (ρ : Measure ℝ) : Measure (ι → ℝ) := Measure.pi fun _ => ρ

/-- Expectation with weight `exp(½ ∑ J_xy φ_x φ_y) ∏ ρ(dφ_x)`. -/
noncomputable def ev (ρ : Measure ℝ) (J : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) : ℝ :=
  (∫ φ, f φ * exp (pair J φ) ∂free ι ρ) / ∫ φ, exp (pair J φ) ∂free ι ρ

/-- The two-point function. -/
noncomputable def G (ρ : Measure ℝ) (J : Matrix ι ι ℝ) (x y : ι) : ℝ := ev ρ J fun φ => φ x * φ y

lemma G_symm (ρ : Measure ℝ) (J : Matrix ι ι ℝ) (x y : ι) : G ρ J x y = G ρ J y x := by
  simp only [G, mul_comm]

section
variable {ρ ν : Measure ℝ} (hρ : Law ρ) (hν : Law ν)
include hρ

lemma nsq_int (c : ℝ) : Integrable (fun φ : ι → ℝ => exp (c * nsq φ)) (free ι ρ) := by
  have := hρ.fin
  have := Integrable.fintype_prod (μ := fun _ : ι => ρ) fun _ => hρ.gauss c
  refine this.congr (ae_of_all _ fun φ => ?_)
  simp only [nsq, ← exp_sum, Finset.mul_sum]

omit hρ in
lemma tm_coord (x : ι) : Tm (nsq (ι := ι)) (fun φ => φ x) := .of_sq (measurable_pi_apply x) fun φ => sq_le_nsq φ x

omit hρ in
lemma tm_exp (J : Matrix ι ι ℝ) : Tm (nsq (ι := ι)) (fun φ => exp (pair J φ)) :=
  .exp (measurable_pair J) (by positivity) fun φ => (le_abs_self _).trans (pair_bound J φ)

lemma ev_int (J : Matrix ι ι ℝ) {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) :
    Integrable (fun φ => f φ * exp (pair J φ)) (free ι ρ) :=
  Tm.int (nsq_int hρ) (hf.mul (tm_exp J))

lemma Z_pos (J : Matrix ι ι ℝ) : 0 < ∫ φ, exp (pair J φ) ∂free ι ρ := by
  have := hρ.fin
  have : NeZero ρ := ⟨hρ.ne⟩
  have : NeZero (free ι ρ) := ⟨by
    rw [Ne, ← Measure.measure_univ_eq_zero, Measure.pi_univ, Finset.prod_eq_zero_iff]
    rintro ⟨_, _, h⟩
    exact hρ.ne (Measure.measure_univ_eq_zero.1 h)⟩
  exact integral_exp_pos (Tm.int (nsq_int hρ) (tm_exp J))

lemma ev_sum (J : Matrix ι ι ℝ) {α : Type*} (t : Finset α) {f : α → (ι → ℝ) → ℝ} (hf : ∀ a, Tm nsq (f a)) :
    ev ρ J (fun φ => ∑ a ∈ t, f a φ) = ∑ a ∈ t, ev ρ J (f a) := by
  simp only [ev, Finset.sum_mul]
  rw [integral_finsetSum _ fun a _ => ev_int hρ J (hf a), Finset.sum_div]

omit hρ in
lemma ev_mul (J : Matrix ι ι ℝ) (c : ℝ) (f : (ι → ℝ) → ℝ) : ev ρ J (fun φ => c * f φ) = c * ev ρ J f := by
  simp only [ev, mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

/-! ## Comparison of two laws -/

/-- Sums and differences of the two replicas. -/
def sd (k : ι × Fin 2) (e : (ι → ℝ) × (ι → ℝ)) : ℝ := if k.2 = 0 then e.1 k.1 + e.2 k.1 else e.1 k.1 - e.2 k.1

omit hρ in
lemma pair_sd (J J' : Matrix ι ι ℝ) (e : (ι → ℝ) × (ι → ℝ)) :
    pair J e.1 + pair J' e.2 = 1 / 8 * ∑ x, ∑ y, ((J x y + J' x y) * (sd (x, 0) e * sd (y, 0) e + sd (x, 1) e * sd (y, 1) e)
      + (J x y - J' x y) * (sd (x, 0) e * sd (y, 1) e + sd (x, 1) e * sd (y, 0) e)) := by
  simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [sd, ite_true, one_ne_zero, ite_false]
  ring

include hν

/-- **Comparison**: the law `ρ` with couplings `J` against the law `ν` with couplings `J' ≤ J`. -/
theorem compare (h : ∀ m n : ℕ, 0 ≤ ∫ e : ℝ × ℝ, (e.1 + e.2) ^ m * (e.1 - e.2) ^ n ∂ρ.prod ν)
    {J J' : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ J' x y) (hJ : ∀ x y, J' x y ≤ J x y) (x z : ι) :
    G ν J' x z ≤ G ρ J x z := by
  have := hρ.fin
  have := hν.fin
  set m : Measure ((ι → ℝ) × (ι → ℝ)) := (free ι ρ).prod (free ι ν)
  set N : (ι → ℝ) × (ι → ℝ) → ℝ := fun e => nsq e.1 + nsq e.2
  have hN : ∀ e, 0 ≤ N e := fun e => add_nonneg (nsq_nonneg _) (nsq_nonneg _)
  have hm : ∀ c : ℝ, Integrable (fun e => exp (c * N e)) m := fun c =>
    ((nsq_int hρ c).mul_prod (nsq_int hν c)).congr (ae_of_all _ fun e => by simp only [N, mul_add, exp_add])
  have t1 : ∀ x, Tm N (fun e => e.1 x) := fun x => .of_sq (by fun_prop) fun e =>
    (sq_le_nsq e.1 x).trans (le_add_of_nonneg_right (nsq_nonneg _))
  have t2 : ∀ x, Tm N (fun e => e.2 x) := fun x => .of_sq (by fun_prop) fun e =>
    (sq_le_nsq e.2 x).trans (le_add_of_nonneg_left (nsq_nonneg _))
  have hX : ∀ k, Tm N (sd (ι := ι) k) := by
    rintro ⟨x, i⟩
    unfold sd
    split_ifs
    · exact Tm.add hN (t1 x) (t2 x)
    · simpa [sub_eq_add_neg] using Tm.add hN (t1 x) ((Tm.const (-1)).mul (t2 x))
  -- moments
  have mom : ∀ a : ι × Fin 2 → ℕ, 0 ≤ ∫ e, ∏ k, sd k e ^ a k ∂m := fun a => by
    have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => ρ) (fun _ => ν)
    rw [← mp.integral_comp' (f := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι)]
    have e1 : ∀ g : ι → ℝ × ℝ, ∏ k, sd k (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι g) ^ a k
        = ∏ i, (((g i).1 + (g i).2) ^ a (i, 0) * ((g i).1 - (g i).2) ^ a (i, 1)) := fun g => by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_two]
      rfl
    simp only [e1]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (f := fun i (e : ℝ × ℝ) => (e.1 + e.2) ^ a (i, 0) * (e.1 - e.2) ^ a (i, 1))]
    exact Finset.prod_nonneg fun i _ => h _ _
  -- the exponent and the observable
  set p : (ι × Fin 2 → ℝ) → ℝ := fun X => 1 / 8 * ∑ x, ∑ y, ((J x y + J' x y) * (X (x, 0) * X (y, 0) + X (x, 1) * X (y, 1))
      + (J x y - J' x y) * (X (x, 0) * X (y, 1) + X (x, 1) * X (y, 0)))
  have hp : Pos p := (Pos.const (by norm_num)).mul (.sum _ fun x => .sum _ fun y =>
    ((Pos.const (add_nonneg ((h0 x y).trans (hJ x y)) (h0 x y))).mul
        (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _)))).add
      ((Pos.const (sub_nonneg.2 (hJ x y))).mul (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _)))))
  set q : (ι × Fin 2 → ℝ) → ℝ := fun X => 1 / 2 * (X (x, 0) * X (z, 1) + X (x, 1) * X (z, 0))
  have hq : Pos q := (Pos.const (by norm_num)).mul (((Pos.coord _).mul (.coord _)).add ((Pos.coord _).mul (.coord _)))
  have pe : ∀ e : (ι → ℝ) × (ι → ℝ), p (fun k => sd k e) = pair J e.1 + pair J' e.2 := fun e => (pair_sd J J' e).symm
  have qe : ∀ e : (ι → ℝ) × (ι → ℝ), q (fun k => sd k e) = e.1 x * e.1 z - e.2 x * e.2 z := fun e => by
    simp only [q, sd, ite_true, one_ne_zero, ite_false]; ring
  set A := ∑ i, ∑ j, |J i j|
  set A' := ∑ i, ∑ j, |J' i j|
  have A0 : 0 ≤ A := by positivity
  have A0' : 0 ≤ A' := by positivity
  have key := moments_exp_nonneg hN hm hX mom hq hp (add_nonneg A0 A0') fun e => by
    rw [pe]
    refine (abs_add_le _ _).trans ((add_le_add (pair_bound J e.1) (pair_bound J' e.2)).trans ?_)
    nlinarith [mul_nonneg A0 (nsq_nonneg e.2), mul_nonneg A0' (nsq_nonneg e.1)]
  simp only [pe, qe, exp_add] at key
  -- back to the two models
  have T : ∀ x z : ι, Tm (nsq (ι := ι)) (fun φ => φ x * φ z) := fun x z => (tm_coord x).mul (tm_coord z)
  have i1 := ev_int hρ J (T x z)
  have i2 := ev_int hν J' (T x z)
  have z1 := Tm.int (nsq_int hρ) (tm_exp J)
  have z2 := Tm.int (nsq_int hν) (tm_exp J')
  have s : (fun e : (ι → ℝ) × (ι → ℝ) => (e.1 x * e.1 z - e.2 x * e.2 z) * (exp (pair J e.1) * exp (pair J' e.2)))
      = fun e => (e.1 x * e.1 z * exp (pair J e.1)) * exp (pair J' e.2)
        - exp (pair J e.1) * (e.2 x * e.2 z * exp (pair J' e.2)) := by ext e; ring
  rw [s, integral_sub (i1.mul_prod z2) (z1.mul_prod i2),
    integral_prod_mul (fun φ : ι → ℝ => φ x * φ z * exp (pair J φ)) (fun φ => exp (pair J' φ)),
    integral_prod_mul (fun φ : ι → ℝ => exp (pair J φ)) (fun φ => φ x * φ z * exp (pair J' φ))] at key
  rw [G, G, ev, ev, div_le_div_iff₀ (Z_pos hν J') (Z_pos hρ J)]
  linarith

omit hν

/-- The moment condition holds for two copies of the same even law. -/
lemma same_moments (m n : ℕ) : 0 ≤ ∫ e : ℝ × ℝ, (e.1 + e.2) ^ m * (e.1 - e.2) ^ n ∂ρ.prod ρ := by
  have := hρ.fin
  rcases Nat.even_or_odd n with hn | hn
  · rcases Nat.even_or_odd m with hm | hm
    · exact integral_nonneg fun e => mul_nonneg (hm.pow_nonneg _) (hn.pow_nonneg _)
    · have mp : MeasurePreserving (Prod.map (fun x : ℝ => -x) fun x : ℝ => -x) (ρ.prod ρ) (ρ.prod ρ) :=
        hρ.even.prod hρ.even
      have := mp.integral_comp' (f := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ))
        (fun e : ℝ × ℝ => (e.1 + e.2) ^ m * (e.1 - e.2) ^ n)
      have h : ∀ e : ℝ × ℝ, (-e.1 + -e.2) ^ m * (-e.1 - -e.2) ^ n = -((e.1 + e.2) ^ m * (e.1 - e.2) ^ n) := fun e => by
        rw [show -e.1 + -e.2 = -(e.1 + e.2) by ring, show -e.1 - -e.2 = -(e.1 - e.2) by ring, hm.neg_pow, hn.neg_pow]
        ring
      change ∫ e : ℝ × ℝ, (-e.1 + -e.2) ^ m * (-e.1 - -e.2) ^ n ∂ρ.prod ρ = _ at this
      simp only [h, integral_neg] at this
      linarith
  · have := (Measure.measurePreserving_swap (μ := ρ) (ν := ρ)).integral_comp' (f := MeasurableEquiv.prodComm)
      (fun e : ℝ × ℝ => (e.1 + e.2) ^ m * (e.1 - e.2) ^ n)
    have h : ∀ e : ℝ × ℝ, (e.2 + e.1) ^ m * (e.2 - e.1) ^ n = -((e.1 + e.2) ^ m * (e.1 - e.2) ^ n) := fun e => by
      rw [show e.2 - e.1 = -(e.1 - e.2) by ring, hn.neg_pow, add_comm e.2]; ring
    change ∫ e : ℝ × ℝ, (e.2 + e.1) ^ m * (e.2 - e.1) ^ n ∂ρ.prod ρ = _ at this
    simp only [h, integral_neg] at this
    linarith

/-- **Griffiths' second inequality** in the form of monotonicity in the couplings and in the site term. -/
theorem griffiths2 {J J' : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ J' x y) (hJ : ∀ x y, J' x y ≤ J x y) (x z : ι) :
    G ρ J' x z ≤ G ρ J x z :=
  compare hρ hρ (same_moments hρ) h0 hJ x z

/-- **Griffiths' first inequality** for the two-point function. -/
theorem G_nonneg {J : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ J x y) (x z : ι) : 0 ≤ G ρ J x z := by
  have := hρ.fin
  refine div_nonneg ?_ (Z_pos hρ J).le
  have hN := nsq_nonneg (ι := ι)
  refine moments_exp_nonneg hN (nsq_int hρ) tm_coord (fun a => ?_) (q := fun X => X x * X z) (p := pair J)
    ((Pos.coord x).mul (.coord z)) (pos_pair h0) (c := ∑ i, ∑ j, |J i j|) (by positivity) (pair_bound J)
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (f := fun i (t : ℝ) => t ^ a i)]
  refine Finset.prod_nonneg fun i _ => ?_
  rcases Nat.even_or_odd (a i) with h | h
  · exact integral_nonneg fun t => h.pow_nonneg _
  · have := hρ.even.integral_comp' (f := MeasurableEquiv.neg ℝ) (fun t : ℝ => t ^ a i)
    change ∫ t : ℝ, (-t) ^ a i ∂ρ = _ at this
    simp only [h.neg_pow, integral_neg] at this
    linarith

end

end DSTriviality.Spin
