module

public import DSTriviality.DomState

/-!
# Gaussian limits on a part of the lattice

If the four-point functions of the flat models become trivial, then all fields of the models with smaller couplings, on any set of sites, become Gaussian, for test functions of both signs.

* `dom_core`: for finite sums.
* `FlatIn`: what is needed from the flat models: for test functions `g ≥ 0` the variance of the smeared field is bounded, and `3⟨T²⟩² - ⟨T⁴⟩ → 0`.
* `dom_gauss`: `⟨exp(i u T)⟩ - exp(-½ u² ⟨T²⟩) → 0`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Dom

open Flat
open Current (Z4 zb nrm mem_zb)
open Phi4 (Cfg SubG Loc loc_lin loc_lexp)
open Spin (Law)
open GaussLimit (qf diff_gauss)

variable {ρ : Measure ℝ}

/-- A finite sum. -/
noncomputable def lin (s : Finset Z4) (w : Z4 → ℝ) (σ : Cfg) : ℝ := ∑ x ∈ s, w x * σ x

lemma lin_loc (s : Finset Z4) (w : Z4 → ℝ) : Loc s (lin s w) := loc_lin s w

lemma lin_comb (s : Finset Z4) (w v : Z4 → ℝ) (p q : ℝ) (σ : Cfg) : lin s (fun x => p * w x + q * v x) σ = p * lin s w σ + q * lin s v σ := by
  unfold lin; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring

lemma lin_flip (s : Finset Z4) (w : Z4 → ℝ) (σ : Cfg) : lin s w (-σ) = -lin s w σ := by
  unfold lin; rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => by rw [Pi.neg_apply]; ring

/-- Integrals of local functions exist. -/
lemma lim_int (N : Nice ρ) {J : ℝ≥0} {k : Z4 → Z4 → ℝ} {D : Z4 → Prop} (H : Below J k D) {M : ℝ} (hM : Bdd ρ J M) {ν : ProbabilityMeasure Cfg} (hν : IsLim N.law k D ν) {s : Finset Z4} {F : Cfg → ℝ} (hF : Loc s F) :
    Integrable F (ν : Measure Cfg) := by
  obtain ⟨V, hV, l⟩ := hν
  exact (lim_loc N H hM hV l hF).1

section seq
variable {J : ℕ → ℝ≥0} {k : ℕ → Z4 → Z4 → ℝ} {D : ℕ → Z4 → Prop} {M : ℕ → ℝ} {ν μ : ℕ → ProbabilityMeasure Cfg}

/-- **Gaussian limits for finite sums**, for laws that may change with `n`. -/
theorem dom_core_seq {ρ : ℕ → Measure ℝ} (N : ∀ n, Nice (ρ n)) (H : ∀ n, Below (J n) (k n) (D n)) (hM : ∀ n, Bdd (ρ n) (J n) (M n)) (hν : ∀ n, IsLim (N n).law (k n) (D n) (ν n)) (hμ : ∀ n, IsLim (N n).law (fl (J n)) (fun _ => True) (μ n))
    {s : ℕ → Finset Z4} (hs : ∀ n, ∀ x ∈ s n, D n x) {w v : ℕ → Z4 → ℝ} (w0 : ∀ n x, 0 ≤ w n x) (v0 : ∀ n x, 0 ≤ v n x) {K : ℝ}
    (hw : ∀ n, ∫ σ, lin (s n) (w n) σ ^ 2 ∂(μ n : Measure Cfg) ≤ K) (hv : ∀ n, ∫ σ, lin (s n) (v n) σ ^ 2 ∂(μ n : Measure Cfg) ≤ K)
    (cu : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → Tendsto (fun n => 3 * (∫ σ, lin (s n) (fun x => p * w n x + q * v n x) σ ^ 2 ∂(μ n : Measure Cfg)) ^ 2
      - ∫ σ, lin (s n) (fun x => p * w n x + q * v n x) σ ^ 4 ∂(μ n : Measure Cfg)) atTop (𝓝 0)) (u : ℝ) :
    Tendsto (fun n => ∫ σ, Complex.exp ((u * lin (s n) (fun x => w n x - v n x) σ : ℝ) * Complex.I) ∂(ν n : Measure Cfg)
      - (Real.exp (-(∫ σ, lin (s n) (fun x => w n x - v n x) σ ^ 2 ∂(ν n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  set A : ℕ → Cfg → ℝ := fun n => lin (s n) (w n) with hA
  set B : ℕ → Cfg → ℝ := fun n => lin (s n) (v n) with hB
  have Al : ∀ n, Loc (s n) (A n) := fun n => lin_loc _ _
  have Bl : ∀ n, Loc (s n) (B n) := fun n => lin_loc _ _
  have Pc : ∀ n, Measurable fun σ => (A n σ, B n σ) := fun n => (Al n).1.measurable.prodMk (Bl n).1.measurable
  have I : ∀ n {F : Cfg → ℝ}, Loc (s n) F → Integrable F (ν n : Measure Cfg) := fun n _ hF => lim_int (N n) (H n) (hM n) (hν n) hF
  have AB : ∀ n σ, lin (s n) (fun x => w n x - v n x) σ = A n σ - B n σ := fun n σ => by
    have := lin_comb (s n) (w n) (v n) 1 (-1) σ
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at this
    exact this
  let P : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun n => ⟨(ν n : Measure Cfg).map fun σ => (A n σ, B n σ),
    (Measure.isProbabilityMeasure_map_iff (Pc n).aemeasurable).2 inferInstance⟩
  have Pi : ∀ n {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ × ℝ → E), AEStronglyMeasurable F (P n : Measure (ℝ × ℝ)) →
      ∫ x, F x ∂(P n : Measure (ℝ × ℝ)) = ∫ σ, F (A n σ, B n σ) ∂(ν n : Measure Cfg) := fun n E _ _ F hF => integral_map (Pc n).aemeasurable hF
  -- the quadratic form
  set α : ℕ → ℝ := fun n => ∫ σ, A n σ ^ 2 ∂(ν n : Measure Cfg) with hα
  set β : ℕ → ℝ := fun n => ∫ σ, A n σ * B n σ ∂(ν n : Measure Cfg) with hβ
  set γ : ℕ → ℝ := fun n => ∫ σ, B n σ ^ 2 ∂(ν n : Measure Cfg) with hγ
  have quad : ∀ n p q, ∫ σ, (p * A n σ + q * B n σ) ^ 2 ∂(ν n : Measure Cfg) = α n * p ^ 2 + 2 * β n * p * q + γ n * q ^ 2 := fun n p q => by
    have e : ∀ σ, (p * A n σ + q * B n σ) ^ 2 = p ^ 2 * A n σ ^ 2 + 2 * p * q * (A n σ * B n σ) + q ^ 2 * B n σ ^ 2 := fun σ => by ring
    simp only [e]
    have i1 := (I n ((Al n).pow 2)).const_mul (p ^ 2)
    have i2 := (I n ((Al n).mul (Bl n))).const_mul (2 * p * q)
    have i3 := (I n ((Bl n).pow 2)).const_mul (q ^ 2)
    have i4 : Integrable (fun σ => p ^ 2 * A n σ ^ 2 + 2 * p * q * (A n σ * B n σ)) (ν n : Measure Cfg) := i1.add i2
    rw [integral_add i4 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [hα, hβ, hγ]; ring
  have α0 : ∀ n, 0 ≤ α n := fun n => integral_nonneg fun _ => sq_nonneg _
  have γ0 : ∀ n, 0 ≤ γ n := fun n => integral_nonneg fun _ => sq_nonneg _
  have αK : ∀ n, α n ≤ K := fun n => (cmp (N n) (H n) (hM n) (hν n) (hμ n) (hs n) (w0 n)).1.trans (hw n)
  have γK : ∀ n, γ n ≤ K := fun n => (cmp (N n) (H n) (hM n) (hν n) (hμ n) (hs n) (v0 n)).1.trans (hv n)
  have q1 : ∀ n, 0 ≤ α n + 2 * β n + γ n := fun n => by
    have : 0 ≤ α n * 1 ^ 2 + 2 * β n * 1 * 1 + γ n * 1 ^ 2 := by rw [← quad]; exact integral_nonneg fun _ => sq_nonneg _
    linarith
  have q2 : ∀ n, 0 ≤ α n - 2 * β n + γ n := fun n => by
    have : 0 ≤ α n * 1 ^ 2 + 2 * β n * 1 * (-1) + γ n * (-1) ^ 2 := by rw [← quad]; exact integral_nonneg fun _ => sq_nonneg _
    linarith
  have bd : ∀ n, |α n| ≤ K ∧ |β n| ≤ K ∧ |γ n| ≤ K := fun n => by
    refine ⟨by rw [abs_of_nonneg (α0 n)]; exact αK n, ?_, by rw [abs_of_nonneg (γ0 n)]; exact γK n⟩
    rw [abs_le]
    constructor <;> linarith [αK n, γK n, q1 n, q2 n]
  have eab : ∀ n p q, Loc (s n) fun σ => Real.exp (p * A n σ + q * B n σ) := fun n p q => by
    have := loc_lexp (s n) fun x => p * w n x + q * v n x
    refine (congrArg (Loc (s n)) (funext fun σ => ?_)).mp this
    exact congrArg Real.exp (lin_comb (s n) (w n) (v n) p q σ)
  have int : ∀ n p q, Integrable (fun x : ℝ × ℝ => Real.exp (p * x.1 + q * x.2)) (P n : Measure (ℝ × ℝ)) := fun n p q =>
    (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) (Pc n).aemeasurable).2 (I n (eab n p q))
  have sym : ∀ n, (P n : Measure (ℝ × ℝ)).map Neg.neg = P n := fun n => by
    change ((ν n : Measure Cfg).map fun σ => (A n σ, B n σ)).map Neg.neg = (ν n : Measure Cfg).map fun σ => (A n σ, B n σ)
    rw [Measure.map_map measurable_neg (Pc n)]
    conv_rhs => rw [← lim_sym (N n).law (hν n), Measure.map_map (Pc n) measurable_neg]
    congr 1
    ext σ
    · simp only [Function.comp_apply, hA, lin_flip, Prod.fst_neg]
    · simp only [Function.comp_apply, hB, lin_flip, Prod.snd_neg]
  have key : ∀ p q, 0 ≤ p → 0 ≤ q → Tendsto (fun n => ∫ x : ℝ × ℝ, Real.exp (p * x.1 + q * x.2) ∂(P n : Measure (ℝ × ℝ)) - Real.exp (qf (α n) (β n) (γ n) p q)) atTop (𝓝 0) := fun p q p0 q0 => by
    set S : ℕ → Cfg → ℝ := fun n => lin (s n) fun x => p * w n x + q * v n x with hS
    have Se : ∀ n σ, S n σ = p * A n σ + q * B n σ := fun n σ => lin_comb _ _ _ _ _ _
    set c : ℕ → ℝ := fun n => 3 * (∫ σ, S n σ ^ 2 ∂(μ n : Measure Cfg)) ^ 2 - ∫ σ, S n σ ^ 4 ∂(μ n : Measure Cfg) with hc
    have cl : Tendsto (fun n => Real.exp ((p + q) ^ 2 * K / 2) * (|c n| / 24)) atTop (𝓝 0) := by
      have := ((cu p q p0 q0).abs.div_const 24).const_mul (Real.exp ((p + q) ^ 2 * K / 2))
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) cl
    obtain ⟨-, c1, n1, n2⟩ := cmp (N n) (H n) (hM n) (hν n) (hμ n) (hs n) (w := fun x => p * w n x + q * v n x) fun x => add_nonneg (mul_nonneg p0 (w0 n x)) (mul_nonneg q0 (v0 n x))
    change 3 * (∫ σ, S n σ ^ 2 ∂(ν n : Measure Cfg)) ^ 2 - ∫ σ, S n σ ^ 4 ∂(ν n : Measure Cfg) ≤ c n at c1
    change (∫ σ, S n σ ^ 2 ∂(ν n : Measure Cfg)) / 2 - (3 * (∫ σ, S n σ ^ 2 ∂(ν n : Measure Cfg)) ^ 2 - ∫ σ, S n σ ^ 4 ∂(ν n : Measure Cfg)) / 24
      ≤ Real.log (∫ σ, Real.exp (S n σ) ∂(ν n : Measure Cfg)) at n1
    change Real.log (∫ σ, Real.exp (S n σ) ∂(ν n : Measure Cfg)) ≤ (∫ σ, S n σ ^ 2 ∂(ν n : Measure Cfg)) / 2 at n2
    have ep : 0 < ∫ σ, Real.exp (S n σ) ∂(ν n : Measure Cfg) := integral_exp_pos (I n (loc_lexp _ _))
    set E := ∫ σ, Real.exp (S n σ) ∂(ν n : Measure Cfg) with hE
    set V := ∫ σ, S n σ ^ 2 ∂(ν n : Measure Cfg) with hV
    have Vq : V = α n * p ^ 2 + 2 * β n * p * q + γ n * q ^ 2 := by rw [← quad, hV]; simp only [Se]
    have Vb : V ≤ (p + q) ^ 2 * K := by
      have b1 := (abs_le.1 (bd n).2.1).2
      have pq := mul_nonneg p0 q0
      rw [Vq]
      nlinarith [mul_le_mul_of_nonneg_right (αK n) (sq_nonneg p), mul_le_mul_of_nonneg_right (γK n) (sq_nonneg q), mul_le_mul_of_nonneg_right b1 pq]
    have e2 : qf (α n) (β n) (γ n) p q = V / 2 := by unfold qf; rw [Vq]
    rw [Pi n (fun x : ℝ × ℝ => Real.exp (p * x.1 + q * x.2)) (Continuous.aestronglyMeasurable (by fun_prop)), e2]
    simp only [← Se]
    rw [← hE]
    have up : E ≤ Real.exp (V / 2) := (Real.log_le_iff_le_exp ep).1 n2
    have lo : Real.exp (V / 2 - |c n| / 24) ≤ E := (Real.le_log_iff_exp_le ep).1 (by linarith [le_abs_self (c n)])
    have l2 : Real.exp (V / 2) * (1 - |c n| / 24) ≤ Real.exp (V / 2 - |c n| / 24) := by
      rw [sub_eq_add_neg (V / 2), Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (-(|c n| / 24))]
    have vb : Real.exp (V / 2) ≤ Real.exp ((p + q) ^ 2 * K / 2) := Real.exp_le_exp.2 (by linarith)
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
    calc _ ≤ Real.exp (V / 2) * (|c n| / 24) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right vb (by positivity)
  refine (diff_gauss int sym bd key u).congr fun n => ?_
  rw [Pi n (fun x : ℝ × ℝ => Complex.exp ((u * (x.1 - x.2) : ℝ) * Complex.I)) (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [AB]
  congr 5
  have q := quad n 1 (-1)
  have e : ∀ σ, (1 * A n σ + -1 * B n σ) ^ 2 = (A n σ - B n σ) ^ 2 := fun σ => by ring
  simp only [e] at q
  rw [q]; ring

/-! ### Smeared fields -/

/-- The field smeared with `f`, on the scale `L`, divided by `√S`. -/
noncomputable def TT (S : ℝ) (L : ℕ) (f : (Fin 4 → ℝ) → ℝ) (φ : Cfg) : ℝ := (∑' x : Z4, f (fun i => x i / L) * φ x) / √S

/-- What is needed from the flat models. -/
def FlatIn (μ : ℕ → ProbabilityMeasure Cfg) (S : ℕ → ℝ) (L : ℕ → ℕ) : Prop := ∀ g : (Fin 4 → ℝ) → ℝ, Continuous g → HasCompactSupport g → (∀ y, 0 ≤ g y) →
  (∃ K : ℝ, ∀ᶠ n in atTop, ∫ σ, TT (S n) (L n) g σ ^ 2 ∂(μ n : Measure Cfg) ≤ K) ∧
  Tendsto (fun n => 3 * (∫ σ, TT (S n) (L n) g σ ^ 2 ∂(μ n : Measure Cfg)) ^ 2 - ∫ σ, TT (S n) (L n) g σ ^ 4 ∂(μ n : Measure Cfg)) atTop (𝓝 0)

/-- **Gaussian limits for finite sums.** -/
theorem dom_core (N : Nice ρ) (H : ∀ n, Below (J n) (k n) (D n)) (hM : ∀ n, Bdd ρ (J n) (M n)) (hν : ∀ n, IsLim N.law (k n) (D n) (ν n)) (hμ : ∀ n, IsLim N.law (fl (J n)) (fun _ => True) (μ n))
    {s : ℕ → Finset Z4} (hs : ∀ n, ∀ x ∈ s n, D n x) {w v : ℕ → Z4 → ℝ} (w0 : ∀ n x, 0 ≤ w n x) (v0 : ∀ n x, 0 ≤ v n x) {K : ℝ}
    (hw : ∀ n, ∫ σ, lin (s n) (w n) σ ^ 2 ∂(μ n : Measure Cfg) ≤ K) (hv : ∀ n, ∫ σ, lin (s n) (v n) σ ^ 2 ∂(μ n : Measure Cfg) ≤ K)
    (cu : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → Tendsto (fun n => 3 * (∫ σ, lin (s n) (fun x => p * w n x + q * v n x) σ ^ 2 ∂(μ n : Measure Cfg)) ^ 2
      - ∫ σ, lin (s n) (fun x => p * w n x + q * v n x) σ ^ 4 ∂(μ n : Measure Cfg)) atTop (𝓝 0)) (u : ℝ) :
    Tendsto (fun n => ∫ σ, Complex.exp ((u * lin (s n) (fun x => w n x - v n x) σ : ℝ) * Complex.I) ∂(ν n : Measure Cfg)
      - (Real.exp (-(∫ σ, lin (s n) (fun x => w n x - v n x) σ ^ 2 ∂(ν n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) :=
  dom_core_seq (fun _ => N) H hM hν hμ hs w0 v0 hw hv cu u

/-- A test function vanishes outside a cube. -/
lemma supp_cube {f : (Fin 4 → ℝ) → ℝ} (hs : HasCompactSupport f) : ∃ R : ℕ, ∀ y, f y ≠ 0 → ∀ i, |y i| ≤ R := by
  obtain ⟨r, hr⟩ := hs.isCompact.isBounded.subset_closedBall 0
  refine ⟨⌈r⌉₊, fun y hy i => ?_⟩
  have := mem_closedBall_zero_iff.1 (hr (subset_tsupport f hy))
  exact ((norm_le_pi_norm y i).trans this).trans (Nat.le_ceil r)

open Classical in
/-- The smeared field as a finite sum over sites of `D`. -/
lemma TT_lin {f : (Fin 4 → ℝ) → ℝ} {R L : ℕ} (hR : ∀ y, f y ≠ 0 → ∀ i, |y i| ≤ R) (hL : 0 < L) {D : Z4 → Prop} (hD : ∀ x : Z4, f (fun i => x i / L) ≠ 0 → D x) (S : ℝ) :
    TT S L f = lin {x ∈ zb (R * L) | D x} fun x => 1 / √S * f fun i => x i / L := by
  ext σ
  unfold TT lin
  have l : (0 : ℝ) < L := by exact_mod_cast hL
  rw [tsum_eq_sum (s := {x ∈ zb (R * L) | D x}) fun x hx => ?_, sum_div]
  · exact sum_congr rfl fun x _ => by ring
  · by_contra k
    have n : f (fun i => x i / L) ≠ 0 := fun h => k (by rw [h, zero_mul])
    refine hx (mem_filter.2 ⟨?_, hD x n⟩)
    refine Fintype.mem_piFinset.2 fun i => mem_Icc.2 ?_
    have := hR _ n i
    rw [abs_div, abs_of_pos l, div_le_iff₀ l] at this
    have : |x i| ≤ ((R * L : ℕ) : ℤ) := by exact_mod_cast this
    exact abs_le.1 this

/-- **Gaussian limits on a part of the lattice**, for laws that may change with `n`. -/
theorem dom_gauss_seq {ρ : ℕ → Measure ℝ} (N : ∀ n, Nice (ρ n)) (H : ∀ n, Below (J n) (k n) (D n)) (hM : ∀ n, Bdd (ρ n) (J n) (M n)) (hν : ∀ n, IsLim (N n).law (k n) (D n) (ν n)) (hμ : ∀ n, IsLim (N n).law (fl (J n)) (fun _ => True) (μ n))
    {S : ℕ → ℝ} {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (FI : FlatIn μ S L) {f : (Fin 4 → ℝ) → ℝ} (hc : Continuous f) (hs : HasCompactSupport f)
    (hD : ∀ n, 0 < L n → ∀ x : Z4, f (fun i => x i / L n) ≠ 0 → D n x) :
    (∃ K, ∀ᶠ n in atTop, ∫ σ, TT (S n) (L n) f σ ^ 2 ∂(ν n : Measure Cfg) ≤ K) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ σ, Complex.exp ((u * TT (S n) (L n) f σ : ℝ) * Complex.I) ∂(ν n : Measure Cfg)
      - (Real.exp (-(∫ σ, TT (S n) (L n) f σ ^ 2 ∂(ν n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  classical
  obtain ⟨R, hR⟩ := supp_cube hs
  -- positive and negative parts
  set g : ℝ → ℝ → (Fin 4 → ℝ) → ℝ := fun p q y => p * max (f y) 0 + q * max (-f y) 0 with hg
  have gc : ∀ p q, Continuous (g p q) := fun p q => by simp only [hg]; fun_prop
  have g1 : ∀ {p q y}, g p q y ≠ 0 → f y ≠ 0 := fun {p q y} h k => h (by simp [hg, k])
  have gs : ∀ p q, HasCompactSupport (g p q) := fun p q => hs.mono fun y hy => g1 hy
  have g0 : ∀ {p q}, 0 ≤ p → 0 ≤ q → ∀ y, 0 ≤ g p q y := fun hp hq y => add_nonneg (mul_nonneg hp (le_max_right _ _)) (mul_nonneg hq (le_max_right _ _))
  have fg : f = g 1 (-1) := by
    ext y; simp only [hg]
    rcases le_total 0 (f y) with k | k
    · rw [max_eq_left k, max_eq_right (by linarith)]; ring
    · rw [max_eq_right k, max_eq_left (by linarith)]; ring
  obtain ⟨⟨K₁, h1⟩, -⟩ := FI _ (gc 1 0) (gs 1 0) (g0 zero_le_one le_rfl)
  obtain ⟨⟨K₂, h2⟩, -⟩ := FI _ (gc 0 1) (gs 0 1) (g0 le_rfl zero_le_one)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hL.eventually_gt_atTop 0).and (h1.and h2))
  have K := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  set s : ℕ → Finset Z4 := fun n => {x ∈ zb (R * L (n + n₀)) | D (n + n₀) x} with hsn
  set w : ℕ → Z4 → ℝ := fun n x => 1 / √(S (n + n₀)) * g 1 0 fun i => x i / L (n + n₀) with hw
  set v : ℕ → Z4 → ℝ := fun n x => 1 / √(S (n + n₀)) * g 0 1 fun i => x i / L (n + n₀) with hv
  have T : ∀ n p q, TT (S (n + n₀)) (L (n + n₀)) (g p q) = lin (s n) fun x => p * w n x + q * v n x := fun n p q => by
    rw [TT_lin (fun y hy => hR y (g1 hy)) (K n).1 (D := D (n + n₀)) (fun x hx => hD _ (K n).1 x (g1 hx))]
    congr 1; ext x; simp only [hw, hv, hg]; ring
  have Tf : ∀ n, TT (S (n + n₀)) (L (n + n₀)) f = lin (s n) fun x => w n x - v n x := fun n => by
    conv_lhs => rw [fg]
    rw [T]; congr 1; ext x; ring
  have hsD : ∀ n, ∀ x ∈ s n, D (n + n₀) x := fun n x hx => (mem_filter.1 hx).2
  have w0 : ∀ n x, 0 ≤ w n x := fun n x => mul_nonneg (by positivity) (g0 zero_le_one le_rfl _)
  have v0 : ∀ n x, 0 ≤ v n x := fun n x => mul_nonneg (by positivity) (g0 le_rfl zero_le_one _)
  have hw2 : ∀ n, ∫ σ, lin (s n) (w n) σ ^ 2 ∂(μ (n + n₀) : Measure Cfg) ≤ max K₁ K₂ := fun n => by
    have := (K n).2.1
    rw [T] at this
    simp only [one_mul, zero_mul, add_zero] at this
    exact this.trans (le_max_left _ _)
  have hv2 : ∀ n, ∫ σ, lin (s n) (v n) σ ^ 2 ∂(μ (n + n₀) : Measure Cfg) ≤ max K₁ K₂ := fun n => by
    have := (K n).2.2
    rw [T] at this
    simp only [one_mul, zero_mul, zero_add] at this
    exact this.trans (le_max_right _ _)
  constructor
  · refine ⟨2 * max K₁ K₂ + 2 * max K₁ K₂, ?_⟩
    rw [eventually_atTop]
    refine ⟨n₀, fun m hm => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Tf]
    have I : ∀ {F : Cfg → ℝ}, Loc (s n) F → Integrable F (ν (n + n₀) : Measure Cfg) := fun hF => lim_int (N _) (H _) (hM _) (hν _) hF
    have i1 := (I ((lin_loc (s n) (w n)).pow 2)).const_mul 2
    have i2 := (I ((lin_loc (s n) (v n)).pow 2)).const_mul 2
    have a1 := (cmp (N _) (H _) (hM _) (hν (n + n₀)) (hμ _) (hsD n) (w0 n)).1.trans (hw2 n)
    have a2 := (cmp (N _) (H _) (hM _) (hν (n + n₀)) (hμ _) (hsD n) (v0 n)).1.trans (hv2 n)
    refine (integral_mono (I ((lin_loc _ _).pow 2)) (i1.add i2) fun σ => ?_).trans ?_
    · have := lin_comb (s n) (w n) (v n) 1 (-1) σ
      simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at this
      simp only [Pi.add_apply, this]
      nlinarith [sq_nonneg (lin (s n) (w n) σ + lin (s n) (v n) σ)]
    · rw [integral_add' i1 i2, integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left a1 zero_le_two) (mul_le_mul_of_nonneg_left a2 zero_le_two)
  · intro u
    rw [← tendsto_add_atTop_iff_nat n₀]
    have := dom_core_seq (ρ := fun n => ρ (n + n₀)) (J := fun n => J (n + n₀)) (k := fun n => k (n + n₀)) (D := fun n => D (n + n₀)) (M := fun n => M (n + n₀)) (ν := fun n => ν (n + n₀)) (μ := fun n => μ (n + n₀)) (fun n => N _) (fun n => H _)
      (fun n => hM _) (fun n => hν _) (fun n => hμ _) hsD w0 v0 hw2 hv2 (fun p q hp hq => ?_) u
    · refine this.congr fun n => ?_
      rw [Tf]
    · have := ((FI _ (gc p q) (gs p q) (g0 hp hq)).2).comp (tendsto_add_atTop_nat n₀)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, T]

/-- **Gaussian limits on a part of the lattice.** -/
theorem dom_gauss (N : Nice ρ) (H : ∀ n, Below (J n) (k n) (D n)) (hM : ∀ n, Bdd ρ (J n) (M n)) (hν : ∀ n, IsLim N.law (k n) (D n) (ν n)) (hμ : ∀ n, IsLim N.law (fl (J n)) (fun _ => True) (μ n))
    {S : ℕ → ℝ} {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (FI : FlatIn μ S L) {f : (Fin 4 → ℝ) → ℝ} (hc : Continuous f) (hs : HasCompactSupport f)
    (hD : ∀ n, 0 < L n → ∀ x : Z4, f (fun i => x i / L n) ≠ 0 → D n x) :
    (∃ K, ∀ᶠ n in atTop, ∫ σ, TT (S n) (L n) f σ ^ 2 ∂(ν n : Measure Cfg) ≤ K) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ σ, Complex.exp ((u * TT (S n) (L n) f σ : ℝ) * Complex.I) ∂(ν n : Measure Cfg)
      - (Real.exp (-(∫ σ, TT (S n) (L n) f σ ^ 2 ∂(ν n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) :=
  dom_gauss_seq (fun _ => N) H hM hν hμ hL FI hc hs hD

end seq

end DSTriviality.Dom
