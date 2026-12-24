module

public import DSTriviality.BridgeAdS

/-!
# Gaussian limits from bounds for the model itself

`DomGauss.lean` compares a model on a part of the lattice with the flat model.  If its couplings are larger, this is not possible, and the bounds for the variance and for `3⟨T²⟩² - ⟨T⁴⟩` must come from
elsewhere (`DomIn`).  The arguments are the same.

* `core_abs`, `gauss_dom`: characteristic functions.
* `lim_gauss`, `lim_exist`: limits in law, for fields with any normalisation `S`.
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

section seq
variable {J : ℕ → ℝ≥0} {k : ℕ → Z4 → Z4 → ℝ} {D : ℕ → Z4 → Prop} {M : ℕ → ℝ} {ν μ : ℕ → ProbabilityMeasure Cfg}

/-- **Gaussian limits for finite sums**, from bounds for the model itself.  The flat models `μ` only serve for Newman's inequalities. -/
theorem core_abs {ρ : ℕ → Measure ℝ} (N : ∀ n, Nice (ρ n)) (H : ∀ n, Below (J n) (k n) (D n)) (hM : ∀ n, Bdd (ρ n) (J n) (M n)) (hν : ∀ n, IsLim (N n).law (k n) (D n) (ν n)) (hμ : ∀ n, IsLim (N n).law (fl (J n)) (fun _ => True) (μ n))
    {s : ℕ → Finset Z4} (hs : ∀ n, ∀ x ∈ s n, D n x) {w v : ℕ → Z4 → ℝ} (w0 : ∀ n x, 0 ≤ w n x) (v0 : ∀ n x, 0 ≤ v n x) {K : ℝ}
    (hw : ∀ n, ∫ σ, lin (s n) (w n) σ ^ 2 ∂(ν n : Measure Cfg) ≤ K) (hv : ∀ n, ∫ σ, lin (s n) (v n) σ ^ 2 ∂(ν n : Measure Cfg) ≤ K)
    (cu : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → Tendsto (fun n => 3 * (∫ σ, lin (s n) (fun x => p * w n x + q * v n x) σ ^ 2 ∂(ν n : Measure Cfg)) ^ 2
      - ∫ σ, lin (s n) (fun x => p * w n x + q * v n x) σ ^ 4 ∂(ν n : Measure Cfg)) atTop (𝓝 0)) (u : ℝ) :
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
  have αK : ∀ n, α n ≤ K := hw
  have γK : ∀ n, γ n ≤ K := hv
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
    set c : ℕ → ℝ := fun n => 3 * (∫ σ, S n σ ^ 2 ∂(ν n : Measure Cfg)) ^ 2 - ∫ σ, S n σ ^ 4 ∂(ν n : Measure Cfg) with hc
    have cl : Tendsto (fun n => Real.exp ((p + q) ^ 2 * K / 2) * (|c n| / 24)) atTop (𝓝 0) := by
      have := ((cu p q p0 q0).abs.div_const 24).const_mul (Real.exp ((p + q) ^ 2 * K / 2))
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) cl
    obtain ⟨-, -, n1, n2⟩ := cmp (N n) (H n) (hM n) (hν n) (hμ n) (hs n) (w := fun x => p * w n x + q * v n x) fun x => add_nonneg (mul_nonneg p0 (w0 n x)) (mul_nonneg q0 (v0 n x))
    have c1 : 3 * (∫ σ, S n σ ^ 2 ∂(ν n : Measure Cfg)) ^ 2 - ∫ σ, S n σ ^ 4 ∂(ν n : Measure Cfg) ≤ c n := le_rfl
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

/-- What is needed from the model itself: for test functions `g ≥ 0` with support in that of `f` the variance is bounded, and `3⟨T²⟩² - ⟨T⁴⟩ → 0`. -/
def DomIn (f : (Fin 4 → ℝ) → ℝ) (ν : ℕ → ProbabilityMeasure Cfg) (S : ℕ → ℝ) (L : ℕ → ℕ) : Prop := ∀ g : (Fin 4 → ℝ) → ℝ, Continuous g → HasCompactSupport g → (∀ y, 0 ≤ g y) →
  (∀ y, g y ≠ 0 → f y ≠ 0) →
  (∃ K : ℝ, ∀ᶠ n in atTop, ∫ σ, TT (S n) (L n) g σ ^ 2 ∂(ν n : Measure Cfg) ≤ K) ∧
  Tendsto (fun n => 3 * (∫ σ, TT (S n) (L n) g σ ^ 2 ∂(ν n : Measure Cfg)) ^ 2 - ∫ σ, TT (S n) (L n) g σ ^ 4 ∂(ν n : Measure Cfg)) atTop (𝓝 0)

/-- **Gaussian limits on a part of the lattice**, from bounds for the model itself. -/
theorem gauss_dom {ρ : ℕ → Measure ℝ} (N : ∀ n, Nice (ρ n)) (H : ∀ n, Below (J n) (k n) (D n)) (hM : ∀ n, Bdd (ρ n) (J n) (M n)) (hν : ∀ n, IsLim (N n).law (k n) (D n) (ν n)) (hμ : ∀ n, IsLim (N n).law (fl (J n)) (fun _ => True) (μ n))
    {S : ℕ → ℝ} {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {f : (Fin 4 → ℝ) → ℝ} (FI : DomIn f ν S L) (hc : Continuous f) (hs : HasCompactSupport f)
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
  obtain ⟨⟨K₁, h1⟩, -⟩ := FI _ (gc 1 0) (gs 1 0) (g0 zero_le_one le_rfl) fun y hy => g1 hy
  obtain ⟨⟨K₂, h2⟩, -⟩ := FI _ (gc 0 1) (gs 0 1) (g0 le_rfl zero_le_one) fun y hy => g1 hy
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
  have hw2 : ∀ n, ∫ σ, lin (s n) (w n) σ ^ 2 ∂(ν (n + n₀) : Measure Cfg) ≤ max K₁ K₂ := fun n => by
    have := (K n).2.1
    rw [T] at this
    simp only [one_mul, zero_mul, add_zero] at this
    exact this.trans (le_max_left _ _)
  have hv2 : ∀ n, ∫ σ, lin (s n) (v n) σ ^ 2 ∂(ν (n + n₀) : Measure Cfg) ≤ max K₁ K₂ := fun n => by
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
    have a1 := hw2 n
    have a2 := hv2 n
    refine (integral_mono (I ((lin_loc _ _).pow 2)) (i1.add i2) fun σ => ?_).trans ?_
    · have := lin_comb (s n) (w n) (v n) 1 (-1) σ
      simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at this
      simp only [Pi.add_apply, this]
      nlinarith [sq_nonneg (lin (s n) (w n) σ + lin (s n) (v n) σ)]
    · rw [integral_add' i1 i2, integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left a1 zero_le_two) (mul_le_mul_of_nonneg_left a2 zero_le_two)
  · intro u
    rw [← tendsto_add_atTop_iff_nat n₀]
    have := core_abs (ρ := fun n => ρ (n + n₀)) (J := fun n => J (n + n₀)) (k := fun n => k (n + n₀)) (D := fun n => D (n + n₀)) (M := fun n => M (n + n₀)) (ν := fun n => ν (n + n₀)) (μ := fun n => μ (n + n₀)) (fun n => N _) (fun n => H _)
      (fun n => hM _) (fun n => hν _) (fun n => hμ _) hsD w0 v0 hw2 hv2 (fun p q hp hq => ?_) u
    · refine this.congr fun n => ?_
      rw [Tf]
    · have := ((FI _ (gc p q) (gs p q) (g0 hp hq) fun y hy => g1 hy).2).comp (tendsto_add_atTop_nat n₀)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, T]

end seq

end DSTriviality.Dom

open DSTriviality DSTriviality.Flat DSTriviality.Dom ProbabilityTheory MeasureTheory Filter Topology
open DSTriviality.Current (Z4 zb nrm mem_zb)
open DSTriviality.Phi4 (Cfg)
open scoped NNReal ENNReal

namespace FlatTriviality

section lim
variable {S : ℕ → ℝ} {L : ℕ → ℕ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hL : Tendsto L atTop atTop)
  (near : ∀ F : (Fin 4 → ℝ) → ℝ, Continuous F → HasCompactSupport F → tsupport F ⊆ {y | 0 < y 3} →
    (∃ C, ∀ᶠ n in atTop, ∫ φ, TT (S n) (L n) F φ ^ 2 ∂(σ n : Measure Cfg) ≤ C) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * TT (S n) (L n) F φ : ℝ) * Complex.I) ∂(σ n : Measure Cfg)
      - (Real.exp (-(∫ φ, TT (S n) (L n) F φ ^ 2 ∂(σ n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0))
include hL near

/-- **Limits are Gaussian.** -/
theorem lim_gauss {k : ℕ} {f : Fin k → (Fin 4 → ℝ) → ℝ} (hf : ∀ i, Inside (f i)) {ν : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (fun i => TA (S n) (L n) (f i) φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ)))))
    (c : Fin k → ℝ) : ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  set F : (Fin 4 → ℝ) → ℝ := fun y => ∑ i, c i * ww (f i) y with hF
  have Fn : ∀ {y}, F y ≠ 0 → ∃ i, ww (f i) y ≠ 0 := fun {y} hy => by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact ⟨i, right_ne_zero_of_mul hi⟩
  have Fc : Continuous F := continuous_finsetSum _ fun i _ => (ww_cont (hf i)).const_mul _
  have Fs : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion fun i => (ww_supp (hf i)).isCompact) fun y hy => ?_
    obtain ⟨i, hi⟩ := Fn hy
    exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩
  obtain ⟨⟨C, hC⟩, b⟩ := near F Fc Fs <| by
    refine (closure_minimal (t := ⋃ i, tsupport (ww (f i))) (fun y hy => ?_) (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)).trans (Set.iUnion_subset fun i => (ww_ts (f i)).trans (hf i).2.2)
    obtain ⟨i, hi⟩ := Fn hy
    exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩
  set V : ℕ → ℝ := fun n => ∫ φ, TT (S n) (L n) F φ ^ 2 ∂(σ n : Measure Cfg) with hV
  have Vb : ∀ᶠ n in atTop, V n ∈ Set.Icc 0 C := hC.mono fun n h => ⟨integral_nonneg fun _ => sq_nonneg _, h⟩
  obtain ⟨v, hv, φ, hφ, Lv⟩ := isCompact_Icc.tendsto_subseq' Vb.frequently
  refine ⟨v.toNNReal, ?_⟩
  have mc : Measurable fun x : Fin k → ℝ => ∑ i, c i * x i := by fun_prop
  have : IsProbabilityMeasure ((ν : Measure (Fin k → ℝ)).map fun x => ∑ i, c i * x i) := (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun ?_
  ext u
  rw [charFun_gaussianReal, charFun_apply_real, integral_map mc.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  let E : BoundedContinuousFunction (Fin k → ℝ) ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I)) (by fun_prop) 1 fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have l1 := (lim E).comp hφ.tendsto_atTop
  have l2 := (b u).comp hφ.tendsto_atTop
  have l3 : Tendsto (fun m => (Real.exp (-V (φ m) * u ^ 2 / 2) : ℂ)) atTop (𝓝 (Real.exp (-v * u ^ 2 / 2) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((Lv.neg.mul_const _).div_const 2))
  have l4 := l2.add l3
  rw [zero_add] at l4
  have e := tendsto_nhds_unique l1 (l4.congr' ?_)
  · have e' : ∫ x, Complex.exp ((u : ℂ) * ((∑ i, c i * x i : ℝ) : ℂ) * Complex.I) ∂(ν : Measure (Fin k → ℝ)) = (Real.exp (-v * u ^ 2 / 2) : ℂ) := by
      rw [← e]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change _ = Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I)
      push_cast; rfl
    rw [e', Real.coe_toNNReal v hv.1]
    push_cast; congr 1; ring
  · filter_upwards [hφ.tendsto_atTop.eventually (hL.eventually_gt_atTop 0)] with m hm
    simp only [Function.comp_apply]
    change _ - (Real.exp (-V (φ m) * u ^ 2 / 2) : ℂ) + _ = _
    rw [sub_add_cancel]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    change _ = Complex.exp ((u * ∑ i, c i * TA (S (φ m)) (L (φ m)) (f i) τ : ℝ) * Complex.I)
    simp only [fun i => TA_TT (hf i)]
    rw [← TT_sum (fun i => ww_supp (hf i)) hm]

/-- **Limits along subsequences exist.** -/
theorem lim_exist (int : ∀ n (t : Finset Z4) (w : Z4 → ℝ), Integrable (fun φ => lin t w φ ^ 2) (σ n : Measure Cfg)) {k : ℕ} {f : Fin k → (Fin 4 → ℝ) → ℝ} (hf : ∀ i, Inside (f i)) :
    ∃ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono s ∧
      ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (fun i => TA (S (s n)) (L (s n)) (f i) φ) ∂(σ (s n) : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ)))) := by
  have T : ∀ i, ∃ C, ∀ᶠ n in atTop, ∫ φ, TA (S n) (L n) (f i) φ ^ 2 ∂(σ n : Measure Cfg) ≤ C := fun i => by
    simp only [TA_TT (hf i)]
    exact (near _ (ww_cont (hf i)) (ww_supp (hf i)) ((ww_ts (f i)).trans (hf i).2.2)).1
  choose C hC using T
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hL.eventually_gt_atTop 0).and (eventually_all.2 hC))
  have G := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  set X : ℕ → Cfg → Fin k → ℝ := fun n φ i => TA (S (n + n₀)) (L (n + n₀)) (f i) φ with hX
  have Xl : ∀ n i, ∃ (t : Finset Z4) (w : Z4 → ℝ), (fun φ => X n φ i) = lin t w := fun n i => by
    obtain ⟨t, w, h⟩ := TT_meas (ww_supp (hf i)) (G n).1 (S (n + n₀))
    exact ⟨t, w, by rw [← h]; ext φ; exact TA_TT (hf i) _ _ _⟩
  have Xm : ∀ n, Measurable (X n) := fun n => measurable_pi_iff.2 fun i => by obtain ⟨t, w, h⟩ := Xl n i; rw [h]; exact (lin_loc t w).1.measurable
  have Xi : ∀ n i, Integrable (fun φ => X n φ i ^ 2) (σ (n + n₀) : Measure Cfg) := fun n i => by
    obtain ⟨t, w, h⟩ := Xl n i
    have := int (n + n₀) t w
    simpa only [← h] using this
  let P : ℕ → ProbabilityMeasure (Fin k → ℝ) := fun n => ⟨(σ (n + n₀) : Measure Cfg).map (X n), (Measure.isProbabilityMeasure_map_iff (Xm n).aemeasurable).2 inferInstance⟩
  have tight : IsTightMeasureSet {((μ : ProbabilityMeasure (Fin k → ℝ)) : Measure (Fin k → ℝ)) | μ ∈ Set.range P} := by
    refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
    have up : Tendsto (fun r : ℝ => ENNReal.ofReal ((∑ i, C i) / r ^ 2)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_const_nhds (x := (∑ i, C i : ℝ)) |>.div_atTop (tendsto_pow_atTop (two_ne_zero)))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine iSup₂_le fun μ' hμ' => ?_
    obtain ⟨_, ⟨n, rfl⟩, rfl⟩ := hμ'
    set Q : Cfg → ℝ := fun φ => ∑ i, X n φ i ^ 2 with hQ
    have q0 : ∀ φ, 0 ≤ Q φ := fun φ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have QI : Integrable Q (σ (n + n₀) : Measure Cfg) := integrable_finsetSum _ fun i _ => Xi n i
    have qi : ∫ φ, Q φ ∂(σ (n + n₀) : Measure Cfg) ≤ ∑ i, C i := by
      rw [hQ, integral_finsetSum _ fun i _ => Xi n i]
      exact Finset.sum_le_sum fun i _ => (G n).2 i
    have M := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ q0) QI (r ^ 2)
    change (σ (n + n₀) : Measure Cfg).map (X n) {x | r < ‖x‖} ≤ _
    rw [Measure.map_apply (Xm n) (measurableSet_lt measurable_const measurable_norm)]
    have sub : X n ⁻¹' {x | r < ‖x‖} ⊆ {φ | r ^ 2 ≤ Q φ} := fun φ hφ => by
      have hφ : r < ‖X n φ‖ := hφ
      change r ^ 2 ≤ Q φ
      by_contra k'
      rw [not_le] at k'
      refine absurd hφ (not_lt.2 ((pi_norm_le_iff_of_nonneg hr.le).2 fun i => ?_))
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ hr.le
      exact (Finset.single_le_sum (f := fun i => X n φ i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans k'.le
    refine (measure_mono sub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact M.trans qi
  obtain ⟨ν, -, ψ, hψ, Lm⟩ := (isCompact_closure_of_isTightMeasureSet tight).tendsto_subseq (x := P) fun m => subset_closure ⟨m, rfl⟩
  refine ⟨fun m => ψ m + n₀, ν, fun x y h => Nat.add_lt_add_right (hψ h) n₀, fun F => ?_⟩
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 Lm F).congr fun m => ?_
  exact integral_map (Xm (ψ m)).aemeasurable F.continuous.aestronglyMeasurable

end lim

end FlatTriviality
