import DSTriviality.QuarticSteps

/-!
# Step (3) of Theorem 6, first half

`U = √λ ∑ m χ²`, `X = U - V Y²`.  From (L), iterated three times in two arguments, `Cov(X, Y²) ≥ -o(1)`, and hence
`Var X ≤ Cov(X, U) + o(1)`.  This is the only place where the monotonicity of `|U₄|` (`CJN`) is used.
-/

open MeasureTheory Filter Topology Real Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Propagator

universe u

section one
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (K : Matrix ι ι ℝ)
include hl

lemma avg_add' {p q : (ι → ℝ) → ℝ} (hp : Tame p) (hq : Tame q) :
    avg lam b K (fun φ => p φ + q φ) = avg lam b K p + avg lam b K q := by
  rw [avg_eq, avg_eq, avg_eq, ← add_div]; congr 1
  unfold wI
  rw [← integral_add (tame_int hl K hp) (tame_int hl K hq)]
  congr 1; ext φ; ring

omit hl in
lemma avg_smul' (c : ℝ) (p : (ι → ℝ) → ℝ) : avg lam b K (fun φ => c * p φ) = c * avg lam b K p := by
  rw [avg_eq, avg_eq, ← mul_div_assoc]; congr 1
  unfold wI; rw [← integral_const_mul]; congr 1; ext φ; ring

lemma avg_sub' {p q : (ι → ℝ) → ℝ} (hp : Tame p) (hq : Tame q) :
    avg lam b K (fun φ => p φ - q φ) = avg lam b K p - avg lam b K q := by
  have := avg_add' (b := b) hl K hp ((Tame.const (-1)).mul hq)
  rw [avg_smul'] at this
  rw [sub_eq_add_neg, neg_eq_neg_one_mul, ← this]
  congr 1; ext φ; ring

lemma avg_nonneg' {p : (ι → ℝ) → ℝ} (hp : ∀ φ, 0 ≤ p φ) : 0 ≤ avg lam b K p := by
  rw [avg_eq]
  exact div_nonneg (integral_nonneg fun φ => mul_nonneg (hp φ) (exp_pos _).le) (wI_one_pos hl b K).le

/-- Cauchy--Schwarz. -/
lemma avg_cs {p q : (ι → ℝ) → ℝ} (hp : Tame p) (hq : Tame q) :
    avg lam b K (fun φ => p φ * q φ) ^ 2 ≤ avg lam b K (fun φ => p φ ^ 2) * avg lam b K (fun φ => q φ ^ 2) := by
  have tp : Tame fun φ => p φ ^ 2 := by simpa only [sq] using hp.mul hp
  have tq : Tame fun φ => q φ ^ 2 := by simpa only [sq] using hq.mul hq
  have key : ∀ s t : ℝ, 0 ≤ s ^ 2 * avg lam b K (fun φ => p φ ^ 2) + (2 * s * t) * avg lam b K (fun φ => p φ * q φ)
      + t ^ 2 * avg lam b K (fun φ => q φ ^ 2) := fun s t => by
    have e : (fun φ => (s * p φ + t * q φ) ^ 2)
        = fun φ => (s ^ 2 * p φ ^ 2 + (2 * s * t) * (p φ * q φ)) + t ^ 2 * q φ ^ 2 := by ext φ; ring
    have h := avg_nonneg' (b := b) hl K (p := fun φ => (s * p φ + t * q φ) ^ 2) fun φ => sq_nonneg _
    rwa [e, avg_add' hl K (((Tame.const _).mul tp).add ((Tame.const _).mul (hp.mul hq))) ((Tame.const _).mul tq),
      avg_add' hl K ((Tame.const _).mul tp) ((Tame.const _).mul (hp.mul hq)), avg_smul', avg_smul', avg_smul'] at h
  set P := avg lam b K fun φ => p φ ^ 2
  set Q := avg lam b K fun φ => q φ ^ 2
  set R := avg lam b K fun φ => p φ * q φ
  have P0 : 0 ≤ P := by simpa using key 1 0
  have Q0 : 0 ≤ Q := by simpa using key 0 1
  rcases Q0.eq_or_lt with h | h
  · rcases P0.eq_or_lt with h' | h'
    · have a := key 1 1; have b := key 1 (-1)
      rw [← h, ← h'] at a b
      have : R = 0 := by linarith
      rw [this, ← h]; simp
    · have a := key R (-P)
      rw [← h] at a ⊢
      nlinarith
  · have a := key Q (-R)
    nlinarith

lemma tame_lin (a : ι → ℝ) : Tame fun φ : ι → ℝ => ∑ x, a x * φ x := by
  have h : ∀ s : Finset ι, Tame (fun φ : ι → ℝ => ∑ x ∈ s, a x * φ x) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using Tame.const (ι := ι) 0
    | insert i s hi ih => simp only [sum_insert hi]; exact ((Tame.const _).mul (.coord i)).add ih
  exact h _

lemma tame_npow {p : (ι → ℝ) → ℝ} (hp : Tame p) (n : ℕ) : Tame fun φ => p φ ^ n := by
  induction n with
  | zero => simpa using Tame.const (ι := ι) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hp

lemma avg_two (a1 a2 : ι → ℝ) : avg lam b K (fun φ => (∑ x, a1 x * φ x) * ∑ x, a2 x * φ x)
    = ∑ x, ∑ y, a1 x * a2 y * S2 lam b K x y := by
  have e : (fun φ : ι → ℝ => (∑ x, a1 x * φ x) * ∑ x, a2 x * φ x) = fun φ => ∑ q : ι × ι, (a1 q.1 * a2 q.2) * (φ q.1 * φ q.2) := by
    ext φ; rw [sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e, avg_lin _ hl K _ (p := fun (q : ι × ι) φ => φ q.1 * φ q.2) fun q => (Tame.coord q.1).mul (.coord q.2),
    Fintype.sum_prod_type]
  rfl

/-- The fourth cumulant of four linear functions of the field. -/
lemma cum4 (a1 a2 a3 a4 : ι → ℝ) :
    ∑ x, ∑ j, ∑ k, ∑ l, a1 x * a2 j * a3 k * a4 l * -U4 lam b K x j k l
      = avg lam b K (fun φ => (∑ x, a1 x * φ x) * ∑ x, a2 x * φ x) * avg lam b K (fun φ => (∑ x, a3 x * φ x) * ∑ x, a4 x * φ x)
        + avg lam b K (fun φ => (∑ x, a1 x * φ x) * ∑ x, a3 x * φ x) * avg lam b K (fun φ => (∑ x, a2 x * φ x) * ∑ x, a4 x * φ x)
        + avg lam b K (fun φ => (∑ x, a1 x * φ x) * ∑ x, a4 x * φ x) * avg lam b K (fun φ => (∑ x, a2 x * φ x) * ∑ x, a3 x * φ x)
        - avg lam b K (fun φ => (∑ x, a1 x * φ x) * (∑ x, a2 x * φ x) * (∑ x, a3 x * φ x) * ∑ x, a4 x * φ x) := by
  have e : (fun φ : ι → ℝ => (∑ x, a1 x * φ x) * (∑ x, a2 x * φ x) * (∑ x, a3 x * φ x) * ∑ x, a4 x * φ x)
      = fun φ => ∑ q : ι × ι × ι × ι, (a1 q.1 * a2 q.2.1 * a3 q.2.2.1 * a4 q.2.2.2) * (φ q.1 * φ q.2.1 * φ q.2.2.1 * φ q.2.2.2) := by
    ext φ
    simp only [Fintype.sum_prod_type]
    have four : ∀ f1 f2 f3 f4 : ι → ℝ, ∑ a, ∑ b, ∑ c, ∑ d, f1 a * (f2 b * (f3 c * f4 d))
        = (∑ a, f1 a) * ((∑ a, f2 a) * ((∑ a, f3 a) * ∑ a, f4 a)) := fun f1 f2 f3 f4 => by
      simp only [← mul_sum, ← sum_mul]
    have h := four (fun x => a1 x * φ x) (fun x => a2 x * φ x) (fun x => a3 x * φ x) (fun x => a4 x * φ x)
    rw [mul_assoc, mul_assoc, ← h]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
  have f4 : avg lam b K (fun φ => (∑ x, a1 x * φ x) * (∑ x, a2 x * φ x) * (∑ x, a3 x * φ x) * ∑ x, a4 x * φ x)
      = ∑ x, ∑ j, ∑ k, ∑ l, a1 x * a2 j * a3 k * a4 l * S4 lam b K x j k l := by
    rw [e, avg_lin _ hl K _ (p := fun (q : ι × ι × ι × ι) φ => φ q.1 * φ q.2.1 * φ q.2.2.1 * φ q.2.2.2) fun q =>
      (((Tame.coord q.1).mul (.coord q.2.1)).mul (.coord q.2.2.1)).mul (.coord q.2.2.2)]
    simp only [Fintype.sum_prod_type]; rfl
  have p1 : ∑ x, ∑ j, ∑ k, ∑ l, a1 x * a2 j * a3 k * a4 l * (S2 lam b K x j * S2 lam b K k l)
      = (∑ x, ∑ y, a1 x * a2 y * S2 lam b K x y) * ∑ x, ∑ y, a3 x * a4 y * S2 lam b K x y := by
    simp only [sum_mul]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have p2 : ∑ x, ∑ j, ∑ k, ∑ l, a1 x * a2 j * a3 k * a4 l * (S2 lam b K x k * S2 lam b K j l)
      = (∑ x, ∑ y, a1 x * a3 y * S2 lam b K x y) * ∑ x, ∑ y, a2 x * a4 y * S2 lam b K x y := by
    simp only [sum_mul]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have p3 : ∑ x, ∑ j, ∑ k, ∑ l, a1 x * a2 j * a3 k * a4 l * (S2 lam b K x l * S2 lam b K j k)
      = (∑ x, ∑ y, a1 x * a4 y * S2 lam b K x y) * ∑ x, ∑ y, a2 x * a3 y * S2 lam b K x y := by
    simp only [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    have : ∀ j, ∑ k, ∑ l, a1 x * a2 j * a3 k * a4 l * (S2 lam b K x l * S2 lam b K j k)
        = ∑ l, ∑ k, a1 x * a2 j * a3 k * a4 l * (S2 lam b K x l * S2 lam b K j k) := fun j => sum_comm
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [avg_two hl, avg_two hl, avg_two hl, avg_two hl, avg_two hl, avg_two hl, f4, ← p1, ← p2, ← p3]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold U4; ring

end one

section six
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {lam b m : ι → ℝ} (hl : ∀ i, 0 < lam i) {K : Matrix ι ι ℝ}
  (hK : EntryNonneg K) (sK : K.IsSymm) (m0 : ∀ x, 0 ≤ m x)
include hl hK sK m0

lemma W4_nonneg : 0 ≤ W4 lam b m K :=
  sum_nonneg fun x _ => mul_nonneg (m0 x) (sum_nonneg fun j _ => mul_nonneg (m0 j) (sum_nonneg fun k _ => mul_nonneg (m0 k)
    (sum_nonneg fun l _ => mul_nonneg (m0 l) (neg_nonneg.2 (lebowitz hl hK x j k l)))))

lemma pos_lin : Pos fun φ : ι → ℝ => ∑ x, m x * φ x := .sum _ fun i => (Pos.const (m0 i)).mul (.coord i)

/-- Fourth moment. -/
lemma mom4 : avg lam b K (fun φ => (∑ x, m x * φ x) ^ 4) ≤ 3 * tot m (S2 lam b K) ^ 2 := by
  have h := mean4 (b := b) hl m K
  rw [mean2 hl] at h
  linarith [W4_nonneg (b := b) hl hK sK m0]

/-- **Sixth moment**, `⟨S⁶⟩ ≤ 15 ⟨S²⟩³`, from the random-walk representation. -/
lemma mom6 : avg lam b K (fun φ => (∑ x, m x * φ x) ^ 6) ≤ 15 * tot m (S2 lam b K) ^ 3 := by
  set S : (ι → ℝ) → ℝ := fun φ => ∑ x, m x * φ x with hS
  have tS : Tame S := tame_lin hl m
  have pS : ∀ n : ℕ, Pos fun φ => S φ ^ n := fun n => by
    induction n with
    | zero => simpa only [pow_zero] using (Pos.const zero_le_one : Pos fun _ : ι → ℝ => (1:ℝ))
    | succ n ih => simpa only [pow_succ] using ih.mul (pos_lin hl hK sK m0)
  have g2 := S2_nonneg (b := b) hl hK
  set T := tot m (S2 lam b K) with hT
  have T0 : 0 ≤ T := sum_nonneg fun y _ => mul_nonneg (m0 y) (sum_nonneg fun x _ => mul_nonneg (m0 x) (g2 x y))
  have dS : ∀ x φ, HasLineDerivAt ℝ (fun φ => S φ ^ 5) (∑ j, if x = j then 5 * m j * S φ ^ 4 else 0) φ (Pi.single x 1) := fun x φ => by
    have h1 : HasLineDerivAt ℝ S (m x) φ (Pi.single x 1) := by
      unfold HasLineDerivAt
      simp only [hS, single_at]
      have : HasDerivAt (fun t : ℝ => ∑ i, m i * (φ i + t * if i = x then 1 else 0)) (∑ i, m i * if i = x then 1 else 0) 0 :=
        HasDerivAt.fun_sum fun i _ => ((((hasDerivAt_id (0:ℝ)).mul_const _).const_add (φ i)).const_mul (m i)).congr_deriv (by ring)
      exact this.congr_deriv (by simp)
    unfold HasLineDerivAt at h1 ⊢
    refine (h1.pow 5).congr_deriv ?_
    simp; ring
  have one : ∀ x, avg lam b K (fun φ => φ x * S φ ^ 5) ≤ 15 * T ^ 2 * ∑ j, m j * S2 lam b K x j := fun x => by
    have h := walk_avg hl hK sK (κ := ι) id (p := fun φ => S φ ^ 5) (q := fun j φ => 5 * m j * S φ ^ 4) (tame_npow hl tS 5)
      (fun j => (Tame.const _).mul (tame_npow hl tS 4)) dS
      (fun b j => by rw [avg_smul']; exact mul_nonneg (by have := m0 j; positivity) (griffiths hl hK (pS 4) (tame_npow hl tS 4)))
      (fun b z => griffiths hl hK ((Pos.coord z).mul (pS 5)) ((Tame.coord z).mul (tame_npow hl tS 5))) b x
    have bd : ∀ j, Walk.wks (Je K) x (id j) (fun t => zE lam b K t * ENNReal.ofReal (avg lam (shb lam b t) K fun φ => 5 * m j * S φ ^ 4))
        ≤ ENNReal.ofReal (15 * T ^ 2 * (m j * S2 lam b K x j)) := fun j => by
      have c0 : 0 ≤ 15 * T ^ 2 * m j := by have := m0 j; positivity
      calc _ ≤ Walk.wks (Je K) x j (fun t => ENNReal.ofReal (15 * T ^ 2 * m j) * zE lam b K t) := by
            refine Walk.wks_mono _ _ _ fun t ht => ?_
            rw [mul_comm]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            rw [avg_smul']
            have t1 := mom4 (b := shb lam b t) hl hK sK m0
            have t2 : tot m (S2 lam (shb lam b t) K) ≤ T := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
              (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (S2_shb_le hl hK sK b ht x y) (m0 x)) (m0 y)
            have t0 : 0 ≤ tot m (S2 lam (shb lam b t) K) := sum_nonneg fun y _ => mul_nonneg (m0 y)
              (sum_nonneg fun x _ => mul_nonneg (m0 x) (S2_nonneg hl hK x y))
            have t3 : tot m (S2 lam (shb lam b t) K) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ t0 t2 2
            have := mul_le_mul_of_nonneg_left (t1.trans (mul_le_mul_of_nonneg_left t3 (by norm_num : (0:ℝ) ≤ 3)))
              (by have := m0 j; positivity : 0 ≤ 5 * m j)
            linarith
        _ = ENNReal.ofReal (15 * T ^ 2 * m j) * gE lam b K x j := by rw [Walk.wks_mul _ _ _ (zE_meas b), ← rep2 hl hK sK]
        _ = _ := by unfold gE; rw [← ENNReal.ofReal_mul c0]; congr 1; ring
    have h2 := h.trans_le (sum_le_sum fun j _ => bd j)
    have nn : ∀ j, 0 ≤ 15 * T ^ 2 * (m j * S2 lam b K x j) := fun j => mul_nonneg (by positivity) (mul_nonneg (m0 j) (g2 x j))
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => nn j] at h2
    have := (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun j _ => nn j)).1 h2
    rwa [← mul_sum] at this
  have e : (fun φ => S φ ^ 6) = fun φ => ∑ x, m x * (φ x * S φ ^ 5) := by
    ext φ
    have : ∑ x, m x * (φ x * S φ ^ 5) = S φ * S φ ^ 5 := by simp only [hS]; rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    rw [this]; ring
  rw [e, avg_lin _ hl K _ fun x => (Tame.coord x).mul (tame_npow hl tS 5)]
  calc _ ≤ ∑ x, m x * (15 * T ^ 2 * ∑ j, m j * S2 lam b K x j) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (one x) (m0 x)
    _ = 15 * T ^ 2 * T := by
        have : T = ∑ x, m x * ∑ j, m j * S2 lam b K x j := by
          rw [hT]; unfold tot bar
          exact sum_congr rfl fun _ _ => by congr 1; exact sum_congr rfl fun _ _ => by rw [S2_symm]
        nth_rewrite 3 [this]
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = _ := by ring

end six

/-! ### The kernel `∑∑ m m |U₄(x, y, ·, ·)|` -/

namespace Model

variable {B κ V1 V2 s1 s2 : ℝ} (D : Model.{u} B κ V1 V2 s1 s2)

/-- `|U₄|` with two arguments averaged. -/
noncomputable def om (x y : D.ι) : ℝ := ∑ k, ∑ l, D.m k * D.m l * -U4 (fun x => D.lam * D.m x) D.b D.K x y k l

noncomputable def S (χ : D.ι → ℝ) : ℝ := ∑ x, D.m x * χ x
/-- `T = ⟨S²⟩ = V² σ²`. -/
noncomputable def T : ℝ := tot D.m D.G

lemma om_nonneg (x y : D.ι) : 0 ≤ D.om x y := sum_nonneg fun k _ => sum_nonneg fun l _ =>
  mul_nonneg (mul_nonneg (D.hm k).le (D.hm l).le) (neg_nonneg.2 (lebowitz D.hl' D.nK x y k l))

lemma om_symm (x y : D.ι) : D.om x y = D.om y x := by
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  congr 1
  have : ∀ x y k l, S4 (fun x => D.lam * D.m x) D.b D.K x y k l = S4 (fun x => D.lam * D.m x) D.b D.K y x k l := fun x y k l => by
    unfold S4; congr 1; ext φ; ring
  unfold U4
  rw [this x y, S2_symm _ _ _ x y]; ring

/-- The quadratic form of `om`. -/
lemma om_form (f g : D.ι → ℝ) : ∑ x, ∑ y, f x * g y * D.om x y
    = 2 * D.ev (fun χ => (∑ x, f x * χ x) * D.S χ) * D.ev (fun χ => (∑ x, g x * χ x) * D.S χ)
      + D.ev (fun χ => (∑ x, f x * χ x) * ∑ x, g x * χ x) * D.T
      - D.ev (fun χ => (∑ x, f x * χ x) * (∑ x, g x * χ x) * D.S χ * D.S χ) := by
  have h := cum4 (b := D.b) D.hl' D.K f g D.m D.m
  have t : D.T = avg (fun x => D.lam * D.m x) D.b D.K (fun φ => (∑ x, D.m x * φ x) * ∑ x, D.m x * φ x) := by
    have := mean2 (b := D.b) D.hl' D.m D.K
    simp only [sq] at this
    exact this.symm
  have l : ∑ x, ∑ y, f x * g y * D.om x y = ∑ x, ∑ j, ∑ k, ∑ l, f x * g j * D.m k * D.m l
      * -U4 (fun x => D.lam * D.m x) D.b D.K x j k l := by
    unfold om; simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [l, h, t]
  unfold ev S; ring

lemma S_bar (x : D.ι) : D.ev (fun χ => χ x * D.S χ) = bar D.m D.G x := by
  have h := avg_two (b := D.b) D.hl' D.K (Pi.single x 1) D.m
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at h
  unfold ev S
  rw [h]
  unfold bar G
  rw [sum_eq_single x (fun i _ hi => by simp [hi]) (by simp)]
  simp only [if_true]
  exact sum_congr rfl fun y _ => by rw [S2_symm]

/-- Pointwise form of `om_form`. -/
lemma om_eq (x : D.ι) : D.om x x = 2 * bar D.m D.G x ^ 2 + D.G x x * D.T - D.ev (fun χ => χ x ^ 2 * D.S χ ^ 2) := by
  have h := D.om_form (Pi.single x 1) (Pi.single x 1)
  have s : ∀ χ : D.ι → ℝ, ∑ y, (Pi.single x 1 : D.ι → ℝ) y * χ y = χ x := fun χ => by
    rw [sum_eq_single x (fun i _ hi => by simp [hi]) (by simp)]; simp
  have l : ∑ y, ∑ z, (Pi.single x 1 : D.ι → ℝ) y * (Pi.single x 1 : D.ι → ℝ) z * D.om y z = D.om x x := by
    rw [sum_eq_single x (fun i _ hi => by simp [hi]) (by simp), sum_eq_single x (fun i _ hi => by simp [hi]) (by simp)]; simp
  rw [l] at h
  simp only [s, S_bar] at h
  rw [h]
  have e1 : D.ev (fun χ => χ x * χ x) = D.G x x := rfl
  have e2 : (fun χ : D.ι → ℝ => χ x * χ x * D.S χ * D.S χ) = fun χ => χ x ^ 2 * D.S χ ^ 2 := by ext χ; ring
  rw [e1, e2]; ring

/-- `W4` in terms of `om`. -/
lemma om_tot : ∑ x, ∑ y, D.m x * D.m y * D.om x y = W4 (fun x => D.lam * D.m x) D.b D.m D.K := by
  unfold om W4; simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- `√λ ⟨(∑ h χ)²⟩` is small when `∑ h = 0`. -/
lemma small_mode {h : D.ι → ℝ} {c : ℝ} (c0 : 0 ≤ c) (hh : ∀ x, |h x| ≤ c) (h0 : ∑ x, D.m x * h x = 0) :
    √D.lam * D.ev (fun χ => (∑ x, D.m x * h x * χ x) ^ 2) ≤ c ^ 2 * D.l1 := by
  have e : D.ev (fun χ => (∑ x, D.m x * h x * χ x) ^ 2) = ∑ y, ∑ x, D.m y * h y * (D.m x * h x) * D.G x y := by
    simp only [sq]
    rw [ev, avg_two D.hl']
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [S2_symm]; rfl
  have z : ∑ y, ∑ x, D.m y * h y * (D.m x * h x) * D.s = 0 := by
    have : ∀ y, ∑ x, D.m y * h y * (D.m x * h x) * D.s = D.m y * h y * D.s * ∑ x, D.m x * h x := fun y => by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    simp only [this, h0, mul_zero, sum_const_zero]
  have e' : √D.lam * D.ev (fun χ => (∑ x, D.m x * h x * χ x) ^ 2)
      = ∑ y, ∑ x, D.m y * h y * (D.m x * h x) * (√D.lam * D.G x y - D.s) := by
    have q : ∀ t : ℝ, t = t - ∑ y, ∑ x, D.m y * h y * (D.m x * h x) * D.s := fun t => by rw [z, sub_zero]
    rw [e, q (√D.lam * _)]
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e', l1, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have a1 := mul_le_mul (hh y) (hh x) (abs_nonneg _) c0
  have a2 : h y * h x * (√D.lam * D.G x y - D.s) ≤ c * c * |√D.lam * D.G x y - D.s| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right a1 (abs_nonneg _)
  have := mul_le_mul_of_nonneg_left a2 (mul_nonneg (D.hm y).le (D.hm x).le)
  linarith

/-- **`om` is nearly constant** as a quadratic form on bounded positive functions. -/
lemma om_smear (B0 : 0 ≤ B) {f : D.ι → ℝ} {c : ℝ} (f0 : ∀ x, 0 ≤ f x) (fc : ∀ x, f x ≤ c) (V0 : 0 < D.V) :
    D.lam * ∑ x, ∑ y, D.m x * f x * (D.m y * f y) * D.om x y
      ≤ (∑ x, D.m x * f x) ^ 2 * (D.lam / D.V ^ 2 * W4 (fun x => D.lam * D.m x) D.b D.m D.K)
        + 2 * c * √(48 * (c ^ 2 * D.l1) * (√D.lam * D.T) ^ 3) + 3 * (c ^ 2 * D.l1) * (√D.lam * D.T) := by
  have P := D.data B0
  have m0 : ∀ x, 0 ≤ D.m x := fun x => (D.hm x).le
  obtain ⟨w0, -⟩ : ∃ w : D.ι, True := by
    by_contra h
    push Not at h
    have : D.V = 0 := sum_eq_zero fun x _ => (h x).elim
    linarith
  have c0 : 0 ≤ c := (f0 w0).trans (fc w0)
  set μ := ∑ x, D.m x * f x with hμ
  have μ0 : 0 ≤ μ := sum_nonneg fun x _ => mul_nonneg (m0 x) (f0 x)
  have μc : μ / D.V ≤ c := by
    rw [div_le_iff₀ V0, hμ, V, mul_sum]
    exact sum_le_sum fun x _ => by nlinarith [fc x, m0 x]
  set h : D.ι → ℝ := fun x => f x - μ / D.V with hh
  have h0 : ∑ x, D.m x * h x = 0 := by
    simp only [hh, mul_sub, sum_sub_distrib, ← sum_mul]
    change μ - D.V * (μ / D.V) = 0
    field_simp; ring
  have hb : ∀ x, |h x| ≤ c := fun x => by
    have : 0 ≤ μ / D.V := by positivity
    rw [abs_le]; constructor <;> simp only [hh] <;> linarith [f0 x, fc x]
  set r : (D.ι → ℝ) → ℝ := fun χ => ∑ x, D.m x * h x * χ x with hr
  have tr : Tame r := tame_lin D.hl' _
  have tS : Tame D.S := tame_lin D.hl' _
  set ρ := D.ev fun χ => r χ ^ 2 with hρ
  have ρ0 : 0 ≤ ρ := avg_nonneg' D.hl' _ fun _ => sq_nonneg _
  have ρl : √D.lam * ρ ≤ c ^ 2 * D.l1 := D.small_mode c0 hb h0
  have T0 : 0 ≤ D.T := P.tot0
  have t2 : D.ev (fun χ => D.S χ ^ 2) = D.T := mean2 D.hl' D.m D.K
  have t6 : D.ev (fun χ => D.S χ ^ 6) ≤ 15 * D.T ^ 3 := mom6 D.hl' D.nK D.sK m0
  have a1 : D.ev (fun χ => r χ * D.S χ) ^ 2 ≤ ρ * D.T := by
    have := avg_cs (b := D.b) D.hl' D.K tr tS
    rw [← t2]; exact this
  have a2 : D.ev (fun χ => r χ * D.S χ ^ 3) ^ 2 ≤ ρ * (15 * D.T ^ 3) := by
    have := avg_cs (b := D.b) D.hl' D.K tr (tame_npow D.hl' tS 3)
    refine this.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) t6) ρ0)
    unfold ev; congr 1; ext φ; ring
  -- the three terms
  have w1 : ∑ x, ∑ y, D.m x * h x * D.m y * D.om x y = 3 * D.ev (fun χ => r χ * D.S χ) * D.T - D.ev (fun χ => r χ * D.S χ ^ 3) := by
    rw [D.om_form (fun x => D.m x * h x) D.m]
    have e1 : (fun χ : D.ι → ℝ => (∑ x, D.m x * h x * χ x) * (∑ x, D.m x * χ x) * D.S χ * D.S χ) = fun χ => r χ * D.S χ ^ 3 := by
      ext χ; simp only [hr, S]; ring
    have e2 : D.ev (fun χ => (∑ x, D.m x * χ x) * D.S χ) = D.T := by rw [← t2]; congr 1; ext χ; simp only [S]; ring
    rw [e1, e2]
    change 2 * D.ev (fun χ => r χ * D.S χ) * D.T + D.ev (fun χ => r χ * D.S χ) * D.T - _ = _
    ring
  have w2 : ∑ x, ∑ y, D.m x * h x * (D.m y * h y) * D.om x y ≤ 3 * ρ * D.T := by
    rw [D.om_form (fun x => D.m x * h x) (fun x => D.m x * h x)]
    have e1 : 0 ≤ D.ev (fun χ => (∑ x, D.m x * h x * χ x) * (∑ x, D.m x * h x * χ x) * D.S χ * D.S χ) :=
      avg_nonneg' D.hl' _ fun χ => by nlinarith [mul_self_nonneg ((∑ x, D.m x * h x * χ x) * D.S χ)]
    have e2 : D.ev (fun χ => (∑ x, D.m x * h x * χ x) * ∑ x, D.m x * h x * χ x) = ρ := by rw [hρ]; congr 1; ext χ; simp only [hr]; ring
    rw [e2]
    change 2 * D.ev (fun χ => r χ * D.S χ) * D.ev (fun χ => r χ * D.S χ) + _ - _ ≤ _
    nlinarith
  have w1' : D.lam * |∑ x, ∑ y, D.m x * h x * D.m y * D.om x y| ≤ √(48 * (c ^ 2 * D.l1) * (√D.lam * D.T) ^ 3) := by
    rw [show D.lam * |∑ x, ∑ y, D.m x * h x * D.m y * D.om x y| = |D.lam * ∑ x, ∑ y, D.m x * h x * D.m y * D.om x y| by
      rw [abs_mul, abs_of_pos D.hl]]
    refine Real.abs_le_sqrt ?_
    rw [w1]
    set p := D.ev fun χ => r χ * D.S χ
    set q := D.ev fun χ => r χ * D.S χ ^ 3
    have b1 : (3 * p * D.T - q) ^ 2 ≤ 48 * (ρ * D.T ^ 3) := by
      have : (p * D.T) ^ 2 ≤ ρ * D.T ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right a1 (sq_nonneg D.T)]
      nlinarith [sq_nonneg (3 * p * D.T + q)]
    have rr : D.lam ^ 2 = √D.lam ^ 4 := by rw [show √D.lam ^ 4 = (√D.lam ^ 2) ^ 2 by ring, D.r2]
    calc (D.lam * (3 * p * D.T - q)) ^ 2 = D.lam ^ 2 * (3 * p * D.T - q) ^ 2 := by ring
      _ ≤ D.lam ^ 2 * (48 * (ρ * D.T ^ 3)) := mul_le_mul_of_nonneg_left b1 (sq_nonneg _)
      _ = 48 * (√D.lam * ρ) * (√D.lam * D.T) ^ 3 := by rw [rr]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ρl (by norm_num))
        (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) T0) 3)
  have split : ∑ x, ∑ y, D.m x * f x * (D.m y * f y) * D.om x y
      = (μ / D.V) ^ 2 * W4 (fun x => D.lam * D.m x) D.b D.m D.K
        + 2 * (μ / D.V) * ∑ x, ∑ y, D.m x * h x * D.m y * D.om x y + ∑ x, ∑ y, D.m x * h x * (D.m y * h y) * D.om x y := by
    have sy : ∑ x, ∑ y, D.m x * D.m y * h y * D.om x y = ∑ x, ∑ y, D.m x * h x * D.m y * D.om x y := by
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [D.om_symm]; ring
    have two : 2 * (μ / D.V) * ∑ x, ∑ y, D.m x * h x * D.m y * D.om x y
        = μ / D.V * ∑ x, ∑ y, D.m x * h x * D.m y * D.om x y + μ / D.V * ∑ x, ∑ y, D.m x * D.m y * h y * D.om x y := by rw [sy]; ring
    rw [← D.om_tot, two]
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [hh]; ring
  rw [split]
  have y1 := le_abs_self (∑ x, ∑ y, D.m x * h x * D.m y * D.om x y)
  have y2 := mul_le_mul_of_nonneg_left y1 D.hl.le
  have y3 := y2.trans w1'
  have sq0 : 0 ≤ √(48 * (c ^ 2 * D.l1) * (√D.lam * D.T) ^ 3) := Real.sqrt_nonneg _
  have y4 : 2 * (μ / D.V) * (D.lam * ∑ x, ∑ y, D.m x * h x * D.m y * D.om x y)
      ≤ 2 * c * √(48 * (c ^ 2 * D.l1) * (√D.lam * D.T) ^ 3) := by
    refine (mul_le_mul_of_nonneg_left y3 (by positivity)).trans ?_
    gcongr
  have y5 : D.lam * ∑ x, ∑ y, D.m x * h x * (D.m y * h y) * D.om x y ≤ 3 * (c ^ 2 * D.l1) * (√D.lam * D.T) := by
    calc _ ≤ D.lam * (3 * ρ * D.T) := mul_le_mul_of_nonneg_left w2 D.hl.le
      _ = 3 * (√D.lam * ρ) * (√D.lam * D.T) := by have := D.r2; nlinarith
      _ ≤ _ := by gcongr
  have y6 : D.lam * ((μ / D.V) ^ 2 * W4 (fun x => D.lam * D.m x) D.b D.m D.K)
      = μ ^ 2 * (D.lam / D.V ^ 2 * W4 (fun x => D.lam * D.m x) D.b D.m D.K) := by rw [div_pow]; ring
  linarith

end Model

end DSTriviality.PhiFour
