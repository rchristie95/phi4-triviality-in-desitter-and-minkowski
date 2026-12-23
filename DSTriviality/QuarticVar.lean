import DSTriviality.QuarticOsc

/-!
# Claim A of Theorem 6: `Var X → 0`

`step_three`: at every offset in the interior of the range where `s ∈ [s₁, s₂]`, `Var X → 0` and `Cov(X, Y²) → 0`.

By the mean value theorem there is a nearby offset at which `Cov(X, U)` is small (`step_three_b`), hence `Var X` is (`step_three_a`).
`Var X` is Lipschitz in the offset, because the fourth moments of `X` and `U` about their means are bounded.
-/

open MeasureTheory Filter Topology Real Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Propagator

universe u

/-! ### General facts on expectations -/

section gen
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (K : Matrix ι ι ℝ)
include hl

lemma avg_mono' {p q : (ι → ℝ) → ℝ} (hp : Tame p) (hq : Tame q) (h : ∀ φ, p φ ≤ q φ) : avg lam b K p ≤ avg lam b K q := by
  have := avg_nonneg' (b := b) hl K (p := fun φ => q φ - p φ) fun φ => sub_nonneg.2 (h φ)
  rw [avg_sub' hl K hq hp] at this
  linarith

/-- Covariance. -/
noncomputable def cv (lam b : ι → ℝ) (K : Matrix ι ι ℝ) (p q : (ι → ℝ) → ℝ) : ℝ :=
  avg lam b K (fun φ => p φ * q φ) - avg lam b K p * avg lam b K q

lemma tame_shift {p : (ι → ℝ) → ℝ} (hp : Tame p) (c : ℝ) : Tame fun φ => p φ - c := by
  simpa only [sub_eq_add_neg] using hp.add (Tame.const (-c))

lemma avg_shift {p : (ι → ℝ) → ℝ} (hp : Tame p) (c : ℝ) : avg lam b K (fun φ => p φ - c) = avg lam b K p - c := by
  rw [avg_sub' hl K hp (Tame.const c)]
  have : avg lam b K (fun _ => c) = c := by
    have h := avg_smul' (lam := lam) (b := b) K c fun _ => 1
    rw [avg_one hl] at h; simpa using h
  rw [this]

lemma cv_center {p q : (ι → ℝ) → ℝ} (hp : Tame p) (hq : Tame q) (c d : ℝ) :
    cv lam b K (fun φ => p φ - c) (fun φ => q φ - d) = cv lam b K p q := by
  have e : (fun φ => (p φ - c) * (q φ - d)) = fun φ => (p φ * q φ - d * p φ) - (c * q φ - c * d) := by ext φ; ring
  have t1 := (Tame.const d).mul hp
  have t2 := (Tame.const c).mul hq
  unfold cv
  rw [avg_shift hl K hp, avg_shift hl K hq, e, avg_sub' hl K (p := fun φ => p φ * q φ - d * p φ) (q := fun φ => c * q φ - c * d)
    (by simpa only [sub_eq_add_neg, neg_mul] using (hp.mul hq).add ((Tame.const (-d)).mul hp)) (tame_shift hl t2 _),
    avg_sub' hl K (hp.mul hq) t1, avg_shift hl K t2, avg_smul', avg_smul']
  ring

/-- The covariance as the mean of the product of the centred variables. -/
lemma cv_eq {p q : (ι → ℝ) → ℝ} (hp : Tame p) (hq : Tame q) :
    cv lam b K p q = avg lam b K fun φ => (p φ - avg lam b K p) * (q φ - avg lam b K q) := by
  rw [← cv_center hl K hp hq (avg lam b K p) (avg lam b K q)]
  unfold cv
  rw [avg_shift hl K hp, sub_self, zero_mul, sub_zero]

lemma cv_nonneg {p : (ι → ℝ) → ℝ} (hp : Tame p) : 0 ≤ cv lam b K p p := by
  rw [cv_eq hl K hp hp]; exact avg_nonneg' hl K fun φ => mul_self_nonneg _

/-- Cauchy--Schwarz for covariances. -/
lemma cv_cs {p q : (ι → ℝ) → ℝ} (hp : Tame p) (hq : Tame q) : cv lam b K p q ^ 2 ≤ cv lam b K p p * cv lam b K q q := by
  rw [cv_eq hl K hp hq, cv_eq hl K hp hp, cv_eq hl K hq hq]
  have := avg_cs (b := b) hl K (tame_shift hl hp (avg lam b K p)) (tame_shift hl hq (avg lam b K q))
  simpa only [sq] using this

/-- The derivative of a variance is a third centred moment. -/
lemma third {p q : (ι → ℝ) → ℝ} (hp : Tame p) (hq : Tame q) :
    cv lam b K (fun φ => p φ ^ 2) q - 2 * avg lam b K p * cv lam b K p q
      = avg lam b K fun φ => (p φ - avg lam b K p) ^ 2 * (q φ - avg lam b K q) := by
  set x := avg lam b K p with hx
  set y := avg lam b K q with hy
  have t2 : Tame fun φ => p φ ^ 2 := tame_npow hl hp 2
  have e : (fun φ => (p φ - x) ^ 2 * (q φ - y))
      = fun φ => ((p φ ^ 2 * q φ + (-y) * p φ ^ 2) + ((-2 * x) * (p φ * q φ) + (2 * x * y) * p φ)) + (x ^ 2 * q φ + (-(x ^ 2 * y)) * 1) := by
    ext φ; ring
  have a1 := t2.mul hq
  have a2 := (Tame.const (-y)).mul t2
  have a3 := (Tame.const (-2 * x)).mul (hp.mul hq)
  have a4 := (Tame.const (2 * x * y)).mul hp
  have a5 := (Tame.const (x ^ 2)).mul hq
  have a6 : Tame fun _ : ι → ℝ => (-(x ^ 2 * y)) * (1:ℝ) := (Tame.const (-(x ^ 2 * y))).mul (Tame.const 1)
  rw [e, avg_add' hl K ((a1.add a2).add (a3.add a4)) (a5.add a6), avg_add' hl K (a1.add a2) (a3.add a4), avg_add' hl K a1 a2,
    avg_add' hl K a3 a4, avg_add' hl K a5 a6, avg_smul', avg_smul', avg_smul', avg_smul', avg_smul', avg_one hl]
  unfold cv
  rw [← hx, ← hy]; ring

end gen

section moments
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {lam m : ι → ℝ} (hl : ∀ i, 0 < lam i) {K : Matrix ι ι ℝ}
  (hK : EntryNonneg K) (sK : K.IsSymm) (m0 : ∀ x, 0 ≤ m x)
include hl hK sK m0

/-- `1 · 3 · 5 ⋯ (2k - 1)`. -/
def dfac : ℕ → ℝ
  | 0 => 1
  | k + 1 => (2 * k + 1) * dfac k

omit [Fintype ι] [DecidableEq ι] hl hK sK m0 in
lemma dfac_nonneg : ∀ k, 0 ≤ dfac k
  | 0 => zero_le_one
  | k + 1 => mul_nonneg (by positivity) (dfac_nonneg k)

/-- **All even moments** of `S = ∑ m φ` are bounded by the Gaussian ones. -/
lemma mom_even (k : ℕ) : ∀ b : ι → ℝ, avg lam b K (fun φ => (∑ x, m x * φ x) ^ (2 * k)) ≤ dfac k * tot m (S2 lam b K) ^ k := by
  induction k with
  | zero => intro b; simp [dfac, avg_one hl]
  | succ k ih =>
    intro b
    set S : (ι → ℝ) → ℝ := fun φ => ∑ x, m x * φ x with hS
    have tS : Tame S := tame_lin hl m
    have pS : ∀ n : ℕ, Pos fun φ => S φ ^ n := fun n => by
      induction n with
      | zero => simpa only [pow_zero] using (Pos.const zero_le_one : Pos fun _ : ι → ℝ => (1:ℝ))
      | succ n ih => simpa only [pow_succ] using ih.mul (pos_lin hl hK sK m0)
    have g2 := S2_nonneg (b := b) hl hK
    set T := tot m (S2 lam b K) with hT
    have T0 : 0 ≤ T := sum_nonneg fun y _ => mul_nonneg (m0 y) (sum_nonneg fun x _ => mul_nonneg (m0 x) (g2 x y))
    set N : ℝ := 2 * k + 1 with hN
    have N0 : 0 ≤ N := by positivity
    have F0 := dfac_nonneg k
    have dS : ∀ x φ, HasLineDerivAt ℝ (fun φ => S φ ^ (2 * k + 1)) (∑ j, if x = j then N * m j * S φ ^ (2 * k) else 0) φ
        (Pi.single x 1) := fun x φ => by
      have h1 : HasLineDerivAt ℝ S (m x) φ (Pi.single x 1) := by
        unfold HasLineDerivAt
        simp only [hS, single_at]
        have : HasDerivAt (fun t : ℝ => ∑ i, m i * (φ i + t * if i = x then 1 else 0)) (∑ i, m i * if i = x then 1 else 0) 0 :=
          HasDerivAt.fun_sum fun i _ => ((((hasDerivAt_id (0:ℝ)).mul_const _).const_add (φ i)).const_mul (m i)).congr_deriv (by ring)
        exact this.congr_deriv (by simp)
      unfold HasLineDerivAt at h1 ⊢
      refine (h1.pow (2 * k + 1)).congr_deriv ?_
      simp [hN]; ring
    have one : ∀ x, avg lam b K (fun φ => φ x * S φ ^ (2 * k + 1)) ≤ N * dfac k * T ^ k * ∑ j, m j * S2 lam b K x j := fun x => by
      have h := walk_avg hl hK sK (κ := ι) id (p := fun φ => S φ ^ (2 * k + 1)) (q := fun j φ => N * m j * S φ ^ (2 * k))
        (tame_npow hl tS _) (fun j => (Tame.const _).mul (tame_npow hl tS _)) dS
        (fun b j => by rw [avg_smul']; exact mul_nonneg (mul_nonneg N0 (m0 j)) (griffiths hl hK (pS _) (tame_npow hl tS _)))
        (fun b z => griffiths hl hK ((Pos.coord z).mul (pS _)) ((Tame.coord z).mul (tame_npow hl tS _))) b x
      have c0 : ∀ j, 0 ≤ N * dfac k * T ^ k * m j := fun j => mul_nonneg (by positivity) (m0 j)
      have bd : ∀ j, Walk.wks (Je K) x (id j) (fun t => zE lam b K t * ENNReal.ofReal (avg lam (shb lam b t) K fun φ => N * m j * S φ ^ (2 * k)))
          ≤ ENNReal.ofReal (N * dfac k * T ^ k * (m j * S2 lam b K x j)) := fun j => by
        calc _ ≤ Walk.wks (Je K) x j (fun t => ENNReal.ofReal (N * dfac k * T ^ k * m j) * zE lam b K t) := by
              refine Walk.wks_mono _ _ _ fun t ht => ?_
              rw [mul_comm]
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
              rw [avg_smul']
              have t1 := ih (shb lam b t)
              have t2 : tot m (S2 lam (shb lam b t) K) ≤ T := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
                (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (S2_shb_le hl hK sK b ht x y) (m0 x)) (m0 y)
              have t0 : 0 ≤ tot m (S2 lam (shb lam b t) K) := sum_nonneg fun y _ => mul_nonneg (m0 y)
                (sum_nonneg fun x _ => mul_nonneg (m0 x) (S2_nonneg hl hK x y))
              have t3 : tot m (S2 lam (shb lam b t) K) ^ k ≤ T ^ k := pow_le_pow_left₀ t0 t2 k
              have := mul_le_mul_of_nonneg_left (t1.trans (mul_le_mul_of_nonneg_left t3 F0)) (mul_nonneg N0 (m0 j))
              linarith
          _ = ENNReal.ofReal (N * dfac k * T ^ k * m j) * gE lam b K x j := by rw [Walk.wks_mul _ _ _ (zE_meas b), ← rep2 hl hK sK]
          _ = _ := by unfold gE; rw [← ENNReal.ofReal_mul (c0 j)]; congr 1; ring
      have h2 := h.trans_le (sum_le_sum fun j _ => bd j)
      have nn : ∀ j, 0 ≤ N * dfac k * T ^ k * (m j * S2 lam b K x j) := fun j =>
        mul_nonneg (by positivity) (mul_nonneg (m0 j) (g2 x j))
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => nn j] at h2
      have := (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun j _ => nn j)).1 h2
      rwa [← mul_sum] at this
    have e : (fun φ => S φ ^ (2 * (k + 1))) = fun φ => ∑ x, m x * (φ x * S φ ^ (2 * k + 1)) := by
      ext φ
      have : ∑ x, m x * (φ x * S φ ^ (2 * k + 1)) = S φ * S φ ^ (2 * k + 1) := by
        simp only [hS]; rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      rw [this]; ring
    change avg lam b K (fun φ => S φ ^ (2 * (k + 1))) ≤ _
    rw [e, avg_lin _ hl K _ fun x => (Tame.coord x).mul (tame_npow hl tS _)]
    calc _ ≤ ∑ x, m x * (N * dfac k * T ^ k * ∑ j, m j * S2 lam b K x j) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (one x) (m0 x)
      _ = N * dfac k * T ^ k * ∑ x, m x * ∑ j, m j * S2 lam b K x j := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = N * dfac k * T ^ k * T := by
          congr 1
          rw [hT]; unfold tot bar
          exact sum_congr rfl fun _ _ => by congr 1; exact sum_congr rfl fun _ _ => by rw [S2_symm]
      _ = _ := by simp only [dfac, hN]; ring

end moments

/-! ### The logarithm of the partition function along a line of couplings -/

section line
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) (J N : Matrix ι ι ℝ)
include hl

lemma avg_line {p : (ι → ℝ) → ℝ} (hp : Tame p) (a : ℝ) :
    HasDerivAt (fun t => avg lam b (J + t • N) p) (cv lam b (J + a • N) p (pair N)) a := avg_deriv hl J N hp a

/-- `t ↦ log Z`. -/
noncomputable def lZ (lam b : ι → ℝ) (J N : Matrix ι ι ℝ) (t : ℝ) : ℝ := Real.log (∫ φ, weight lam b (J + t • N) φ)

lemma lZ_deriv (a : ℝ) : HasDerivAt (lZ lam b J N) (avg lam b (J + a • N) (pair N)) a := by
  have h := integral_deriv (b := b) hl J N (Tame.const 1) a
  simp only [one_mul] at h
  exact h.log (part_pos hl _).ne'

lemma tame_exp (h : ℝ) : Tame fun φ : ι → ℝ => exp (h * pair N φ) := by
  obtain ⟨-, C, c, C0, hC⟩ := Tame.exp_pair (ι := ι) N |h| (abs_nonneg h)
  refine ⟨by fun_prop, C, c, C0, fun φ => le_trans ?_ (hC φ)⟩
  rw [abs_of_pos (exp_pos _), abs_of_pos (exp_pos _), ← abs_mul]
  exact exp_le_exp.2 (le_abs_self _)

lemma avg_exp (a h : ℝ) : avg lam b (J + a • N) (fun φ => exp (h * pair N φ)) = exp (lZ lam b J N (a + h) - lZ lam b J N a) := by
  have e : ∀ φ, exp (h * pair N φ) * weight lam b (J + a • N) φ = weight lam b (J + (a + h) • N) φ := fun φ => by
    unfold weight
    rw [← exp_add, pair_add_smul, pair_add_smul]; congr 1; ring
  unfold avg lZ
  simp only [e]
  rw [exp_sub, exp_log (part_pos hl _), exp_log (part_pos hl _)]

/-- **Exponential moments** from a bound on the variance on an interval. -/
lemma exp_mom {a h c : ℝ} (h0 : 0 < h) (hc : ∀ t ∈ Set.Icc (a - h) (a + h), cv lam b (J + t • N) (pair N) (pair N) ≤ c) :
    avg lam b (J + a • N) (fun φ => exp (h * (pair N φ - avg lam b (J + a • N) (pair N)))) ≤ exp (c * h ^ 2)
    ∧ avg lam b (J + a • N) (fun φ => exp (-h * (pair N φ - avg lam b (J + a • N) (pair N)))) ≤ exp (c * h ^ 2) := by
  set q : ℝ → ℝ := fun t => avg lam b (J + t • N) (pair N) with hq
  have dq : ∀ t, HasDerivAt q (cv lam b (J + t • N) (pair N) (pair N)) t := avg_line hl J N (.pair N)
  have dZ := lZ_deriv (b := b) hl J N
  have cq : Continuous q := continuous_iff_continuousAt.2 fun t => (dq t).continuousAt
  have cZ : Continuous (lZ lam b J N) := continuous_iff_continuousAt.2 fun t => (dZ t).continuousAt
  have c0 : 0 ≤ c := (cv_nonneg hl _ (.pair N)).trans (hc a ⟨by linarith, by linarith⟩)
  have sh : ∀ k : ℝ, avg lam b (J + a • N) (fun φ => exp (k * (pair N φ - q a))) = exp (lZ lam b J N (a + k) - lZ lam b J N a - k * q a) := fun k => by
    have e : (fun φ => exp (k * (pair N φ - q a))) = fun φ => exp (-(k * q a)) * exp (k * pair N φ) := by
      ext φ; rw [← exp_add]; congr 1; ring
    rw [e, avg_smul', avg_exp hl, ← exp_add]; congr 1; ring
  change avg lam b (J + a • N) (fun φ => exp (h * (pair N φ - q a))) ≤ _ ∧ avg lam b (J + a • N) (fun φ => exp (-h * (pair N φ - q a))) ≤ _
  rw [sh, sh]
  constructor
  · obtain ⟨ξ, ⟨x1, x2⟩, hξ⟩ := exists_hasDerivAt_eq_slope (lZ lam b J N) q (by linarith : a < a + h) cZ.continuousOn fun t _ => dZ t
    obtain ⟨ζ, ⟨z1, z2⟩, hζ⟩ := exists_hasDerivAt_eq_slope q _ x1 cq.continuousOn fun t _ => dq t
    have b1 := hc ζ ⟨by linarith, by linarith⟩
    rw [hζ, div_le_iff₀ (by linarith)] at b1
    have b2 : c * (ξ - a) ≤ c * h := mul_le_mul_of_nonneg_left (by linarith) c0
    rw [show a + h - a = h by ring, eq_div_iff h0.ne'] at hξ
    refine exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right (b1.trans b2) h0.le
    nlinarith
  · obtain ⟨ξ, ⟨x1, x2⟩, hξ⟩ := exists_hasDerivAt_eq_slope (lZ lam b J N) q (by linarith : a - h < a) cZ.continuousOn fun t _ => dZ t
    obtain ⟨ζ, ⟨z1, z2⟩, hζ⟩ := exists_hasDerivAt_eq_slope q _ x2 cq.continuousOn fun t _ => dq t
    have b1 := hc ζ ⟨by linarith, by linarith⟩
    rw [hζ, div_le_iff₀ (by linarith)] at b1
    have b2 : c * (a - ξ) ≤ c * h := mul_le_mul_of_nonneg_left (by linarith) c0
    rw [show a - (a - h) = h by ring, eq_div_iff h0.ne'] at hξ
    refine exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right (b1.trans b2) h0.le
    rw [show a + -h = a - h by ring]
    nlinarith

/-- Fourth centred moment. -/
lemma mom4_pair {a h c : ℝ} (h0 : 0 < h) (hc : ∀ t ∈ Set.Icc (a - h) (a + h), cv lam b (J + t • N) (pair N) (pair N) ≤ c) :
    avg lam b (J + a • N) (fun φ => (pair N φ - avg lam b (J + a • N) (pair N)) ^ 4) ≤ 48 * exp (c * h ^ 2) / h ^ 4 := by
  obtain ⟨e1, e2⟩ := exp_mom hl J N h0 hc
  set q := avg lam b (J + a • N) (pair N)
  have T : ∀ k : ℝ, Tame fun φ : ι → ℝ => exp (k * (pair N φ - q)) := fun k => by
    have e : (fun φ : ι → ℝ => exp (k * (pair N φ - q))) = fun φ => exp (-(k * q)) * exp (k * pair N φ) := by
      ext φ; rw [← exp_add]; congr 1; ring
    rw [e]; exact (Tame.const _).mul (tame_exp hl N k)
  have key : ∀ y : ℝ, y ^ 4 ≤ 24 * (exp y + exp (-y)) := fun y => by
    have h1 := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) 4
    have h2 : |y| ^ 4 = y ^ 4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
    rw [h2, show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]] at h1
    have h3 : exp |y| ≤ exp y + exp (-y) := by
      rcases abs_cases y with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith [exp_pos y, exp_pos (-y)]
    linarith
  have le : avg lam b (J + a • N) (fun φ => h ^ 4 * (pair N φ - q) ^ 4)
      ≤ avg lam b (J + a • N) (fun φ => 24 * (exp (h * (pair N φ - q)) + exp (-h * (pair N φ - q)))) := by
    refine avg_mono' hl _ ((Tame.const _).mul (tame_npow hl (tame_shift hl (.pair N) q) 4)) ((Tame.const _).mul ((T h).add (T (-h)))) fun φ => ?_
    have := key (h * (pair N φ - q))
    rw [mul_pow] at this
    rwa [neg_mul]
  rw [avg_smul', avg_smul', avg_add' hl _ (T h) (T (-h))] at le
  rw [le_div_iff₀ (by positivity)]
  linarith

end line

/-! ### The offset -/

namespace Model

variable {B κ V1 V2 s1 s2 : ℝ} (D : Model.{u} B κ V1 V2 s1 s2)

/-- Expectation and covariance at the offset `a`. -/
noncomputable def aA (a : ℝ) (p : (D.ι → ℝ) → ℝ) : ℝ := avg (fun x => D.lam * D.m x) D.b (D.KA a) p
noncomputable def cA (a : ℝ) (p q : (D.ι → ℝ) → ℝ) : ℝ := cv (fun x => D.lam * D.m x) D.b (D.KA a) p q

lemma U_pair (χ : D.ι → ℝ) : D.U χ = 2 * √D.lam * pair (Matrix.diagonal D.m) χ := by
  unfold U pair
  have : ∀ i, ∑ j, Matrix.diagonal D.m i j * χ i * χ j = D.m i * χ i ^ 2 := fun i => by
    rw [sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj]; ring) (by simp), Matrix.diagonal_apply_eq]; ring
  simp only [this]; ring

lemma cv_smul_right (a k : ℝ) (p q : (D.ι → ℝ) → ℝ) : D.cA a p (fun χ => k * q χ) = k * D.cA a p q := by
  unfold cA cv
  have : (fun χ => p χ * (k * q χ)) = fun χ => k * (p χ * q χ) := by ext χ; ring
  rw [this, avg_smul', avg_smul']; ring

lemma U_fun : D.U = fun χ => 2 * √D.lam * pair (Matrix.diagonal D.m) χ := funext D.U_pair

/-- `d⟨p⟩/dA = Cov(p, U)/(2√λ)`. -/
lemma aA_deriv {p : (D.ι → ℝ) → ℝ} (hp : Tame p) (a : ℝ) : HasDerivAt (fun a => D.aA a p) (D.cA a p D.U / (2 * √D.lam)) a := by
  have r0 : 0 < √D.lam := Real.sqrt_pos.2 D.hl
  have h := avg_line (b := D.b) D.hl' D.J (Matrix.diagonal D.m) hp a
  simp only [← D.KA_smul] at h
  refine h.congr_deriv ?_
  rw [D.U_fun, D.cv_smul_right]
  unfold cA; field_simp

lemma cA_deriv {p : (D.ι → ℝ) → ℝ} (hp : Tame p) (a : ℝ) : HasDerivAt (fun a => D.cA a p p)
    (D.aA a (fun χ => (p χ - D.aA a p) ^ 2 * (D.U χ - D.aA a D.U)) / (2 * √D.lam)) a := by
  have h1 := D.aA_deriv (tame_npow D.hl' hp 2) a
  have h2 := D.aA_deriv hp a
  have e : (fun a => D.cA a p p) = fun a => D.aA a (fun χ => p χ ^ 2) - D.aA a p ^ 2 := by
    ext a; unfold cA cv aA
    rw [sq (avg _ _ _ p)]; congr 2; ext χ; ring
  rw [e]
  refine (h1.sub (h2.pow 2)).congr_deriv ?_
  have := third (b := D.b) D.hl' (D.KA a) hp D.tame_U
  unfold aA at *
  rw [← this]
  unfold cA; simp; ring

/-- `λ ∑∑ m m G² = ‖√λG - s‖² + V² s²`, and `Var U ≤ 2 λ ∑∑ m m G²`. -/
lemma var_U (hV1 : 0 < V1) : D.cov D.U D.U ≤ 2 * (D.l2 + D.V ^ 2 * D.s ^ 2) := by
  have V0 : 0 < D.V := hV1.trans_le D.vol1
  have rr := D.r2
  have t : √D.lam * tot D.m D.G = D.V ^ 2 * D.s := by
    have h : D.s = √D.lam * (tot D.m D.G / D.V ^ 2) := D.s_eq
    rw [h]; field_simp
  have e1 : D.l2 + D.V ^ 2 * D.s ^ 2 = D.lam * ∑ y, ∑ x, D.m y * D.m x * D.G x y ^ 2 := by
    have h : D.l2 = D.lam * ∑ y, ∑ x, D.m y * D.m x * D.G x y ^ 2 - 2 * D.s * (√D.lam * tot D.m D.G) + D.V ^ 2 * D.s ^ 2 := by
      have v : D.V ^ 2 * D.s ^ 2 = ∑ y, ∑ x, D.m y * D.m x * D.s ^ 2 := by
        unfold V; rw [sq, sum_mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => by rw [sum_mul]
      rw [← D.dsum, v]; unfold l2
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      linear_combination (D.m y * D.m x * D.G x y ^ 2) * rr
    rw [h, t]; ring
  have e2 : D.cov D.U D.U = D.lam * ∑ y, ∑ x, D.m y * D.m x * (S4 (fun x => D.lam * D.m x) D.b D.K y y x x - D.G y y * D.G x x) := by
    have a1 : D.ev (fun χ => D.U χ * D.U χ) = D.lam * ∑ y, ∑ x, D.m y * D.m x * S4 (fun x => D.lam * D.m x) D.b D.K y y x x := by
      have h : (fun χ => D.U χ * D.U χ) = fun χ => ∑ q : D.ι × D.ι, (D.lam * (D.m q.1 * D.m q.2)) * (χ q.1 * χ q.1 * χ q.2 * χ q.2) := by
        ext χ
        rw [Fintype.sum_prod_type]
        have : D.U χ * D.U χ = √D.lam ^ 2 * ((∑ x, D.m x * χ x ^ 2) * ∑ x, D.m x * χ x ^ 2) := by unfold U; ring
        rw [this, rr, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun _ _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [h, ev, avg_lin _ D.hl' _ _ (p := fun (q : D.ι × D.ι) χ => χ q.1 * χ q.1 * χ q.2 * χ q.2) fun q =>
        (((Tame.coord q.1).mul (.coord q.1)).mul (.coord q.2)).mul (.coord q.2), Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun _ _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by unfold S4; ring
    have a2 : D.ev D.U = √D.lam * ∑ x, D.m x * D.G x x := by
      have h : D.U = fun χ => √D.lam * ∑ x, D.m x * χ x ^ 2 := rfl
      rw [h, D.ev_mul, ev, avg_lin _ D.hl' _ _ (p := fun x χ => χ x ^ 2) fun x => tame_npow D.hl' (.coord x) 2]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      congr 1
      unfold G S2; congr 1; ext χ; ring
    unfold cov
    rw [a1, a2]
    have : √D.lam * (∑ x, D.m x * D.G x x) * (√D.lam * ∑ x, D.m x * D.G x x)
        = √D.lam ^ 2 * ((∑ x, D.m x * D.G x x) * ∑ x, D.m x * D.G x x) := by ring
    rw [this, rr, ← mul_sub, sum_mul_sum, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [e1, e2, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ D.hl.le
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have L := lebowitz (b := D.b) D.hl' D.nK y y x x
  unfold U4 at L
  have s : S2 (fun x => D.lam * D.m x) D.b D.K y x = D.G x y := by rw [S2_symm]; rfl
  rw [s] at L
  have L' : S4 (fun x => D.lam * D.m x) D.b D.K y y x x - D.G y y * D.G x x ≤ 2 * D.G x y ^ 2 := by
    have : D.G y y * D.G x x = S2 (fun x => D.lam * D.m x) D.b D.K y y * S2 (fun x => D.lam * D.m x) D.b D.K x x := rfl
    rw [this]; linarith
  have := mul_le_mul_of_nonneg_left L' (mul_nonneg (D.hm y).le (D.hm x).le)
  linarith

/-- Fourth centred moment of `X` from that of `U`. -/
lemma mom4_X (B0 : 0 ≤ B) (hV1 : 0 < V1) (hs1 : 0 < s1) {Q : ℝ} (hQ : D.ev (fun χ => (D.U χ - D.ev D.U) ^ 4) ≤ Q) :
    D.ev (fun χ => (D.X χ - D.ev D.X) ^ 4) ≤ 8 * Q + 64 * V2 ^ 4 * (106 * s2 ^ 4) := by
  obtain ⟨V0, -, vV2, r0, sl, sr, rT, -, -⟩ := D.basic B0 hV1 hs1
  have s0 := hs1.le.trans sl
  have tS : Tame D.S := tame_lin D.hl' D.m
  have y8 : D.ev (fun χ => D.Y χ ^ 8) ≤ 105 * D.s ^ 4 := by
    have h := mom_even (m := D.m) D.hl' D.nK D.sK (fun x => (D.hm x).le) 4 D.b
    have e : (fun χ => D.Y χ ^ 8) = fun χ => (√D.lam / D.V ^ 2) ^ 4 * D.S χ ^ (2 * 4) := by
      ext χ
      have : D.Y χ ^ 2 = √D.lam / D.V ^ 2 * D.S χ ^ 2 := by unfold Y S; rw [mul_pow, D.r4, div_pow]; ring
      calc D.Y χ ^ 8 = (D.Y χ ^ 2) ^ 4 := by ring
        _ = _ := by rw [this]; ring
    rw [e, D.ev_mul]
    have h' : D.ev (fun χ => D.S χ ^ (2 * 4)) ≤ 105 * D.T ^ 4 := by
      refine h.trans (le_of_eq ?_)
      norm_num [dfac]; rfl
    calc _ ≤ (√D.lam / D.V ^ 2) ^ 4 * (105 * D.T ^ 4) := mul_le_mul_of_nonneg_left h' (by positivity)
      _ = 105 * ((√D.lam * D.T) / D.V ^ 2) ^ 4 := by ring
      _ = _ := by rw [rT]; field_simp
  have xe : D.ev D.X = D.ev D.U - D.V * D.s := by
    unfold s; rw [← D.ev_mul, ← D.ev_sub D.tame_U ((Tame.const _).mul D.tame_Y2)]; rfl
  have pw : ∀ χ, (D.X χ - D.ev D.X) ^ 4 ≤ 8 * (D.U χ - D.ev D.U) ^ 4 + 64 * D.V ^ 4 * (D.Y χ ^ 8 + D.s ^ 4) := fun χ => by
    have q4 : ∀ x y : ℝ, (x - y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := fun x y => by
      nlinarith [sq_nonneg (x + y), sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg ((x - y) ^ 2), sq_nonneg ((x + y) ^ 2), sq_nonneg (x * y),
        mul_nonneg (sq_nonneg (x + y)) (sq_nonneg (x - y)), mul_nonneg (sq_nonneg (x + y)) (add_nonneg (sq_nonneg x) (sq_nonneg y))]
    have e : D.X χ - D.ev D.X = (D.U χ - D.ev D.U) - D.V * (D.Y χ ^ 2 - D.s) := by rw [xe]; unfold X; ring
    have a1 := q4 (D.U χ - D.ev D.U) (D.V * (D.Y χ ^ 2 - D.s))
    have a2 := mul_le_mul_of_nonneg_left (q4 (D.Y χ ^ 2) D.s) (by positivity : 0 ≤ D.V ^ 4)
    rw [e]
    have a3 : (D.V * (D.Y χ ^ 2 - D.s)) ^ 4 = D.V ^ 4 * (D.Y χ ^ 2 - D.s) ^ 4 := by ring
    have a4 : (D.Y χ ^ 2) ^ 4 = D.Y χ ^ 8 := by ring
    rw [a3] at a1; rw [a4] at a2
    linarith
  have tU := tame_npow D.hl' (tame_shift D.hl' D.tame_U (D.ev D.U)) 4
  have t8 := tame_npow D.hl' D.tame_Y 8
  have t9 : Tame fun χ => D.Y χ ^ 8 + D.s ^ 4 := t8.add (Tame.const _)
  have le := avg_mono' (b := D.b) D.hl' D.K (tame_npow D.hl' (tame_shift D.hl' D.tame_X (D.ev D.X)) 4)
    (((Tame.const 8).mul tU).add ((Tame.const (64 * D.V ^ 4)).mul t9)) pw
  rw [avg_add' D.hl' _ ((Tame.const 8).mul tU) ((Tame.const (64 * D.V ^ 4)).mul t9), avg_smul', avg_smul',
    avg_add' D.hl' _ t8 (Tame.const _)] at le
  have c1 : avg (fun x => D.lam * D.m x) D.b D.K (fun _ => D.s ^ 4) = D.s ^ 4 := by
    have h := avg_smul' (lam := fun x => D.lam * D.m x) (b := D.b) D.K (D.s ^ 4) fun _ => 1
    rw [avg_one D.hl'] at h; simpa using h
  rw [c1] at le
  change D.ev _ ≤ 8 * D.ev _ + 64 * D.V ^ 4 * (D.ev _ + D.s ^ 4) at le
  have f1 : D.s ^ 4 ≤ s2 ^ 4 := pow_le_pow_left₀ s0 sr 4
  have f2 : D.V ^ 4 ≤ V2 ^ 4 := pow_le_pow_left₀ V0.le vV2 4
  have f3 : 64 * D.V ^ 4 * (D.ev (fun χ => D.Y χ ^ 8) + D.s ^ 4) ≤ 64 * V2 ^ 4 * (106 * s2 ^ 4) := by
    refine mul_le_mul (by linarith) (by linarith) ?_ (by positivity)
    exact add_nonneg (avg_nonneg' D.hl' _ fun _ => by positivity) (by positivity)
  linarith

/-- Bound for `Var U`. -/
noncomputable def cU (V2 s2 : ℝ) : ℝ := 2 * (1 + V2 ^ 2 * s2 ^ 2)
/-- Bound for the fourth centred moment of `U` at distance `δ √λ` from the ends of the range. -/
noncomputable def qU (V2 s2 δ : ℝ) : ℝ := 16 * (48 * exp (cU V2 s2 / 4 * δ ^ 2) / δ ^ 4)
/-- Lipschitz constant for `Var X`. -/
noncomputable def kX (V2 s2 δ : ℝ) : ℝ := √((8 * qU V2 s2 δ + 64 * V2 ^ 4 * (106 * s2 ^ 4)) * cU V2 s2)

section range
variable {D} (B0 : 0 ≤ B) (hV1 : 0 < V1) (hs1 : 0 < s1)
  (hl2 : ∀ E : Model.{u} B κ V1 V2 s1 s2, E.lam = D.lam → E.lam * Qq E.m E.G0 = D.lam * Qq D.m D.G0 → E.e = D.e → E.l2 ≤ 1)
include B0 hV1 hs1 hl2

lemma sA_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ D.A) : D.sA a ≤ s2 :=
  (D.sA_mono h0 h1).trans (by rw [D.sA_self, D.s_eq]; exact D.s2')

lemma cUU {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ D.A) (hs : s1 ≤ D.sA a) : D.cA a D.U D.U ≤ cU V2 s2 := by
  set E := D.re a h0 (h1.trans D.A3) hs (sA_le B0 hV1 hs1 hl2 h0 h1) with hE
  have h := E.var_U hV1
  obtain ⟨V0, -, vV2, -, sl, sr, -⟩ := E.basic B0 hV1 hs1
  have l := hl2 E rfl rfl rfl
  have : E.V ^ 2 * E.s ^ 2 ≤ V2 ^ 2 * s2 ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ V0.le vV2 2) (pow_le_pow_left₀ (hs1.le.trans sl) sr 2) (by positivity) (by positivity)
  change E.cov E.U E.U ≤ _
  unfold cU; linarith

/-- The derivative of `Var X` is bounded. -/
lemma lip {a δ : ℝ} (δ0 : 0 < δ) (h0 : 0 ≤ a - δ * √D.lam) (h1 : a + δ * √D.lam ≤ D.A) (hs : s1 ≤ D.sA (a - δ * √D.lam)) :
    |D.aA a (fun χ => (D.X χ - D.aA a D.X) ^ 2 * (D.U χ - D.aA a D.U))| ≤ kX V2 s2 δ := by
  have r0 : 0 < √D.lam := Real.sqrt_pos.2 D.hl
  have k0 : 0 < δ * √D.lam := by positivity
  have ra : ∀ t ∈ Set.Icc (a - δ * √D.lam) (a + δ * √D.lam), D.cA t D.U D.U ≤ cU V2 s2 := fun t ht =>
    cUU B0 hV1 hs1 hl2 (h0.trans ht.1) (ht.2.trans h1) (hs.trans (D.sA_mono h0 ht.1))
  have ain : a ∈ Set.Icc (a - δ * √D.lam) (a + δ * √D.lam) := ⟨by linarith, by linarith⟩
  -- fourth moment of `U`
  have ht : ∀ t, D.cA t D.U D.U = 4 * D.lam * cv (fun x => D.lam * D.m x) D.b (D.J + t • Matrix.diagonal D.m)
      (pair (Matrix.diagonal D.m)) (pair (Matrix.diagonal D.m)) := fun t => by
    rw [D.U_fun, D.cv_smul_right, ← D.KA_smul]
    unfold cA cv
    have : (fun χ => 2 * √D.lam * pair (Matrix.diagonal D.m) χ * pair (Matrix.diagonal D.m) χ)
        = fun χ => 2 * √D.lam * (pair (Matrix.diagonal D.m) χ * pair (Matrix.diagonal D.m) χ) := by ext χ; ring
    rw [this, avg_smul', avg_smul']
    have rr := D.r2
    calc _ = 4 * √D.lam ^ 2 * (avg (fun x => D.lam * D.m x) D.b (D.KA t) (fun χ => pair (Matrix.diagonal D.m) χ * pair (Matrix.diagonal D.m) χ)
          - avg (fun x => D.lam * D.m x) D.b (D.KA t) (pair (Matrix.diagonal D.m)) * avg (fun x => D.lam * D.m x) D.b (D.KA t) (pair (Matrix.diagonal D.m))) := by ring
      _ = _ := by rw [rr]
  have m4 := mom4_pair (b := D.b) D.hl' D.J (Matrix.diagonal D.m) (a := a) (c := cU V2 s2 / (4 * D.lam)) k0 fun t h => by
    rw [le_div_iff₀ (by have := D.hl; positivity)]
    have := ra t h
    rw [ht] at this; linarith
  rw [← D.KA_smul] at m4
  have u4 : D.aA a (fun χ => (D.U χ - D.aA a D.U) ^ 4) ≤ qU V2 s2 δ := by
    have e : (fun χ => (D.U χ - D.aA a D.U) ^ 4) = fun χ => (2 * √D.lam) ^ 4 * (pair (Matrix.diagonal D.m) χ
        - avg (fun x => D.lam * D.m x) D.b (D.KA a) (pair (Matrix.diagonal D.m))) ^ 4 := by
      have : D.aA a D.U = 2 * √D.lam * avg (fun x => D.lam * D.m x) D.b (D.KA a) (pair (Matrix.diagonal D.m)) := by
        unfold aA; rw [D.U_fun, avg_smul']
      ext χ; rw [this, D.U_pair, ← mul_sub, mul_pow]
    rw [e]
    change avg _ _ _ _ ≤ _
    rw [avg_smul']
    refine (mul_le_mul_of_nonneg_left m4 (by positivity)).trans (le_of_eq ?_)
    have rr := D.r2
    have hl := D.hl
    have : cU V2 s2 / (4 * D.lam) * (δ * √D.lam) ^ 2 = cU V2 s2 / 4 * δ ^ 2 := by
      rw [mul_pow, rr]; field_simp
    unfold qU
    rw [this]; field_simp; ring
  set E := D.re a (h0.trans ain.1) ((ain.2.trans h1).trans D.A3) (hs.trans (D.sA_mono h0 ain.1))
    (sA_le B0 hV1 hs1 hl2 (h0.trans ain.1) (ain.2.trans h1)) with hE
  have x4 : D.aA a (fun χ => (D.X χ - D.aA a D.X) ^ 4) ≤ 8 * qU V2 s2 δ + 64 * V2 ^ 4 * (106 * s2 ^ 4) := E.mom4_X B0 hV1 hs1 u4
  have cs := avg_cs (b := D.b) D.hl' (D.KA a) (tame_npow D.hl' (tame_shift D.hl' D.tame_X (D.aA a D.X)) 2)
    (tame_shift D.hl' D.tame_U (D.aA a D.U))
  have e4 : (fun χ => ((D.X χ - D.aA a D.X) ^ 2) ^ 2) = fun χ => (D.X χ - D.aA a D.X) ^ 4 := by ext χ; ring
  rw [e4] at cs
  have u2 : avg (fun x => D.lam * D.m x) D.b (D.KA a) (fun χ => (D.U χ - D.aA a D.U) ^ 2) ≤ cU V2 s2 := by
    have := ra a ain
    unfold cA at this
    rw [cv_eq D.hl' _ D.tame_U D.tame_U] at this
    refine le_trans (le_of_eq ?_) this
    unfold aA; congr 1; ext χ; ring
  refine Real.abs_le_sqrt (cs.trans ?_)
  exact mul_le_mul x4 u2 (avg_nonneg' D.hl' _ fun _ => sq_nonneg _)
    ((avg_nonneg' D.hl' _ fun _ => by positivity : 0 ≤ avg _ _ (D.KA a) fun χ => (D.X χ - D.aA a D.X) ^ 4).trans x4)

/-- **A nearby offset** where `Cov(X, U)` is a difference quotient of `⟨X⟩`, and where `Var X` is not much smaller. -/
lemma nearby {a δ δ' : ℝ} (δ0 : 0 < δ) (d0 : 0 < δ') (dd : δ' ≤ δ / 2) (h0 : 0 ≤ a - δ * √D.lam) (h1 : a + δ * √D.lam ≤ D.A)
    (hs : s1 ≤ D.sA (a - δ * √D.lam)) : ∃ ξ ∈ Set.Ioo a (a + δ' * √D.lam),
      D.cA ξ D.X D.U = 2 / δ' * (D.xA (a + δ' * √D.lam) - D.xA a)
      ∧ D.cA a D.X D.X ≤ D.cA ξ D.X D.X + kX V2 s2 (δ / 2) * δ' / 2 := by
  have r0 : 0 < √D.lam := Real.sqrt_pos.2 D.hl
  have k0 : 0 < δ' * √D.lam := by positivity
  have k1 : δ' * √D.lam ≤ δ / 2 * √D.lam := mul_le_mul_of_nonneg_right dd r0.le
  have d1 := D.aA_deriv D.tame_X
  have d2 := D.cA_deriv D.tame_X
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (fun a => D.aA a D.X) _ (by linarith : a < a + δ' * √D.lam)
    (continuous_iff_continuousAt.2 fun t => (d1 t).continuousAt).continuousOn fun t _ => d1 t
  refine ⟨ξ, hξ, ?_, ?_⟩
  · rw [show a + δ' * √D.lam - a = δ' * √D.lam by ring] at e
    change _ = (D.xA (a + δ' * √D.lam) - D.xA a) / _ at e
    field_simp at e ⊢
    linarith
  · obtain ⟨ζ, hζ, e'⟩ := exists_hasDerivAt_eq_slope (fun a => D.cA a D.X D.X) _ hξ.1
      (continuous_iff_continuousAt.2 fun t => (d2 t).continuousAt).continuousOn fun t _ => d2 t
    have z1 := hζ.1; have z2 := hζ.2; have z3 := hξ.2; have z4 := hξ.1
    have hl' : a - δ * √D.lam ≤ ζ - δ / 2 * √D.lam := by nlinarith
    have L := lip B0 hV1 hs1 hl2 (a := ζ) (δ := δ / 2) (by positivity) (h0.trans hl') (by linarith) (hs.trans (D.sA_mono h0 hl'))
    have L' := (abs_le.1 L).1
    rw [eq_div_iff (by linarith), div_mul_eq_mul_div, div_eq_iff (by positivity)] at e'
    have K0 : 0 ≤ kX V2 s2 (δ / 2) := Real.sqrt_nonneg _
    have b1 := mul_le_mul_of_nonneg_right L' (by linarith : 0 ≤ ξ - a)
    have b2 : kX V2 s2 (δ / 2) * (ξ - a) ≤ kX V2 s2 (δ / 2) * (δ' * √D.lam) := mul_le_mul_of_nonneg_left (by linarith) K0
    have b3 : (D.cA a D.X D.X - D.cA ξ D.X D.X) * (2 * √D.lam) ≤ kX V2 s2 (δ / 2) * δ' / 2 * (2 * √D.lam) := by linarith
    have := le_of_mul_le_mul_right b3 (by positivity)
    linarith

end range

end Model

/-- **Claim A of Theorem 6 (step (3)).**  Let `a n` be offsets such that `s ∈ [s₁, s₂]` for all offsets within `δ √λ` of `a n`.  Under the
hypotheses of `step_three_b` and the monotonicity of `|U₄|`: `Var X → 0` and `Cov(X, Y²) → 0`. -/
theorem step_three {B κ V1 V2 s1 s2 : ℝ} (B0 : 0 ≤ B) (k0 : 0 ≤ κ) (hV1 : 0 < V1) (hs1 : 0 < s1)
    (D : ℕ → Model.{u} B κ V1 V2 s1 s2) (cjn : ∀ n, ∀ a, 0 ≤ a → a ≤ (D n).A → CJN (fun x => (D n).lam * (D n).m x) (D n).b ((D n).KA a))
    (h1 : Tendsto (fun n => (D n).lam) atTop (𝓝 0)) (h2 : Tendsto (fun n => (D n).lam * Qq (D n).m (D n).G0) atTop (𝓝 0))
    (h3 : Tendsto (fun n => (D n).e) atTop (𝓝 0)) (h4 : Tendsto (fun n => (D n).lam ^ 2 * Q2 (D n).m (D n).G0) atTop (𝓝 0))
    {δ : ℝ} (δ0 : 0 < δ) (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n - δ * √(D n).lam) (ha1 : ∀ n, a n + δ * √(D n).lam ≤ (D n).A)
    (hsa : ∀ n, s1 ≤ (D n).sA (a n - δ * √(D n).lam)) :
    Tendsto (fun n => (D n).cA (a n) (D n).X (D n).X) atTop (𝓝 0)
      ∧ Tendsto (fun n => (D n).cA (a n) (D n).X fun χ => (D n).Y χ ^ 2) atTop (𝓝 0) := by
  have r0 : ∀ n, 0 < √(D n).lam := fun n => Real.sqrt_pos.2 (D n).hl
  -- `l2 ≤ 1` eventually, at all offsets
  have ev2 : ∀ᶠ n in atTop, ∀ E : Model.{u} B κ V1 V2 s1 s2, E.lam = (D n).lam → E.lam * Qq E.m E.G0 = (D n).lam * Qq (D n).m (D n).G0 →
      E.e = (D n).e → E.l2 ≤ 1 := by
    have hr : Tendsto (fun n => √(D n).lam) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      simpa [Function.comp_def] using this
    have cc : Continuous fun p : ℝ × ℝ × ℝ => Model.e2' B κ V1 V2 s1 s2 p.1 p.2.1 p.2.2 := by
      unfold Model.e2' Model.e1' Model.ea Model.ed; fun_prop
    have t := (cc.tendsto (0, 0, 0)).comp (hr.prodMk_nhds (h2.prodMk_nhds h3))
    have t' : Tendsto (fun n => Model.e2' B κ V1 V2 s1 s2 (√(D n).lam) ((D n).lam * Qq (D n).m (D n).G0) (D n).e) atTop (𝓝 0) := by
      simpa [Function.comp_def, Model.e2', Model.e1', Model.ea, Model.ed] using t
    filter_upwards [t'.eventually_le_const one_pos] with n hn E e1 e2 e3
    have := (E.bounds B0 k0 hV1 hs1).2.2.1
    rw [e2, e3, e1] at this
    exact this.trans hn
  have V20 : ∀ n, 0 < (D n).V := fun n => hV1.trans_le (D n).vol1
  have pos : ∀ n, 0 ≤ (D n).cA (a n) (D n).X (D n).X := fun n => cv_nonneg (D n).hl' _ (D n).tame_X
  have A : Tendsto (fun n => (D n).cA (a n) (D n).X (D n).X) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    set K := Model.kX V2 s2 (δ / 2) with hK
    have K0 : 0 ≤ K := Real.sqrt_nonneg _
    set δ' := min (δ / 2) (η / (2 * (K + 1))) with hδ'
    have d0 : 0 < δ' := by rw [hδ']; positivity
    have dd : δ' ≤ δ / 2 := min_le_left _ _
    have dK : K * δ' / 2 ≤ η / 4 := by
      have h : δ' ≤ η / (2 * (K + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith
    have k1 : ∀ n, δ' * √(D n).lam ≤ δ / 2 * √(D n).lam := fun n => mul_le_mul_of_nonneg_right dd (r0 n).le
    -- the nearby offsets
    have near : ∀ n, ∃ ξ, ξ ∈ Set.Ioo (a n) (a n + δ' * √(D n).lam) ∧
        ((∀ E : Model.{u} B κ V1 V2 s1 s2, E.lam = (D n).lam → E.lam * Qq E.m E.G0 = (D n).lam * Qq (D n).m (D n).G0 → E.e = (D n).e →
          E.l2 ≤ 1) → (D n).cA ξ (D n).X (D n).U = 2 / δ' * ((D n).xA (a n + δ' * √(D n).lam) - (D n).xA (a n))
            ∧ (D n).cA (a n) (D n).X (D n).X ≤ (D n).cA ξ (D n).X (D n).X + K * δ' / 2) := fun n => by
      by_cases h : ∀ E : Model.{u} B κ V1 V2 s1 s2, E.lam = (D n).lam → E.lam * Qq E.m E.G0 = (D n).lam * Qq (D n).m (D n).G0 → E.e = (D n).e →
          E.l2 ≤ 1
      · obtain ⟨ξ, m, h'⟩ := Model.nearby B0 hV1 hs1 h δ0 d0 dd (ha0 n) (ha1 n) (hsa n)
        exact ⟨ξ, m, fun _ => h'⟩
      · have q : 0 < δ' * √(D n).lam := mul_pos d0 (r0 n)
        exact ⟨a n + δ' * √(D n).lam / 2, ⟨by linarith, by linarith⟩, fun h' => (h h').elim⟩
    choose ξ mξ hξ using near
    have low : ∀ n, a n - δ * √(D n).lam ≤ ξ n := fun n => by have := (mξ n).1; have := mul_pos δ0 (r0 n); linarith
    have top : ∀ n, ξ n ≤ (D n).A := fun n => by have := (mξ n).2; have := k1 n; have := ha1 n; have := mul_pos δ0 (r0 n); linarith
    have x0 : ∀ n, 0 ≤ ξ n := fun n => (ha0 n).trans (low n)
    have sle : ∀ n, ∀ t, 0 ≤ t → t ≤ (D n).A → (D n).sA t ≤ s2 := fun n t h0 h1 =>
      ((D n).sA_mono h0 h1).trans (by rw [(D n).sA_self, (D n).s_eq]; exact (D n).s2')
    set E : ℕ → Model.{u} B κ V1 V2 s1 s2 := fun n => (D n).re (ξ n) (x0 n) ((top n).trans (D n).A3)
      ((hsa n).trans ((D n).sA_mono (ha0 n) (low n))) (sle n _ (x0 n) (top n)) with hE
    obtain ⟨ε, hε, hv⟩ := step_three_a B0 k0 hV1 hs1 E (fun n => cjn n (ξ n) (x0 n) (top n)) h1 h2 h3
    have osc := step_three_b B0 k0 hV1 hs1 D h1 h2 h3 h4 (η := η * δ' / 16) (by positivity)
    filter_upwards [ev2, osc, hε.eventually_le_const (by positivity : 0 < η / 4)] with n e2 o eε
    obtain ⟨c1, c2⟩ := hξ n e2
    have v := (hv n).2
    change (D n).cA (ξ n) (D n).X (D n).X ≤ (D n).cA (ξ n) (D n).X (D n).U + ε n at v
    have p := mul_pos δ0 (r0 n)
    have p' : 0 < δ' * √(D n).lam := mul_pos d0 (r0 n)
    have l1 : 0 ≤ a n := by linarith [ha0 n]
    have o1 := o (a n) l1 (by linarith [ha1 n]) ((hsa n).trans ((D n).sA_mono (ha0 n) (by linarith)))
    have o2 := o (a n + δ' * √(D n).lam) (by linarith) (by linarith [ha1 n, k1 n]) ((hsa n).trans ((D n).sA_mono (ha0 n) (by linarith)))
    have dx : (D n).xA (a n + δ' * √(D n).lam) - (D n).xA (a n) ≤ η * δ' / 8 := by
      have := (abs_le.1 o1).2; have := (abs_le.1 o2).1; linarith
    have cb : (D n).cA (ξ n) (D n).X (D n).U ≤ η / 4 := by
      rw [c1]
      calc _ ≤ 2 / δ' * (η * δ' / 8) := mul_le_mul_of_nonneg_left dx (by positivity)
        _ = _ := by field_simp; ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pos n)]
    linarith
  refine ⟨A, ?_⟩
  -- the covariance with `Y²`
  have bd : ∀ n, |(D n).cA (a n) (D n).X fun χ => (D n).Y χ ^ 2| ≤ √((D n).cA (a n) (D n).X (D n).X * (2 * s2 ^ 2)) := fun n => by
    refine Real.abs_le_sqrt ((cv_cs (D n).hl' _ (D n).tame_X (D n).tame_Y2).trans (mul_le_mul_of_nonneg_left ?_ (pos n)))
    have p := mul_pos δ0 (r0 n)
    have l1 : 0 ≤ a n := by linarith [ha0 n]
    have l2 : a n ≤ (D n).A := by linarith [ha1 n]
    have l3 : (D n).sA (a n) ≤ s2 := ((D n).sA_mono l1 l2).trans (by rw [(D n).sA_self, (D n).s_eq]; exact (D n).s2')
    set F := (D n).re (a n) l1 (l2.trans (D n).A3) ((hsa n).trans ((D n).sA_mono (ha0 n) (by linarith))) l3
    have c := F.cov_YY
    have u0 := F.u_nonneg hV1
    obtain ⟨-, -, -, -, sl, sr, -⟩ := F.basic B0 hV1 hs1
    have q : F.s ^ 2 ≤ s2 ^ 2 := pow_le_pow_left₀ (hs1.le.trans sl) sr 2
    change F.cov (fun χ => F.Y χ ^ 2) (fun χ => F.Y χ ^ 2) ≤ _
    linarith
  refine squeeze_zero_norm bd ?_
  have t := (Real.continuous_sqrt.tendsto 0).comp (by simpa using A.mul_const (2 * s2 ^ 2) :
    Tendsto (fun n => (D n).cA (a n) (D n).X (D n).X * (2 * s2 ^ 2)) atTop (𝓝 0))
  simpa [Function.comp_def] using t

end DSTriviality.PhiFour
