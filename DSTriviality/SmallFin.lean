module

public import DSTriviality.SmallOde

/-!
# The bound (R) and the variance in a finite system with a bounded mass shift

`conv3`: if the powers `3/2` of a kernel have bounded sums, then its square has bounded third powers.  `fin_main`: for the masses `b - t a² p²`, `0 ≤ t ≤ T`, the response stays bounded and the
second moment of the total average moves little, if it moves little between `t = -1` and `t = 0`.
-/

@[expose] public section

open Finset

namespace DSTriviality.Small

/-- The arithmetic-geometric mean of three numbers. -/
lemma amgm3 {u v w : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (w0 : 0 ≤ w) : 3 * (u * v * w) ≤ u ^ 3 + v ^ 3 + w ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg u0 v0) w0) (add_nonneg (add_nonneg (sq_nonneg (u - v)) (sq_nonneg (v - w))) (sq_nonneg (u - w)))]

variable {ι : Type} [Fintype ι]

/-- **Third powers of the square of a kernel.** -/
lemma conv3 {m : ι → ℝ} (m0 : ∀ x, 0 ≤ m x) {g : ι → ι → ℝ} (g0 : ∀ x y, 0 ≤ g x y) (gs : ∀ x y, g x y = g y x) {S : ℝ} (S0 : 0 < S) (hS : ∀ x, ∑ z, m z * √(g x z) ^ 3 ≤ S) (x : ι) :
    ∑ y, m y * (∑ z, m z * (g x z * g z y)) ^ 3 ≤ 2 * S ^ 4 := by
  set H : ι → ℝ := fun y => ∑ z, m z * (√(g x z) ^ 3 * √(g z y) ^ 3) with hH
  have H0 : ∀ y, 0 ≤ H y := fun y => sum_nonneg fun z _ => mul_nonneg (m0 z) (by positivity)
  have pt : ∀ y, (∑ z, m z * (g x z * g z y)) ^ 3 ≤ 2 * S ^ 2 * H y := fun y => by
    set E := ∑ z, m z * (g x z * g z y) with hE
    have E0 : 0 ≤ E := sum_nonneg fun z _ => mul_nonneg (m0 z) (mul_nonneg (g0 _ _) (g0 _ _))
    rcases E0.eq_or_lt with h | h
    · rw [← h, zero_pow three_ne_zero]; exact mul_nonneg (by positivity) (H0 y)
    obtain ⟨τ, τ0, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ^ 3 = 2 * S / E := ⟨(2 * S / E) ^ ((3 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow (by positivity) (by norm_num)⟩
    have up : 3 * E ≤ τ ^ 6 * H y + 2 * S / τ ^ 3 := by
      have k : ∀ z, 3 * (m z * (g x z * g z y)) ≤ τ ^ 6 * (m z * (√(g x z) ^ 3 * √(g z y) ^ 3)) + (m z * √(g x z) ^ 3 + m z * √(g y z) ^ 3) / τ ^ 3 := fun z => by
        have a := Real.sq_sqrt (g0 x z); have b := Real.sq_sqrt (g0 z y)
        have c := amgm3 (u := τ ^ 2 * (√(g x z) * √(g z y))) (v := √(g x z) / τ) (w := √(g z y) / τ) (by positivity) (by positivity) (by positivity)
        have d : τ ^ 2 * (√(g x z) * √(g z y)) * (√(g x z) / τ) * (√(g z y) / τ) = g x z * g z y := by
          calc _ = √(g x z) ^ 2 * √(g z y) ^ 2 := by field_simp
            _ = _ := by rw [a, b]
        rw [d] at c
        have := mul_le_mul_of_nonneg_left c (m0 z)
        rw [gs y z]
        calc _ = m z * (3 * (g x z * g z y)) := by ring
          _ ≤ _ := this
          _ = _ := by ring
      have := sum_le_sum fun z (_ : z ∈ univ) => k z
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_div, sum_add_distrib] at this
      refine this.trans ?_
      have := hS x; have := hS y
      gcongr
      linarith
    have e1 : 2 * S / τ ^ 3 = E := by rw [hτ]; field_simp
    have e2 : τ ^ 6 = (2 * S / E) ^ 2 := by rw [← hτ]; ring
    rw [e1, e2] at up
    have : 2 * E ≤ 4 * S ^ 2 * H y / E ^ 2 := by
      have : (2 * S / E) ^ 2 * H y = 4 * S ^ 2 * H y / E ^ 2 := by ring
      linarith
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hy : ∑ y, m y * H y ≤ S * S := by
    calc ∑ y, m y * H y = ∑ z, m z * √(g x z) ^ 3 * ∑ y, m y * √(g z y) ^ 3 := by
          simp only [hH, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
      _ ≤ ∑ z, m z * √(g x z) ^ 3 * S := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hS z) (mul_nonneg (m0 z) (by positivity))
      _ = (∑ z, m z * √(g x z) ^ 3) * S := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hS x) S0.le
  calc _ ≤ ∑ y, m y * (2 * S ^ 2 * H y) := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (pt y) (m0 y)
    _ = 2 * S ^ 2 * ∑ y, m y * H y := by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    _ ≤ 2 * S ^ 2 * (S * S) := by gcongr
    _ = _ := by ring

section
open PhiFour
variable [DecidableEq ι] {lam : ι → ℝ} (hl : ∀ i, 0 < lam i) {J : Matrix ι ι ℝ} (hJ : EntryNonneg J) (hsy : J.IsSymm)
include hl hJ hsy

/-- The constant in (R). -/
noncomputable def SgR (β S M0 T : ℝ) : ℝ := β + T * β ^ 2 + T ^ 2 * (β ^ 3 + (β ^ 2 + 2 * S ^ 4 + M0) / 2)

/-- **(R) and the second moment for masses `b - t a² p²`.** -/
theorem fin_main (b : ι → ℝ) {p : ι → ℝ} (p0 : ∀ x, 0 < p x) {a : ℝ} (a0 : 0 < a) {β S M0 T q M δ : ℝ} (β0 : 0 ≤ β) (S0 : 0 < S) (Mp : 0 < M)
    (hβ : ∀ x, a ^ 2 * ∑ z, At lam b (fun x => a ^ 2 * p x ^ 2) J 0 x z * p z ^ 3 ≤ β * p x)
    (hS : ∀ x, ∑ z, a ^ 4 * p z ^ 4 * √(At lam b (fun x => a ^ 2 * p x ^ 2) J 0 x z / (a ^ 2 * (p x * p z))) ^ 3 ≤ S)
    (hM : ∑ x, a ^ 4 * p x ^ 4 ≤ M0)
    (hq : a ^ 6 * ∑ x, ∑ y, p x ^ 3 * p y ^ 3 * (At lam b (fun x => a ^ 2 * p x ^ 2) J 0 x y - At lam b (fun x => a ^ 2 * p x ^ 2) J (-1) x y) ≤ q)
    (hδ : M * q + 2 * S ^ 4 * M0 / M < δ) (hT : δ * Real.exp ((4 * β + 4) * T) ≤ 1)
    (add : ∀ t, 0 ≤ t → ∀ x y, At lam b (fun x => a ^ 2 * p x ^ 2) J t x y ≤ At lam b (fun x => a ^ 2 * p x ^ 2) J 0 x y
      + ∑ u, At lam b (fun x => a ^ 2 * p x ^ 2) J 0 x u * (t * (a ^ 2 * p u ^ 2)) * At lam b (fun x => a ^ 2 * p x ^ 2) J t u y)
    {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    (∀ x, a ^ 2 * ∑ y, At lam b (fun x => a ^ 2 * p x ^ 2) J t x y * p y ^ 3 ≤ SgR β S M0 T * p x) ∧
      (a ^ 6 * ∑ x, ∑ y, p x ^ 3 * p y ^ 3 * (At lam b (fun x => a ^ 2 * p x ^ 2) J t x y - At lam b (fun x => a ^ 2 * p x ^ 2) J 0 x y)) ^ 2 ≤ M0 ^ 2 * (δ * Real.exp ((4 * β + 4) * T)) := by
  set w : ι → ℝ := fun x => a ^ 2 * p x ^ 2 with hw
  have w0 : ∀ x, 0 ≤ w x := fun x => by have := p0 x; positivity
  set m : ι → ℝ := fun x => a ^ 4 * p x ^ 4 with hm
  have m0 : ∀ x, 0 ≤ m x := fun x => by have := p0 x; positivity
  have T0 : 0 ≤ T := t0.trans tT
  have M00 : 0 ≤ M0 := (sum_nonneg fun x _ => m0 x).trans hM
  -- physical units
  set ph : (ι → ι → ℝ) → ι → ι → ℝ := fun k x y => k x y / (a ^ 2 * (p x * p y)) with hph
  set A : ℝ → ι → ι → ℝ := fun t => At lam b w J t with hA
  have A0 : ∀ t x y, 0 ≤ A t x y := fun t => At_nn hl hJ hsy b w t
  have As : ∀ t x y, A t x y = A t y x := fun t => At_symm hl hJ hsy b w t
  have Am : ∀ {s t}, s ≤ t → ∀ x y, A s x y ≤ A t x y := fun h x y => At_mono hl hJ hsy b w0 h x y
  have den : ∀ x y, 0 < a ^ 2 * (p x * p y) := fun x y => by have := p0 x; have := p0 y; positivity
  set g := ph (A 0) with hg
  have g0 : ∀ x y, 0 ≤ g x y := fun x y => div_nonneg (A0 _ _ _) (den x y).le
  have gs : ∀ x y, g x y = g y x := fun x y => by simp only [hg, hph]; rw [As, mul_comm (p x)]
  set E : ι → ι → ℝ := fun x y => ∑ z, m z * (g x z * g z y) with hE
  have E0 : ∀ x y, 0 ≤ E x y := fun x y => sum_nonneg fun z _ => mul_nonneg (m0 z) (mul_nonneg (g0 _ _) (g0 _ _))
  have E3 : ∀ x, ∑ y, m y * E x y ^ 3 ≤ 2 * S ^ 4 := conv3 m0 g0 gs S0 hS
  have ev : ∀ x y, E x y = (∑ z, w z * (A 0 x z * A 0 z y)) / (a ^ 2 * (p x * p y)) := fun x y => by
    simp only [hE, hg, hph, hm, hw, sum_div]
    refine sum_congr rfl fun z _ => ?_
    have := (p0 x).ne'; have := (p0 y).ne'; have := (p0 z).ne'
    field_simp
  -- the difference between `-1` and `0`
  set e : ι → ι → ℝ := fun x y => A 0 x y - A (-1) x y with he
  have e0 : ∀ x y, 0 ≤ e x y := fun x y => sub_nonneg.2 (Am (by norm_num) x y)
  have eE : ∀ x y, ph e x y ≤ E x y := fun x y => by
    rw [ev]
    refine div_le_div_of_nonneg_right ?_ (den x y).le
    have h := S2_shb_ge hl hJ hsy (fun i => b i - (0 : ℝ) * w i) (t := fun i => w i / (2 * lam i)) (fun i => by have := w0 i; have := hl i; simp only [Pi.zero_apply]; positivity) x y
    have k : (fun i => b i - (-1 : ℝ) * w i) = shb lam (fun i => b i - (0 : ℝ) * w i) (fun i => w i / (2 * lam i)) := by
      ext i; have := (hl i).ne'; simp only [shb]; field_simp; ring
    rw [← k] at h
    refine h.trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    change 2 * (lam z * (w z / (2 * lam z)) * (A 0 x z * A 0 y z)) = _
    rw [As 0 y z]
    have := (hl z).ne'
    field_simp
  have pe0 : ∀ x y, 0 ≤ ph e x y := fun x y => div_nonneg (e0 x y) (den x y).le
  have hsE : ∀ k : ι → ι → ℝ, hs w k = ∑ x, ∑ y, m x * m y * ph k x y ^ 2 := fun k => by
    unfold hs
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have := (p0 x).ne'; have := (p0 y).ne'
    simp only [hph, hm, hw]; field_simp
  have l1 : ∀ k : ι → ι → ℝ, a ^ 6 * ∑ x, ∑ y, p x ^ 3 * p y ^ 3 * k x y = ∑ x, ∑ y, m x * m y * ph k x y := fun k => by
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have := (p0 x).ne'; have := (p0 y).ne'
    simp only [hph, hm]; field_simp
  have small : hs w e < δ := by
    refine lt_of_le_of_lt ?_ hδ
    have a1 : hs w e ≤ M * (∑ x, ∑ y, m x * m y * ph e x y) + (∑ x, m x * ∑ y, m y * E x y ^ 3) / M := by
      rw [hsE, mul_sum, sum_div, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [mul_sum, mul_sum, sum_div, ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      have k : ph e x y ^ 2 ≤ M * ph e x y + ph e x y ^ 3 / M := by
        have := pe0 x y
        rcases le_total (ph e x y) M with h | h
        · have : 0 ≤ ph e x y ^ 3 / M := by positivity
          nlinarith
        · have : ph e x y ^ 2 ≤ ph e x y ^ 3 / M := by rw [le_div_iff₀ Mp]; nlinarith [sq_nonneg (ph e x y)]
          have : 0 ≤ M * ph e x y := by positivity
          linarith
      have k2 : ph e x y ^ 3 ≤ E x y ^ 3 := pow_le_pow_left₀ (pe0 x y) (eE x y) 3
      have k3 := mul_le_mul_of_nonneg_left (k.trans (add_le_add_right (div_le_div_of_nonneg_right k2 Mp.le) _)) (mul_nonneg (m0 x) (m0 y))
      refine k3.trans (le_of_eq (by ring))
    have a2 : ∑ x, m x * ∑ y, m y * E x y ^ 3 ≤ 2 * S ^ 4 * M0 := by
      calc _ ≤ ∑ x, m x * (2 * S ^ 4) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (E3 x) (m0 x)
        _ = (∑ x, m x) * (2 * S ^ 4) := by rw [sum_mul]
        _ ≤ M0 * (2 * S ^ 4) := by gcongr
        _ = _ := by ring
    rw [← l1 e] at a1
    refine a1.trans (add_le_add (mul_le_mul_of_nonneg_left hq Mp.le) (div_le_div_of_nonneg_right a2 Mp.le))
  have hβ' : ∀ x, ∑ z, At lam b w J (-1) x z * (w z * p z) ≤ β * p x := fun x => by
    refine le_trans ?_ (hβ x)
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    have := mul_le_mul_of_nonneg_right (Am (by norm_num : (-1 : ℝ) ≤ 0) x z) (mul_nonneg (w0 z) (p0 z).le)
    refine this.trans (le_of_eq ?_)
    simp only [hw]; ring
  set d : ι → ι → ℝ := fun x y => A t x y - A (-1) x y with hd
  have d0 : ∀ x y, 0 ≤ ph d x y := fun x y => div_nonneg (sub_nonneg.2 (Am (by linarith) x y)) (den x y).le
  have D : hs w d ≤ δ * Real.exp ((4 * β + 4) * T) := by
    have δ0 : 0 < δ := (hs_nn w0 e).trans_lt small
    exact (mass_hs hl hJ hsy b w0 p0 β0 hβ' small hT t0 tT).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left tT (by linarith))) δ0.le)
  constructor
  · intro x
    -- rows in physical units
    set U : ι → ℝ := fun x => ∑ y, m y * ph (A t) x y with hU
    set U0 : ι → ℝ := fun x => ∑ y, m y * g x y with hU0
    have conv : ∀ s x, a ^ 2 * ∑ y, A s x y * p y ^ 3 = (∑ y, m y * ph (A s) x y) * p x := fun s x => by
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      have := (p0 x).ne'; have := (p0 y).ne'
      simp only [hph, hm]; field_simp
    have Ub : ∀ x, U0 x ≤ β := fun x => by
      have := hβ x
      rw [conv 0 x] at this
      exact le_of_mul_le_mul_right this (p0 x)
    rw [conv t x]
    refine mul_le_mul_of_nonneg_right ?_ (p0 x).le
    have Un : ∀ x, 0 ≤ U x := fun x => sum_nonneg fun y _ => mul_nonneg (m0 y) (div_nonneg (A0 _ _ _) (den x y).le)
    have stp : ∀ x, U x ≤ β + T * ∑ z, m z * (g x z * U z) := fun x => by
      have k : ∀ y, m y * ph (A t) x y ≤ m y * g x y + T * ∑ z, m z * (g x z * (m y * ph (A t) z y)) := fun y => by
        have h := div_le_div_of_nonneg_right (add t t0 x y) (den x y).le
        have h2 : (∑ u, A 0 x u * (t * w u) * A t u y) / (a ^ 2 * (p x * p y)) = t * ∑ z, m z * (g x z * ph (A t) z y) := by
          rw [sum_div, mul_sum]
          refine sum_congr rfl fun z _ => ?_
          have := (p0 x).ne'; have := (p0 y).ne'; have := (p0 z).ne'
          simp only [hg, hph, hm, hw]; field_simp
        have h3 : ph (A t) x y ≤ g x y + t * ∑ z, m z * (g x z * ph (A t) z y) := by
          rw [← h2]; exact h.trans (le_of_eq (add_div _ _ _))
        have n : 0 ≤ ∑ z, m z * (g x z * ph (A t) z y) := sum_nonneg fun z _ => mul_nonneg (m0 z) (mul_nonneg (g0 _ _) (div_nonneg (A0 _ _ _) (den z y).le))
        have h4 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add_right (mul_le_mul_of_nonneg_right tT n) _)) (m0 y)
        refine h4.trans (le_of_eq ?_)
        rw [mul_add, mul_left_comm, mul_sum]
        congr 2
        exact sum_congr rfl fun z _ => by ring
      have := sum_le_sum fun y (_ : y ∈ univ) => k y
      rw [sum_add_distrib, ← mul_sum, sum_comm] at this
      refine this.trans (add_le_add (Ub x) (mul_le_mul_of_nonneg_left (le_of_eq ?_) T0))
      simp only [hU, mul_sum]
    have dh : ∀ z, U z ≤ β + ∑ y, m y * ph d z y := fun z => by
      have : U z = ∑ y, m y * ph (A (-1)) z y + ∑ y, m y * ph d z y := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        simp only [hph, hd]; ring
      rw [this]
      refine add_le_add_left ((sum_le_sum fun y _ => ?_).trans (Ub z)) _
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Am (by norm_num) z y) (den z y).le) (m0 y)
    set dd : ι → ℝ := fun z => ∑ y, m y * ph d z y with hdd
    have dd2 : ∑ z, m z * dd z ^ 2 ≤ M0 := by
      have cs : ∀ z, dd z ^ 2 ≤ M0 * ∑ y, m y * ph d z y ^ 2 := fun z => by
        have := sum_mul_sq_le_sq_mul_sq univ (fun y => √(m y)) fun y => √(m y) * ph d z y
        have e1 : ∑ y, √(m y) * (√(m y) * ph d z y) = dd z := sum_congr rfl fun y _ => by rw [← mul_assoc, Real.mul_self_sqrt (m0 y)]
        have e2 : ∑ y, (√(m y)) ^ 2 = ∑ y, m y := sum_congr rfl fun y _ => Real.sq_sqrt (m0 y)
        have e3 : ∑ y, (√(m y) * ph d z y) ^ 2 = ∑ y, m y * ph d z y ^ 2 := sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (m0 y)]
        rw [e1, e2, e3] at this
        exact this.trans (mul_le_mul_of_nonneg_right hM (sum_nonneg fun y _ => mul_nonneg (m0 y) (sq_nonneg _)))
      calc _ ≤ ∑ z, m z * (M0 * ∑ y, m y * ph d z y ^ 2) := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (cs z) (m0 z)
        _ = M0 * hs w d := by
          rw [hsE, mul_sum]
          refine sum_congr rfl fun z _ => ?_
          simp only [mul_sum]
          exact sum_congr rfl fun y _ => by ring
        _ ≤ M0 * 1 := mul_le_mul_of_nonneg_left (D.trans hT) M00
        _ = M0 := mul_one _
    have gU : ∀ x, ∑ z, m z * (g x z * U z) ≤ β ^ 2 + T * ∑ z, m z * (E x z * U z) := fun x => by
      calc _ ≤ ∑ z, m z * (g x z * (β + T * ∑ z', m z' * (g z z' * U z'))) := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (stp z) (g0 x z)) (m0 z)
        _ = U0 x * β + T * ∑ z, m z * (E x z * U z) := by
          simp only [mul_add, sum_add_distrib]
          congr 1
          · simp only [hU0]; rw [sum_mul]; exact sum_congr rfl fun z _ => by ring
          · simp only [hE, mul_sum, sum_mul]
            rw [sum_comm]
            exact sum_congr rfl fun z _ => sum_congr rfl fun z' _ => by ring
        _ ≤ _ := by rw [sq]; exact add_le_add_left (mul_le_mul_of_nonneg_right (Ub x) β0) _
    have Eo : ∑ z, m z * E x z ≤ β ^ 2 := by
      calc _ = ∑ z, m z * (g x z * U0 z) := by
            simp only [hE, hU0, mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun z _ => sum_congr rfl fun z' _ => by ring
        _ ≤ ∑ z, m z * (g x z * β) := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Ub z) (g0 x z)) (m0 z)
        _ = U0 x * β := by simp only [hU0]; rw [sum_mul]; exact sum_congr rfl fun z _ => by ring
        _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right (Ub x) β0
    have EU : ∑ z, m z * (E x z * U z) ≤ β ^ 3 + (β ^ 2 + 2 * S ^ 4 + M0) / 2 := by
      have k : ∀ z, m z * (E x z * U z) ≤ β * (m z * E x z) + (m z * E x z + m z * E x z ^ 3 + m z * dd z ^ 2) / 2 := fun z => by
        have a1 := E0 x z
        have h1 : E x z * U z ≤ E x z * (β + dd z) := mul_le_mul_of_nonneg_left (dh z) a1
        have h2 : E x z ^ 2 ≤ E x z + E x z ^ 3 := by nlinarith [mul_nonneg a1 (sq_nonneg (E x z - 1))]
        have h3 : E x z * dd z ≤ (E x z + E x z ^ 3 + dd z ^ 2) / 2 := by nlinarith [sq_nonneg (E x z - dd z)]
        have := mul_le_mul_of_nonneg_left (h1.trans (by linarith : E x z * (β + dd z) ≤ β * E x z + (E x z + E x z ^ 3 + dd z ^ 2) / 2)) (m0 z)
        refine this.trans (le_of_eq (by ring))
      have := sum_le_sum fun z (_ : z ∈ univ) => k z
      rw [sum_add_distrib, ← mul_sum, ← sum_div, sum_add_distrib, sum_add_distrib] at this
      have h3 := E3 x
      have : β * ∑ z, m z * E x z ≤ β * β ^ 2 := mul_le_mul_of_nonneg_left Eo β0
      have : β * β ^ 2 = β ^ 3 := by ring
      linarith
    calc U x ≤ β + T * ∑ z, m z * (g x z * U z) := stp x
      _ ≤ β + T * (β ^ 2 + T * (β ^ 3 + (β ^ 2 + 2 * S ^ 4 + M0) / 2)) := by have := gU x; gcongr; exact this.trans (by gcongr)
      _ = SgR β S M0 T := by unfold SgR; ring
  · have a1 : a ^ 6 * ∑ x, ∑ y, p x ^ 3 * p y ^ 3 * (A t x y - A 0 x y) ≤ ∑ x, ∑ y, m x * m y * ph d x y := by
      rw [← l1 d]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (by have := p0 x; have := p0 y; positivity)) (by positivity)
      exact sub_le_sub_left (Am (by norm_num) x y) _
    have a0' : 0 ≤ a ^ 6 * ∑ x, ∑ y, p x ^ 3 * p y ^ 3 * (A t x y - A 0 x y) :=
      mul_nonneg (by positivity) (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (by have := p0 x; have := p0 y; positivity) (sub_nonneg.2 (Am t0 x y)))
    refine (pow_le_pow_left₀ a0' a1 2).trans ?_
    have cs : (∑ x, ∑ y, m x * m y * ph d x y) ^ 2 ≤ (∑ x, ∑ y, m x * m y) * ∑ x, ∑ y, m x * m y * ph d x y ^ 2 := by
      have := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι)) (fun q => √(m q.1 * m q.2)) fun q => √(m q.1 * m q.2) * ph d q.1 q.2
      have n : ∀ q : ι × ι, 0 ≤ m q.1 * m q.2 := fun q => mul_nonneg (m0 _) (m0 _)
      simp only [← mul_assoc, Real.mul_self_sqrt (n _), mul_pow, Real.sq_sqrt (n _)] at this
      simpa only [← univ_product_univ, sum_product] using this
    refine cs.trans ?_
    rw [← hsE, ← sum_mul_sum, sq M0]
    exact mul_le_mul (mul_le_mul hM hM (sum_nonneg fun x _ => m0 x) M00) D (hs_nn w0 d) (by positivity)

end

end DSTriviality.Small
