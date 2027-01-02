import RealTime.LatZero
import RealTime.LatWRef

/-!
# The field at a sharp time on the half-space: the estimate

`HSeq`: what is used about the states on the half-space.  `HSeq.diff`: for `u ≥ 0` the covariance of the field at time `0` with the field at time `j a`, both smeared with `u` on space, is close to the variance at time `0`
if `j a` is small, uniformly in the spacing.  No limit of the two-point function is used: near the plane where the first coordinates parallel to the boundary agree the full-space function is an upper bound,
and elsewhere the diagonal reflections compare the time `0` with the time `j a`.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Current DSTriviality.Flat

section row
variable {S : Z4 → ℝ} {J : ℝ} {ζ : ℝ → ℝ} {a : ℕ → ℝ} (c : Crit S J ζ a)
include c

omit c in
lemma Kf_le {r : ℝ} (r0 : 0 < r) {u : Fin 4 → ℝ} (h : r ≤ ‖u‖) : Kf u ≤ 1 / r ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, r ≤ |u i| := by
    by_contra k
    push Not at k
    exact absurd h (not_le.2 ((pi_norm_lt_iff r0).2 k))
  have pi3 := Real.pi_gt_three
  have w1 : r ^ 2 ≤ ∑ j, u j ^ 2 := by
    have : r ^ 2 ≤ u i ^ 2 := by rw [← sq_abs (u i)]; gcongr
    exact this.trans (single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
  unfold Kf
  refine one_div_le_one_div_of_le (by positivity) ?_
  have p1 : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith
  calc r ^ 2 ≤ ∑ j, u j ^ 2 := w1
    _ = 1 * ∑ j, u j ^ 2 := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right p1 (sum_nonneg fun _ _ => sq_nonneg _)

omit c in
lemma box_card {b r R : ℝ} (b0 : 0 < b) (br : b ≤ r) (bR : b ≤ R) (A : Finset (Fin 3 → ℤ)) (h0 : ∀ z ∈ A, b * |(z 0 : ℝ)| ≤ r) (h : ∀ z ∈ A, ∀ i, b * |(z i : ℝ)| ≤ R) : b ^ 3 * #A ≤ 27 * r * R ^ 2 := by
  have r0 := b0.trans_le br
  have R0 := b0.trans_le bR
  have key : ∀ (t : ℝ) (w : ℤ), b * |(w : ℝ)| ≤ t → w ∈ Icc (-(⌊t / b⌋₊ : ℤ)) ⌊t / b⌋₊ := fun t w hw => by
    have : w.natAbs ≤ ⌊t / b⌋₊ := by
      refine Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs, le_div_iff₀ b0, mul_comm]; exact hw
    rw [mem_Icc]; omega
  have sub : A ⊆ Fintype.piFinset fun i : Fin 3 => Icc (-(⌊(if i = 0 then r else R) / b⌋₊ : ℤ)) ⌊(if i = 0 then r else R) / b⌋₊ := fun z hz => by
    rw [Fintype.mem_piFinset]; intro i
    by_cases k : i = 0
    · subst k; rw [ite_eq_left rfl]; exact key _ _ (h0 z hz)
    · rw [ite_eq_right k]; exact key _ _ (h z hz i)
  have cd := card_le_card sub
  rw [Fintype.card_piFinset, Fin.prod_univ_three] at cd
  have e : ∀ m : ℕ, ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := fun m => by omega
  simp only [Int.card_Icc, e, ite_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_false] at cd
  have cd : (#A : ℝ) ≤ (2 * ⌊r / b⌋₊ + 1) * (2 * ⌊R / b⌋₊ + 1) * (2 * ⌊R / b⌋₊ + 1) := by exact_mod_cast cd
  have f : ∀ t : ℝ, b ≤ t → b * (2 * ⌊t / b⌋₊ + 1) ≤ 3 * t := fun t bt => by
    have := Nat.floor_le (show 0 ≤ t / b by have := b0.trans_le bt; positivity)
    rw [le_div_iff₀ b0] at this; nlinarith
  calc b ^ 3 * #A ≤ b ^ 3 * ((2 * ⌊r / b⌋₊ + 1) * (2 * ⌊R / b⌋₊ + 1) * (2 * ⌊R / b⌋₊ + 1)) := by gcongr
    _ = (b * (2 * ⌊r / b⌋₊ + 1)) * (b * (2 * ⌊R / b⌋₊ + 1)) * (b * (2 * ⌊R / b⌋₊ + 1)) := by ring
    _ ≤ (3 * r) * (3 * R) * (3 * R) := mul_le_mul (mul_le_mul (f r br) (f R bR) (by positivity) (by positivity)) (f R bR) (by positivity) (by positivity)
    _ = _ := by ring

/-- **One row of the two-point function near the plane `z₀ = 0`.** -/
theorem Crit.slab {R : ℝ} (R1 : 1 ≤ R) {δ : ℝ} (δ0 : 0 < δ) : ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ j : ℤ, a n * |(j : ℝ)| ≤ 1 → ∀ A : Finset (Fin 3 → ℤ), (∀ z ∈ A, a n * |(z 0 : ℝ)| ≤ r) →
    (∀ z ∈ A, ∀ i, a n * |(z i : ℝ)| ≤ R) → ∑ z ∈ A, a n ^ 3 * dn S J ζ (a n) (Fin.cons j z) ≤ δ := by
  classical
  obtain ⟨r₁, r0, nr⟩ := c.near (half_pos δ0)
  set M := 1 / r₁ ^ 2 + 1 with hM
  have M0 : 0 < M := by positivity
  refine ⟨δ / (2 * (27 * R ^ 2 * M)), by positivity, ?_⟩
  set r := δ / (2 * (27 * R ^ 2 * M)) with hr
  have rp : 0 < r := by positivity
  filter_upwards [nr, c.unif (R := R) r0 one_pos, c.a0.eventually_le_const rp, c.a0.eventually_le_const one_pos] with n h1 h2 h3 h4 j hj A hA hA'
  have ap := c.ap n
  rw [← sum_filter_add_sum_filter_not A fun z => ∀ i, a n * |(z i : ℝ)| ≤ r₁]
  have t1 := h1 j {z ∈ A | ∀ i, a n * |(z i : ℝ)| ≤ r₁} fun z hz => (mem_filter.1 hz).2
  have t2 : ∑ z ∈ A with ¬ ∀ i, a n * |(z i : ℝ)| ≤ r₁, a n ^ 3 * dn S J ζ (a n) (Fin.cons j z) ≤ δ / 2 := by
    calc _ ≤ ∑ z ∈ A with ¬ ∀ i, a n * |(z i : ℝ)| ≤ r₁, a n ^ 3 * M := sum_le_sum fun z hz => by
          obtain ⟨m1, m2⟩ := mem_filter.1 hz
          push Not at m2
          obtain ⟨e1, e2⟩ := far_norm ap z j m2 (hA' z m1) (by rw [abs_mul, abs_of_pos ap]; linarith)
          have := (abs_le.1 (h2 _ e1 e2)).2
          have := Kf_le r0 e1
          gcongr; linarith
      _ ≤ ∑ z ∈ A, a n ^ 3 * M := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = a n ^ 3 * #A * M := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ 27 * r * R ^ 2 * M := mul_le_mul_of_nonneg_right (box_card ap h3 (h4.trans R1) A hA hA') M0.le
      _ = δ / 2 := by rw [hr]; field_simp
  linarith

/-- Rows are bounded. -/
theorem Crit.row {R : ℝ} (R1 : 1 ≤ R) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ j : ℤ, a n * |(j : ℝ)| ≤ 1 → ∀ A : Finset (Fin 3 → ℤ),
    (∀ z ∈ A, ∀ i, a n * |(z i : ℝ)| ≤ R) → ∑ z ∈ A, a n ^ 3 * dn S J ζ (a n) (Fin.cons j z) ≤ C := by
  classical
  obtain ⟨r₁, r0, nr⟩ := c.near one_pos
  set M := 1 / r₁ ^ 2 + 1 with hM
  have M0 : 0 < M := by positivity
  refine ⟨1 + 27 * R * R ^ 2 * M, by positivity, ?_⟩
  filter_upwards [nr, c.unif (R := R) r0 one_pos, c.a0.eventually_le_const one_pos] with n h1 h2 h4 j hj A hA'
  have ap := c.ap n
  rw [← sum_filter_add_sum_filter_not A fun z => ∀ i, a n * |(z i : ℝ)| ≤ r₁]
  have t1 := h1 j {z ∈ A | ∀ i, a n * |(z i : ℝ)| ≤ r₁} fun z hz => (mem_filter.1 hz).2
  refine add_le_add t1 ?_
  calc _ ≤ ∑ z ∈ A with ¬ ∀ i, a n * |(z i : ℝ)| ≤ r₁, a n ^ 3 * M := sum_le_sum fun z hz => by
        obtain ⟨m1, m2⟩ := mem_filter.1 hz
        push Not at m2
        obtain ⟨e1, e2⟩ := far_norm ap z j m2 (hA' z m1) (by rw [abs_mul, abs_of_pos ap]; linarith)
        have := (abs_le.1 (h2 _ e1 e2)).2
        have := Kf_le r0 e1
        gcongr; linarith
    _ ≤ ∑ z ∈ A, a n ^ 3 * M := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = a n ^ 3 * #A * M := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 27 * R * R ^ 2 * M := mul_le_mul_of_nonneg_right (box_card ap (h4.trans R1) (h4.trans R1) A (fun z hz => hA' z hz 0) hA') M0.le

end row

/-! ### States on the half-space -/

/-- The two-point function of a law. -/
noncomputable def Gm (σ : ProbabilityMeasure (Site → ℝ)) (x y : Site) : ℝ := ∫ φ, φ x * φ y ∂(σ : Measure (Site → ℝ))

lemma Gm_symm (σ : ProbabilityMeasure (Site → ℝ)) (x y : Site) : Gm σ x y = Gm σ y x := by unfold Gm; simp only [mul_comm]

/-- **What is used about the states `σ_n` on the half-space**, at the spacings `a_n` and for the field with the coefficients `q_n a_n³`. -/
structure HSeq (S : Site → ℝ) (J : ℝ) (ζ : ℝ → ℝ) (a q : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop where
  c : Crit S J ζ a
  l2 : ∀ n, HasL2 (σ n)
  sym : ∀ n, Sym (σ n)
  G0 : ∀ n x y, 0 < x 3 → 0 < y 3 → 0 ≤ Gm (σ n) x y
  le : ∀ n x y, 0 < x 3 → 0 < y 3 → Gm (σ n) x y ≤ S (x - y)
  tr : ∀ n (m i j : ℤ) (p p' : Fin 3 → ℤ), 0 < p 2 → 0 < p' 2 → Gm (σ n) (Fin.cons (i + m) p) (Fin.cons (j + m) p') = Gm (σ n) (Fin.cons i p) (Fin.cons j p')
  dia : ∀ n (s : ℤˣ) (p p' : Fin 3 → ℤ), 0 < p 2 → 0 < p' 2 → ∀ j : ℕ, (j : ℤ) ≤ s * (p 0 - p' 0) →
    Gm (σ n) (Fin.cons 0 p) (Fin.cons 0 p') ≤ Gm (σ n) (Fin.cons 0 p) (Fin.cons (j : ℤ) (p' + Pi.single 0 (s * j : ℤ)))
  q0 : ∀ n, 0 < q n
  qb : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, q n ^ 2 ≤ B * (J / ζ (a n))

section seq
variable {S : Site → ℝ} {J : ℝ} {ζ : ℝ → ℝ} {a q : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (L : HSeq S J ζ a q σ)
include L

/-- The normalised two-point function of the sites `(0, p)` and `(j, p')`. -/
noncomputable def Kn (σ : ProbabilityMeasure (Site → ℝ)) (q a : ℝ) (j : ℤ) (p p' : Fin 3 → ℤ) : ℝ := q ^ 2 * a ^ 4 * Gm σ (Fin.cons 0 p) (Fin.cons j p')

lemma HSeq.Kn0 (n : ℕ) (j : ℤ) {p p' : Fin 3 → ℤ} (h : 0 < p 2) (h' : 0 < p' 2) : 0 ≤ Kn (σ n) (q n) (a n) j p p' := by
  have := L.G0 n (Fin.cons 0 p) (Fin.cons j p') h h'
  have := L.q0 n
  unfold Kn; positivity

/-- Comparison with the whole lattice. -/
lemma HSeq.Kn_le : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ (j : ℤ) (p p' : Fin 3 → ℤ), 0 < p 2 → 0 < p' 2 → Kn (σ n) (q n) (a n) j p p' ≤ B * a n ^ 3 * (a n ^ 3 * dn S J ζ (a n) (Fin.cons (-j) (p - p'))) := by
  obtain ⟨B, B0, hB⟩ := L.qb
  refine ⟨B, B0, ?_⟩
  filter_upwards [hB, L.c.za] with n h1 zn j p p' h h'
  have ap := L.c.ap n
  have e : (Fin.cons 0 p : Site) - Fin.cons j p' = Fin.cons (-j) (p - p') := by
    ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have g := L.le n (Fin.cons 0 p) (Fin.cons j p') h h'
  rw [e] at g
  have s0 := L.c.S0 (Fin.cons (-j) (p - p'))
  unfold Kn dn
  calc _ ≤ q n ^ 2 * a n ^ 4 * S (Fin.cons (-j) (p - p')) := by gcongr
    _ ≤ B * (J / ζ (a n)) * a n ^ 4 * S (Fin.cons (-j) (p - p')) := by gcongr
    _ = _ := by field_simp

/-- The pairs with `|p₀ - p'₀| ≤ r/a` contribute little. -/
lemma HSeq.near {R : ℝ} (R1 : 1 ≤ R) {δ : ℝ} (δ0 : 0 < δ) : ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ Y : Finset (Fin 3 → ℤ), (∀ p ∈ Y, 0 < p 2 ∧ ∀ i, a n * |(p i : ℝ)| ≤ R) →
    ∑ x ∈ Y ×ˢ Y with a n * |((x.1 0 - x.2 0 : ℤ) : ℝ)| ≤ r, Kn (σ n) (q n) (a n) 0 x.1 x.2 ≤ δ := by
  classical
  obtain ⟨B, B0, hB⟩ := L.Kn_le
  obtain ⟨r, r0, hr⟩ := L.c.slab (R := 2 * R) (by linarith) (δ := δ / (B * (27 * R * R ^ 2))) (by positivity)
  refine ⟨r, r0, ?_⟩
  filter_upwards [hB, hr, L.c.a0.eventually_le_const one_pos] with n h1 h2 h3 Y hY
  have ap := L.c.ap n
  rw [sum_filter, sum_product]
  have row : ∀ p ∈ Y, ∑ p' ∈ Y, (if a n * |((p 0 - p' 0 : ℤ) : ℝ)| ≤ r then Kn (σ n) (q n) (a n) 0 p p' else 0) ≤ B * a n ^ 3 * (δ / (B * (27 * R * R ^ 2))) := fun p hp => by
    rw [← sum_filter]
    have inj : Set.InjOn (fun p' => p - p') ({p' ∈ Y | a n * |((p 0 - p' 0 : ℤ) : ℝ)| ≤ r} : Finset _) := fun u _ v _ e => sub_right_injective e
    have t := h2 (-0) (by simp) (({p' ∈ Y | a n * |((p 0 - p' 0 : ℤ) : ℝ)| ≤ r} : Finset _).image fun p' => p - p') (fun z hz => by
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hz; exact (mem_filter.1 hy').2) fun z hz i => by
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hz
      have e1 := (hY p hp).2 i
      have e2 := (hY y' (mem_filter.1 hy').1).2 i
      have e3 := abs_sub (p i : ℝ) (y' i)
      push_cast [Pi.sub_apply]
      nlinarith
    rw [sum_image inj] at t
    calc _ ≤ ∑ p' ∈ Y with a n * |((p 0 - p' 0 : ℤ) : ℝ)| ≤ r, B * a n ^ 3 * (a n ^ 3 * dn S J ζ (a n) (Fin.cons (-0) (p - p'))) := sum_le_sum fun p' hp' => h1 0 p p' (hY p hp).1 (hY p' (mem_filter.1 hp').1).1
      _ ≤ _ := by rw [← mul_sum]; gcongr
  calc _ ≤ ∑ p ∈ Y, B * a n ^ 3 * (δ / (B * (27 * R * R ^ 2))) := sum_le_sum row
    _ = a n ^ 3 * #Y * (B * (δ / (B * (27 * R * R ^ 2)))) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 27 * R * R ^ 2 * (B * (δ / (B * (27 * R * R ^ 2)))) :=
      mul_le_mul_of_nonneg_right (box_card ap (h3.trans R1) (h3.trans R1) Y (fun z hz => (hY z hz).2 0) fun z hz => (hY z hz).2) (by positivity)
    _ = δ := by field_simp

/-- All sums are bounded. -/
lemma HSeq.all {R : ℝ} (R1 : 1 ≤ R) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ j : ℤ, a n * |(j : ℝ)| ≤ 1 → ∀ Y : Finset (Fin 3 → ℤ), (∀ p ∈ Y, 0 < p 2 ∧ ∀ i, a n * |(p i : ℝ)| ≤ R) →
    ∑ x ∈ Y ×ˢ Y, Kn (σ n) (q n) (a n) j x.1 x.2 ≤ C := by
  classical
  obtain ⟨B, B0, hB⟩ := L.Kn_le
  obtain ⟨C, C0, hC⟩ := L.c.row (R := 2 * R) (by linarith)
  refine ⟨27 * R * R ^ 2 * (B * C), by positivity, ?_⟩
  filter_upwards [hB, hC, L.c.a0.eventually_le_const one_pos] with n h1 h2 h3 j hj Y hY
  have ap := L.c.ap n
  rw [sum_product]
  have row : ∀ p ∈ Y, ∑ p' ∈ Y, Kn (σ n) (q n) (a n) j p p' ≤ B * a n ^ 3 * C := fun p hp => by
    have inj : Set.InjOn (fun p' => p - p') (Y : Set (Fin 3 → ℤ)) := fun u _ v _ e => sub_right_injective e
    have t := h2 (-j) (by simpa using hj) (Y.image fun p' => p - p') fun z hz i => by
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hz
      have e1 := (hY p hp).2 i
      have e2 := (hY y' hy').2 i
      have e3 := abs_sub (p i : ℝ) (y' i)
      push_cast [Pi.sub_apply]
      nlinarith
    rw [sum_image inj] at t
    calc _ ≤ ∑ p' ∈ Y, B * a n ^ 3 * (a n ^ 3 * dn S J ζ (a n) (Fin.cons (-j) (p - p'))) := sum_le_sum fun p' hp' => h1 j p p' (hY p hp).1 (hY p' hp').1
      _ ≤ _ := by rw [← mul_sum]; gcongr
  calc _ ≤ ∑ p ∈ Y, B * a n ^ 3 * C := sum_le_sum row
    _ = a n ^ 3 * #Y * (B * C) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (box_card ap (h3.trans R1) (h3.trans R1) Y (fun z hz => (hY z hz).2 0) fun z hz => (hY z hz).2) (by positivity)

end seq

end RealTime.Lat
