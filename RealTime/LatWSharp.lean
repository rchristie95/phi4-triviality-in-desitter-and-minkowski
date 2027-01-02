import RealTime.LatWNear

/-!
# The field at a sharp time on the half-space

`HSeq.diff`: the field at time zero, smeared with a function of space, is close in `L²` to the field at a time `j a` if `j a` is small, uniformly in the spacing `a`.  `HSeq.sharp_near`: it is close to fields smeared in time.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Current DSTriviality.Flat

lemma fld_gm {μ : ProbabilityMeasure (Site → ℝ)} (h : HasL2 μ) (f g : Site →₀ ℝ) : inner ℝ (fld h f) (fld h g) = ∑ x ∈ f.support, ∑ y ∈ g.support, f x * g y * Gm μ x y := by
  rw [fld_ip]
  have I : ∀ x y : Site, Integrable (fun φ : Site → ℝ => φ x * φ y) (μ : Measure (Site → ℝ)) := fun x y => (coord_mem h x).integrable_mul (coord_mem h y)
  unfold pr Finsupp.sum
  have e : ∀ φ : Site → ℝ, (∑ x ∈ f.support, f x * φ x) * ∑ y ∈ g.support, g y * φ y = ∑ x ∈ f.support, ∑ y ∈ g.support, f x * g y * (φ x * φ y) := fun φ => by
    rw [sum_mul_sum]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (I x y).const_mul _]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (I x y).const_mul _]
  exact sum_congr rfl fun y _ => by rw [integral_const_mul]; rfl

lemma slc_sum (i : ℤ) (w : (Fin 3 → ℤ) →₀ ℝ) (F : Site → ℝ) : ∑ x ∈ (slc i w).support, slc i w x * F x = ∑ p ∈ w.support, w p * F (Fin.cons i p) := by
  change (slc i w).sum (fun x c => c * F x) = w.sum fun p c => c * F (Fin.cons i p)
  unfold slc
  exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

/-- Functions of space `ℝ³` that vanish for `y₂ ≤ 0`. -/
def Half3 (u : Test3) : Prop := ∀ y, u y ≠ 0 → 0 < y 2

open Classical in
/-- The sites `p` of space with `a |p_i| ≤ R` and `p₂ > 0`. -/
noncomputable def bx (a R : ℝ) : Finset (Fin 3 → ℤ) := {p ∈ Fintype.piFinset fun _ : Fin 3 => Icc (-(⌊R / a⌋₊ : ℤ)) ⌊R / a⌋₊ | 0 < p 2 ∧ ∀ i, a * |(p i : ℝ)| ≤ R}

lemma mem_bx {a R : ℝ} (a0 : 0 < a) {p : Fin 3 → ℤ} : p ∈ bx a R ↔ 0 < p 2 ∧ ∀ i, a * |(p i : ℝ)| ≤ R := by
  unfold bx
  rw [mem_filter, and_iff_right_iff_imp]
  refine fun h => Fintype.mem_piFinset.2 fun i => ?_
  have : (p i).natAbs ≤ ⌊R / a⌋₊ := by
    refine Nat.le_floor ?_
    rw [Nat.cast_natAbs, Int.cast_abs, le_div_iff₀ a0, mul_comm]; exact h.2 i
  rw [mem_Icc]; omega

/-- The covariance of the field at the time `0` with the field at the time `j a`. -/
noncomputable def Fc (σ : ProbabilityMeasure (Site → ℝ)) (q a : ℝ) (u : Test3) (B : Finset (Fin 3 → ℤ)) (j : ℤ) : ℝ := ∑ x ∈ B ×ˢ B, u (fun i => a * x.1 i) * u (fun i => a * x.2 i) * Kn σ q a j x.1 x.2

section seq
variable {S : Site → ℝ} {J : ℝ} {ζ : ℝ → ℝ} {a q : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (L : HSeq S J ζ a q σ)
include L

theorem HSeq.fc_diff {u : Test3} (u0 : ∀ y, 0 ≤ u y) {R : ℝ} (R1 : 1 ≤ R) (h0 : ∀ y, R ≤ ‖y‖ → u y = 0) (hR : ∀ y, |u y| ≤ R) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ j : ℕ, a n * j ≤ ε → Fc (σ n) (q n) (a n) u (bx (a n) (R + 1)) 0 ≤ Fc (σ n) (q n) (a n) u (bx (a n) (R + 1)) j + δ := by
  classical
  have R0 : 0 < R := by linarith
  obtain ⟨r, r0, nr⟩ := L.near (R := R + 1) (by linarith) (δ := δ / (2 * R ^ 2)) (by positivity)
  obtain ⟨C, C0, hC⟩ := L.all (R := R + 1) (by linarith)
  have uc : UniformContinuous u := u.hasCompactSupport.uniformContinuous_of_continuous u.continuous
  obtain ⟨η, η0, hη⟩ := Metric.uniformContinuous_iff.1 uc (δ / (2 * R * C)) (by positivity)
  refine ⟨min (min (η / 2) 1) r, by positivity, ?_⟩
  filter_upwards [nr, hC] with n h1 h2 j hj
  have ap := L.c.ap n
  have j1 : a n * j ≤ η / 2 := hj.trans ((min_le_left _ _).trans (min_le_left _ _))
  have j2 : a n * j ≤ 1 := hj.trans ((min_le_left _ _).trans (min_le_right _ _))
  have j3 : a n * j ≤ r := hj.trans (min_le_right _ _)
  set ω := δ / (2 * R * C) with hω
  have ω0 : 0 < ω := by positivity
  set B := bx (a n) (R + 1) with hB
  have mB : ∀ {p}, p ∈ B ↔ 0 < p 2 ∧ ∀ i, a n * |(p i : ℝ)| ≤ R + 1 := fun {p} => mem_bx ap
  set U : (Fin 3 → ℤ) → ℝ := fun p => u fun i => a n * p i with hU
  have U0 : ∀ p, 0 ≤ U p := fun p => u0 _
  have UR : ∀ p, U p ≤ R := fun p => (le_abs_self _).trans (hR _)
  set K := Kn (σ n) (q n) (a n) with hK
  have K0 : ∀ j : ℤ, ∀ x ∈ B ×ˢ B, 0 ≤ K j x.1 x.2 := fun j x hx => L.Kn0 n j (mB.1 (mem_product.1 hx).1).1 (mB.1 (mem_product.1 hx).2).1
  -- the shift
  let s : (Fin 3 → ℤ) × (Fin 3 → ℤ) → ℤˣ := fun x => if x.2 0 ≤ x.1 0 then 1 else -1
  let Φ : (Fin 3 → ℤ) × (Fin 3 → ℤ) → (Fin 3 → ℤ) × (Fin 3 → ℤ) := fun x => (x.1, x.2 + Pi.single 0 (s x * j : ℤ))
  let g : (Fin 3 → ℤ) × (Fin 3 → ℤ) → ℝ := fun x => (U x.1 * U x.2 + ω * R) * K j x.1 x.2
  have g0 : ∀ x ∈ B ×ˢ B, 0 ≤ g x := fun x hx => mul_nonneg (add_nonneg (mul_nonneg (U0 _) (U0 _)) (by positivity)) (K0 _ x hx)
  set N := {x ∈ B ×ˢ B | a n * |((x.1 0 - x.2 0 : ℤ) : ℝ)| ≤ r} with hN
  set T := {x ∈ B ×ˢ B | ¬ a n * |((x.1 0 - x.2 0 : ℤ) : ℝ)| ≤ r ∧ U x.2 ≠ 0} with hT
  have far : ∀ x ∈ T, (j : ℤ) < s x * (x.1 0 - x.2 0) := fun x hx => by
    have h := (mem_filter.1 hx).2.1
    push Not at h
    have h : a n * (j : ℝ) < a n * |((x.1 0 - x.2 0 : ℤ) : ℝ)| := lt_of_le_of_lt j3 h
    have h := lt_of_mul_lt_mul_left h ap.le
    have h : (j : ℤ) < |x.1 0 - x.2 0| := by exact_mod_cast h
    by_cases k : x.2 0 ≤ x.1 0
    · simp only [s, k, ite_true, Units.val_one]; rw [abs_of_nonneg (by omega)] at h; omega
    · simp only [s, k, ite_false, Units.val_neg, Units.val_one]; rw [abs_of_neg (by omega)] at h; omega
  have inj : Set.InjOn Φ (T : Set _) := fun x hx y hy e => by
    have fx := far x hx
    have fy := far y hy
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    have e1 : x1 = y1 := congrArg Prod.fst e
    subst e1
    have e2 : x2 + Pi.single 0 (s (x1, x2) * j : ℤ) = y2 + Pi.single 0 (s (x1, y2) * j : ℤ) := congrArg Prod.snd e
    have ss : s (x1, x2) = s (x1, y2) := by
      have e3 := congrFun e2 0
      simp only [Pi.add_apply, Pi.single_eq_same] at e3
      by_cases k1 : x2 0 ≤ x1 0 <;> by_cases k2 : y2 0 ≤ x1 0 <;> simp only [s, k1, k2, ite_true, ite_false, Units.val_one, Units.val_neg] at e3 fx fy ⊢ <;> omega
    rw [ss] at e2
    rw [add_right_cancel e2]
  have inB : ∀ x ∈ T, Φ x ∈ B ×ˢ B := fun x hx => by
    obtain ⟨m, -, m2⟩ := mem_filter.1 hx
    obtain ⟨m1, m3⟩ := mem_product.1 m
    refine mem_product.2 ⟨m1, mB.2 ⟨?_, fun i => ?_⟩⟩
    · change 0 < (x.2 + (Pi.single 0 (s x * j : ℤ) : Fin 3 → ℤ)) 2
      simpa using (mB.1 m3).1
    · have nn : ‖fun i => a n * (x.2 i : ℝ)‖ < R := by by_contra k; exact m2 (h0 _ (not_lt.1 k))
      have n1 := (norm_le_pi_norm (fun i => a n * (x.2 i : ℝ)) i).trans nn.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos ap] at n1
      change a n * |((x.2 + (Pi.single 0 (s x * j : ℤ) : Fin 3 → ℤ)) i : ℝ)| ≤ R + 1
      by_cases k : i = 0
      · subst k
        rw [Pi.add_apply, Pi.single_eq_same]
        have sj : |((s x * j : ℤ) : ℝ)| = j := by rcases Int.units_eq_one_or (s x) with e | e <;> rw [e] <;> simp
        push_cast at sj ⊢
        have := abs_add_le (x.2 0 : ℝ) ((s x : ℤ) * j)
        rw [sj] at this
        nlinarith
      · rw [Pi.add_apply, Pi.single_eq_of_ne k, add_zero]; linarith
  have step : ∀ x ∈ T, U x.1 * U x.2 * K 0 x.1 x.2 ≤ g (Φ x) := fun x hx => by
    obtain ⟨m, -, m2⟩ := mem_filter.1 hx
    obtain ⟨m1, m3⟩ := mem_product.1 m
    have d := L.dia n (s x) x.1 x.2 (mB.1 m1).1 (mB.1 m3).1 j (far x hx).le
    have q0 := L.q0 n
    have k : K 0 x.1 x.2 ≤ K j (Φ x).1 (Φ x).2 := by rw [hK]; unfold Kn; gcongr
    have sh : U x.2 ≤ U (Φ x).2 + ω := by
      have c := hη (a := fun i => a n * (x.2 i : ℝ)) (b := fun i => a n * ((Φ x).2 i : ℝ)) (by
        rw [dist_pi_lt_iff η0]
        intro i
        change dist (a n * (x.2 i : ℝ)) (a n * ((x.2 + (Pi.single 0 (s x * j : ℤ) : Fin 3 → ℤ)) i : ℝ)) < η
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos ap]
        by_cases k : i = 0
        · subst k
          rw [Pi.add_apply, Pi.single_eq_same]
          have sj : |((x.2 0 : ℝ) - ((x.2 0 + s x * j : ℤ) : ℝ))| = j := by rcases Int.units_eq_one_or (s x) with e | e <;> rw [e] <;> simp
          rw [sj]; linarith
        · rw [Pi.add_apply, Pi.single_eq_of_ne k, add_zero, sub_self, abs_zero, mul_zero]; exact η0)
      rw [Real.dist_eq] at c
      have := (abs_lt.1 c).2
      change u _ ≤ u _ + ω
      linarith
    have b : U x.1 * U x.2 ≤ U (Φ x).1 * U (Φ x).2 + ω * R := by
      have := mul_le_mul_of_nonneg_left sh (U0 x.1)
      have := mul_le_mul_of_nonneg_left (UR x.1) ω0.le
      change _ ≤ U x.1 * _ + _
      linarith
    exact mul_le_mul b k (K0 0 x m) (add_nonneg (mul_nonneg (U0 _) (U0 _)) (by positivity))
  have A1 : ∑ x ∈ N, U x.1 * U x.2 * K 0 x.1 x.2 ≤ δ / 2 := by
    calc _ ≤ ∑ x ∈ N, R ^ 2 * K 0 x.1 x.2 := sum_le_sum fun x hx => by
          refine mul_le_mul_of_nonneg_right ?_ (K0 0 x (mem_filter.1 hx).1)
          rw [sq]; exact mul_le_mul (UR _) (UR _) (U0 _) R0.le
      _ ≤ R ^ 2 * (δ / (2 * R ^ 2)) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (h1 B fun p hp => mB.1 hp) (by positivity)
      _ = _ := by field_simp
  have A2 : ∑ x ∈ B ×ˢ B with ¬ a n * |((x.1 0 - x.2 0 : ℤ) : ℝ)| ≤ r, U x.1 * U x.2 * K 0 x.1 x.2 ≤ Fc (σ n) (q n) (a n) u B j + δ / 2 := by
    calc _ = ∑ x ∈ T, U x.1 * U x.2 * K 0 x.1 x.2 := by
          refine (sum_subset (fun x hx => ?_) fun x hx h => ?_).symm
          · obtain ⟨m, m1, -⟩ := mem_filter.1 hx; exact mem_filter.2 ⟨m, m1⟩
          · obtain ⟨m, m1⟩ := mem_filter.1 hx
            have : U x.2 = 0 := by by_contra k; exact h (mem_filter.2 ⟨m, m1, k⟩)
            rw [this]; ring
      _ ≤ ∑ x ∈ T, g (Φ x) := sum_le_sum step
      _ = ∑ y ∈ T.image Φ, g y := (sum_image inj).symm
      _ ≤ ∑ y ∈ B ×ˢ B, g y := sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 inB) fun y hy _ => g0 y hy
      _ = Fc (σ n) (q n) (a n) u B j + ω * R * ∑ y ∈ B ×ˢ B, K j y.1 y.2 := by
          unfold Fc; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by simp only [g]; ring
      _ ≤ Fc (σ n) (q n) (a n) u B j + ω * R * C := by
          gcongr
          exact h2 j (by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact j2) B fun p hp => mB.1 hp
      _ = _ := by rw [hω]; field_simp
  have := sum_filter_add_sum_filter_not (B ×ˢ B) (fun x => a n * |((x.1 0 - x.2 0 : ℤ) : ℝ)| ≤ r) fun x => U x.1 * U x.2 * K 0 x.1 x.2
  change ∑ x ∈ B ×ˢ B, U x.1 * U x.2 * K 0 x.1 x.2 ≤ _
  linarith

/-- Inner products of fields at two times. -/
lemma HSeq.ip {u : Test3} (hu : Half3 u) {R : ℝ} (h0 : ∀ y, R ≤ ‖y‖ → u y = 0) (n : ℕ) (i j : ℤ) :
    inner ℝ (fld (L.l2 n) (slc i (sharp (q n ^ 2) 1 (a n) u))) (fld (L.l2 n) (slc (i + j) (sharp (q n ^ 2) 1 (a n) u))) = Fc (σ n) (q n) (a n) u (bx (a n) (R + 1)) j := by
  classical
  have ap := L.c.ap n
  have q0 := L.q0 n
  set w := sharp (q n ^ 2) 1 (a n) u with hw
  have wa : ∀ y, w y = q n * a n ^ 2 * u fun i => a n * y i := fun y => by rw [hw, sharp_apply ap, div_one, Real.sqrt_sq q0.le]
  have sub : w.support ⊆ bx (a n) (R + 1) := fun y hy => by
    have k := sharp_supp ap _ _ u h0 y hy
    rw [Finsupp.mem_support_iff, wa] at hy
    have := hu _ (right_ne_zero_of_mul hy)
    refine (mem_bx ap).2 ⟨?_, fun i => by linarith [k i]⟩
    exact_mod_cast pos_of_mul_pos_right this ap.le
  rw [fld_gm]
  have e : ∀ (i : ℤ) (F : Site → ℝ), ∑ x ∈ (slc i w).support, slc i w x * F x = ∑ p ∈ bx (a n) (R + 1), w p * F (Fin.cons i p) := fun i F => by
    rw [slc_sum]
    exact sum_subset sub fun p _ h => by rw [Finsupp.notMem_support_iff.1 h, zero_mul]
  simp only [mul_assoc, ← mul_sum]
  simp only [e]
  simp only [mul_sum]
  unfold Fc
  rw [sum_product]
  refine sum_congr rfl fun p hp => sum_congr rfl fun p' hp' => ?_
  have t := L.tr n i 0 j p p' ((mem_bx ap).1 hp).1 ((mem_bx ap).1 hp').1
  rw [zero_add, add_comm j] at t
  rw [t, wa, wa]; unfold Kn; ring

/-- The field at time zero is bounded in `L²`. -/
theorem HSeq.sharp_bdd {u : Test3} (hu : Half3 u) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ‖fld (L.l2 n) (atZero (sharp (q n ^ 2) 1 (a n) u))‖ ≤ C := by
  obtain ⟨R, R1, h0, hR⟩ := test3_sup u
  obtain ⟨C, C0, hC⟩ := L.all (R := R + 1) (by linarith)
  refine ⟨√(R ^ 2 * C), by positivity, ?_⟩
  filter_upwards [hC] with n h1
  have ap := L.c.ap n
  refine Real.le_sqrt_of_sq_le ?_
  rw [← real_inner_self_eq_norm_sq, ← slc_zero]
  have e := L.ip hu h0 n 0 0
  rw [add_zero] at e
  rw [e]
  calc _ ≤ ∑ x ∈ bx (a n) (R + 1) ×ˢ bx (a n) (R + 1), R ^ 2 * Kn (σ n) (q n) (a n) 0 x.1 x.2 := sum_le_sum fun x hx => by
        have m := mem_product.1 hx
        refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (L.Kn0 n 0 ((mem_bx ap).1 m.1).1 ((mem_bx ap).1 m.2).1)
        rw [abs_mul, sq]; exact mul_le_mul (hR _) (hR _) (abs_nonneg _) (by linarith)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (h1 0 (by simp) _ fun p hp => (mem_bx ap).1 hp) (by positivity)

lemma HSeq.diff_pos {u : Test3} (hu : Half3 u) (u0 : ∀ y, 0 ≤ u y) {δ : ℝ} (δ0 : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ j : ℕ, a n * j ≤ ε →
    ‖fld (L.l2 n) (slc 0 (sharp (q n ^ 2) 1 (a n) u)) - fld (L.l2 n) (slc j (sharp (q n ^ 2) 1 (a n) u))‖ ≤ δ := by
  obtain ⟨R, R1, h0, hR⟩ := test3_sup u
  obtain ⟨ε, e0, h⟩ := L.fc_diff u0 R1 h0 hR (δ := δ ^ 2 / 2) (by positivity)
  refine ⟨ε, e0, h.mono fun n hn j hj => le_of_sq_le_sq ?_ δ0.le⟩
  have e1 := L.ip hu h0 n 0 0
  have e2 := L.ip hu h0 n j 0
  have e3 := L.ip hu h0 n 0 j
  rw [add_zero] at e1 e2
  rw [zero_add] at e3
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, e1, e2, e3]
  linarith [hn j hj]

/-- **The field at time zero is close to the field at small times.** -/
theorem HSeq.diff {u : Test3} (hu : Half3 u) {δ : ℝ} (δ0 : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ j : ℕ, a n * j ≤ ε →
    ‖fld (L.l2 n) (slc 0 (sharp (q n ^ 2) 1 (a n) u)) - fld (L.l2 n) (slc j (sharp (q n ^ 2) 1 (a n) u))‖ ≤ δ := by
  have cs : ∀ c : ℝ, HasCompactSupport fun y => max (c * u y) 0 := fun c => HasCompactSupport.intro' u.hasCompactSupport.isCompact u.hasCompactSupport.isClosed fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, max_self]
  let P : ℝ → Test3 := fun c => ⟨⟨fun y => max (c * u y) 0, by have := u.continuous; fun_prop⟩, cs c⟩
  have Pa : ∀ c y, P c y = max (c * u y) 0 := fun _ _ => rfl
  have hP : ∀ c, Half3 (P c) := fun c y hy => hu y fun h => hy (by rw [Pa, h, mul_zero, max_self])
  obtain ⟨ε₁, e1, h1⟩ := L.diff_pos (hP 1) (fun y => le_max_right _ _) (half_pos δ0)
  obtain ⟨ε₂, e2, h2⟩ := L.diff_pos (hP (-1)) (fun y => le_max_right _ _) (half_pos δ0)
  refine ⟨min ε₁ ε₂, by positivity, ?_⟩
  filter_upwards [h1, h2] with n k1 k2 j hj
  have s : sharp (q n ^ 2) 1 (a n) u = sharp (q n ^ 2) 1 (a n) (P 1) - sharp (q n ^ 2) 1 (a n) (P (-1)) := by
    ext y
    rw [FunLike.coe_sub, Pi.sub_apply]
    simp only [sharp_apply (L.c.ap n), Pa, ← mul_sub]
    congr 1
    rcases le_total 0 (u fun i => a n * y i) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have sl : ∀ j : ℤ, slc j (sharp (q n ^ 2) 1 (a n) u) = slc j (sharp (q n ^ 2) 1 (a n) (P 1)) - slc j (sharp (q n ^ 2) 1 (a n) (P (-1))) := fun j => by
    rw [s]; exact map_sub (Finsupp.mapDomain.addMonoidHom (M := ℝ) (fun p : Fin 3 → ℤ => (Fin.cons j p : Site))) _ _
  have a1 := k1 j (hj.trans (min_le_left _ _))
  have a2 := k2 j (hj.trans (min_le_right _ _))
  rw [sl, sl, map_sub, map_sub, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (by linarith)

/-- **The field at time zero is close to smeared fields.** -/
theorem HSeq.sharp_near {u : Test3} (hu : Half3 u) {δ : ℝ} (δ0 : 0 < δ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ᶠ n in atTop, ‖fld (L.l2 n) (atZero (sharp (q n ^ 2) 1 (a n) u) - sm (q n) (a n) (ten ε u))‖ ≤ δ := by
  obtain ⟨C, C0, bd⟩ := L.sharp_bdd hu
  obtain ⟨ε₀, e0, df⟩ := L.diff hu (δ := δ / 4) (by positivity)
  refine ⟨ε₀, e0, fun ε εp εl => ?_⟩
  set K : ℕ → ℕ := fun n => ⌈ε / a n⌉₊ with hK
  have K1 : ∀ n, ε ≤ a n * K n := fun n => by
    have := Nat.le_ceil (ε / a n); rw [div_le_iff₀ (L.c.ap n)] at this; rwa [mul_comm]
  have K2 : ∀ n, a n * K n ≤ ε + a n := fun n => by
    have ap := L.c.ap n
    have := (Nat.ceil_lt_add_one (show 0 ≤ ε / a n by positivity)).le
    calc a n * K n ≤ a n * (ε / a n + 1) := by gcongr
      _ = _ := by field_simp
  have r := riemann εp L.c.ap L.c.a0 K1 K2
  filter_upwards [bd, df, (Metric.tendsto_nhds.1 r) (min 1 (δ / (2 * C))) (by positivity)] with n h1 h2 h3
  have ap := L.c.ap n
  set β := ∑ j ∈ range (K n), a n * bump ε (a n * j) with hβ
  rw [Real.dist_eq, lt_min_iff] at h3
  set Y := fun j : ℕ => fld (L.l2 n) (slc (j : ℤ) (sharp (q n ^ 2) 1 (a n) u)) with hY
  have y0 : fld (L.l2 n) (atZero (sharp (q n ^ 2) 1 (a n) u)) = Y 0 := rfl
  have cn : ∀ j, 0 ≤ a n * bump ε (a n * j) := fun j => mul_nonneg ap.le (bump_nonneg _ _)
  have d : ∀ j ∈ range (K n), ‖(a n * bump ε (a n * j)) • (Y 0 - Y j)‖ ≤ a n * bump ε (a n * j) * (δ / 4) := fun j _ => by
    rw [norm_smul, Real.norm_of_nonneg (cn j)]
    by_cases b : bump ε (a n * j) = 0
    · rw [b]; simp
    exact mul_le_mul_of_nonneg_left (h2 j ((bump_ne b).2.le.trans εl)) (cn j)
  have qe : qn (q n ^ 2) (fun _ => 1) (a n) = q n := by unfold qn; rw [div_one, Real.sqrt_sq (L.q0 n).le]
  have e : fld (L.l2 n) (atZero (sharp (q n ^ 2) 1 (a n) u) - sm (q n) (a n) (ten ε u)) = (1 - β) • Y 0 + ∑ j ∈ range (K n), (a n * bump ε (a n * j)) • (Y 0 - Y j) := by
    have t := sm_slc ap (q n ^ 2) (fun _ => 1) u (K1 n)
    rw [qe] at t
    rw [map_sub, y0, t, map_sum]
    simp only [map_smul, smul_sub, sum_sub_distrib, ← sum_smul]
    rw [sub_smul, one_smul, ← hβ]; abel
  rw [e]
  have t2 : ‖∑ j ∈ range (K n), (a n * bump ε (a n * j)) • (Y 0 - Y j)‖ ≤ β * (δ / 4) := (norm_sum_le _ _).trans ((sum_le_sum d).trans_eq (by rw [hβ, sum_mul]))
  have t1 : ‖(1 - β) • Y 0‖ ≤ δ / (2 * C) * C := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul h3.2.le h1 (norm_nonneg _) (by positivity)
  have b2 : β ≤ 2 := by linarith [(abs_lt.1 h3.1).2]
  have c1 : δ / (2 * C) * C = δ / 2 := by field_simp
  refine (norm_add_le _ _).trans ?_
  nlinarith

end seq

end RealTime.Lat
