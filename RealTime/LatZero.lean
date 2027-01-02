import RealTime.LatFld

/-!
# The field at time zero as a limit of smeared fields

`sharp_near`: in `L²` the lattice field at time zero, smeared with `h` on space, is close to the field smeared with `bump ε ⊗ h`, if `ε` is small, uniformly in the spacing.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Current DSTriviality.Flat

/-- A function of space at time `j`. -/
noncomputable def slc (j : ℤ) (u : (Fin 3 → ℤ) →₀ ℝ) : Site →₀ ℝ := u.mapDomain (Fin.cons j)

lemma slc_zero (u : (Fin 3 → ℤ) →₀ ℝ) : slc 0 u = atZero u := rfl

lemma cons_inj (j : ℤ) : Function.Injective (fun y : Fin 3 → ℤ => (Fin.cons j y : Site)) := fun _ _ h => (Fin.cons_inj.1 h).2

lemma slc_cons (j : ℤ) (u : (Fin 3 → ℤ) →₀ ℝ) (y : Fin 3 → ℤ) : slc j u (Fin.cons j y) = u y := by
  unfold slc; exact Finsupp.mapDomain_apply_of_injective (cons_inj j) u y

lemma slc_ne {j : ℤ} (u : (Fin 3 → ℤ) →₀ ℝ) {x : Site} (h : x 0 ≠ j) : slc j u x = 0 := by
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨y, rfl⟩; exact h rfl

lemma slc_cv (S : Site → ℝ) (i j : ℤ) (u : (Fin 3 → ℤ) →₀ ℝ) : cv S (slc i u) (slc j u) = ∑ y ∈ u.support, ∑ y' ∈ u.support, u y * u y' * S (Fin.cons (i - j) (y - y')) := by
  unfold cv slc
  rw [Finsupp.sum_mapDomain_index (by simp [Finsupp.sum]) fun x b c => by simp only [Finsupp.sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring]
  refine sum_congr rfl fun y _ => ?_
  dsimp only
  rw [Finsupp.sum_mapDomain_index (by simp) fun x b c => by ring]
  refine sum_congr rfl fun y' _ => ?_
  refine congrArg (fun z => u y * u y' * S z) ?_
  ext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp

section sharp
variable {a : ℝ} (ap : 0 < a)
include ap

lemma sharp_fin (q : ℝ) (h : Test3) : (Function.support fun y : Fin 3 → ℤ => q * a ^ 2 * h fun i => a * y i).Finite := by
  obtain ⟨R, R1, h0, -⟩ := test3_sup h
  refine (Fintype.piFinset fun _ : Fin 3 => Icc (-(⌊R / a⌋₊ : ℤ)) ⌊R / a⌋₊).finite_toSet.subset fun y hy => ?_
  have hy : ‖fun i => a * (y i : ℝ)‖ < R := by
    by_contra k; exact hy (by dsimp only; rw [h0 _ (not_lt.1 k), mul_zero])
  rw [mem_coe, Fintype.mem_piFinset]
  intro i
  have := (norm_le_pi_norm (fun i => a * (y i : ℝ)) i).trans_lt hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ap] at this
  have : (y i).natAbs ≤ ⌊R / a⌋₊ := by
    refine Nat.le_floor ?_
    rw [Nat.cast_natAbs, Int.cast_abs, le_div_iff₀ ap, mul_comm]; exact this.le
  rw [mem_Icc]; omega

lemma sharp_apply (J z : ℝ) (h : Test3) (y : Fin 3 → ℤ) : sharp J z a h y = √(J / z) * a ^ 2 * h fun i => a * y i := fs_apply (sharp_fin ap _ h) y

lemma sharp_sl {S : Site → ℝ} {J : ℝ} {ζ : ℝ → ℝ} (J0 : 0 < J) (z0 : 0 < ζ a) (h : Test3) (i j : ℤ) :
    cv S (slc i (sharp J (ζ a) a h)) (slc j (sharp J (ζ a) a h)) = sl S J ζ a h (sharp J (ζ a) a h).support (i - j) := by
  rw [slc_cv, sl]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  rw [sharp_apply ap, sharp_apply ap]
  have e : ∀ q s t u : ℝ, q * a ^ 2 * s * (q * a ^ 2 * t) * u = q ^ 2 * (a ^ 4 * (s * t * u)) := fun _ _ _ _ => by ring
  rw [e, Real.sq_sqrt (by positivity), dn]
  field_simp

/-- The smeared field is an average over times. -/
lemma sm_slc (J : ℝ) (ζ : ℝ → ℝ) (h : Test3) {ε : ℝ} {K : ℕ} (hK : ε ≤ a * K) : sm (qn J ζ a) a (ten ε h) = ∑ j ∈ range K, (a * bump ε (a * j)) • slc (j : ℤ) (sharp J (ζ a) a h) := by
  ext x
  rw [sm_apply ap, ten_apply, _root_.sum_apply]
  have tl : slc (x 0) (sharp J (ζ a) a h) x = qn J ζ a * a ^ 2 * h (Fin.tail (Gap.ptr a x)) := by
    have := slc_cons (x 0) (sharp J (ζ a) a h) (Fin.tail x)
    rw [Fin.cons_self_tail] at this
    rw [this, sharp_apply ap]; rfl
  by_cases b : bump ε (Gap.ptr a x 0) = 0
  · rw [b, zero_mul, mul_zero]
    refine (sum_eq_zero fun j _ => ?_).symm
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases e : x 0 = j
    · have : bump ε (a * j) = 0 := by rw [← b, Gap.ptr, e]; norm_num
      rw [this, mul_zero, zero_mul]
    · rw [slc_ne _ e, mul_zero]
  · obtain ⟨b1, b2⟩ := bump_ne b
    have p0 : 0 < x 0 := by rw [Gap.ptr] at b1; exact_mod_cast (mul_pos_iff_of_pos_left ap).1 b1
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le p0.le
    have jK : j < K := by
      rw [Gap.ptr, hj] at b2
      have := b2.trans_le hK
      have := lt_of_mul_lt_mul_left this ap.le
      exact_mod_cast this
    rw [sum_eq_single_of_mem j (mem_range.2 jK) fun i _ ij => by
      rw [FunLike.coe_smul, Pi.smul_apply, slc_ne _ (by rw [hj]; exact fun k => ij (by exact_mod_cast k.symm)), smul_zero]]
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← hj, tl, Gap.ptr, hj]
    push_cast; ring

end sharp

section seq
variable {S : Site → ℝ} {J : ℝ} {ζ : ℝ → ℝ} {a : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (L : LSeq S J ζ a μ)
include L

omit L in
lemma sharp_supp {b : ℝ} (bp : 0 < b) (J z : ℝ) (h : Test3) {R : ℝ} (h0 : ∀ y, R ≤ ‖y‖ → h y = 0) : ∀ y ∈ (sharp J z b h).support, ∀ i, b * |(y i : ℝ)| ≤ R := fun y hy i => by
  rw [Finsupp.mem_support_iff, sharp_apply bp] at hy
  by_contra k
  refine right_ne_zero_of_mul hy (h0 _ ?_)
  have := norm_le_pi_norm (fun i => b * (y i : ℝ)) i
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos bp] at this
  linarith

/-- The field at time zero is bounded in `L²`. -/
theorem LSeq.sharp_bdd (h : Test3) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ‖fld (L.l2 n) (atZero (sharp J (ζ (a n)) (a n) h))‖ ≤ C := by
  obtain ⟨R, R1, h0, hH⟩ := test3_sup h
  obtain ⟨C, hC⟩ := slice_bdd L.c hH R1
  refine ⟨√(|C| + 1), by positivity, ?_⟩
  filter_upwards [hC, L.c.za] with n h1 zn
  have ap := L.c.ap n
  refine Real.le_sqrt_of_sq_le ?_
  rw [← real_inner_self_eq_norm_sq, fld_cv (L.l2 n) (L.two n), ← slc_zero, sharp_sl ap L.c.Jp zn, sub_self]
  linarith [(le_abs_self _).trans (h1 _ (sharp_supp ap J (ζ (a n)) h h0)), le_abs_self C]

/-- **The field at time zero is close to smeared fields.** -/
theorem LSeq.sharp_near (h : Test3) {δ : ℝ} (δ0 : 0 < δ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ᶠ n in atTop, ‖fld (L.l2 n) (atZero (sharp J (ζ (a n)) (a n) h) - sm (qn J ζ (a n)) (a n) (ten ε h))‖ ≤ δ := by
  obtain ⟨R, R1, h0, hH⟩ := test3_sup h
  obtain ⟨C, C0, bd⟩ := L.sharp_bdd h
  obtain ⟨ε₀, e0, df⟩ := slice_diff L.c hH R1 (δ := (δ / 4) ^ 2 / 2) (by positivity)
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
  filter_upwards [bd, df, L.c.za, (Metric.tendsto_nhds.1 r) (min 1 (δ / (2 * C))) (by positivity)] with n h1 h2 zn h3
  have ap := L.c.ap n
  set β := ∑ j ∈ range (K n), a n * bump ε (a n * j) with hβ
  rw [Real.dist_eq, lt_min_iff] at h3
  set Y := fun j : ℕ => fld (L.l2 n) (slc (j : ℤ) (sharp J (ζ (a n)) (a n) h)) with hY
  have y0 : fld (L.l2 n) (atZero (sharp J (ζ (a n)) (a n) h)) = Y 0 := rfl
  have cn : ∀ j, 0 ≤ a n * bump ε (a n * j) := fun j => mul_nonneg ap.le (bump_nonneg _ _)
  have d : ∀ j ∈ range (K n), ‖(a n * bump ε (a n * j)) • (Y 0 - Y j)‖ ≤ a n * bump ε (a n * j) * (δ / 4) := fun j _ => by
    rw [norm_smul, Real.norm_of_nonneg (cn j)]
    by_cases b : bump ε (a n * j) = 0
    · rw [b]; simp
    refine mul_le_mul_of_nonneg_left (le_of_sq_le_sq ?_ (by positivity)) (cn j)
    have ht := (bump_ne b).2
    have s := h2 (0 - (j : ℤ)) (by rw [zero_sub, Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; linarith) _ (sharp_supp ap J (ζ (a n)) h h0)
    have ip : ∀ i j : ℕ, inner ℝ (Y i) (Y j) = sl S J ζ (a n) h (sharp J (ζ (a n)) (a n) h).support (i - j) := fun i j => by
      rw [hY]; dsimp only; rw [fld_cv (L.l2 n) (L.two n), sharp_sl ap L.c.Jp zn]
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ip, ip, ip, sub_self, sub_self, Nat.cast_zero]
    linarith [(abs_le.1 s).2]
  have e : fld (L.l2 n) (atZero (sharp J (ζ (a n)) (a n) h) - sm (qn J ζ (a n)) (a n) (ten ε h)) = (1 - β) • Y 0 + ∑ j ∈ range (K n), (a n * bump ε (a n * j)) • (Y 0 - Y j) := by
    rw [map_sub, y0, sm_slc ap J ζ h (K1 n), map_sum]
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
