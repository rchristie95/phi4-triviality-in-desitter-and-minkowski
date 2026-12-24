module

public import DSTriviality.PhiInd

/-!
# The mass of the exit kernel with one logarithm

`ph_bound1`: `ph j ≤ 1 + C (l/J²) (1 + log (1 + j))` for all `j ≤ L`, if `(l/J²) (1 + log (1 + L))` is small (`ph_bound` needs the square of the logarithm).

The sum of `G_B(x, v)` over the points `v` at distance less than `2ρ` from the outside of a cube `B` is at most `C ρ²`, uniformly in `x` and in the size of the cube (`layer`).  Near a face this follows with the square root of
the height as a supersolution, inside with the quadratic function `qs`.  Each scale `ρ` then contributes a constant to the sum of `dB`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Exit

open Current Flat
open GS (nphi nphi_law)

variable {l mu : ℝ} {J : ℝ≥0}

lemma sqrt_pair {H t : ℝ} (H0 : 0 < H) (h : |t| ≤ H) : √(H + t) + √(H - t) ≤ √H * (2 - t ^ 2 / (4 * H ^ 2)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  set a := √(H + t) with ha
  set b := √(H - t) with hb
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  have a2 : a ^ 2 = H + t := Real.sq_sqrt (by linarith)
  have b2 : b ^ 2 = H - t := Real.sq_sqrt (by linarith)
  have q0 : 0 ≤ t ^ 2 / H ^ 2 := by positivity
  have q1 : t ^ 2 / H ^ 2 ≤ 1 := by rw [div_le_one (by positivity), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  set q := t ^ 2 / H ^ 2 with hq
  have e : t ^ 2 / (4 * H ^ 2) = q / 4 := by rw [hq]; field_simp
  rw [e]
  have ab : a * b ≤ H * (1 - q / 2) := by
    refine abs_le_of_sq_le_sq' ?_ (by nlinarith) |>.2
    have : (a * b) ^ 2 = H ^ 2 * (1 - q) := by rw [mul_pow, a2, b2, hq]; field_simp; ring
    rw [this, mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hs : √H ^ 2 = H := Real.sq_sqrt H0.le
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) |>.2
  rw [mul_pow, hs]
  have : (a + b) ^ 2 = 2 * H + 2 * (a * b) := by linear_combination a2 + b2
  rw [this]
  nlinarith [mul_nonneg H0.le (sq_nonneg q)]

section
variable (hl : 0 < l)
include hl

/-- The square root is a supersolution. -/
lemma sqrt_exit {i : Fin 4} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {r : ℕ} {H : ℝ} (H0 : 0 < H) (hH : (r : ℝ) ≤ H) :
    ∑ z ∈ zb r, E l mu J r z * √(H + (σ * z i : ℤ)) ≤ √H * (ph l mu J r - mo l mu J r / (32 * H ^ 2)) := by
  have s2 : (σ : ℝ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have fl := sum_flip (l := l) (mu := mu) (J := J) hl i r fun z => √(H + (σ * z i : ℤ))
  have two : 2 * ∑ z ∈ zb r, E l mu J r z * √(H + (σ * z i : ℤ)) ≤ ∑ z ∈ zb r, (E l mu J r z * (√H * 2) - E l mu J r z * (z i : ℝ) ^ 2 * (√H / (4 * H ^ 2))) := by
    rw [two_mul]; nth_rw 2 [← fl]
    rw [← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have b : |(z i : ℝ)| ≤ r := by
      have h : ((z i).natAbs : ℝ) ≤ r := by exact_mod_cast (le_nrm z i).trans (mem_zb.1 hz)
      rwa [Nat.cast_natAbs, Int.cast_abs] at h
    have b' : |(σ * z i : ℝ)| ≤ H := by
      rw [abs_mul, show |(σ : ℝ)| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]; exact b.trans hH
    have p := sqrt_pair H0 b'
    rw [mul_pow, s2, one_mul] at p
    rw [flip_ap, ite_eq_left rfl, ← mul_add]
    refine (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) p) (E_nn hl _ _)).trans (le_of_eq (by ring))
    push_cast
    congr 2; ring
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, mo_one hl] at two
  unfold ph
  have : mo l mu J r / 4 * (√H / (4 * H ^ 2)) = 2 * (√H * (mo l mu J r / (32 * H ^ 2))) := by field_simp; ring
  rw [mul_sub]
  linarith

/-- The sum over the points near the outside of a cube. -/
noncomputable def Ly (l mu : ℝ) (J : ℝ≥0) (j ρ : ℕ) (x : Z4) : ℝ := ∑ v ∈ bl j, gg l mu J (bl j) x v * if j - nrm v < 2 * ρ then 1 else 0

omit hl in
lemma Ly_out {j ρ : ℕ} {x : Z4} (h : x ∉ bl j) : Ly l mu J j ρ x = 0 := sum_eq_zero fun v _ => by rw [gg_out (Or.inl h), zero_mul]

/-- Near a face: the part that goes far from the face is small. -/
lemma near_face {C : ℝ} (I : IR l mu J C) (J0 : 0 < J) {j ρ : ℕ} (ρ0 : 0 < ρ) (P : ∀ r : ℕ, 0 < r → 2 * r ≤ j + 1 → 1 ≤ ph l mu J r ∧ ph l mu J r ≤ 1 + 1 / 1024)
    {M : ℝ} (M0 : 0 ≤ M) (hM : ∀ x, Ly l mu J j ρ x ≤ M) {x : Z4} (hx : x ∈ bl j) (xρ : j - nrm x < 2 * ρ) : Ly l mu J j ρ x ≤ M / 16 + 2 ^ 25 * C * (ρ : ℝ) ^ 2 := by
  have C1 := I.one
  have xj := mem_bl.1 hx
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ univ_nonempty fun i => (x i).natAbs
  change nrm x = _ at hi
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ht i σ j x = ((j - nrm x : ℕ) : ℤ) := by
    unfold ht
    rcases Int.natAbs_eq (x i) with q | q
    · exact ⟨-1, Or.inr rfl, by omega⟩
    · exact ⟨1, Or.inl rfl, by omega⟩
  have ρ0' : (0 : ℝ) < ρ := by exact_mod_cast ρ0
  set s := √(512 * ρ) with hs'
  have s0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have ss : s ^ 2 = 512 * ρ := Real.sq_sqrt (by positivity)
  set V := (bl j).filter fun v => ht i σ j v < 512 * ρ with hV
  have hb : ∀ y ∈ bl j, 1 ≤ ht i σ j y ∧ ht i σ j y ≤ 2 * j - 1 := fun y hy => by
    have h1 := (le_nrm y i).trans_lt (mem_bl.1 hy)
    unfold ht; rcases hσ with rfl | rfl <;> omega
  set R : Z4 → ℕ := fun x => ((ht i σ j x + 3) / 4).toNat with hR
  have hR' : ∀ x ∈ V, 0 < R x ∧ (4 * R x : ℤ) ≤ ht i σ j x + 3 ∧ ht i σ j x ≤ 4 * R x ∧ (R x : ℤ) ≤ ht i σ j x := fun x hx => by
    have := (hb x (mem_filter.1 hx).1).1; simp only [hR]; omega
  have zi : ∀ (z : Z4) r, nrm z ≤ r → |σ * z i| ≤ (r : ℤ) := fun z r hz => by
    have := (le_nrm z i).trans hz
    rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul, Int.abs_eq_natAbs]; exact_mod_cast this
  set D := M / s + 2048 * C * s ^ 3 with hD
  have D0 : 0 < D := by positivity
  have key := maxp (l := l) (mu := mu) (J := J) hl (V := V) (u := Ly l mu J j ρ) (w := fun y => D * √(ht i σ j y : ℝ)) (a := fun y => 1 * (C * (R y : ℝ) ^ 2)) (R := R)
    (fun y hy => by have : (0 : ℝ) < ht i σ j y := by exact_mod_cast (hb y (mem_filter.1 hy).1).1
                    positivity) (fun _ _ => by positivity) (fun y hy z hz m => ⟨by positivity, ?_⟩) (fun y hy => ?_) (fun y hy => ?_) x (mem_filter.2 ⟨hx, by rw [hs]; omega⟩)
  · refine key.trans ?_
    have h1 : (ht i σ j x : ℝ) ≤ (s / 16) ^ 2 := by
      rw [div_pow, ss, hs]; push_cast
      have : ((j - nrm x : ℕ) : ℝ) ≤ 2 * ρ := by exact_mod_cast xρ.le
      linarith
    have h2 : √(ht i σ j x : ℝ) ≤ s / 16 := Real.sqrt_le_iff.2 ⟨by positivity, h1⟩
    calc _ ≤ D * (s / 16) := mul_le_mul_of_nonneg_left h2 D0.le
      _ = M / 16 + 128 * C * (s ^ 2) ^ 2 := by rw [hD]; field_simp; ring
      _ = _ := by rw [ss]; ring
  · by_cases k : z + y ∈ bl j
    · have h1 : (512 : ℤ) * ρ ≤ ht i σ j (z + y) := by
        by_contra c; exact m (mem_filter.2 ⟨k, not_le.1 c⟩)
      have h2 : s ^ 2 ≤ ht i σ j (z + y) := by rw [ss]; exact_mod_cast h1
      have h3 : s ≤ √(ht i σ j (z + y) : ℝ) := Real.le_sqrt_of_sq_le h2
      calc _ ≤ M := hM _
        _ = M / s * s := by field_simp
        _ ≤ D * √(ht i σ j (z + y) : ℝ) := mul_le_mul (le_add_of_nonneg_right (by positivity)) h3 s0.le D0.le
    · rw [Ly_out k]; positivity
  · obtain ⟨r0, r1, r2, r3⟩ := hR' y hy
    refine (sum_step hl J0 (mem_filter.1 hy).1 r0 fun v _ => by split_ifs <;> norm_num).trans (add_le_add_left ?_ _)
    exact first_le hl I r0 y zero_le_one fun v _ _ => by split_ifs <;> norm_num
  · obtain ⟨r0, r1, r2, r3⟩ := hR' y hy
    have hy' := mem_filter.1 hy
    obtain ⟨p1, p2⟩ := P (R y) r0 (by have := (hb y hy'.1).2; omega)
    have hp : (0 : ℝ) < ht i σ j y := by exact_mod_cast (hb y hy'.1).1
    have hK : (ht i σ j y : ℝ) ≤ s ^ 2 := by rw [ss]; exact_mod_cast hy'.2.le
    have shift : ∀ z : Z4, D * √(ht i σ j (z + y) : ℝ) = D * √((ht i σ j y : ℝ) + (σ * z i : ℤ)) := fun z => by rw [ht_add]; push_cast; rfl
    simp only [shift]
    set h : ℝ := ((ht i σ j y : ℤ) : ℝ) with hh
    set r := R y
    have rh : (r : ℝ) ≤ h := by rw [hh]; exact_mod_cast r3
    have hr : h ≤ 4 * r := by rw [hh]; exact_mod_cast r2
    have S := sqrt_exit (l := l) (mu := mu) (J := J) hl (i := i) hσ (r := r) hp rh
    have e : ∑ z ∈ zb r, E l mu J r z * (D * √(h + (σ * z i : ℤ))) = D * ∑ z ∈ zb r, E l mu J r z * √(h + (σ * z i : ℤ)) := by
      rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    rw [e]
    have mg : 1 / 512 ≤ mo l mu J r / (32 * h ^ 2) := by
      have m1 := mo_ge (l := l) (mu := mu) (J := J) hl r
      have : (r : ℝ) ^ 2 * 1 ≤ (r : ℝ) ^ 2 * ph l mu J r := by gcongr
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    set q := √h with hq
    have q0 : 0 < q := Real.sqrt_pos.2 hp
    have qq : q ^ 2 = h := Real.sq_sqrt hp.le
    have qs : q ≤ s := by refine abs_le_of_sq_le_sq' (by rw [qq]; exact hK) s0.le |>.2
    have a1 : D * ∑ z ∈ zb r, E l mu J r z * √(h + (σ * z i : ℤ)) ≤ D * (q * (1 - 1 / 1024)) :=
      mul_le_mul_of_nonneg_left (S.trans (mul_le_mul_of_nonneg_left (by linarith) q0.le)) D0.le
    have a2 : (r : ℝ) ^ 2 ≤ q * s ^ 3 := by
      calc (r : ℝ) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) rh 2
        _ = q * q ^ 3 := by rw [← qq]; ring
        _ ≤ _ := by gcongr
    have a3 : 2 * (C * (q * s ^ 3)) ≤ D * q / 1024 := by
      have : 0 ≤ M / s * q := by positivity
      rw [hD]; linarith
    have a4 : 0 < C * (q * s ^ 3) := by positivity
    have a5 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ C)
    linarith

/-- **The sum over a layer of a cube.** -/
theorem layer {C : ℝ} (I : IR l mu J C) (J0 : 0 < J) {j ρ : ℕ} (hj : 0 < j) (ρ0 : 0 < ρ) (P : ∀ r : ℕ, 0 < r → 2 * r ≤ j + 1 → 1 ≤ ph l mu J r ∧ ph l mu J r ≤ 1 + 1 / 1024) (x : Z4) :
    Ly l mu J j ρ x ≤ 2 ^ 29 * C * (ρ : ℝ) ^ 2 := by
  have C1 := I.one
  have ρ0' : (0 : ℝ) < ρ := by exact_mod_cast ρ0
  have nn : ∀ x, 0 ≤ Ly l mu J j ρ x := fun x => sum_nonneg fun v _ => mul_nonneg (gg_nn hl _ _ _) (by split_ifs <;> norm_num)
  obtain ⟨x0, hx0, mx⟩ := exists_max_image (bl j) (Ly l mu J j ρ) ⟨0, mem_bl.2 (by rw [nrm_zero]; exact hj)⟩
  set M := Ly l mu J j ρ x0 with hM
  have M0 : 0 ≤ M := nn _
  have all : ∀ x, Ly l mu J j ρ x ≤ M := fun x => by
    by_cases h : x ∈ bl j
    · exact mx x h
    · rw [Ly_out h]; exact M0
  set M' := M / 16 + 2 ^ 25 * C * (ρ : ℝ) ^ 2 with hM'
  have M'0 : 0 < M' := by positivity
  have nf : ∀ x, x ∈ bl j → j - nrm x < 2 * ρ → Ly l mu J j ρ x ≤ M' := fun x hx h => near_face hl I J0 ρ0 P M0 all hx h
  have fin : M ≤ 8 * M' := by
    by_cases h : j - nrm x0 < 2 * ρ
    · exact (nf x0 hx0 h).trans (by linarith)
    have xj := mem_bl.1 hx0
    set k := j + 1 - 2 * ρ with hk
    have k0 : 0 < k := by omega
    have x0k : x0 ∈ bl k := mem_bl.2 (by omega)
    have key := maxp (l := l) (mu := mu) (J := J) hl (V := bl k) (u := Ly l mu J j ρ) (w := fun y => M' * qs k y) (a := fun _ => 0) (R := rad k)
      (fun y hy => mul_pos M'0 (by linarith [(qs_bd k0 y).2 hy])) (fun _ _ => le_rfl) (fun y hy z hz m => ?_) (fun y hy => ?_) (fun y hy => ?_) x0 x0k
    · exact key.trans (by rw [mul_comm (8 : ℝ)]; exact mul_le_mul_of_nonneg_left (qs_bd k0 x0).1 M'0.le)
    · have e : qs k (z + y) = 1 := by unfold qs; exact ite_eq_right m
      rw [e, mul_one]
      refine ⟨M'0.le, ?_⟩
      by_cases h : z + y ∈ bl j
      · exact nf _ h (by have := mt mem_bl.2 m; omega)
      · rw [Ly_out h]; exact M'0.le
    · obtain ⟨r0, -, sub⟩ := rad_sub hy
      have yj : y ∈ bl j := mem_bl.2 (by have := mem_bl.1 hy; omega)
      refine (sum_step hl J0 yj r0 fun v _ => by split_ifs <;> norm_num).trans (add_le_add_left (le_of_eq (sum_eq_zero fun v _ => ?_)) _)
      by_cases hv : v ∈ cu y (rad k y)
      · have := mem_bl.1 (sub hv)
        rw [ite_eq_right (by omega), mul_zero]
      · rw [gg_out (Or.inr hv), zero_mul]
    · obtain ⟨r0, r1, -⟩ := rad_sub hy
      obtain ⟨p1, p2⟩ := P _ r0 (by omega)
      have q := qs_super (mu := mu) (J := J) hl k0 hy ⟨p1, by linarith⟩
      have e : ∑ z ∈ zb (rad k y), E l mu J (rad k y) z * (M' * qs k (z + y)) = M' * ∑ z ∈ zb (rad k y), E l mu J (rad k y) z * qs k (z + y) := by
        rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
      rw [e, zero_add]
      exact mul_lt_mul_of_pos_left (by linarith) M'0
  have := all x
  rw [hM'] at fin
  linarith

/-- **The sum of the inverse square of the distance to the outside.** -/
theorem dist_sum {C : ℝ} (I : IR l mu J C) (J0 : 0 < J) {j : ℕ} (hj : 0 < j) (P : ∀ r : ℕ, 0 < r → 2 * r ≤ j + 1 → 1 ≤ ph l mu J r ∧ ph l mu J r ≤ 1 + 1 / 1024) (x : Z4) :
    ∑ v ∈ bl j, gg l mu J (bl j) x v * (((j - nrm v : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 ^ 30 * C * (1 + Real.log (1 + j)) := by
  have C1 := I.one
  have pt : ∀ v ∈ bl j, (((j - nrm v : ℕ) : ℝ) ^ 2)⁻¹ ≤ ∑ k ∈ range (Nat.log 2 j + 1), (((2 ^ k : ℕ) : ℝ) ^ 2)⁻¹ * if j - nrm v < 2 * 2 ^ k then 1 else 0 := fun v hv => by
    have hv' := mem_bl.1 hv
    set d := j - nrm v with hd
    have d0 : d ≠ 0 := by omega
    have a := Nat.pow_log_le_self 2 d0
    have b := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
    have c : Nat.log 2 d ≤ Nat.log 2 j := Nat.log_mono_right (by omega)
    refine le_trans ?_ (single_le_sum (f := fun k => (((2 ^ k : ℕ) : ℝ) ^ 2)⁻¹ * if d < 2 * 2 ^ k then (1 : ℝ) else 0) (fun k _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le c)))
    rw [ite_eq_left (by rw [Nat.succ_eq_add_one, pow_succ] at b; omega), mul_one]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast a) 2)
  calc _ ≤ ∑ v ∈ bl j, gg l mu J (bl j) x v * ∑ k ∈ range (Nat.log 2 j + 1), (((2 ^ k : ℕ) : ℝ) ^ 2)⁻¹ * if j - nrm v < 2 * 2 ^ k then 1 else 0 :=
        sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (pt v hv) (gg_nn hl _ _ _)
    _ = ∑ k ∈ range (Nat.log 2 j + 1), (((2 ^ k : ℕ) : ℝ) ^ 2)⁻¹ * Ly l mu J j (2 ^ k) x := by
        simp only [mul_sum, Ly]; rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun v _ => by ring
    _ ≤ ∑ k ∈ range (Nat.log 2 j + 1), 2 ^ 29 * C := sum_le_sum fun k _ => by
        have p : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left (layer hl I J0 hj (by positivity : 0 < 2 ^ k) P x) (inv_nonneg.2 (sq_nonneg ((2 ^ k : ℕ) : ℝ)))
        refine this.trans (le_of_eq ?_)
        field_simp
    _ = 2 ^ 29 * C * (Nat.log 2 j + 1) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ 2 ^ 29 * C * (2 * (1 + Real.log (1 + j))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have j0 : (0 : ℝ) < j := by exact_mod_cast hj
        have h1 : ((2 : ℝ) ^ Nat.log 2 j) ≤ j := by exact_mod_cast Nat.pow_log_le_self 2 hj.ne'
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2
        have h3 : Real.log j ≤ Real.log (1 + j) := Real.log_le_log j0 (by linarith)
        have h4 := Real.log_two_gt_d9
        have h5 : (0 : ℝ) ≤ Nat.log 2 j := Nat.cast_nonneg _
        nlinarith
    _ = _ := by ring

/-- The sum of `d` against the two-point function of the cube, with one logarithm. -/
lemma dB_sum1 {C : ℝ} (I : IR l mu J C) (J0 : 0 < J) {j : ℕ} (hj : 0 < j) (P : ∀ r : ℕ, 0 < r → 2 * r ≤ j + 1 → 1 ≤ ph l mu J r ∧ ph l mu J r ≤ 1 + 1 / 1024) (x : Z4) :
    ∑ v ∈ bl j, gg l mu J (bl j) x v * dB l mu J (bl j) (zb j) v ≤ 2 ^ 33 * C ^ 2 * (1 + Real.log (1 + j)) := by
  have C1 := I.one
  have m := mB_le (mu := mu) hl J0 hj fun r h0 h1 => ⟨(P r h0 h1).1, by linarith [(P r h0 h1).2]⟩
  calc _ ≤ ∑ v ∈ bl j, 8 * C * (gg l mu J (bl j) x v * (((j - nrm v : ℕ) : ℝ) ^ 2)⁻¹) := sum_le_sum fun v hv =>
        (mul_le_mul_of_nonneg_left (dB_le hl I hv (m v hv)) (gg_nn hl (bl j) x v)).trans (le_of_eq (by ring))
    _ = 8 * C * ∑ v ∈ bl j, gg l mu J (bl j) x v * (((j - nrm v : ℕ) : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
    _ ≤ 8 * C * (2 ^ 30 * C * (1 + Real.log (1 + j))) := mul_le_mul_of_nonneg_left (dist_sum hl I J0 hj P x) (by positivity)
    _ = _ := by ring

/-- **The mass of the exit kernel, with one logarithm.** -/
theorem ph_bound1 {C : ℝ} (I : IR l mu J C) (hJ : J = Jc (nphi l mu)) {L : ℕ} (small : 2 ^ 49 * C ^ 4 * (l / (J : ℝ) ^ 2) * (1 + Real.log (1 + L)) ≤ 1) :
    ∀ j : ℕ, 0 < j → j ≤ L → 1 ≤ ph l mu J j ∧ ph l mu J j ≤ 1 + 2 ^ 39 * C ^ 4 * (l / (J : ℝ) ^ 2) * (1 + Real.log (1 + j)) ∧ ph l mu J j ≤ 1 + 1 / 1024 := by
  have C1 := I.one
  have J0 : 0 < J := by rw [hJ]; exact Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have e0 : 0 ≤ l / (J : ℝ) ^ 2 := by positivity
  have L0 : ∀ n : ℕ, 0 ≤ Real.log (1 + n) := fun n => Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have a0 : 0 ≤ 2 ^ 39 * C ^ 4 * (l / (J : ℝ) ^ 2) := by positivity
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro j0 jL
    have one : ∀ r, 0 < r → 1 ≤ ph l mu J r := fun r hr => by rw [hJ]; exact one_le_ph hl hr
    have main : ph l mu J j ≤ 1 + 2 ^ 39 * C ^ 4 * (l / (J : ℝ) ^ 2) * (1 + Real.log (1 + j)) := by
      by_cases h1 : j = 1
      · subst h1
        refine (ph_one hl I hJ).trans ?_
        have := le_mul_of_one_le_right a0 (by have := L0 1; linarith : 1 ≤ 1 + Real.log (1 + (1 : ℕ)))
        have : 0 ≤ C ^ 4 * (l / (J : ℝ) ^ 2) := by positivity
        linarith
      have P : ∀ r : ℕ, 0 < r → 2 * r ≤ j + 1 → 1 ≤ ph l mu J r ∧ ph l mu J r ≤ 1 + 1 / 1024 := fun r h0 h1 => ⟨one r h0, (ih r (by omega) h0 (by omega)).2.2⟩
      have z0 : (0 : Z4) ∈ bl j := mem_bl.2 (by rw [nrm_zero]; omega)
      have h := mass_le (mu := mu) hl z0 (filter_subset _ _ : bl j ⊆ zb j) (nbr_zb hl) hJ
      change ph l mu J j ≤ _ at h
      have m := mB_le (mu := mu) hl J0 j0 fun r h0 h1 => ⟨(P r h0 h1).1, by linarith [(P r h0 h1).2]⟩
      have D := dB_sum1 hl I J0 j0 P 0
      have tot : ∑ v ∈ bl j, gg l mu J (bl j) 0 v * dB l mu J (bl j) (zb j) v * (4 * mB l mu J (bl j) (zb j) v + 8) ≤ 40 * (2 ^ 33 * C ^ 2 * (1 + Real.log (1 + j))) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left D (by norm_num))
        rw [mul_sum]
        refine sum_le_sum fun v hv => ?_
        rw [mul_comm (40 : ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith [m v hv]) (mul_nonneg (gg_nn hl _ _ _) (dB_nn hl _ _ _))
      have k := mul_le_mul_of_nonneg_left tot e0
      have le2 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ C1 (by norm_num)
      have L1 := L0 j
      have k2 : C ^ 2 * ((l / (J : ℝ) ^ 2) * (1 + Real.log (1 + j))) ≤ C ^ 4 * ((l / (J : ℝ) ^ 2) * (1 + Real.log (1 + j))) := mul_le_mul_of_nonneg_right le2 (by positivity)
      have k3 : 0 ≤ C ^ 4 * ((l / (J : ℝ) ^ 2) * (1 + Real.log (1 + j))) := by positivity
      linarith
    refine ⟨one j j0, main, main.trans ?_⟩
    have : Real.log (1 + j) ≤ Real.log (1 + L) := Real.log_le_log (by positivity) (by linarith [show (j : ℝ) ≤ L by exact_mod_cast jL])
    have := mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log (1 + j) ≤ 1 + Real.log (1 + L)) a0
    linarith

end

end DSTriviality.Exit
