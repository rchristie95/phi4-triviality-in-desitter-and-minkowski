module

public import DSTriviality.LayerSum
public import DSTriviality.CmpStep
public import DSTriviality.FlatResp

/-!
# The sum over a cube at two scales

`fac1`: the facts about the cubes when `(l/J²) (1 + log(1 + L))` is small, with one logarithm.  `nx_up`, `nn_low`: the sum of the two-point function over a cube, divided by the square of its size,
changes at most by a universal factor between two scales whose ratio is bounded, if the coupling is small enough for this ratio.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Exit

open Current Flat
open GS (nphi nphi_law)

variable {l mu : ℝ} {J : ℝ≥0}

/-- What is used of a cube of size `r`: the mass of the exit kernel and the defect of the lower Simon-Lieb inequality. -/
structure Fc (l mu : ℝ) (J : ℝ≥0) (θ : ℝ) (r : ℕ) : Prop where
  one : 1 ≤ ph l mu J r
  up : ph l mu J r ≤ 1 + θ
  up' : ph l mu J r ≤ 1 + 1 / 64
  m : ∀ v ∈ bl r, mB l mu J (bl r) (zb r) v ≤ 8
  d : l / (J : ℝ) ^ 2 * (∑ v ∈ bl r, gg l mu J (bl r) 0 v * dB l mu J (bl r) (zb r) v) * 352 ≤ θ

section
variable (hl : 0 < l)
include hl

/-- **The facts about the cubes, with one logarithm.** -/
lemma fac1 {C : ℝ} (I : IR l mu J C) (hJ : J = Jc (nphi l mu)) {L : ℕ} {θ : ℝ} (hθ : 2 ^ 49 * C ^ 4 * (l / (J : ℝ) ^ 2 * (1 + Real.log (1 + L))) ≤ θ) (θ1 : θ ≤ 1) {r : ℕ} (r0 : 0 < r) (rL : r ≤ L) :
    Fc l mu J θ r := by
  have C1 := I.one
  have J0 : 0 < J := by rw [hJ]; exact Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have e0 : 0 ≤ l / (J : ℝ) ^ 2 := by positivity
  have L0 : ∀ n : ℕ, 0 ≤ Real.log (1 + n) := fun n => Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have P := ph_bound1 hl I hJ (L := L) (by linarith)
  have lr : 1 + Real.log (1 + r) ≤ 1 + Real.log (1 + L) := by
    have : Real.log (1 + r) ≤ Real.log (1 + L) := Real.log_le_log (by positivity) (by linarith [show (r : ℝ) ≤ L by exact_mod_cast rL])
    linarith
  set X := 1 + Real.log (1 + (L : ℝ)) with hX
  have X1 : 1 ≤ X := by have := L0 L; linarith
  have k0 : 0 ≤ C ^ 4 * (l / (J : ℝ) ^ 2 * X) := by positivity
  obtain ⟨p1, p2, p3⟩ := P r r0 rL
  have P' : ∀ r' : ℕ, 0 < r' → 2 * r' ≤ r + 1 → 1 ≤ ph l mu J r' ∧ ph l mu J r' ≤ 1 + 1 / 1024 := fun r' h0 h1 => by
    have := P r' h0 (by omega); exact ⟨this.1, this.2.2⟩
  refine ⟨p1, p2.trans ?_, by linarith, mB_le hl J0 r0 fun r' h0 h1 => ⟨(P' r' h0 h1).1, by linarith [(P' r' h0 h1).2]⟩, ?_⟩
  · have := mul_le_mul_of_nonneg_left lr (by positivity : 0 ≤ 2 ^ 39 * C ^ 4 * (l / (J : ℝ) ^ 2))
    linarith
  · have D := (dB_sum1 hl I J0 r0 P' 0).trans (mul_le_mul_of_nonneg_left lr (by positivity))
    have c24 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ C1 (by norm_num)
    calc _ ≤ l / (J : ℝ) ^ 2 * (2 ^ 33 * C ^ 2 * X) * 352 := by gcongr
      _ = 2 ^ 33 * 352 * (C ^ 2 * (l / (J : ℝ) ^ 2 * X)) := by ring
      _ ≤ 2 ^ 33 * 352 * (C ^ 4 * (l / (J : ℝ) ^ 2 * X)) := by gcongr
      _ ≤ _ := by linarith

lemma mo_up {θ : ℝ} {r : ℕ} (F : Fc l mu J θ r) : mo l mu J r ≤ 8 * (r : ℝ) ^ 2 := by
  have : mo l mu J r ≤ 4 * (r : ℝ) ^ 2 * ph l mu J r := by
    unfold mo ph; rw [mul_sum]
    refine sum_le_sum fun z hz => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((sq_nrm z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast mem_zb.1 hz) 2) (by norm_num))) (E_nn hl r z)
  have := F.up'
  nlinarith [sq_nonneg (r : ℝ)]

lemma mo_low {θ : ℝ} {r : ℕ} (F : Fc l mu J θ r) : (r : ℝ) ^ 2 ≤ mo l mu J r :=
  (le_mul_of_one_le_right (sq_nonneg _) F.one).trans (mo_ge hl r)

lemma NN_mono {r j : ℕ} (h : r ≤ j) : NN l mu J r ≤ NN l mu J j := by
  have sub : bl r ⊆ bl j := fun v hv => mem_bl.2 ((mem_bl.1 hv).trans_le h)
  exact (sum_le_sum fun v _ => gg_mono hl sub 0 v).trans (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => gg_nn hl _ _ _)

lemma NN_pos (hJ : J = Jc (nphi l mu)) {r : ℕ} (r0 : 0 < r) : 0 < NN l mu J r := by
  have h1 : 1 ≤ ph l mu J 1 := by rw [hJ]; exact one_le_ph hl one_pos
  have h2 := mo_ge (l := l) (mu := mu) (J := J) hl 1
  have h3 := ratio_one (mu := mu) (J := J) hl
  have h4 := NN_mono (mu := mu) (J := J) hl (show 1 ≤ r from r0)
  push_cast at h2
  linarith

/-- The first step of the walk in a cube. -/
lemma nx_step (J0 : 0 < J) {B : Finset Z4} {x : Z4} (hx : x ∈ B) {r : ℕ} (r0 : 0 < r) : Nx l mu J B x ≤ NN l mu J r + ∑ z ∈ zb r, E l mu J r z * Nx l mu J B (z + x) := by
  have up := sum_step (mu := mu) hl J0 (V := B) hx r0 (F := fun _ => 1) fun _ _ => zero_le_one
  simp only [mul_one] at up
  refine up.trans (add_le_add_left ?_ _)
  calc _ ≤ ∑ v ∈ cu x r, gg l mu J (cu x r) x v := by
        rw [← sum_filter_add_sum_filter_not B (· ∈ cu x r)]
        rw [sum_eq_zero (s := B.filter fun v => ¬v ∈ cu x r) fun v hv => gg_out (Or.inr (mem_filter.1 hv).2), add_zero]
        exact sum_le_sum_of_subset_of_nonneg (fun v hv => (mem_filter.1 hv).2) fun _ _ _ => gg_nn hl _ _ _
    _ = _ := by
        unfold NN
        conv_lhs => rw [show cu x r = (bl r).map (Equiv.addRight x).toEmbedding from rfl, sum_map]
        exact sum_congr rfl fun w _ => gg_cu hl x r w

/-- **From a small cube to a large one, from above.** -/
lemma nx_up (hJ : J = Jc (nphi l mu)) {θ : ℝ} {r j : ℕ} (r0 : 0 < r) (rj : r ≤ j) (F : Fc l mu J θ r) (hθ : θ * (2 ^ 9 * (j : ℝ) ^ 2) ≤ (r : ℝ) ^ 2) (x : Z4) :
    Nx l mu J (bl j) x * (r : ℝ) ^ 2 ≤ 128 * (j : ℝ) ^ 2 * NN l mu J r := by
  have J0 : 0 < J := by rw [hJ]; exact Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have N0 := NN_pos (mu := mu) hl hJ r0
  set N := NN l mu J r
  have r0' : (0 : ℝ) < r := by exact_mod_cast r0
  have rj' : (r : ℝ) ≤ j := by exact_mod_cast rj
  by_cases hx : x ∈ bl j
  swap
  · rw [Nx_out hl hx, zero_mul]; positivity
  set β := 4 * N / (r : ℝ) ^ 2 with hβ
  have β0 : 0 < β := by positivity
  have βr : β * (r : ℝ) ^ 2 = 4 * N := by rw [hβ]; field_simp
  have s4 : ∀ (y : Z4) (n : ℕ), nrm y ≤ n → ∑ i, (y i : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := fun y n h =>
    (sq_nrm y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) 2) (by norm_num))
  have key := maxp (l := l) (mu := mu) (J := J) hl (V := bl j) (u := Nx l mu J (bl j)) (w := fun y => β * (32 * (j : ℝ) ^ 2 - ∑ i, (y i : ℝ) ^ 2)) (a := fun _ => N) (R := fun _ => r)
    (fun y hy => by have := s4 y j (mem_bl.1 hy).le; have : 0 < (j : ℝ) ^ 2 := pow_pos (r0'.trans_le rj') 2
                    exact mul_pos β0 (by linarith)) (fun _ _ => N0.le) (fun y hy z hz m => ?_) (fun y hy => nx_step hl J0 hy r0) (fun y hy => ?_) x hx
  · have : 0 ≤ ∑ i, (x i : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    calc _ ≤ β * (32 * (j : ℝ) ^ 2) * (r : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (key.trans ?_) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (by linarith) β0.le
      _ = β * (r : ℝ) ^ 2 * (32 * (j : ℝ) ^ 2) := by ring
      _ = _ := by rw [βr]; ring
  · have h1 : nrm (z + y) ≤ 2 * j := by
      have h1 := le_nrm_sub (z + y) y; rw [add_sub_cancel_right] at h1
      have := mem_bl.1 hy; omega
    have h2 := s4 _ _ h1
    push_cast at h2
    have : 0 ≤ β * (32 * (j : ℝ) ^ 2 - ∑ i, ((z + y) i : ℝ) ^ 2) := mul_nonneg β0.le (by nlinarith [sq_nonneg (j : ℝ)])
    exact ⟨this, by rw [Nx_out hl m]; exact this⟩
  · have q := quad (l := l) (mu := mu) (J := J) hl y r
    have e : ∑ z ∈ zb r, E l mu J r z * (β * (32 * (j : ℝ) ^ 2 - ∑ i, ((z + y) i : ℝ) ^ 2)) = β * (ph l mu J r * (32 * (j : ℝ) ^ 2) - ∑ z ∈ zb r, E l mu J r z * ∑ i, ((z + y) i : ℝ) ^ 2) := by
      unfold ph; rw [sum_mul, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [e, q]
    set s := ∑ i, (y i : ℝ) ^ 2
    have s0 : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
    have m := mo_low hl F
    have p1 := F.one
    have a1 : (ph l mu J r - 1) * (32 * (j : ℝ) ^ 2) ≤ (r : ℝ) ^ 2 / 16 := by
      have := mul_le_mul_of_nonneg_right (by linarith [F.up] : ph l mu J r - 1 ≤ θ) (by positivity : 0 ≤ 32 * (j : ℝ) ^ 2)
      linarith
    have a2 : 0 ≤ (ph l mu J r - 1) * s := mul_nonneg (by linarith) s0
    have a3 : ph l mu J r * (32 * (j : ℝ) ^ 2) - (mo l mu J r + ph l mu J r * s) ≤ 32 * (j : ℝ) ^ 2 - s - (r : ℝ) ^ 2 / 2 := by nlinarith [sq_nonneg (r : ℝ)]
    have := mul_le_mul_of_nonneg_left a3 β0.le
    linarith

/-- **From a small cube to a large one, from below.** -/
lemma nn_low (hJ : J = Jc (nphi l mu)) {θ : ℝ} {r j : ℕ} (r0 : 0 < r) (rj : r ≤ j) (F : Fc l mu J θ r) (hθ : θ * (2 ^ 9 * (j : ℝ) ^ 2) ≤ (r : ℝ) ^ 2) :
    NN l mu J r * (j : ℝ) ^ 2 ≤ 64 * (r : ℝ) ^ 2 * NN l mu J j := by
  have J0 : 0 < J := by rw [hJ]; exact Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have N0 := NN_pos (mu := mu) hl hJ r0
  have r0' : (0 : ℝ) < r := by exact_mod_cast r0
  have rj' : (r : ℝ) ≤ j := by exact_mod_cast rj
  have j0 : (0 : ℝ) < j := r0'.trans_le rj'
  have N1 := NN_mono (mu := mu) (J := J) hl rj
  rcases lt_or_ge j (2 * r) with h | h
  · have h' : (j : ℝ) ≤ 2 * r := by exact_mod_cast h.le
    have := pow_le_pow_left₀ j0.le h' 2
    have p := N0.le.trans N1
    calc _ ≤ NN l mu J j * (2 * r) ^ 2 := mul_le_mul N1 this (by positivity) p
      _ ≤ _ := by have : 0 ≤ (r : ℝ) ^ 2 * NN l mu J j := by positivity
                  linarith
  have S := nx_up hl hJ r0 rj F hθ
  set N := NN l mu J r with hN
  have h' : 2 * (r : ℝ) ≤ j := by exact_mod_cast h
  set β := N / (16 * (r : ℝ) ^ 2) with hβ
  have β0 : 0 < β := by positivity
  have βr : β * (r : ℝ) ^ 2 = N / 16 := by rw [hβ]; field_simp
  set q := ((j : ℝ) - r) ^ 2 with hq
  set v : Z4 → ℝ := fun y => β * (q - ∑ i, (y i : ℝ) ^ 2) with hv
  have s0 : ∀ y : Z4, 0 ≤ ∑ i, (y i : ℝ) ^ 2 := fun y => sum_nonneg fun _ _ => sq_nonneg _
  have qj : q ≤ (j : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have qj' : (j : ℝ) ^ 2 / 4 ≤ q := by
    have := pow_le_pow_left₀ (by positivity) (by linarith : (j : ℝ) / 2 ≤ j - r) 2
    calc _ = ((j : ℝ) / 2) ^ 2 := by ring
      _ ≤ _ := this
  have NM : ∀ y, Nx l mu J (bl j) y ≤ 128 * (j : ℝ) ^ 2 * N / (r : ℝ) ^ 2 := fun y => by rw [le_div_iff₀ (by positivity)]; exact S y
  obtain ⟨x, hx, mx⟩ := exists_max_image (zb j) (fun y => v y - Nx l mu J (bl j) y) ⟨0, mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)⟩
  have top : v x - Nx l mu J (bl j) x ≤ 0 := by
    by_contra hn
    rw [not_le] at hn
    have nx := Nx_nn (mu := mu) (J := J) hl (bl j) x
    have vx : 0 < v x := by linarith
    have sx : ∑ i, (x i : ℝ) ^ 2 < q := by
      by_contra k
      exact absurd vx (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos β0.le (by linarith)))
    have xr : nrm x + r < j := by
      obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ univ_nonempty fun i => (x i).natAbs
      change nrm x = _ at hi
      have h1 : (nrm x : ℝ) ^ 2 ≤ ∑ i, (x i : ℝ) ^ 2 := by
        have : ((nrm x : ℕ) : ℝ) = |(x i : ℝ)| := by rw [hi, Nat.cast_natAbs, Int.cast_abs]
        rw [this, sq_abs]
        exact single_le_sum (f := fun i => (x i : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      have h2 : (nrm x : ℝ) < j - r := lt_of_pow_lt_pow_left₀ 2 (by linarith) (h1.trans_lt sx)
      have : ((nrm x + r : ℕ) : ℝ) < j := by push_cast; linarith
      exact_mod_cast this
    have sub : cu x r ⊆ bl j := fun y hy => mem_bl.2 (by
      have h1 := le_nrm_sub y x
      have := mem_cu.1 hy; omega)
    have nz : ∀ z ∈ zb r, z + x ∈ zb j := fun z hz => mem_zb.2 (by
      have h1 := le_nrm_sub (z + x) x; rw [add_sub_cancel_right] at h1
      have := mem_zb.1 hz; omega)
    have lo := low_gen (mu := mu) hl J0 r0 sub F.m le_rfl (h := fun _ => 1) (fun _ => zero_le_one) (U := 128 * (j : ℝ) ^ 2 * N / (r : ℝ) ^ 2) (by positivity) fun y _ _ => by
      have := NM y; unfold Nx at this; unfold Ug; simpa only [mul_one] using this
    have eU : ∀ y, Ug l mu J (bl j) (fun _ => 1) y = Nx l mu J (bl j) y := fun y => by unfold Ug Nx; simp only [mul_one]
    simp only [eU, mul_one] at lo
    have a1 : ∑ v ∈ cu x r, gg l mu J (cu x r) x v = N := by
      rw [hN]; unfold NN
      conv_lhs => rw [show cu x r = (bl r).map (Equiv.addRight x).toEmbedding from rfl, sum_map]
      exact sum_congr rfl fun w _ => gg_cu hl x r w
    rw [a1] at lo
    have err : l / (J : ℝ) ^ 2 * ((∑ v ∈ bl r, gg l mu J (bl r) 0 v * dB l mu J (bl r) (zb r) v) * (44 * (128 * (j : ℝ) ^ 2 * N / (r : ℝ) ^ 2))) ≤ N / 32 := by
      calc _ = (l / (J : ℝ) ^ 2 * (∑ v ∈ bl r, gg l mu J (bl r) 0 v * dB l mu J (bl r) (zb r) v) * 352) * (16 * (j : ℝ) ^ 2 * N / (r : ℝ) ^ 2) := by ring
        _ ≤ θ * (16 * (j : ℝ) ^ 2 * N / (r : ℝ) ^ 2) := mul_le_mul_of_nonneg_right F.d (by positivity)
        _ = θ * (2 ^ 9 * (j : ℝ) ^ 2) * (N / (32 * (r : ℝ) ^ 2)) := by ring
        _ ≤ (r : ℝ) ^ 2 * (N / (32 * (r : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hθ (by positivity)
        _ = _ := by field_simp
    have ev : ∑ z ∈ zb r, E l mu J r z * v (z + x) = ph l mu J r * v x - β * mo l mu J r := by
      have qd := quad (l := l) (mu := mu) (J := J) hl x r
      have e : ∑ z ∈ zb r, E l mu J r z * v (z + x) = β * (ph l mu J r * q - ∑ z ∈ zb r, E l mu J r z * ∑ i, ((z + x) i : ℝ) ^ 2) := by
        unfold ph; rw [sum_mul, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun _ _ => by simp only [hv]; ring
      rw [e, qd]; simp only [hv]; ring
    have av : ∑ z ∈ zb r, E l mu J r z * v (z + x) - ∑ z ∈ zb r, E l mu J r z * Nx l mu J (bl j) (z + x) ≤ ph l mu J r * (v x - Nx l mu J (bl j) x) := by
      unfold ph
      rw [← sum_sub_distrib, sum_mul]
      refine sum_le_sum fun z hz => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (mx _ (nz z hz)) (E_nn hl r z)
    have m8 : β * mo l mu J r ≤ N / 2 := by
      have := mul_le_mul_of_nonneg_left (mo_up hl F) β0.le
      linarith
    have p1 := F.one
    have g : (ph l mu J r - 1) * v x ≤ N / 16 := by
      have h1 : v x ≤ β * (j : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by linarith [s0 x]) β0.le
      have θ0 : 0 ≤ θ := by linarith [F.up]
      calc _ ≤ θ * (β * (j : ℝ) ^ 2) := mul_le_mul (by linarith [F.up]) h1 vx.le θ0
        _ = β * (θ * (2 ^ 9 * (j : ℝ) ^ 2)) / 2 ^ 9 := by ring
        _ ≤ β * (r : ℝ) ^ 2 / 2 ^ 9 := by gcongr
        _ ≤ _ := by rw [βr]; linarith
    have g2 : 0 ≤ (ph l mu J r - 1) * Nx l mu J (bl j) x := mul_nonneg (by linarith) nx
    linarith
  have h0 := (mx 0 (mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _))).trans top
  have v0 : v 0 = β * q := by simp [hv]
  have n0 : Nx l mu J (bl j) 0 = NN l mu J j := rfl
  rw [v0, n0] at h0
  have h1 : β * ((j : ℝ) ^ 2 / 4) ≤ NN l mu J j := (mul_le_mul_of_nonneg_left qj' β0.le).trans (by linarith)
  calc _ = 64 * (r : ℝ) ^ 2 * (β * ((j : ℝ) ^ 2 / 4)) := by rw [hβ]; field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

end

end DSTriviality.Exit
