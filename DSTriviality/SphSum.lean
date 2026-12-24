module

public import DSTriviality.FlatPt
public import DSTriviality.SphereSums

/-!
# Sums of the propagator on the sphere

The conformal two-point function `Gs` on the stereographic lattice, with the weights `ms = a⁴ W⁴`.  From the infrared bound alone: the sums of the power `3/2`
are bounded (`pow_sum`), and the sums of squares grow at most like a logarithm (`bub_sum`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm nrm_sub_comm le_nrm_sub nrm_sub_le nrm_pos nrm_le)
open DSTriviality.S4 (W W_pos W_two W_cont W_den)
open DSTriviality.Current (mx sum_inv)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

local notation "E4" => Fin 4 → ℝ

/-- The volume of a site. -/
noncomputable def ms (a : ℝ) (x : Z4) : ℝ := a ^ 4 * W (pt a x) ^ 4

lemma ms_pos {a : ℝ} (a0 : 0 < a) (x : Z4) : 0 < ms a x := mul_pos (pow_pos a0 4) (pow_pos (W_pos _) 4)

/-- The propagator on the sphere. -/
noncomputable def Gs (l mu : ℝ) (J : ℝ≥0) (a : ℝ) (V : Finset Z4) (x z : Z4) : ℝ := gg l mu J V x z / (a ^ 2 * (W (pt a x) * W (pt a z)))

/-! ### Shells -/

lemma mx1 (v : Z4) : (1 : ℝ) ≤ mx v := by unfold mx; exact_mod_cast le_max_left 1 _
lemma mx_nrm (v : Z4) : (nrm v : ℝ) ≤ mx v := by unfold mx; exact_mod_cast le_max_right 1 _
lemma mx_out {v : Z4} {n : ℕ} (h : v ∉ zb n) : (n : ℝ) ≤ mx v := by
  rw [mem_zb, not_le] at h; exact (by exact_mod_cast h.le : (n : ℝ) ≤ nrm v).trans (mx_nrm v)

lemma sum3' (k : ℕ) : ∑ v ∈ zb (2 ^ k), (1 : ℝ) / (mx v : ℝ) ^ 3 ≤ (5000 : ℝ) * (2 : ℝ) ^ k := by
  have b : ∀ v, (1 : ℝ) / (mx v : ℝ) ^ 3 ≤ (1 : ℝ) / (mx v : ℝ) ^ 2 := fun v => one_div_le_one_div_of_le (by have := mx1 v; positivity) (pow_le_pow_right₀ (mx1 v) (by norm_num))
  induction k with
  | zero =>
    have := sum_inv 1 le_rfl
    refine (Finset.sum_le_sum fun v _ => b v).trans ?_
    rw [pow_zero]; push_cast at this; linarith
  | succ k ih =>
    have sub : zb (2 ^ k) ⊆ zb (2 ^ (k + 1)) := fun v hv => mem_zb.2 ((mem_zb.1 hv).trans (Nat.pow_le_pow_right two_pos k.le_succ))
    rw [← Finset.sum_sdiff sub]
    have p : (0 : ℝ) < 2 ^ k := by positivity
    have out : ∑ v ∈ zb (2 ^ (k + 1)) \ zb (2 ^ k), (1 : ℝ) / (mx v : ℝ) ^ 3 ≤ 2500 * 2 ^ k := by
      calc _ ≤ ∑ v ∈ zb (2 ^ (k + 1)) \ zb (2 ^ k), 1 / 2 ^ k * ((1 : ℝ) / (mx v : ℝ) ^ 2) := Finset.sum_le_sum fun v hv => by
            have n := mx_out (Finset.mem_sdiff.1 hv).2
            push_cast at n
            have := mx1 v
            rw [one_div_mul_one_div]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (mx v : ℝ)])
        _ ≤ 1 / 2 ^ k * ∑ v ∈ zb (2 ^ (k + 1)), (1 : ℝ) / (mx v : ℝ) ^ 2 := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ => by positivity) (by positivity)
        _ ≤ 1 / 2 ^ k * (625 * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sum_inv _ Nat.one_le_two_pow) (by positivity)
        _ = _ := by push_cast; rw [pow_succ]; field_simp; ring
    rw [pow_succ (2 : ℝ) k]; linarith

lemma sum4' (k : ℕ) : ∑ v ∈ zb (2 ^ k), (1 : ℝ) / (mx v : ℝ) ^ 4 ≤ (2500 : ℝ) * ((k : ℝ) + 1) := by
  have b : ∀ v, (1 : ℝ) / (mx v : ℝ) ^ 4 ≤ (1 : ℝ) / (mx v : ℝ) ^ 2 := fun v => one_div_le_one_div_of_le (by have := mx1 v; positivity) (pow_le_pow_right₀ (mx1 v) (by norm_num))
  induction k with
  | zero =>
    have := sum_inv 1 le_rfl
    refine (Finset.sum_le_sum fun v _ => b v).trans ?_
    rw [pow_zero]; push_cast at this ⊢; linarith
  | succ k ih =>
    have sub : zb (2 ^ k) ⊆ zb (2 ^ (k + 1)) := fun v hv => mem_zb.2 ((mem_zb.1 hv).trans (Nat.pow_le_pow_right two_pos k.le_succ))
    rw [← Finset.sum_sdiff sub]
    have p : (0 : ℝ) < 2 ^ k := by positivity
    have out : ∑ v ∈ zb (2 ^ (k + 1)) \ zb (2 ^ k), (1 : ℝ) / (mx v : ℝ) ^ 4 ≤ 2500 := by
      calc _ ≤ ∑ v ∈ zb (2 ^ (k + 1)) \ zb (2 ^ k), 1 / (2 ^ k) ^ 2 * ((1 : ℝ) / (mx v : ℝ) ^ 2) := Finset.sum_le_sum fun v hv => by
            have n := mx_out (Finset.mem_sdiff.1 hv).2
            push_cast at n
            have := mx1 v
            rw [one_div_mul_one_div]
            refine one_div_le_one_div_of_le (by positivity) ?_
            have := pow_le_pow_left₀ p.le n 2
            nlinarith [sq_nonneg (mx v : ℝ)]
        _ ≤ 1 / (2 ^ k) ^ 2 * ∑ v ∈ zb (2 ^ (k + 1)), (1 : ℝ) / (mx v : ℝ) ^ 2 := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ => by positivity) (by positivity)
        _ ≤ 1 / (2 ^ k) ^ 2 * (625 * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sum_inv _ Nat.one_le_two_pow) (by positivity)
        _ = _ := by push_cast; rw [pow_succ]; field_simp; ring
    push_cast; linarith

lemma dy {N : ℕ} (hN : 1 ≤ N) : ∃ k, N ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * N := by
  refine ⟨Nat.clog 2 N, Nat.le_pow_clog one_lt_two N, ?_⟩
  rcases hN.eq_or_lt with h | h
  · rw [← h]; simp
  have := Nat.pow_pred_clog_lt_self 2 h
  have c := Nat.clog_pos one_lt_two h
  have e : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N).pred := by rw [← pow_succ', ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos c]
  omega

lemma sum3 {N : ℕ} (hN : 1 ≤ N) : ∑ v ∈ zb N, (1 : ℝ) / (mx v : ℝ) ^ 3 ≤ (10000 : ℝ) * (N : ℝ) := by
  obtain ⟨k, h1, h2⟩ := dy hN
  have h2' : (2 : ℝ) ^ k ≤ 2 * N := by exact_mod_cast h2
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => mem_zb.2 ((mem_zb.1 hv).trans h1)) fun v _ _ => by positivity).trans ((sum3' k).trans ?_)
  linarith

lemma sum4 {N : ℕ} (hN : 1 ≤ N) : ∑ v ∈ zb N, (1 : ℝ) / (mx v : ℝ) ^ 4 ≤ 10000 * (1 + Real.log N) := by
  obtain ⟨k, h1, h2⟩ := dy hN
  have h2' : (2 : ℝ) ^ k ≤ 2 * N := by exact_mod_cast h2
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have l := Real.log_le_log (by positivity) h2'
  rw [Real.log_pow, Real.log_mul two_ne_zero N0.ne'] at l
  have a1 := Real.log_two_gt_d9
  have a2 := Real.log_two_lt_d9
  have l0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => mem_zb.2 ((mem_zb.1 hv).trans h1)) fun v _ _ => by positivity).trans ((sum4' k).trans ?_)
  nlinarith

/-- Sums over translates. -/
lemma sum_tr {V : Finset Z4} {N : ℕ} (x : Z4) {F : Z4 → ℝ} (F0 : ∀ v, 0 ≤ F v) (h : ∀ z ∈ V, nrm (x - z) ≤ N) : ∑ z ∈ V, F (x - z) ≤ ∑ v ∈ zb N, F v := by
  classical
  rw [← Finset.sum_image (f := F) (g := fun v => x - v) fun a _ b _ h => sub_right_injective h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => F0 _
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  exact mem_zb.2 (h v hv)

/-! ### Two conformal factors -/

lemma sq2_up (v : Z4) : sq2 v ≤ 4 * (nrm v : ℝ) ^ 2 := sq_nrm v

/-- Either the factors are comparable, or `x` is far out. -/
lemma dich {a : ℝ} (a0 : 0 < a) (x z : Z4) : W (pt a z) ≤ 16 * W (pt a x) ∨ (2 * nrm z < nrm x ∧ 1 ≤ a * nrm x) := by
  have X := sq2_nn x
  have Z := sq2_nn z
  have q : ∀ v : Z4, 0 ≤ a ^ 2 * sq2 v := fun v => mul_nonneg (sq_nonneg a) (sq2_nn v)
  by_cases h : 2 * nrm z < nrm x
  · rcases le_or_gt 1 (a * nrm x) with k | k
    · exact Or.inr ⟨h, k⟩
    left
    have : a ^ 2 * sq2 x ≤ 4 := by
      calc _ ≤ a ^ 2 * (4 * (nrm x : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sq2_up x) (sq_nonneg a)
        _ = 4 * (a * nrm x) ^ 2 := by ring
        _ ≤ 4 * 1 := by have := pow_le_one₀ (n := 2) (by positivity : 0 ≤ a * nrm x) k.le; linarith
        _ = _ := by ring
    have w : 2 / 5 ≤ W (pt a x) := by
      rw [W_sq2]; exact div_le_div_of_nonneg_left zero_le_two (by have := q x; linarith) (by linarith)
    have := W_two (pt a z)
    linarith
  · left
    have h' : (nrm x : ℝ) ≤ 2 * nrm z := by exact_mod_cast not_lt.1 h
    have : sq2 x ≤ 16 * sq2 z := by
      have := sq2_up x; have := sq2_low z
      have : (nrm x : ℝ) ^ 2 ≤ (2 * nrm z) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h' 2
      linarith
    have k := mul_le_mul_of_nonneg_left this (sq_nonneg a)
    have := q x; have := q z
    rw [W_sq2, W_sq2, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

/-- In the second case the distance is large. -/
lemma dich2 {a : ℝ} (a0 : 0 < a) {x z : Z4} (h : 2 * nrm z < nrm x ∧ 1 ≤ a * nrm x) : 1 ≤ 16 * a ^ 2 * ((mx (x - z) : ℝ) ^ 2 * W (pt a x)) := by
  have n : (nrm x : ℝ) ≤ 2 * mx (x - z) := by
    have h1 : nrm x ≤ nrm (x - z) + nrm z := le_nrm_sub x z
    have : nrm x ≤ 2 * nrm (x - z) := by omega
    have : (nrm x : ℝ) ≤ 2 * nrm (x - z) := by exact_mod_cast this
    linarith [mx_nrm (x - z)]
  set t := a * nrm x with ht
  have t1 : 1 ≤ t := h.2
  have w : 2 / (5 * t ^ 2) ≤ W (pt a x) := by
    rw [W_sq2]
    refine div_le_div_of_nonneg_left zero_le_two (by have := mul_nonneg (sq_nonneg a) (sq2_nn x); linarith) ?_
    have : a ^ 2 * sq2 x ≤ 4 * t ^ 2 := by
      calc _ ≤ a ^ 2 * (4 * (nrm x : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sq2_up x) (sq_nonneg a)
        _ = _ := by rw [ht]; ring
    nlinarith
  have m : t ^ 2 ≤ a ^ 2 * (4 * (mx (x - z) : ℝ) ^ 2) := by
    calc t ^ 2 = a ^ 2 * (nrm x : ℝ) ^ 2 := by rw [ht]; ring
      _ ≤ a ^ 2 * (2 * mx (x - z)) ^ 2 := by gcongr
      _ = _ := by ring
  rw [div_le_iff₀ (by positivity)] at w
  have W0 := W_pos (pt a x)
  have := mul_le_mul_of_nonneg_right m W0.le
  nlinarith

/-- The infrared bound in one line. -/
lemma g0_mx {l mu C : ℝ} {J : ℝ≥0} (I : IR l mu J C) (v : Z4) : g0 l mu J v ≤ C / (mx v : ℝ) ^ 2 := by
  by_cases h : v = 0
  · have : mx v = 1 := by rw [h]; unfold mx; rw [nrm_zero]; rfl
    rw [this, h]; simpa using I.zero
  · have : mx v = nrm v := max_eq_right (nrm_pos h)
    rw [this]; exact I.far v h

lemma Gs_nn {l mu : ℝ} {J : ℝ≥0} (hl : 0 < l) (a : ℝ) (V : Finset Z4) (x z : Z4) : 0 ≤ Gs l mu J a V x z :=
  div_nonneg (gg_nn hl _ _ _) (mul_nonneg (sq_nonneg a) (mul_pos (W_pos _) (W_pos _)).le)

lemma Gs_symm {l mu : ℝ} {J : ℝ≥0} (a : ℝ) (V : Finset Z4) (x z : Z4) : Gs l mu J a V x z = Gs l mu J a V z x := by
  unfold Gs; rw [gg_symm, mul_comm (W (pt a x))]

lemma Gs_up {l mu C : ℝ} {J : ℝ≥0} (hl : 0 < l) (I : IR l mu J C) {a : ℝ} (a0 : 0 < a) (V : Finset Z4) (x z : Z4) :
    Gs l mu J a V x z ≤ C / (a ^ 2 * ((mx (x - z) : ℝ) ^ 2 * (W (pt a x) * W (pt a z)))) := by
  have := W_pos (pt a x); have := W_pos (pt a z); have := mx1 (x - z)
  unfold Gs
  calc _ ≤ C / (mx (x - z) : ℝ) ^ 2 / (a ^ 2 * (W (pt a x) * W (pt a z))) := by
        gcongr; exact (gg_le hl V x z).trans (g0_mx I _)
    _ = _ := by field_simp

/-- **Squares**: at most a logarithm. -/
lemma bub_sum {l mu C : ℝ} {J : ℝ≥0} (hl : 0 < l) (I : IR l mu J C) {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) {V : Finset Z4} {N : ℕ} (hN : 1 ≤ N) (hV : V ⊆ zb N) {x : Z4} (hx : x ∈ V) :
    ∑ z ∈ V, ms a z * (Gs l mu J a V x z * Gs l mu J a V z x) ≤ 2 ^ 25 * C ^ 2 * (1 + Real.log (1 + 2 * N)) := by
  have C1 := I.one
  have Wx := W_pos (pt a x)
  have pt1 : ∀ z, ms a z * (Gs l mu J a V x z * Gs l mu J a V z x) ≤ C ^ 2 * (256 * ((1 : ℝ) / (mx (x - z) : ℝ) ^ 4) + 1024 * ((1 : ℝ) / (mx z : ℝ) ^ 4)) := fun z => by
    have Wz := W_pos (pt a z)
    have n1 := mx1 (x - z)
    have m1 := mx1 z
    rw [Gs_symm a V z x]
    have u := Gs_up hl I a0 V x z
    have g := Gs_nn (mu := mu) (J := J) hl a V x z
    calc _ ≤ ms a z * (C / (a ^ 2 * ((mx (x - z) : ℝ) ^ 2 * (W (pt a x) * W (pt a z)))) * (C / (a ^ 2 * ((mx (x - z) : ℝ) ^ 2 * (W (pt a x) * W (pt a z)))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul u u g (g.trans u)) (ms_pos a0 z).le
      _ = C ^ 2 * (W (pt a z) / ((mx (x - z) : ℝ) ^ 2 * W (pt a x))) ^ 2 := by unfold ms; field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
          have p1 : 0 ≤ 256 * ((1 : ℝ) / (mx (x - z) : ℝ) ^ 4) := by positivity
          have p2 : 0 ≤ 1024 * ((1 : ℝ) / (mx z : ℝ) ^ 4) := by positivity
          rcases dich a0 x z with h | h
          · refine le_trans ?_ (le_add_of_nonneg_right p2)
            calc _ ≤ (16 * W (pt a x) / ((mx (x - z) : ℝ) ^ 2 * W (pt a x))) ^ 2 := by gcongr
              _ = _ := by field_simp; norm_num
          · refine le_trans ?_ (le_add_of_nonneg_left p1)
            have d := dich2 a0 h
            have e1 : W (pt a z) / ((mx (x - z) : ℝ) ^ 2 * W (pt a x)) ≤ 16 * a ^ 2 * W (pt a z) := by
              rw [div_le_iff₀ (by positivity)]; nlinarith
            have e2 : a ^ 2 * W (pt a z) ≤ 2 / (mx z : ℝ) ^ 2 := by
              rw [W_sq2, ← mul_div_assoc, div_le_div_iff₀ (by have := mul_nonneg (sq_nonneg a) (sq2_nn z); linarith) (by positivity)]
              by_cases z0 : z = 0
              · have : mx z = 1 := by rw [z0]; unfold mx; rw [nrm_zero]; rfl
                rw [this]
                have := mul_nonneg (sq_nonneg a) (sq2_nn z)
                have := pow_le_one₀ (n := 2) a0.le a1
                push_cast; linarith
              · have : mx z = nrm z := max_eq_right (nrm_pos z0)
                rw [this]
                have := mul_le_mul_of_nonneg_left (sq2_low z) (sq_nonneg a)
                linarith
            calc _ ≤ (16 * (2 / (mx z : ℝ) ^ 2)) ^ 2 := by
                  refine pow_le_pow_left₀ (by positivity) (e1.trans ?_) 2
                  linarith
              _ = _ := by ring
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have s1 : ∑ z ∈ V, (1 : ℝ) / (mx (x - z) : ℝ) ^ 4 ≤ 10000 * (1 + Real.log (1 + 2 * N)) := by
    refine (sum_tr (N := 2 * N) x (F := fun v => (1 : ℝ) / (mx v : ℝ) ^ 4) (fun v => by positivity) fun z hz => ?_).trans ((sum4 (by omega)).trans ?_)
    · have := nrm_sub_le x z; have := mem_zb.1 (hV hx); have := mem_zb.1 (hV hz); omega
    · have := Real.log_le_log (by positivity : (0 : ℝ) < ((2 * N : ℕ) : ℝ)) (show ((2 * N : ℕ) : ℝ) ≤ 1 + 2 * N by push_cast; linarith)
      linarith
  have s2 : ∑ z ∈ V, (1 : ℝ) / (mx z : ℝ) ^ 4 ≤ 10000 * (1 + Real.log (1 + 2 * N)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hV fun v _ _ => by positivity).trans ((sum4 hN).trans ?_)
    have := Real.log_le_log (by positivity : (0 : ℝ) < N) (show (N : ℝ) ≤ 1 + 2 * N by linarith)
    linarith
  have L0 : 0 ≤ 1 + Real.log (1 + 2 * N) := by have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + 2 * N by linarith); linarith
  calc _ ≤ ∑ z ∈ V, C ^ 2 * (256 * ((1 : ℝ) / (mx (x - z) : ℝ) ^ 4) + 1024 * ((1 : ℝ) / (mx z : ℝ) ^ 4)) := Finset.sum_le_sum fun z _ => pt1 z
    _ = C ^ 2 * (256 * ∑ z ∈ V, (1 : ℝ) / (mx (x - z) : ℝ) ^ 4 + 1024 * ∑ z ∈ V, (1 : ℝ) / (mx z : ℝ) ^ 4) := by rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ C ^ 2 * (256 * (10000 * (1 + Real.log (1 + 2 * N))) + 1024 * (10000 * (1 + Real.log (1 + 2 * N)))) := by gcongr
    _ ≤ _ := by have := mul_nonneg (sq_nonneg C) L0; linarith

/-- The decay of the power `5/2`. -/
lemma W5_dec (x : E4) : |√(W x) ^ 5| ≤ 32 * (1 + ‖x‖) ^ (-(5 : ℝ)) := by
  have h : √(W x) ≤ 2 / (1 + ‖x‖) := Real.sqrt_le_iff.2 ⟨by positivity, (S4.W_dec x).trans (le_of_eq (by rw [div_pow]; norm_num))⟩
  rw [abs_of_nonneg (by positivity)]
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 5).trans (le_of_eq ?_)
  rw [Real.rpow_neg (by positivity), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]; norm_num; rfl

/-- **Powers `3/2`**: bounded. -/
lemma pow_sum {C : ℝ} : ∃ S a₀ : ℝ, 0 ≤ S ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ {l mu a : ℝ} {J : ℝ≥0}, 0 < l → IR l mu J C → 0 < a → a ≤ a₀ → ∀ (V : Finset Z4) (x : Z4), ∑ z ∈ V, ms a z * √(Gs l mu J a V x z) ^ 3 ≤ S := by
  obtain ⟨a₀, h0, h1, hs⟩ := sum_up (g := fun x => √(W x) ^ 5) (by have := W_cont; fun_prop) (by norm_num : (4 : ℝ) < 5) W5_dec (fun x => by positivity) one_pos
  set P := (∫ x, √(W x) ^ 5) + 1 with hP
  have P0 : 0 ≤ P := add_nonneg (integral_nonneg fun x => by positivity) zero_le_one
  refine ⟨√C ^ 3 * (64 * P + 1024 * 40000), a₀, by positivity, h0, h1, fun {l mu a J} hl I a0 ha V x => ?_⟩
  have C1 := I.one
  have a1 := ha.trans h1
  have Wx := W_pos (pt a x)
  set s := √(W (pt a x)) with hs'
  have s0 : 0 < s := Real.sqrt_pos.2 Wx
  have ss : s ^ 2 = W (pt a x) := Real.sq_sqrt Wx.le
  have s2 : s ≤ 2 := by have := W_two (pt a x); nlinarith
  set M := ⌈1 / (a * s)⌉₊ with hM
  have M1 : 1 ≤ M := Nat.one_le_ceil_iff.2 (by positivity)
  have Ml : 1 / (a * s) ≤ M := Nat.le_ceil _
  have Mu : (M : ℝ) ≤ 1 / (a * s) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  classical
  have p1 : ∀ z, ms a z * √(Gs l mu J a V x z) ^ 3 ≤ √C ^ 3 * (64 * (a ^ 4 * √(W (pt a z)) ^ 5) + 1024 * (a * s ^ 2 * if x - z ∈ zb M then (1 : ℝ) / (mx (x - z) : ℝ) ^ 3 else 0)) := fun z => by
    have Wz := W_pos (pt a z)
    set t := √(W (pt a z)) with ht
    have t0 : 0 < t := Real.sqrt_pos.2 Wz
    have tt : t ^ 2 = W (pt a z) := Real.sq_sqrt Wz.le
    have n1 := mx1 (x - z)
    set n : ℝ := ((mx (x - z) : ℕ) : ℝ) with hn
    have u : √(Gs l mu J a V x z) ≤ √C / (a * n * (s * t)) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, (Gs_up hl I a0 V x z).trans (le_of_eq ?_)⟩
      rw [div_pow, Real.sq_sqrt (by linarith), ← ss, ← tt]; congr 1; ring
    calc _ ≤ ms a z * (√C / (a * n * (s * t))) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) u 3) (ms_pos a0 z).le
      _ = √C ^ 3 * (a * t ^ 5 * (1 / (n * s)) ^ 3) := by unfold ms; rw [← tt]; field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have q1 : 0 ≤ 64 * (a ^ 4 * t ^ 5) := by positivity
          have q2 : 0 ≤ 1024 * (a * s ^ 2 * if x - z ∈ zb M then 1 / n ^ 3 else 0) := by split_ifs <;> positivity
          have far : 1 / (n * s) ≤ 4 * a → a * t ^ 5 * (1 / (n * s)) ^ 3 ≤ 64 * (a ^ 4 * t ^ 5) := fun h => by
            calc _ ≤ a * t ^ 5 * (4 * a) ^ 3 := by gcongr
              _ = _ := by ring
          rcases dich a0 x z with h | h
          · by_cases k : x - z ∈ zb M
            · refine le_trans ?_ (le_add_of_nonneg_left q1)
              rw [ite_eq_left k]
              have : t ≤ 4 * s := by
                rw [← ss, ← tt] at h
                exact le_of_sq_le_sq (by linarith) (by positivity)
              calc _ ≤ a * (4 * s) ^ 5 * (1 / (n * s)) ^ 3 := by gcongr
                _ = _ := by field_simp; norm_num
            · refine le_trans (far ?_) (le_add_of_nonneg_right q2)
              have := Ml.trans (mx_out k)
              rw [div_le_iff₀ (by positivity)] at this
              rw [div_le_iff₀ (by positivity)]
              have : 0 < a * (n * s) := by positivity
              linarith
          · refine le_trans (far ?_) (le_add_of_nonneg_right q2)
            have d := dich2 a0 h
            rw [← ss] at d
            rw [div_le_iff₀ (by positivity)]
            by_contra c
            have c0 : 0 ≤ 4 * a * (n * s) := by positivity
            nlinarith [not_le.1 c]
  calc _ ≤ _ := Finset.sum_le_sum fun z _ => p1 z
    _ = √C ^ 3 * (64 * (a ^ 4 * ∑ z ∈ V, √(W (pt a z)) ^ 5) + 1024 * (a * s ^ 2 * ∑ z ∈ V, if x - z ∈ zb M then (1 : ℝ) / (mx (x - z) : ℝ) ^ 3 else 0)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp only [Finset.mul_sum]
    _ ≤ √C ^ 3 * (64 * P + 1024 * (a * s ^ 2 * (10000 * M))) := by
        have := hs a a0 ha V
        have : ∑ z ∈ V, (if x - z ∈ zb M then (1 : ℝ) / (mx (x - z) : ℝ) ^ 3 else 0) ≤ 10000 * M := by
          rw [← Finset.sum_filter]
          exact (sum_tr (N := M) x (F := fun v => (1 : ℝ) / (mx v : ℝ) ^ 3) (fun v => by positivity) fun z hz => mem_zb.1 (Finset.mem_filter.1 hz).2).trans (sum3 M1)
        gcongr
    _ ≤ _ := by
        have : a * s ^ 2 * M ≤ 4 := by
          have h2 := W_two (pt a x)
          rw [← ss] at h2
          calc _ ≤ a * s ^ 2 * (1 / (a * s) + 1) := by gcongr
            _ = s + a * s ^ 2 := by field_simp
            _ ≤ _ := by nlinarith [sq_nonneg (s - 1), mul_le_mul_of_nonneg_right a1 (sq_nonneg s)]
        have e : a * s ^ 2 * (10000 * M) = 10000 * (a * s ^ 2 * M) := by ring
        rw [e]
        gcongr
        linarith

end FlatTriviality
