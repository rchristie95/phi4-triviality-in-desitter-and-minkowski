import FixedCoupling.RgBxDef
import DSTriviality.RefSph

/-!
# F2 of `final.md`: decay without folding

In the measure `ms = (a Ω)⁴` of the sphere the kernel `(a² mx(x-z)² Ω_x Ω_z)⁻¹` has bounded sums of its power `3/2` (`bx_pow_sum`, the proof of `FlatTriviality.pow_sum`).
So the first-step inequality for `g = m/Ω` gives a bound for `sup g` (`bx_decay`): `m ≤ C t³ (1+S) Ω`.  This is better than the bound with `t⁴` and a logarithm
in the plan (`bx_decay_nofold`), and `t a ≤ 1` is not needed.
-/

open MeasureTheory Filter Topology Set FlatTriviality
open DSTriviality DSTriviality.Flat DSTriviality.Exit
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm nrm_pos)
open DSTriviality.S4 (W W_pos W_two W_cont W_den)
open DSTriviality.Current (mx)

set_option maxHeartbeats 1000000

namespace Rg

/-- The kernel of the infrared bound on the sphere. -/
noncomputable def bx_Gk (a : ℝ) (x z : Z4) : ℝ := 1 / (a ^ 2 * ((mx (x - z) : ℝ) ^ 2 * (W (pt a x) * W (pt a z))))

/-- **Powers `3/2`**: bounded. -/
lemma bx_pow_sum : ∃ S a₀ : ℝ, 0 ≤ S ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ {a : ℝ}, 0 < a → a ≤ a₀ → ∀ (V : Finset Z4) (x : Z4), ∑ z ∈ V, ms a z * √(bx_Gk a x z) ^ 3 ≤ S := by
  set C : ℝ := 1 with hC
  obtain ⟨a₀, h0, h1, hs⟩ := sum_up (g := fun x => √(W x) ^ 5) (by have := W_cont; fun_prop) (by norm_num : (4 : ℝ) < 5) W5_dec (fun x => by positivity) one_pos
  set P := (∫ x, √(W x) ^ 5) + 1 with hP
  have P0 : 0 ≤ P := add_nonneg (integral_nonneg fun x => by positivity) zero_le_one
  refine ⟨√C ^ 3 * (64 * P + 1024 * 40000), a₀, by positivity, h0, h1, fun {a} a0 ha V x => ?_⟩
  have C1 : (1 : ℝ) ≤ C := le_rfl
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
  have p1 : ∀ z, ms a z * √(bx_Gk a x z) ^ 3 ≤ √C ^ 3 * (64 * (a ^ 4 * √(W (pt a z)) ^ 5) + 1024 * (a * s ^ 2 * if x - z ∈ zb M then (1 : ℝ) / (mx (x - z) : ℝ) ^ 3 else 0)) := fun z => by
    have Wz := W_pos (pt a z)
    set t := √(W (pt a z)) with ht
    have t0 : 0 < t := Real.sqrt_pos.2 Wz
    have tt : t ^ 2 = W (pt a z) := Real.sq_sqrt Wz.le
    have n1 := mx1 (x - z)
    set n : ℝ := ((mx (x - z) : ℕ) : ℝ) with hn
    have u : √(bx_Gk a x z) ≤ √C / (a * n * (s * t)) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, (le_of_eq (by unfold bx_Gk; rfl) : bx_Gk a x z ≤ C / (a ^ 2 * ((mx (x - z) : ℝ) ^ 2 * (W (pt a x) * W (pt a z))))).trans (le_of_eq ?_)⟩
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


/-- `(x, y)`-entries of the massless Green function in `aℤ⁴`, up to a constant, in lattice units. -/
noncomputable def bx_gr (x y : Site) : ℝ := 1 / (1 + ∑ i, ((x i : ℝ) - y i) ^ 2)

lemma bx_gr_le {a : ℝ} (a0 : 0 < a) (x z : Site) : bx_gr x z ≤ a ^ 2 * (cf a x * cf a z) * bx_Gk a x z := by
  have h1 : 0 < cf a x := W_pos (pt a x)
  have h2 : 0 < cf a z := W_pos (pt a z)
  have m1 := mx1 (x - z)
  have e : a ^ 2 * (cf a x * cf a z) * bx_Gk a x z = 1 / (mx (x - z) : ℝ) ^ 2 := by
    have : bx_Gk a x z = 1 / (a ^ 2 * ((mx (x - z) : ℝ) ^ 2 * (cf a x * cf a z))) := rfl
    rw [this]; field_simp
  rw [e]
  unfold bx_gr
  have s : ∑ i, ((x i : ℝ) - z i) ^ 2 = sq2 (x - z) := by
    unfold sq2; exact Finset.sum_congr rfl fun i _ => by simp
  rw [s]
  refine one_div_le_one_div_of_le (by positivity) ?_
  by_cases h : x - z = 0
  · rw [h]
    have : mx (0 : Z4) = 1 := by unfold mx; rw [nrm_zero]; rfl
    rw [this]; have := sq2_nn (0 : Z4); push_cast; linarith
  · have : mx (x - z) = nrm (x - z) := max_eq_right (nrm_pos h)
    rw [this]; have := sq2_low (x - z); linarith

/-- **Decay without folding**, abstract form.  `Λ` is any finite set of sites, `m, m₀ : Λ → ℝ` are the functions with and without lump, and the
hypothesis is the first-step inequality `walk_SL` together with the infrared bound.  `C'`, `a₀` do not depend on `Λ`, `a`, `t`. -/
theorem bx_decay (C : ℝ) : ∃ C' a₀ : ℝ, 0 ≤ C' ∧ 0 < a₀ ∧ ∀ (a t S : ℝ) (Λ : Finset Site) (m m₀ : Site → ℝ), 0 < a → a ≤ a₀ → 1 ≤ t → 0 ≤ S →
    (∀ x, 0 ≤ m x) → a ^ 4 * ∑ x ∈ Λ, cf a x ^ 3 * m x ≤ S →
    (∀ x ∈ Λ, m₀ x ≤ C * a ^ 2 * ∑ y ∈ Λ, cf a y ^ 3 * bx_gr x y) →
    (∀ x ∈ Λ, m x ≤ m₀ x + C * t * a ^ 2 * ∑ y ∈ Λ, cf a y ^ 2 * bx_gr x y * m y) →
    ∀ x ∈ Λ, m x ≤ C' * t ^ 3 * (1 + S) * cf a x := by
  obtain ⟨K, a1, K0, a10, -, hK⟩ := bx_pow_sum
  obtain ⟨_, a2, -, a20, -, hV⟩ := vol_ev one_pos
  set D := |C| with hD
  have D0 : 0 ≤ D := abs_nonneg C
  set P := I4 + 1 + K with hP
  have P0 : 0 ≤ P := by have := I4_pos; linarith
  refine ⟨2 * D * P + 8 * D ^ 3 * (K + 1) ^ 2, min a1 a2, by positivity, lt_min a10 a20, fun a t S Λ m m₀ a0 ha t1 S0 mn hS h0 h1 => ?_⟩
  have t0 : 0 < t := by linarith
  have cp : ∀ x, 0 < cf a x := fun x => W_pos (pt a x)
  have em : ∀ x, ms a x = a ^ 4 * cf a x ^ 4 := fun x => rfl
  have mp : ∀ x, 0 < ms a x := ms_pos a0
  have Gp : ∀ x z, 0 ≤ bx_Gk a x z := fun x z => by
    unfold bx_Gk; have := W_pos (pt a x); have := W_pos (pt a z); positivity
  have gp : ∀ x z, 0 ≤ bx_gr x z := fun x z => by unfold bx_gr; positivity
  have sK := fun x => hK a0 (ha.trans (min_le_left _ _)) Λ x
  have sV := (hV a a0 (ha.trans (min_le_right _ _)) Λ).1
  -- `G ≤ c² + G^{3/2}/c`
  have sp : ∀ c : ℝ, 0 < c → ∀ y z, bx_Gk a y z ≤ c ^ 2 + √(bx_Gk a y z) ^ 3 / c := fun c c0 y z => by
    set r := √(bx_Gk a y z) with hr
    have r0 : 0 ≤ r := Real.sqrt_nonneg _
    have e : bx_Gk a y z = r ^ 2 := (Real.sq_sqrt (Gp y z)).symm
    rw [e]
    rcases le_total r c with h | h
    · have := pow_le_pow_left₀ r0 h 2
      have : 0 ≤ r ^ 3 / c := by positivity
      linarith
    · have : r ^ 2 ≤ r ^ 3 / c := by rw [le_div_iff₀ c0]; nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg r)]
      have := sq_nonneg c; linarith
  set g : Site → ℝ := fun x => m x / cf a x with hg
  have mg : ∀ x, m x = cf a x * g x := fun x => by simp only [hg]; rw [mul_div_cancel₀ _ (cp x).ne']
  have g0 : ∀ x, 0 ≤ g x := fun x => div_nonneg (mn x) (cp x).le
  have sg : ∑ z ∈ Λ, ms a z * g z ≤ S := by
    refine le_trans (le_of_eq ?_) hS
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [em, mg z]; ring
  -- the inequality for `g`
  have step : ∀ x ∈ Λ, g x ≤ D * (∑ z ∈ Λ, ms a z * bx_Gk a x z) + D * t * ∑ z ∈ Λ, ms a z * (bx_Gk a x z * g z) := fun x hx => by
    have a1 : C * a ^ 2 * ∑ y ∈ Λ, cf a y ^ 3 * bx_gr x y ≤ cf a x * (D * ∑ z ∈ Λ, ms a z * bx_Gk a x z) := by
      have s0 : 0 ≤ ∑ y ∈ Λ, cf a y ^ 3 * bx_gr x y := Finset.sum_nonneg fun y _ => mul_nonneg (pow_pos (cp y) 3).le (gp x y)
      calc _ ≤ D * a ^ 2 * ∑ y ∈ Λ, cf a y ^ 3 * bx_gr x y := by gcongr; exact le_abs_self C
        _ ≤ D * a ^ 2 * ∑ y ∈ Λ, cf a y ^ 3 * (a ^ 2 * (cf a x * cf a y) * bx_Gk a x y) := by
            gcongr with y _
            · exact (pow_pos (cp y) 3).le
            · exact bx_gr_le a0 x y
        _ = _ := by simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by rw [em]; ring
    have a2 : C * t * a ^ 2 * ∑ y ∈ Λ, cf a y ^ 2 * bx_gr x y * m y ≤ cf a x * (D * t * ∑ z ∈ Λ, ms a z * (bx_Gk a x z * g z)) := by
      have s0 : 0 ≤ ∑ y ∈ Λ, cf a y ^ 2 * bx_gr x y * m y := Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (sq_nonneg _) (gp x y)) (mn y)
      calc _ ≤ D * t * a ^ 2 * ∑ y ∈ Λ, cf a y ^ 2 * bx_gr x y * m y := by gcongr; exact le_abs_self C
        _ ≤ D * t * a ^ 2 * ∑ y ∈ Λ, cf a y ^ 2 * (a ^ 2 * (cf a x * cf a y) * bx_Gk a x y) * m y := by
            gcongr with y _
            · exact mn y
            · exact bx_gr_le a0 x y
        _ = _ := by simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by rw [em, mg y]; ring
    have := (h1 x hx).trans (add_le_add ((h0 x hx).trans a1) a2)
    rw [mg x, ← mul_add] at this
    exact le_of_mul_le_mul_left this (cp x)
  intro x hx
  obtain ⟨x1, hx1, mx1⟩ := Finset.exists_max_image Λ g ⟨x, hx⟩
  set M := g x1 with hM
  have M0 : 0 ≤ M := g0 x1
  have b1 : ∑ z ∈ Λ, ms a z * bx_Gk a x1 z ≤ P := by
    calc _ ≤ ∑ z ∈ Λ, (ms a z + ms a z * √(bx_Gk a x1 z) ^ 3) := Finset.sum_le_sum fun z _ => by
          have := mul_le_mul_of_nonneg_left (sp 1 one_pos x1 z) (mp z).le; rw [div_one] at this; linarith
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith [sK x1]
  have b2 : ∀ c : ℝ, 0 < c → ∑ z ∈ Λ, ms a z * (bx_Gk a x1 z * g z) ≤ c ^ 2 * S + K / c * M := fun c c0 => by
    calc _ ≤ ∑ z ∈ Λ, (c ^ 2 * (ms a z * g z) + M / c * (ms a z * √(bx_Gk a x1 z) ^ 3)) := Finset.sum_le_sum fun z hz => by
          have q : 0 ≤ √(bx_Gk a x1 z) ^ 3 / c := by positivity
          have h1 := mul_le_mul_of_nonneg_right (sp c c0 x1 z) (g0 z)
          have h2 := mul_le_mul_of_nonneg_left (mx1 z hz) q
          have h3 := mul_le_mul_of_nonneg_left (h1.trans (by rw [add_mul]; linarith : _ ≤ c ^ 2 * g z + √(bx_Gk a x1 z) ^ 3 / c * M)) (mp z).le
          refine h3.trans (le_of_eq ?_); ring
      _ = c ^ 2 * ∑ z ∈ Λ, ms a z * g z + M / c * ∑ z ∈ Λ, ms a z * √(bx_Gk a x1 z) ^ 3 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ c ^ 2 * S + M / c * K := by gcongr; exact sK x1
      _ = _ := by ring
  have st := step x1 hx1
  have fin : M ≤ 2 * D * P + 8 * D ^ 3 * (K + 1) ^ 2 * t ^ 3 * S := by
    rcases D0.eq_or_lt with d | d
    · rw [← d] at st ⊢; simpa using st
    have c0 : 0 < 2 * D * t * (K + 1) := by positivity
    have b := b2 _ c0
    have e : D * t * (K / (2 * D * t * (K + 1)) * M) ≤ M / 2 := by
      have e1 : D * t * (K / (2 * D * t * (K + 1)) * M) = K / (K + 1) * (M / 2) := by field_simp
      rw [e1]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have b' := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ D * t)
    have b1' := mul_le_mul_of_nonneg_left b1 D0
    have e2 : D * t * ((2 * D * t * (K + 1)) ^ 2 * S) = 4 * D ^ 3 * (K + 1) ^ 2 * t ^ 3 * S := by ring
    rw [mul_add, e2] at b'
    linarith
  rw [mg x, mul_comm]
  refine mul_le_mul_of_nonneg_right ((mx1 x hx).trans (fin.trans ?_)) (cp x).le
  have t3 : 1 ≤ t ^ 3 := one_le_pow₀ t1
  have u1 : 2 * D * P ≤ 2 * D * P * (t ^ 3 * (1 + S)) := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have u2 : 0 ≤ 8 * D ^ 3 * (K + 1) ^ 2 * t ^ 3 := by positivity
  nlinarith

/-- **(decay1) without folding**, in the form of the plan. -/
theorem bx_decay_nofold (C : ℝ) : ∃ C' a₀ : ℝ, 0 < a₀ ∧ ∀ (a t S : ℝ) (Λ : Finset Site) (m m₀ : Site → ℝ), 0 < a → a ≤ a₀ → 1 ≤ t → 0 ≤ S → t * a ≤ 1 →
    (∀ x, 0 ≤ m x) → a ^ 4 * ∑ x ∈ Λ, cf a x ^ 3 * m x ≤ S →
    (∀ x ∈ Λ, m₀ x ≤ C * a ^ 2 * ∑ y ∈ Λ, cf a y ^ 3 * bx_gr x y) →
    (∀ x ∈ Λ, m x ≤ m₀ x + C * t * a ^ 2 * ∑ y ∈ Λ, cf a y ^ 2 * bx_gr x y * m y) →
    ∀ x ∈ Λ, m x ≤ C' * t ^ 4 * (1 + S) * Real.log (2 + bx_nr fun i => a * x i) * (1 + (bx_nr fun i => a * x i) ^ 2)⁻¹ := by
  obtain ⟨C', a₀, C0, a00, h⟩ := bx_decay C
  refine ⟨4 * C', a₀, a00, fun a t S Λ m m₀ a0 ha t1 S0 _ mn hS h0 h1 x hx => (h a t S Λ m m₀ a0 ha t1 S0 mn hS h0 h1 x hx).trans ?_⟩
  set r := bx_nr fun i => a * (x i : ℝ) with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have e : cf a x = 2 * (1 + r ^ 2)⁻¹ := by
    have : r ^ 2 = ∑ i, (a * (x i : ℝ)) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [this, ← div_eq_mul_inv]; rfl
  have l : 1 / 2 ≤ Real.log (2 + r) := by
    have := Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ 2 + r)
    have := Real.log_two_gt_d9; linarith
  have t4 : t ^ 3 ≤ t ^ 4 := pow_le_pow_right₀ t1 (by norm_num)
  have i0 : 0 < (1 + r ^ 2)⁻¹ := by positivity
  rw [e]
  calc _ = 2 * C' * (1 + S) * (1 + r ^ 2)⁻¹ * t ^ 3 := by ring
    _ ≤ 2 * C' * (1 + S) * (1 + r ^ 2)⁻¹ * t ^ 4 := by gcongr
    _ ≤ 2 * C' * (1 + S) * (1 + r ^ 2)⁻¹ * t ^ 4 * (2 * Real.log (2 + r)) := le_mul_of_one_le_right (by positivity) (by linarith)
    _ = _ := by ring

end Rg
