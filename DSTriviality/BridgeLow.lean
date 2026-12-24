module

public import DSTriviality.BridgeModes
public import DSTriviality.StatementSphereLow

/-!
# The lowest mode of a light field tends to one: the statement of `StatementSphereLow.lean`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.Propagator
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open DSTriviality.S4 (W W_pos W_two W_cont)
open DSTriviality.Light1 (Low Mode)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

/-- The mean of a function that is bounded and small in `L¹`, against a kernel with a bounded sum of the power `3/2`. -/
lemma hold_t {V : Finset Z4} {m G d : Z4 → ℝ} (m0 : ∀ z, 0 ≤ m z) (G0 : ∀ z, 0 ≤ G z) {S D T : ℝ} (T0 : 0 < T) (hS : ∑ z ∈ V, m z * √(G z) ^ 3 ≤ S) (D0 : 0 ≤ D) (hd : ∀ z ∈ V, |d z| ≤ D) :
    ∑ z ∈ V, m z * (G z * |d z|) ≤ T ^ 2 * ∑ z ∈ V, m z * |d z| + D * S / T := by
  have h : ∀ z ∈ V, m z * (G z * |d z|) ≤ T ^ 2 * (m z * |d z|) + D / T * (m z * √(G z) ^ 3) := fun z hz => by
    have q0 := Real.sqrt_nonneg (G z)
    have e : G z = √(G z) ^ 2 := (Real.sq_sqrt (G0 z)).symm
    have a0 := abs_nonneg (d z)
    rcases le_or_gt (√(G z)) T with k | k
    · have : G z ≤ T ^ 2 := by rw [e]; exact pow_le_pow_left₀ q0 k 2
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this a0) (m0 z)
      have h2 : 0 ≤ D / T * (m z * √(G z) ^ 3) := mul_nonneg (div_nonneg D0 T0.le) (mul_nonneg (m0 z) (pow_nonneg q0 3))
      linarith
    · have h1 : G z * |d z| ≤ D / T * √(G z) ^ 3 := by
        calc G z * |d z| ≤ G z * D := mul_le_mul_of_nonneg_left (hd z hz) (G0 z)
          _ = D * √(G z) ^ 2 * 1 := by rw [mul_one, ← e]; ring
          _ ≤ D * √(G z) ^ 2 * (√(G z) / T) := mul_le_mul_of_nonneg_left ((one_le_div T0).2 k.le) (mul_nonneg D0 (sq_nonneg _))
          _ = _ := by ring
      have h2 := mul_le_mul_of_nonneg_left h1 (m0 z)
      have h3 : 0 ≤ T ^ 2 * (m z * |d z|) := mul_nonneg (sq_nonneg T) (mul_nonneg (m0 z) a0)
      linarith
  refine (Finset.sum_le_sum h).trans (le_of_eq_of_le (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]) (add_le_add le_rfl ?_))
  calc _ ≤ D / T * S := mul_le_mul_of_nonneg_left hS (div_nonneg D0 T0.le)
    _ = _ := by ring

/-- **The lowest mode of a light field tends to one.** -/
theorem low_unif : LowUnif := by
  have I0 := I4_pos
  obtain ⟨C, I⟩ := ir_unif
  obtain ⟨B, κ₁, e₀, e00, hok⟩ := low_ev I
  intro l b J a N Λ s u τ hlow
  have c1 : ∀ n, J n = Jc (nphi (l n) (2 * b n)) := fun n => (crit_eq (s.quartic n) (s.crit n)).1
  have c2 : ∀ n, (J n).toNNReal = Jc (nphi (l n) (2 * b n)) := fun n => (crit_eq (s.quartic n) (s.crit n)).2
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have J0' : ∀ n, 0 < (J n).toNNReal := fun n => Real.toNNReal_pos.2 (J0 n)
  have JJ : ∀ n, (((J n).toNNReal : ℝ≥0) : ℝ) = J n := fun n => Real.coe_toNNReal _ (J0 n).le
  set X : ℕ → ℝ := fun n => 1 + Real.log (1 + 2 * N n) with hX
  set Z : ℕ → ℝ := fun n => 1 + Real.log (1 + N n) with hZ
  have Z1 : ∀ n, 1 ≤ Z n := fun n => le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have X1 : ∀ n, 1 ≤ X n := fun n => le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have XZ : ∀ n, X n ≤ 2 * Z n := fun n => by
    have N0 : (0 : ℝ) ≤ N n := Nat.cast_nonneg _
    have h : Real.log (1 + 2 * N n) ≤ Real.log ((1 + N n) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at h
    simp only [hX, hZ]; push_cast at h; linarith
  set uu : ℕ → ℝ := fun n => l n / J n ^ 2 * X n ^ 2 with hu
  have q0 : ∀ n, 0 < l n / J n ^ 2 := fun n => div_pos (s.quartic n) (pow_pos (J0 n) 2)
  have ut : Tendsto uu atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (q0 n).le (sq_nonneg _)) (fun n => ?_) (by simpa using s.small.const_mul 4)
    calc uu n ≤ l n / J n ^ 2 * (2 * Z n) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [X1 n]) (XZ n) 2) (q0 n).le
      _ = _ := by simp only [hZ]; ring
  have grow : ∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Z4, a n * nrm x ≤ r → x ∈ Λ n := fun r => (s.grow r).mono fun n h x hx => h x fun i => by
    rw [abs_mul, abs_of_pos (s.pos n)]
    have : |(x i : ℝ)| ≤ nrm x := by
      have h : ((x i).natAbs : ℝ) ≤ nrm x := by exact_mod_cast le_nrm x i
      rwa [Nat.cast_natAbs, Int.cast_abs] at h
    exact (mul_le_mul_of_nonneg_left this (s.pos n).le).trans hx
  set lam : ℕ → ℝ := fun n => lS (l n) (J n).toNNReal with hlam
  have lamE : ∀ n, lam n = 4 * (l n / J n ^ 2) := fun n => by simp only [hlam]; unfold lS; rw [JJ, mul_div_assoc]
  have lamL' : ∀ n, lamL (l n) (J n) = lam n := fun n => by rw [lamE]; unfold lamL; rw [mul_div_assoc]
  have lam00 : ∀ n, 0 < lam n := fun n => by rw [lamE]; exact mul_pos (by norm_num) (q0 n)
  have lam0 : Tendsto lam atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (lam00 n).le) (fun n => ?_) (by simpa using ut.const_mul 4)
    rw [lamE]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (q0 n).le (one_le_pow₀ (X1 n))) (by norm_num)
  set XX : ℕ → ℝ := fun n => 2 ^ 25 * C ^ 2 * X n with hXX
  have XX0 : ∀ n, 0 ≤ XX n := fun n => mul_nonneg (by positivity) (zero_le_one.trans (X1 n))
  have lX : Tendsto (fun n => √(lam n) * XX n) atTop (𝓝 0) := by
    have h : Tendsto (fun n => lam n * XX n ^ 2) atTop (𝓝 0) := by
      have := ut.const_mul (4 * (2 ^ 25 * C ^ 2) ^ 2)
      rw [mul_zero] at this
      exact this.congr fun n => by rw [lamE]; simp only [hu, hXX]; ring
    refine (Light1.sq0 h).congr fun n => ?_
    rw [Real.sqrt_mul (lam00 n).le, Real.sqrt_sq (XX0 n)]
  -- the errors
  obtain ⟨e, et, ev⟩ := diagE (P := fun n η => lam n ≤ 1 ∧ ∃ (ρ : Λ n → ℝ) (A : Finset (Λ n)), Low (fun x : Λ n => ms (a n) x.1) (S2 (fun x : Λ n => lam n * ms (a n) x.1) (bS (2 * b n) (J n).toNNReal (a n) (Λ n)) (JS (J n).toNNReal (a n) (Λ n))) ρ A (2 * η) B κ₁ (1 / 1024) (I4 / 2) (I4 + 1)) e00 fun η η0 hη => by
    obtain ⟨K, κ0, a₀, κ00, a₀0, H⟩ := hok η η0 hη
    filter_upwards [grow K, ut.eventually_le_const κ00, s.lim.eventually_le_const a₀0] with n g1 g2 g3
    have h := H (mu := 2 * b n) (N := N n) (s.quartic n) (s.pos n) g3 (by rw [← c1]; exact g2) (s.inside n) g1
    rw [← c2] at h
    have e1 : S2 (fun x : Λ n => lam n * ms (a n) x.1) (bS (2 * b n) (J n).toNNReal (a n) (Λ n)) (JS (J n).toNNReal (a n) (Λ n)) = fun x y => Gs (l n) (2 * b n) (J n).toNNReal (a n) (Λ n) x.1 y.1 := by
      ext x y; exact S2S (s.quartic n) (J0' n) (s.pos n) (Λ n) x y
    rw [e1]; exact h
  have e2t : Tendsto (fun n => 2 * e n) atTop (𝓝 0) := by simpa using et.const_mul 2
  have ev1 : ∀ᶠ n in atTop, a n ≤ 1 ∧ 1 ≤ N n := by
    filter_upwards [s.lim.eventually_le_const one_pos, grow 1] with n h1 h3
    refine ⟨h1, ?_⟩
    set v : Z4 := fun _ => 1 with hv
    have nv : nrm v = 1 := le_antisymm (Current.nrm_le.2 fun i => by simp [hv]) (by have := le_nrm v 0; simpa [hv] using this)
    have := mem_zb.1 (s.inside n (h3 v (by rw [nv]; simpa using h1)))
    omega
  -- the bounds for the mode
  have mk : ∀ᶠ n in atTop, ∃ (A : Finset (Λ n)), Mode (fun x : Λ n => ms (a n) x.1) (S2 (fun x : Λ n => lam n * ms (a n) x.1) (bS (2 * b n) (J n).toNNReal (a n) (Λ n)) (JS (J n).toNNReal (a n) (Λ n))) A (2 * e n) B κ₁ (1 / 1024) (I4 / 2) (I4 + 1) (fun x => u n x.1) (τ n) ∧ 0 ≤ Light1.Cu B (I4 + 1) := by
    have t2 : Tendsto (fun n => (Light1.Eu B κ₁ (I4 / 2) (I4 + 1) + Light1.Cu B (I4 + 1) * (I4 + 1)) * (2 * e n)) atTop (𝓝 0) := by simpa using e2t.const_mul (Light1.Eu B κ₁ (I4 / 2) (I4 + 1) + Light1.Cu B (I4 + 1) * (I4 + 1))
    filter_upwards [ev, e2t.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2), t2.eventually_le_const (by positivity : 0 < I4 / 2 / 2), hlow] with n ⟨h0, ρ, A, L⟩ h2 h3 H
    have K : ∀ x y : Λ n, lowK (l n) (b n) (J n) (a n) (Λ n) x.1 y.1 = _ := fun x y => low_Gs (s.quartic n) (J0 n) (s.pos n) (Λ n) x y
    refine ⟨A, L.mode_of h2 h3 (fun x => H.nonneg x.1 x.2) ?_ (fun x => ?_) (fun f => ?_), L.Cu0⟩
    · have := H.norm
      rw [volL_ms, ← Finset.sum_coe_sort (Λ n)] at this
      simp only [vS_ms] at this; exact this
    · have := H.eigen x.1 x.2
      rw [← Finset.sum_coe_sort (Λ n)] at this
      simp only [vS_ms, K x] at this; exact this
    · have := H.largest (Phi4.ext (Λ n) f)
      rw [← Finset.sum_coe_sort (Λ n), ← Finset.sum_coe_sort (Λ n) fun x => vS (a n) x * Phi4.ext (Λ n) f x ^ 2] at this
      simp only [Phi4.ext_in, vS_ms] at this
      refine le_trans (le_of_eq ?_) this
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_coe_sort (Λ n)]
      simp only [Phi4.ext_in, K x]; rfl
  set Cu := Light1.Cu B (I4 + 1) with hCu
  set Eu := Light1.Eu B κ₁ (I4 / 2) (I4 + 1) with hEu
  have Eut : Tendsto (fun n => Eu * (2 * e n)) atTop (𝓝 0) := by simpa using e2t.const_mul Eu
  have τt : Tendsto τ atTop (𝓝 (1 / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => (1 - 2 * e n) / 2) (h := fun n => (1 + 2 * e n) / 2) (by simpa using (e2t.const_sub 1).div_const 2) (by simpa using (e2t.const_add 1).div_const 2) (mk.mono fun n ⟨A, M, _⟩ => M.t1) (mk.mono fun n ⟨A, M, _⟩ => M.t2)
  -- sums over the region
  have one : ∀ᶠ n in atTop, ∑ x ∈ Λ n, ms (a n) x * |u n x - 1| ≤ Eu * (2 * e n) ∧ (∀ x ∈ Λ n, |u n x - 1| ≤ Cu + 1) ∧ (∀ x ∈ Λ n, ∑ z ∈ Λ n, ms (a n) z * (Gs (l n) (2 * b n) (J n).toNNReal (a n) (Λ n) x z * u n z) = τ n * u n x) := by
    filter_upwards [mk] with n ⟨A, M, C0⟩
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [← Finset.sum_coe_sort (Λ n)]; exact M.one
    · have := M.u0 ⟨x, hx⟩; have := M.bd ⟨x, hx⟩
      rw [abs_le]; constructor <;> linarith
    · have := M.eig ⟨x, hx⟩
      rw [← Finset.sum_coe_sort (Λ n)]
      refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) this
      rw [S2S (s.quartic n) (J0' n) (s.pos n)]
  have C0 : 0 ≤ Cu := by obtain ⟨n, A, -, h⟩ := mk.exists; exact h
  refine ⟨fun r ε ε0 => ?_, ?_, τt⟩
  swap
  · refine squeeze_zero' (Eventually.of_forall fun n => Finset.sum_nonneg fun x _ => mul_nonneg (by rw [vS_ms]; exact (ms_pos (s.pos n) x).le) (sq_nonneg _)) (one.mono fun n h => ?_) (by simpa using Eut.const_mul (Cu + 1))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.1 (by linarith))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.2.1 x hx) (abs_nonneg (u n x - 1))) (ms_pos (s.pos n) x).le
    rw [abs_mul_abs_self] at h2
    rw [vS_ms]; linarith
  -- uniformly on compact sets
  obtain ⟨S, aS, S0, aS0, -, hS⟩ := pow_sum (C := C)
  set R := max r 0 with hR
  have R0 : 0 ≤ R := le_max_right _ _
  set w := 2 / (1 + 4 * R ^ 2) with hw
  have w0 : 0 < w := by positivity
  set ε' := min ε 1 with hε'
  have ε'0 : 0 < ε' := lt_min ε0 one_pos
  obtain ⟨K3, κ3, a3, RK3, κ30, a30, -, hcmp⟩ := flat_cmp I R0 (mul_pos (div_pos ε'0 (by norm_num : (0 : ℝ) < 8)) w0)
  set T := 32 * ((Cu + 1) * S + 1) / ε' with hT
  have T0 : 0 < T := by have : 0 ≤ (Cu + 1) * S := by positivity
                        positivity
  have DT : (Cu + 1) * S / T ≤ ε' / 32 := by
    rw [hT, div_div_eq_mul_div, div_le_div_iff₀ (by have : 0 ≤ (Cu + 1) * S := by positivity
                                                    positivity) (by norm_num)]
    have : 0 ≤ (Cu + 1) * S := by positivity
    nlinarith
  have small : Tendsto (fun n => T ^ 2 * (Eu * (2 * e n))) atTop (𝓝 0) := by simpa using Eut.const_mul (T ^ 2)
  filter_upwards [one, grow (max K3 2), ut.eventually_le_const κ30, s.lim.eventually_le_const (lt_min a30 aS0), s.lim.eventually_le_const one_pos, small.eventually_le_const (by positivity : 0 < ε' / 32),
    τt.eventually_const_le (by linarith : 1 / 2 - ε' / 32 < 1 / 2), τt.eventually_le_const (by linarith : 1 / 2 < 1 / 2 + ε' / 32)] with n h g g2 g3 g4 g5 t1 t2 x hx
  have a0 := s.pos n
  have nx : a n * nrm x ≤ R := by
    obtain ⟨i, hi⟩ : ∃ i, |(x i : ℝ)| = nrm x := by
      obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) ⟨0, Finset.mem_univ _⟩ fun i => (x i).natAbs
      refine ⟨i, ?_⟩
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast h.symm
    have := hx i
    rw [abs_mul, abs_of_pos a0, hi] at this
    exact this.trans (le_max_left _ _)
  have xΛ : x ∈ Λ n := g x (nx.trans (RK3.trans (le_max_left _ _)))
  have aN := aN_ev a0 g4 (s.inside n) fun z hz => g z (hz.trans (le_max_right _ _))
  have hk : l n / (Jc (nphi (l n) (2 * b n)) : ℝ) ^ 2 * (1 + Real.log (1 + 1 / a n)) ^ 2 ≤ κ3 := by
    rw [← c1]
    refine le_trans ?_ g2
    have : 0 ≤ Real.log (1 + 1 / a n) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have := (q0 n).le
    simp only [hu, hX]
    gcongr
  -- the row
  have row : |2 * ∑ z ∈ Λ n, ms (a n) z * Gs (l n) (2 * b n) (J n).toNNReal (a n) (Λ n) x z - 1| ≤ ε' / 8 := by
    have h := hcmp (mu := 2 * b n) (s.quartic n) a0 (g3.trans (min_le_left _ _)) hk (fun z hz => g z (hz.trans (le_max_left _ _))) x nx
    rw [← c2] at h
    have Wx := W_pos (pt (a n) x)
    have wl : w ≤ W (pt (a n) x) := by
      rw [W_sq2, hw]
      refine div_le_div_of_nonneg_left zero_le_two (by have := mul_nonneg (sq_nonneg (a n)) (sq2_nn x); linarith) ?_
      have : a n ^ 2 * sq2 x ≤ 4 * R ^ 2 := by
        calc _ ≤ a n ^ 2 * (4 * (nrm x : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sq2_up x) (sq_nonneg _)
          _ = 4 * (a n * nrm x) ^ 2 := by ring
          _ ≤ _ := by gcongr
      linarith
    rw [row_eq a0, div_sub_one Wx.ne', abs_div, abs_of_pos Wx, div_le_iff₀ Wx]
    exact h.trans (mul_le_mul_of_nonneg_left wl (by positivity))
  -- the rest
  have rest : |∑ z ∈ Λ n, ms (a n) z * (Gs (l n) (2 * b n) (J n).toNNReal (a n) (Λ n) x z * (u n z - 1))| ≤ ε' / 16 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((le_of_eq (Finset.sum_congr rfl fun z _ => ?_)).trans ((hold_t (d := fun z => u n z - 1) (fun z => (ms_pos a0 z).le) (fun z => Gs_nn (s.quartic n) (a n) (Λ n) x z) T0 (hS (s.quartic n) (by rw [c2]; exact I (s.quartic n) (2 * b n) : IR (l n) (2 * b n) (J n).toNNReal C) a0 (g3.trans (min_le_right _ _)) (Λ n) x) (by linarith) h.2.1).trans ?_))
    · rw [abs_mul, abs_mul, abs_of_nonneg (ms_pos a0 z).le, abs_of_nonneg (Gs_nn (s.quartic n) (a n) (Λ n) x z)]
    · have := mul_le_mul_of_nonneg_left h.1 (sq_nonneg T)
      linarith
  have eg := h.2.2 x xΛ
  set P := ∑ z ∈ Λ n, ms (a n) z * Gs (l n) (2 * b n) (J n).toNNReal (a n) (Λ n) x z with hP
  set Q := ∑ z ∈ Λ n, ms (a n) z * (Gs (l n) (2 * b n) (J n).toNNReal (a n) (Λ n) x z * (u n z - 1)) with hQ
  have eg' : P + Q = τ n * u n x := by
    rw [← eg, hP, hQ, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun z _ => by ring
  have r1 := abs_le.1 row; have r2 := abs_le.1 rest
  have ε1 : ε' ≤ 1 := min_le_right _ _
  have key : |τ n * (u n x - 1)| ≤ ε' * (5 / 32) := by
    rw [show τ n * (u n x - 1) = (P - 1 / 2) + Q - (τ n - 1 / 2) by linarith, abs_le]
    constructor <;> linarith
  have τ4 : 1 / 4 ≤ τ n := by linarith
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ τ n)] at key
  have k2 := mul_le_mul_of_nonneg_right τ4 (abs_nonneg (u n x - 1))
  have : ε' ≤ ε := min_le_left _ _
  linarith

end FlatTriviality
