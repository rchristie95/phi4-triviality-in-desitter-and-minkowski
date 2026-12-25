module

public import DSTriviality.ModeInf

/-!
# The lowest mode of the infinite lattice tends to one uniformly on compact sets of the chart

As `low_unif` for finite regions: the rows of the two-point function of a large region are close to `1/2`, uniformly in the region (`flat_cmp`), so this holds on the infinite lattice too, and `w - 1` is small in `L¹`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.Propagator
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open DSTriviality.S4 (W W_pos W_two W_cont)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

lemma lowK_Gs {l b J a : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) {V : Finset Z4} {x y : Z4} (hx : x ∈ V) (hy : y ∈ V) : lowK l b J a V x y = Gs l (2 * b) J.toNNReal a V x y := by
  have h := low_Gs (b := b) hl J0 a0 V ⟨x, hx⟩ ⟨y, hy⟩
  rwa [S2S hl (Real.toNNReal_pos.2 J0) a0] at h

theorem lowInf_unif {l b J a : ℕ → ℝ} (s : SeqInf l b J a) {w : ℕ → Site → ℝ} {σ δ : ℕ → ℝ} {U : ℝ} (U0 : 0 ≤ U) (ev : ∀ᶠ n in atTop, IsLowInf (l n) (b n) (J n) (a n) (w n) (σ n) ∧ ∀ x, |w n x| ≤ U)
    (σt : Tendsto σ atTop (𝓝 (1 / 2))) (dt : Tendsto δ atTop (𝓝 0)) (one : ∀ᶠ n in atTop, ∀ S : Finset Site, ∑ x ∈ S, vS (a n) x * |w n x - 1| ≤ δ n) (r : ℝ) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |a n * x i| ≤ r) → |w n x - 1| ≤ ε := by
  classical
  obtain ⟨C, I⟩ := ir_unif
  obtain ⟨CL, a₁, a10, lk⟩ := lk_facts
  obtain ⟨S, aS, S0, aS0, -, hS⟩ := pow_sum (C := C)
  set R := max r 0 with hR
  have R0 : 0 ≤ R := le_max_right _ _
  set v := 2 / (1 + 4 * R ^ 2) with hv
  have v0 : 0 < v := by positivity
  set ε' := min ε 1 with hε'
  have ε'0 : 0 < ε' := lt_min ε0 one_pos
  obtain ⟨K3, κ3, a3, RK3, κ30, a30, -, hcmp⟩ := flat_cmp I R0 (mul_pos (div_pos ε'0 (by norm_num : (0 : ℝ) < 8)) v0)
  set T := 32 * ((U + 1) * S + 1) / ε' with hT
  have US : 0 ≤ (U + 1) * S := by positivity
  have T0 : 0 < T := by positivity
  have DT : (U + 1) * S / T ≤ ε' / 32 := by
    rw [hT, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have small : Tendsto (fun n => T ^ 2 * δ n) atTop (𝓝 0) := by simpa using dt.const_mul (T ^ 2)
  filter_upwards [ev, one, s.small.eventually_le_const κ30, s.lim.eventually_le_const (lt_min a10 (lt_min a30 aS0)), small.eventually_le_const (by positivity : 0 < ε' / 32),
    σt.eventually_const_le (by linarith : 1 / 2 - ε' / 32 < 1 / 2), σt.eventually_le_const (by linarith : 1 / 2 < 1 / 2 + ε' / 32)] with n ⟨L, wU⟩ h g2 g3 g5 t1 t2 x hx
  have a0 := s.pos n
  have hl := s.quartic n
  have J0 : 0 < J n := (s.crit n).1.1
  have c1 : J n = Jc (nphi (l n) (2 * b n)) := (crit_eq hl (s.crit n)).1
  have c2 : (J n).toNNReal = Jc (nphi (l n) (2 * b n)) := (crit_eq hl (s.crit n)).2
  have H := lk hl (s.crit n) a0 (g3.trans (min_le_left _ _))
  have ga3 : a n ≤ a3 := g3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have gaS : a n ≤ aS := g3.trans ((min_le_right _ _).trans (min_le_right _ _))
  have m0 := vS_pos' a0 H
  have nx : a n * nrm x ≤ R := by
    obtain ⟨i, hi⟩ : ∃ i, |(x i : ℝ)| = nrm x := by
      obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) ⟨0, Finset.mem_univ _⟩ fun i => (x i).natAbs
      refine ⟨i, ?_⟩
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast h.symm
    have := hx i
    rw [abs_mul, abs_of_pos a0, hi] at this
    exact this.trans (le_max_left _ _)
  -- a ball
  set V0 : Finset Site := cube ⌈K3 / a n⌉₊ with hV0
  have ball : ∀ z : Z4, a n * nrm z ≤ K3 → z ∈ V0 := fun z hz => mem_zb.2 (by
    have : (nrm z : ℝ) ≤ K3 / a n := by rw [le_div_iff₀ a0]; linarith
    exact_mod_cast this.trans (Nat.le_ceil _))
  have xV : x ∈ V0 := ball x (nx.trans RK3)
  -- the rows of large regions
  have row : ∀ V : Finset Site, V0 ⊆ V → |2 * ∑ z ∈ V, vS (a n) z * lowK (l n) (b n) (J n) (a n) V x z - 1| ≤ ε' / 8 := fun V hV => by
    have h := hcmp (mu := 2 * b n) (V := V) hl a0 ga3 (by rw [← c1]; exact g2) (fun z hz => hV (ball z hz)) x nx
    rw [← c2] at h
    have Wx := W_pos (pt (a n) x)
    have wl : v ≤ W (pt (a n) x) := by
      rw [W_sq2, hv]
      refine div_le_div_of_nonneg_left zero_le_two (by have := mul_nonneg (sq_nonneg (a n)) (sq2_nn x); linarith) ?_
      have : a n ^ 2 * sq2 x ≤ 4 * R ^ 2 := by
        calc _ ≤ a n ^ 2 * (4 * (nrm x : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sq2_up x) (sq_nonneg _)
          _ = 4 * (a n * nrm x) ^ 2 := by ring
          _ ≤ _ := by gcongr
      linarith
    have e : ∑ z ∈ V, vS (a n) z * lowK (l n) (b n) (J n) (a n) V x z = ∑ z ∈ V, ms (a n) z * Gs (l n) (2 * b n) (J n).toNNReal (a n) V x z :=
      Finset.sum_congr rfl fun z hz => by rw [vS_ms, lowK_Gs hl J0 a0 (hV xV) hz]
    rw [e, row_eq a0, div_sub_one Wx.ne', abs_div, abs_of_pos Wx, div_le_iff₀ Wx]
    exact h.trans (mul_le_mul_of_nonneg_left wl (by positivity))
  -- the row of the infinite lattice
  have sum := lowI_sum a0 H x
  set P := ∑' z, vS (a n) z * lowI (l n) (b n) (J n) (a n) x z with hP
  have nnI := lowI_nn a0 H x
  have P1 : 1 / 2 - ε' / 16 ≤ P := by
    have h1 := (abs_le.1 (row V0 le_rfl)).1
    have h2 := sum.sum_le_tsum V0 fun z _ => mul_nonneg (m0 z).le (nnI z)
    have h3 : ∑ z ∈ V0, vS (a n) z * lowK (l n) (b n) (J n) (a n) V0 x z ≤ ∑ z ∈ V0, vS (a n) z * lowI (l n) (b n) (J n) (a n) x z :=
      Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (lowI_ge a0 H xV hz) (m0 z).le
    linarith
  have P2 : P ≤ 1 / 2 + ε' / 16 := by
    refine sum.tsum_le_of_sum_le fun Q => le_of_tendsto (tendsto_finsetSum Q fun z _ => (lowI_lim a0 H x z).const_mul (vS (a n) z)) ?_
    filter_upwards [eventually_ge_atTop (V0 ∪ Q)] with V hV
    have h1 := (abs_le.1 (row V (Finset.subset_union_left.trans hV))).2
    have h2 : ∑ z ∈ Q, vS (a n) z * lowK (l n) (b n) (J n) (a n) V x z ≤ ∑ z ∈ V, vS (a n) z * lowK (l n) (b n) (J n) (a n) V x z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right.trans hV) fun z hz _ => mul_nonneg (m0 z).le (H.nn V x (hV (Finset.mem_union_left _ xV)) z hz)
    linarith
  -- the rest
  have pw : ∀ Q : Finset Site, ∑ z ∈ Q, vS (a n) z * √(lowI (l n) (b n) (J n) (a n) x z) ^ 3 ≤ S := fun Q => by
    refine le_of_tendsto (tendsto_finsetSum Q fun z _ => (((Real.continuous_sqrt.tendsto _).comp (lowI_lim a0 H x z)).pow 3).const_mul (vS (a n) z)) ?_
    filter_upwards [eventually_ge_atTop (V0 ∪ Q)] with V hV
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right.trans hV) fun z _ _ => mul_nonneg (m0 z).le (pow_nonneg (Real.sqrt_nonneg _) 3)) ?_
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z hz => ?_)) (hS (mu := 2 * b n) hl (by rw [c2]; exact I hl (2 * b n) : IR (l n) (2 * b n) (J n).toNNReal C) a0 gaS V x)
    simp only [Function.comp]
    rw [vS_ms, lowK_Gs hl J0 a0 (hV (Finset.mem_union_left _ xV)) hz]
  have rest : ∀ Q : Finset Site, |∑ z ∈ Q, vS (a n) z * (lowI (l n) (b n) (J n) (a n) x z * (w n z - 1))| ≤ ε' / 16 := fun Q => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((le_of_eq (Finset.sum_congr rfl fun z _ => ?_)).trans ((hold_t (V := Q) (m := vS (a n)) (G := lowI (l n) (b n) (J n) (a n) x) (d := fun z => w n z - 1) (D := U + 1) (fun z => (m0 z).le) nnI T0 (pw Q) (by linarith) fun z _ => ?_).trans ?_))
    · rw [abs_mul, abs_mul, abs_of_pos (m0 z), abs_of_nonneg (nnI z)]
    · refine (abs_sub _ _).trans ?_
      rw [abs_one]; linarith [wU z]
    · have := mul_le_mul_of_nonneg_left (h Q) (sq_nonneg T)
      linarith
  have key0 : |σ n * w n x - P| ≤ ε' / 16 := by
    have h1 := ((L.eigen x).sub sum.hasSum).abs
    refine le_of_tendsto h1 (.of_forall fun Q => ?_)
    refine le_trans (le_of_eq ?_) (rest Q)
    congr 1
    exact Finset.sum_congr rfl fun z _ => by ring
  have r2 := abs_le.1 key0
  have ε1 : ε' ≤ 1 := min_le_right _ _
  have key : |σ n * (w n x - 1)| ≤ ε' * (5 / 32) := by
    rw [abs_le]
    constructor <;> linarith
  have τ4 : 1 / 4 ≤ σ n := by linarith
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ σ n)] at key
  have k2 := mul_le_mul_of_nonneg_right τ4 (abs_nonneg (w n x - 1))
  have : ε' ≤ ε := min_le_left _ _
  linarith

end FlatTriviality
