module

public import DSTriviality.CritScale
public import DSTriviality.GradEst

/-!
# From block averages to points

`Mon.shift`: the inequalities of Messager and Miracle-Solé compare two sites when a large coordinate decreases by more than the total increase of the small ones.
`point_lim`: if the averages of a monotone function over pairs of cubes converge to those of `1/(4π²|x - y|²)`, then the function converges at every point other than the origin.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal

namespace DSTriviality.Flat

open Current Hankel

section mon
variable {G : Z4 → ℝ} (M : Mon G)
include M

/-- An amount `t` is moved from a large coordinate to a small one. -/
lemma Mon.tr {i l : Fin 4} (il : i ≠ l) (x : Z4) {t : ℤ} (t0 : 0 ≤ t) (h : |x l| + t ≤ |x i|) :
    G x ≤ G (fun j => if j = i then |x i| - t else if j = l then |x l| + t else |x j|) := by
  rcases t0.eq_or_lt with rfl | t1
  · refine le_of_eq (M.congr fun j => ?_)
    split_ifs with a b
    · subst a; simp
    · subst b; simp
    · simp
  · have d := M.diag i l (|x i| - |x l| - t) (fun j => if j = i then |x i| - t else if j = l then -(|x l| + t) else |x j|) il (by omega) (by simp [il.symm]; omega)
    refine le_trans (le_of_eq (M.congr fun j => ?_)) (d.trans (le_of_eq (M.congr fun j => ?_)))
    · by_cases a : j = i
      · subst a; rw [dg_i il]; simp only [il.symm, ite_true, ite_false]
        rw [show |x j| - |x l| - t - -(|x l| + t) = |x j| by ring, abs_abs]
      · by_cases b : j = l
        · subst b; rw [dg_j il]; simp only [ite_true]
          rw [show |x i| - |x j| - t - (|x i| - t) = -|x j| by ring, abs_neg, abs_abs]
        · rw [dg_o _ a b]; simp only [a, b, ite_false, abs_abs]
    · split_ifs with a b
      · rfl
      · rw [abs_neg]
      · rfl

/-- **Comparison of two sites.** -/
theorem Mon.shift {x w : Z4} {i : Fin 4} {h : ℤ} (h0 : 0 ≤ h) (hi : |w i| ≤ |x i| - 3 * h) (hl : ∀ l ≠ i, |w l| ≤ |x l| ∨ (|w l| ≤ |x l| + h ∧ |x l| + h ≤ |x i| - 3 * h)) :
    G x ≤ G w := by
  classical
  have all : ∀ s : Finset (Fin 4), (∀ l ∈ s, l ≠ i ∧ |x l| + h ≤ |x i| - 3 * h) → G x ≤ G (fun j => if j = i then |x i| - #s * h else if j ∈ s then |x j| + h else |x j|) := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; exact le_of_eq (M.congr fun j => by split_ifs with a <;> simp_all)
    | insert l s hls ih =>
      intro H
      have c : #s + 1 ≤ 3 := by
        rw [← card_insert_of_notMem hls]
        refine (card_le_card (t := univ.erase i) fun j hj => mem_erase.2 ⟨(H j hj).1, mem_univ _⟩).trans ?_
        rw [card_erase_of_mem (mem_univ _)]; simp
      have li := H l (mem_insert_self _ _)
      have ch : ((#s : ℤ) + 1) * h ≤ 3 * h := mul_le_mul_of_nonneg_right (by exact_mod_cast c) h0
      have p : 0 ≤ |x i| - #s * h := by have := abs_nonneg (x l); nlinarith
      refine (ih fun j hj => H j (mem_insert_of_mem hj)).trans ((M.tr li.1.symm _ h0 ?_).trans (le_of_eq (M.congr fun j => ?_)))
      · simp only [ite_true, li.1, hls, ite_false, abs_abs]
        rw [abs_of_nonneg p]; nlinarith [li.2]
      · simp only [ite_true, li.1, hls, ite_false, abs_abs, abs_of_nonneg p, mem_insert]
        by_cases a : j = i
        · simp only [a, ite_true]; rw [card_insert_of_notMem hls]; push_cast; ring_nf
        · by_cases b : j = l
          · simp only [b, li.1, ite_false, ite_true, true_or]
          · simp only [a, b, ite_false, false_or, abs_abs]
  set s : Finset (Fin 4) := univ.filter fun l => l ≠ i ∧ ¬|w l| ≤ |x l| with hs
  have sp : ∀ l ∈ s, l ≠ i ∧ |x l| + h ≤ |x i| - 3 * h := fun l k => by
    obtain ⟨_, a, b⟩ := mem_filter.1 k
    exact ⟨a, ((hl l a).resolve_left b).2⟩
  have c : (#s : ℤ) ≤ 3 := by
    have : #s ≤ 3 := (card_le_card (t := univ.erase i) fun j hj => mem_erase.2 ⟨(sp j hj).1, mem_univ _⟩).trans (by rw [card_erase_of_mem (mem_univ _)]; simp)
    exact_mod_cast this
  refine (all s sp).trans (M.mono _ _ fun j => ?_)
  have ch : (#s : ℤ) * h ≤ 3 * h := mul_le_mul_of_nonneg_right c h0
  by_cases a : j = i
  · subst a; simp only [ite_true]; exact (by omega : |w j| ≤ |x j| - #s * h).trans (le_abs_self _)
  · simp only [a, ite_false]
    split_ifs with b
    · exact ((hl j a).resolve_left (mem_filter.1 b).2.2).1.trans (le_abs_self _)
    · rw [abs_abs]
      by_contra k
      exact b (mem_filter.2 ⟨mem_univ _, a, k⟩)

/-- The comparison in units of `M`. -/
lemma Mon.shift' {x w : Z4} {i : Fin 4} {m : ℕ} (α β : Fin 4 → ℝ) (hx : ∀ l, |(|(x l : ℝ)| - m * α l)| ≤ 2 * m) (hw : ∀ l, |(|(w l : ℝ)| - m * β l)| ≤ 2 * m)
    (hi : β i + 16 ≤ α i) (hl : ∀ l ≠ i, β l + 4 ≤ α l ∨ (β l ≤ α l ∧ α l + 20 ≤ α i)) : G x ≤ G w := by
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine M.shift (i := i) (h := 4 * m) (by positivity) ?_ fun l li => (hl l li).imp (fun k => ?_) fun k => ⟨?_, ?_⟩
  · have a := abs_le.1 (hx i); have b := abs_le.1 (hw i)
    have := mul_le_mul_of_nonneg_left hi m0
    have : (|w i| : ℝ) ≤ |(x i : ℝ)| - 3 * (4 * m) := by linarith
    exact_mod_cast this
  · have a := abs_le.1 (hx l); have b := abs_le.1 (hw l)
    have := mul_le_mul_of_nonneg_left k m0
    have : (|w l| : ℝ) ≤ |(x l : ℝ)| := by linarith
    exact_mod_cast this
  · have a := abs_le.1 (hx l); have b := abs_le.1 (hw l)
    have := mul_le_mul_of_nonneg_left k.1 m0
    have : (|w l| : ℝ) ≤ |(x l : ℝ)| + 4 * m := by linarith
    exact_mod_cast this
  · have a := abs_le.1 (hx l); have b := abs_le.1 (hx i)
    have := mul_le_mul_of_nonneg_left k.2 m0
    have : (|x l| : ℝ) + 4 * m ≤ |(x i : ℝ)| - 3 * (4 * m) := by linarith
    exact_mod_cast this

end mon

/-! ### The kernel -/

lemma IK_between {k : Fin 4 → ℝ} {a b : ℝ} (a0 : 0 < a) (h : ∀ w : Fin 4 → ℝ, (∀ j, |w j| ≤ 1) → a ≤ ∑ j, (w j + k j) ^ 2 ∧ ∑ j, (w j + k j) ^ 2 ≤ b) :
    1 / (4 * Real.pi ^ 2 * b) ≤ IK k ∧ IK k ≤ 1 / (4 * Real.pi ^ 2 * a) := by
  have pi0 := Real.pi_pos
  have b0 : 0 < b := by have := h (fun _ => 0) fun _ => by simp
                        linarith [this.1, this.2]
  have ae : ∀ᵐ z ∂(U4.prod U4), ∀ j, |z.1 j - z.2 j| ≤ 1 := by
    have o : ∀ᵐ y ∂U4, ∀ j, y j ∈ Set.Ioc (0 : ℝ) 1 := by
      refine ae_all_iff.2 fun j => ?_
      exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 4 => u01) j).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := U4) (ν := U4)).ae o, (Measure.quasiMeasurePreserving_snd (μ := U4) (ν := U4)).ae o] with z h1 h2 j
    exact abs_le.2 ⟨by linarith [(h1 j).1, (h2 j).2], by linarith [(h1 j).2, (h2 j).1]⟩
  have pr : IsProbabilityMeasure u01 := ⟨by simp⟩
  have one : ∀ c : ℝ≥0∞, ∫⁻ _, c ∂(U4.prod U4) = c := fun c => by rw [lintegral_const, measure_univ, mul_one]
  constructor
  · rw [← ENNReal.ofReal_le_ofReal_iff (IK_nonneg _), kern_eq, ← one (ENNReal.ofReal _)]
    refine lintegral_mono_ae (ae.mono fun z hz => ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨h1, h2⟩ := h (fun j => z.1 j - z.2 j) hz
    exact one_div_le_one_div_of_le (mul_pos (by positivity) (a0.trans_le h1)) (mul_le_mul_of_nonneg_left h2 (by positivity))
  · rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), kern_eq, ← one (ENNReal.ofReal (1 / (4 * Real.pi ^ 2 * a)))]
    refine lintegral_mono_ae (ae.mono fun z hz => ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨h1, h2⟩ := h (fun j => z.1 j - z.2 j) hz
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h1 (by positivity))

lemma IK_lim {v : Fin 4 → ℝ} (v0 : v ≠ 0) {k : ℕ → Z4} (hk : ∀ m j, |(k m j : ℝ) - m * v j| ≤ 1) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * IK fun j => k m j) atTop (𝓝 (1 / (4 * Real.pi ^ 2 * ∑ j, v j ^ 2))) := by
  have pi0 := Real.pi_pos
  set s := ∑ j, v j ^ 2 with hs
  set T := ∑ j, |v j| with hT
  have s0 : 0 < s := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 v0
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, by have : v j ≠ 0 := hj; positivity⟩
  have T0 : 0 ≤ T := sum_nonneg fun _ _ => abs_nonneg _
  have inv : Tendsto (fun m : ℕ => (1 : ℝ) / m) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have la : Tendsto (fun m : ℕ => 1 / (4 * Real.pi ^ 2 * (s - 4 * T * (1 / m)))) atTop (𝓝 (1 / (4 * Real.pi ^ 2 * s))) := by
    have := ((inv.const_mul (4 * T)).const_sub s).const_mul (4 * Real.pi ^ 2)
    rw [mul_zero, sub_zero] at this
    exact tendsto_const_nhds.div this (by positivity)
  have lb : Tendsto (fun m : ℕ => 1 / (4 * Real.pi ^ 2 * (s + 4 * T * (1 / m) + 16 * (1 / m) ^ 2))) atTop (𝓝 (1 / (4 * Real.pi ^ 2 * s))) := by
    have := (((inv.const_mul (4 * T)).const_add s).add ((inv.pow 2).const_mul 16)).const_mul (4 * Real.pi ^ 2)
    rw [mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero] at this
    exact tendsto_const_nhds.div this (by positivity)
  have pos : ∀ᶠ m : ℕ in atTop, 0 < s - 4 * T * (1 / m) := by
    have := (inv.const_mul (4 * T)).const_sub s
    rw [mul_zero, sub_zero] at this
    exact this.eventually_const_lt s0
  have key : ∀ᶠ m : ℕ in atTop, 1 / (4 * Real.pi ^ 2 * (s + 4 * T * (1 / m) + 16 * (1 / m) ^ 2)) ≤ (m : ℝ) ^ 2 * IK (fun j => k m j) ∧
      (m : ℝ) ^ 2 * IK (fun j => k m j) ≤ 1 / (4 * Real.pi ^ 2 * (s - 4 * T * (1 / m))) := by
    filter_upwards [pos, eventually_ge_atTop 1] with m hm m1
    have m0 : (0 : ℝ) < m := by exact_mod_cast m1
    have e1 : (m : ℝ) ^ 2 * (s - 4 * T * (1 / m)) = m ^ 2 * s - 4 * m * T := by field_simp
    have e2 : (m : ℝ) ^ 2 * (s + 4 * T * (1 / m) + 16 * (1 / m) ^ 2) = m ^ 2 * s + 4 * m * T + 16 := by field_simp
    have I := IK_between (k := fun j => (k m j : ℝ)) (a := m ^ 2 * (s - 4 * T * (1 / m))) (b := m ^ 2 * (s + 4 * T * (1 / m) + 16 * (1 / m) ^ 2)) (by positivity) fun w hw => by
      have c : ∀ j, m ^ 2 * v j ^ 2 - 4 * m * |v j| ≤ (w j + k m j) ^ 2 ∧ (w j + k m j) ^ 2 ≤ m ^ 2 * v j ^ 2 + 4 * m * |v j| + 4 := fun j => by
        set e := w j + k m j - m * v j with he
        have e2 : |e| ≤ 2 := by
          have : e = w j + (k m j - m * v j) := by rw [he]; ring
          rw [this]; exact (abs_add_le _ _).trans (by linarith [hw j, hk m j])
        have r : w j + k m j = m * v j + e := by rw [he]; ring
        have p : |v j * e| ≤ |v j| * 2 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
        have p1 := abs_le.1 p
        have q : e ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg e]
        have r1 := mul_le_mul_of_nonneg_left p1.1 m0.le
        have r2 := mul_le_mul_of_nonneg_left p1.2 m0.le
        rw [r]
        constructor <;> nlinarith [sq_nonneg e]
      rw [e1, e2]
      constructor
      · refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ => (c j).1)
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
      · refine (sum_le_sum fun j _ => (c j).2).trans (le_of_eq ?_)
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, show ∑ _j : Fin 4, (4 : ℝ) = 16 by norm_num]
    have sc : ∀ y : ℝ, (m : ℝ) ^ 2 * (1 / (4 * Real.pi ^ 2 * (m ^ 2 * y))) = 1 / (4 * Real.pi ^ 2 * y) := fun y => by
      rw [show 4 * Real.pi ^ 2 * ((m : ℝ) ^ 2 * y) = m ^ 2 * (4 * Real.pi ^ 2 * y) by ring, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, one_div]
    exact ⟨(sc _).symm.le.trans (mul_le_mul_of_nonneg_left I.1 (by positivity)), (mul_le_mul_of_nonneg_left I.2 (by positivity)).trans (sc _).le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lb la (key.mono fun _ h => h.1) (key.mono fun _ h => h.2)

/-! ### The limit at a point -/

lemma near_int (v : Fin 4 → ℝ) (m : ℕ) (j : Fin 4) : |((⌊(m : ℝ) * v j⌋ : ℤ) : ℝ) - m * v j| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [Int.floor_le ((m : ℝ) * v j), Int.lt_floor_add_one ((m : ℝ) * v j)]

lemma BB_low {S : Z4 → ℝ} {c : ℝ} {M : ℕ} {k : Z4} (h : ∀ w : Z4, (∀ j, |w j - M * k j| ≤ M) → c ≤ S w) : (M : ℝ) ^ 8 * c ≤ BB S M k := by
  unfold BB
  calc (M : ℝ) ^ 8 * c = ∑ y ∈ cube 4 M, ∑ z ∈ cube 4 M, c := by simp only [sum_const, card_cube, nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := sum_le_sum fun y hy => sum_le_sum fun z hz => h _ fun j => by
        have p := mem_Ico.1 (Fintype.mem_piFinset.1 hy j)
        have q := mem_Ico.1 (Fintype.mem_piFinset.1 hz j)
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [abs_le]; constructor <;> linarith [p.1, p.2, q.1, q.2]

lemma BB_up {S : Z4 → ℝ} {c : ℝ} {M : ℕ} {k : Z4} (h : ∀ w : Z4, (∀ j, |w j - M * k j| ≤ M) → S w ≤ c) : BB S M k ≤ (M : ℝ) ^ 8 * c := by
  have := BB_low (S := fun x => -S x) (c := -c) (M := M) (k := k) fun w hw => neg_le_neg (h w hw)
  unfold BB at this ⊢
  simp only [sum_neg_distrib] at this
  linarith

/-- **The limit at a point**, for functions that may change with `n`. -/
theorem point_limS {S : ℕ → Z4 → ℝ} (Mo : ∀ n, Mon (S n)) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {N : ℕ → ℝ} (N0 : ∀ n, 0 < N n)
    (hb : ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB (S n) (L n / m) k / N n) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)))
    {x : ℕ → Z4} {u : Fin 4 → ℝ} (u0 : u ≠ 0) (hx : ∀ j, Tendsto (fun n => (x n j : ℝ) / L n) atTop (𝓝 (u j))) :
    Tendsto (fun n => S n (x n) * (L n : ℝ) ^ 8 / N n) atTop (𝓝 (1 / (4 * Real.pi ^ 2 * ∑ j, u j ^ 2))) := by
  have pi0 := Real.pi_pos
  obtain ⟨i, hi⟩ := Function.ne_iff.1 u0
  have ui : 0 < |u i| := abs_pos.2 hi
  set s := ∑ j, u j ^ 2 with hs
  -- the position of `x n` in units of `M = L / m`
  have loc : ∀ m : ℕ, 1 ≤ m → ∀ᶠ n in atTop, ∀ j, |(|(x n j : ℝ)| - ((L n / m : ℕ) : ℝ) * (m * |u j|))| ≤ 2 * ((L n / m : ℕ) : ℝ) := fun m m1 => by
    have m0 : (0 : ℝ) < m := by exact_mod_cast m1
    refine eventually_all.2 fun j => ?_
    have a := (((hx j).sub_const (u j)).abs)
    rw [sub_self, abs_zero] at a
    filter_upwards [a.eventually_lt_const (by positivity : 0 < 1 / (2 * (m : ℝ))), hL.eventually_ge_atTop m, hL.eventually_ge_atTop (m * ⌈m * |u j|⌉₊)] with n h1 h2 h3
    have L0 : (0 : ℝ) < L n := by exact_mod_cast (by omega : 0 < L n)
    set M := L n / m with hM
    have M1 : 1 ≤ M := (Nat.one_le_div_iff (by omega)).2 h2
    have M2 : ⌈m * |u j|⌉₊ ≤ M := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact h3)
    have M3 : m * |u j| ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast M2)
    have d1 : (M : ℝ) * m ≤ L n := by exact_mod_cast Nat.div_mul_le_self _ _
    have d2 : (L n : ℝ) < M * m + m := by exact_mod_cast Nat.lt_div_mul_add (by omega)
    have M1' : (1 : ℝ) ≤ M := by exact_mod_cast M1
    have h4 : |(x n j : ℝ) - L n * u j| ≤ M := by
      have e : (x n j : ℝ) - L n * u j = L n * (x n j / L n - u j) := by field_simp
      rw [e, abs_mul, abs_of_pos L0]
      calc (L n : ℝ) * |(x n j : ℝ) / L n - u j| ≤ L n * (1 / (2 * m)) := mul_le_mul_of_nonneg_left h1.le L0.le
        _ ≤ (2 * (M * m)) * (1 / (2 * m)) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = M := by field_simp
    have h5 := (abs_abs_sub_abs_le (x n j : ℝ) (L n * u j)).trans h4
    rw [abs_mul, abs_of_pos L0] at h5
    have u' := abs_nonneg (u j)
    have h6 : |(L n : ℝ) * |u j| - M * (m * |u j|)| ≤ M := by
      rw [abs_le]; constructor <;> nlinarith
    calc _ = |(|(x n j : ℝ)| - L n * |u j|) + (L n * |u j| - M * (m * |u j|))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  -- a cube around `M m c u`
  have box : ∀ (m : ℕ) (c : ℝ), 0 ≤ c → ∀ (M : ℕ) (w : Z4), (∀ j, |w j - M * ⌊(m : ℝ) * (c * u j)⌋| ≤ (M : ℤ)) → ∀ j, |(|(w j : ℝ)| - M * (c * (m * |u j|)))| ≤ 2 * M := fun m c c0 M w hw j => by
    have h1 : |(w j : ℝ) - M * (⌊(m : ℝ) * (c * u j)⌋ : ℤ)| ≤ M := by exact_mod_cast hw j
    have h2 := near_int (fun j => c * u j) m j
    have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have h3 : |(M : ℝ) * (⌊(m : ℝ) * (c * u j)⌋ : ℤ) - M * (m * (c * u j))| ≤ M := by
      rw [← mul_sub, abs_mul, abs_of_nonneg M0]; exact mul_le_of_le_one_right M0 h2
    have h4 : |(w j : ℝ) - M * (m * (c * u j))| ≤ 2 * M := by
      refine (abs_sub_le _ _ _).trans (by linarith [h1, h3])
    have e : (M : ℝ) * (c * (m * |u j|)) = |(M : ℝ) * (m * (c * u j))| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg M0, abs_of_nonneg c0, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]; ring
    rw [e]
    exact (abs_abs_sub_abs_le _ _).trans h4
  have ne : ∀ c : ℝ, 0 < c → (fun j => c * u j) ≠ 0 := fun c c0 h => hi (by have := congrFun h i; simpa [c0.ne'] using this)
  have lim : ∀ c : ℝ, 0 < c → Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * IK fun j => (⌊(m : ℝ) * (c * u j)⌋ : ℤ)) atTop (𝓝 (1 / (4 * Real.pi ^ 2 * (c ^ 2 * s)))) := fun c c0 => by
    have := IK_lim (ne c c0) (k := fun m j => ⌊(m : ℝ) * (c * u j)⌋) fun m j => near_int (fun j => c * u j) m j
    simp only [mul_pow, ← mul_sum] at this
    exact this
  have cl : Tendsto (fun c : ℝ => 1 / (4 * Real.pi ^ 2 * (c ^ 2 * s))) (𝓝 1) (𝓝 (1 / (4 * Real.pi ^ 2 * s))) := by
    have s0 : 0 < s := sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, by have : u i ≠ 0 := hi; positivity⟩
    have h : Tendsto (fun c : ℝ => 4 * Real.pi ^ 2 * (c ^ 2 * s)) (𝓝 1) (𝓝 (4 * Real.pi ^ 2 * s)) := by
      have := (((tendsto_id (α := ℝ) (x := 𝓝 1)).pow 2).mul_const s).const_mul (4 * Real.pi ^ 2)
      rwa [one_pow, one_mul] at this
    exact tendsto_const_nhds.div h (by positivity)
  -- the scaled averages
  have sc : ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => (L n : ℝ) ^ 8 / ((L n / m : ℕ) : ℝ) ^ 8 * (BB (S n) (L n / m) k / N n)) atTop (𝓝 ((m : ℝ) ^ 2 * IK fun j => k j)) := fun m m1 k => by
    have m0 : (0 : ℝ) < m := by exact_mod_cast m1
    have q : Tendsto (fun n => (L n : ℝ) / ((L n / m : ℕ) : ℝ)) atTop (𝓝 m) := by
      have Ml : Tendsto (fun n => ((L n / m : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ((Nat.tendsto_div_const_atTop (by omega)).comp hL)
      have up : Tendsto (fun n => (m : ℝ) + m / ((L n / m : ℕ) : ℝ)) atTop (𝓝 (m + 0)) := (tendsto_const_nhds.div_atTop Ml).const_add _
      rw [add_zero] at up
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_ <;> filter_upwards [Ml.eventually_gt_atTop 0] with n hn
      · rw [le_div_iff₀ hn, mul_comm]; exact_mod_cast Nat.div_mul_le_self _ _
      · rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne', mul_comm (m : ℝ)]
        have : L n < L n / m * m + m := Nat.lt_div_mul_add (by omega)
        exact_mod_cast this.le
    have := (q.pow 8).mul (hb m m1 k)
    have e : (m : ℝ) ^ 8 * (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j) = m ^ 2 * IK fun j => k j := by field_simp
    rw [e] at this
    exact this.congr fun n => by rw [div_pow]
  have big : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, 24 ≤ δ * (m * |u i|) := fun δ d0 => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (24 / (δ * |u i|))] with m hm
    rw [div_le_iff₀ (by positivity)] at hm; linarith
  have Mp : ∀ m : ℕ, 1 ≤ m → ∀ᶠ n in atTop, 0 < ((L n / m : ℕ) : ℝ) := fun m m1 => by
    filter_upwards [hL.eventually_ge_atTop m] with n hn
    exact_mod_cast Nat.div_pos hn (by omega)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- the lower bound: cubes farther away
    obtain ⟨c, hc, c1, c2⟩ : ∃ c : ℝ, a < 1 / (4 * Real.pi ^ 2 * (c ^ 2 * s)) ∧ 1 < c ∧ c < 2 := by
      have e := (cl.eventually_const_lt ha).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 1))
      exact (e.and (Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2))).exists
    obtain ⟨m, h1, h2, m1⟩ := (((lim c (by linarith)).eventually_const_lt hc).and ((big (c - 1) (by linarith)).and (eventually_ge_atTop 1))).exists
    filter_upwards [(sc m m1 _).eventually_const_lt h1, loc m m1, Mp m m1] with n hn hl M0
    refine hn.trans_le ?_
    have b := BB_up (S := S n) (c := S n (x n)) (M := L n / m) (k := fun j => ⌊(m : ℝ) * (c * u j)⌋) fun w hw => by
      refine (Mo n).shift' (i := i) _ _ (box m c (by linarith) _ w hw) hl (by nlinarith) fun l _ => ?_
      have ul : 0 ≤ (m : ℝ) * |u l| := by positivity
      by_cases k : 4 ≤ (c - 1) * (m * |u l|)
      · left; linarith
      · right; constructor <;> nlinarith
    have Lp : 0 ≤ (L n : ℝ) ^ 8 := by positivity
    calc _ ≤ (L n : ℝ) ^ 8 / ((L n / m : ℕ) : ℝ) ^ 8 * (((L n / m : ℕ) : ℝ) ^ 8 * S n (x n) / N n) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b (N0 n).le) (by positivity)
      _ = _ := by have := (N0 n).ne'; field_simp
  · obtain ⟨c, hc, c1, c2⟩ : ∃ c : ℝ, 1 / (4 * Real.pi ^ 2 * (c ^ 2 * s)) < a ∧ 1 / 2 < c ∧ c < 1 := by
      have e := (cl.eventually_lt_const ha).filter_mono (nhdsWithin_le_nhds (s := Set.Iio 1))
      exact (e.and (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))).exists
    obtain ⟨m, h1, h2, m1⟩ := (((lim c (by linarith)).eventually_lt_const hc).and ((big (1 - c) (by linarith)).and (eventually_ge_atTop 1))).exists
    filter_upwards [(sc m m1 _).eventually_lt_const h1, loc m m1, Mp m m1] with n hn hl M0
    refine lt_of_le_of_lt ?_ hn
    have b := BB_low (S := S n) (c := S n (x n)) (M := L n / m) (k := fun j => ⌊(m : ℝ) * (c * u j)⌋) fun w hw => by
      refine (Mo n).shift' (i := i) _ _ hl (box m c (by linarith) _ w hw) (by nlinarith) fun l _ => ?_
      have ul : 0 ≤ (m : ℝ) * |u l| := by positivity
      by_cases k : 4 ≤ (1 - c) * (m * |u l|)
      · left; linarith
      · right; constructor <;> nlinarith
    calc _ = (L n : ℝ) ^ 8 / ((L n / m : ℕ) : ℝ) ^ 8 * (((L n / m : ℕ) : ℝ) ^ 8 * S n (x n) / N n) := by have := (N0 n).ne'; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b (N0 n).le) (by positivity)

/-- **The limit at a point.** -/
theorem point_lim {S : Z4 → ℝ} (Mo : Mon S) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {N : ℕ → ℝ} (N0 : ∀ n, 0 < N n)
    (hb : ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB S (L n / m) k / N n) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)))
    {x : ℕ → Z4} {u : Fin 4 → ℝ} (u0 : u ≠ 0) (hx : ∀ j, Tendsto (fun n => (x n j : ℝ) / L n) atTop (𝓝 (u j))) :
    Tendsto (fun n => S (x n) * (L n : ℝ) ^ 8 / N n) atTop (𝓝 (1 / (4 * Real.pi ^ 2 * ∑ j, u j ^ 2))) :=
  point_limS (S := fun _ => S) (fun _ => Mo) hL N0 hb u0 hx

end DSTriviality.Flat
