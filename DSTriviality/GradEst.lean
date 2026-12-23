import DSTriviality.FlatMMS

/-!
# The gradient estimate

`Mon G` lists the monotonicity and convexity properties of the two-point function that follow from reflection positivity, without any condition of
summability.  `Mon.grad` is the gradient estimate of Aizenman and Duminil-Copin, Proposition 5.9: neighbours `v`, `z` satisfy
`|G z - G v| ≤ (16K/n) G v` if `n = ‖v‖_∞ ≥ 4` and `G(⌊n/2⌋ e_0) ≤ K G v`.  The original has a factor `log K` in place of `K`.
-/

open Finset

namespace DSTriviality.Flat

open Current

/-- Monotonicity and convexity. -/
structure Mon (G : Z4 → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ G x
  mono : ∀ x y : Z4, (∀ i, |x i| ≤ |y i|) → G y ≤ G x
  perm : ∀ (σ : Equiv.Perm (Fin 4)) x, G (fun i => x (σ i)) = G x
  diag : ∀ (i j : Fin 4) (L : ℤ) (z : Z4), i ≠ j → 0 ≤ L → z i + z j < L → G (dg i j L z) ≤ G z
  conv : ∀ (y : Fin 3 → ℤ) (n : ℕ), 0 ≤ (G (Fin.cons (n : ℤ) 0) + G (Fin.cons (n : ℤ) y)) - 2 * (G (Fin.cons (n + 1 : ℤ) 0) + G (Fin.cons (n + 1 : ℤ) y))
    + (G (Fin.cons (n + 2 : ℤ) 0) + G (Fin.cons (n + 2 : ℤ) y))

/-- A decreasing, nonnegative and convex sequence. -/
lemma conv_step {w : ℕ → ℝ} (nn : ∀ n, 0 ≤ w n) (cv : ∀ n, 0 ≤ w n - 2 * w (n + 1) + w (n + 2)) (m N : ℕ) :
    N * (w (m + N) - w (m + N + 1)) ≤ w m := by
  have a : ∀ k j, w (k + j) - w (k + j + 1) ≤ w k - w (k + 1) := fun k j => by
    induction j with
    | zero => simp
    | succ j ih => have := cv (k + j); rw [← add_assoc]; linarith
  have b : ∀ N k, N * (w (m + k + N) - w (m + k + N + 1)) ≤ w (m + k) - w (m + k + N) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      intro k
      have h1 := ih k
      have h2 := a (m + k + N) 1
      have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) N)
      rw [← add_assoc]
      push_cast
      linarith
  have := b N 0
  simp only [add_zero] at this
  linarith [nn (m + N)]

variable {G : Z4 → ℝ} (M : Mon G)
include M

lemma Mon.congr {x y : Z4} (h : ∀ i, |x i| = |y i|) : G x = G y := le_antisymm (M.mono _ _ fun i => (h i).ge) (M.mono _ _ fun i => (h i).le)

/-- A site can be moved to one with `x_0 = ‖x‖_∞`. -/
lemma Mon.normal (v : Z4) : ∃ σ : Equiv.Perm (Fin 4), (v (σ 0)).natAbs = nrm v := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_sup (univ : Finset (Fin 4)) univ_nonempty fun i => (v i).natAbs
  exact ⟨Equiv.swap 0 i, by rw [Equiv.swap_apply_left]; exact h.symm⟩

/-- The value at a neighbour lies between two values on the same line in the first direction. -/
lemma Mon.sand {n : ℤ} {y : Fin 3 → ℤ} (h1 : 1 ≤ n) (hy : ∀ i, |y i| ≤ n) {z : Z4} (hz : Spin.nn (Fin.cons n y : Z4) z) :
    G (Fin.cons (n + 1) y) ≤ G z ∧ G z ≤ G (Fin.cons (n - 1) y) := by
  obtain ⟨m, h, r⟩ := hz
  by_cases hm : m = 0
  · subst hm
    simp only [Fin.cons_zero] at h
    have : ∀ l : Fin 3, y l = z l.succ := fun l => by have := r l.succ (Fin.succ_ne_zero l); simpa using this
    constructor
    · refine M.mono _ _ fun i => Fin.cases ?_ (fun l => ?_) i
      · simp only [Fin.cons_zero]; rw [abs_of_nonneg (a := n + 1) (by omega), abs_le]; omega
      · simp only [Fin.cons_succ]; rw [this]
    · refine M.mono _ _ fun i => Fin.cases ?_ (fun l => ?_) i
      · simp only [Fin.cons_zero]; rw [abs_of_nonneg (a := n - 1) (by omega)]; exact le_trans (by omega) (le_abs_self _)
      · simp only [Fin.cons_succ]; rw [this]
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hm
    have z0 : z 0 = n := by have := r 0 (Ne.symm hm); simpa using this.symm
    have zo : ∀ l, l ≠ j → z l.succ = y l := fun l hl => by have := r l.succ (fun k => hl (Fin.succ_injective _ k)); simpa using this.symm
    simp only [Fin.cons_succ] at h
    have bj := hy j
    have hj : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
    constructor
    · by_cases k : |z j.succ| ≤ |y j|
      · refine M.mono _ _ fun i => Fin.cases ?_ (fun l => ?_) i
        · simp only [Fin.cons_zero]; rw [z0, abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
        · simp only [Fin.cons_succ]
          by_cases hl : l = j
          · subst hl; exact k
          · rw [zo l hl]
      · -- the diagonal reflection
        have e : |z j.succ| = |y j| + 1 := by rcases abs_cases (y j) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (z j.succ) with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
        have d := M.diag 0 j.succ (n - |y j|) (fun i => if i = 0 then n else if i = j.succ then -(|y j| + 1) else z i) hj (by omega) (by simp [hj.symm]; omega)
        refine le_trans (le_of_eq (M.congr fun i => ?_)) (d.trans (le_of_eq (M.congr fun i => ?_)))
        · refine Fin.cases ?_ (fun l => ?_) i
          · rw [dg_i hj]; simp [hj.symm]; congr 1; ring
          · by_cases hl : l = j
            · subst hl; rw [dg_j hj]; simp
            · rw [dg_o _ (Fin.succ_ne_zero l) (fun k => hl (Fin.succ_injective _ k))]
              simp [hl, zo l hl]
        · split_ifs with a b
          · subst a; rw [z0]
          · subst b; rw [e, abs_neg, abs_of_nonneg (by positivity)]
          · rfl
    · by_cases k : |y j| ≤ |z j.succ|
      · refine M.mono _ _ fun i => Fin.cases ?_ (fun l => ?_) i
        · simp only [Fin.cons_zero]; rw [z0, abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
        · simp only [Fin.cons_succ]
          by_cases hl : l = j
          · subst hl; exact k
          · rw [zo l hl]
      · have e : |z j.succ| = |y j| - 1 := by rcases abs_cases (y j) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (z j.succ) with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
        have d := M.diag 0 j.succ (n - |y j|) (fun i => if i = 0 then n - 1 else if i = j.succ then -|y j| else z i) hj (by omega) (by simp [hj.symm])
        refine le_trans (le_of_eq (M.congr fun i => ?_)) (d.trans (le_of_eq (M.congr fun i => ?_)))
        · refine Fin.cases ?_ (fun l => ?_) i
          · rw [dg_i hj, z0]; simp [hj.symm]
          · by_cases hl : l = j
            · subst hl; rw [dg_j hj, e]; simp only [ite_true]
              rw [show n - |y l| - (n - 1) = -(|y l| - 1) by ring, abs_neg, abs_of_nonneg (a := |y l| - 1) (by rw [← e]; exact abs_nonneg _)]
            · rw [dg_o _ (Fin.succ_ne_zero l) (fun k => hl (Fin.succ_injective _ k))]
              simp [hl]
        · refine Fin.cases ?_ (fun l => ?_) i
          · simp
          · by_cases hl : l = j
            · subst hl; simp
            · simp [hl, zo l hl]

/-- **The gradient estimate.** -/
theorem Mon.grad {v z : Z4} (hv : 4 ≤ nrm v) {K : ℝ} (hK : G (Fin.cons ((nrm v / 2 : ℕ) : ℤ) 0) ≤ K * G v) (hz : Spin.nn v z) :
    |G z - G v| ≤ 16 * K / nrm v * G v := by
  set n := nrm v with hn
  obtain ⟨σ, hσ⟩ := M.normal v
  -- the site with the largest coordinate in the first place, and positive
  set y : Fin 3 → ℤ := fun l => v (σ l.succ) with hy
  have base : ∀ (v z : Z4), (v (σ 0) = nrm v) → nrm v = n → Spin.nn v z → G (Fin.cons ((n + 1 : ℕ) : ℤ) fun l => v (σ l.succ)) ≤ G z ∧ G z ≤ G (Fin.cons ((n - 1 : ℕ) : ℤ) fun l => v (σ l.succ)) := fun v z h0 h1 hz => by
    have e : (fun i => v (σ i)) = (Fin.cons (n : ℤ) fun l => v (σ l.succ) : Z4) := by
      ext i; refine Fin.cases ?_ (fun l => ?_) i
      · simp only [Fin.cons_zero]; rw [h0, h1]
      · simp only [Fin.cons_succ]
    have nz : Spin.nn (fun i => v (σ i)) fun i => z (σ i) := by
      obtain ⟨m, h, r⟩ := hz
      exact ⟨σ.symm m, by simpa using h, fun l hl => r _ fun k => hl (by rw [← k, σ.symm_apply_apply])⟩
    rw [e] at nz
    have := M.sand (n := n) (by omega) (fun i => by have := nrm_le.1 (h1.le) (σ i.succ); rw [Int.abs_eq_natAbs]; exact_mod_cast this) nz
    rw [M.perm σ z] at this
    rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have main : G (Fin.cons ((n + 1 : ℕ) : ℤ) y) ≤ G z ∧ G z ≤ G (Fin.cons ((n - 1 : ℕ) : ℤ) y) := by
    rcases Int.natAbs_eq (v (σ 0)) with s | s
    · exact base v z (by rw [s, hσ]) rfl hz
    · -- reflect
      have f : ∀ x : Z4, G (Spin.refl (σ 0) 0 x) = G x := fun x => M.congr fun i => by
        by_cases h : i = σ 0
        · rw [h, Spin.refl_same, zero_sub, abs_neg]
        · rw [Spin.refl_other h]
      have nr : nrm (Spin.refl (σ 0) 0 v) = n := by
        rw [hn]; unfold nrm; congr 1; ext i
        by_cases h : i = σ 0
        · rw [h, Spin.refl_same, zero_sub, Int.natAbs_neg]
        · rw [Spin.refl_other h]
      have := base (Spin.refl (σ 0) 0 v) (Spin.refl (σ 0) 0 z) (by rw [Spin.refl_same, nr, s, hσ]; ring) nr (Spin.nn_refl _ _ _ _ hz)
      rw [f] at this
      have e : (fun l : Fin 3 => Spin.refl (σ 0) 0 v (σ l.succ)) = y := by
        ext l; rw [Spin.refl_other fun k => Fin.succ_ne_zero l (σ.injective k)]
      rwa [e] at this
  have gv : G v = G (Fin.cons (n : ℤ) y) := by
    rw [← M.perm σ v]
    refine M.congr fun i => Fin.cases ?_ (fun l => ?_) i
    · simp only [Fin.cons_zero]; rw [Int.abs_eq_natAbs, hσ, Nat.abs_cast]
    · simp only [Fin.cons_succ]; rfl
  -- convexity
  set w : ℕ → ℝ := fun k => G (Fin.cons (k : ℤ) 0) + G (Fin.cons (k : ℤ) y) with hw
  have cv : ∀ k, 0 ≤ w k - 2 * w (k + 1) + w (k + 2) := fun k => by have := M.conv y k; simp only [hw]; push_cast; exact this
  have nn : ∀ k, 0 ≤ w k := fun k => add_nonneg (M.nonneg _) (M.nonneg _)
  have dec : ∀ (y : Fin 3 → ℤ) (a b : ℕ), a ≤ b → G (Fin.cons (b : ℤ) y) ≤ G (Fin.cons (a : ℤ) y) := fun y a b h => M.mono _ _ fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simp only [Fin.cons_zero, Nat.abs_cast]; exact_mod_cast h
    · simp only [Fin.cons_succ]; exact le_rfl
  set m := n / 2 with hm
  set N := n - 1 - m with hN
  have mN : m + N = n - 1 := by omega
  have c1 := conv_step nn cv m N
  rw [mN, show n - 1 + 1 = n by omega] at c1
  have c2 := cv (n - 1)
  rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at c2
  have wm : w m ≤ 2 * (K * G v) := by
    have : G (Fin.cons (m : ℤ) y) ≤ G (Fin.cons (m : ℤ) 0) := M.mono _ _ fun i => by
      refine Fin.cases ?_ (fun l => ?_) i
      · simp only [Fin.cons_zero]; exact le_rfl
      · simp only [Fin.cons_succ, Pi.zero_apply, abs_zero]; exact abs_nonneg _
    simp only [hw]; linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have N4 : (n : ℝ) ≤ 4 * N := by exact_mod_cast (by omega : n ≤ 4 * N)
  have D0 : 0 ≤ w (n - 1) - w n := by
    have := dec y (n - 1) n (by omega); have := dec 0 (n - 1) n (by omega); simp only [hw]; linarith
  have key : G (Fin.cons ((n - 1 : ℕ) : ℤ) y) - G (Fin.cons ((n + 1 : ℕ) : ℤ) y) ≤ 16 * K / n * G v := by
    have u := dec 0 (n - 1) (n + 1) (by omega)
    have t : G (Fin.cons ((n - 1 : ℕ) : ℤ) y) - G (Fin.cons ((n + 1 : ℕ) : ℤ) y) ≤ 2 * (w (n - 1) - w n) := by
      simp only [hw] at c2 ⊢; linarith
    refine t.trans ?_
    rw [show 16 * K / n * G v = 16 * (K * G v) / n by ring, le_div_iff₀ n0]
    have := mul_le_mul_of_nonneg_right N4 D0
    linarith
  have o1 := dec y (n - 1) n (by omega)
  have o2 := dec y n (n + 1) (by omega)
  rw [abs_le]
  rw [← gv] at o1 o2
  constructor <;> linarith [main.1, main.2]

end DSTriviality.Flat
