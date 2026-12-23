module

public import DSTriviality.Fourier4

/-!
# Concavity of the inverse Fourier transform

`f(p) = w_0 + 2 ∑ w_n cos(np)` is, for positive Hankel forms, an integral of `1 / (E + 1 - cos p)`.  So `1/f` is a concave function of `1 - cos p`.  `four_conc` states this
without the inverse: if `cos r = λ cos p + μ cos q` with `λ + μ = 1` then `f(r) ≤ λ α² f(p) + μ β² f(q)` for all `α`, `β` with `λ α + μ β = 1`.
`Fh_conc` and `Fh_dconc` are the consequences for the two-point function in the direction of an axis and of a diagonal.
-/

@[expose] public section

open Finset Filter Topology

namespace DSTriviality.Hankel

variable {w : ℕ → ℝ}

/-- **Concavity of `1/f` in `1 - cos p`.** -/
theorem four_conc (h : Hk w) (s : Summable w) {p q r l m α β : ℝ} (l0 : 0 ≤ l) (m0 : 0 ≤ m) (lm : l + m = 1) (ab : l * α + m * β = 1)
    (hc : Real.cos r = l * Real.cos p + m * Real.cos q) : four w r ≤ l * α ^ 2 * four w p + m * β ^ 2 * four w q := by
  have k := pos_func h s (g := fun n => l * α ^ 2 * co p n + m * β ^ 2 * co q n - co r n) (G := l * α ^ 2 * 2 + m * β ^ 2 * 2 + 2) (fun n => by
      have a0 : 0 ≤ l * α ^ 2 := by positivity
      have b0 : 0 ≤ m * β ^ 2 := by positivity
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (co_le r n))
      · rw [abs_mul, abs_of_nonneg a0]; exact mul_le_mul_of_nonneg_left (co_le p n) a0
      · rw [abs_mul, abs_of_nonneg b0]; exact mul_le_mul_of_nonneg_left (co_le q n) b0) fun x x0 x1 => by
    have ax : |x| < 1 := by rwa [abs_of_nonneg x0]
    have a := (((co_sum x0 x1 p).mul_left (l * α ^ 2)).add ((co_sum x0 x1 q).mul_left (m * β ^ 2))).sub (co_sum x0 x1 r)
    simp only [← mul_assoc, ← sub_mul, ← add_mul] at a
    rw [a.tsum_eq]
    have dp := den_pos ax p
    have dq := den_pos ax q
    have dr := den_pos ax r
    set P := 1 - 2 * x * Real.cos p + x ^ 2 with hP
    set Q := 1 - 2 * x * Real.cos q + x ^ 2 with hQ
    have R : 1 - 2 * x * Real.cos r + x ^ 2 = l * P + m * Q := by
      rw [hc, hP, hQ]; linear_combination (-(1 + x ^ 2)) * lm
    rw [R] at dr ⊢
    have x2 : 0 ≤ 1 - x ^ 2 := by nlinarith
    -- Cauchy and Schwarz: `1 = (l α + m β)² ≤ (l α² / P + m β² / Q) (l P + m Q)`
    have cs : 1 / (l * P + m * Q) ≤ l * α ^ 2 / P + m * β ^ 2 / Q := by
      rw [div_add_div _ _ dp.ne' dq.ne', div_le_div_iff₀ dr (mul_pos dp dq)]
      have : (l * α ^ 2 * Q + P * (m * β ^ 2)) * (l * P + m * Q) - (l * α + m * β) ^ 2 * (P * Q) = l * m * (α * Q - β * P) ^ 2 := by ring
      rw [ab] at this
      nlinarith [mul_nonneg (mul_nonneg l0 m0) (sq_nonneg (α * Q - β * P))]
    have := mul_le_mul_of_nonneg_left cs x2
    have e : l * α ^ 2 * ((1 - x ^ 2) / P) + m * β ^ 2 * ((1 - x ^ 2) / Q) - (1 - x ^ 2) / (l * P + m * Q)
        = (1 - x ^ 2) * (l * α ^ 2 / P + m * β ^ 2 / Q) - (1 - x ^ 2) * (1 / (l * P + m * Q)) := by ring
    rw [e]; linarith
  have e : ∀ n, (l * α ^ 2 * co p n + m * β ^ 2 * co q n - co r n) * w n = l * α ^ 2 * (co p n * w n) + m * β ^ 2 * (co q n * w n) - co r n * w n := fun n => by ring
  have sp := (four_summable h s p).mul_left (l * α ^ 2)
  have sq := (four_summable h s q).mul_left (m * β ^ 2)
  simp only [e] at k
  rw [(sp.add sq).tsum_sub (four_summable h s r), sp.tsum_add sq, tsum_mul_left, tsum_mul_left] at k
  unfold four; linarith

variable {k : ℕ} {T : ℤ → (Fin k → ℤ) → ℝ}

theorem Dir.conc (h : Dir T) (v : Fin k → ℝ) {p q r l m α β : ℝ} (l0 : 0 ≤ l) (m0 : 0 ≤ m) (lm : l + m = 1) (ab : l * α + m * β = 1)
    (hc : Real.cos r = l * Real.cos p + m * Real.cos q) : TF T r v ≤ l * α ^ 2 * TF T p v + m * β ^ 2 * TF T q v := by
  rw [h.eq_four, h.eq_four, h.eq_four]; exact four_conc (h.hk v) (h.wv_sum v) l0 m0 lm ab hc

end DSTriviality.Hankel

namespace DSTriviality.Flat

open Current Hankel

variable {S : Z4 → ℝ} (h : Fld S)
include h

/-- `Fh` depends on `|p_i|` only. -/
lemma Fh_cos (p q : Fin 4 → ℝ) (hc : ∀ i, Real.cos (p i) = Real.cos (q i)) : Fh S p = Fh S q :=
  le_antisymm (Fh_anti h _ _ fun i => (hc i).le) (Fh_anti h _ _ fun i => (hc i).ge)

/-- **Concavity along the first axis.** -/
theorem Fh_conc {p q r l m α β : ℝ} (x y z : ℝ) (l0 : 0 ≤ l) (m0 : 0 ≤ m) (lm : l + m = 1) (ab : l * α + m * β = 1) (hc : Real.cos r = l * Real.cos p + m * Real.cos q) :
    Fh S ![r, x, y, z] ≤ l * α ^ 2 * Fh S ![p, x, y, z] + m * β ^ 2 * Fh S ![q, x, y, z] := by
  have e : ∀ p, Fh S ![p, x, y, z] = TF (fun n (y : Fin 3 → ℤ) => S (Fin.cons n y : Fin 4 → ℤ)) p ![x, y, z] := fun p => Fh_cons p ![x, y, z]
  rw [e, e, e]; exact h.ax.conc _ l0 m0 lm ab hc

/-- `Fh` with the term that belongs to the shift by `(π, π, 0, 0)`, as a function of the sum and the difference of the first two momenta. -/
noncomputable def Fd (S : Z4 → ℝ) (u v x y : ℝ) : ℝ := Fh S ![(u + v) / 2, (u - v) / 2, x, y] + Fh S ![(u + v) / 2 + Real.pi, (u - v) / 2 + Real.pi, x, y]

/-- **Concavity along the diagonal.** -/
theorem Fh_dconc {p q r l m α β : ℝ} (v x y : ℝ) (l0 : 0 ≤ l) (m0 : 0 ≤ m) (lm : l + m = 1) (ab : l * α + m * β = 1) (hc : Real.cos r = l * Real.cos p + m * Real.cos q) :
    Fd S r v x y ≤ l * α ^ 2 * Fd S p v x y + m * β ^ 2 * Fd S q v x y := by
  unfold Fd
  rw [← dg_eq h, ← dg_eq h, ← dg_eq h]
  have := h.dg.conc ![v, x, y] l0 m0 lm ab hc
  linarith

lemma Fh_axis (p : Fin 4 → ℝ) (i : Fin 4) : Fh S p ≤ Fh S ![p i, 0, 0, 0] := by
  rw [Fh_swap h i]
  refine Fh_anti h _ _ fun j => Fin.cases le_rfl (fun j => ?_) j
  have : (![p i, 0, 0, 0] : Fin 4 → ℝ) j.succ = 0 := by fin_cases j <;> rfl
  rw [this, Real.cos_zero]; exact Real.cos_le_one _

/-- `Fh(4a, 0, 0, 0) ≤ 8 Fh(a, a, a, a)`. -/
theorem Fh_eight {a : ℝ} (a0 : 0 ≤ a) (a4 : a ≤ Real.pi / 4) : Fh S ![4 * a, 0, 0, 0] ≤ 8 * Fh S ![a, a, a, a] := by
  have pi0 := Real.pi_pos
  have c1 : 0 ≤ Real.cos (2 * a) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have c2 : 0 ≤ Real.cos a := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have k1 := Fh_half h c1 0 0
  have k2 := Fh_half h c2 (2 * a) 0
  have k3 := Fh_half h c2 a a
  have p1 : Fh S ![2 * a, 2 * a, 0, 0] = Fh S ![2 * a, 0, 2 * a, 0] := by
    rw [← Fh_perm h (Equiv.swap 1 2) ![2 * a, 0, 2 * a, 0]]
    congr 1; ext j; fin_cases j <;> rfl
  have p2 : Fh S ![a, a, 2 * a, 0] = Fh S ![2 * a, 0, a, a] := by
    rw [← Fh_perm h ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) ![2 * a, 0, a, a]]
    congr 1; ext j; fin_cases j <;> rfl
  rw [show 2 * (2 * a) = 4 * a by ring] at k1
  linarith

/-- `θ(k) = 4 sin²(k/2) Fh(k, 0, 0, 0)`. -/
noncomputable def Th (S : Z4 → ℝ) (k : ℝ) : ℝ := 2 * (1 - Real.cos k) * Fh S ![k, 0, 0, 0]

lemma Th_nonneg (k : ℝ) : 0 ≤ Th S k := mul_nonneg (by linarith [Real.cos_le_one k]) (Fh_nonneg h _)

/-- `θ` is increasing on `[0, π]`. -/
lemma Th_mono {k k' : ℝ} (k0 : 0 ≤ k) (h1 : k ≤ k') (h2 : k' ≤ Real.pi) : Th S k ≤ Th S k' := by
  have := Fh_mono h (p := ![k, 0, 0, 0]) (q := ![k', 0, 0, 0]) 0 (Real.cos_le_cos_of_nonneg_of_le_pi k0 h2 h1) fun l hl => by
    fin_cases l
    exacts [absurd rfl hl, rfl, rfl, rfl]
  change (1 - Real.cos k) * _ ≤ (1 - Real.cos k') * _ at this
  unfold Th; nlinarith

end DSTriviality.Flat
