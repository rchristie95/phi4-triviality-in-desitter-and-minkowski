module

public import Mathlib

/-!
# Two families of mirrors fix the profile `1/|p|²`

`Prof P`: a positive function on `ℝ⁴ \ {0}` with the symmetries of the cube, `P ≤ 1/p₀²`, equal to `1/k²` on the axes, such that `1/P` is concave in `p₀²` with the
other coordinates fixed, and concave in `(p₀ + p₁)²` with `p₀ - p₁`, `p₂`, `p₃` fixed.  Then `P(p) = 1/|p|²` (`Prof.eq`).

Concavity in the squares of the coordinates gives `1/P ≥ |p|²`.  Along a diagonal `1/P` is concave and above the linear function `|p|²`, and it touches it where one
coordinate vanishes.  So the two agree, by induction on the number of nonzero coordinates.
-/

@[expose] public section

open Filter Topology

namespace DSTriviality.Flat

structure Prof (P : (Fin 4 → ℝ) → ℝ) : Prop where
  pos : ∀ p, p ≠ 0 → 0 < P p
  perm : ∀ (σ : Equiv.Perm (Fin 4)) p, P (fun i => p (σ i)) = P p
  abs : ∀ p q, (∀ i, |p i| = |q i|) → P p = P q
  up : ∀ a x y z : ℝ, a ≠ 0 → P ![a, x, y, z] ≤ 1 / a ^ 2
  axis : ∀ a : ℝ, a ≠ 0 → P ![a, 0, 0, 0] = 1 / a ^ 2
  conc : ∀ x y z p q r l m α β : ℝ, 0 ≤ l → 0 < m → l + m = 1 → l * α + m * β = 1 → r ^ 2 = l * p ^ 2 + m * q ^ 2 → ![x, y, z] ≠ 0 →
    P ![r, x, y, z] ≤ l * α ^ 2 * P ![p, x, y, z] + m * β ^ 2 * P ![q, x, y, z]
  dconc : ∀ v x y p q r l m α β : ℝ, 0 ≤ l → 0 < m → l + m = 1 → l * α + m * β = 1 → r ^ 2 = l * p ^ 2 + m * q ^ 2 → v ≠ 0 →
    P ![(r + v) / 2, (r - v) / 2, x, y] ≤ l * α ^ 2 * P ![(p + v) / 2, (p - v) / 2, x, y] + m * β ^ 2 * P ![(q + v) / 2, (q - v) / 2, x, y]

/-- The inverse of a weighted harmonic mean. -/
lemma harm {A B C l m : ℝ} (A0 : 0 < A) (B0 : 0 < B) (C0 : 0 < C) (l0 : 0 ≤ l) (m0 : 0 < m)
    (h : ∀ α β : ℝ, l * α + m * β = 1 → C ≤ l * α ^ 2 * A + m * β ^ 2 * B) : l * A⁻¹ + m * B⁻¹ ≤ C⁻¹ := by
  set D := l * A⁻¹ + m * B⁻¹ with hD
  have D0 : 0 < D := add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have k := h (A⁻¹ / D) (B⁻¹ / D) (by rw [mul_div_assoc', mul_div_assoc', ← add_div, ← hD, div_self D0.ne'])
  have e : l * (A⁻¹ / D) ^ 2 * A + m * (B⁻¹ / D) ^ 2 * B = D⁻¹ := by
    have : l * (A⁻¹ / D) ^ 2 * A + m * (B⁻¹ / D) ^ 2 * B = (l * A⁻¹ + m * B⁻¹) / D ^ 2 := by field_simp
    rw [this, ← hD]; field_simp
  rw [e] at k
  rwa [le_inv_comm₀ D0 C0]

variable {P : (Fin 4 → ℝ) → ℝ} (h : Prof P)
include h

lemma Prof.conc' (x y z p q r l m : ℝ) (l0 : 0 ≤ l) (m0 : 0 < m) (lm : l + m = 1) (e : r ^ 2 = l * p ^ 2 + m * q ^ 2) (n : ![x, y, z] ≠ 0) :
    l * (P ![p, x, y, z])⁻¹ + m * (P ![q, x, y, z])⁻¹ ≤ (P ![r, x, y, z])⁻¹ := by
  have ne : ∀ a : ℝ, ![a, x, y, z] ≠ 0 := fun a k => n (funext fun i => congrFun k i.succ)
  exact harm (h.pos _ (ne p)) (h.pos _ (ne q)) (h.pos _ (ne r)) l0 m0 fun α β ab => h.conc x y z p q r l m α β l0 m0 lm ab e n

lemma Prof.dconc' (v x y p q r l m : ℝ) (l0 : 0 ≤ l) (m0 : 0 < m) (lm : l + m = 1) (e : r ^ 2 = l * p ^ 2 + m * q ^ 2) (n : v ≠ 0) :
    l * (P ![(p + v) / 2, (p - v) / 2, x, y])⁻¹ + m * (P ![(q + v) / 2, (q - v) / 2, x, y])⁻¹ ≤ (P ![(r + v) / 2, (r - v) / 2, x, y])⁻¹ := by
  have ne : ∀ a : ℝ, ![(a + v) / 2, (a - v) / 2, x, y] ≠ 0 := fun a k => n (by
    have k0 : (a + v) / 2 = 0 := congrFun k 0
    have k1 : (a - v) / 2 = 0 := congrFun k 1
    linarith)
  exact harm (h.pos _ (ne p)) (h.pos _ (ne q)) (h.pos _ (ne r)) l0 m0 fun α β ab => h.dconc v x y p q r l m α β l0 m0 lm ab e n

/-- One coordinate adds at least its square. -/
lemma Prof.step (a x y z : ℝ) (n : ![x, y, z] ≠ 0) : a ^ 2 + (P ![0, x, y, z])⁻¹ ≤ (P ![a, x, y, z])⁻¹ := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have T : Tendsto (fun t : ℝ => (1 - a ^ 2 / t ^ 2) * (P ![0, x, y, z])⁻¹ + a ^ 2) atTop (𝓝 ((1 - 0) * (P ![0, x, y, z])⁻¹ + a ^ 2)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))).mul_const _).add_const _
  rw [sub_zero, one_mul, add_comm] at T
  refine le_of_tendsto T ?_
  filter_upwards [eventually_ge_atTop |a|, eventually_gt_atTop 0] with t h1 t0
  have a2 : a ^ 2 ≤ t ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have t2 : 0 < t ^ 2 := by positivity
  have m0 : 0 < a ^ 2 / t ^ 2 := by positivity
  have k := h.conc' x y z 0 t a (1 - a ^ 2 / t ^ 2) (a ^ 2 / t ^ 2) (by rw [sub_nonneg, div_le_one t2]; exact a2) m0 (by ring) (by field_simp; ring) n
  have ne : ![t, x, y, z] ≠ 0 := fun k => n (funext fun i => congrFun k i.succ)
  have u : t ^ 2 ≤ (P ![t, x, y, z])⁻¹ := by
    rw [le_inv_comm₀ t2 (h.pos _ ne), ← one_div]; exact h.up t x y z t0.ne'
  have := mul_le_mul_of_nonneg_left u m0.le
  rw [div_mul_cancel₀ _ t2.ne'] at this
  linarith

lemma Prof.rot (a b c d : ℝ) : P ![a, b, c, d] = P ![b, c, d, a] := by
  rw [← h.perm (finRotate 4) ![a, b, c, d]]
  congr 1; ext i; fin_cases i <;> rfl

/-- `1/P ≥ |p|²`. -/
lemma Prof.low (a b c d : ℝ) (n : ![a, b, c, d] ≠ 0) : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ (P ![a, b, c, d])⁻¹ := by
  have ax : ∀ a : ℝ, a ≠ 0 → (P ![a, 0, 0, 0])⁻¹ = a ^ 2 := fun a ha => by rw [h.axis a ha, one_div, inv_inv]
  have s2 : ∀ a b : ℝ, ![a, b, 0, 0] ≠ 0 → a ^ 2 + b ^ 2 ≤ (P ![a, b, 0, 0])⁻¹ := fun a b n => by
    by_cases b0 : b = 0
    · subst b0; rw [ax a fun e => n (by rw [e]; ext i; fin_cases i <;> rfl)]; simp
    · have := h.step a b 0 0 fun k => b0 (congrFun k 0)
      rw [h.rot 0 b 0 0, ax b b0] at this; exact this
  have s3 : ∀ a b c : ℝ, ![a, b, c, 0] ≠ 0 → a ^ 2 + b ^ 2 + c ^ 2 ≤ (P ![a, b, c, 0])⁻¹ := fun a b c n => by
    by_cases b0 : ![b, c, 0, 0] = 0
    · have b1 : b = 0 := congrFun b0 0
      have c1 : c = 0 := congrFun b0 1
      subst b1; subst c1; rw [ax a fun e => n (by rw [e]; ext i; fin_cases i <;> rfl)]; simp
    · have := h.step a b c 0 fun k => b0 (by
        have b1 : b = 0 := congrFun k 0
        have c1 : c = 0 := congrFun k 1
        rw [b1, c1]; ext i; fin_cases i <;> rfl)
      rw [h.rot 0 b c 0] at this
      linarith [s2 b c b0]
  by_cases b0 : ![b, c, d, 0] = 0
  · have b1 : b = 0 := congrFun b0 0
    have c1 : c = 0 := congrFun b0 1
    have d1 : d = 0 := congrFun b0 2
    subst b1; subst c1; subst d1; rw [ax a fun e => n (by rw [e]; ext i; fin_cases i <;> rfl)]; simp
  · have := h.step a b c d fun k => b0 (by
      have b1 : b = 0 := congrFun k 0
      have c1 : c = 0 := congrFun k 1
      have d1 : d = 0 := congrFun k 2
      rw [b1, c1, d1]; ext i; fin_cases i <;> rfl)
    rw [h.rot 0 b c d] at this
    linarith [s3 b c d b0]

/-- If `1/P = |p|²` for points with `p₁ = 0` then also for general `p₁`. -/
lemma Prof.touch {x y : ℝ} (H : ∀ t : ℝ, t ≠ 0 → (P ![t, 0, x, y])⁻¹ = t ^ 2 + x ^ 2 + y ^ 2) (a b : ℝ) (a0 : a ≠ 0) : (P ![a, b, x, y])⁻¹ = a ^ 2 + b ^ 2 + x ^ 2 + y ^ 2 := by
  -- first the case `a ≠ b`
  have main : ∀ a b : ℝ, a ≠ 0 → a ≠ b → (P ![a, b, x, y])⁻¹ ≤ a ^ 2 + b ^ 2 + x ^ 2 + y ^ 2 := fun a b a0 ab => by
    have v0 : a - b ≠ 0 := sub_ne_zero.2 ab
    set v := a - b with hv
    set u := a + b with hu
    have ea : (u + v) / 2 = a := by rw [hu, hv]; ring
    have eb : (u - v) / 2 = b := by rw [hu, hv]; ring
    have low : ∀ t : ℝ, (t ^ 2 + v ^ 2) / 2 + x ^ 2 + y ^ 2 ≤ (P ![(t + v) / 2, (t - v) / 2, x, y])⁻¹ := fun t => by
      have := h.low ((t + v) / 2) ((t - v) / 2) x y fun k => v0 (by
        have k0 : (t + v) / 2 = 0 := congrFun k 0
        have k1 : (t - v) / 2 = 0 := congrFun k 1
        linarith)
      linarith
    have tv : (P ![(v + v) / 2, (v - v) / 2, x, y])⁻¹ = v ^ 2 + x ^ 2 + y ^ 2 := by
      rw [show (v + v) / 2 = v by ring, show (v - v) / 2 = 0 by ring]; exact H v v0
    have v2 : 0 < v ^ 2 := by positivity
    obtain ⟨t, l, m, l0, m0, lm, e⟩ : ∃ t l m : ℝ, 0 ≤ l ∧ 0 < m ∧ l + m = 1 ∧ v ^ 2 = l * t ^ 2 + m * u ^ 2 := by
      by_cases c : v ^ 2 ≤ u ^ 2
      · have u2 : 0 < u ^ 2 := by linarith
        exact ⟨0, 1 - v ^ 2 / u ^ 2, v ^ 2 / u ^ 2, by rw [sub_nonneg, div_le_one u2]; exact c, by positivity, by ring, by rw [div_mul_cancel₀ _ u2.ne']; ring⟩
      · have c' := not_le.1 c
        have d : 0 < 2 * v ^ 2 - u ^ 2 := by linarith
        refine ⟨√2 * v, (v ^ 2 - u ^ 2) / (2 * v ^ 2 - u ^ 2), v ^ 2 / (2 * v ^ 2 - u ^ 2), div_nonneg (by linarith) d.le, by positivity, by rw [← add_div, div_eq_one_iff_eq d.ne']; ring, ?_⟩
        rw [mul_pow, Real.sq_sqrt zero_le_two, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff d.ne']; ring
    have k := h.dconc' v x y t u v l m l0 m0 lm e v0
    rw [tv, ea, eb] at k
    have k2 := mul_le_mul_of_nonneg_left (low t) l0
    refine le_of_mul_le_mul_left ?_ m0
    have e2 : m * (a ^ 2 + b ^ 2 + x ^ 2 + y ^ 2) = v ^ 2 + x ^ 2 + y ^ 2 - l * ((t ^ 2 + v ^ 2) / 2 + x ^ 2 + y ^ 2) := by
      have : a ^ 2 + b ^ 2 = (u ^ 2 + v ^ 2) / 2 := by rw [hu, hv]; ring
      rw [this]
      have l1 : l = 1 - m := by linarith
      subst l1
      linear_combination (-1 / 2) * e
    rw [e2]; linarith
  refine le_antisymm ?_ (h.low a b x y fun k => a0 (congrFun k 0))
  by_cases ab : a = b
  · have := main a (-b) a0 (fun e => a0 (by linarith))
    rw [h.abs ![a, -b, x, y] ![a, b, x, y] fun i => by fin_cases i <;> simp] at this
    linarith [neg_sq b]
  · exact main a b a0 ab

/-- **The profile.** -/
theorem Prof.eq (p : Fin 4 → ℝ) (hp : p ≠ 0) : P p = 1 / ∑ i, p i ^ 2 := by
  have sw : ∀ a b c d, P ![a, b, c, d] = P ![a, c, b, d] := fun a b c d => by
    rw [← h.perm (Equiv.swap 1 2) ![a, b, c, d]]; congr 1; ext i; fin_cases i <;> rfl
  have sw' : ∀ a b c d, P ![a, b, c, d] = P ![a, d, c, b] := fun a b c d => by
    rw [← h.perm (Equiv.swap 1 3) ![a, b, c, d]]; congr 1; ext i; fin_cases i <;> rfl
  have s1 : ∀ t : ℝ, t ≠ 0 → (P ![t, 0, 0, 0])⁻¹ = t ^ 2 + 0 ^ 2 + 0 ^ 2 := fun t ht => by rw [h.axis t ht, one_div, inv_inv]; ring
  have s2 : ∀ a b : ℝ, a ≠ 0 → (P ![a, b, 0, 0])⁻¹ = a ^ 2 + b ^ 2 + 0 ^ 2 + 0 ^ 2 := fun a b => h.touch s1 a b
  have s3 : ∀ a b c : ℝ, a ≠ 0 → (P ![a, b, c, 0])⁻¹ = a ^ 2 + b ^ 2 + c ^ 2 + 0 ^ 2 := fun a b c => h.touch (fun t ht => by rw [sw, s2 t c ht]; ring) a b
  have s4 : ∀ a b c d : ℝ, a ≠ 0 → (P ![a, b, c, d])⁻¹ = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := fun a b c d => h.touch (fun t ht => by rw [sw', s3 t d c ht]; ring) a b
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
  have e : P p = P ![p (Equiv.swap 0 i 0), p (Equiv.swap 0 i 1), p (Equiv.swap 0 i 2), p (Equiv.swap 0 i 3)] := by
    rw [← h.perm (Equiv.swap 0 i) p]; congr 1; ext j; fin_cases j <;> rfl
  have k := s4 (p (Equiv.swap 0 i 0)) (p (Equiv.swap 0 i 1)) (p (Equiv.swap 0 i 2)) (p (Equiv.swap 0 i 3)) (by rw [Equiv.swap_apply_left]; exact hi)
  rw [e, one_div, ← Equiv.sum_comp (Equiv.swap 0 i) fun i => p i ^ 2, Fin.sum_univ_four, ← k, inv_inv]

end DSTriviality.Flat
