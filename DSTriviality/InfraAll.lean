module

public import DSTriviality.InfraBound
public import DSTriviality.Conc

/-!
# The infrared bound near zero momentum, with its constant

`ir_axis`: `J θ(p) ≤ 2 - cos p` for a momentum on an axis, from the bound for one plane (`layer`).
`ir_all`: `J Ŝ(p) ∑ 2(1 - cos p_i) ≤ (1 + T)/∏ (1 - (1 - cos p_i)/T)`, from the bound on the axes and the concavity of `1/Ŝ` in every `cos p_i`.  With `T → 0` slowly this is
the infrared bound of Fröhlich, Simon and Spencer for small momenta, up to a factor that tends to one.  Only reflections in single planes are used.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current Hankel
open Spin (Law gInf)

/-- One mode of the transfer matrix. -/
lemma four_layer {w : ℕ → ℝ} (h : Hk w) (s : Summable w) (p : ℝ) : (1 - Real.cos p) * four w p ≤ (2 - Real.cos p) * (w 0 - w 1) := by
  have c0 := Real.neg_one_le_cos p
  have c1 := Real.cos_le_one p
  have k := pos_func h s (g := fun n => (2 - Real.cos p) * (if n = 0 then 1 else if n = 1 then -1 else 0) - (1 - Real.cos p) * co p n) (G := 7) (fun n => (abs_sub _ _).trans (by
    have a := co_le p n
    have b : |(if n = 0 then 1 else if n = 1 then -1 else 0 : ℝ)| ≤ 1 := by split_ifs <;> norm_num
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 - Real.cos p), abs_of_nonneg (by linarith : 0 ≤ 1 - Real.cos p)]
    nlinarith [abs_nonneg (co p n), abs_nonneg (if n = 0 then 1 else if n = 1 then -1 else 0 : ℝ)])) fun x x0 x1 => by
      have a := (co_sum x0 x1 p).mul_left (1 - Real.cos p)
      have b := (two_sum fun n => x ^ n).mul_left (2 - Real.cos p)
      rw [pow_zero, pow_one] at b
      have c := b.sub a
      simp only [← mul_assoc, ← sub_mul] at c
      set t := 1 - Real.cos p with ht
      have e : Real.cos p = 1 - t := by rw [ht]; ring
      have t0 : 0 ≤ t := by linarith
      have t2 : t ≤ 2 := by linarith
      have den : 1 - 2 * x * Real.cos p + x ^ 2 = (1 - x) ^ 2 + 2 * x * t := by rw [e]; ring
      have d0 : 0 < (1 - x) ^ 2 + 2 * x * t := add_pos_of_pos_of_nonneg (pow_pos (by linarith) 2) (by positivity)
      rw [c.tsum_eq, den, sub_nonneg, ← mul_div_assoc, div_le_iff₀ d0, show 2 - Real.cos p = 1 + t by rw [e]; ring]
      have key : (1 + x) * t ≤ (1 + t) * ((1 - x) ^ 2 + 2 * x * t) := by
        rcases le_total (1 / 8) x with hx | hx
        · nlinarith [sq_nonneg (t - 2 * (1 - x)), mul_nonneg t0 (sq_nonneg (1 - x)), mul_nonneg (sub_nonneg.2 hx) (sq_nonneg t)]
        · have : 3 / 4 ≤ (1 - x) ^ 2 := by nlinarith
          nlinarith [mul_nonneg t0 (sub_nonneg.2 this), sq_nonneg (t - 2 * (1 - x)), mul_nonneg x0 (mul_nonneg t0 t0)]
      have := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ 1 - x)
      nlinarith
  have b := (two_sum w).mul_left (2 - Real.cos p)
  have c := b.sub ((four_summable h s p).hasSum.mul_left (1 - Real.cos p))
  simp only [← mul_assoc, ← sub_mul] at c
  rw [c.tsum_eq] at k
  unfold four; linarith

variable {ρ : Measure ℝ} {J : ℝ≥0}

/-- **The infrared bound on an axis.** -/
theorem ir_axis (hρ : Law ρ) (J0 : 0 < J) (hs : ∑' x, SS ρ J x ≠ ∞) (p : ℝ) : J * Th (fun x => (SS ρ J x).toReal) p ≤ 2 - Real.cos p := by
  have F := fld_of hρ hs
  set S : Z4 → ℝ := fun x => (SS ρ J x).toReal with hS
  set T : ℤ → (Fin 3 → ℤ) → ℝ := fun n y => S (Fin.cons n y : Fin 4 → ℤ) with hT
  have D : Dir T := F.ax
  have e : (![p, 0, 0, 0] : Fin 4 → ℝ) = (Fin.cons p (0 : Fin 3 → ℝ) : Fin 4 → ℝ) := by ext l; fin_cases l <;> rfl
  have f := four_layer (D.hk 0) (D.wv_sum 0) p
  have w : ∀ n : ℕ, wv T 0 n = ∑' y, T n y := fun n => by
    unfold wv; exact tsum_congr fun y => by simp [dt]
  have g := layer hρ J0 hs
  rw [(D.sum1 0).tsum_sub (D.sum1 1)] at g
  rw [w, w, Nat.cast_zero, Nat.cast_one] at f
  unfold Th
  rw [e, Fh_cons, D.eq_four]
  have a := mul_le_mul_of_nonneg_left f J.2
  have b := mul_le_mul_of_nonneg_left g (by linarith [Real.cos_le_one p] : 0 ≤ 2 - Real.cos p)
  change (J : ℝ) * _ ≤ J * _ at a
  linarith

section
variable {S : Z4 → ℝ} (h : Fld S)
include h

/-- One step of the concavity argument: from momentum zero to a small momentum in the first direction. -/
lemma conc_step {g j T r x y z : ℝ} (g0 : 0 < g) (j0 : 0 < j) (T0 : 0 < T) (T2 : T ≤ 2) (hr : 1 - Real.cos r < T) (hA : Fh S ![0, x, y, z] ≤ 1 / g)
    (hB : ∀ q, j * Th S q ≤ 2 - Real.cos q) :
    0 < (1 - (1 - Real.cos r) / T) * g + 2 * j * (1 - Real.cos r) / (1 + T) ∧ Fh S ![r, x, y, z] ≤ 1 / ((1 - (1 - Real.cos r) / T) * g + 2 * j * (1 - Real.cos r) / (1 + T)) := by
  set t := 1 - Real.cos r with ht
  have t0 : 0 ≤ t := by linarith [Real.cos_le_one r]
  set q := Real.arccos (1 - T) with hq
  have cq : Real.cos q = 1 - T := Real.cos_arccos (by linarith) (by linarith)
  set b := 2 * j * T / (1 + T) with hb
  have b0 : 0 < b := by positivity
  have B : Fh S ![q, x, y, z] ≤ 1 / b := by
    have a := Fh_axis h ![q, x, y, z] 0
    change _ ≤ Fh S ![q, 0, 0, 0] at a
    have c := hB q
    unfold Th at c
    rw [cq] at c
    refine a.trans ?_
    rw [hb, one_div_div, le_div_iff₀ (by positivity)]; linarith
  set w := t / T with hl
  have l0 : 0 ≤ w := by positivity
  have l1 : w < 1 := (div_lt_one T0).2 hr
  have e : 2 * j * t / (1 + T) = w * b := by rw [hl, hb]; field_simp
  rw [e]
  have H : 0 < (1 - w) * g + w * b := add_pos_of_pos_of_nonneg (mul_pos (by linarith) g0) (by positivity)
  refine ⟨H, ?_⟩
  set u := (1 - w) * g + w * b with hu
  have k := Fh_conc h (p := 0) (q := q) (r := r) (l := 1 - w) (m := w) (α := g / u) (β := b / u) x y z (by linarith) l0 (by ring) (by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← hu, div_self H.ne']) (by
    rw [cq, Real.cos_zero]; have : w * T = t := by rw [hl]; field_simp
    linarith)
  refine k.trans ?_
  calc _ ≤ (1 - w) * (g / u) ^ 2 * (1 / g) + w * (b / u) ^ 2 * (1 / b) := by
        have : 0 ≤ 1 - w := by linarith
        gcongr
    _ = ((1 - w) * g + w * b) / u ^ 2 := by field_simp
    _ = 1 / u := by rw [← hu]; field_simp

lemma Fh_rot (a b c d : ℝ) : Fh S ![a, b, c, d] = Fh S ![b, a, c, d] ∧ Fh S ![a, b, c, d] = Fh S ![c, b, a, d] ∧ Fh S ![a, b, c, d] = Fh S ![d, b, c, a] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Fh_perm h (Equiv.swap 0 1) ![a, b, c, d]]; congr 1; ext i; fin_cases i <;> rfl
  · rw [← Fh_perm h (Equiv.swap 0 2) ![a, b, c, d]]; congr 1; ext i; fin_cases i <;> rfl
  · rw [← Fh_perm h (Equiv.swap 0 3) ![a, b, c, d]]; congr 1; ext i; fin_cases i <;> rfl

/-- **The infrared bound at small momenta.** -/
theorem ir_all {j T : ℝ} (j0 : 0 < j) (T0 : 0 < T) (T2 : T ≤ 2) (hB : ∀ q, j * Th S q ≤ 2 - Real.cos q) {p : Fin 4 → ℝ} (hp : ∀ i, 1 - Real.cos (p i) < T) :
    j * Fh S p * (∑ i, 2 * (1 - Real.cos (p i))) * ∏ i, (1 - (1 - Real.cos (p i)) / T) ≤ 1 + T := by
  have pe : p = ![p 0, p 1, p 2, p 3] := by ext i; fin_cases i <;> rfl
  have t0 : ∀ i, 0 ≤ 1 - Real.cos (p i) := fun i => by linarith [Real.cos_le_one (p i)]
  have a0 : ∀ i, 0 < 1 - (1 - Real.cos (p i)) / T := fun i => sub_pos.2 ((div_lt_one T0).2 (hp i))
  have a1 : ∀ i, 1 - (1 - Real.cos (p i)) / T ≤ 1 := fun i => sub_le_self _ (div_nonneg (t0 i) T0.le)
  set g : ℝ := 1 / (Fh S ![0, 0, 0, 0] + 1) with hg
  have F0 := Fh_nonneg h ![0, 0, 0, 0]
  have g0 : 0 < g := by positivity
  obtain ⟨p3, s3⟩ := conc_step h (r := p 3) (x := 0) (y := 0) (z := 0) g0 j0 T0 T2 (hp 3) (by rw [hg, one_div_one_div]; linarith) hB
  rw [(Fh_rot h _ _ _ _).2.2] at s3
  obtain ⟨p2, s2⟩ := conc_step h (r := p 2) p3 j0 T0 T2 (hp 2) s3 hB
  rw [(Fh_rot h _ _ _ _).2.1] at s2
  obtain ⟨p1, s1⟩ := conc_step h (r := p 1) p2 j0 T0 T2 (hp 1) s2 hB
  rw [(Fh_rot h _ _ _ _).1] at s1
  obtain ⟨p0, s0⟩ := conc_step h (r := p 0) p1 j0 T0 T2 (hp 0) s1 hB
  rw [← pe] at s0
  rw [Fin.sum_univ_four, Fin.prod_univ_four]
  have b0 := a0 0; have b1 := a0 1; have b2 := a0 2; have b3 := a0 3
  have c0 := a1 0; have c1 := a1 1; have c2 := a1 2; have c3 := a1 3
  have d0 := t0 0; have d1 := t0 1; have d2 := t0 2; have d3 := t0 3
  set l0 := 1 - (1 - Real.cos (p 0)) / T
  set l1 := 1 - (1 - Real.cos (p 1)) / T
  set l2 := 1 - (1 - Real.cos (p 2)) / T
  set l3 := 1 - (1 - Real.cos (p 3)) / T
  set v0 := 1 - Real.cos (p 0)
  set v1 := 1 - Real.cos (p 1)
  set v2 := 1 - Real.cos (p 2)
  set v3 := 1 - Real.cos (p 3)
  set G := l0 * (l1 * (l2 * (l3 * g + 2 * j * v3 / (1 + T)) + 2 * j * v2 / (1 + T)) + 2 * j * v1 / (1 + T)) + 2 * j * v0 / (1 + T) with hG
  have low : 2 * j * (v0 + v1 + v2 + v3) * (l0 * l1 * l2 * l3) ≤ G * (1 + T) := by
    have e : G * (1 + T) = l0 * l1 * l2 * l3 * g * (1 + T) + 2 * j * (l0 * l1 * l2 * v3 + l0 * l1 * v2 + l0 * v1 + v0) := by rw [hG]; field_simp; ring
    rw [e]
    have q01 : l0 * l1 ≤ 1 := mul_le_one₀ c0 b1.le c1
    have q012 : l0 * l1 * l2 ≤ 1 := mul_le_one₀ q01 b2.le c2
    have q23 : l2 * l3 ≤ 1 := mul_le_one₀ c2 b3.le c3
    have q123 : l1 * (l2 * l3) ≤ 1 := mul_le_one₀ c1 (by positivity) q23
    have q : l0 * l1 * l2 * l3 ≤ 1 := mul_le_one₀ q012 b3.le c3
    have r3 : v3 * (l0 * l1 * l2 * l3) ≤ l0 * l1 * l2 * v3 := by have := mul_le_mul_of_nonneg_left c3 (show 0 ≤ l0 * l1 * l2 * v3 by positivity); linarith
    have r2 : v2 * (l0 * l1 * l2 * l3) ≤ l0 * l1 * v2 := by have := mul_le_mul_of_nonneg_left q23 (show 0 ≤ l0 * l1 * v2 by positivity); linarith
    have r1 : v1 * (l0 * l1 * l2 * l3) ≤ l0 * v1 := by have := mul_le_mul_of_nonneg_left q123 (show 0 ≤ l0 * v1 by positivity); linarith
    have r0 : v0 * (l0 * l1 * l2 * l3) ≤ v0 := mul_le_of_le_one_right d0 q
    have : (v0 + v1 + v2 + v3) * (l0 * l1 * l2 * l3) ≤ l0 * l1 * l2 * v3 + l0 * l1 * v2 + l0 * v1 + v0 := by linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * j by positivity)
    have : 0 ≤ l0 * l1 * l2 * l3 * g * (1 + T) := by positivity
    linarith
  have F := Fh_nonneg h p
  rw [le_div_iff₀ p0] at s0
  calc _ = Fh S p * (2 * j * (v0 + v1 + v2 + v3) * (l0 * l1 * l2 * l3)) := by ring
    _ ≤ Fh S p * (G * (1 + T)) := mul_le_mul_of_nonneg_left low F
    _ = Fh S p * G * (1 + T) := by ring
    _ ≤ 1 * (1 + T) := mul_le_mul_of_nonneg_right s0 (by linarith)
    _ = _ := one_mul _

end

end DSTriviality.Flat
