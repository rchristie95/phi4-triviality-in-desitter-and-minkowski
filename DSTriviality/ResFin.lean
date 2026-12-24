module

public import DSTriviality.FlowLow
public import DSTriviality.BFFin
public import DSTriviality.PhiBound

/-!
# The resolvent with weights, and the logarithm of the bubble

* `super_r`: the resolvent `(1 - A)⁻¹` on functions bounded by a supersolution, from the right.
* `col_two`: the columns of `R = (1 - G v)⁻¹ G` in the norm `∑ v b²` (Schur's test).
* `err_fin`: the error term of `low_fin`, smeared.
* `bub_low`: `∑ᵤ u₃⁻² g(u,w)² ≤ C w₃⁻² log`.
-/

@[expose] public section

open Finset Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Exit

open Dom (super)

section fin
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma super_r {A : Matrix ι ι ℝ} (A0 : EntryNonneg A) {p : ι → ℝ} (p0 : ∀ x, 0 < p x) {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ < 1) (h : ∀ x, ∑ y, A x y * p y ≤ θ * p x) :
    (Summable fun n : ℕ => A ^ n) ∧ EntryNonneg (1 - A)⁻¹ ∧ IsUnit (1 - A).det ∧ ∀ {g : ι → ℝ} {C : ℝ}, 0 ≤ C → (∀ x, |g x| ≤ C * p x) → ∀ x, |∑ y, (1 - A)⁻¹ x y * g y| ≤ C / (1 - θ) * p x := by
  obtain ⟨S, R, U⟩ := super (A := A.transpose) (fun x y => A0 y x) p0 θ0 θ1 fun y => by
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) (h y)
    rw [Matrix.transpose_apply, mul_comm]
  have e : (1 - A.transpose)⁻¹ = ((1 - A)⁻¹).transpose := by rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one]
  rw [e] at R U
  have S' : Summable fun n : ℕ => A ^ n := by
    have : (fun n : ℕ => A ^ n) = fun n => (A.transpose ^ n).transpose := by funext n; rw [← Matrix.transpose_pow, Matrix.transpose_transpose]
    rw [this]; exact S.matrix_transpose
  have R' : EntryNonneg (1 - A)⁻¹ := fun x y => R y x
  refine ⟨S', R', by simpa using res_isUnit A0 S' (s := 1) (by simp), fun {g C} C0 hg x => ?_⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) (U (g := fun y => |g y|) C0 hg x)
  rw [abs_mul, abs_of_nonneg (R' x y), mul_comm]; rfl

/-- Cauchy-Schwarz with weights. -/
lemma cs_w (a b p : ι → ℝ) (a0 : ∀ y, 0 ≤ a y) (p0 : ∀ y, 0 < p y) : (∑ y, a y * b y) ^ 2 ≤ (∑ y, a y * p y) * ∑ y, a y * (b y ^ 2 / p y) := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => mul_nonneg (a0 y) (p0 y).le) (fun y _ => mul_nonneg (a0 y) (div_nonneg (sq_nonneg _) (p0 y).le)) fun y _ => ?_
  have := (p0 y).ne'; exact le_of_eq (by field_simp)

/-- **Schur's test for the columns of the resolvent.** -/
lemma col_two {G : Matrix ι ι ℝ} (G0 : EntryNonneg G) (Gs : ∀ x y, G x y = G y x) {v p : ι → ℝ} (v0 : ∀ x, 0 ≤ v x) (p0 : ∀ x, 0 < p x) {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ < 1)
    (h : ∀ x, ∑ y, G x y * v y * p y ≤ θ * p x) {b a : ι → ℝ} (e : ∀ x, b x = a x + ∑ y, G x y * v y * b y) :
    (1 - θ) ^ 2 * ∑ x, v x * b x ^ 2 ≤ ∑ x, v x * a x ^ 2 := by
  have GV : ∀ x y, 0 ≤ G x y * v y := fun x y => mul_nonneg (G0 x y) (v0 y)
  set m : ι → ℝ := fun x => ∑ y, G x y * v y * b y with hm
  set N := ∑ x, v x * b x ^ 2 with hN
  have N0 : 0 ≤ N := sum_nonneg fun x _ => mul_nonneg (v0 x) (sq_nonneg _)
  have M : ∑ x, v x * m x ^ 2 ≤ θ ^ 2 * N := by
    calc _ ≤ ∑ x, v x * (θ * p x * ∑ y, G x y * v y * (b y ^ 2 / p y)) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          ((cs_w (fun y => G x y * v y) b p (GV x) p0).trans (mul_le_mul_of_nonneg_right (h x) (sum_nonneg fun y _ => mul_nonneg (GV x y) (div_nonneg (sq_nonneg _) (p0 y).le)))) (v0 x)
      _ = θ * ∑ y, v y * (b y ^ 2 / p y) * ∑ x, G y x * v x * p x := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [Gs y x]; ring
      _ ≤ θ * ∑ y, v y * (b y ^ 2 / p y) * (θ * p y) := mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (mul_nonneg (v0 y) (div_nonneg (sq_nonneg _) (p0 y).le))) θ0
      _ = _ := by rw [mul_sum, hN, mul_sum]; exact sum_congr rfl fun y _ => by have := (p0 y).ne'; field_simp
  rcases θ0.eq_or_lt with z | θp
  · rw [← z] at M ⊢
    have M0 : ∑ x, v x * m x ^ 2 = 0 := le_antisymm (by linarith) (sum_nonneg fun x _ => mul_nonneg (v0 x) (sq_nonneg _))
    have each := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (v0 x) (sq_nonneg (m x))).1 M0
    rw [sub_zero, one_pow, one_mul]
    refine sum_le_sum fun x _ => le_of_eq ?_
    rcases mul_eq_zero.1 (each x (mem_univ x)) with k | k
    · rw [k, zero_mul, zero_mul]
    · have k' : m x = 0 := pow_eq_zero_iff two_ne_zero |>.1 k
      have : b x = a x := by rw [e x]; change a x + m x = _; rw [k', add_zero]
      rw [this]
  -- `b² ≤ a²/(1-θ) + m²/θ`
  have c1 : 0 < 1 - θ := by linarith
  have pt : ∀ x, v x * b x ^ 2 ≤ 1 / (1 - θ) * (v x * a x ^ 2) + 1 / θ * (v x * m x ^ 2) := fun x => by
    have : b x = a x + m x := e x
    have k : b x ^ 2 ≤ 1 / (1 - θ) * a x ^ 2 + 1 / θ * m x ^ 2 := by
      rw [this, ← sub_nonneg]
      have : 1 / (1 - θ) * a x ^ 2 + 1 / θ * m x ^ 2 - (a x + m x) ^ 2 = (θ * a x - (1 - θ) * m x) ^ 2 / (θ * (1 - θ)) := by field_simp; ring
      rw [this]; positivity
    calc _ ≤ v x * (1 / (1 - θ) * a x ^ 2 + 1 / θ * m x ^ 2) := mul_le_mul_of_nonneg_left k (v0 x)
      _ = _ := by ring
  have s := sum_le_sum fun x (_ : x ∈ univ) => pt x
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hN] at s
  have s2 : 1 / θ * ∑ x, v x * m x ^ 2 ≤ θ * N := by
    refine (mul_le_mul_of_nonneg_left M (by positivity)).trans (le_of_eq ?_); field_simp
  have s3 : (1 - θ) * N ≤ 1 / (1 - θ) * ∑ x, v x * a x ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left s3 c1.le
  rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel c1.ne', one_mul, ← sq] at this
  exact this

/-- **The error of `low_fin`, smeared.** -/
lemma err_fin {G : Matrix ι ι ℝ} (G0 : EntryNonneg G) (Gs : ∀ x y, G x y = G y x) {v F p β : ι → ℝ} (v0 : ∀ x, 0 ≤ v x) (F0 : ∀ x, 0 < F x) (p0 : ∀ x, 0 < p x) {θ B Λ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ < 1) (B0 : 0 ≤ B)
    (hF : ∀ y, ∑ x, F x * (G x y * v y) ≤ θ * F y) (hp : ∀ x, ∑ y, G x y * v y * p y ≤ θ * p x) (hB : ∀ w, ∑ x, F x * G x w ≤ B * p w) (hΛ : ∀ w, ∑ u, v u * G u w ^ 2 ≤ Λ * β w)
    {r R : Matrix ι ι ℝ} (hr : r = (1 - G * Matrix.diagonal v)⁻¹) (hR : R = r * G) {f h : ι → ℝ} (f0 : ∀ x, 0 ≤ f x) (h0 : ∀ x, 0 ≤ h x) {Cf Ch : ℝ} (Cf0 : 0 ≤ Cf) (Ch0 : 0 ≤ Ch) (hf : ∀ x, f x ≤ Cf * F x) (hh : ∀ x, h x ≤ Ch * F x) :
    ∑ x, ∑ y, f x * h y * ∑ w, (r * R) x w * (r * R) y w * ∑ u, v u * R u w ^ 2 ≤ Cf * Ch * B ^ 2 * Λ / (1 - θ) ^ 6 * ∑ w, p w ^ 2 * β w := by
  have c1 : 0 < 1 - θ := by linarith
  have AV : ∀ x y, (G * Matrix.diagonal v) x y = G x y * v y := fun x y => by rw [Matrix.mul_diagonal]
  have K0 : EntryNonneg (G * Matrix.diagonal v) := fun x y => by rw [AV]; exact mul_nonneg (G0 x y) (v0 y)
  obtain ⟨S, r0, up⟩ := super K0 F0 θ0 θ1 fun y => by simp only [AV]; exact hF y
  obtain ⟨-, -, U, -⟩ := super_r K0 p0 θ0 θ1 fun x => by simp only [AV]; exact hp x
  rw [← hr] at r0 up
  have R0 : EntryNonneg R := by rw [hR]; exact r0.mul G0
  -- the legs
  have leg : ∀ {f : ι → ℝ} {Cf : ℝ}, (∀ x, 0 ≤ f x) → 0 ≤ Cf → (∀ x, f x ≤ Cf * F x) → ∀ w, 0 ≤ ∑ x, f x * (r * R) x w ∧ ∑ x, f x * (r * R) x w ≤ Cf / (1 - θ) ^ 2 * (B * p w) := fun {f Cf} f0 Cf0 hf w => by
    refine ⟨sum_nonneg fun x _ => mul_nonneg (f0 x) ((r0.mul R0) x w), ?_⟩
    have a := up (div_nonneg Cf0 c1.le) (up Cf0 hf)
    have e : ∑ x, f x * (r * R) x w = ∑ z, Matrix.vecMul (Matrix.vecMul f r) r z * G z w := by
      change (Matrix.vecMul f (r * R)) w = (Matrix.vecMul (Matrix.vecMul (Matrix.vecMul f r) r) G) w
      rw [hR, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
    rw [e]
    calc _ ≤ ∑ z, Cf / (1 - θ) / (1 - θ) * F z * G z w := sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (a z) (G0 z w)
      _ = Cf / (1 - θ) ^ 2 * ∑ z, F z * G z w := by rw [mul_sum]; exact sum_congr rfl fun z _ => by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB w) (by positivity)
  -- the bubble
  have bub : ∀ w, 0 ≤ ∑ u, v u * R u w ^ 2 ∧ ∑ u, v u * R u w ^ 2 ≤ 1 / (1 - θ) ^ 2 * (Λ * β w) := fun w => by
    refine ⟨sum_nonneg fun u _ => mul_nonneg (v0 u) (sq_nonneg _), ?_⟩
    have id : R = G + (G * Matrix.diagonal v) * R := by
      have : (1 - G * Matrix.diagonal v) * R = G := by rw [hR, hr, ← mul_assoc, Matrix.mul_nonsing_inv _ U, one_mul]
      rw [sub_mul, one_mul] at this
      exact sub_eq_iff_eq_add.1 this
    have := col_two G0 Gs v0 p0 θ0 θ1 hp (b := fun u => R u w) (a := fun u => G u w) fun x => by
      have k := congrFun (congrFun id x) w
      rw [Matrix.add_apply, Matrix.mul_apply] at k
      simp only [AV] at k
      exact k
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact this.trans (hΛ w)
  have e : ∑ x, ∑ y, f x * h y * ∑ w, (r * R) x w * (r * R) y w * ∑ u, v u * R u w ^ 2 = ∑ w, (∑ x, f x * (r * R) x w) * (∑ y, h y * (r * R) y w) * ∑ u, v u * R u w ^ 2 := by
    calc _ = ∑ x, ∑ w, ∑ y, (f x * (r * R) x w) * (h y * (r * R) y w) * ∑ u, v u * R u w ^ 2 := sum_congr rfl fun x _ => by
          simp only [mul_sum (s := univ) (f := fun w => (r * R) x w * _ * _)]
          rw [sum_comm]; exact sum_congr rfl fun w _ => sum_congr rfl fun y _ => by ring
      _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun w _ => by rw [sum_mul_sum, sum_mul]; exact sum_congr rfl fun x _ => by rw [sum_mul]
  rw [e, mul_sum]
  refine sum_le_sum fun w _ => ?_
  obtain ⟨a0, a1⟩ := leg f0 Cf0 hf w
  obtain ⟨b0, b1⟩ := leg h0 Ch0 hh w
  obtain ⟨d0, d1⟩ := bub w
  refine (mul_le_mul (mul_le_mul a1 b1 b0 (a0.trans a1)) d1 d0 (mul_nonneg (a0.trans a1) (b0.trans b1))).trans (le_of_eq ?_)
  field_simp

end fin

/-! ### The bubble -/

open Current Flat
open GS (nphi nphi_law)

section bub
variable {l mu : ℝ} {J : ℝ≥0} (hl : 0 < l)
include hl

lemma g0_sq {C : ℝ} (I : IR l mu J C) (k : ℕ) : ∑ v ∈ zb (2 ^ k), g0 l mu J v ^ 2 ≤ 16 * C ^ 2 * (k + 1) := by
  have C1 := I.one
  induction k with
  | zero =>
    have b : ∀ v, g0 l mu J v ≤ C := fun v => by
      by_cases h : v = 0
      · rw [h]; exact I.zero
      · refine (I.far v h).trans (div_le_self (by linarith) ?_)
        have : (1 : ℝ) ≤ nrm v := by exact_mod_cast nrm_pos h
        nlinarith
    have s := I.sum 1 le_rfl
    calc _ ≤ ∑ v ∈ zb (2 ^ 0), C * g0 l mu J v := sum_le_sum fun v _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (b v) (g0_nn hl v)
      _ = C * ∑ v ∈ zb 1, g0 l mu J v := by rw [mul_sum, pow_zero]
      _ ≤ C * (C * ((1 : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left s (by linarith)
      _ ≤ _ := by push_cast; nlinarith [sq_nonneg C]
  | succ k ih =>
    have sub : zb (2 ^ k) ⊆ zb (2 ^ (k + 1)) := fun v hv => mem_zb.2 ((mem_zb.1 hv).trans (Nat.pow_le_pow_right two_pos k.le_succ))
    rw [← sum_sdiff sub]
    have p : (0 : ℝ) < 2 ^ k := by positivity
    have out : ∑ v ∈ zb (2 ^ (k + 1)) \ zb (2 ^ k), g0 l mu J v ^ 2 ≤ 4 * C ^ 2 := by
      calc _ ≤ ∑ v ∈ zb (2 ^ (k + 1)) \ zb (2 ^ k), C / (2 ^ k) ^ 2 * g0 l mu J v := sum_le_sum fun v hv => by
            have n : 2 ^ k < nrm v := by have := (mem_sdiff.1 hv).2; rw [mem_zb] at this; omega
            have n' : (2 : ℝ) ^ k ≤ nrm v := by exact_mod_cast n.le
            have h0 : v ≠ 0 := fun h => by rw [h, nrm_zero] at n; exact absurd n (Nat.not_lt_zero _)
            rw [sq]
            exact mul_le_mul_of_nonneg_right ((I.far v h0).trans (div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_left₀ p.le n' 2))) (g0_nn hl v)
        _ ≤ C / (2 ^ k) ^ 2 * ∑ v ∈ zb (2 ^ (k + 1)), g0 l mu J v := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sdiff_subset fun v _ _ => g0_nn hl v) (by positivity)
        _ ≤ C / (2 ^ k) ^ 2 * (C * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (I.sum _ (Nat.one_le_two_pow)) (by positivity)
        _ = _ := by push_cast; rw [pow_succ]; field_simp; ring
    push_cast
    nlinarith [sq_nonneg C]

/-- **The logarithm of the bubble**, with the weight of the half-space. -/
lemma bub_low {C : ℝ} (I : IR l mu J C) (J0 : 0 < J) {V : Finset Z4} {H : ℕ} (hV : ∀ x ∈ V, 1 ≤ x 3 ∧ x 3 ≤ H)
    (P : ∀ r : ℕ, 0 < r → 4 * r ≤ H + 3 → 1 ≤ ph l mu J r ∧ (ph l mu J r - 1) * (1 + Real.log (1 + H)) ≤ 1 / 1024) :
    ∀ w ∈ V, ∑ u ∈ V, ((u 3 : ℝ) ^ 2)⁻¹ * gg l mu J V u w ^ 2 ≤ 2 ^ 17 * C ^ 2 * (1 + Real.log (1 + H)) * ((w 3 : ℝ) ^ 2)⁻¹ := by
  intro w hw
  have C1 := I.one
  have w1 : (1 : ℝ) ≤ w 3 := by exact_mod_cast (hV w hw).1
  have wH : (w 3 : ℝ) ≤ H := by exact_mod_cast (hV w hw).2
  have H0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have X0 : 0 ≤ Real.log (1 + H) := Real.log_nonneg (by linarith)
  set X := 1 + Real.log (1 + H) with hX
  have hts : ∀ y : Z4, ht 3 1 0 y = y 3 := fun y => by unfold ht; ring
  have lg := log_sum hl I J0 (V := V) (i := 3) (σ := 1) (c := 0) (Or.inl rfl) (H := H) (fun y hy => by rw [hts]; exact (hV y hy).1) (fun y hy => by rw [hts]; exact (hV y hy).2) P w hw
  simp only [hts] at lg
  -- the two parts
  have pt : ∀ u ∈ V, ((u 3 : ℝ) ^ 2)⁻¹ * gg l mu J V u w ^ 2 ≤ 4 * ((w 3 : ℝ) ^ 2)⁻¹ * (if u - w ∈ zb H then g0 l mu J (u - w) ^ 2 else 0) + 4 * C * ((w 3 : ℝ) ^ 2)⁻¹ * (gg l mu J V w u * ((u 3 : ℝ) ^ 2)⁻¹) := fun u hu => by
    have u1 : (1 : ℝ) ≤ u 3 := by exact_mod_cast (hV u hu).1
    have gn := gg_nn (mu := mu) (J := J) hl V u w
    have gl := gg_le (mu := mu) (J := J) hl V u w
    have t2 : 0 ≤ 4 * C * ((w 3 : ℝ) ^ 2)⁻¹ * (gg l mu J V w u * ((u 3 : ℝ) ^ 2)⁻¹) := mul_nonneg (by positivity) (mul_nonneg (gg_nn hl _ _ _) (by positivity))
    by_cases near : 2 * (nrm (u - w) : ℤ) ≤ w 3
    · have m : u - w ∈ zb H := mem_zb.2 (by have := (hV w hw).2; omega)
      rw [ite_eq_left m]
      have half : (w 3 : ℝ) ≤ 2 * u 3 := by
        have := le_nrm (u - w) 3; rw [Pi.sub_apply] at this
        have : w 3 ≤ 2 * u 3 := by omega
        exact_mod_cast this
      have i1 : ((u 3 : ℝ) ^ 2)⁻¹ ≤ 4 * ((w 3 : ℝ) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have := mul_le_mul i1 (pow_le_pow_left₀ gn gl 2) (sq_nonneg _) (by positivity)
      linarith
    · have n : (w 3 : ℝ) ≤ 2 * nrm (u - w) := by exact_mod_cast (not_le.1 near).le
      have h0 : u - w ≠ 0 := fun h => by rw [h, nrm_zero] at near; have := (hV w hw).1; push_cast at near; omega
      have np : (0 : ℝ) < nrm (u - w) := by linarith
      have g1 : gg l mu J V u w ≤ 4 * C * ((w 3 : ℝ) ^ 2)⁻¹ := by
        refine gl.trans ((I.far _ h0).trans ?_)
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ w 3) n 2) (by linarith : 0 ≤ C)
        linarith
      have t1 : 0 ≤ 4 * ((w 3 : ℝ) ^ 2)⁻¹ * (if u - w ∈ zb H then g0 l mu J (u - w) ^ 2 else 0) := mul_nonneg (by positivity) (by split_ifs <;> positivity)
      have : ((u 3 : ℝ) ^ 2)⁻¹ * gg l mu J V u w ^ 2 ≤ 4 * C * ((w 3 : ℝ) ^ 2)⁻¹ * (gg l mu J V w u * ((u 3 : ℝ) ^ 2)⁻¹) := by
        rw [gg_symm V w u, sq (gg l mu J V u w)]
        calc _ = gg l mu J V u w * (gg l mu J V u w * ((u 3 : ℝ) ^ 2)⁻¹) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right g1 (mul_nonneg gn (by positivity))
      linarith
  refine (sum_le_sum pt).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have s1 : ∑ u ∈ V, (if u - w ∈ zb H then g0 l mu J (u - w) ^ 2 else 0) ≤ 64 * C ^ 2 * X := by
    have a : ∑ u ∈ V, (if u - w ∈ zb H then g0 l mu J (u - w) ^ 2 else 0) ≤ ∑ v ∈ zb H, g0 l mu J v ^ 2 := by
      rw [← sum_filter]
      calc _ = ∑ v ∈ (V.filter fun u => u - w ∈ zb H).map (Equiv.subRight w).toEmbedding, g0 l mu J v ^ 2 := by rw [sum_map]; rfl
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun v hv => by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
            exact (mem_filter.1 hu).2) fun _ _ _ => sq_nonneg _
    have sub : zb H ⊆ zb (2 ^ Nat.clog 2 H) := fun v hv => mem_zb.2 ((mem_zb.1 hv).trans (Nat.le_pow_clog one_lt_two H))
    refine a.trans ((sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _).trans ((g0_sq hl I _).trans ?_))
    have k2 : (Nat.clog 2 H : ℝ) + 1 ≤ 4 * X := by
      by_cases h1 : H ≤ 1
      · rw [Nat.clog_of_right_le_one h1]; push_cast; linarith
      have a : 2 ^ (Nat.clog 2 H - 1) < H := Nat.pow_pred_clog_lt_self 2 (by omega)
      have b : ((2 : ℝ) ^ (Nat.clog 2 H - 1)) ≤ 1 + H := by
        have : (2 : ℝ) ^ (Nat.clog 2 H - 1) < H := by exact_mod_cast a
        linarith
      have c := Real.log_le_log (by positivity) b
      rw [Real.log_pow] at c
      have d : (Nat.clog 2 H : ℝ) ≤ ((Nat.clog 2 H - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : Nat.clog 2 H ≤ Nat.clog 2 H - 1 + 1)
      have t := Real.log_two_gt_d9
      have n0 : (0 : ℝ) ≤ ((Nat.clog 2 H - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc _ ≤ 16 * C ^ 2 * (4 * X) := mul_le_mul_of_nonneg_left k2 (by positivity)
      _ = _ := by ring
  have s2 : 8192 * C * (1 + Real.log (1 + (w 3 : ℝ))) ≤ 8192 * C * X := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := Real.log_le_log (by linarith) (by linarith : 1 + (w 3 : ℝ) ≤ 1 + H)
    linarith
  have a1 := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ 4 * ((w 3 : ℝ) ^ 2)⁻¹)
  have a2 := mul_le_mul_of_nonneg_left (lg.trans s2) (by positivity : 0 ≤ 4 * C * ((w 3 : ℝ) ^ 2)⁻¹)
  refine (add_le_add a1 a2).trans ?_
  have : 0 ≤ C ^ 2 * X * ((w 3 : ℝ) ^ 2)⁻¹ := by positivity
  linarith
end bub

end DSTriviality.Exit
