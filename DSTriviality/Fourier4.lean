import DSTriviality.Waves
import DSTriviality.FlatMMS

/-!
# The Fourier transform of the two-point function

For a function `S ≥ 0` on `ℤ⁴` that is summable, symmetric, and reflection positive for the planes orthogonal to a coordinate axis and to a diagonal (`Fld`),
the Fourier transform `Fh S` is nonnegative and decreasing in every `|p_i|` (`Fh_anti`); `(1 - cos p_i) Fh S` is increasing (`Fh_mono`);
`Fh(2a, 0, r, s) ≤ 2 Fh(a, a, r, s)` (`Fh_half`); this is Proposition 5.4 of Aizenman and Duminil-Copin.  Hence `Fh(q/m) ≤ 32 π² m² Fh(q)` (`Fh_scale`),
the form of (5.33) used here.
-/

open Finset Filter Topology

namespace DSTriviality.Flat

open Current Hankel

/-- The point with the coordinates `n + y₀`, `n - y₀`, `y₁`, `y₂`. -/
def dpt (n : ℤ) (y : Fin 3 → ℤ) : Z4 := ![n + y 0, n - y 0, y 1, y 2]

/-- A summable symmetric reflection positive function. -/
structure Fld (S : Z4 → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ S x
  sum : Summable S
  perm : ∀ (σ : Equiv.Perm (Fin 4)) x, S (fun i => x (σ i)) = S x
  ax : Dir fun n (y : Fin 3 → ℤ) => S (Fin.cons n y : Fin 4 → ℤ)
  dg : Dir fun n (y : Fin 3 → ℤ) => S (dpt n y)

/-- The Fourier transform. -/
noncomputable def Fh (S : Z4 → ℝ) (p : Fin 4 → ℝ) : ℝ := ∑' x, S x * Real.cos (dt p x)

variable {S : Z4 → ℝ} (h : Fld S)
include h

lemma Fld.bd {g : Z4 → ℝ} (hg : ∀ x, |g x| ≤ 1) : Summable fun x => S x * g x :=
  Summable.of_norm_bounded h.sum fun x => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h.nonneg _)]
    exact mul_le_of_le_one_right (h.nonneg _) (hg x)

lemma Fh_cont : Continuous (Fh S) := by
  refine continuous_tsum (fun x => ?_) h.sum fun x p => ?_
  · unfold dt; fun_prop
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h.nonneg _)]
    exact mul_le_of_le_one_right (h.nonneg _) (Real.abs_cos_le_one _)

lemma Fh_perm (σ : Equiv.Perm (Fin 4)) (p : Fin 4 → ℝ) : Fh S (fun i => p (σ i)) = Fh S p := by
  unfold Fh
  rw [← (Equiv.arrowCongr σ (Equiv.refl ℤ)).symm.tsum_eq]
  refine tsum_congr fun x => ?_
  have e : (Equiv.arrowCongr σ (Equiv.refl ℤ)).symm x = fun i => x (σ i) := rfl
  rw [e, h.perm σ x]
  congr 2
  exact Equiv.sum_comp σ fun i => p i * x i

omit h in
lemma Fh_cons (p : ℝ) (q : Fin 3 → ℝ) : Fh S (Fin.cons p q : Fin 4 → ℝ) = TF (fun n (y : Fin 3 → ℤ) => S (Fin.cons n y : Fin 4 → ℤ)) p q := by
  unfold Fh TF
  rw [← (Fin.consEquiv fun _ : Fin 4 => ℤ).tsum_eq]
  refine tsum_congr fun x => ?_
  have : dt (Fin.cons p q : Fin 4 → ℝ) (Fin.cons x.1 x.2 : Fin 4 → ℤ) = p * x.1 + dt q x.2 := by
    unfold dt; rw [Fin.sum_univ_succ]; simp
  change S (Fin.cons x.1 x.2 : Fin 4 → ℤ) * Real.cos (dt _ (Fin.cons x.1 x.2 : Fin 4 → ℤ)) = _
  rw [this]

lemma Fh_nonneg (p : Fin 4 → ℝ) : 0 ≤ Fh S p := by
  rw [← Fin.cons_self_tail p, Fh_cons]; exact h.ax.nn _ _

/-- Exchange of the coordinates `0` and `i`. -/
lemma Fh_swap (i : Fin 4) (p : Fin 4 → ℝ) : Fh S p = Fh S (Fin.cons (p i) fun j => p (Equiv.swap 0 i j.succ) : Fin 4 → ℝ) := by
  rw [← Fh_perm h (Equiv.swap 0 i) p]
  congr 1
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp

omit h in
lemma swap_ne {i : Fin 4} (j : Fin 3) : Equiv.swap 0 i j.succ ≠ i := fun k => by
  have := congrArg (Equiv.swap 0 i) k
  rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
  exact Fin.succ_ne_zero _ this

lemma Fh_one {p q : Fin 4 → ℝ} (i : Fin 4) (hi : Real.cos (q i) ≤ Real.cos (p i)) (ho : ∀ l, l ≠ i → p l = q l) : Fh S q ≤ Fh S p := by
  rw [Fh_swap h i p, Fh_swap h i q, Fh_cons, Fh_cons, show (fun j : Fin 3 => p (Equiv.swap 0 i j.succ)) = fun j => q (Equiv.swap 0 i j.succ) from funext fun j => ho _ (swap_ne j)]
  exact h.ax.anti _ hi

/-- `(1 - cos p_i) Fh(p)` is increasing in `|p_i|`. -/
theorem Fh_mono {p q : Fin 4 → ℝ} (i : Fin 4) (hi : Real.cos (q i) ≤ Real.cos (p i)) (ho : ∀ l, l ≠ i → p l = q l) :
    (1 - Real.cos (p i)) * Fh S p ≤ (1 - Real.cos (q i)) * Fh S q := by
  rw [Fh_swap h i p, Fh_swap h i q, Fh_cons, Fh_cons, show (fun j : Fin 3 => p (Equiv.swap 0 i j.succ)) = fun j => q (Equiv.swap 0 i j.succ) from funext fun j => ho _ (swap_ne j)]
  exact h.ax.mono _ hi

/-- **`Fh` is decreasing in every `|p_i|`.** -/
theorem Fh_anti (p q : Fin 4 → ℝ) (hc : ∀ i, Real.cos (q i) ≤ Real.cos (p i)) : Fh S q ≤ Fh S p := by
  have all : ∀ s : Finset (Fin 4), Fh S (fun l => if l ∈ s then q l else p l) ≤ Fh S p := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      refine (Fh_one h i (p := fun l => if l ∈ s then q l else p l) ?_ fun l hl => ?_).trans ih
      · simp only [hi, ite_false, mem_insert_self, ite_true]; exact hc i
      · simp only [mem_insert, hl, false_or]
  simpa using all univ

/-- The sum over the even sublattice. -/
lemma dg_eq (u v r s : ℝ) : 2 * TF (fun n (y : Fin 3 → ℤ) => S (dpt n y)) u ![v, r, s]
    = Fh S ![(u + v) / 2, (u - v) / 2, r, s] + Fh S ![(u + v) / 2 + Real.pi, (u - v) / 2 + Real.pi, r, s] := by
  set p : Fin 4 → ℝ := ![(u + v) / 2, (u - v) / 2, r, s] with hp
  set g : Z4 → ℝ := fun x => S x * ((Real.cos (dt p x) * (1 + Real.cos ((x 0 + x 1 : ℤ) * Real.pi)))) with hg
  have sinz : ∀ m : ℤ, Real.sin (m * Real.pi) = 0 := Real.sin_int_mul_pi
  have b : ∀ x : Z4, |Real.cos (dt p x) * Real.cos ((x 0 + x 1 : ℤ) * Real.pi)| ≤ 1 := fun x => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _)
  have R : Fh S p + Fh S ![(u + v) / 2 + Real.pi, (u - v) / 2 + Real.pi, r, s] = ∑' x, g x := by
    have e : ∀ x : Z4, dt ![(u + v) / 2 + Real.pi, (u - v) / 2 + Real.pi, r, s] x = dt p x + (x 0 + x 1 : ℤ) * Real.pi := fun x => by
      simp only [dt, hp, Fin.sum_univ_four]; simp; ring
    unfold Fh
    simp only [e, Real.cos_add, sinz, mul_zero, sub_zero]
    rw [← (h.bd fun x => Real.abs_cos_le_one _).tsum_add (h.bd b)]
    exact tsum_congr fun x => by simp only [hg]; ring
  rw [R]
  have inj : Function.Injective fun x : ℤ × (Fin 3 → ℤ) => dpt x.1 x.2 := fun x y e => by
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    have e3 := congrFun e 3
    simp only [dpt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3
    refine Prod.ext (by omega) (funext fun j => ?_)
    fin_cases j
    · change x.2 0 = y.2 0; omega
    · exact e2
    · exact e3
  rw [← inj.tsum_eq fun x hx => ?_]
  · unfold TF
    rw [← tsum_mul_left]
    refine tsum_congr fun x => ?_
    have e1 : dt p (dpt x.1 x.2) = u * x.1 + dt ![v, r, s] x.2 := by
      simp only [dt, hp, dpt, Fin.sum_univ_four, Fin.sum_univ_three]; simp; ring
    have e2 : dpt x.1 x.2 0 + dpt x.1 x.2 1 = 2 * x.1 := by simp [dpt]; ring
    have e3 : Real.cos (((2 * x.1 : ℤ) : ℝ) * Real.pi) = 1 := by
      have := Real.cos_int_mul_two_pi x.1
      rw [← this]; push_cast; ring_nf
    simp only [hg]
    rw [e1, e2, e3]; ring
  · by_contra k
    refine hx ?_
    have odd : Odd (x 0 + x 1) := by
      rw [← Int.not_even_iff_odd]
      rintro ⟨n, hn⟩
      refine k ⟨(n, ![x 0 - n, x 2, x 3]), ?_⟩
      ext j
      fin_cases j
      · change n + (x 0 - n) = x 0; ring
      · change n - (x 0 - n) = x 1; omega
      · rfl
      · rfl
    obtain ⟨n, hn⟩ := odd
    have : Real.cos ((x 0 + x 1 : ℤ) * Real.pi) = -1 := by
      rw [hn]
      have := Real.cos_int_mul_two_pi_add_pi n
      rw [← this]; push_cast; ring_nf
    simp only [hg, this]; ring

/-- **Monotonicity along the diagonal.** -/
theorem Fh_half {a : ℝ} (ha : 0 ≤ Real.cos a) (r s : ℝ) : Fh S ![2 * a, 0, r, s] ≤ 2 * Fh S ![a, a, r, s] := by
  have k := h.dg.anti ![2 * a, r, s] (p := 0) (p' := 2 * a) (by rw [Real.cos_zero]; exact Real.cos_le_one _)
  have e1 := dg_eq h (2 * a) (2 * a) r s
  have e2 := dg_eq h 0 (2 * a) r s
  rw [show (2 * a + 2 * a) / 2 = 2 * a by ring, show (2 * a - 2 * a) / 2 = 0 by ring] at e1
  rw [show (0 + 2 * a) / 2 = a by ring, show (0 - 2 * a) / 2 = -a by ring] at e2
  have n := Fh_nonneg h ![2 * a + Real.pi, 0 + Real.pi, r, s]
  have b1 : Fh S ![a, -a, r, s] ≤ Fh S ![a, a, r, s] := Fh_anti h _ _ fun i => by fin_cases i <;> simp
  have b2 : Fh S ![a + Real.pi, -a + Real.pi, r, s] ≤ Fh S ![a, a, r, s] := Fh_anti h _ _ fun i => by
    fin_cases i
    · change Real.cos (a + Real.pi) ≤ Real.cos a; rw [Real.cos_add_pi]; linarith
    · change Real.cos (-a + Real.pi) ≤ Real.cos a; rw [Real.cos_add_pi, Real.cos_neg]; linarith
    · exact le_rfl
    · exact le_rfl
  linarith

omit h in
lemma cos_abs_le {s t : ℝ} (h1 : |s| ≤ |t|) (h2 : |t| ≤ Real.pi) : Real.cos t ≤ Real.cos s := by
  rw [← Real.cos_abs t, ← Real.cos_abs s]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) h2 h1

/-- **The sliding-scale bound for one momentum.** -/
theorem Fh_scale {m : ℕ} (hm : 1 ≤ m) (q : Fin 4 → ℝ) (hq : ∀ i, |q i| ≤ Real.pi / 4) : Fh S (fun i => q i / m) ≤ 32 * Real.pi ^ 2 * m ^ 2 * Fh S q := by
  have pi0 := Real.pi_pos
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => |q i|) univ_nonempty
  set a := |q i| with ha
  have a0 : 0 ≤ a := abs_nonneg _
  have a4 : a ≤ Real.pi / 4 := hq i
  -- the largest coordinate only
  have s1 : Fh S (fun i => q i / m) ≤ Fh S ![a / m, 0, 0, 0] := by
    rw [Fh_swap h i]
    refine Fh_anti h _ _ fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · change Real.cos (q i / m) ≤ Real.cos (a / m)
      rw [← Real.cos_abs (q i / m), abs_div, abs_of_nonneg (by linarith : (0 : ℝ) ≤ m)]
    · have : (![a / m, 0, 0, 0] : Fin 4 → ℝ) j.succ = 0 := by fin_cases j <;> rfl
      rw [this, Real.cos_zero]; exact Real.cos_le_one _
  have s4 : Fh S ![a, a, a, a] ≤ Fh S q := Fh_anti h _ _ fun j => by
    have e : (![a, a, a, a] : Fin 4 → ℝ) j = a := by fin_cases j <;> rfl
    rw [e]; exact cos_abs_le ((hi j (mem_univ _)).trans (le_abs_self _)) (by rw [abs_of_nonneg a0]; linarith)
  have s3 : Fh S ![4 * a, 0, 0, 0] ≤ 8 * Fh S ![a, a, a, a] := by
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
  have s2 : Fh S ![a / m, 0, 0, 0] ≤ 4 * Real.pi ^ 2 * m ^ 2 * Fh S ![4 * a, 0, 0, 0] := by
    rcases a0.eq_or_lt with z | z
    · rw [← z, zero_div, mul_zero]
      refine le_mul_of_one_le_left (Fh_nonneg h _) ?_
      have : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ m1
      nlinarith
    have am : a / m ≤ a := div_le_self a0 m1
    have am0 : 0 < a / m := by positivity
    have k := Fh_mono h (p := ![a / m, 0, 0, 0]) (q := ![4 * a, 0, 0, 0]) 0 (by
      change Real.cos (4 * a) ≤ Real.cos (a / m)
      exact cos_abs_le (by rw [abs_of_pos am0, abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)) fun l hl => by
        fin_cases l
        · exact absurd rfl hl
        · rfl
        · rfl
        · rfl
    change (1 - Real.cos (a / m)) * _ ≤ (1 - Real.cos (4 * a)) * _ at k
    have u := Real.one_sub_sq_div_two_le_cos (x := 4 * a)
    have l : 2 / Real.pi ^ 2 * (a / m) ^ 2 ≤ 1 - Real.cos (a / m) := by
      have k1 := Real.mul_le_sin (x := a / m / 2) (by positivity) (by linarith)
      have k2 := pow_le_pow_left₀ (by positivity) k1 2
      have k3 := Real.cos_sq (a / m / 2)
      have k4 := Real.sin_sq_add_cos_sq (a / m / 2)
      have e : (2 / Real.pi * (a / m / 2)) ^ 2 = 1 / 2 * (2 / Real.pi ^ 2 * (a / m) ^ 2) := by field_simp
      rw [show 2 * (a / m / 2) = a / m by ring] at k3
      rw [e] at k2; linarith
    have F0 := Fh_nonneg h ![4 * a, 0, 0, 0]
    have G0 := Fh_nonneg h ![a / m, 0, 0, 0]
    have k1 : 2 / Real.pi ^ 2 * (a / m) ^ 2 * Fh S ![a / m, 0, 0, 0] ≤ 8 * a ^ 2 * Fh S ![4 * a, 0, 0, 0] :=
      (mul_le_mul_of_nonneg_right (by linarith) G0).trans (k.trans (mul_le_mul_of_nonneg_right (by nlinarith) F0))
    have e : 2 / Real.pi ^ 2 * (a / m) ^ 2 * Fh S ![a / m, 0, 0, 0] = 2 * a ^ 2 / (Real.pi ^ 2 * m ^ 2) * Fh S ![a / m, 0, 0, 0] := by field_simp
    rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at k1
    have a2 : 0 < 2 * a ^ 2 := by positivity
    refine le_of_mul_le_mul_left (k1.trans_eq ?_) a2
    ring
  calc _ ≤ 4 * Real.pi ^ 2 * m ^ 2 * Fh S ![4 * a, 0, 0, 0] := s1.trans s2
    _ ≤ 4 * Real.pi ^ 2 * m ^ 2 * (8 * Fh S q) := by gcongr; exact s3.trans (by linarith)
    _ = _ := by ring

end DSTriviality.Flat
