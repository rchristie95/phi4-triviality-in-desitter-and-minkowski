module

public import DSTriviality.PhiState
public import DSTriviality.SixComb
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The sign of the six-point Ursell function

`U₆ ≥ 0` for ferromagnetic Ising spins and for `φ⁴` spins (Shlosman proved the signs of all Ursell functions of the Ising model; here only the six-point function is needed, and three copies are enough).

Take three copies `s₀, s₁, s₂` of the system and a cube root of unity `ω`.  Then `3 U₆ = ⟨∏ⱼ t(xⱼ)⟩` with `t = s₀ + ω s₁ + ω² s₂`.  With `m = s₀ + s₁ + s₂`,
`s·s' = (m m' + t t̄' + t̄ t')/3`, and the average of `mᵃ (-t)ᵇ (-t̄)ᶜ` at one site is not negative.  So all terms of the expansion of the exponential are not negative.

* `one_site`: the average at one site.
* `mono_sum`, `cone_exp`: sums of products and exponentials.
* `comb`: the average of the product over the three copies is `3 U₆`.
* `six_ising`, `six_phi`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal ComplexOrder

namespace DSTriviality.Six

open Current (sg free_ising)
open Spin (ising ising_law Tm Law ev)
open PhiFour (pair nsq)

/-- A cube root of unity. -/
def Cub (w : ℂ) : Prop := 1 + w + w ^ 2 = 0

lemma cub_ex : ∃ w, Cub w := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have := h.geom_sum_eq_zero (by norm_num)
  refine ⟨Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)), ?_⟩
  unfold Cub; simpa [Finset.sum_range_succ] using this

lemma Cub.three {w : ℂ} (h : Cub w) : w ^ 3 = 1 := by unfold Cub at h; linear_combination (w - 1) * h

/-! ### One site -/

/-- `m`, `-t`, `-t̄`. -/
def zz (w : ℂ) (u : Fin 3 → ℂ) : Fin 3 → ℂ := ![u 0 + u 1 + u 2, -(u 0 + w * u 1 + w ^ 2 * u 2), -(u 0 + w ^ 2 * u 1 + w * u 2)]

lemma sgv (a : ZMod 2) : sg a = 1 ∨ sg a = -1 := by unfold sg; split_ifs <;> simp

lemma cube_nonneg {z : ℂ} (h : z ^ 3 = 1) : 0 ≤ 1 + z + z ^ 2 := by
  have : (z - 1) * (1 + z + z ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with k | k
  · have : z = 1 := by linear_combination k
    subst this; norm_num
  · rw [k]

lemma sign_nonneg (n : ℕ) : (0 : ℂ) ≤ 1 + (-1) ^ n := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow]; norm_num
  · rw [h.neg_one_pow]; norm_num

/-- **The average at one site is not negative.** -/
lemma one_site {w : ℂ} (hw : Cub w) (a b c : ℕ) :
    0 ≤ ∑ u : Fin 3 → ZMod 2, zz w (fun k => (sg (u k) : ℂ)) 0 ^ a * zz w (fun k => (sg (u k) : ℂ)) 1 ^ b * zz w (fun k => (sg (u k) : ℂ)) 2 ^ c := by
  have s0 : sg 0 = 1 := by simp [sg]
  have s1 : sg 1 = -1 := by simp [sg]
  have h3 := hw.three
  have hw' : 1 + w + w ^ 2 = 0 := hw
  have e : ∑ u : Fin 3 → ZMod 2, zz w (fun k => (sg (u k) : ℂ)) 0 ^ a * zz w (fun k => (sg (u k) : ℂ)) 1 ^ b * zz w (fun k => (sg (u k) : ℂ)) 2 ^ c
      = (1 + (-1) ^ (a + b + c)) * (3 ^ a * (0 ^ b * 0 ^ c) + 2 ^ b * 2 ^ c * (1 + w ^ (b + 2 * c) + (w ^ (b + 2 * c)) ^ 2)) := by
    have f : ∀ g : (Fin 3 → ZMod 2) → ℂ, ∑ u, g u = ∑ x : ZMod 2, ∑ y : ZMod 2, ∑ z : ZMod 2, g ![x, y, z] := fun g => by
      rw [← (Fin.consEquiv fun _ : Fin 3 => ZMod 2).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [← (Fin.consEquiv fun _ : Fin 2 => ZMod 2).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun y _ => ?_
      rw [← (Fin.consEquiv fun _ : Fin 1 => ZMod 2).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun z _ => ?_
      rw [Fintype.sum_unique]; congr 1
    have g : ∀ F : ZMod 2 → ℂ, ∑ x, F x = F 0 + F 1 := fun F => Fin.sum_univ_two F
    rw [f]
    simp only [g, zz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, s0, s1]
    push_cast
    have r : ∀ X Y : ℂ, X = Y → X = Y := fun _ _ h => h
    rw [show ((1 : ℂ) + 1 + 1) = 3 by norm_num, show -((1 : ℂ) + w * 1 + w ^ 2 * 1) = 0 by linear_combination -hw', show -((1 : ℂ) + w ^ 2 * 1 + w * 1) = 0 by linear_combination -hw',
      show ((1 : ℂ) + 1 + -1) = 1 by norm_num, show -((1 : ℂ) + w * 1 + w ^ 2 * -1) = 2 * w ^ 2 by linear_combination -hw', show -((1 : ℂ) + w ^ 2 * 1 + w * -1) = 2 * w by linear_combination -hw',
      show ((1 : ℂ) + -1 + 1) = 1 by norm_num, show -((1 : ℂ) + w * -1 + w ^ 2 * 1) = 2 * w by linear_combination -hw', show -((1 : ℂ) + w ^ 2 * -1 + w * 1) = 2 * w ^ 2 by linear_combination -hw',
      show ((1 : ℂ) + -1 + -1) = -1 by norm_num, show -((1 : ℂ) + w * -1 + w ^ 2 * -1) = -1 * 2 by linear_combination hw', show -((1 : ℂ) + w ^ 2 * -1 + w * -1) = -1 * 2 by linear_combination hw',
      show ((-1 : ℂ) + 1 + 1) = 1 by norm_num, show -((-1 : ℂ) + w * 1 + w ^ 2 * 1) = 2 by linear_combination -hw', show -((-1 : ℂ) + w ^ 2 * 1 + w * 1) = 2 by linear_combination -hw',
      show ((-1 : ℂ) + 1 + -1) = -1 by norm_num, show -((-1 : ℂ) + w * 1 + w ^ 2 * -1) = -1 * (2 * w) by linear_combination hw', show -((-1 : ℂ) + w ^ 2 * 1 + w * -1) = -1 * (2 * w ^ 2) by linear_combination hw',
      show ((-1 : ℂ) + -1 + 1) = -1 by norm_num, show -((-1 : ℂ) + w * -1 + w ^ 2 * 1) = -1 * (2 * w ^ 2) by linear_combination hw', show -((-1 : ℂ) + w ^ 2 * -1 + w * 1) = -1 * (2 * w) by linear_combination hw',
      show ((-1 : ℂ) + -1 + -1) = -1 * 3 by norm_num, show -((-1 : ℂ) + w * -1 + w ^ 2 * -1) = -1 * 0 by linear_combination hw', show -((-1 : ℂ) + w ^ 2 * -1 + w * -1) = -1 * 0 by linear_combination hw']
    have p4 : (w ^ 2) ^ (2 * c) = w ^ c := by rw [← pow_mul, show 2 * (2 * c) = 3 * c + c by ring, pow_add, pow_mul, h3, one_pow, one_mul]
    have e1 : (w ^ (b + 2 * c)) ^ 2 = (w ^ 2) ^ b * w ^ c := by rw [← p4, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    have e2 : w ^ (b + 2 * c) = w ^ b * (w ^ 2) ^ c := by rw [pow_add, pow_mul]
    rw [e1, e2]
    simp only [mul_pow, one_pow, pow_add]
    ring
  rw [e]
  refine mul_nonneg (sign_nonneg _) (add_nonneg (by positivity) (mul_nonneg (by positivity) (cube_nonneg ?_)))
  rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]

/-! ### All sites -/

section sites
variable {S : Type} [Fintype S] [DecidableEq S]

/-- The point `(m, -t, -t̄)` of three copies. -/
def pt (w : ℂ) (s : S → Fin 3 → ZMod 2) (p : S × Fin 3) : ℂ := zz w (fun k => (sg (s p.1 k) : ℂ)) p.2

/-- Polynomials with nonnegative coefficients in `m`, `-t`, `-t̄`. -/
def Cone (w : ℂ) (f : (S → Fin 3 → ZMod 2) → ℂ) : Prop := ∃ p : MvPolynomial (S × Fin 3) ℝ≥0, ∀ s, f s = p.eval₂ (Complex.ofRealHom.comp NNReal.toRealHom) (pt w s)

variable {w : ℂ} {f g : (S → Fin 3 → ZMod 2) → ℂ}

omit [Fintype S] [DecidableEq S] in
lemma Cone.const {a : ℝ} (ha : 0 ≤ a) : Cone (S := S) w fun _ => (a : ℂ) := ⟨MvPolynomial.C a.toNNReal, fun s => by
  rw [MvPolynomial.eval₂_C]; exact congrArg Complex.ofReal (Real.coe_toNNReal a ha).symm⟩

omit [Fintype S] [DecidableEq S] in
lemma Cone.coord (p : S × Fin 3) : Cone w fun s => pt w s p := ⟨MvPolynomial.X p, fun s => by rw [MvPolynomial.eval₂_X]⟩

omit [Fintype S] [DecidableEq S] in
lemma Cone.add (hf : Cone w f) (hg : Cone w g) : Cone w fun s => f s + g s := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun s => by rw [MvPolynomial.eval₂_add, ← hp, ← hq]⟩

omit [Fintype S] [DecidableEq S] in
lemma Cone.mul (hf : Cone w f) (hg : Cone w g) : Cone w fun s => f s * g s := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun s => by rw [MvPolynomial.eval₂_mul, ← hp, ← hq]⟩

omit [Fintype S] [DecidableEq S] in
lemma Cone.pow (hf : Cone w f) (n : ℕ) : Cone w fun s => f s ^ n := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ n, fun s => by rw [MvPolynomial.eval₂_pow, ← hp]⟩

omit [Fintype S] [DecidableEq S] in
lemma Cone.sum {α : Type*} (t : Finset α) {F : α → (S → Fin 3 → ZMod 2) → ℂ} (hf : ∀ a, Cone w (F a)) : Cone w fun s => ∑ a ∈ t, F a s := by
  choose p hp using hf
  exact ⟨∑ a ∈ t, p a, fun s => by rw [MvPolynomial.eval₂_sum]; exact sum_congr rfl fun a _ => hp a s⟩

omit [Fintype S] [DecidableEq S] in
lemma Cone.prod {α : Type*} (t : Finset α) {F : α → (S → Fin 3 → ZMod 2) → ℂ} (hf : ∀ a, Cone w (F a)) : Cone w fun s => ∏ a ∈ t, F a s := by
  choose p hp using hf
  exact ⟨∏ a ∈ t, p a, fun s => by rw [MvPolynomial.eval₂_prod]; exact prod_congr rfl fun a _ => hp a s⟩

/-- **The sum over all configurations is not negative.** -/
lemma Cone.sum_nonneg (hw : Cub w) (hf : Cone w f) : 0 ≤ ∑ s, f s := by
  obtain ⟨p, hp⟩ := hf
  simp only [hp, MvPolynomial.eval₂_eq']
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun m _ => ?_
  rw [← Finset.mul_sum]
  refine mul_nonneg ?_ ?_
  · exact Complex.zero_le_real.2 (NNReal.coe_nonneg _)
  · have e : ∀ s : S → Fin 3 → ZMod 2, ∏ i, pt w s i ^ m i = ∏ x, (zz w (fun k => (sg (s x k) : ℂ)) 0 ^ m (x, 0) * zz w (fun k => (sg (s x k) : ℂ)) 1 ^ m (x, 1) * zz w (fun k => (sg (s x k) : ℂ)) 2 ^ m (x, 2)) := fun s => by
      rw [Fintype.prod_prod_type]
      exact prod_congr rfl fun x _ => by rw [Fin.prod_univ_three]; rfl
    simp only [e]
    have := (Fintype.prod_sum fun (x : S) (u : Fin 3 → ZMod 2) => zz w (fun k => (sg (u k) : ℂ)) 0 ^ m (x, 0) * zz w (fun k => (sg (u k) : ℂ)) 1 ^ m (x, 1) * zz w (fun k => (sg (u k) : ℂ)) 2 ^ m (x, 2))
    rw [← this]
    exact prod_nonneg fun x _ => one_site hw _ _ _

/-- The same with an exponential weight. -/
lemma Cone.exp_nonneg (hw : Cub w) (hf : Cone w f) (hg : Cone w g) : 0 ≤ ∑ s, f s * Complex.exp (g s) := by
  have h : ∀ s, HasSum (fun n : ℕ => f s * (g s ^ n / (n.factorial : ℂ))) (f s * Complex.exp (g s)) := fun s => by
    have := NormedSpace.expSeries_div_hasSum_exp (g s)
    rw [← Complex.exp_eq_exp_ℂ] at this
    exact this.mul_left _
  refine (hasSum_sum fun s (_ : s ∈ (univ : Finset (S → Fin 3 → ZMod 2))) => h s).nonneg fun n => ?_
  have P : Cone w fun s => f s * (g s ^ n * ((1 / (n.factorial : ℝ) : ℝ) : ℂ)) := hf.mul ((hg.pow n).mul (.const (by positivity)))
  refine (P.sum_nonneg hw).trans_eq (sum_congr rfl fun s _ => ?_)
  push_cast; ring

/-- The scalar product of the three copies. -/
lemma dot (hw : Cub w) (u v : Fin 3 → ℂ) : ∑ k, u k * v k = 1 / 3 * (zz w u 0 * zz w v 0 + zz w u 1 * zz w v 2 + zz w u 2 * zz w v 1) := by
  have h3 := hw.three
  have hw' : 1 + w + w ^ 2 = 0 := hw
  rw [Fin.sum_univ_three]
  simp only [zz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  linear_combination (-(1 / 3) * (u 0 * v 1 + u 0 * v 2 + u 1 * v 0 + u 2 * v 0 + u 1 * v 2 + u 2 * v 1)) * hw' - (2 / 3 * u 1 * v 1 + 2 / 3 * u 2 * v 2) * h3 - w / 3 * (u 1 * v 2 + u 2 * v 1) * h3

end sites

/-! ### The six-point function -/

section six
variable {S : Type} [Fintype S] [DecidableEq S]

/-- Averages of partial products of six functions. -/
noncomputable def pp (E : ((S → ℝ) → ℝ) → ℝ) (y : Fin 6 → (S → ℝ) → ℝ) (a b c d e f : Bool) : ℝ :=
  E fun φ => (if a = true then y 0 φ else 1) * (if b = true then y 1 φ else 1) * (if c = true then y 2 φ else 1) * (if d = true then y 3 φ else 1) * (if e = true then y 4 φ else 1) * (if f = true then y 5 φ else 1)

/-- The sum over the configurations of an Ising system. -/
noncomputable def Ns (A : Matrix S S ℝ) (F : (S → ℝ) → ℝ) : ℝ := ∑ s : S → ZMod 2, F (fun x => sg (s x)) * Real.exp (pair A fun x => sg (s x))

lemma Ns_ev (A : Matrix S S ℝ) {F : (S → ℝ) → ℝ} (hF : Measurable F) : ev (ising 1) A F = Ns A F / Ns A fun _ => 1 := by
  unfold Spin.ev Ns
  rw [free_ising (f := fun φ : S → ℝ => F φ * Real.exp (pair A φ)) (hF.mul (PhiFour.measurable_pair _).exp), free_ising (f := fun φ : S → ℝ => Real.exp (pair A φ)) (PhiFour.measurable_pair _).exp]
  simp only [one_mul]

lemma sums6 (A B C D X Y : Fin 3 → ℂ) : (∑ a, A a) * (∑ a, B a) * (∑ a, C a) * (∑ a, D a) * (∑ a, X a) * (∑ a, Y a) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ x, ∑ y, A a * B b * C c * D d * X x * Y y := by
  simp only [← mul_sum, ← sum_mul]

omit [DecidableEq S] in
lemma pair_neg (A : Matrix S S ℝ) (φ : S → ℝ) : pair A (fun x => -φ x) = pair A φ := by
  unfold PhiFour.pair; congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- The sum over three copies is not negative. -/
lemma cone_six {w : ℂ} (hw : Cub w) {A : Matrix S S ℝ} (h0 : ∀ x y, 0 ≤ A x y) {c : Fin 6 → S → ℝ} (hc : ∀ j p, 0 ≤ c j p) :
    0 ≤ ∑ s : Fin 3 → S → ZMod 2, (∑ k : Fin 3, w ^ (k : ℕ) * ((∑ p, c 0 p * sg (s k p) : ℝ) : ℂ)) * (∑ k : Fin 3, w ^ (k : ℕ) * ((∑ p, c 1 p * sg (s k p) : ℝ) : ℂ)) * (∑ k : Fin 3, w ^ (k : ℕ) * ((∑ p, c 2 p * sg (s k p) : ℝ) : ℂ))
        * (∑ k : Fin 3, w ^ (k : ℕ) * ((∑ p, c 3 p * sg (s k p) : ℝ) : ℂ)) * (∑ k : Fin 3, w ^ (k : ℕ) * ((∑ p, c 4 p * sg (s k p) : ℝ) : ℂ)) * (∑ k : Fin 3, w ^ (k : ℕ) * ((∑ p, c 5 p * sg (s k p) : ℝ) : ℂ))
        * Complex.exp (∑ k : Fin 3, (pair A (fun p => sg (s k p)) : ℝ)) := by
  rw [← Equiv.sum_comp (Equiv.piComm fun (_ : S) (_ : Fin 3) => ZMod 2)]
  have F1 : ∀ j, Cone w fun s : S → Fin 3 → ZMod 2 => ∑ p, ((c j p : ℝ) : ℂ) * pt w s (p, 1) := fun j => Cone.sum _ fun p => (Cone.const (hc j p)).mul (Cone.coord _)
  have G1 : Cone w fun s : S → Fin 3 → ZMod 2 => ∑ x, ∑ z, ((1 / 6 * A x z : ℝ) : ℂ) * (pt w s (x, 0) * pt w s (z, 0) + pt w s (x, 1) * pt w s (z, 2) + pt w s (x, 2) * pt w s (z, 1)) :=
    Cone.sum _ fun x => Cone.sum _ fun z => (Cone.const (by have := h0 x z; positivity)).mul ((((Cone.coord _).mul (Cone.coord _)).add ((Cone.coord _).mul (Cone.coord _))).add ((Cone.coord _).mul (Cone.coord _)))
  have H := Cone.exp_nonneg hw (((((F1 0).mul (F1 1)).mul (F1 2)).mul (F1 3)).mul (F1 4) |>.mul (F1 5)) G1
  refine le_of_le_of_eq H (sum_congr rfl fun s _ => ?_)
  have yv : ∀ j, ∑ k : Fin 3, w ^ (k : ℕ) * ((∑ p, c j p * sg ((Equiv.piComm fun (_ : S) (_ : Fin 3) => ZMod 2) s k p) : ℝ) : ℂ) = -∑ p, ((c j p : ℝ) : ℂ) * pt w s (p, 1) := fun j => by
    simp only [Equiv.piComm_apply, Function.swap, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [Fin.sum_univ_three]
    simp only [pt, zz, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
    ring
  have ex : ∑ k : Fin 3, ((pair A (fun p => sg ((Equiv.piComm fun (_ : S) (_ : Fin 3) => ZMod 2) s k p)) : ℝ) : ℂ)
      = ∑ x, ∑ z, ((1 / 6 * A x z : ℝ) : ℂ) * (pt w s (x, 0) * pt w s (z, 0) + pt w s (x, 1) * pt w s (z, 2) + pt w s (x, 2) * pt w s (z, 1)) := by
    unfold PhiFour.pair
    push_cast
    simp only [Equiv.piComm_apply, Function.swap]
    rw [← mul_sum, sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have d := dot hw (fun k => (sg (s x k) : ℂ)) fun k => (sg (s z k) : ℂ)
    simp only [mul_assoc, ← mul_sum]
    rw [d]
    unfold pt; ring
  rw [ex, yv, yv, yv, yv, yv, yv]
  ring

/-- **`U₆ ≥ 0` for Ising spins**, for sums of spins with nonnegative weights. -/
theorem six_ising {A : Matrix S S ℝ} (h0 : ∀ x y, 0 ≤ A x y) {c : Fin 6 → S → ℝ} (hc : ∀ j p, 0 ≤ c j p) : 0 ≤ u6 (pp (ev (ising 1) A) fun j φ => ∑ p, c j p * φ p) := by
  obtain ⟨w, hw⟩ := cub_ex
  set y : Fin 6 → (S → ℝ) → ℝ := fun j φ => ∑ p, c j p * φ p with hy
  have my : ∀ j, Measurable (y j) := fun j => by simp only [hy]; fun_prop
  have m1 : ∀ (b : Bool) j, Measurable fun φ => if b = true then y j φ else 1 := fun b j => by cases b <;> simp [my]
  set e := pp (ev (ising 1) A) y with he
  set Z := Ns A fun _ => 1 with hZ
  have Z0 : 0 < Z := by
    simp only [hZ, Ns, one_mul]; exact sum_pos (fun _ _ => Real.exp_pos _) ⟨0, mem_univ _⟩
  have eN : ∀ a b c d x z, e a b c d x z * Z = Ns A fun φ => (if a = true then y 0 φ else 1) * (if b = true then y 1 φ else 1) * (if c = true then y 2 φ else 1) * (if d = true then y 3 φ else 1) * (if x = true then y 4 φ else 1) * (if z = true then y 5 φ else 1) := fun a b c d x z => by
    
    have := Ns_ev A (((((m1 a 0).mul (m1 b 1)).mul (m1 c 2)).mul (m1 d 3)).mul (m1 x 4) |>.mul (m1 z 5))
    exact (div_eq_iff Z0.ne').1 this.symm |>.symm
  -- odd products have average zero
  have sn : ∀ a : ZMod 2, sg (a + 1) = -sg a := fun a => by
    have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases this a with h | h <;> subst h
    · simp [sg]
    · rw [show (1 : ZMod 2) + 1 = 0 from rfl]; simp [sg]
  have odd : ∀ a b c d x z, od a b c d x z = true → e a b c d x z = 0 := fun a b c d x z h => by
    have k : Ns A (fun φ => (if a = true then y 0 φ else 1) * (if b = true then y 1 φ else 1) * (if c = true then y 2 φ else 1) * (if d = true then y 3 φ else 1) * (if x = true then y 4 φ else 1) * (if z = true then y 5 φ else 1))
        = -Ns A (fun φ => (if a = true then y 0 φ else 1) * (if b = true then y 1 φ else 1) * (if c = true then y 2 φ else 1) * (if d = true then y 3 φ else 1) * (if x = true then y 4 φ else 1) * (if z = true then y 5 φ else 1)) := by
      unfold Ns
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : S → ZMod 2))]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun s _ => ?_
      have r : (fun x => sg ((Equiv.addRight (1 : S → ZMod 2)) s x)) = fun x => -sg (s x) := funext fun x => sn _
      rw [r, pair_neg]
      have yn : ∀ j φ, y j (fun x => -φ x) = -y j φ := fun j φ => by simp only [hy, mul_neg, sum_neg_distrib]
      simp only [yn]
      rw [← neg_mul]
      congr 1
      revert h
      cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases z <;> simp [od]
    have : e a b c d x z * Z = 0 := by rw [eN]; linarith
    exact (mul_eq_zero.1 this).resolve_right Z0.ne'
  have one : e false false false false false false = 1 := by
    have : e false false false false false false * Z = 1 * Z := by rw [eN, one_mul, hZ]; congr 1; ext φ; simp
    exact mul_right_cancel₀ Z0.ne' this
  have key := comb hw (fun a b c d x z => (e a b c d x z : ℂ)) (by simp [one]) fun a b c d x z h => by simp [odd _ _ _ _ _ _ h]
  -- the sum over three copies
  have big : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ x : Fin 3, ∑ z : Fin 3, w ^ (a : ℕ) * w ^ (b : ℕ) * w ^ (c : ℕ) * w ^ (d : ℕ) * w ^ (x : ℕ) * w ^ (z : ℕ) *
        ∏ k : Fin 3, (e (decide (a = k)) (decide (b = k)) (decide (c = k)) (decide (d = k)) (decide (x = k)) (decide (z = k)) : ℂ)) * Z ^ 3
      = ∑ s : Fin 3 → S → ZMod 2, (∑ k : Fin 3, w ^ (k : ℕ) * (y 0 fun p => sg (s k p) : ℝ)) * (∑ k : Fin 3, w ^ (k : ℕ) * (y 1 fun p => sg (s k p) : ℝ)) * (∑ k : Fin 3, w ^ (k : ℕ) * (y 2 fun p => sg (s k p) : ℝ))
        * (∑ k : Fin 3, w ^ (k : ℕ) * (y 3 fun p => sg (s k p) : ℝ)) * (∑ k : Fin 3, w ^ (k : ℕ) * (y 4 fun p => sg (s k p) : ℝ)) * (∑ k : Fin 3, w ^ (k : ℕ) * (y 5 fun p => sg (s k p) : ℝ))
        * Complex.exp (∑ k : Fin 3, (pair A (fun p => sg (s k p)) : ℝ)) := by
    have t : ∀ a b c d x z : Fin 3, (∏ k : Fin 3, (e (decide (a = k)) (decide (b = k)) (decide (c = k)) (decide (d = k)) (decide (x = k)) (decide (z = k)) : ℂ)) * Z ^ 3
        = ∑ s : Fin 3 → S → ZMod 2, ((y 0 fun p => sg (s a p) : ℝ) : ℂ) * (y 1 fun p => sg (s b p) : ℝ) * (y 2 fun p => sg (s c p) : ℝ) * (y 3 fun p => sg (s d p) : ℝ) * (y 4 fun p => sg (s x p) : ℝ) * (y 5 fun p => sg (s z p) : ℝ)
          * Complex.exp (∑ k : Fin 3, (pair A (fun p => sg (s k p)) : ℝ)) := fun a b c d x z => by
      have z3 : (Z : ℂ) ^ 3 = ∏ _k : Fin 3, (Z : ℂ) := by simp
      rw [z3, ← prod_mul_distrib]
      have : ∀ k : Fin 3, (e (decide (a = k)) (decide (b = k)) (decide (c = k)) (decide (d = k)) (decide (x = k)) (decide (z = k)) : ℂ) * Z
          = ((∑ s : S → ZMod 2, (if a = k then y 0 (fun p => sg (s p)) else 1) * (if b = k then y 1 (fun p => sg (s p)) else 1) * (if c = k then y 2 (fun p => sg (s p)) else 1) * (if d = k then y 3 (fun p => sg (s p)) else 1)
            * (if x = k then y 4 (fun p => sg (s p)) else 1) * (if z = k then y 5 (fun p => sg (s p)) else 1) * Real.exp (pair A fun p => sg (s p)) : ℝ) : ℂ) := fun k => by
        rw [← Complex.ofReal_mul, eN]; unfold Ns; simp only [decide_eq_true_eq]
      simp only [this]
      rw [← Complex.ofReal_prod, Fintype.prod_sum, Complex.ofReal_sum]
      refine sum_congr rfl fun s _ => ?_
      simp only [prod_mul_distrib, prod_ite_eq, mem_univ, ite_true]
      rw [← Real.exp_sum]
      push_cast
      rfl
    trans ∑ s : Fin 3 → S → ZMod 2, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ x : Fin 3, ∑ z : Fin 3, w ^ (a : ℕ) * w ^ (b : ℕ) * w ^ (c : ℕ) * w ^ (d : ℕ) * w ^ (x : ℕ) * w ^ (z : ℕ) *
        (((y 0 fun p => sg (s a p) : ℝ) : ℂ) * (y 1 fun p => sg (s b p) : ℝ) * (y 2 fun p => sg (s c p) : ℝ) * (y 3 fun p => sg (s d p) : ℝ) * (y 4 fun p => sg (s x p) : ℝ) * (y 5 fun p => sg (s z p) : ℝ)
          * Complex.exp (∑ k : Fin 3, (pair A (fun p => sg (s k p)) : ℝ)))
    · simp only [sum_mul, mul_assoc _ _ ((Z : ℂ) ^ 3), t, mul_sum]
      simp only [sum_comm (t := (univ : Finset (Fin 3 → S → ZMod 2)))]
    refine sum_congr rfl fun s _ => ?_
    rw [sums6]
    simp only [sum_mul]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  -- it is not negative
  have pos : (0 : ℂ) ≤ 3 * u6 (fun a b c d x z => (e a b c d x z : ℂ)) * Z ^ 3 := by
    rw [← key, big]
    exact cone_six hw h0 hc
  have q : 3 * u6 (fun a b c d x z => (e a b c d x z : ℂ)) * Z ^ 3 = ((3 * u6 e * Z ^ 3 : ℝ) : ℂ) := by unfold u6; push_cast; ring
  rw [q] at pos
  have := Complex.zero_le_real.1 pos
  by_contra k
  have := mul_neg_of_neg_of_pos (not_le.1 k) (pow_pos Z0 3)
  linarith

end six

/-! ### `φ⁴` spins -/

section phi
open GS
variable {V : Type} [Fintype V] [DecidableEq V] {l mu : ℝ}

lemma u6_cont : Continuous fun e : Bool → Bool → Bool → Bool → Bool → Bool → ℝ => u6 e := by unfold u6; fun_prop

/-- **`U₆ ≥ 0` for `φ⁴` spins.** -/
theorem six_phi (hl : 0 < l) {A : Matrix V V ℝ} (h0 : ∀ x y, 0 ≤ A x y) (sA : ∀ x y, A x y = A y x) (x : Fin 6 → V) : 0 ≤ u6 (pp (ev (nphi l mu) A) fun j φ => φ (x j)) := by
  have c1 : ∀ (b : Bool) j, Continuous fun φ : V → ℝ => if b = true then φ (x j) else 1 := fun b j => by cases b <;> simp <;> fun_prop
  have t1 : ∀ (b : Bool) j, Tm (nsq (ι := V)) fun φ : V → ℝ => if b = true then φ (x j) else 1 := fun b j => by
    cases b
    · simpa using Tm.const _
    · simpa using Spin.tm_coord (x j)
  have lim : Tendsto (fun b => pp (ev (bl l mu b) A) fun j φ => φ (x j)) atTop (𝓝 (pp (ev (nphi l mu) A) fun j φ => φ (x j))) := by
    simp only [tendsto_pi_nhds]
    intro a b c d e f
    exact ev_lim hl A (((((c1 a 0).mul (c1 b 1)).mul (c1 c 2)).mul (c1 d 3)).mul (c1 e 4) |>.mul (c1 f 5)) (((((t1 a 0).mul (t1 b 1)).mul (t1 c 2)).mul (t1 d 3)).mul (t1 e 4) |>.mul (t1 f 5))
  refine ge_of_tendsto ((u6_cont.tendsto _).comp lim) ?_
  filter_upwards [den_pos (mu * al l ^ 2)] with b hb
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = GS.th (mu * al l ^ 2) b := ⟨⟨_, one_div_nonneg.2 hb.2.le⟩, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, (Q : ℝ) = al l / be b ^ 3 := ⟨⟨_, div_nonneg (al_pos hl).le (pow_pos hb.1 _).le⟩, rfl⟩
  obtain ⟨An, hA⟩ : ∃ An : V → V → ℝ≥0, ∀ x y, (An x y : ℝ) = A x y := ⟨fun x y => ⟨A x y, h0 x y⟩, fun _ _ => rfl⟩
  have sC : ∀ x y, An x y = An y x := fun x y => NNReal.eq (by rw [hA, hA, sA])
  set K := KB θ Q An sC b with hK
  have E : ∀ {f : (V → ℝ) → ℝ}, Measurable f → ev (ising 1) (KM K) (fun φ => f fun x => Q * ∑ i, φ (x, i)) = ev (bl l mu b) A f := fun hf => by
    have := ev_block (θ := θ) (Q := Q) (J := An) (sJ := sC) (b := b) hf
    rw [hθ, hQ, show (fun x y => (An x y : ℝ)) = A from funext fun x => funext fun y => hA x y] at this
    simp only [hQ]
    exact this
  have := six_ising (S := V × Fin b) (A := KM K) (KM_nonneg K) (c := fun j p => if p.1 = x j then (Q : ℝ) else 0) fun j p => by split_ifs <;> [exact NNReal.coe_nonneg _; exact le_rfl]
  refine this.trans_eq ?_
  change u6 _ = u6 _
  congr 1
  ext a b' c d e f
  unfold pp
  refine Eq.trans ?_ (E (((((c1 a 0).mul (c1 b' 1)).mul (c1 c 2)).mul (c1 d 3)).mul (c1 e 4) |>.mul (c1 f 5)).measurable)
  have s : ∀ (φ : V × Fin b → ℝ) j, ∑ p : V × Fin b, (if p.1 = x j then (Q : ℝ) else 0) * φ p = Q * ∑ i, φ (x j, i) := fun φ j => by
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul]
    rw [sum_eq_single (x j) (fun y _ h => by simp [h]) (by simp)]
    simp [mul_sum]
  simp only [s]

/-- **Shlosman's inequality `U₆ ≥ 0`**, for the six-point function of `PhiFour.lean`. -/
theorem U6_nonneg (hl : 0 < l) {A : Matrix V V ℝ} (h0 : ∀ x y, 0 ≤ A x y) (sA : ∀ x y, A x y = A y x) (a c d e u u' : V) : 0 ≤ PhiFour.U6 (fun _ => 4 * l) (fun _ => mu) A a c d e u u' := by
  have h := six_phi (mu := mu) hl h0 sA ![a, c, d, e, u, u']
  refine h.trans_eq ?_
  have E : ev (nphi l mu) A = PhiFour.avg (fun _ => 4 * l) (fun _ => mu) A := funext fun f => ev_avg hl A f
  rw [E]
  unfold u6 pp PhiFour.U6 PhiFour.S6 PhiFour.S4 PhiFour.S2
  simp only [Matrix.cons_val, ite_true, Bool.false_eq_true, ite_false, mul_one, one_mul]
  have r1 : ∀ (f g : (V → ℝ) → ℝ), f = g → PhiFour.avg (fun _ => 4 * l) (fun _ => mu) A f = PhiFour.avg (fun _ => 4 * l) (fun _ => mu) A g := fun _ _ h => by rw [h]
  rw [r1 (fun φ => φ u' * φ c * φ d * φ e) (fun φ => φ c * φ d * φ e * φ u') (by ext; ring), r1 (fun φ => φ a * φ u' * φ d * φ e) (fun φ => φ a * φ d * φ e * φ u') (by ext; ring),
    r1 (fun φ => φ a * φ c * φ u' * φ e) (fun φ => φ a * φ c * φ e * φ u') (by ext; ring), r1 (fun φ => φ u * φ c * φ d * φ e) (fun φ => φ c * φ d * φ e * φ u) (by ext; ring),
    r1 (fun φ => φ a * φ u * φ d * φ e) (fun φ => φ a * φ d * φ e * φ u) (by ext; ring), r1 (fun φ => φ a * φ c * φ u * φ e) (fun φ => φ a * φ c * φ e * φ u) (by ext; ring)]

end phi

end DSTriviality.Six
