module

public import DSTriviality.Propagator

/-!
# The lowest mode, and the fields orthogonal to it

`G₀` is a symmetric non-negative kernel on a finite set with weights `m`, close in mean to a kernel `½ P` with `P 1 = 1`.  `low_ex`: it has a non-negative eigenfunction `u` for its largest eigenvalue `θ`.
`Mode`: what is used about it: `θ` is close to `½` and `u` is close to `1` in mean, bounded, and bounded below on a large set.  `Mode.inv`: on functions orthogonal to `u` the operator `1 - A G₀`, `A` close to `2`, has a bounded inverse in `L¹`.
-/

@[expose] public section

open Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.Light1

open Propagator (cmp cmp_assoc)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `G₀ f`. -/
def ap (m : ι → ℝ) (G : ι → ι → ℝ) (f : ι → ℝ) (x : ι) : ℝ := ∑ z, m z * (G x z * f z)

/-- The norm of `L¹`. -/
def L1 (m : ι → ℝ) (f : ι → ℝ) : ℝ := ∑ x, m x * |f x|

section basics
variable {m : ι → ℝ} (m0 : ∀ x, 0 < m x) {G : ι → ι → ℝ}

lemma ap_add (f g : ι → ℝ) (x : ι) : ap m G (fun z => f z + g z) x = ap m G f x + ap m G g x := by
  unfold ap; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
lemma ap_smul (c : ℝ) (f : ι → ℝ) (x : ι) : ap m G (fun z => c * f z) x = c * ap m G f x := by
  unfold ap; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
lemma ap_sub (f g : ι → ℝ) (x : ι) : ap m G (fun z => f z - g z) x = ap m G f x - ap m G g x := by
  unfold ap; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring

lemma ap_ap (F : ι → ι → ℝ) (f : ι → ℝ) (x : ι) : ap m F (ap m G f) x = ap m (cmp m F G) f x := by
  unfold ap Propagator.cmp
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma ap_symm (s : ∀ x y, G x y = G y x) (f g : ι → ℝ) : ∑ x, m x * (f x * ap m G g x) = ∑ x, m x * (ap m G f x * g x) := by
  unfold ap
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [s y x]; ring

include m0

lemma ap_nn (p : ∀ x y, 0 ≤ G x y) {f : ι → ℝ} (f0 : ∀ x, 0 ≤ f x) (x : ι) : 0 ≤ ap m G f x := sum_nonneg fun z _ => mul_nonneg (m0 z).le (mul_nonneg (p x z) (f0 z))

lemma ap_mono (p : ∀ x y, 0 ≤ G x y) {f g : ι → ℝ} (h : ∀ x, f x ≤ g x) (x : ι) : ap m G f x ≤ ap m G g x :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h z) (p x z)) (m0 z).le

lemma ap_abs (p : ∀ x y, 0 ≤ G x y) (f : ι → ℝ) (x : ι) : |ap m G f x| ≤ ap m G (fun z => |f z|) x := by
  unfold ap
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul, abs_mul, abs_of_pos (m0 z), abs_of_nonneg (p x z)]

lemma ap_bd {B : ℝ} (h : ∀ x y, G x y ≤ B) (p : ∀ x y, 0 ≤ G x y) (f : ι → ℝ) (x : ι) : |ap m G f x| ≤ B * L1 m f := by
  refine (ap_abs m0 p f x).trans ?_
  unfold ap L1
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h x z) (abs_nonneg (f z))) (m0 z).le
  linarith

lemma L1_nn (f : ι → ℝ) : 0 ≤ L1 m f := sum_nonneg fun x _ => mul_nonneg (m0 x).le (abs_nonneg _)

lemma L1_mono {f g : ι → ℝ} (h : ∀ x, |f x| ≤ g x) : L1 m f ≤ ∑ x, m x * g x := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (m0 x).le

lemma L1_add (f g : ι → ℝ) : L1 m (fun x => f x + g x) ≤ L1 m f + L1 m g := by
  unfold L1; rw [← sum_add_distrib]
  exact sum_le_sum fun x _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (m0 x).le

omit m0 in
lemma L1_smul (c : ℝ) (f : ι → ℝ) : L1 m (fun x => c * f x) = |c| * L1 m f := by
  unfold L1; rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [abs_mul]; ring

omit m0 in
lemma L1_nonneg_eq {f : ι → ℝ} (f0 : ∀ x, 0 ≤ f x) : L1 m f = ∑ x, m x * f x := sum_congr rfl fun x _ => by rw [abs_of_nonneg (f0 x)]

lemma L1_ap (p : ∀ x y, 0 ≤ G x y) (s : ∀ x y, G x y = G y x) {c : ℝ} (up : ∀ x, ∑ z, m z * G x z ≤ c) (f : ι → ℝ) : L1 m (ap m G f) ≤ c * L1 m f := by
  refine (L1_mono m0 (ap_abs m0 p f)).trans ?_
  have := ap_symm (m := m) s (fun _ => 1) fun z => |f z|
  simp only [one_mul] at this
  rw [this]
  unfold L1 ap
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [mul_one]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (up x) (abs_nonneg (f x))) (m0 x).le
  linarith

/-- **A largest eigenvalue with a non-negative eigenfunction.** -/
theorem low_ex [Nonempty ι] (p : ∀ x y, 0 ≤ G x y) (s : ∀ x y, G x y = G y x) : ∃ (u : ι → ℝ) (θ : ℝ), (∀ x, 0 ≤ u x) ∧ ∑ x, m x * u x ^ 2 = ∑ x, m x ∧ (∀ x, ap m G u x = θ * u x) ∧
    ∀ f : ι → ℝ, ∑ x, m x * (f x * ap m G f x) ≤ θ * ∑ x, m x * f x ^ 2 := by
  set V := ∑ x, m x with hV
  have V0 : 0 < V := sum_pos (fun x _ => m0 x) univ_nonempty
  set N : (ι → ℝ) → ℝ := fun f => ∑ x, m x * f x ^ 2 with hN
  set Q : (ι → ℝ) → ℝ := fun f => ∑ x, m x * (f x * ap m G f x) with hQ
  have cN : Continuous N := by simp only [hN]; fun_prop
  have cQ : Continuous Q := by simp only [hQ]; unfold ap; fun_prop
  have cpt : IsCompact {f : ι → ℝ | N f = V} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq cN continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := ∑ x, (V / m x + 1))).subset fun f hf => ?_
    have pp : ∀ x, 0 ≤ V / m x + 1 := fun x => by have := div_pos V0 (m0 x); linarith
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (sum_nonneg fun x _ => pp x)]
    intro x
    have h1 : m x * f x ^ 2 ≤ V := (single_le_sum (f := fun x => m x * f x ^ 2) (fun x _ => mul_nonneg (m0 x).le (sq_nonneg _)) (mem_univ x)).trans hf.le
    have h2 : f x ^ 2 ≤ V / m x := by rw [le_div_iff₀ (m0 x)]; linarith
    have h3 : |f x| ≤ V / m x + 1 := by nlinarith [sq_abs (f x), sq_nonneg (|f x| - 1), abs_nonneg (f x)]
    exact h3.trans (single_le_sum (f := fun x => V / m x + 1) (fun x _ => pp x) (mem_univ x))
  have ne : {f : ι → ℝ | N f = V}.Nonempty := ⟨fun _ => 1, by simp [hN, hV]⟩
  obtain ⟨v, hv, mx⟩ := cpt.exists_isMaxOn ne cQ.continuousOn
  have max : ∀ f, Q f ≤ Q v / V * N f := fun f => by
    have n0 : 0 ≤ N f := sum_nonneg fun x _ => mul_nonneg (m0 x).le (sq_nonneg _)
    rcases n0.eq_or_lt with h | h
    · have z : ∀ x, f x = 0 := fun x => by
        have := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (m0 x).le (sq_nonneg (f x))).1 h.symm x (mem_univ x)
        exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (m0 x).ne')
      have : Q f = 0 := sum_eq_zero fun x _ => by rw [z x]; ring
      rw [this, ← h, mul_zero]
    · set c := √(V / N f) with hc
      have c2 : c ^ 2 = V / N f := Real.sq_sqrt (by positivity)
      have h1 : N (fun x => c * f x) = V := by
        have : N (fun x => c * f x) = c ^ 2 * N f := by simp only [hN, mul_sum]; exact sum_congr rfl fun _ _ => by ring
        rw [this, c2, div_mul_cancel₀ _ h.ne']
      have h2 : Q (fun x => c * f x) = c ^ 2 * Q f := by simp only [hQ, ap_smul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      have h3 : Q (fun x => c * f x) ≤ Q v := mx h1
      rw [h2, c2, div_mul_eq_mul_div, div_le_iff₀ h] at h3
      rw [div_mul_eq_mul_div, le_div_iff₀ V0]; linarith
  set u : ι → ℝ := fun x => |v x| with hu
  have Nu : N u = V := by rw [← (hv : N v = V)]; simp only [hN, hu, sq_abs]
  have Qu : Q u = Q v := by
    refine le_antisymm (mx Nu) (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (m0 x).le)
    calc v x * ap m G v x ≤ |v x| * |ap m G v x| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ _ := mul_le_mul_of_nonneg_left (ap_abs m0 p v x) (abs_nonneg _)
  set θ := Q v / V with hθ
  refine ⟨u, θ, fun x => abs_nonneg _, Nu, fun x => ?_, max⟩
  -- the first variation
  have var : ∀ g : ι → ℝ, ∑ x, m x * (g x * (θ * u x - ap m G u x)) = 0 := fun g => by
    set P := ∑ x, m x * (g x * (θ * u x - ap m G u x)) with hP
    set T := θ * N g - Q g with hT
    have k : ∀ t : ℝ, 0 ≤ 2 * t * P + t ^ 2 * T := fun t => by
      have h := max fun x => u x + t * g x
      have e1 : N (fun x => u x + t * g x) = N u + 2 * t * ∑ x, m x * (g x * u x) + t ^ 2 * N g := by
        simp only [hN, mul_sum]; rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      have e2 : Q (fun x => u x + t * g x) = Q u + 2 * t * ∑ x, m x * (g x * ap m G u x) + t ^ 2 * Q g := by
        have a : ∀ x, ap m G (fun x => u x + t * g x) x = ap m G u x + t * ap m G g x := fun x => by rw [ap_add, ap_smul]
        have b := ap_symm (m := m) s u g
        have b' : ∑ x, m x * (u x * ap m G g x) = ∑ x, m x * (g x * ap m G u x) := b.trans (sum_congr rfl fun _ _ => by ring)
        have : Q (fun x => u x + t * g x) = Q u + t * ∑ x, m x * (g x * ap m G u x) + t * ∑ x, m x * (u x * ap m G g x) + t ^ 2 * Q g := by
          simp only [hQ, a, mul_sum]; rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
        rw [this, b']; ring
      have e3 : θ * N u = Q u := by rw [Nu, Qu, hθ, div_mul_cancel₀ _ V0.ne']
      have e4 : P = θ * ∑ x, m x * (g x * u x) - ∑ x, m x * (g x * ap m G u x) := by
        rw [hP, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      change Q _ ≤ θ * N _ at h
      rw [e1, e2] at h
      rw [e4, hT]; linarith
    by_contra hne
    have T' : 0 < |T| + 1 := by positivity
    have h := k (-P / (|T| + 1))
    have e : 2 * (-P / (|T| + 1)) * P + (-P / (|T| + 1)) ^ 2 * T = P ^ 2 / (|T| + 1) * (T / (|T| + 1) - 2) := by field_simp; ring
    rw [e] at h
    have : T / (|T| + 1) ≤ 1 := by rw [div_le_one T']; linarith [le_abs_self T]
    have : 0 < P ^ 2 / (|T| + 1) := by positivity
    nlinarith
  have h := var fun x => θ * u x - ap m G u x
  have h2 := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (m0 x).le (mul_self_nonneg (θ * u x - ap m G u x))).1 h x (mem_univ x)
  have := mul_self_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (m0 x).ne')
  linarith
end basics

/-- What is used about the reference kernel. -/
structure Low (m : ι → ℝ) (G0 : ι → ι → ℝ) (ρ : ι → ℝ) (A : Finset ι) (e B κ c V1 V2 : ℝ) : Prop where
  m0 : ∀ x, 0 < m x
  p0 : ∀ x y, 0 ≤ G0 x y
  s0 : ∀ x y, G0 x y = G0 y x
  e0 : 0 ≤ e
  B0 : 0 ≤ B
  k0 : 0 ≤ κ
  c0 : 0 < c
  v0 : 0 < V1
  up : ∀ x, ∑ z, m z * G0 x z ≤ (1 + e) / 2
  row : ∀ x, |2 * ∑ z, m z * G0 x z - 1| ≤ ρ x
  ρ1 : ∀ x, ρ x ≤ 1
  small : ∑ x, m x * ρ x ≤ e * ∑ x, m x
  three : ∀ x y, cmp m G0 (cmp m G0 G0) x y ≤ B
  gap : ∀ f : ι → ℝ, ∑ x, m x * |f x - (∑ z, m z * f z) / ∑ z, m z| ≤ κ * (∑ x, m x * |f x - 2 * ∑ z, m z * (G0 x z * f z)| + ∑ x, m x * (ρ x * |f x|))
  vol1 : V1 ≤ ∑ x, m x
  vol2 : ∑ x, m x ≤ V2
  low : ∀ x ∈ A, ∀ z ∈ A, c ≤ G0 x z
  out : ∑ x ∈ univ.filter (· ∉ A), m x ≤ e * V2

/-- The bound for `u`. -/
def Cu (B V2 : ℝ) : ℝ := 64 * B * V2
/-- The distance of `u` from `1`. -/
noncomputable def Eu (B κ V1 V2 : ℝ) : ℝ := κ * (1 + Cu B V2) * V2 * (1 + V2 * Cu B V2 / V1)

/-- What is used about the lowest mode. -/
structure Mode (m : ι → ℝ) (G0 : ι → ι → ℝ) (A : Finset ι) (e B κ c V1 V2 : ℝ) (u : ι → ℝ) (θ : ℝ) : Prop where
  u0 : ∀ x, 0 ≤ u x
  nrm : ∑ x, m x * u x ^ 2 = ∑ x, m x
  eig : ∀ x, ap m G0 u x = θ * u x
  t1 : (1 - e) / 2 ≤ θ
  t2 : θ ≤ (1 + e) / 2
  bd : ∀ x, u x ≤ Cu B V2
  one : ∑ x, m x * |u x - 1| ≤ Eu B κ V1 V2 * e
  mx : ∀ f : ι → ℝ, ∑ x, m x * (f x * ap m G0 f x) ≤ θ * ∑ x, m x * f x ^ 2
  low : ∀ x ∈ A, c * V1 / 4 ≤ u x

namespace Low
variable {m : ι → ℝ} {G0 : ι → ι → ℝ} {ρ : ι → ℝ} {A : Finset ι} {e B κ c V1 V2 : ℝ} (L : Low m G0 ρ A e B κ c V1 V2)
include L

lemma V0 : 0 < ∑ x, m x := L.v0.trans_le L.vol1
lemma V20 : 0 < V2 := L.V0.trans_le L.vol2
lemma Cu0 : 0 ≤ Cu B V2 := by have := L.V20; have := L.B0; unfold Cu; positivity
lemma Eu0 : 0 ≤ Eu B κ V1 V2 := by have := L.V20; have := L.B0; have := L.Cu0; have := L.k0; have := L.v0; unfold Eu; positivity
lemma ne : Nonempty ι := by
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.1 h
  have := L.V0; simp at this

/-- **The lowest mode.** -/
theorem mode_of (h1 : e ≤ 1 / 2) (h2 : (Eu B κ V1 V2 + Cu B V2 * V2) * e ≤ V1 / 2) {u : ι → ℝ} {θ : ℝ} (u0 : ∀ x, 0 ≤ u x) (nu : ∑ x, m x * u x ^ 2 = ∑ x, m x) (ev : ∀ x, ap m G0 u x = θ * u x)
    (mx : ∀ f : ι → ℝ, ∑ x, m x * (f x * ap m G0 f x) ≤ θ * ∑ x, m x * f x ^ 2) : Mode m G0 A e B κ c V1 V2 u θ := by
  have m0 := L.m0; have V0 := L.V0; have V20 := L.V20; have B0 := L.B0; have C0 := L.Cu0; have k0 := L.k0; have v0 := L.v0; have e0 := L.e0
  have := L.ne
  set V := ∑ x, m x with hV
  have rows : ∀ x, ap m G0 (fun _ => 1) x = ∑ z, m z * G0 x z := fun x => by unfold ap; simp only [mul_one]
  have t1 : (1 - e) / 2 ≤ θ := by
    have h := mx fun _ => 1
    simp only [one_mul, one_pow, mul_one, rows] at h
    have k : ∑ x, m x * ((1 - ρ x) / 2) ≤ ∑ x, m x * ∑ z, m z * G0 x z := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by have := (abs_le.1 (L.row x)).1; linarith) (m0 x).le
    have k2 : ∑ x, m x * ((1 - ρ x) / 2) = (V - ∑ x, m x * ρ x) / 2 := by rw [hV, ← sum_sub_distrib, sum_div]; exact sum_congr rfl fun _ _ => by ring
    have := L.small
    have k3 : (1 - e) / 2 * V ≤ θ * V := by rw [← hV] at this h; linarith
    exact le_of_mul_le_mul_right k3 V0
  have t0 : 1 / 4 ≤ θ := by linarith
  have t2 : θ ≤ (1 + e) / 2 := by
    obtain ⟨x, -, hx⟩ := exists_max_image univ u univ_nonempty
    have ux : 0 < u x := by
      refine (u0 x).lt_of_ne fun h => V0.ne' ?_
      rw [← nu]
      exact sum_eq_zero fun y _ => by have := le_antisymm ((hx y (mem_univ y)).trans h.symm.le) (u0 y); rw [this]; ring
    have h : θ * u x ≤ (1 + e) / 2 * u x := by
      rw [← ev x]
      calc ap m G0 u x ≤ ∑ z, m z * (G0 x z * u x) := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hx z (mem_univ z)) (L.p0 x z)) (m0 z).le
        _ = (∑ z, m z * G0 x z) * u x := by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (L.up x) ux.le
    exact le_of_mul_le_mul_right h ux
  have U1 : ∑ x, m x * u x ≤ V := by
    have : ∑ x, m x * u x ≤ ∑ x, m x * ((u x ^ 2 + 1) / 2) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u x - 1)]) (m0 x).le
    have k : ∑ x, m x * ((u x ^ 2 + 1) / 2) = (∑ x, m x * u x ^ 2 + V) / 2 := by rw [hV, ← sum_add_distrib, sum_div]; exact sum_congr rfl fun _ _ => by ring
    rw [k, nu] at this; linarith
  have bd : ∀ x, u x ≤ Cu B V2 := fun x => by
    have e2 : ap m G0 (ap m G0 u) x = θ ^ 2 * u x := by
      have : ap m G0 u = fun z => θ * u z := funext ev
      rw [this, ap_smul, ev]; ring
    have e3 : ap m G0 (ap m G0 (ap m G0 u)) x = θ ^ 3 * u x := by
      have : ap m G0 u = fun z => θ * u z := funext ev
      have h2 : ap m G0 (ap m G0 u) = fun z => θ ^ 2 * u z := by
        ext z; rw [this, ap_smul, ev]; ring
      rw [h2, ap_smul, ev]; ring
    have e4 : ap m G0 (ap m G0 (ap m G0 u)) x = ap m (cmp m G0 (cmp m G0 G0)) u x := by
      have : ap m G0 (ap m G0 u) = ap m (cmp m G0 G0) u := funext fun z => ap_ap G0 u z
      rw [this, ap_ap]
    have h : ap m (cmp m G0 (cmp m G0 G0)) u x ≤ B * V := by
      calc _ ≤ ∑ z, m z * (B * u z) := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (L.three x z) (u0 z)) (m0 z).le
        _ = B * ∑ z, m z * u z := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left U1 B0
    rw [← e4, e3] at h
    have : (1 / 4 : ℝ) ^ 3 ≤ θ ^ 3 := pow_le_pow_left₀ (by norm_num) t0 3
    have := mul_le_mul_of_nonneg_right this (u0 x)
    have := mul_le_mul_of_nonneg_left L.vol2 B0
    unfold Cu; rw [← hV] at this; linarith
  set ub := (∑ z, m z * u z) / V with hub
  have ub1 : ub ≤ 1 := by rw [hub, div_le_one V0]; exact U1
  have ub0 : 0 ≤ ub := div_nonneg (sum_nonneg fun x _ => mul_nonneg (m0 x).le (u0 x)) V0.le
  set D := κ * (1 + Cu B V2) * V2 with hD
  have D0 : 0 ≤ D := by positivity
  have h3 : ∑ x, m x * |u x - ub| ≤ D * e := by
    refine (L.gap u).trans ?_
    have a : ∑ x, m x * |u x - 2 * ∑ z, m z * (G0 x z * u z)| ≤ e * V := by
      have : ∀ x, |u x - 2 * ∑ z, m z * (G0 x z * u z)| ≤ e * u x := fun x => by
        have := ev x; unfold ap at this
        rw [this, show u x - 2 * (θ * u x) = (1 - 2 * θ) * u x by ring, abs_mul, abs_of_nonneg (u0 x)]
        exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (u0 x)
      refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (this x) (m0 x).le).trans ?_
      have : ∑ x, m x * (e * u x) = e * ∑ x, m x * u x := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [this]; exact mul_le_mul_of_nonneg_left U1 e0
    have b : ∑ x, m x * (ρ x * |u x|) ≤ Cu B V2 * (e * V) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left L.small C0)
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      have r0 : 0 ≤ ρ x := (abs_nonneg _).trans (L.row x)
      rw [abs_of_nonneg (u0 x)]
      have := mul_le_mul_of_nonneg_left (bd x) (mul_nonneg (m0 x).le r0)
      linarith
    calc _ ≤ κ * (e * V + Cu B V2 * (e * V)) := mul_le_mul_of_nonneg_left (add_le_add a b) k0
      _ = κ * (1 + Cu B V2) * e * V := by ring
      _ ≤ κ * (1 + Cu B V2) * e * V2 := mul_le_mul_of_nonneg_left L.vol2 (by positivity)
      _ = _ := by rw [hD]; ring
  have h4 : V * (1 - ub) ≤ Cu B V2 * (D * e) := by
    have a : V * (1 - ub ^ 2) = ∑ x, m x * (u x * (u x - ub)) := by
      have : ∑ x, m x * (u x * (u x - ub)) = ∑ x, m x * u x ^ 2 - ub * ∑ x, m x * u x := by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [this, nu, hub]; field_simp
    have b : ∑ x, m x * (u x * (u x - ub)) ≤ Cu B V2 * ∑ x, m x * |u x - ub| := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      have : u x * (u x - ub) ≤ Cu B V2 * |u x - ub| := (mul_le_mul_of_nonneg_left (le_abs_self _) (u0 x)).trans (mul_le_mul_of_nonneg_right (bd x) (abs_nonneg _))
      have := mul_le_mul_of_nonneg_left this (m0 x).le
      linarith
    have c' := mul_le_mul_of_nonneg_left h3 C0
    have d : V * (1 - ub) ≤ V * (1 - ub ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) V0.le
    linarith
  have one : ∑ x, m x * |u x - 1| ≤ Eu B κ V1 V2 * e := by
    have a : ∑ x, m x * |u x - 1| ≤ ∑ x, m x * |u x - ub| + V * (1 - ub) := by
      rw [hV, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (m0 x).le
      have := abs_sub_le (u x) ub 1
      rwa [abs_of_nonpos (by linarith : ub - 1 ≤ 0), neg_sub] at this
    have b : Cu B V2 * (D * e) ≤ D * (V2 * Cu B V2 / V1) * e := by
      have : Cu B V2 ≤ V2 * Cu B V2 / V1 := by rw [le_div_iff₀ v0, mul_comm]; exact mul_le_mul_of_nonneg_right (L.vol1.trans L.vol2) C0
      calc _ = D * Cu B V2 * e := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this D0) e0
    calc _ ≤ D * e + D * (V2 * Cu B V2 / V1) * e := by linarith
      _ = _ := by unfold Eu; rw [← hD]; ring
  refine ⟨u0, nu, ev, t1, t2, bd, one, mx, fun x hx => ?_⟩
  have lo : V1 / 2 ≤ ∑ z ∈ A, m z * u z := by
    have a := sum_filter_add_sum_filter_not univ (· ∈ A) fun z => m z * u z
    have a1 : univ.filter (· ∈ A) = A := by ext; simp
    rw [a1] at a
    have b : ∑ z ∈ univ.filter (· ∉ A), m z * u z ≤ Cu B V2 * (e * V2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left L.out C0)
      rw [mul_sum]; exact sum_le_sum fun z _ => by have := mul_le_mul_of_nonneg_left (bd z) (m0 z).le; linarith
    have d : V - ∑ x, m x * |u x - 1| ≤ ∑ z, m z * u z := by
      rw [hV, ← sum_sub_distrib]
      refine sum_le_sum fun z _ => ?_
      have := mul_le_mul_of_nonneg_left (neg_abs_le (u z - 1)) (m0 z).le
      linarith
    have := L.vol1
    have k : (Eu B κ V1 V2 + Cu B V2 * V2) * e = Eu B κ V1 V2 * e + Cu B V2 * (e * V2) := by ring
    rw [← hV] at this
    linarith
  have h : c * (V1 / 2) ≤ θ * u x := by
    rw [← ev x]
    calc _ ≤ c * ∑ z ∈ A, m z * u z := mul_le_mul_of_nonneg_left lo L.c0.le
      _ ≤ ∑ z ∈ A, m z * (G0 x z * u z) := by
        rw [mul_sum]
        refine sum_le_sum fun z hz => ?_
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (L.low x hx z hz) (u0 z)) (m0 z).le
        linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => mul_nonneg (m0 z).le (mul_nonneg (L.p0 x z) (u0 z))
  have := mul_le_mul_of_nonneg_right (show θ ≤ 1 by linarith) (u0 x)
  have := mul_pos L.c0 v0
  linarith

/-- A lowest mode exists. -/
theorem mode (h1 : e ≤ 1 / 2) (h2 : (Eu B κ V1 V2 + Cu B V2 * V2) * e ≤ V1 / 2) : ∃ (u : ι → ℝ) (θ : ℝ), Mode m G0 A e B κ c V1 V2 u θ := by
  have := L.ne
  obtain ⟨u, θ, u0, nu, ev, mx⟩ := low_ex L.m0 L.p0 L.s0
  exact ⟨u, θ, L.mode_of h1 h2 u0 nu ev mx⟩

/-- The constant of `inv`. -/
noncomputable def _root_.DSTriviality.Light1.CI (B κ V2 : ℝ) : ℝ := 2 * (κ * 14 + 13 * (Cu B V2 + 1))

lemma up1 (h1 : e ≤ 1) (x : ι) : ∑ z, m z * G0 x z ≤ 1 := (L.up x).trans (by linarith)

/-- **On functions orthogonal to the lowest mode `1 - a G₀` has a bounded inverse in `L¹`.** -/
theorem inv {u : ι → ℝ} {θ : ℝ} (M : Mode m G0 A e B κ c V1 V2 u θ) (h1 : e ≤ 1) {a α : ℝ} (a0 : 0 ≤ a) (a3 : a ≤ 3) (ha : |a - 2| ≤ α)
    (h2 : κ * α + 27 * B * (κ * (e * V2) + Eu B κ V1 V2 * e) ≤ 1 / 2) {f : ι → ℝ} (hf : ∑ x, m x * (u x * f x) = 0) :
    L1 m f ≤ CI B κ V2 * L1 m fun x => f x - a * ap m G0 f x := by
  have m0 := L.m0; have V0 := L.V0; have V20 := L.V20; have B0 := L.B0; have C0 := L.Cu0; have k0 := L.k0; have v0 := L.v0; have e0 := L.e0
  set V := ∑ x, m x with hV
  set r : ι → ℝ := fun x => f x - a * ap m G0 f x with hr
  set k : ι → ℝ := fun x => (r x + a * ap m G0 r x) + a * (a * ap m G0 (ap m G0 r) x) with hk
  have apL := fun g => L1_ap m0 L.p0 L.s0 (L.up1 h1) g
  have r1 := L1_nn m0 r
  have f1 := L1_nn m0 f
  have k13 : L1 m k ≤ 13 * L1 m r := by
    have h1 : L1 m k ≤ L1 m r + a * L1 m (ap m G0 r) + a * (a * L1 m (ap m G0 (ap m G0 r))) := by
      refine (L1_add m0 _ _).trans (add_le_add ((L1_add m0 _ _).trans (add_le_add le_rfl ?_)) ?_)
      · rw [L1_smul, abs_of_nonneg a0]
      · rw [L1_smul, L1_smul, abs_of_nonneg a0]
    have h2 := apL r
    have h3 := apL (ap m G0 r)
    have n2 := L1_nn m0 (ap m G0 r)
    have n3 := L1_nn m0 (ap m G0 (ap m G0 r))
    rw [one_mul] at h2 h3
    have h4 : a * L1 m (ap m G0 r) ≤ 3 * L1 m r := mul_le_mul a3 h2 n2 (by norm_num)
    have h5 : a * (a * L1 m (ap m G0 (ap m G0 r))) ≤ 3 * (3 * L1 m r) := mul_le_mul a3 (mul_le_mul a3 (h3.trans h2) n3 (by norm_num)) (mul_nonneg a0 n3) (by norm_num)
    linarith
  have fk : ∀ x, |f x| ≤ |k x| + 27 * B * L1 m f := fun x => by
    have e1 : f x = k x + a * (a * (a * ap m (cmp m G0 (cmp m G0 G0)) f x)) := by
      have s1 : ∀ x, ap m G0 r x = ap m G0 f x - a * ap m G0 (ap m G0 f) x := fun x => by simp only [hr]; rw [ap_sub, ap_smul]
      have s2 : ap m G0 (ap m G0 r) x = ap m G0 (ap m G0 f) x - a * ap m G0 (ap m G0 (ap m G0 f)) x := by
        have : ap m G0 r = fun x => ap m G0 f x - a * ap m G0 (ap m G0 f) x := funext s1
        rw [this, ap_sub, ap_smul]
      have s3 : ap m G0 (ap m G0 (ap m G0 f)) x = ap m (cmp m G0 (cmp m G0 G0)) f x := by
        have : ap m G0 (ap m G0 f) = ap m (cmp m G0 G0) f := funext fun z => ap_ap G0 f z
        rw [this, ap_ap]
      rw [← s3]; simp only [hk]; rw [s2, s1]; simp only [hr]; ring
    have e2 := ap_bd m0 (G := cmp m G0 (cmp m G0 G0)) L.three (fun x y => sum_nonneg fun z _ => mul_nonneg (m0 z).le (mul_nonneg (L.p0 _ _) (sum_nonneg fun w _ => mul_nonneg (m0 w).le (mul_nonneg (L.p0 _ _) (L.p0 _ _))))) f x
    have e3 : |a * (a * (a * ap m (cmp m G0 (cmp m G0 G0)) f x))| ≤ 27 * B * L1 m f := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg a0]
      have n := mul_nonneg B0 f1
      calc _ ≤ 3 * (3 * (3 * (B * L1 m f))) := by gcongr
        _ = _ := by ring
    calc |f x| ≤ |k x| + |a * (a * (a * ap m (cmp m G0 (cmp m G0 G0)) f x))| := by rw [e1]; exact abs_add_le _ _
      _ ≤ _ := by linarith
  have w : ∀ {g : ι → ℝ} {b : ℝ}, (∀ x, 0 ≤ g x) → (∀ x, g x ≤ b) → ∑ x, m x * (g x * |f x|) ≤ b * L1 m k + 27 * B * L1 m f * ∑ x, m x * g x := fun {g b} g0 gb => by
    unfold L1 at fk ⊢
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (fk x) (g0 x)) (m0 x).le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (gb x) (abs_nonneg (k x))) (m0 x).le
    linarith
  have b1 : ∑ x, m x * (ρ x * |f x|) ≤ L1 m k + 27 * B * L1 m f * (e * V2) := by
    refine (w (fun x => (abs_nonneg _).trans (L.row x)) L.ρ1).trans ?_
    rw [one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (L.small.trans (mul_le_mul_of_nonneg_left L.vol2 e0)) (by positivity))
  have b2 : ∑ x, m x * |f x - 2 * ∑ z, m z * (G0 x z * f z)| ≤ L1 m r + α * L1 m f := by
    have : ∀ x, |f x - 2 * ∑ z, m z * (G0 x z * f z)| ≤ |r x| + α * |ap m G0 f x| := fun x => by
      have : f x - 2 * ∑ z, m z * (G0 x z * f z) = r x + (a - 2) * ap m G0 f x := by simp only [hr]; unfold ap; ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
    have α0 : 0 ≤ α := (abs_nonneg _).trans ha
    refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (this x) (m0 x).le).trans ?_
    have h2 := mul_le_mul_of_nonneg_left (apL f) α0
    rw [one_mul] at h2
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl h2)
    unfold L1; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have b3 : |∑ x, m x * f x| ≤ (Cu B V2 + 1) * L1 m k + 27 * B * L1 m f * (Eu B κ V1 V2 * e) := by
    have h : ∑ x, m x * f x = -∑ x, m x * ((u x - 1) * f x) := by
      have : ∑ x, m x * ((u x - 1) * f x) = ∑ x, m x * (u x * f x) - ∑ x, m x * f x := by rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [this, hf]; ring
    rw [h, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h2 := w (g := fun x => |u x - 1|) (b := Cu B V2 + 1) (fun x => abs_nonneg _) fun x => by
      have := M.u0 x; have := M.bd x; rw [abs_le]; constructor <;> linarith
    have h3 : ∑ x, |m x * ((u x - 1) * f x)| = ∑ x, m x * (|u x - 1| * |f x|) := sum_congr rfl fun x _ => by rw [abs_mul, abs_mul, abs_of_pos (m0 x)]
    rw [h3]
    exact h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left M.one (by positivity)))
  have b4 : L1 m f ≤ ∑ x, m x * |f x - (∑ z, m z * f z) / V| + |∑ x, m x * f x| := by
    have : |∑ x, m x * f x| = ∑ x, m x * |(∑ z, m z * f z) / V| := by
      rw [← sum_mul, ← hV, abs_div, abs_of_pos V0]; field_simp
    rw [this, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (m0 x).le
    have := abs_add_le (f x - (∑ z, m z * f z) / V) ((∑ z, m z * f z) / V)
    rwa [sub_add_cancel] at this
  have g := (L.gap f).trans (mul_le_mul_of_nonneg_left (add_le_add b2 b1) k0)
  have h5 := mul_le_mul_of_nonneg_right h2 f1
  have h6 := mul_le_mul_of_nonneg_left k13 k0
  have h7 := mul_le_mul_of_nonneg_left k13 (by linarith : 0 ≤ Cu B V2 + 1)
  unfold CI
  rw [← hV] at g
  nlinarith

end Low
end DSTriviality.Light1
