module

public import DSTriviality.UrsReal
public import DSTriviality.UrsellPhi
public import DSTriviality.SrcState

/-!
# Signed sources and imaginary sources, as inequalities between averages

`Cmp a b y h`: the inequalities between the averages `a` (smaller couplings) and `b` (larger couplings) in the signed source `h` and in the imaginary source `i y`, `|h| ≤ y`.
`cmp_ising`: they hold for Ising spins if `b (cos t y) > 0` for `0 ≤ t ≤ 1`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ComplexOrder

set_option linter.unusedSectionVars false

namespace DSTriviality.Urs

open Current (sg)
open Src (lin)
open Spin (ising ev)

/-- The characteristic function is positive on the segment up to `y`. -/
def Pos {ι : Type} [Fintype ι] (b : ((ι → ℝ) → ℝ) → ℝ) (y : ι → ℝ) : Prop := ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 < b fun φ => Real.cos (t * lin y φ)

/-- **The inequalities.** -/
structure Cmp {ι : Type} [Fintype ι] (a b : ((ι → ℝ) → ℝ) → ℝ) (y h : ι → ℝ) : Prop where
  pos : 0 < a fun φ => Real.cos (lin y φ)
  r1 : a (fun φ => Real.exp (lin h φ)) * b (fun φ => Real.cos (lin y φ)) ≤ a (fun φ => Real.cos (lin y φ)) * b fun φ => Real.exp (lin h φ)
  r2 : b (fun φ => Real.exp (lin h φ)) * b (fun φ => Real.cos (lin y φ)) ≤ a (fun φ => Real.cos (lin y φ)) * a fun φ => Real.exp (lin h φ)
  mean : ∀ k : ι → ℝ, (∀ x, 0 ≤ k x) → |b fun φ => lin k φ * Real.exp (lin h φ)| * b (fun φ => Real.cos (lin y φ)) ≤ b (fun φ => lin k φ * Real.sin (lin y φ)) * b fun φ => Real.exp (lin h φ)
  diff : ∀ k : ι → ℝ, (∀ x, 0 ≤ k x) → |b (fun φ => lin k φ * Real.exp (lin h φ)) / b (fun φ => Real.exp (lin h φ)) - a (fun φ => lin k φ * Real.exp (lin h φ)) / a fun φ => Real.exp (lin h φ)|
    ≤ b (fun φ => lin k φ * Real.sin (lin y φ)) / b (fun φ => Real.cos (lin y φ)) - a (fun φ => lin k φ * Real.sin (lin y φ)) / a fun φ => Real.cos (lin y φ)
  two : ∀ k k' : ι → ℝ, (∀ x, 0 ≤ k x) → (∀ x, 0 ≤ k' x) → b (fun φ => lin k φ * lin k' φ) ≤ b (fun φ => lin k φ * lin k' φ * Real.cos (lin y φ)) / b (fun φ => Real.cos (lin y φ))
    + b (fun φ => lin k φ * Real.sin (lin y φ)) / b (fun φ => Real.cos (lin y φ)) * (b (fun φ => lin k' φ * Real.sin (lin y φ)) / b fun φ => Real.cos (lin y φ))

  chi : ∀ y1 : ι → ℝ, (∀ x, 0 ≤ y1 x) → (∀ x, y1 x ≤ y x) → (0 < b fun φ => Real.cos (lin y1 φ)) → ∀ k k' : ι → ℝ, (∀ x, 0 ≤ k x) → (∀ x, 0 ≤ k' x) → b (fun φ => lin k φ * lin k' φ * Real.cos (lin y1 φ)) / b (fun φ => Real.cos (lin y1 φ))
    + b (fun φ => lin k φ * Real.sin (lin y1 φ)) / b (fun φ => Real.cos (lin y1 φ)) * (b (fun φ => lin k' φ * Real.sin (lin y1 φ)) / b fun φ => Real.cos (lin y1 φ))
    ≤ b (fun φ => lin k φ * lin k' φ * Real.cos (lin y φ)) / b (fun φ => Real.cos (lin y φ))
    + b (fun φ => lin k φ * Real.sin (lin y φ)) / b (fun φ => Real.cos (lin y φ)) * (b (fun φ => lin k' φ * Real.sin (lin y φ)) / b fun φ => Real.cos (lin y φ))

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Half of the couplings. -/
noncomputable def hf (A : Matrix V V ℝ) (x y : V) : ℝ := A x y / 2

/-- The spins as real numbers. -/
def sv (s : V → ZMod 2) : V → ℝ := fun x => sg (s x)

/-- The sum over all configurations. -/
noncomputable def zz0 (A : Matrix V V ℝ) : ℝ := br0 (hf A) univ fun _ => 1

lemma zz0_pos (A : Matrix V V ℝ) : 0 < zz0 A := br0_pos _ _

lemma wt_pr (A : Matrix V V ℝ) (s : V → ZMod 2) : wt (hf A) univ s = Real.exp (PhiFour.pair A (sv s)) := by
  unfold wt PhiFour.pair hf sv
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by ring

lemma ev_sm (A : Matrix V V ℝ) {g : (V → ℝ) → ℝ} (hg : Measurable g) : ev (ising 1) A g = (∑ s, g (sv s) * wt (hf A) univ s) / zz0 A := by
  unfold ev zz0 br0
  rw [Current.free_ising (f := fun φ => g φ * Real.exp (PhiFour.pair A φ)) (hg.mul (PhiFour.measurable_pair _).exp), Current.free_ising (f := fun φ => Real.exp (PhiFour.pair A φ)) (PhiFour.measurable_pair _).exp]
  simp only [wt_pr, one_mul]; rfl

lemma sm_ev (A : Matrix V V ℝ) {g : (V → ℝ) → ℝ} (hg : Measurable g) : ∑ s, g (sv s) * wt (hf A) univ s = zz0 A * ev (ising 1) A g := by
  rw [ev_sm A hg, mul_div_cancel₀ _ (zz0_pos A).ne']

lemma lin_m (y : V → ℝ) : Measurable (lin y) := by unfold Src.lin; fun_prop

lemma sr_cy (y : V → ℝ) (s : V → ZMod 2) : sr (cy y) s = (lin y (sv s) : ℂ) * Complex.I := by
  unfold sr cy Src.lin sv; rw [Complex.ofReal_sum, sum_mul]; exact sum_congr rfl fun x _ => by push_cast; ring

/-- A signed real source as an argument of the series. -/
noncomputable def ih (h : V → ℝ) : V → ℂ := fun x => -Complex.I * (h x : ℂ)

lemma sr_ih (h : V → ℝ) (s : V → ZMod 2) : sr (ih h) s = (lin h (sv s) : ℂ) := by
  unfold sr ih Src.lin sv; rw [Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  push_cast; linear_combination (-(sg (s x) : ℂ) * h x) * Complex.I_mul_I

lemma sv_flp (s : V → ZMod 2) : sv (flp univ s) = -sv s := funext fun x => by unfold sv; rw [sg_flp]; simp

lemma lin_neg (y φ : V → ℝ) : lin y (-φ) = -lin y φ := by unfold Src.lin; rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => by simp

lemma wt_flp (A : Matrix V V ℝ) (s : V → ZMod 2) : wt (hf A) univ (flp univ s) = wt (hf A) univ s := by
  rw [wt_pr, wt_pr, sv_flp]; congr 1; unfold PhiFour.pair; congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp

lemma odd_z (A : Matrix V V ℝ) {g : (V → ℝ) → ℝ} (hg : ∀ φ, g (-φ) = -g φ) : ∑ s, g (sv s) * wt (hf A) univ s = 0 := by
  have h : ∑ s, g (sv s) * wt (hf A) univ s = -∑ s, g (sv s) * wt (hf A) univ s := by
    conv_lhs => rw [← flp_bij_univ.sum_comp]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun s _ => by rw [wt_flp, sv_flp, hg]; ring
  linarith

lemma Bv_ih (A : Matrix V V ℝ) (h : V → ℝ) {g : (V → ℝ) → ℝ} (gm : Measurable g) : Bv (hf A) (fun s => g (sv s)) (ih h) = ((zz0 A * ev (ising 1) A fun φ => g φ * Real.exp (lin h φ) : ℝ) : ℂ) := by
  rw [← sm_ev A (g := fun φ => g φ * Real.exp (lin h φ)) (gm.mul (lin_m h).exp), Complex.ofReal_sum]
  unfold Bv
  refine sum_congr rfl fun s _ => ?_
  rw [sr_ih]; push_cast; ring

lemma Bv_even (A : Matrix V V ℝ) (y : V → ℝ) {g : (V → ℝ) → ℝ} (gm : Measurable g) (hg : ∀ φ, g (-φ) = g φ) : Bv (hf A) (fun s => g (sv s)) (cy y) = ((zz0 A * ev (ising 1) A fun φ => g φ * Real.cos (lin y φ) : ℝ) : ℂ) := by
  have z := odd_z A (g := fun φ => g φ * Real.sin (lin y φ)) fun φ => by rw [hg, lin_neg, Real.sin_neg]; ring
  have z' := congrArg (fun r : ℝ => (r : ℂ) * Complex.I) z
  simp only [Complex.ofReal_sum, Complex.ofReal_zero, zero_mul, sum_mul] at z'
  rw [← sm_ev A (g := fun φ => g φ * Real.cos (lin y φ)) (gm.mul (lin_m y).cos), Complex.ofReal_sum, ← add_zero (∑ s, _), ← z', ← sum_add_distrib]
  unfold Bv
  refine sum_congr rfl fun s _ => ?_
  rw [sr_cy, Complex.exp_mul_I]; push_cast; ring

lemma Bv_odd (A : Matrix V V ℝ) (y : V → ℝ) {g : (V → ℝ) → ℝ} (gm : Measurable g) (hg : ∀ φ, g (-φ) = -g φ) : Bv (hf A) (fun s => g (sv s)) (cy y) = Complex.I * ((zz0 A * ev (ising 1) A fun φ => g φ * Real.sin (lin y φ) : ℝ) : ℂ) := by
  have z := odd_z A (g := fun φ => g φ * Real.cos (lin y φ)) fun φ => by rw [hg, lin_neg, Real.cos_neg]; ring
  have z' := congrArg (fun r : ℝ => (r : ℂ)) z
  simp only [Complex.ofReal_sum, Complex.ofReal_zero] at z'
  rw [← sm_ev A (g := fun φ => g φ * Real.sin (lin y φ)) (gm.mul (lin_m y).sin), Complex.ofReal_sum, ← zero_add (Complex.I * _), ← z', mul_sum, ← sum_add_distrib]
  unfold Bv
  refine sum_congr rfl fun s _ => ?_
  rw [sr_cy, Complex.exp_mul_I]; push_cast; ring

/-! ### The Ising case -/

section ising
variable {A B : Matrix V V ℝ}

lemma B1_cy (A : Matrix V V ℝ) (y : V → ℝ) : Bv (hf A) (fun _ => 1) (cy y) = ((zz0 A * ev (ising 1) A fun φ => Real.cos (lin y φ) : ℝ) : ℂ) := by
  have := Bv_even A y (g := fun _ => 1) measurable_const fun _ => rfl
  simpa only [one_mul] using this

lemma B1_ih (A : Matrix V V ℝ) (h : V → ℝ) : Bv (hf A) (fun _ => 1) (ih h) = ((zz0 A * ev (ising 1) A fun φ => Real.exp (lin h φ) : ℝ) : ℂ) := by
  have := Bv_ih A h (g := fun _ => 1) measurable_const
  simpa only [one_mul] using this

lemma ih_norm {y h : V → ℝ} (hh : ∀ x, |h x| ≤ y x) (x : V) : ‖ih h x‖ ≤ y x := by
  unfold ih; rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]; exact hh x

lemma nz_of (y : V → ℝ) (P : Pos (ev (ising 1) B) y) : NoZ (hf B) y := by
  have e : ∀ t : ℝ, lin (fun x => t * y x) = fun φ => t * lin y φ := fun t => funext fun φ => by unfold Src.lin; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  have c : Continuous fun t : ℝ => zz0 B * ev (ising 1) B fun φ => Real.cos (t * lin y φ) := by
    have : (fun t : ℝ => zz0 B * ev (ising 1) B fun φ => Real.cos (t * lin y φ)) = fun t => ∑ s, Real.cos (t * lin y (sv s)) * wt (hf B) univ s := funext fun t => by
      rw [← sm_ev B (g := fun φ => Real.cos (t * lin y φ)) (((lin_m y).const_mul t).cos)]
    rw [this]; fun_prop
  obtain ⟨t0, ht0, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn ⟨0, by simp⟩ c.continuousOn
  refine ⟨_, mul_pos (zz0_pos B) (P t0 ht0.1 ht0.2), fun t t0 t1 => ⟨_, hm ⟨t0, t1⟩, ?_⟩⟩
  rw [B1_cy, e]

lemma hf_le (h : ∀ x y, A x y ≤ B x y) (x y : V) : hf A x y ≤ hf B x y := by unfold hf; have := h x y; linarith
lemma hf_nn (h : ∀ x y, 0 ≤ A x y) (x y : V) : 0 ≤ hf A x y := by unfold hf; have := h x y; linarith

lemma exp_pos' (A : Matrix V V ℝ) (h : V → ℝ) : 0 < ev (ising 1) A fun φ => Real.exp (lin h φ) := by
  rw [ev_sm A (lin_m h).exp]
  exact div_pos (sum_pos (fun s _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)) univ_nonempty) (zz0_pos A)

lemma ev_lin (A : Matrix V V ℝ) (k : V → ℝ) {g : (V → ℝ) → ℝ} (hg : Measurable g) : ev (ising 1) A (fun φ => lin k φ * g φ) = ∑ x, k x * ev (ising 1) A fun φ => φ x * g φ := by
  have m : ∀ x : V, Measurable fun φ : V → ℝ => φ x * g φ := fun x => (measurable_pi_apply x).mul hg
  rw [ev_sm A (g := fun φ => lin k φ * g φ) ((lin_m k).mul hg)]
  simp only [ev_sm A (m _), ← mul_div_assoc, ← sum_div]
  congr 1
  simp only [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  unfold Src.lin; rw [sum_mul, sum_mul]; exact sum_congr rfl fun x _ => by ring

/-- **Ising spins.** -/
theorem cmp_ising (h0 : ∀ x y, 0 ≤ A x y) (hAB : ∀ x y, A x y ≤ B x y) {y h : V → ℝ} (y0 : ∀ x, 0 ≤ y x) (hh : ∀ x, |h x| ≤ y x) (P : Pos (ev (ising 1) B) y) :
    Cmp (ev (ising 1) A) (ev (ising 1) B) y h := by
  have J0 := hf_nn h0
  have J1 := hf_nn fun x y => (h0 x y).trans (hAB x y)
  have JJ := hf_le hAB
  have nz := nz_of y P
  have hh' := ih_norm hh
  have cc := cy_norm y0
  have zA := zz0_pos A
  have zB := zz0_pos B
  have iA : ∀ {v : V → ℂ}, (∀ x, ‖v x‖ ≤ y x) → AS (evp v (Iv (hf A) univ)) := fun hv => Iv_h J0 JJ y0 nz hv
  have iB : ∀ {v : V → ℂ}, (∀ x, ‖v x‖ ≤ y x) → AS (evp v (Iv (hf B) univ)) := fun hv => Iv_h' J0 JJ y0 nz hv
  set CA := ev (ising 1) A fun φ => Real.cos (lin y φ) with hCA
  set CB := ev (ising 1) B fun φ => Real.cos (lin y φ) with hCB
  set EA := ev (ising 1) A fun φ => Real.exp (lin h φ) with hEA
  set EB := ev (ising 1) B fun φ => Real.exp (lin h φ) with hEB
  have EA0 : 0 < EA := exp_pos' A h
  have EB0 : 0 < EB := exp_pos' B h
  have CB0 : 0 < CB := by have := P 1 zero_le_one le_rfl; simpa only [one_mul] using this
  -- the ratios
  have rt : ∀ {p q : Matrix V V ℝ} {v : V → ℂ} {a b : ℝ}, AS (evp v (Iv (hf q) univ)) → Bv (hf p) (fun _ => 1) v = ((zz0 p * a : ℝ) : ℂ) → Bv (hf q) (fun _ => 1) v = ((zz0 q * b : ℝ) : ℂ) →
      ‖val (evp v (Rt (hf p) (hf q)))‖ = |a / b| := fun {p q v a b} i e1 e2 => by
    have zp := (zz0_pos p).ne'; have zq := (zz0_pos q).ne'
    rw [(Rt_val i).2, e1, e2, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    congr 1
    change zz0 q * (zz0 p)⁻¹ * (zz0 p * a * (zz0 q * b)⁻¹) = a / b
    rw [mul_inv]; field_simp
  obtain ⟨R1, R2⟩ := isg_ratio J0 JJ y0 nz hh'
  rw [rt (iB cc) (B1_cy A y) (B1_cy B y), rt (iB hh') (B1_ih A h) (B1_ih B h)] at R1
  rw [rt (iB cc) (B1_cy A y) (B1_cy B y), rt (iA hh') (B1_ih B h) (B1_ih A h)] at R2
  have CA0 : 0 < CA := by
    -- the value at the source zero
    have hz : ∀ x, ‖ih (0 : V → ℝ) x‖ ≤ y x := ih_norm fun x => by simpa using y0 x
    have e1 : ∀ D : Matrix V V ℝ, ev (ising 1) D (fun φ => Real.exp (lin 0 φ)) = 1 := fun D => by
      have : (fun φ : V → ℝ => Real.exp (lin 0 φ)) = fun _ => 1 := funext fun φ => by simp [Src.lin]
      rw [this, ev_sm D measurable_const]; exact div_self (zz0_pos D).ne'
    have t : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ev (ising 1) A (fun φ => Real.cos (t * lin y φ)) ≠ 0 := fun t t0 t1 h0' => by
      have hy : ∀ x, ‖cy (fun x => t * y x) x‖ ≤ y x := fun x => by
        unfold cy; rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg t0 (y0 x))]; exact mul_le_of_le_one_left (y0 x) t1
      have := (Iv_val (iA hy)).1
      rw [B1_cy] at this
      refine this ?_
      have e : lin (fun x => t * y x) = fun φ => t * lin y φ := funext fun φ => by unfold Src.lin; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      rw [e, h0', mul_zero, Complex.ofReal_zero]
    have c : Continuous fun t : ℝ => ev (ising 1) A fun φ => Real.cos (t * lin y φ) := by
      have : (fun t : ℝ => ev (ising 1) A fun φ => Real.cos (t * lin y φ)) = fun t => (∑ s, Real.cos (t * lin y (sv s)) * wt (hf A) univ s) / zz0 A := funext fun t => ev_sm A (((lin_m y).const_mul t).cos)
      rw [this]; fun_prop
    by_contra hc
    have c0 : (0 : ℝ) ≤ ev (ising 1) A fun φ => Real.cos (0 * lin y φ) := by
      have : (fun φ : V → ℝ => Real.cos (0 * lin y φ)) = fun _ => 1 := funext fun φ => by simp
      rw [this, ev_sm A measurable_const]; exact (div_self (zz0_pos A).ne').symm ▸ zero_le_one
    have c1 : (ev (ising 1) A fun φ => Real.cos (1 * lin y φ)) ≤ 0 := by simpa only [one_mul] using not_lt.1 hc
    obtain ⟨t', ht', ht0⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ)) c.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨c1, c0⟩)
    exact t t' ht'.1 ht'.2 ht0
  -- the means
  have mc' : ∀ (D : Matrix V V ℝ) (y : V → ℝ) {v : V}, AS (evp (cy y) (Iv (hf D) univ)) → val (evp (cy y) (Lq (hf D) univ v)) = ((ev (ising 1) D (fun φ => φ v * Real.sin (lin y φ)) / ev (ising 1) D fun φ => Real.cos (lin y φ) : ℝ) : ℂ) := fun D y v i => by
    have zd := (zz0_pos D).ne'
    rw [(Lq_val i v).2, B1_cy, show (fun s : V → ZMod 2 => sg (s v)) = fun s => (fun φ : V → ℝ => φ v) (sv s) from rfl, Bv_odd D y (g := fun φ => φ v) (measurable_pi_apply v) fun _ => rfl, ← Complex.ofReal_inv]
    rw [show ∀ a b : ℂ, -(Complex.I * (Complex.I * a * b)) = a * b from fun a b => by linear_combination (-a * b) * Complex.I_mul_I, ← Complex.ofReal_mul]
    congr 1; rw [mul_inv]; field_simp
  have mc := fun (D : Matrix V V ℝ) {v : V} => mc' D y (v := v)
  have mh : ∀ (D : Matrix V V ℝ) {v : V}, AS (evp (ih h) (Iv (hf D) univ)) → val (evp (ih h) (Lq (hf D) univ v)) = -Complex.I * ((ev (ising 1) D (fun φ => φ v * Real.exp (lin h φ)) / ev (ising 1) D fun φ => Real.exp (lin h φ) : ℝ) : ℂ) := fun D v i => by
    have zd := (zz0_pos D).ne'
    rw [(Lq_val i v).2, B1_ih, show (fun s : V → ZMod 2 => sg (s v)) = fun s => (fun φ : V → ℝ => φ v) (sv s) from rfl, Bv_ih D h (g := fun φ => φ v) (measurable_pi_apply v), ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    rw [neg_mul]; congr 3; rw [mul_inv]; field_simp
  have nI : ∀ r : ℝ, ‖-Complex.I * (r : ℂ)‖ = |r| := fun r => by rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have M1 : ∀ v, |ev (ising 1) B (fun φ => φ v * Real.exp (lin h φ)) / EB| ≤ ev (ising 1) B (fun φ => φ v * Real.sin (lin y φ)) / CB := fun v => by
    obtain ⟨a, b⟩ := isg_mean J1 y0 nz hh' v
    rw [mh B (iB hh'), nI] at a
    rw [mc B (iB cc)] at b
    refine a.trans (le_of_eq ?_)
    rw [mc B (iB cc)]; exact (Complex.ofReal_inj.1 b).symm
  have M2 : ∀ v, |ev (ising 1) B (fun φ => φ v * Real.exp (lin h φ)) / EB - ev (ising 1) A (fun φ => φ v * Real.exp (lin h φ)) / EA|
      ≤ ev (ising 1) B (fun φ => φ v * Real.sin (lin y φ)) / CB - ev (ising 1) A (fun φ => φ v * Real.sin (lin y φ)) / CA := fun v => by
    obtain ⟨a, b⟩ := isg_diff J0 JJ y0 nz hh' v
    rw [mh B (iB hh'), mh A (iA hh'), ← mul_sub, ← Complex.ofReal_sub, nI] at a
    rw [mc B (iB cc), mc A (iA cc), ← Complex.ofReal_sub] at a b
    exact a.trans (le_of_eq (Complex.ofReal_inj.1 b).symm)
  have me := (lin_m h).exp
  have ms := (lin_m y).sin
  have mco := (lin_m y).cos
  have K1 : ∀ k : V → ℝ, (∀ x, 0 ≤ k x) → |ev (ising 1) B (fun φ => lin k φ * Real.exp (lin h φ)) / EB| ≤ ev (ising 1) B (fun φ => lin k φ * Real.sin (lin y φ)) / CB := fun k k0 => by
    rw [ev_lin B k me, ev_lin B k ms, sum_div, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [mul_div_assoc, mul_div_assoc, abs_mul, abs_of_nonneg (k0 x)]
    exact mul_le_mul_of_nonneg_left (M1 x) (k0 x)
  have m2 : ∀ {k k' : V → ℝ} {g : (V → ℝ) → ℝ}, Measurable g → ev (ising 1) B (fun φ => lin k φ * lin k' φ * g φ) = ∑ u, ∑ w, k u * (k' w * ev (ising 1) B fun φ => φ u * φ w * g φ) := fun {k k' g} hg => by
    simp only [mul_assoc]
    rw [ev_lin B k (g := fun φ => lin k' φ * g φ) ((lin_m k').mul hg)]
    refine sum_congr rfl fun u _ => ?_
    have : (fun φ : V → ℝ => φ u * (lin k' φ * g φ)) = fun φ => lin k' φ * (φ u * g φ) := funext fun φ => by ring
    rw [this, ev_lin B k' (g := fun φ => φ u * g φ) ((measurable_pi_apply u).mul hg), mul_sum]
    refine sum_congr rfl fun w _ => ?_
    congr 3; ext φ; ring
  refine ⟨CA0, ?_, ?_, fun k k0 => ?_, fun k k0 => ?_, fun k k' k0 k0' => ?_, fun y1 y10 y11 C1 k k' k0 k0' => ?_⟩
  · rw [abs_of_pos (div_pos CA0 CB0), abs_of_pos (div_pos EA0 EB0), div_le_div_iff₀ EB0 CB0] at R1; exact R1
  · rw [abs_of_pos (div_pos CA0 CB0), abs_of_pos (div_pos EB0 EA0), div_le_div_iff₀ EA0 CB0] at R2; exact R2
  · have := K1 k k0
    rwa [abs_div, abs_of_pos EB0, div_le_div_iff₀ EB0 CB0] at this
  · rw [ev_lin B k me, ev_lin B k ms, ev_lin A k me, ev_lin A k ms, sum_div, sum_div, sum_div, sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc, ← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (k0 x)]
    exact mul_le_mul_of_nonneg_left (M2 x) (k0 x)
  · have T : ∀ u w, ev (ising 1) B (fun φ => φ u * φ w) ≤ ev (ising 1) B (fun φ => φ u * (φ w * Real.cos (lin y φ))) / CB
        + ev (ising 1) B (fun φ => φ u * Real.sin (lin y φ)) / CB * (ev (ising 1) B (fun φ => φ w * Real.sin (lin y φ)) / CB) := fun u w => by
      obtain ⟨a, b⟩ := isg_two (y1 := 0) J1 y0 (fun _ => le_rfl) y0 nz u w
      have gm : Measurable fun φ : V → ℝ => φ u * φ w := (measurable_pi_apply u).mul (measurable_pi_apply w)
      have ge : ∀ φ : V → ℝ, (fun φ : V → ℝ => φ u * φ w) (-φ) = (fun φ : V → ℝ => φ u * φ w) φ := fun φ => by simp
      have b2 : ∀ y' : V → ℝ, Bv (hf B) (fun s => sg (s u) * sg (s w)) (cy y') * (Bv (hf B) (fun _ => 1) (cy y'))⁻¹ = ((ev (ising 1) B (fun φ => φ u * φ w * Real.cos (lin y' φ)) / ev (ising 1) B fun φ => Real.cos (lin y' φ) : ℝ) : ℂ) := fun y' => by
        rw [B1_cy, show (fun s : V → ZMod 2 => sg (s u) * sg (s w)) = fun s => (fun φ : V → ℝ => φ u * φ w) (sv s) from rfl, Bv_even B y' gm ge, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
        congr 1; rw [mul_inv]; have := zB.ne'; field_simp
      have c0 : ∀ φ : V → ℝ, Real.cos (lin 0 φ) = 1 := fun φ => by simp [Src.lin]
      have s0 : ∀ φ : V → ℝ, Real.sin (lin 0 φ) = 0 := fun φ => by simp [Src.lin]
      have zz : ∀ v, val (evp (cy 0) (Lq (hf B) univ v)) = 0 := fun v => by
        have i : AS (evp (cy (0 : V → ℝ)) (Iv (hf B) univ)) := iB fun x => by simpa [cy] using y0 x
        rw [(Lq_val i v).2, show (fun s : V → ZMod 2 => sg (s v)) = fun s => (fun φ : V → ℝ => φ v) (sv s) from rfl, Bv_odd B 0 (g := fun φ => φ v) (measurable_pi_apply v) fun _ => rfl]
        simp only [s0, mul_zero]
        rw [show ev (ising 1) B (fun _ => 0) = 0 by rw [ev_sm B measurable_const]; simp]; simp
      have one : ev (ising 1) B (fun _ => 1) = 1 := by rw [ev_sm B measurable_const]; exact div_self zB.ne'
      rw [zz, zero_mul, add_zero, b2, b2] at a
      rw [b2] at b
      simp only [c0, mul_one, one, div_one] at a
      rw [mc B (iB cc), mc B (iB cc), ← Complex.ofReal_mul, ← Complex.ofReal_add] at a b
      rw [Complex.norm_real, Real.norm_eq_abs] at a
      have b' := Complex.ofReal_inj.1 b
      have r : (fun φ : V → ℝ => φ u * (φ w * Real.cos (lin y φ))) = fun φ => φ u * φ w * Real.cos (lin y φ) := funext fun φ => by ring
      rw [r]
      exact (le_abs_self _).trans (a.trans (le_of_eq b'.symm))
    have m2 : ∀ {g : (V → ℝ) → ℝ}, Measurable g → ev (ising 1) B (fun φ => lin k φ * (lin k' φ * g φ)) = ∑ u, ∑ w, k u * (k' w * ev (ising 1) B fun φ => φ u * (φ w * g φ)) := fun {g} hg => by
      rw [ev_lin B k (g := fun φ => lin k' φ * g φ) ((lin_m k').mul hg)]
      refine sum_congr rfl fun u _ => ?_
      have : (fun φ : V → ℝ => φ u * (lin k' φ * g φ)) = fun φ => lin k' φ * (φ u * g φ) := funext fun φ => by ring
      rw [this, ev_lin B k' (g := fun φ => φ u * g φ) ((measurable_pi_apply u).mul hg), mul_sum]
      refine sum_congr rfl fun w _ => ?_
      congr 3; ext φ; ring
    have e1 := m2 (g := fun _ => 1) measurable_const
    simp only [mul_one] at e1
    have e2 := m2 (g := fun φ => Real.cos (lin y φ)) mco
    simp only [← mul_assoc] at e2
    rw [e1, e2, ev_lin B k ms, ev_lin B k' ms, sum_div, sum_div, sum_div, sum_mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [sum_div, ← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    have := mul_le_mul_of_nonneg_left (T u w) (mul_nonneg (k0 u) (k0' w))
    simp only [← mul_assoc] at this
    calc _ = k u * k' w * ev (ising 1) B (fun φ => φ u * φ w) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · have i1 : AS (evp (cy y1) (Iv (hf B) univ)) := iB fun x => (cy_norm y10 x).trans (y11 x)
    have gm : ∀ u w, Measurable fun φ : V → ℝ => φ u * φ w := fun u w => (measurable_pi_apply u).mul (measurable_pi_apply w)
    have b2 : ∀ (y' : V → ℝ) (u w : V), Bv (hf B) (fun s => sg (s u) * sg (s w)) (cy y') * (Bv (hf B) (fun _ => 1) (cy y'))⁻¹ = ((ev (ising 1) B (fun φ => φ u * φ w * Real.cos (lin y' φ)) / ev (ising 1) B fun φ => Real.cos (lin y' φ) : ℝ) : ℂ) := fun y' u w => by
      rw [B1_cy, show (fun s : V → ZMod 2 => sg (s u) * sg (s w)) = fun s => (fun φ : V → ℝ => φ u * φ w) (sv s) from rfl, Bv_even B y' (gm u w) (fun φ => by simp), ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1; rw [mul_inv]; have := zB.ne'; field_simp
    have T : ∀ u w, ev (ising 1) B (fun φ => φ u * φ w * Real.cos (lin y1 φ)) / ev (ising 1) B (fun φ => Real.cos (lin y1 φ))
          + ev (ising 1) B (fun φ => φ u * Real.sin (lin y1 φ)) / ev (ising 1) B (fun φ => Real.cos (lin y1 φ)) * (ev (ising 1) B (fun φ => φ w * Real.sin (lin y1 φ)) / ev (ising 1) B fun φ => Real.cos (lin y1 φ))
        ≤ ev (ising 1) B (fun φ => φ u * φ w * Real.cos (lin y φ)) / CB
          + ev (ising 1) B (fun φ => φ u * Real.sin (lin y φ)) / CB * (ev (ising 1) B (fun φ => φ w * Real.sin (lin y φ)) / CB) := fun u w => by
      obtain ⟨a, b⟩ := isg_two J1 y0 y10 y11 nz u w
      rw [mc B (iB cc), mc B (iB cc), b2 y, ← Complex.ofReal_mul, ← Complex.ofReal_add] at a b
      rw [mc' B y1 i1, mc' B y1 i1, b2 y1, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at a
      exact (le_abs_self _).trans (a.trans (le_of_eq (Complex.ofReal_inj.1 b).symm))
    have X : ∀ (Y : V → ℝ) (r : ℝ), ev (ising 1) B (fun φ => lin k φ * lin k' φ * Real.cos (lin Y φ)) / r + ev (ising 1) B (fun φ => lin k φ * Real.sin (lin Y φ)) / r * (ev (ising 1) B (fun φ => lin k' φ * Real.sin (lin Y φ)) / r)
        = ∑ u, ∑ w, k u * k' w * (ev (ising 1) B (fun φ => φ u * φ w * Real.cos (lin Y φ)) / r + ev (ising 1) B (fun φ => φ u * Real.sin (lin Y φ)) / r * (ev (ising 1) B (fun φ => φ w * Real.sin (lin Y φ)) / r)) := fun Y r => by
      rw [m2 (lin_m Y).cos, ev_lin B k (lin_m Y).sin, ev_lin B k' (lin_m Y).sin, sum_div, sum_div, sum_div, sum_mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_div, ← sum_add_distrib]
      exact sum_congr rfl fun w _ => by ring
    rw [X, X]
    exact sum_le_sum fun u _ => sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (T u w) (mul_nonneg (k0 u) (k0' w))

end ising

end DSTriviality.Urs
