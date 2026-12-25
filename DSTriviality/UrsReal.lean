module

public import DSTriviality.UrsEval

/-!
# Signed sources and imaginary sources for Ising spins

Finite Ising systems with couplings `0 ≤ J ≤ J'`, and `y ≥ 0` such that `⟨cos t σ(y)⟩' > 0` for `0 ≤ t ≤ 1`.  Let `|h| ≤ y`.
`isg_ratio`: `⟨e^{σ(h)}⟩ / ⟨e^{σ(h)}⟩'` and its inverse are at most `⟨cos σ(y)⟩ / ⟨cos σ(y)⟩'`, all normalised.  `isg_mean`, `isg_diff`: the mean in the source `h`, and its change with the couplings,
are bounded by the same quantities in the source `i y`.  `isg_two`: the two-point function in the source `i y` from below.
-/

@[expose] public section

open Finset Filter Topology
open scoped ComplexOrder

set_option linter.unusedSectionVars false

namespace DSTriviality.Urs

open Current (sg)

variable {V : Type} [Fintype V] [DecidableEq V]

local notation "Rr" => PowerSeries (MvPolynomial V ℂ)

/-- `D f = f g`, `D f' = - f' g` with `g ≥ 0`, and the same value at zero. -/
lemma Po_two {F G : Rr} {g : V → Rr} (hF : ∀ v, Dv v F = F * g v) (hG : ∀ v, Dv v G = -(G * g v)) (hg : ∀ v, Po (g v)) (g0 : ∀ v, PowerSeries.coeff 0 (g v) = 0) {a : ℝ} (a0 : 0 ≤ a)
    (eF : ep F = PowerSeries.C (a : ℂ)) (eG : ep G = PowerSeries.C (a : ℂ)) : Po (F + G) ∧ Po (F - G) := by
  have key : ∀ k, Nn0 (PowerSeries.coeff k (F + G)) ∧ Nn0 (PowerSeries.coeff k (F - G)) := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    have m : ∀ {A : Rr}, (∀ j < k, Nn0 (PowerSeries.coeff j A)) → ∀ v, Nn0 (PowerSeries.coeff k (A * g v)) := fun {A} hA v => by
      rw [PowerSeries.coeff_mul]
      refine .sum _ fun x hx => ?_
      have hx := mem_antidiagonal.1 hx
      by_cases h : x.2 = 0
      · rw [h, g0, mul_zero]; exact .zero
      · exact (hA _ (by omega)).mul (hg v _)
    constructor
    · refine .of_pd ?_ fun v => ?_
      · rw [← coeff_ep, map_add, eF, eG, ← map_add, ← Complex.ofReal_add]; exact C_nonneg (by positivity) k
      · rw [← coeff_Dv, map_add, hF, hG, show F * g v + -(G * g v) = (F - G) * g v by ring]; exact m (fun j hj => (ih j hj).2) v
    · refine .of_pd ?_ fun v => ?_
      · rw [← coeff_ep, map_sub, eF, eG, sub_self, map_zero]
      · rw [← coeff_Dv, map_sub, hF, hG, show F * g v - -(G * g v) = (F + G) * g v by ring]; exact m (fun j hj => (ih j hj).1) v
  exact ⟨fun k => (key k).1, fun k => (key k).2⟩

variable {J J' : V → V → ℝ}

/-- `Ph J / Ph J'`, normalised. -/
noncomputable def Rt (J J' : V → V → ℝ) : Rr := kk (((br0 J' univ fun _ => 1) * (br0 J univ fun _ => 1)⁻¹ : ℝ) : ℂ) * (Ph J univ * Iv J' univ)

lemma Rt_D (v : V) : Dv v (Rt J J') = Rt J J' * (Lq J' univ v - Lq J univ v) := by
  unfold Rt; rw [Dv_kmul, Dv_mul, Dv_Iv, Dv_Ph]; ring

lemma Rt_ep : ep (Rt J J' : Rr) = PowerSeries.C ((1 : ℝ) : ℂ) := by
  have a := (br0_pos J univ).ne'
  have b := (br0_pos J' univ).ne'
  unfold Rt Ph; rw [map_mul, map_mul, ep_kk, ep_br, ep_Iv, ← map_mul, ← map_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 2; field_simp

lemma Rt_Po (J0 : ∀ x y, 0 ≤ J x y) (hJ : ∀ x y, J x y ≤ J' x y) : Po (Rt J J' + Rt J' J) ∧ Po (Rt J J' - Rt J' J) :=
  Po_two (g := fun v => Lq J' univ v - Lq J univ v) Rt_D (fun v => by rw [Rt_D]; ring) (fun v => Ld_Po J0 hJ v) (fun v => by rw [map_sub, Lq_c0, Lq_c0, sub_zero]) zero_le_one Rt_ep Rt_ep

/-- The characteristic function has no zero on the segment up to `y`. -/
def NoZ (J : V → V → ℝ) (y : V → ℝ) : Prop := ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ r : ℝ, m ≤ r ∧ Bv J (fun _ => 1) (cy fun x => t * y x) = r

lemma cy_norm {y : V → ℝ} (y0 : ∀ x, 0 ≤ y x) (x : V) : ‖cy y x‖ ≤ y x := by unfold cy; rw [Complex.norm_real, Real.norm_of_nonneg (y0 x)]

section
variable (J0 : ∀ x y, 0 ≤ J x y) (hJ : ∀ x y, J x y ≤ J' x y) {y : V → ℝ} (y0 : ∀ x, 0 ≤ y x) (nz : NoZ J' y)
include J0 hJ y0 nz

lemma IvJ' : AS (evp (cy y) (Iv J' univ)) := by
  obtain ⟨m, m0, hm⟩ := nz
  exact Iv_AS (fun x z => (J0 x z).trans (hJ x z)) y0 m0 hm

/-- The inverse for the smaller couplings converges too. -/
lemma IvJ : AS (evp (cy y) (Iv J univ)) := by
  have a := (br0_pos J univ); have b := (br0_pos J' univ)
  set c : ℝ := (br0 J' univ fun _ => 1) * (br0 J univ fun _ => 1)⁻¹ with hc
  have c0 : 0 < c := by positivity
  have P : Po (Rt J J' - 1) := .of fun n => Tn.of_Dv (by rw [map_sub, Rt_ep, map_one, Complex.ofReal_one, map_one, sub_self]) fun v => by
    have R1 : Po (Rt J J') := by
      obtain ⟨p, q⟩ := Rt_Po J0 hJ
      have := (p.add q).kk (a := 1 / 2) (by norm_num)
      have k : (kk ((1 / 2 : ℝ) : ℂ) : Rr) * 2 = 1 := by rw [two_kk, ← map_mul, ← Complex.ofReal_mul]; norm_num
      have e : Rt J J' = kk ((1 / 2 : ℝ) : ℂ) * (Rt J J' + Rt J' J + (Rt J J' - Rt J' J)) := by linear_combination (-(Rt J J')) * k
      rw [e]; exact this
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Rt_D]
    exact (R1.T n).mul ((Ld_Po J0 hJ v).T n)
  have h := nn_cmp (f := Iv J univ) (g := kk (c : ℂ) * Iv J' univ) (Iv_Po J0) (by
    have := (Iv_Po J0 (V := V)).mul P
    have e : kk (c : ℂ) * Iv J' univ - Iv J univ = Iv J univ * (Rt J J' - 1) := by
      unfold Rt; rw [← hc]
      linear_combination (-(kk (c : ℂ) * Iv J' univ)) * Ph_Iv J univ
    rw [e]; exact this) y0 (by rw [map_mul, evp_kk]; exact (AS_C _).mul (IvJ' J0 hJ y0 nz))
  exact h

lemma Iv_h {h : V → ℂ} (hh : ∀ x, ‖h x‖ ≤ y x) : AS (evp h (Iv J univ)) := (nn_val (Iv_Po J0) hh (IvJ J0 hJ y0 nz)).1
lemma Iv_h' {h : V → ℂ} (hh : ∀ x, ‖h x‖ ≤ y x) : AS (evp h (Iv J' univ)) := (nn_val (Iv_Po fun x z => (J0 x z).trans (hJ x z)) hh (IvJ' J0 hJ y0 nz)).1

end

lemma Iv_val {h : V → ℂ} (a : AS (evp h (Iv J univ))) : Bv J (fun _ => 1) h ≠ 0 ∧ val (evp h (Iv J univ)) = (Bv J (fun _ => 1) h)⁻¹ := by
  have b := br_val J (fun _ => 1) h
  have k : Bv J (fun _ => 1) h * val (evp h (Iv J univ)) = 1 := by
    rw [← b.2, ← val_mul b.1 a, ← map_mul]
    have := Ph_Iv J univ (V := V)
    unfold Ph at this
    rw [this, map_one, val_one]
  exact ⟨left_ne_zero_of_mul_eq_one k, eq_inv_of_mul_eq_one_right k⟩

lemma Rt_val {h : V → ℂ} (a : AS (evp h (Iv J' univ))) :
    AS (evp h (Rt J J')) ∧ val (evp h (Rt J J')) = (((br0 J' univ fun _ => 1) * (br0 J univ fun _ => 1)⁻¹ : ℝ) : ℂ) * (Bv J (fun _ => 1) h * (Bv J' (fun _ => 1) h)⁻¹) := by
  have b := br_val J (fun _ => 1) h
  unfold Rt Ph
  rw [map_mul, map_mul, evp_kk]
  exact ⟨(AS_C _).mul (b.1.mul a), by rw [val_mul (AS_C _) (b.1.mul a), val_mul b.1 a, val_C, b.2, (Iv_val a).2]⟩

lemma AS_iz (h : V → ℂ) : AS (evp h iz) ∧ val (evp h iz) = Complex.I := by
  have : evp h (iz : Rr) = PowerSeries.C Complex.I * PowerSeries.X := by
    unfold iz; rw [map_mul, evp_kk]; congr 1
    exact PowerSeries.map_X _
  rw [this]; exact ⟨(AS_C _).mul AS_X, by rw [val_mul (AS_C _) AS_X, val_C, val_X, mul_one]⟩

lemma Lq_val {h : V → ℂ} (a : AS (evp h (Iv J univ))) (v : V) : AS (evp h (Lq J univ v)) ∧ val (evp h (Lq J univ v)) = -(Complex.I * (Bv J (fun s => sg (s v)) h * (Bv J (fun _ => 1) h)⁻¹)) := by
  have b := br_val J (fun s => sg (s v)) h
  have i := AS_iz h
  rw [Lq_in (mem_univ v), map_neg, map_mul, map_mul]
  exact ⟨(i.1.mul (b.1.mul a)).neg, by rw [val_neg, val_mul i.1 (b.1.mul a), val_mul b.1 a, i.2, b.2, (Iv_val a).2]⟩

/-- **The ratios.** -/
theorem isg_ratio (J0 : ∀ x y, 0 ≤ J x y) (hJ : ∀ x y, J x y ≤ J' x y) {y : V → ℝ} (y0 : ∀ x, 0 ≤ y x) (nz : NoZ J' y) {h : V → ℂ} (hh : ∀ x, ‖h x‖ ≤ y x) :
    ‖val (evp h (Rt J J'))‖ ≤ ‖val (evp (cy y) (Rt J J'))‖ ∧ ‖val (evp h (Rt J' J))‖ ≤ ‖val (evp (cy y) (Rt J J'))‖ := by
  obtain ⟨p, q⟩ := Rt_Po J0 hJ
  have cc := cy_norm y0
  have a1 := (Rt_val (J := J) (Iv_h' J0 hJ y0 nz hh)).1
  have a2 := (Rt_val (J := J') (Iv_h J0 hJ y0 nz hh)).1
  have b1 := (Rt_val (J := J) (Iv_h' J0 hJ y0 nz cc)).1
  have b2 := (Rt_val (J := J') (Iv_h J0 hJ y0 nz cc)).1
  have P := nn_val p hh (by rw [map_add]; exact b1.add b2)
  have Q := nn_val q hh (by rw [map_sub]; exact b1.sub b2)
  rw [map_add, map_add, val_add a1 a2, val_add b1 b2] at P
  rw [map_sub, map_sub, val_sub a1 a2, val_sub b1 b2] at Q
  set A := val (evp h (Rt J J')); set B := val (evp h (Rt J' J))
  set C := val (evp (cy y) (Rt J J')); set D := val (evp (cy y) (Rt J' J))
  have e : ‖C + D‖ + ‖C - D‖ = 2 * ‖C‖ := by
    have k : (2 : ℂ) * C = ((‖C + D‖ + ‖C - D‖ : ℝ) : ℂ) := by rw [Complex.ofReal_add, ← P.2.2, ← Q.2.2]; ring
    have := congrArg norm k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_ofNat] at this
    exact this.symm
  have u : ‖A + B‖ + ‖A - B‖ ≤ 2 * ‖C‖ := e ▸ add_le_add P.2.1 Q.2.1
  constructor
  · have : 2 * ‖A‖ ≤ ‖A + B‖ + ‖A - B‖ := by
      calc 2 * ‖A‖ = ‖(A + B) + (A - B)‖ := by rw [show (A + B) + (A - B) = 2 * A by ring, norm_mul, Complex.norm_ofNat]
        _ ≤ _ := norm_add_le _ _
    linarith
  · have : 2 * ‖B‖ ≤ ‖A + B‖ + ‖A - B‖ := by
      calc 2 * ‖B‖ = ‖(A + B) - (A - B)‖ := by rw [show (A + B) - (A - B) = 2 * B by ring, norm_mul, Complex.norm_ofNat]
        _ ≤ _ := norm_sub_le _ _
    linarith

/-- **The mean.** -/
theorem isg_mean (J0 : ∀ x y, 0 ≤ J x y) {y : V → ℝ} (y0 : ∀ x, 0 ≤ y x) (nz : NoZ J y) {h : V → ℂ} (hh : ∀ x, ‖h x‖ ≤ y x) (v : V) :
    ‖val (evp h (Lq J univ v))‖ ≤ ‖val (evp (cy y) (Lq J univ v))‖ ∧ val (evp (cy y) (Lq J univ v)) = ((‖val (evp (cy y) (Lq J univ v))‖ : ℝ) : ℂ) :=
  (nn_val (Lq_Po J0 v) hh (Lq_val (Iv_h J0 (fun _ _ => le_rfl) y0 nz (cy_norm y0)) v).1).2

/-- **The change of the mean with the couplings.** -/
theorem isg_diff (J0 : ∀ x y, 0 ≤ J x y) (hJ : ∀ x y, J x y ≤ J' x y) {y : V → ℝ} (y0 : ∀ x, 0 ≤ y x) (nz : NoZ J' y) {h : V → ℂ} (hh : ∀ x, ‖h x‖ ≤ y x) (v : V) :
    ‖val (evp h (Lq J' univ v)) - val (evp h (Lq J univ v))‖ ≤ ‖val (evp (cy y) (Lq J' univ v)) - val (evp (cy y) (Lq J univ v))‖ ∧
      val (evp (cy y) (Lq J' univ v)) - val (evp (cy y) (Lq J univ v)) = ((‖val (evp (cy y) (Lq J' univ v)) - val (evp (cy y) (Lq J univ v))‖ : ℝ) : ℂ) := by
  have cc := cy_norm y0
  have a1 := (Lq_val (Iv_h' J0 hJ y0 nz hh) v).1
  have a2 := (Lq_val (Iv_h J0 hJ y0 nz hh) v).1
  have b1 := (Lq_val (Iv_h' J0 hJ y0 nz cc) v).1
  have b2 := (Lq_val (Iv_h J0 hJ y0 nz cc) v).1
  have := (nn_val (Ld_Po J0 hJ v) hh (by rw [map_sub]; exact b1.sub b2)).2
  rwa [map_sub, map_sub, val_sub a1 a2, val_sub b1 b2] at this

/-- **The two-point function in the imaginary source.**  Its second derivative in the source increases with the source. -/
theorem isg_two (J0 : ∀ x y, 0 ≤ J x y) {y y1 : V → ℝ} (y0 : ∀ x, 0 ≤ y x) (y10 : ∀ x, 0 ≤ y1 x) (y11 : ∀ x, y1 x ≤ y x) (nz : NoZ J y) (u w : V) :
    ‖Bv J (fun s => sg (s u) * sg (s w)) (cy y1) * (Bv J (fun _ => 1) (cy y1))⁻¹ + val (evp (cy y1) (Lq J univ u)) * val (evp (cy y1) (Lq J univ w))‖
      ≤ ‖Bv J (fun s => sg (s u) * sg (s w)) (cy y) * (Bv J (fun _ => 1) (cy y))⁻¹ + val (evp (cy y) (Lq J univ u)) * val (evp (cy y) (Lq J univ w))‖ ∧
    Bv J (fun s => sg (s u) * sg (s w)) (cy y) * (Bv J (fun _ => 1) (cy y))⁻¹ + val (evp (cy y) (Lq J univ u)) * val (evp (cy y) (Lq J univ w))
      = ((‖Bv J (fun s => sg (s u) * sg (s w)) (cy y) * (Bv J (fun _ => 1) (cy y))⁻¹ + val (evp (cy y) (Lq J univ u)) * val (evp (cy y) (Lq J univ w))‖ : ℝ) : ℂ) := by
  have cc := cy_norm y0
  have zz : ∀ x, ‖cy y1 x‖ ≤ y x := fun x => (cy_norm y10 x).trans (y11 x)
  obtain ⟨-, -, -, e⟩ := D2 (W := univ) J0 (mem_univ u) (mem_univ w)
  have P : Po (Dv w (Lq J univ u)) := .of fun n => ((Lq_Po J0 u).T n).Dv w
  have X2 : ∀ h : V → ℂ, evp h (PowerSeries.X ^ 2 : Rr) = PowerSeries.X * PowerSeries.X := fun h => by rw [sq, map_mul]; congr 1 <;> exact PowerSeries.map_X _
  have V : ∀ {h : V → ℂ}, (∀ x, ‖h x‖ ≤ y x) → AS (evp h (Dv w (Lq J univ u))) ∧
      val (evp h (Dv w (Lq J univ u))) = Bv J (fun s => sg (s u) * sg (s w)) h * (Bv J (fun _ => 1) h)⁻¹ + val (evp h (Lq J univ u)) * val (evp h (Lq J univ w)) := fun {h} hh => by
    have i := Iv_h J0 (fun _ _ => le_rfl) y0 nz hh
    have b := br_val J (fun s => sg (s u) * sg (s w)) h
    have a1 := (Lq_val i u).1
    have a2 := (Lq_val i w).1
    have t : Dv w (Lq J univ u) = PowerSeries.X ^ 2 * (br J univ (fun s => sg (s u) * sg (s w)) * Iv J univ) + Lq J univ u * Lq J univ w := by rw [e]; ring
    have x2 := AS_X.mul AS_X
    rw [t, map_add, map_mul, map_mul, map_mul, X2]
    exact ⟨(x2.mul (b.1.mul i)).add (a1.mul a2), by rw [val_add (x2.mul (b.1.mul i)) (a1.mul a2), val_mul x2 (b.1.mul i), val_mul AS_X AS_X, val_mul b.1 i, val_mul a1 a2, val_X, b.2, (Iv_val i).2]; ring⟩
  have := (nn_val P zz (V cc).1).2
  rwa [(V cc).2, (V zz).2] at this

end DSTriviality.Urs
