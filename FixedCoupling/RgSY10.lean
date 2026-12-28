import FixedCoupling.RgSY9

/-!
**Proposition 1, second bound in (1)**, the bound `‖(Loc_X F)(X)‖_{h,T(0)} ≤ C ‖F‖_{h,T(0)}`, and
the bound **(2)** for the coefficients at a site (`t1_t7_localisation.md`, Section 3).

`sY_T p h R F a` is `‖F‖_{h,T(0)} ≤ a`: there are bounds of the orders `n` with a sum at most `a`.

DIFFERENCE FROM THE TEXT. As in `RgSY9`. (2) is derived from the first bound and the projection
property, not from dual functions. `p ≥ 2` is used where the text uses it.
-/

open Finset

namespace Rg
open sY_Idx

variable {d : ℕ} {Y : Finset (sY_Site d)}

section Bounds
variable {p : ℕ} {h R A : ℝ} {f : sY_Site d → ℝ}

lemma sY_nm_zero (hf : sY_Nm p h R f A) (x : sY_Site d) : |f x| ≤ h * A := by
  simpa [sY_nab] using hf [] (Nat.zero_le _) x

lemma sY_nm_first (hp : 1 ≤ p) (hR : 0 < R) (hf : sY_Nm p h R f A) (b : Bool × Fin d)
    (x : sY_Site d) : |f (x + sY_stp b) - f x| ≤ h * A / R := by
  rw [le_div_iff₀ hR, mul_comm]
  simpa [sY_nab] using hf [b] (by simpa using hp) x

lemma sY_nm_second (hp : 2 ≤ p) (hR : 0 < R) (hf : sY_Nm p h R f A) (b b' : Bool × Fin d)
    (x : sY_Site d) :
    |f (x + sY_stp b' + sY_stp b) - f (x + sY_stp b') - (f (x + sY_stp b) - f x)| ≤ h * A / R ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  simpa [sY_nab] using hf [b, b'] (by simpa using hp) x

lemma sY_nm_fwd (hp : 1 ≤ p) (hR : 0 < R) (hf : sY_Nm p h R f A) (μ : Fin d) (x : sY_Site d) :
    |f (x + sY_e μ) - f x| ≤ h * A / R := by
  simpa [sY_stp] using sY_nm_first hp hR hf (true, μ) x

lemma sY_nm_bwd (hp : 1 ≤ p) (hR : 0 < R) (hf : sY_Nm p h R f A) (μ : Fin d) (x : sY_Site d) :
    |f (x - sY_e μ) - f x| ≤ h * A / R := by
  simpa [sY_stp, ← sub_eq_add_neg] using sY_nm_first hp hR hf (false, μ) x

lemma sY_nm_D (hp : 1 ≤ p) (hR : 0 < R) (hf : sY_Nm p h R f A) (μ : Fin d) (x : sY_Site d) :
    |sY_D μ f x| ≤ h * A / R := by
  have a := abs_le.1 (sY_nm_fwd hp hR hf μ x)
  have b := abs_le.1 (sY_nm_bwd hp hR hf μ x)
  unfold sY_D; rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma sY_nm_DD (hp : 2 ≤ p) (hR : 0 < R) (hf : sY_Nm p h R f A) (μ ν : Fin d) (x : sY_Site d) :
    |sY_DD μ ν f x| ≤ h * A / R ^ 2 := by
  unfold sY_DD
  split_ifs
  · have a := sY_nm_second hp hR hf (true, μ) (true, μ) (x - sY_e μ)
    simp only [sY_stp, ite_true, sub_add_cancel] at a
    unfold sY_L; convert a using 2; ring
  · have a := abs_le.1 (sY_nm_second hp hR hf (true, ν) (true, μ) x)
    have b := abs_le.1 (sY_nm_second hp hR hf (false, ν) (true, μ) x)
    have c := abs_le.1 (sY_nm_second hp hR hf (true, ν) (false, μ) x)
    have e := abs_le.1 (sY_nm_second hp hR hf (false, ν) (false, μ) x)
    simp only [sY_stp, ite_true, Bool.false_eq_true, ite_false, ← sub_eq_add_neg] at a b c e
    unfold sY_D; rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, e.1, e.2]

lemma sY_abs_mul_le {a b s t : ℝ} (ha : |a| ≤ s) (hb : |b| ≤ t) : |a * b| ≤ s * t := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma sY_abs_add_le {a b t : ℝ} (ha : |a| ≤ t) (hb : |b| ≤ t) : |a + b| ≤ 2 * t :=
  (abs_add_le a b).trans (by linarith)

/-- The quadratic monomials are bounded forms. -/
lemma sY_pol_le (hp : 2 ≤ p) (hR : 0 < R) {g : sY_Site d → ℝ} {A' : ℝ} (hf : sY_Nm p h R f A)
    (hg : sY_Nm p h R g A') (S : sY_Idx d) (hS : sY_deg S = 2) (x : sY_Site d) :
    |sY_pol S f g x| ≤ 2 * (h ^ 2 / R ^ sY_dif S * (A * A')) := by
  have hp1 : 1 ≤ p := by omega
  cases S with
  | one => simp [sY_deg] at hS
  | four => simp [sY_deg] at hS
  | two =>
    have := sY_abs_mul_le (sY_nm_zero hf x) (sY_nm_zero hg x)
    simp only [sY_pol, sY_dif]
    rw [abs_mul, abs_two]
    linarith [this, show h * A * (h * A') = h ^ 2 / R ^ 0 * (A * A') by ring]
  | d1 μ =>
    refine (sY_abs_add_le (t := h ^ 2 / R * (A * A'))
      ((sY_abs_mul_le (sY_nm_zero hf x) (sY_nm_D hp1 hR hg μ x)).trans_eq (by ring))
      ((sY_abs_mul_le (sY_nm_zero hg x) (sY_nm_D hp1 hR hf μ x)).trans_eq (by ring))).trans_eq ?_
    simp [sY_dif]
  | dd q =>
    exact sY_abs_add_le (t := h ^ 2 / R ^ 2 * (A * A'))
      ((sY_abs_mul_le (sY_nm_zero hf x) (sY_nm_DD hp hR hg _ _ x)).trans_eq (by ring))
      ((sY_abs_mul_le (sY_nm_zero hg x) (sY_nm_DD hp hR hf _ _ x)).trans_eq (by ring))
  | gg q =>
    simp only [sY_pol, sY_dif]
    split_ifs
    · exact sY_abs_add_le
        ((sY_abs_mul_le (sY_nm_fwd hp1 hR hf _ x) (sY_nm_fwd hp1 hR hg _ x)).trans_eq (by field_simp))
        ((sY_abs_mul_le (sY_nm_bwd hp1 hR hf _ x) (sY_nm_bwd hp1 hR hg _ x)).trans_eq (by field_simp))
    · exact sY_abs_add_le
        ((sY_abs_mul_le (sY_nm_D hp1 hR hf _ x) (sY_nm_D hp1 hR hg _ x)).trans_eq (by field_simp))
        ((sY_abs_mul_le (sY_nm_D hp1 hR hg _ x) (sY_nm_D hp1 hR hf _ x)).trans_eq (by field_simp))
end Bounds

/-- Directional derivatives of a power of a linear form. -/
lemma sY_dl_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (l : E →L[ℝ] ℝ) (m : ℕ)
    (L : List E) (z : E) :
    sY_dl L (fun φ => l φ ^ m) z = m.descFactorial L.length * l z ^ (m - L.length) * (L.map l).prod := by
  induction L generalizing z with
  | nil => simp [sY_dl]
  | cons v L ih =>
    simp only [sY_dl]
    rw [funext ih]
    have := (((hasDerivAt_pow (m - L.length) (l z)).comp_hasFDerivAt z l.hasFDerivAt).const_mul
      (m.descFactorial L.length : ℝ)).mul_const (L.map l).prod
    simp only [Function.comp_def] at this
    rw [this.fderiv]
    simp only [List.length_cons, Nat.descFactorial_succ, List.map_cons, List.prod_cons,
      _root_.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.sub_sub]
    ring

lemma sY_mon_four' {x : sY_Site d} (hx : x ∈ Y) (f : Fin 4 → sY_Site d → ℝ) :
    iteratedFDeriv ℝ 4 (fun φ : Y → ℝ => sY_mon four (sY_ext Y φ) x) 0 (fun i => sY_res Y (f i)) =
      24 * ∏ i, f i x := by
  rw [sY_dl_ofFn (sY_mon_contDiff four x)]
  have := sY_dl_pow ((sY_lin_ext (Y := Y) x).mk' _).toContinuousLinearMap 4
    (List.ofFn fun i => sY_res Y (f i)) 0
  refine this.trans ?_
  rw [List.map_ofFn, List.prod_ofFn, List.length_ofFn]
  have e : ∀ i, ((sY_lin_ext (Y := Y) x).mk' _).toContinuousLinearMap (sY_res Y (f i)) = f i x :=
    fun i => sY_ext_res (f i) hx
  simp only [Function.comp, e]
  norm_num [Nat.descFactorial]

/-- One monomial at one site: `(1/n!)‖D^n S_x(0)‖_h ≤ h^p R^{-q}`, for `n = p`; all other orders
vanish. -/
lemma sY_mon_bd {p : ℕ} {h R : ℝ} (hp : 2 ≤ p) (hR : 0 < R) (S : sY_Idx d) {x : sY_Site d}
    (hx : sY_Near Y x) (n : ℕ) :
    sY_Bd p h R n (fun φ : Y → ℝ => sY_mon S (sY_ext Y φ) x)
      (if n = sY_deg S then h ^ sY_deg S / R ^ sY_dif S else 0) := by
  intro f A hf
  split_ifs with hn
  · by_cases h2 : sY_deg S = 2
    · rw [h2] at hn ⊢; subst hn
      have e : (fun i => sY_res Y (f i)) = ![sY_res Y (f 0), sY_res Y (f 1)] := by
        ext i; fin_cases i <;> rfl
      rw [e, sY_mon_two, sY_pol_res hx, Fin.prod_univ_two]
      have := sY_pol_le hp hR (hf 0) (hf 1) S h2 x
      norm_num; linarith
    · cases S <;> simp only [sY_deg, not_true_eq_false] at h2 hn <;> subst hn
      · simp [iteratedFDeriv_zero_apply, sY_mon, sY_deg, sY_dif]
      · rw [sY_mon_four' (sY_near_mem hx).1, abs_mul, Finset.abs_prod]
        have : ∏ i, |f i x| ≤ ∏ i, (h * A i) := by
          gcongr with i _; exact sY_nm_zero (hf i) x
        rw [Finset.prod_mul_distrib] at this
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
        norm_num [Nat.factorial, sY_deg, sY_dif]; linarith
  · rw [sY_mon_diff_zero S x hn]; simp

lemma sY_nm_nonneg {p : ℕ} {h R A : ℝ} (hh : 0 < h) {f : sY_Site d → ℝ} (hf : sY_Nm p h R f A) :
    0 ≤ A := by
  have := (abs_nonneg _).trans (sY_nm_zero hf 0)
  exact nonneg_of_mul_nonneg_right this hh

/-- **Proposition 1, second bound in (1)**: `‖∑_{x ∈ X} S_x‖_{h,T(0)} ≤ |X| h^p R^{-q}` (here for
all combinations of the monomials, order by order, with constant 1). -/
theorem sY_G_bound {p : ℕ} {h R : ℝ} (hp : 2 ≤ p) (hh : 0 < h) (hR : 0 < R)
    {X : Finset (sY_Site d)} (hX : ∀ x ∈ X, sY_Near Y x) (c : sY_Idx d → ℝ) (n : ℕ) :
    sY_Bd p h R n (sY_G Y X c)
      (∑ S, if n = sY_deg S then |c S| * X.card * h ^ sY_deg S / R ^ sY_dif S else 0) := by
  intro f A hf
  have hA : 0 ≤ ∏ i, A i := Finset.prod_nonneg fun i _ => sY_nm_nonneg hh (hf i)
  rw [sY_G_diff]
  calc _ ≤ (n.factorial : ℝ)⁻¹ * ∑ x ∈ X, ∑ S, |c S| * |iteratedFDeriv ℝ n
        (fun φ : Y → ℝ => sY_mon S (sY_ext Y φ) x) 0 fun i => sY_res Y (f i)| := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun S _ => abs_mul _ _)
    _ = ∑ x ∈ X, ∑ S, |c S| * ((n.factorial : ℝ)⁻¹ * |iteratedFDeriv ℝ n
        (fun φ : Y → ℝ => sY_mon S (sY_ext Y φ) x) 0 fun i => sY_res Y (f i)|) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun S _ => by ring
    _ ≤ ∑ x ∈ X, ∑ S, |c S| * ((if n = sY_deg S then h ^ sY_deg S / R ^ sY_dif S else 0) * ∏ i, A i) := by
        refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun S _ => ?_
        exact mul_le_mul_of_nonneg_left (sY_mon_bd hp hR S (hX x hx) n f A hf) (abs_nonneg _)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        split_ifs <;> ring

/-- `‖F‖_{h,T(0)} ≤ a`: the orders are bounded by a series with sum at most `a`. -/
def sY_T (p : ℕ) (h R : ℝ) (F : (Y → ℝ) → ℝ) (a : ℝ) : Prop :=
  ∃ N : ℕ → ℝ, (∀ n, 0 ≤ N n) ∧ (∀ n, sY_Bd p h R n F (N n)) ∧ Summable N ∧ ∑' n, N n ≤ a

/-- **Proposition 1**: `‖(Loc_X F)(X)‖_{h,T(0)} ≤ C ‖F‖_{h,T(0)}`, with `C` depending on the
dimension, the number `p ≥ 2` of differences and `C₀` only. -/
theorem sY_loc_norm (d p : ℕ) (hp : 2 ≤ p) (C0 : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (h R : ℝ), 0 < h → 0 < R →
    ∀ (Y X : Finset (sY_Site d)), (∀ x ∈ X, sY_Near Y x) → X.Nonempty →
    (∀ y ∈ Y, ∀ i, |(y i : ℝ) - sY_bar X i| ≤ C0 * R) →
    ∀ F : (Y → ℝ) → ℝ, ContDiff ℝ 4 F → ∀ a, sY_T p h R F a →
      sY_T p h R (sY_G Y X (sY_loc X F)) (C * a) := by
  obtain ⟨C, hC, hb⟩ := sY_loc_bound d p C0
  let K : ℝ := Fintype.card (sY_Idx d)
  have hK : 1 ≤ K := by
    have : 0 < Fintype.card (sY_Idx d) := Fintype.card_pos_iff.2 ⟨one⟩
    change (1 : ℝ) ≤ (Fintype.card (sY_Idx d) : ℝ)
    exact_mod_cast this
  refine ⟨K * C, by nlinarith, ?_⟩
  rintro h R hh hR Y X hX h0 hY F hF a ⟨N, hN, hB, hs, ha⟩
  refine ⟨fun n => K * C * N n, fun n => by have := hN n; positivity, fun n => ?_, hs.mul_left _, ?_⟩
  · intro f A hf
    have hA : 0 ≤ ∏ i, A i := Finset.prod_nonneg fun i _ => sY_nm_nonneg hh (hf i)
    refine (sY_G_bound hp hh hR hX _ n f A hf).trans (mul_le_mul_of_nonneg_right ?_ hA)
    have : ∀ S ∈ (Finset.univ : Finset (sY_Idx d)), (if n = sY_deg S then
        |sY_loc X F S| * X.card * h ^ sY_deg S / R ^ sY_dif S else 0) ≤ C * N n := fun S _ => by
      split_ifs with hn
      · subst hn; exact hb h R hh hR Y X hX h0 hY F hF S _ (hN _) (hB _)
      · have := hN n; positivity
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ]; ring
  · rw [tsum_mul_left]; gcongr

/-- **Bound (2)**: the coefficients of an element of `V` at a site are bounded by its norm. -/
theorem sY_coeff_bound (d p : ℕ) (C0 : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (h R : ℝ), 0 < h → 0 < R →
    ∀ (Y : Finset (sY_Site d)) (x : sY_Site d), sY_Near Y x →
    (∀ y ∈ Y, ∀ i, |(y i : ℝ) - x i| ≤ C0 * R) →
    ∀ (c : sY_Idx d → ℝ) (a : ℝ), sY_T p h R (sY_G Y {x} c) a →
      ∀ S, |c S| * h ^ sY_deg S / R ^ sY_dif S ≤ C * a := by
  obtain ⟨C, hC, hb⟩ := sY_loc_bound d p C0
  refine ⟨C, hC, ?_⟩
  rintro h R hh hR Y x hx hY c a ⟨N, hN, hB, hs, ha⟩ S
  have hX : ∀ y ∈ ({x} : Finset (sY_Site d)), sY_Near Y y := fun y hy => by
    rw [Finset.mem_singleton.1 hy]; exact hx
  have := hb h R hh hR Y {x} hX (by simp) (by simpa [sY_bar] using hY) _
    (sY_G_contDiff {x} c) S _ (hN _) (hB _)
  rw [sY_loc_proj hX (by simp)] at this
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at this
  refine this.trans ?_
  gcongr
  exact (hs.le_tsum _ fun n _ => hN n).trans ha

end Rg
