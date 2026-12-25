module

public import DSTriviality.ModeG
public import DSTriviality.WalkPerturb
public import DSTriviality.WeakGauss
public import DSTriviality.QuarticTilt

/-!
# More mass for the modes orthogonal to the lowest one

`tv`: two finite `φ⁴` models with different couplings are close if the energy difference has nearly the same expectation in both.
`Kb J m u a β`: the model with the mass term `a`, and the coupling `β/V` of the lowest mode to itself.  If `a + β` is fixed, only the mass of the modes orthogonal to `u` changes with `β`.
`near`: the law changes little.
-/

@[expose] public section

open MeasureTheory Real

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma log_ineq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 2 * (q - p) ^ 2 ≤ (p + q) * ((q - p) * (log q - log p)) := by
  have key : ∀ x : ℝ, 0 < x → 2 * (x - 1) ^ 2 ≤ (x + 1) * ((x - 1) * log x) := fun x x0 => by
    have h : ∀ y : ℝ, 1 ≤ y → 2 * (y - 1) ≤ (y + 1) * log y := fun y hy => by
      have dd : ∀ y : ℝ, 0 < y → HasDerivAt (fun y : ℝ => (y + 1) * log y - 2 * (y - 1)) (1 * log y + (y + 1) * y⁻¹ - 2 * 1) y := fun y y0 =>
        (((hasDerivAt_id y).add_const 1).mul (hasDerivAt_log y0.ne')).sub (((hasDerivAt_id y).sub_const 1).const_mul 2)
      have mono : MonotoneOn (fun y : ℝ => (y + 1) * log y - 2 * (y - 1)) (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
        · exact (dd y (zero_lt_one.trans_le hy)).continuousAt.continuousWithinAt
        · rw [interior_Ici] at hy
          exact (dd y (zero_lt_one.trans hy)).differentiableAt.differentiableWithinAt
        · rw [interior_Ici] at hy
          have y0 : 0 < y := zero_lt_one.trans hy
          rw [(dd y y0).deriv]
          have := one_sub_inv_le_log_of_pos y0
          have : (y + 1) * y⁻¹ = 1 + y⁻¹ := by field_simp
          linarith
      have := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
      simp only [log_one] at this
      linarith
    rcases le_total 1 x with h1 | h1
    · nlinarith [h x h1]
    · have k := h x⁻¹ ((one_le_inv₀ x0).2 h1)
      rw [log_inv] at k
      have k2 : 2 * (1 - x) ≤ (1 + x) * -log x := by
        have := mul_le_mul_of_nonneg_left k x0.le
        have e1 : x * (2 * (x⁻¹ - 1)) = 2 * (1 - x) := by field_simp
        have e2 : x * ((x⁻¹ + 1) * -log x) = (1 + x) * -log x := by field_simp
        rwa [e1, e2] at this
      nlinarith
  have h := key (q / p) (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg p)
  have e1 : p ^ 2 * (2 * (q / p - 1) ^ 2) = 2 * (q - p) ^ 2 := by field_simp
  have e2 : p ^ 2 * ((q / p + 1) * ((q / p - 1) * (log q - log p))) = (p + q) * ((q - p) * (log q - log p)) := by field_simp; ring
  rwa [e1, e2] at h2

lemma dens_ineq {p q t f : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) : |f * (q - p)| ≤ t / 2 * (f ^ 2 * (p + q)) + 1 / (4 * t) * ((q - p) * (log q - log p)) := by
  have h := log_ineq hp hq
  have s : 0 < p + q := add_pos hp hq
  have h1 : (q - p) ^ 2 / (2 * t * (p + q)) ≤ 1 / (4 * t) * ((q - p) * (log q - log p)) := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 / (4 * t) * ((q - p) * (log q - log p)) * (2 * t * (p + q)) = (p + q) * ((q - p) * (log q - log p)) / 2 := by field_simp; ring
    rw [this]; linarith
  refine le_trans ?_ (add_le_add le_rfl h1)
  have e : t / 2 * (f ^ 2 * (p + q)) + (q - p) ^ 2 / (2 * t * (p + q)) - |f * (q - p)| = (t * (p + q) * |f| - |q - p|) ^ 2 / (2 * t * (p + q)) := by
    rw [abs_mul, ← sq_abs f, ← sq_abs (q - p)]; field_simp; ring
  have : 0 ≤ (t * (p + q) * |f| - |q - p|) ^ 2 / (2 * t * (p + q)) := by positivity
  linarith

variable {lam b : ι → ℝ}

/-- **Two models with nearby energies.** -/
theorem tv (hl : ∀ i, 0 < lam i) (K v : Matrix ι ι ℝ) (s : ℝ) {f : (ι → ℝ) → ℝ} (hf : Tame f) {t : ℝ} (ht : 0 < t) :
    |avg lam b (K + s • v) f - avg lam b K f| ≤ t / 2 * (avg lam b K (fun φ => f φ ^ 2) + avg lam b (K + s • v) fun φ => f φ ^ 2) + s / (4 * t) * (avg lam b (K + s • v) (pair v) - avg lam b K (pair v)) := by
  set Z0 := ∫ φ, weight lam b K φ with hZ0
  set Z1 := ∫ φ, weight lam b (K + s • v) φ with hZ1
  have wp : ∀ K φ, 0 < weight lam b K φ := fun _ _ => exp_pos _
  have z0 : 0 < Z0 := part_pos hl K
  have z1 : 0 < Z1 := part_pos hl _
  have i0 : ∀ {p : (ι → ℝ) → ℝ}, Tame p → Integrable fun φ => p φ * (weight lam b K φ / Z0) := fun hp => by
    simpa only [mul_div_assoc] using (tame_int (b := b) hl K hp).div_const Z0
  have i1 : ∀ {p : (ι → ℝ) → ℝ}, Tame p → Integrable fun φ => p φ * (weight lam b (K + s • v) φ / Z1) := fun hp => by
    simpa only [mul_div_assoc] using (tame_int (b := b) hl (K + s • v) hp).div_const Z1
  have a0 : ∀ p : (ι → ℝ) → ℝ, avg lam b K p = ∫ φ, p φ * (weight lam b K φ / Z0) := fun p => by
    simp only [← mul_div_assoc]; rw [integral_div]; rfl
  have a1 : ∀ p : (ι → ℝ) → ℝ, avg lam b (K + s • v) p = ∫ φ, p φ * (weight lam b (K + s • v) φ / Z1) := fun p => by
    simp only [← mul_div_assoc]; rw [integral_div]; rfl
  have T2 : Tame fun φ => f φ ^ 2 := by simpa only [sq] using hf.mul hf
  have Tc := Tame.const (ι := ι) 1
  have Tv := Tame.pair v
  have lg : ∀ φ, log (weight lam b (K + s • v) φ / Z1) - log (weight lam b K φ / Z0) = s * pair v φ + (log Z0 - log Z1) := fun φ => by
    rw [log_div (wp _ _).ne' z1.ne', log_div (wp _ _).ne' z0.ne']
    unfold weight; rw [log_exp, log_exp, pair_add_smul]; ring
  have n0 : ∫ φ, 1 * (weight lam b K φ / Z0) = 1 := by simp only [one_mul]; rw [integral_div, div_self z0.ne']
  have n1 : ∫ φ, 1 * (weight lam b (K + s • v) φ / Z1) = 1 := by simp only [one_mul]; rw [integral_div, div_self z1.ne']
  have pt : ∀ φ, |f φ * (weight lam b (K + s • v) φ / Z1 - weight lam b K φ / Z0)| ≤ t / 2 * (f φ ^ 2 * (weight lam b K φ / Z0) + f φ ^ 2 * (weight lam b (K + s • v) φ / Z1))
      + 1 / (4 * t) * (s * (pair v φ * (weight lam b (K + s • v) φ / Z1) - pair v φ * (weight lam b K φ / Z0)) + (log Z0 - log Z1) * (1 * (weight lam b (K + s • v) φ / Z1) - 1 * (weight lam b K φ / Z0))) := fun φ => by
    refine (dens_ineq (div_pos (wp K φ) z0) (div_pos (wp (K + s • v) φ) z1) ht).trans (le_of_eq ?_)
    rw [lg]; ring
  have R := (((i0 T2).add (i1 T2)).const_mul (t / 2)).add (((((i1 Tv).sub (i0 Tv)).const_mul s).add (((i1 Tc).sub (i0 Tc)).const_mul (log Z0 - log Z1))).const_mul (1 / (4 * t)))
  have e : avg lam b (K + s • v) f - avg lam b K f = ∫ φ, f φ * (weight lam b (K + s • v) φ / Z1 - weight lam b K φ / Z0) := by
    rw [a0, a1, ← integral_sub (i1 hf) (i0 hf)]; exact integral_congr_ae (ae_of_all _ fun φ => by ring)
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le R (ae_of_all _ pt)).trans (le_of_eq ?_)
  have e2 := integral_add (((i0 T2).add (i1 T2)).const_mul (t / 2)) (((((i1 Tv).sub (i0 Tv)).const_mul s).add (((i1 Tc).sub (i0 Tc)).const_mul (log Z0 - log Z1))).const_mul (1 / (4 * t)))
  refine e2.trans ?_
  have e3 : ∫ φ, t / 2 * (f φ ^ 2 * (weight lam b K φ / Z0) + f φ ^ 2 * (weight lam b (K + s • v) φ / Z1)) = t / 2 * (avg lam b K (fun φ => f φ ^ 2) + avg lam b (K + s • v) fun φ => f φ ^ 2) := by
    rw [integral_const_mul, integral_add (i0 T2) (i1 T2), a0, a1]
  have e4 : ∫ φ, 1 / (4 * t) * (s * (pair v φ * (weight lam b (K + s • v) φ / Z1) - pair v φ * (weight lam b K φ / Z0)) + (log Z0 - log Z1) * (1 * (weight lam b (K + s • v) φ / Z1) - 1 * (weight lam b K φ / Z0)))
      = 1 / (4 * t) * (s * (avg lam b (K + s • v) (pair v) - avg lam b K (pair v))) := by
    rw [integral_const_mul]
    have := integral_add (((i1 Tv).sub (i0 Tv)).const_mul s) (((i1 Tc).sub (i0 Tc)).const_mul (log Z0 - log Z1))
    refine congrArg _ (this.trans ?_)
    have h1 := integral_sub (i1 Tv) (i0 Tv)
    have h2 := integral_sub (i1 Tc) (i0 Tc)
    rw [n0, n1, sub_self] at h2
    rw [a0, a1, ← h1]
    refine (congrArg₂ (· + ·) (integral_const_mul _ _) ((integral_const_mul _ _).trans (congrArg _ h2))).trans ?_
    rw [mul_zero, add_zero]; rfl
  refine (congrArg₂ (· + ·) e3 e4).trans ?_
  ring

end DSTriviality.PhiFour

namespace DSTriviality.Light1

open PhiFour Finset
open Weak4 (ls ls_tame npow_tame newman0)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `β/V` times the projection to the lowest mode, and the mass term `a`. -/
noncomputable def vb (m u : ι → ℝ) (a β : ℝ) : Matrix ι ι ℝ := Matrix.of fun x y => (if x = y then a * m x else 0) + β / (∑ x, m x) * ((m x * u x) * (m y * u y))

/-- The two-point function. -/
noncomputable def GG (lam : ℝ) (m b : ι → ℝ) (J : Matrix ι ι ℝ) (u : ι → ℝ) (a β : ℝ) : ι → ι → ℝ := S2 (fun x => lam * m x) b (J + vb m u a β)

/-- A finite `φ⁴` model with couplings `J`, and its lowest mode. -/
structure Bs (lam : ℝ) (m b : ι → ℝ) (J : Matrix ι ι ℝ) (ρ : ι → ℝ) (A : Finset ι) (e B κ c V1 V2 : ℝ) (u : ι → ℝ) (θ X : ℝ) : Prop where
  l0 : 0 < lam
  l1 : lam ≤ 1
  J0 : EntryNonneg J
  Js : J.IsSymm
  L : Low m (S2 (fun x => lam * m x) b J) ρ A e B κ c V1 V2
  M : Mode m (S2 (fun x => lam * m x) b J) A e B κ c V1 V2 u θ
  e1 : e ≤ 1 / 2
  X0 : 0 ≤ X
  dg : ∀ w, Propagator.cmp m (S2 (fun x => lam * m x) b J) (S2 (fun x => lam * m x) b J) w w ≤ X

lemma vsum (m u : ι → ℝ) (a β : ℝ) (F H : ι → ℝ) : ∑ z, ∑ z', F z * vb m u a β z z' * H z' = a * ∑ z, m z * (F z * H z) + β / (∑ x, m x) * (∑ z, m z * (u z * F z)) * ∑ z, m z * (u z * H z) := by
  have : ∀ z, ∑ z', F z * vb m u a β z z' * H z' = a * (m z * (F z * H z)) + β / (∑ x, m x) * (m z * (u z * F z)) * ∑ z, m z * (u z * H z) := fun z => by
    have e : ∀ z', F z * vb m u a β z z' * H z' = (if z = z' then a * m z * F z * H z' else 0) + β / (∑ x, m x) * (m z * (u z * F z)) * (m z' * (u z' * H z')) := fun z' => by
      unfold vb; rw [Matrix.of_apply]; split_ifs <;> ring
    simp only [e, sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum]; ring
  simp only [this, sum_add_distrib, ← mul_sum, ← sum_mul]

variable {lam : ℝ} {m b : ι → ℝ} {J : Matrix ι ι ℝ} {ρ : ι → ℝ} {A : Finset ι} {e B κ c V1 V2 : ℝ} {u : ι → ℝ} {θ X : ℝ}

namespace Bs
variable (H : Bs lam m b J ρ A e B κ c V1 V2 u θ X)
include H

lemma hl (i : ι) : 0 < lam * m i := mul_pos H.l0 (H.L.m0 i)

lemma vb_nn {a β : ℝ} (a0 : 0 ≤ a) (β0 : 0 ≤ β) : EntryNonneg (vb m u a β) := fun x y => by
  have h1 := H.L.m0 x; have h2 := H.L.m0 y; have h3 := H.M.u0 x; have h4 := H.M.u0 y; have h5 := H.L.V0
  unfold vb; rw [Matrix.of_apply]
  refine add_nonneg ?_ (by positivity)
  split_ifs
  · positivity
  · exact le_rfl

omit H in
lemma vb_s (a β : ℝ) : (vb m u a β).IsSymm := by
  refine Matrix.IsSymm.ext fun x y => ?_
  unfold vb; rw [Matrix.of_apply, Matrix.of_apply]
  congr 1
  · by_cases h : x = y
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · ring

/-- **The model satisfies the assumptions of `ModeG.lean`.** -/
lemma sys {a β : ℝ} (a0 : 0 ≤ a) (a3 : a ≤ 3) (β0 : 0 ≤ β) (β1 : β ≤ 1) : Sys m (S2 (fun x => lam * m x) b J) (GG lam m b J u a β) ρ A e B κ c V1 V2 u θ lam a β X := by
  have hv := H.vb_nn a0 β0
  have hs := vb_s (m := m) (u := u) a β
  set G0 := S2 (fun x => lam * m x) b J with hG0
  have ug0 : ∀ x, ∑ z, m z * (u z * G0 x z) = θ * u x := fun x => by rw [← H.M.eig x]; exact sum_congr rfl fun _ _ => by ring
  have vt' : ∀ x y, ∑ z, ∑ z', G0 x z * vb m u a β z z' * GG lam m b J u a β z' y = vt m u G0 (GG lam m b J u a β) θ a β x y := fun x y => by
    rw [vsum, ug0]; unfold vt ug Propagator.cmp; ring
  refine ⟨H.L, H.M, ⟨H.l0.le, a0, a3, β0, β1, fun x y => S2_nonneg H.hl (nnK H.hl H.J0 H.Js hv hs) x y, fun x y => S2_symm _ _ _ _ _, fun x y => ?_, fun x y => ?_⟩, H.e1, H.X0, H.dg⟩
  · have h := walk_SL H.hl H.J0 H.Js hv hs b x y
    exact h.trans (le_of_eq (congrArg _ (vt' x y)))
  · have h := walk_D H.hl H.J0 H.Js hv hs b x y
    have k : ∀ w, hw (fun x => lam * m x) b J (vb m u a β) w = vt m u G0 (GG lam m b J u a β) θ a β w w := fun w => vt' w w
    have k2 : ∀ w, ∑ z, ∑ z', S2 (fun x => lam * m x) b J w z * vb m u a β z z' * S2 (fun x => lam * m x) b (J + vb m u a β) z' y = vt m u G0 (GG lam m b J u a β) θ a β w y := fun w => vt' w y
    simp only [k, k2] at h
    refine h.trans (le_of_eq ?_)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by unfold GG; ring

omit H in
lemma _root_.DSTriviality.Light1.avg_pair {l : ι → ℝ} (hl : ∀ i, 0 < l i) (K v : Matrix ι ι ℝ) : avg l b K (pair v) = 1 / 2 * ∑ x, ∑ y, v x y * S2 l b K x y := by
  have := avg_mul_pair (b := b) hl K v (Tame.const 1)
  simp only [one_mul] at this; exact this

/-- The weights of the lowest mode. -/
def _root_.DSTriviality.Light1.mu (m u : ι → ℝ) (x : ι) : ℝ := m x * u x

/-- `⟨(Σ m u φ)²⟩`. -/
lemma avg_lo (K : Matrix ι ι ℝ) : avg (fun x => lam * m x) b K (fun φ => ls (mu m u) φ ^ 2) = uu m u (S2 (fun x => lam * m x) b K) := by
  have e : ∀ φ : ι → ℝ, ls (mu m u) φ ^ 2 = 2 * pair (Matrix.of fun x y => mu m u y * mu m u x) φ := fun φ => by
    unfold ls pair; rw [sq, sum_mul_sum, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [Matrix.of_apply]; ring
  simp only [e]
  rw [avg_const_mul, avg_pair H.hl, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul, sum_comm]
  unfold uu ug
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun x _ => by rw [Matrix.of_apply]; unfold mu; ring

lemma mu0 (x : ι) : 0 ≤ mu m u x := mul_nonneg (H.L.m0 x).le (H.M.u0 x)

lemma four {a β : ℝ} (a0 : 0 ≤ a) (β0 : 0 ≤ β) : avg (fun x => lam * m x) b (J + vb m u a β) (fun φ => ls (mu m u) φ ^ 4) ≤ 3 * uu m u (GG lam m b J u a β) ^ 2 := by
  have nn : EntryNonneg (J + vb m u a β) := fun x y => add_nonneg (H.J0 x y) (H.vb_nn a0 β0 x y)
  have h := newman0 (b := b) H.hl nn (H.Js.add (vb_s a β)) H.mu0
  rw [H.avg_lo] at h
  unfold GG; linarith [h.1, h.2]

/-- The change of the couplings when mass is moved. -/
noncomputable def _root_.DSTriviality.Light1.dv (m u : ι → ℝ) : Matrix ι ι ℝ := Matrix.of fun x y => (if x = y then -m x else 0) + 1 / (∑ x, m x) * ((m x * u x) * (m y * u y))

omit H in
lemma vb_line (t β : ℝ) : J + vb m u (t - β) β = J + vb m u t 0 + β • dv m u := by
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  unfold vb dv; rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
  split_ifs <;> ring

lemma pair_dv (K : Matrix ι ι ℝ) : avg (fun x => lam * m x) b K (pair (dv m u)) = -(1 / 2) * ∑ x, m x * gam m u (S2 (fun x => lam * m x) b K) x x := by
  rw [avg_pair H.hl]
  have e : ∑ x, ∑ y, dv m u x y * S2 (fun x => lam * m x) b K x y = -∑ x, m x * gam m u (S2 (fun x => lam * m x) b K) x x := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    have e1 : ∀ y, dv m u x y * S2 (fun x => lam * m x) b K x y = (if x = y then -m x * S2 (fun x => lam * m x) b K x y else 0) + 1 / (∑ x, m x) * (m x * u x) * (m y * (u y * S2 (fun x => lam * m x) b K x y)) := fun y => by
      unfold dv; rw [Matrix.of_apply]; split_ifs <;> ring
    simp only [e1, sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum]
    have e2 : ∑ y, m y * (u y * S2 (fun x => lam * m x) b K x y) = ug m u (S2 (fun x => lam * m x) b K) x := sum_congr rfl fun y _ => by rw [S2_symm]
    rw [e2]; unfold gam; ring
  rw [e]; ring

/-- The normalised second moment of the lowest mode. -/
noncomputable def _root_.DSTriviality.Light1.sg (lam : ℝ) (m b : ι → ℝ) (J : Matrix ι ι ℝ) (u : ι → ℝ) (t β : ℝ) : ℝ := √lam * uu m u (GG lam m b J u (t - β) β)

lemma sg_cont (t : ℝ) : Continuous (sg lam m b J u t) := by
  have e : sg lam m b J u t = fun β => √lam * avg (fun x => lam * m x) b (J + vb m u t 0 + β • dv m u) fun φ => ls (mu m u) φ ^ 2 := by
    ext β; unfold sg GG; rw [vb_line, H.avg_lo]
  rw [e]
  exact continuous_const.mul (continuous_iff_continuousAt.2 fun β => (avg_deriv H.hl _ _ (npow_tame (ls_tame _) 2) β).continuousAt)

/-- The size of the errors when the second moment is at most `M`; `r = √λ X`. -/
noncomputable def _root_.DSTriviality.Light1.Ek (B κ c V1 V2 r M : ℝ) : ℝ := kX B κ V1 V2 * (1 + (r + (1 + kT B c V1 V2 * (1 + M))) ^ 2)

lemma kT0 : 0 ≤ kT B c V1 V2 := by have := H.L.c0; have := H.L.v0; have := H.L.B0; have := H.L.V20; unfold kT; positivity

lemma kX0 : 0 ≤ kX B κ V1 V2 := by
  have S := H.sys (a := 0) (β := 0) le_rfl (by norm_num) le_rfl zero_le_one
  have := H.L.c0; have := H.L.v0; have := H.L.B0; have := H.L.V20; have := H.L.k0; have := H.L.Cu0; have := S.kd0
  unfold kX kr CI; positivity

/-- `λ (X + 1 + T)² ≤ …`. -/
lemma lamT {a β : ℝ} (a0 : 0 ≤ a) (a3 : a ≤ 3) (β0 : 0 ≤ β) (β1 : β ≤ 1) (h1 : 4 * e * V2 * (1 + kk B V1 V2) ≤ 1) {M : ℝ} (hM : √lam * uu m u (GG lam m b J u a β) ≤ M) :
    √lam * (1 + tt m (GG lam m b J u a β)) ≤ 1 + kT B c V1 V2 * (1 + M) ∧ lam * (X + (1 + tt m (GG lam m b J u a β))) ^ 2 ≤ (√lam * X + (1 + kT B c V1 V2 * (1 + M))) ^ 2 := by
  have S := H.sys a0 a3 β0 β1
  have T := S.tot_le h1
  have T0 := S.T0
  have r0 := sqrt_nonneg lam
  have r1 : √lam ≤ 1 := sqrt_le_one.2 H.l1
  have r2 : √lam ^ 2 = lam := sq_sqrt H.l0.le
  have k := H.kT0
  have X0 := H.X0
  have e : ∀ y : ℝ, lam * y ^ 2 = (√lam * y) ^ 2 := fun y => by rw [mul_pow, r2]
  have p1 := S.P1
  have h2 := mul_le_mul_of_nonneg_left T r0
  have h3 := mul_le_mul_of_nonneg_left (add_le_add r1 hM) k
  have h4 : √lam * (1 + tt m (GG lam m b J u a β)) ≤ 1 + kT B c V1 V2 * (1 + M) := by linarith
  refine ⟨h4, ?_⟩
  rw [e]
  refine pow_le_pow_left₀ (mul_nonneg r0 (by linarith)) ?_ 2
  linarith

/-- **The gain of energy.** -/
lemma gain {t β M : ℝ} (β0 : 0 ≤ β) (β1 : β ≤ 1) (tb : β ≤ t) (t3 : t ≤ 3) (h1 : 4 * e * V2 * (1 + kk B V1 V2) ≤ 1) (s0 : Sm B κ V1 V2 e t) (s1 : Sm B κ V1 V2 e (t - β))
    (m0 : sg lam m b J u t 0 ≤ M) (m1 : sg lam m b J u t β ≤ M) :
    β * (avg (fun x => lam * m x) b (J + vb m u t 0 + β • dv m u) (pair (dv m u)) - avg (fun x => lam * m x) b (J + vb m u t 0) (pair (dv m u))) ≤ β ^ 2 * (V2 * X) + β * Ek B κ c V1 V2 (√lam * X) M := by
  have t0 : 0 ≤ t := β0.trans tb
  unfold sg at m0 m1
  rw [sub_zero] at m0
  have S0 := H.sys t0 t3 le_rfl zero_le_one
  have S1 := H.sys (sub_nonneg.2 tb) (by linarith) β0 β1
  have e0 := S0.trace s0
  have e1 := S1.trace s1
  have l0 := H.lamT t0 t3 le_rfl zero_le_one h1 m0
  have l1 := H.lamT (sub_nonneg.2 tb) (by linarith) β0 β1 h1 m1
  have k := H.kX0
  have c0 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) l0.2) k
  have c1 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) l1.2) k
  rw [← vb_line, H.pair_dv, H.pair_dv]
  have h0 := (abs_le.1 (e0.trans c0)).2
  have h1 := (abs_le.1 (e1.trans c1)).1
  have q : ∑ x, m x * Propagator.cmp m (S2 (fun x => lam * m x) b J) (S2 (fun x => lam * m x) b J) x x ≤ V2 * X := by
    calc _ ≤ ∑ x, m x * X := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (H.dg x) (H.L.m0 x).le
      _ = (∑ x, m x) * X := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right H.L.vol2 H.X0
  have q2 : β * (∑ x, m x * Propagator.cmp m (S2 (fun x => lam * m x) b J) (S2 (fun x => lam * m x) b J) x x - θ ^ 2) ≤ β * (V2 * X) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg θ]) β0
  have q3 : 0 ≤ β * (V2 * X) := by have := H.L.V20; have := H.X0; positivity
  change _ ≤ Ek B κ c V1 V2 (√lam * X) M at h0
  change -Ek B κ c V1 V2 (√lam * X) M ≤ _ at h1
  unfold GG at h0 h1
  set g0 := ∑ x, m x * gam m u (S2 (fun x => lam * m x) b (J + vb m u t 0)) x x
  set g1 := ∑ x, m x * gam m u (S2 (fun x => lam * m x) b (J + vb m u (t - β) β)) x x
  have : g0 - g1 ≤ β * (V2 * X) + 2 * Ek B κ c V1 V2 (√lam * X) M := by linarith
  nlinarith

/-- What is assumed for the comparison. -/
structure _root_.DSTriviality.Light1.Sc (e B κ V1 V2 t β1 : ℝ) : Prop where
  b0 : 0 ≤ β1
  b1 : β1 ≤ 1
  bt : β1 ≤ t
  t3 : t ≤ 3
  h1 : 4 * e * V2 * (1 + kk B V1 V2) ≤ 1
  sm : ∀ β, 0 ≤ β → β ≤ β1 → Sm B κ V1 V2 e (t - β)

/-- The bound for the gain. -/
noncomputable def _root_.DSTriviality.Light1.Dl (lam B κ c V1 V2 X M β : ℝ) : ℝ := β ^ 2 * (V2 * X) + β * Ek B κ c V1 V2 (√lam * X) M

/-- **The second moment of the lowest mode changes little.** -/
theorem keep {t β1 M : ℝ} (C : Sc e B κ V1 V2 t β1) (hM : sg lam m b J u t 0 + 1 ≤ M) (sm : Dl lam B κ c V1 V2 X M β1 ≤ 1 / (6 * M ^ 2)) :
    ∀ β, 0 ≤ β → β ≤ β1 → sg lam m b J u t β ≤ M := by
  have s0 : 0 ≤ sg lam m b J u t 0 := by
    unfold sg; exact mul_nonneg (sqrt_nonneg _) (by unfold GG; rw [← H.avg_lo]; exact avg_nonneg' H.hl _ fun _ => sq_nonneg _)
  have M1 : 1 ≤ M := by linarith
  have Ek0 : 0 ≤ Ek B κ c V1 V2 (√lam * X) M := by have := H.kX0; unfold Ek; positivity
  have D : ∀ β, 0 ≤ β → β ≤ β1 → sg lam m b J u t β ≤ M → sg lam m b J u t β ≤ M - 1 / 4 := fun β β0 hβ hs => by
    have g := H.gain β0 (hβ.trans C.b1) (hβ.trans C.bt) C.t3 C.h1 (by simpa using C.sm 0 le_rfl C.b0) (C.sm β β0 hβ) (by linarith) hs
    have g2 : β ^ 2 * (V2 * X) + β * Ek B κ c V1 V2 (√lam * X) M ≤ 1 / (6 * M ^ 2) := by
      refine le_trans ?_ sm
      have := H.L.V20; have := H.X0; unfold Dl; gcongr
    have tp : (0 : ℝ) < 1 / (12 * M ^ 2) := by positivity
    have T : Tame fun φ : ι → ℝ => √lam * ls (mu m u) φ ^ 2 := (Tame.const _).mul (npow_tame (ls_tame _) 2)
    have h := tv (b := b) H.hl (J + vb m u t 0) (dv m u) β T tp
    have e2 : ∀ K, avg (fun x => lam * m x) b K (fun φ => √lam * ls (mu m u) φ ^ 2) = √lam * uu m u (S2 (fun x => lam * m x) b K) := fun K => by rw [avg_const_mul, H.avg_lo]
    have e4 : ∀ K, avg (fun x => lam * m x) b K (fun φ => (√lam * ls (mu m u) φ ^ 2) ^ 2) = lam * avg (fun x => lam * m x) b K fun φ => ls (mu m u) φ ^ 4 := fun K => by
      rw [← avg_const_mul]; congr 1; ext φ; rw [mul_pow, sq_sqrt H.l0.le]; ring
    rw [e2, e2, e4, e4] at h
    have f0 := H.four (a := t) (β := 0) (β0.trans (hβ.trans C.bt)) le_rfl
    have f1 := H.four (a := t - β) (β := β) (sub_nonneg.2 (hβ.trans C.bt)) β0
    rw [vb_line] at f1
    have w : ∀ x : ℝ, lam * (3 * x ^ 2) = 3 * (√lam * x) ^ 2 := fun x => by rw [mul_pow, sq_sqrt H.l0.le]; ring
    have b0 := mul_le_mul_of_nonneg_left f0 H.l0.le
    have b1 := mul_le_mul_of_nonneg_left f1 H.l0.le
    rw [w] at b0 b1
    have x0 : √lam * uu m u (GG lam m b J u t 0) = sg lam m b J u t 0 := by unfold sg; rw [sub_zero]
    have x1 : √lam * uu m u (GG lam m b J u (t - β) β) = sg lam m b J u t β := rfl
    rw [x0] at b0
    rw [x1] at b1
    have y0 : √lam * uu m u (S2 (fun x => lam * m x) b (J + vb m u t 0)) = sg lam m b J u t 0 := x0
    have y1 : √lam * uu m u (S2 (fun x => lam * m x) b (J + vb m u t 0 + β • dv m u)) = sg lam m b J u t β := by rw [← vb_line]; rfl
    rw [y0, y1] at h
    have s1 : 0 ≤ sg lam m b J u t β := by rw [← y1, ← H.avg_lo]; exact mul_nonneg (sqrt_nonneg _) (avg_nonneg' H.hl _ fun _ => sq_nonneg _)
    have n0 : sg lam m b J u t 0 ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ s0 (by linarith) 2
    have n1 : sg lam m b J u t β ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ s1 hs 2
    have k := (abs_le.1 h).2
    set P0 := lam * avg (fun x => lam * m x) b (J + vb m u t 0) fun φ => ls (mu m u) φ ^ 4
    set P1 := lam * avg (fun x => lam * m x) b (J + vb m u t 0 + β • dv m u) fun φ => ls (mu m u) φ ^ 4
    set Q := avg (fun x => lam * m x) b (J + vb m u t 0 + β • dv m u) (pair (dv m u)) - avg (fun x => lam * m x) b (J + vb m u t 0) (pair (dv m u))
    have k1 : 1 / (12 * M ^ 2) / 2 * (P0 + P1) ≤ 1 / 4 := by
      calc _ ≤ 1 / (12 * M ^ 2) / 2 * (6 * M ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by field_simp; norm_num
    have k2 : β / (4 * (1 / (12 * M ^ 2))) * Q ≤ 1 / 2 := by
      have : β / (4 * (1 / (12 * M ^ 2))) * Q = 3 * M ^ 2 * (β * Q) := by field_simp; ring
      rw [this]
      calc _ ≤ 3 * M ^ 2 * (1 / (6 * M ^ 2)) := mul_le_mul_of_nonneg_left (g.trans g2) (by positivity)
        _ = _ := by field_simp; norm_num
    linarith
  intro β β0 hβ
  by_contra hne
  rw [not_le] at hne
  obtain ⟨β', ⟨h0, h1⟩, h2⟩ := intermediate_value_Icc β0 (H.sg_cont t).continuousOn ⟨(by linarith : sg lam m b J u t 0 ≤ M), hne.le⟩
  have := D β' h0 (h1.trans hβ) h2.le
  linarith

/-- **The law changes little.** -/
theorem near {t β1 M : ℝ} (C : Sc e B κ V1 V2 t β1) (hM : sg lam m b J u t 0 + 1 ≤ M) (sm : Dl lam B κ c V1 V2 X M β1 ≤ 1 / (6 * M ^ 2)) {f : (ι → ℝ) → ℝ} (hf : Tame f) (f1 : ∀ φ, |f φ| ≤ 1) {s : ℝ} (s0 : 0 < s) :
    |avg (fun x => lam * m x) b (J + vb m u (t - β1) β1) f - avg (fun x => lam * m x) b (J + vb m u t 0) f| ≤ s + Dl lam B κ c V1 V2 X M β1 / (4 * s) := by
  have k := H.keep C hM sm
  have g := H.gain C.b0 C.b1 C.bt C.t3 C.h1 (by simpa using C.sm 0 le_rfl C.b0) (C.sm β1 C.b0 le_rfl) (k 0 le_rfl C.b0) (k β1 C.b0 le_rfl)
  have h := tv (b := b) H.hl (J + vb m u t 0) (dv m u) β1 hf s0
  rw [← vb_line] at h g
  have o : ∀ K, avg (fun x => lam * m x) b K (fun φ => f φ ^ 2) ≤ 1 := fun K => by
    have := avg_mono' (b := b) H.hl K (npow_tame hf 2) (Tame.const 1) fun φ => by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (f1 φ)
    rwa [avg_const H.hl] at this
  have o0 := o (J + vb m u t 0)
  have o1 := o (J + vb m u (t - β1) β1)
  refine h.trans (add_le_add ?_ ?_)
  · calc _ ≤ s / 2 * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add o0 o1) (by positivity)
      _ = s := by ring
  · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right g (by positivity)

end Bs
end DSTriviality.Light1
