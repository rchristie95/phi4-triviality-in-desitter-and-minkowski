import DSTriviality.QuarticCov
import DSTriviality.PropagatorPair

/-!
# Step (3) of Theorem 6, second half: `⟨X⟩` does not depend on the bare mass in the limit

The reference is the model at the offset `A₁` where `s = σ`, with `σ` small.  With `θ = (A - A₁)/√λ`:

* `size`: `θ σ ≤ 2/V₁`;
* `osc_pair`: `|⟨X⟩_A - ⟨X⟩_{A₁}| ≤ C σ`;
* `step_three_b`: the oscillation of `⟨X⟩` over all offsets with `s ≥ s₁` tends to zero.

Besides the hypotheses of `steps_one_two` this uses `λ² ∑ m (G₀²(w,w))² → 0`.
-/

open MeasureTheory Filter Topology Real Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Propagator

universe u

section aux
variable {κ : Type*}

/-- The mean of a product is the product of the means, up to variances. -/
lemma prod_close (t : Finset κ) {w f f' : κ → ℝ} {W s s' : ℝ} (w0 : ∀ i, 0 ≤ w i) (hW : ∑ i ∈ t, w i = W)
    (h : ∑ i ∈ t, w i * f i = W * s) (h' : ∑ i ∈ t, w i * f' i = W * s') :
    |∑ i ∈ t, w i * (f i * f' i) - W * (s * s')| ≤ (∑ i ∈ t, w i * (f i - s) ^ 2 + ∑ i ∈ t, w i * (f' i - s') ^ 2) / 2 := by
  have e : ∑ i ∈ t, w i * (f i * f' i) - W * (s * s') = ∑ i ∈ t, w i * ((f i - s) * (f' i - s')) := by
    have : ∑ i ∈ t, w i * ((f i - s) * (f' i - s'))
        = ∑ i ∈ t, w i * (f i * f' i) - s' * ∑ i ∈ t, w i * f i - s * ∑ i ∈ t, w i * f' i + s * s' * ∑ i ∈ t, w i := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [this, h, h', hW]; ring
  rw [e, ← sum_add_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (w0 i)]
  have : |(f i - s) * (f' i - s')| ≤ ((f i - s) ^ 2 + (f' i - s') ^ 2) / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (f i - s + (f' i - s')), sq_nonneg (f i - s - (f' i - s'))]
  have := mul_le_mul_of_nonneg_left this (w0 i)
  linarith

/-- Jensen. -/
lemma jensen (t : Finset κ) {w f : κ → ℝ} (w0 : ∀ i, 0 ≤ w i) : (∑ i ∈ t, w i * f i) ^ 2 ≤ (∑ i ∈ t, w i) * ∑ i ∈ t, w i * f i ^ 2 :=
  by
    have h := sum_mul_sq_le_sq_mul_sq t (fun i => √(w i)) fun i => √(w i) * f i
    have e : ∀ i, √(w i) * √(w i) = w i := fun i => Real.mul_self_sqrt (w0 i)
    have e1 : ∑ i ∈ t, √(w i) * (√(w i) * f i) = ∑ i ∈ t, w i * f i := sum_congr rfl fun i _ => by rw [← mul_assoc, e]
    have e2 : ∑ i ∈ t, √(w i) ^ 2 = ∑ i ∈ t, w i := sum_congr rfl fun i _ => by rw [_root_.sq, e]
    have e3 : ∑ i ∈ t, (√(w i) * f i) ^ 2 = ∑ i ∈ t, w i * f i ^ 2 := sum_congr rfl fun i _ => by rw [mul_pow, _root_.sq (√(w i)), e]
    rwa [e1, e2, e3] at h

end aux

namespace Model

variable {B κ V1 V2 s1 s2 : ℝ} (D : Model.{u} B κ V1 V2 s1 s2)

/-! ### The same model at another offset -/

/-- Couplings at the offset `A'`. -/
noncomputable def KA (A' : ℝ) : Matrix D.ι D.ι ℝ := D.J + Matrix.diagonal fun x => A' * D.m x
/-- `s` at the offset `A'`. -/
noncomputable def sA (A' : ℝ) : ℝ := √D.lam * (tot D.m (S2 (fun x => D.lam * D.m x) D.b (D.KA A')) / D.V ^ 2)
/-- `⟨X⟩` at the offset `A'`. -/
noncomputable def xA (A' : ℝ) : ℝ := avg (fun x => D.lam * D.m x) D.b (D.KA A') D.X

/-- The model at the offset `A'`. -/
noncomputable def re (A' : ℝ) (h0 : 0 ≤ A') (h3 : A' ≤ 3) {t1 t2 : ℝ} (l : t1 ≤ D.sA A') (r : D.sA A' ≤ t2) :
    Model.{u} B κ V1 V2 t1 t2 :=
  { ι := D.ι, fin := D.fin, dec := D.dec, m := D.m, J := D.J, b := D.b, lam := D.lam, A := A', e := D.e, hm := D.hm, hJ := D.hJ
    sJ := D.sJ, hl := D.hl, hl1 := D.hl1, A0 := h0, A3 := h3, ρ := D.ρ, e0 := D.e0, e1 := D.e1, up := D.up, row := D.row
    small := D.small, three := D.three, gap := D.gap, vol1 := D.vol1, vol2 := D.vol2, s1' := l, s2' := r }

lemma sA_self : D.sA D.A = D.s := D.s_eq.symm

lemma KA_add (A1 A2 : ℝ) : D.KA A1 + Matrix.diagonal (fun x => (A2 - A1) * D.m x) = D.KA A2 := by
  unfold KA
  rw [add_assoc, Matrix.diagonal_add]
  congr 2; ext x; ring

lemma diag_nonneg {a : ℝ} (ha : 0 ≤ a) : EntryNonneg (Matrix.diagonal fun x => a * D.m x) := fun i j => by
  rw [Matrix.diagonal_apply]; split_ifs
  · exact mul_nonneg ha (D.hm i).le
  · exact le_rfl

lemma KA_nonneg {a : ℝ} (ha : 0 ≤ a) : EntryNonneg (D.KA a) := fun i j => add_nonneg (D.hJ i j) (D.diag_nonneg ha i j)
lemma KA_symm (a : ℝ) : (D.KA a).IsSymm := D.sJ.add (Matrix.isSymm_diagonal _)

lemma sA_mono {A1 A2 : ℝ} (h0 : 0 ≤ A1) (h : A1 ≤ A2) : D.sA A1 ≤ D.sA A2 := by
  unfold sA
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) (Real.sqrt_nonneg _)
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (D.hm x).le) (D.hm y).le
  rw [← D.KA_add A1 A2]
  exact S2_le_add D.hl' (D.KA_nonneg h0) (D.KA_symm A1) (D.diag_nonneg (sub_nonneg.2 h)) (Matrix.isSymm_diagonal _) D.b x y

lemma KA_smul (a : ℝ) : D.KA a = D.J + a • Matrix.diagonal D.m := by
  unfold KA; congr 1; rw [← Matrix.diagonal_smul]; rfl

lemma sA_cont : Continuous D.sA := by
  have h : ∀ x y, Continuous fun a => S2 (fun x => D.lam * D.m x) D.b (D.KA a) x y := fun x y => by
    simp only [D.KA_smul]
    exact continuous_iff_continuousAt.2 fun a => (S2_deriv D.hl' D.J (Matrix.diagonal D.m) a x y).continuousAt
  unfold sA tot bar
  exact continuous_const.mul ((continuous_finsetSum _ fun y _ => continuous_const.mul
    (continuous_finsetSum _ fun x _ => continuous_const.mul (h x y))).div_const _)

lemma sA_zero (hV1 : 0 < V1) : D.sA 0 ≤ √D.lam / V1 := by
  have V0 : 0 < D.V := hV1.trans_le D.vol1
  have e : D.KA 0 = D.J := by unfold KA; simp
  have t : tot D.m (S2 (fun x => D.lam * D.m x) D.b D.J) ≤ D.V := by
    unfold V
    refine sum_le_sum fun y _ => ?_
    have h : bar D.m (S2 (fun x => D.lam * D.m x) D.b D.J) y ≤ 1 := by
      refine (le_of_eq ?_).trans ((D.up y).trans (by linarith [D.e1]))
      exact sum_congr rfl fun x _ => by rw [S2_symm]
    have := mul_le_mul_of_nonneg_left h (D.hm y).le
    linarith
  unfold sA; rw [e, div_eq_mul_one_div (√D.lam)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  calc _ ≤ D.V / D.V ^ 2 := div_le_div_of_nonneg_right t (by positivity)
    _ = 1 / D.V := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le hV1 D.vol1

/-! ### A pair of offsets -/

section pair
variable {A1 : ℝ} (h0 : 0 ≤ A1) (h1 : A1 ≤ D.A)
include h0 h1

/-- The propagator at `A₁`. -/
local notation "G₁" => S2 (fun x => Model.lam D * Model.m D x) (Model.b D) (Model.KA D A1)

lemma pair_col (F H : D.ι → D.ι → ℝ) (x y : D.ι) :
    ∑ z, ∑ z', F x z * (Matrix.diagonal fun x => (D.A - A1) * D.m x) z z' * H z' y = (D.A - A1) * Propagator.cmp D.m F H x y := by
  rw [Propagator.cmp, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single z (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj]; ring) (by simp), Matrix.diagonal_apply_eq]
  ring

lemma pair_pos (x y : D.ι) : 0 ≤ dfk D.m G₁ D.G (D.A - A1) x y := by
  have h := walk_SL D.hl' (D.KA_nonneg h0) (D.KA_symm A1) (D.diag_nonneg (sub_nonneg.2 h1)) (Matrix.isSymm_diagonal _) D.b x y
  rw [D.KA_add A1 D.A, D.pair_col h0 h1] at h
  unfold dfk
  change D.G x y ≤ _ + (D.A - A1) * Propagator.cmp D.m G₁ D.G x y at h
  linarith

lemma pair_d (x y : D.ι) : dfk D.m G₁ D.G (D.A - A1) x y
    ≤ D.lam * ∑ w, D.m w * (G₁ x w * ((D.A - A1) * Propagator.cmp D.m G₁ D.G w w)
      * (G₁ w y + (D.A - A1) * Propagator.cmp D.m G₁ D.G w y + 2 * D.G w y)) := by
  have h := walk_D D.hl' (D.KA_nonneg h0) (D.KA_symm A1) (D.diag_nonneg (sub_nonneg.2 h1)) (Matrix.isSymm_diagonal _) D.b x y
  simp only [hw] at h
  rw [D.KA_add A1 D.A] at h
  simp only [D.pair_col h0 h1] at h
  unfold dfk
  refine h.trans (le_of_eq ?_)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by unfold G K KA; ring

end pair

/-- `V² s` as a double sum. -/
lemma dsum : ∑ y, D.m y * ∑ x, D.m x * (√D.lam * D.G x y) = √D.lam * tot D.m D.G := by
  unfold tot bar; simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The one-point averages are close to `s` in `L²`. -/
lemma avg_l2 (V0 : 0 < D.V) : D.V * ∑ w, D.m w * (√D.lam * bar D.m D.G w / D.V - D.s) ^ 2 ≤ D.l2 := by
  unfold l2; rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  have j := jensen univ (w := D.m) (f := fun x => √D.lam * D.G x w - D.s) fun x => (D.hm x).le
  have e : ∑ x, D.m x * (√D.lam * D.G x w - D.s) = D.V * (√D.lam * bar D.m D.G w / D.V - D.s) := by
    rw [mul_sub, mul_div_cancel₀ _ V0.ne']
    unfold bar V
    rw [mul_sum, sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [e] at j
  change _ ≤ D.V * _ at j
  have j' : D.V * (√D.lam * bar D.m D.G w / D.V - D.s) ^ 2 ≤ ∑ x, D.m x * (√D.lam * D.G x w - D.s) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ V0
    linarith
  have := mul_le_mul_of_nonneg_left j' (D.hm w).le
  linarith

/-- `⟨X⟩ = √λ ∑ m G(x,x) - V s`. -/
lemma ev_X : D.ev D.X = √D.lam * ∑ x, D.m x * D.G x x - D.V * D.s := by
  have e2 : D.ev D.X = D.ev D.U - D.V * D.ev (fun χ => D.Y χ ^ 2) := by
    rw [← D.ev_mul, ← D.ev_sub D.tame_U ((Tame.const _).mul D.tame_Y2)]; rfl
  have h : D.U = fun χ => √D.lam * ∑ x, D.m x * χ x ^ 2 := rfl
  rw [e2, h, D.ev_mul, ev, avg_lin _ D.hl' _ _ (p := fun x χ => χ x ^ 2) fun x => tame_npow D.hl' (.coord x) 2]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  congr 1
  unfold G S2; congr 1; ext χ; ring

/-! ### Constants -/

noncomputable def c3 (B V2 : ℝ) : ℝ := 13 + 27 * B * V2 ^ 2
noncomputable def M1 (B V2 : ℝ) : ℝ := B * (51 + 117 * c3 B V2 + 27 * c3 B V2 ^ 2)
noncomputable def M2 (B V2 s2 : ℝ) : ℝ := B * (52 + 117 * c3 B V2 + 27 * c3 B V2 ^ 2)
  + B * (39 + 90 * c3 B V2 + 27 * c3 B V2 ^ 2) * c3 B V2 * s2
/-- `2/V₁`, the bound for `θ σ`. -/
noncomputable def ww (V1 : ℝ) : ℝ := 2 / V1
noncomputable def C1 (B V1 V2 : ℝ) : ℝ := (1 + V2 * M1 B V2) * c3 B V2 ^ 2 * (3 + ww V1 * c3 B V2)
/-- The constant in `osc_pair`. -/
noncomputable def C5 (B V1 V2 s2 : ℝ) : ℝ := ww V1 + 3 * ww V1 + ww V1 * (6 * M1 B V2 * s2 + ww V1 * M2 B V2 s2)
  + ww V1 * (V2 * (M1 B V2 * s2) * (3 * M1 B V2 * s2 + ww V1 * M2 B V2 s2)) + ww V1 * s2 * (C1 B V1 V2 * s2) / V1

/-- Smallness conditions for given `σ`. -/
structure Small (σ : ℝ) (L : ℝ) : Prop where
  σ0 : 0 < σ
  σ1 : σ ≤ 1
  sr : √D.lam ≤ σ
  sq : D.lam * Qq D.m D.G0 ≤ σ ^ 2
  sp : D.lam ^ 2 * Q2 D.m D.G0 ≤ σ ^ 2
  sL : L ≤ σ ^ 2
  sL' : ww V1 * V2 * L ≤ V1 ^ 2 * σ ^ 2 / 2
  sC : ww V1 * (C1 B V1 V2 * s2) * σ ≤ V1 ^ 2 / 4

section main
variable {D} {A1 σ τ : ℝ} (h0 : 0 ≤ A1) (h1 : A1 ≤ D.A) (E : Model.{u} B κ V1 V2 τ s2)
  (hE : ∃ (h3 : A1 ≤ 3) (l : τ ≤ D.sA A1) (r : D.sA A1 ≤ s2), E = D.re A1 h0 h3 l r) (hσ : D.sA A1 = σ) (B0 : 0 ≤ B) (hV1 : 0 < V1)
include h0 h1 hE hσ B0 hV1

set_option maxHeartbeats 4000000 in
/-- Everything that is used about the pair, in scaled form: `θ = (A - A₁)/√λ`,
`Δ = √λ` times the total defect, `Δ' = √λ` times its trace. -/
lemma pair_facts {L : ℝ} (hL : D.l2 + E.l2 ≤ L) (S : D.Small σ L) (hs : σ ≤ D.s) (hs2 : D.s ≤ s2) :
    ∃ Δ Δ' c c' : ℝ, 0 ≤ Δ ∧ 0 ≤ Δ' ∧ |c| ≤ L / 2 ∧ |c'| ≤ D.V * L / 2
      ∧ D.V ^ 2 * (D.s - σ) = (D.A - A1) / √D.lam * (D.V ^ 3 * (σ * D.s) + c') - Δ
      ∧ D.ev D.X - E.ev E.X = (D.A - A1) / √D.lam * (c - c' / D.V) - Δ' + Δ / D.V
      ∧ ((D.A - A1) / √D.lam * σ ≤ ww V1 → Δ ≤ (D.A - A1) / √D.lam * σ * D.s * (C1 B V1 V2 * σ * s2)
        ∧ Δ' ≤ (3 * ww V1 + ww V1 * (6 * M1 B V2 * s2 + ww V1 * M2 B V2 s2)
          + ww V1 * (V2 * (M1 B V2 * s2) * (3 * M1 B V2 * s2 + ww V1 * M2 B V2 s2))) * σ) := by
  obtain ⟨h3, l, r', rfl⟩ := hE
  set E := D.re A1 h0 h3 l r' with hEd
  have V0 : 0 < D.V := hV1.trans_le D.vol1
  have vV1 : V1 ≤ D.V := D.vol1
  have vV2 : D.V ≤ V2 := D.vol2
  have V20 : 0 ≤ V2 := V0.le.trans vV2
  have P := D.data B0
  have P1 : Data D.m D.G0 E.G D.ρ D.lam A1 D.e B := E.data B0
  set r := √D.lam with hr
  have r0 : 0 < r := Real.sqrt_pos.2 D.hl
  have rr : r ^ 2 = D.lam := D.r2
  have σ0 := S.σ0
  have s0 : 0 < D.s := σ0.trans_le hs
  have s20 : 0 < s2 := s0.trans_le hs2
  have m0 : ∀ x, 0 ≤ D.m x := fun x => (D.hm x).le
  have Es : E.s = σ := by rw [E.s_eq]; exact hσ
  have hpos : ∀ x y, 0 ≤ dfk D.m E.G D.G (D.A - A1) x y := D.pair_pos h0 h1
  have hd : ∀ x y, dfk D.m E.G D.G (D.A - A1) x y ≤ D.lam * ∑ w, D.m w * (E.G x w * ((D.A - A1) * Propagator.cmp D.m E.G D.G w w)
      * (E.G w y + (D.A - A1) * Propagator.cmp D.m E.G D.G w y + 2 * D.G w y)) := D.pair_d h0 h1
  have v0 : 0 ≤ D.A - A1 := sub_nonneg.2 h1
  set v := D.A - A1 with hv
  set θ := v / r with hθ
  have θ0 : 0 ≤ θ := div_nonneg v0 r0.le
  have vθ : v = θ * r := by rw [hθ, div_mul_cancel₀ _ r0.ne']
  -- totals
  have t1 : r * tot D.m E.G = D.V ^ 2 * σ := by
    have h : E.s = r * (tot D.m E.G / D.V ^ 2) := E.s_eq
    rw [Es] at h; rw [h]; field_simp
  have t : r * tot D.m D.G = D.V ^ 2 * D.s := by
    have h : D.s = r * (tot D.m D.G / D.V ^ 2) := D.s_eq
    rw [h]; field_simp
  -- the two products
  have f1 : ∑ q : D.ι × D.ι, D.m q.1 * D.m q.2 = D.V ^ 2 := by
    rw [Fintype.sum_prod_type]; unfold V; rw [sq, sum_mul_sum]
  have f2 : ∀ (F : D.ι → D.ι → ℝ), ∑ q : D.ι × D.ι, D.m q.1 * D.m q.2 * F q.2 q.1 = ∑ y, D.m y * ∑ x, D.m x * F x y := fun F => by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have p1 := prod_close univ (w := fun q : D.ι × D.ι => D.m q.1 * D.m q.2) (f := fun q => r * E.G q.2 q.1) (f' := fun q => r * D.G q.2 q.1)
    (W := D.V ^ 2) (s := σ) (s' := D.s) (fun q => mul_nonneg (m0 _) (m0 _)) f1
    (by rw [f2 fun x y => r * E.G x y]; exact (E.dsum).trans t1) (by rw [f2 fun x y => r * D.G x y]; exact D.dsum.trans t)
  rw [f2 fun x y => (r * E.G x y - σ) ^ 2, f2 fun x y => (r * D.G x y - D.s) ^ 2, f2 fun x y => r * E.G x y * (r * D.G x y)] at p1
  have l2E : ∑ y, D.m y * ∑ x, D.m x * (r * E.G x y - σ) ^ 2 = E.l2 := by rw [← Es]; rfl
  have l2D : ∑ y, D.m y * ∑ x, D.m x * (r * D.G x y - D.s) ^ 2 = D.l2 := rfl
  rw [l2E, l2D] at p1
  have k1 : ∑ y, D.m y * ∑ x, D.m x * (r * E.G x y * (r * D.G x y)) = r ^ 2 * ∑ y, D.m y * Propagator.cmp D.m E.G D.G y y := by
    unfold Propagator.cmp
    simp only [mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [P1.s y x]; ring
  rw [k1] at p1
  set c := r ^ 2 * ∑ y, D.m y * Propagator.cmp D.m E.G D.G y y - D.V ^ 2 * (σ * D.s) with hc
  have a1 : ∑ w, D.m w * (r * bar D.m E.G w / D.V) = D.V * σ := by
    have : ∑ w, D.m w * (r * bar D.m E.G w / D.V) = r * tot D.m E.G / D.V := by
      unfold tot; rw [mul_sum, sum_div]; exact sum_congr rfl fun _ _ => by ring
    rw [this, t1]; field_simp
  have a2 : ∑ w, D.m w * (r * bar D.m D.G w / D.V) = D.V * D.s := by
    have : ∑ w, D.m w * (r * bar D.m D.G w / D.V) = r * tot D.m D.G / D.V := by
      unfold tot; rw [mul_sum, sum_div]; exact sum_congr rfl fun _ _ => by ring
    rw [this, t]; field_simp
  have p2 := prod_close univ (w := D.m) (W := D.V) m0 rfl a1 a2
  have j1 : D.V * ∑ w, D.m w * (r * bar D.m E.G w / D.V - σ) ^ 2 ≤ E.l2 := by rw [← Es]; exact E.avg_l2 V0
  have j2 : D.V * ∑ w, D.m w * (r * bar D.m D.G w / D.V - D.s) ^ 2 ≤ D.l2 := D.avg_l2 V0
  set z := ∑ w, D.m w * (r * bar D.m E.G w / D.V * (r * bar D.m D.G w / D.V)) with hz
  have kz : r ^ 2 * ∑ w, D.m w * (bar D.m E.G w * bar D.m D.G w) = D.V ^ 2 * z := by
    rw [hz, mul_sum, mul_sum]; refine sum_congr rfl fun _ _ => ?_
    field_simp
  -- sums of the defect
  have sm : tot D.m D.G - tot D.m E.G = v * ∑ w, D.m w * (bar D.m E.G w * bar D.m D.G w) - dtot D.m E.G D.G v := by
    have e : ∑ y, D.m y * ∑ x, D.m x * Propagator.cmp D.m E.G D.G x y = ∑ w, D.m w * (bar D.m E.G w * bar D.m D.G w) := by
      have e1 : ∀ y, ∑ x, D.m x * Propagator.cmp D.m E.G D.G x y = ∑ w, D.m w * (bar D.m E.G w * D.G w y) := fun y => by
        have : ∀ w, D.m w * (bar D.m E.G w * D.G w y) = ∑ x, D.m x * (D.m w * (E.G x w * D.G w y)) := fun w => by
          unfold bar; rw [sum_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
        simp only [this, Propagator.cmp, mul_sum]
        exact sum_comm
      have e2 : ∀ w, D.m w * (bar D.m E.G w * bar D.m D.G w) = ∑ y, D.m y * (D.m w * (bar D.m E.G w * D.G w y)) := fun w => by
        rw [← P.bar_symm w, mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      simp only [e1, e2, mul_sum]
      exact sum_comm
    rw [← e]
    unfold dtot dfk tot bar
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have tr : ∑ x, D.m x * D.G x x - ∑ x, D.m x * E.G x x = v * ∑ y, D.m y * Propagator.cmp D.m E.G D.G y y - dtr D.m E.G D.G v := by
    unfold dtr dfk
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have rel : D.V ^ 2 * (D.s - σ) = θ * (D.V ^ 3 * (σ * D.s) + D.V ^ 2 * (z - D.V * (σ * D.s))) - r * dtot D.m E.G D.G v := by
    have : D.V ^ 2 * (D.s - σ) = r * (tot D.m D.G - tot D.m E.G) := by rw [mul_sub, mul_sub, t, t1]
    rw [this, sm, vθ]
    calc _ = θ * (r ^ 2 * ∑ w, D.m w * (bar D.m E.G w * bar D.m D.G w)) - r * dtot D.m E.G D.G (θ * r) := by ring
      _ = _ := by rw [kz]; ring
  have dt0 : 0 ≤ dtot D.m E.G D.G v := sum_nonneg fun y _ => mul_nonneg (m0 y) (sum_nonneg fun x _ => mul_nonneg (m0 x) (hpos x y))
  have dr0 : 0 ≤ dtr D.m E.G D.G v := sum_nonneg fun y _ => mul_nonneg (m0 y) (hpos y y)
  refine ⟨r * dtot D.m E.G D.G v, r * dtr D.m E.G D.G v, c, D.V ^ 2 * (z - D.V * (σ * D.s)), mul_nonneg r0.le dt0, mul_nonneg r0.le dr0,
    p1.trans (by linarith), ?_, rel, ?_, fun hw => ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity : 0 < D.V ^ 2)]
    have h := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ D.V ^ 2)
    refine h.trans ?_
    have h2 := mul_le_mul_of_nonneg_left (add_le_add j1 j2) V0.le
    have h3 := mul_le_mul_of_nonneg_left hL V0.le
    linarith
  · have eE : E.ev E.X = r * ∑ x, D.m x * E.G x x - D.V * σ := by rw [E.ev_X, Es]; rfl
    rw [D.ev_X, eE]
    have h2 : r * ∑ x, D.m x * D.G x x - r * ∑ x, D.m x * E.G x x = θ * (c + D.V ^ 2 * (σ * D.s)) - r * dtr D.m E.G D.G v := by
      rw [← mul_sub, tr, hc]
      nth_rewrite 1 [vθ]
      ring
    have h3 : D.V * D.s - D.V * σ = (D.V ^ 2 * (D.s - σ)) / D.V := by field_simp
    rw [rel] at h3
    have h4 : (θ * (D.V ^ 3 * (σ * D.s) + D.V ^ 2 * (z - D.V * (σ * D.s))) - r * dtot D.m E.G D.G v) / D.V
        = θ * (D.V ^ 2 * (σ * D.s)) + θ * (D.V ^ 2 * (z - D.V * (σ * D.s)) / D.V) - r * dtot D.m E.G D.G v / D.V := by
      field_simp
    rw [h4] at h3
    linarith
  -- scaled bounds
  set g1 := gam B (tot D.m E.G) with hg1
  set g := gam B (tot D.m D.G) with hg
  have g10 : 0 ≤ g1 := by have : 13 ≤ g1 := P1.gam0; linarith
  have g0 : 0 ≤ g := by have : 13 ≤ g := P.gam0; linarith
  have rσ := S.sr
  have σ1 := S.σ1
  have C30 : 13 ≤ c3 B V2 := by unfold c3; have : 0 ≤ 27 * B * V2 ^ 2 := by positivity
                                linarith
  set C3 := c3 B V2 with hC3
  have C30' : 0 ≤ C3 := by linarith
  have b1 : r * g1 ≤ C3 * σ := by
    have e : r * g1 = 13 * r + 27 * B * (D.V ^ 2 * σ) := by rw [← t1, hg1]; unfold gam; ring
    rw [e, hC3]; unfold c3
    have : 27 * B * (D.V ^ 2 * σ) ≤ 27 * B * (V2 ^ 2 * σ) := by gcongr
    linarith
  have b : r * g ≤ C3 * D.s := by
    have e : r * g = 13 * r + 27 * B * (D.V ^ 2 * D.s) := by rw [← t, hg]; unfold gam; ring
    rw [e, hC3]; unfold c3
    have : 27 * B * (D.V ^ 2 * D.s) ≤ 27 * B * (V2 ^ 2 * D.s) := by gcongr
    linarith
  have rg10 : 0 ≤ r * g1 := by positivity
  have rg0 : 0 ≤ r * g := by positivity
  have M10 : 0 ≤ M1 B V2 := by unfold M1; positivity
  have M20 : 0 ≤ M2 B V2 s2 := by unfold M2; positivity
  have ww0 : 0 ≤ ww V1 := by unfold ww; positivity
  have r2σ : r ^ 2 ≤ σ * σ := by rw [sq]; gcongr
  have rgσ : r * (r * g1) ≤ σ * (C3 * σ) := by gcongr
  have ms : ∀ {s' g' : ℝ}, σ ≤ s' → r * g' ≤ C3 * s' → 0 ≤ g' → r ^ 2 * Mb B g1 g' ≤ M1 B V2 * (σ * s') := fun {s' g'} hs' hg' g0' => by
    have hs'' := σ0.le.trans hs'
    have q1 : r * g' * (r * g1) ≤ C3 * s' * (C3 * σ) := by gcongr
    have q2 : σ * σ ≤ σ * s' := by gcongr
    have q3 : r * (r * g1) ≤ C3 * (σ * s') := by
      have := mul_le_mul_of_nonneg_left q2 C30'; linarith
    calc _ = B * (51 * r ^ 2 + 117 * (r * (r * g1)) + 27 * (r * g' * (r * g1))) := by unfold Mb; ring
      _ ≤ B * (51 * (σ * s') + 117 * (C3 * (σ * s')) + 27 * (C3 * s' * (C3 * σ))) :=
          mul_le_mul_of_nonneg_left (by linarith) B0
      _ = _ := by unfold M1; rw [← hC3]; ring
  have m1 := ms hs b g0
  have m11 := ms le_rfl b1 g10
  have qσ := S.sq
  have pσ := S.sp
  have Qn : 0 ≤ Qq D.m D.G0 := sum_nonneg fun w _ => mul_nonneg (m0 w) (P.P2 w w)
  have Q2n : 0 ≤ Q2 D.m D.G0 := sum_nonneg fun w _ => mul_nonneg (m0 w) (sq_nonneg _)
  have hl0 := D.hl.le
  have σs : σ ^ 2 ≤ σ * D.s := by rw [sq]; gcongr
  have Mbn : 0 ≤ Mb B g1 g := by unfold Mb; positivity
  constructor
  · have d := dtot_le P1 P v0 hd
    rw [← hg1, ← hg] at d
    have d' := mul_le_mul_of_nonneg_left d r0.le
    refine d'.trans ?_
    calc _ = θ * (D.lam * Qq D.m D.G0 + D.V * (r ^ 2 * Mb B g1 g)) * (r * g1 * (r * g1 + θ * (r * g1) * (r * g) + 2 * (r * g))) := by
          rw [← rr]; nth_rewrite 1 [vθ]; rw [vθ]
          change r * (r ^ 2 * (θ * r) * (Qq D.m D.G0 + D.V * Mb B g1 g) * (g1 * (g1 + θ * r * (g1 * g) + 2 * g))) = _
          ring
      _ ≤ θ * (σ * D.s + V2 * (M1 B V2 * (σ * D.s))) * (C3 * σ * (C3 * D.s + ww V1 * C3 * (C3 * D.s) + 2 * (C3 * D.s))) := by
          have i1 : D.V * (r ^ 2 * Mb B g1 g) ≤ V2 * (M1 B V2 * (σ * D.s)) := mul_le_mul vV2 m1 (by positivity) V20
          have i2 : θ * (r * g1) * (r * g) ≤ ww V1 * C3 * (C3 * D.s) := by
            have : θ * (r * g1) ≤ ww V1 * C3 := by
              calc _ ≤ θ * (C3 * σ) := mul_le_mul_of_nonneg_left b1 θ0
                _ = θ * σ * C3 := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right hw C30'
            exact mul_le_mul this b rg0 (by positivity)
          have i3 : r * g1 ≤ C3 * D.s := b1.trans (mul_le_mul_of_nonneg_left hs C30')
          have i4 : r * g1 * (r * g1 + θ * (r * g1) * (r * g) + 2 * (r * g)) ≤ C3 * σ * (C3 * D.s + ww V1 * C3 * (C3 * D.s) + 2 * (C3 * D.s)) :=
            mul_le_mul b1 (by linarith) (by positivity) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) θ0) i4 (by positivity) (by positivity)
      _ = θ * σ * D.s * (C1 B V1 V2 * σ * D.s) := by unfold C1; rw [← hC3]; ring
      _ ≤ _ := by have : 0 ≤ C1 B V1 V2 := by unfold C1; positivity
                  gcongr
  · set M := M1 B V2 * (σ * s2) with hM
    have M0 : 0 ≤ M := by positivity
    have σs2 := hs.trans hs2
    have u1 : Mb B g1 g ≤ M / r ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      refine m1.trans ?_
      rw [hM]; gcongr
    have u2 : Mb B g1 g1 + 2 * (M / r ^ 2) ≤ 3 * M / r ^ 2 := by
      have : Mb B g1 g1 ≤ M / r ^ 2 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        refine m11.trans ?_
        rw [hM]; gcongr
      calc _ ≤ M / r ^ 2 + 2 * (M / r ^ 2) := by linarith
        _ = _ := by ring
    have u3 : Tb B g1 g ≤ M2 B V2 s2 * σ ^ 2 / r ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have w1 : r * (52 * r ^ 2 + 117 * (r * (r * g1)) + 27 * (r * g1) ^ 2) ≤ (52 + 117 * C3 + 27 * C3 ^ 2) * σ ^ 2 := by
        have h1 : (r * g1) ^ 2 ≤ (C3 * σ) ^ 2 := by gcongr
        have h2 : 52 * r ^ 2 + 117 * (r * (r * g1)) + 27 * (r * g1) ^ 2 ≤ (52 + 117 * C3 + 27 * C3 ^ 2) * σ ^ 2 := by linarith
        have h3 : 0 ≤ 52 * r ^ 2 + 117 * (r * (r * g1)) + 27 * (r * g1) ^ 2 := by positivity
        have h4 : r ≤ 1 := rσ.trans σ1
        nlinarith
      have w2 : 39 * r ^ 2 + 90 * (r * (r * g1)) + 27 * (r * g * (r * g1)) ≤ (39 + 90 * C3 + 27 * C3 ^ 2) * (σ * s2) := by
        have q1 : r * g * (r * g1) ≤ C3 * s2 * (C3 * σ) := by
          have : r * g ≤ C3 * s2 := b.trans (mul_le_mul_of_nonneg_left hs2 C30')
          gcongr
        have q2 : σ * σ ≤ σ * s2 := by gcongr
        have q3 := mul_le_mul_of_nonneg_left q2 C30'
        linarith
      have w3 := mul_le_mul w2 b1 rg10 (by positivity)
      calc _ = B * (r * (52 * r ^ 2 + 117 * (r * (r * g1)) + 27 * (r * g1) ^ 2))
            + B * ((39 * r ^ 2 + 90 * (r * (r * g1)) + 27 * (r * g * (r * g1))) * (r * g1)) := by unfold Tb; ring
        _ ≤ B * ((52 + 117 * C3 + 27 * C3 ^ 2) * σ ^ 2) + B * ((39 + 90 * C3 + 27 * C3 ^ 2) * (σ * s2) * (C3 * σ)) :=
            add_le_add (mul_le_mul_of_nonneg_left w1 B0) (mul_le_mul_of_nonneg_left w3 B0)
        _ = _ := by unfold M2; rw [← hC3]; ring
    have d := dtr_le P1 P v0 hd (M := M / r ^ 2) (M' := 3 * M / r ^ 2) (T := M2 B V2 s2 * σ ^ 2 / r ^ 3) u1 u2 u3
    have d' := mul_le_mul_of_nonneg_left d r0.le
    refine d'.trans ?_
    set N := 3 * M + θ * (M2 B V2 s2 * σ ^ 2) with hN
    have N0 : 0 ≤ N := by positivity
    have hNσ : N ≤ (3 * M1 B V2 * s2 + ww V1 * M2 B V2 s2) * σ := by
      have : θ * σ * (M2 B V2 s2 * σ) ≤ ww V1 * (M2 B V2 s2 * σ) := mul_le_mul_of_nonneg_right hw (by positivity)
      rw [hN, hM]; linarith
    calc _ = θ * (3 * (D.lam ^ 2 * Q2 D.m D.G0) + (N + 3 * M) * (D.lam * Qq D.m D.G0) + D.V * (M * N)) := by
          rw [hN, ← rr, vθ]
          change r * (r ^ 2 * (θ * r) * (3 * Q2 D.m D.G0 + (3 * M / r ^ 2 + θ * r * (M2 B V2 s2 * σ ^ 2 / r ^ 3) + 3 * (M / r ^ 2)) * Qq D.m D.G0
            + D.V * (M / r ^ 2 * (3 * M / r ^ 2 + θ * r * (M2 B V2 s2 * σ ^ 2 / r ^ 3))))) = _
          field_simp
      _ ≤ θ * (3 * σ ^ 2 + (N + 3 * M) * σ ^ 2 + V2 * (M * N)) := by gcongr
      _ = θ * σ * (3 * σ + (N + 3 * M) * σ + V2 * (M1 B V2 * s2 * N)) := by rw [hM]; ring
      _ ≤ ww V1 * (3 * σ + (N + 3 * M) * σ + V2 * (M1 B V2 * s2 * N)) := mul_le_mul_of_nonneg_right hw (by positivity)
      _ ≤ ww V1 * (3 * σ + (6 * M1 B V2 * s2 + ww V1 * M2 B V2 s2) * σ
            + V2 * (M1 B V2 * s2 * ((3 * M1 B V2 * s2 + ww V1 * M2 B V2 s2) * σ))) := by
          have i1 : N + 3 * M ≤ 6 * M1 B V2 * s2 + ww V1 * M2 B V2 s2 := by
            have e1 : N + 3 * M ≤ (6 * M1 B V2 * s2 + ww V1 * M2 B V2 s2) * σ := by rw [hM]; linarith
            refine e1.trans (mul_le_of_le_one_right (by positivity) σ1)
          have i2 := mul_le_mul_of_nonneg_right i1 σ0.le
          have i3 : V2 * (M1 B V2 * s2 * N) ≤ V2 * (M1 B V2 * s2 * ((3 * M1 B V2 * s2 + ww V1 * M2 B V2 s2) * σ)) := by gcongr
          exact mul_le_mul_of_nonneg_left (by linarith) ww0
      _ = _ := by ring

end main

/-- `C₅ ≥ 0`. -/
lemma C1_nonneg (B0 : 0 ≤ B) (hV1 : 0 < V1) (V20 : 0 ≤ V2) : 0 ≤ C1 B V1 V2 := by unfold C1 M1 ww c3; positivity

/-- **`θ σ` cannot be equal to `2/V₁`.** -/
lemma size_ne {A1 σ L : ℝ} (h0 : 0 ≤ A1) (h1 : A1 ≤ D.A) (hσ : D.sA A1 = σ) (B0 : 0 ≤ B) (hV1 : 0 < V1)
    (hs : σ ≤ D.s) (hs2 : D.s ≤ s2) (E : Model.{u} B κ V1 V2 σ s2)
    (hE : ∃ (h3 : A1 ≤ 3) (l : σ ≤ D.sA A1) (r : D.sA A1 ≤ s2), E = D.re A1 h0 h3 l r) (hL : D.l2 + E.l2 ≤ L) (S : D.Small σ L) :
    (D.A - A1) / √D.lam * σ ≠ ww V1 := fun hw => by
  obtain ⟨Δ, Δ', c, c', -, -, -, hc', rel, -, bd⟩ := pair_facts h0 h1 E hE hσ B0 hV1 hL S hs hs2
  obtain ⟨b1, -⟩ := bd hw.le
  have vV1 : V1 ≤ D.V := D.vol1
  have V0 : 0 < D.V := hV1.trans_le vV1
  have vV2 : D.V ≤ V2 := D.vol2
  have σ0 := S.σ0
  have s0 : 0 < D.s := σ0.trans_le hs
  set θ := (D.A - A1) / √D.lam with hθ
  have ww0 : 0 < ww V1 := by unfold ww; positivity
  have θe : θ = ww V1 / σ := by rw [← hw]; field_simp
  have θ0 : 0 ≤ θ := by rw [θe]; positivity
  have L0 : 0 ≤ L := by
    by_contra h
    have := abs_nonneg c'
    have h2 : D.V * L / 2 < 0 := by nlinarith [not_le.1 h]
    linarith
  rw [hw] at b1
  have k1 : θ * -(D.V * L / 2) ≤ θ * c' := mul_le_mul_of_nonneg_left (abs_le.1 hc').1 θ0
  have k2 : θ * (D.V * L / 2) ≤ V1 ^ 2 * σ / 4 := by
    rw [θe]
    calc _ ≤ ww V1 / σ * (V2 * L / 2) := by gcongr
      _ = (ww V1 * V2 * L) / (2 * σ) := by ring
      _ ≤ (V1 ^ 2 * σ ^ 2 / 2) / (2 * σ) := div_le_div_of_nonneg_right S.sL' (by positivity)
      _ = _ := by field_simp; ring
  have k3 : θ * (D.V ^ 3 * (σ * D.s)) = ww V1 * D.V ^ 3 * D.s := by rw [← hw]; ring
  have k4 : 2 * D.V ^ 2 ≤ ww V1 * D.V ^ 3 := by
    have : 2 ≤ ww V1 * D.V := by unfold ww; rw [div_mul_eq_mul_div, le_div_iff₀ hV1]; linarith
    nlinarith [sq_nonneg D.V]
  have k5 : ww V1 * D.s * (C1 B V1 V2 * σ * s2) ≤ V1 ^ 2 / 4 * D.s := by
    have := mul_le_mul_of_nonneg_right S.sC s0.le
    linarith
  have k6 : V1 ^ 2 ≤ D.V ^ 2 := pow_le_pow_left₀ hV1.le vV1 2
  have k7 := mul_le_mul_of_nonneg_right k4 s0.le
  have k8 : V1 ^ 2 * σ ≤ D.V ^ 2 * D.s := mul_le_mul k6 hs σ0.le (by positivity)
  have k9 : V1 ^ 2 * D.s ≤ D.V ^ 2 * D.s := mul_le_mul_of_nonneg_right k6 s0.le
  have k10 : 0 < D.V ^ 2 * D.s := by positivity
  have k11 : 0 < D.V ^ 2 * σ := by positivity
  rw [mul_add, k3] at rel
  nlinarith

/-- **`θ σ ≤ 2/V₁`.** -/
theorem size_le {A1 σ L : ℝ} (h0 : 0 ≤ A1) (h1 : A1 ≤ D.A) (hσ : D.sA A1 = σ) (B0 : 0 ≤ B) (hV1 : 0 < V1)
    (hs : σ ≤ D.s) (hs2 : D.s ≤ s2) (hL : ∀ E : Model.{u} B κ V1 V2 σ s2, E.lam = D.lam → E.lam * Qq E.m E.G0 = D.lam * Qq D.m D.G0 → E.e = D.e →
      2 * E.l2 ≤ L) (S : D.Small σ L) :
    (D.A - A1) / √D.lam * σ ≤ ww V1 := by
  have σ0 := S.σ0
  have r0 : 0 < √D.lam := Real.sqrt_pos.2 D.hl
  have ww0 : 0 < ww V1 := by unfold ww; positivity
  have h3 : A1 ≤ 3 := h1.trans D.A3
  have σ2 : σ ≤ s2 := hs.trans hs2
  set E := D.re A1 h0 h3 hσ.ge (hσ.trans_le σ2) with hE
  have lE := hL E rfl rfl rfl
  by_contra hc
  rw [not_le] at hc
  set A2 := A1 + ww V1 / σ * √D.lam with hA2
  have a1 : A1 ≤ A2 := by have : 0 ≤ ww V1 / σ * √D.lam := by positivity
                          linarith
  have a2 : A2 ≤ D.A := by
    have : ww V1 / σ ≤ (D.A - A1) / √D.lam := by rw [div_le_iff₀ σ0]; exact hc.le
    have := mul_le_mul_of_nonneg_right this r0.le
    rw [div_mul_cancel₀ _ r0.ne'] at this
    linarith
  have b1 : σ ≤ D.sA A2 := hσ.ge.trans (D.sA_mono h0 a1)
  have b2 : D.sA A2 ≤ s2 := (D.sA_mono (h0.trans a1) a2).trans (by rw [D.sA_self]; exact hs2)
  set F := D.re A2 (h0.trans a1) (a2.trans D.A3) b1 b2 with hF
  have lF := hL F rfl rfl rfl
  have Fs : F.s = D.sA A2 := F.s_eq
  refine F.size_ne (A1 := A1) (L := L) h0 a1 hσ B0 hV1 (by rw [Fs]; exact b1) (by rw [Fs]; exact b2) E ⟨h3, hσ.ge, hσ.trans_le σ2, rfl⟩
    (by linarith) ⟨S.σ0, S.σ1, S.sr, S.sq, S.sp, S.sL, S.sL', S.sC⟩ ?_
  change (A2 - A1) / √D.lam * σ = ww V1
  rw [hA2]; field_simp; ring

/-- **The oscillation against the reference offset.** -/
theorem osc_pair {A1 σ L : ℝ} (h0 : 0 ≤ A1) (h1 : A1 ≤ D.A) (hσ : D.sA A1 = σ) (B0 : 0 ≤ B) (hV1 : 0 < V1)
    (hs : σ ≤ D.s) (hs2 : D.s ≤ s2) (hL : ∀ E : Model.{u} B κ V1 V2 σ s2, E.lam = D.lam → E.lam * Qq E.m E.G0 = D.lam * Qq D.m D.G0 → E.e = D.e →
      2 * E.l2 ≤ L) (S : D.Small σ L) :
    |D.xA D.A - D.xA A1| ≤ C5 B V1 V2 s2 * σ := by
  have σ0 := S.σ0
  have r0 : 0 < √D.lam := Real.sqrt_pos.2 D.hl
  have ww0 : 0 < ww V1 := by unfold ww; positivity
  have h3 : A1 ≤ 3 := h1.trans D.A3
  have σ2 : σ ≤ s2 := hs.trans hs2
  set E := D.re A1 h0 h3 hσ.ge (hσ.trans_le σ2) with hE
  have lE := hL E rfl rfl rfl
  have size := D.size_le h0 h1 hσ B0 hV1 hs hs2 hL S
  -- `D` itself has the parameter `s₁`; use it with `σ`
  set F := D.re D.A D.A0 D.A3 (hs.trans_eq D.sA_self.symm) (D.sA_self.trans_le hs2) with hF
  have lF := hL F rfl rfl rfl
  have Fs : F.s = D.s := F.s_eq.trans D.s_eq.symm
  obtain ⟨Δ, Δ', c, c', d0, d0', hc, hc', -, ex, bd⟩ := pair_facts (D := F) h0 h1 E ⟨h3, hσ.ge, hσ.trans_le σ2, rfl⟩ hσ B0 hV1
    (L := L) (by linarith) ⟨S.σ0, S.σ1, S.sr, S.sq, S.sp, S.sL, S.sL', S.sC⟩ (by rw [Fs]; exact hs) (by rw [Fs]; exact hs2)
  obtain ⟨b1, b2⟩ := bd size
  change D.xA D.A - D.xA A1 = _ at ex
  rw [ex]
  have V0 : 0 < F.V := hV1.trans_le F.vol1
  have vV1 : V1 ≤ F.V := F.vol1
  have s0 : 0 < F.s := by rw [Fs]; exact σ0.trans_le hs
  have s2' : F.s ≤ s2 := by rw [Fs]; exact hs2
  set θ := (F.A - A1) / √F.lam with hθ
  have θ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 h1) (Real.sqrt_nonneg _)
  have size' : θ * σ ≤ ww V1 := size
  have V20 : 0 ≤ V2 := V0.le.trans F.vol2
  have C10 := C1_nonneg (B := B) (V1 := V1) (V2 := V2) B0 hV1 V20
  have L0 : 0 ≤ L := by have := abs_nonneg c; linarith
  have e1 : |θ * (c - c' / F.V)| ≤ ww V1 * σ := by
    have h1 : |c - c' / F.V| ≤ L := by
      have : |c' / F.V| ≤ L / 2 := by
        rw [abs_div, abs_of_pos V0, div_le_iff₀ V0]; linarith
      calc _ ≤ |c| + |c' / F.V| := abs_sub _ _
        _ ≤ _ := by linarith
    rw [abs_mul, abs_of_nonneg θ0]
    calc _ ≤ θ * σ ^ 2 := mul_le_mul_of_nonneg_left (h1.trans S.sL) θ0
      _ = θ * σ * σ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right size' σ0.le
  have e2 : Δ / F.V ≤ ww V1 * s2 * (C1 B V1 V2 * s2) / V1 * σ := by
    have h1 : Δ ≤ ww V1 * s2 * (C1 B V1 V2 * σ * s2) := by
      refine b1.trans ?_
      have s20 := s0.le.trans s2'
      gcongr
    calc _ ≤ (ww V1 * s2 * (C1 B V1 V2 * σ * s2)) / V1 := div_le_div₀ (d0.trans h1) h1 hV1 vV1
      _ = _ := by ring
  have e3 : 0 ≤ Δ / F.V := div_nonneg d0 V0.le
  obtain ⟨q1, q2⟩ := abs_le.1 e1
  unfold C5
  have x1 : 0 ≤ ww V1 * σ := by positivity
  rw [abs_le]
  constructor <;> linarith

end Model

/-- **Step (3) of Theorem 6, second half.**  Over all offsets `A' ≤ A n` with `s ≥ s₁`, the oscillation of `⟨X⟩` tends to zero. -/
theorem step_three_b {B κ V1 V2 s1 s2 : ℝ} (B0 : 0 ≤ B) (k0 : 0 ≤ κ) (hV1 : 0 < V1) (hs1 : 0 < s1)
    (D : ℕ → Model.{u} B κ V1 V2 s1 s2)
    (h1 : Tendsto (fun n => (D n).lam) atTop (𝓝 0)) (h2 : Tendsto (fun n => (D n).lam * Qq (D n).m (D n).G0) atTop (𝓝 0))
    (h3 : Tendsto (fun n => (D n).e) atTop (𝓝 0)) (h4 : Tendsto (fun n => (D n).lam ^ 2 * Q2 (D n).m (D n).G0) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ A', 0 ≤ A' → A' ≤ (D n).A → s1 ≤ (D n).sA A' → |(D n).xA (D n).A - (D n).xA A'| ≤ η := by
  -- choice of `σ`
  set c := |Model.C5 B V1 V2 s2| + 1 with hc
  have c0 : 0 < c := by positivity
  set c' := |Model.ww V1 * (Model.C1 B V1 V2 * s2)| + 1 with hc'
  have c0' : 0 < c' := by positivity
  set σ := min (min 1 s1) (min (η / (2 * c)) (V1 ^ 2 / 4 / c')) with hσ
  have σ0 : 0 < σ := by rw [hσ]; positivity
  have σ1 : σ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have σs : σ ≤ s1 := (min_le_left _ _).trans (min_le_right _ _)
  have ση : Model.C5 B V1 V2 s2 * σ ≤ η / 2 := by
    have a1 : σ ≤ η / (2 * c) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at a1
    have := mul_le_mul_of_nonneg_right (le_abs_self (Model.C5 B V1 V2 s2)) σ0.le
    rw [hc] at a1; nlinarith
  have σC : Model.ww V1 * (Model.C1 B V1 V2 * s2) * σ ≤ V1 ^ 2 / 4 := by
    have a1 : σ ≤ V1 ^ 2 / 4 / c' := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ c0'] at a1
    have := mul_le_mul_of_nonneg_right (le_abs_self (Model.ww V1 * (Model.C1 B V1 V2 * s2))) σ0.le
    rw [hc'] at a1; nlinarith
  -- limits
  have hr : Tendsto (fun n => √(D n).lam) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  have hp := hr.prodMk_nhds (h2.prodMk_nhds h3)
  set L : ℕ → ℝ := fun n => 2 * Model.e2' B κ V1 V2 σ s2 (√(D n).lam) ((D n).lam * Qq (D n).m (D n).G0) (D n).e with hLd
  have tL : Tendsto L atTop (𝓝 0) := by
    have cc : Continuous fun p : ℝ × ℝ × ℝ => 2 * Model.e2' B κ V1 V2 σ s2 p.1 p.2.1 p.2.2 := by
      unfold Model.e2' Model.e1' Model.ea Model.ed; fun_prop
    have := (cc.tendsto (0, 0, 0)).comp hp
    simpa [Function.comp_def, hLd, Model.e2', Model.e1', Model.ea, Model.ed] using this
  have tL' : Tendsto (fun n => Model.ww V1 * V2 * L n) atTop (𝓝 0) := by simpa using tL.const_mul (Model.ww V1 * V2)
  have σ2 : 0 < σ ^ 2 := by positivity
  filter_upwards [hr.eventually_le_const σ0, hr.eventually_le_const (mul_pos σ0 hV1), h2.eventually_le_const σ2, h4.eventually_le_const σ2,
    tL.eventually_le_const σ2, tL'.eventually_le_const (by positivity : 0 < V1 ^ 2 * σ ^ 2 / 2)] with n a1 a2 a3 a4 a5 a6 A' A0' hA' hs'
  have S : (D n).Small σ (L n) := ⟨σ0, σ1, a1, a3, a4, a5, a6, σC⟩
  have hL : ∀ E : Model.{u} B κ V1 V2 σ s2, E.lam = (D n).lam → E.lam * Qq E.m E.G0 = (D n).lam * Qq (D n).m (D n).G0 → E.e = (D n).e →
      2 * E.l2 ≤ L n := fun E e1 e2 e3 => by
    have := (E.bounds B0 k0 hV1 σ0).2.2.1
    rw [e2, e3, e1] at this
    simp only [hLd]; linarith
  -- the reference offset
  have z0 : (D n).sA 0 ≤ σ := ((D n).sA_zero hV1).trans (by rw [div_le_iff₀ hV1]; exact a2)
  obtain ⟨A1, ⟨b0, b1⟩, hA1⟩ := intermediate_value_Icc A0' (D n).sA_cont.continuousOn ⟨z0, σs.trans hs'⟩
  have sle : (D n).s ≤ s2 := by rw [(D n).s_eq]; exact (D n).s2'
  have sge : s1 ≤ (D n).s := by rw [(D n).s_eq]; exact (D n).s1'
  have o1 := (D n).osc_pair b0 (b1.trans hA') hA1 B0 hV1 (σs.trans sge) sle hL S
  have m2 : (D n).sA A' ≤ s2 := ((D n).sA_mono A0' hA').trans (by rw [(D n).sA_self]; exact sle)
  set F := (D n).re A' A0' (hA'.trans (D n).A3) hs' m2 with hF
  have Fs : F.s = (D n).sA A' := F.s_eq
  have o2 : |(D n).xA A' - (D n).xA A1| ≤ Model.C5 B V1 V2 s2 * σ :=
    F.osc_pair (L := L n) b0 b1 hA1 B0 hV1 (by rw [Fs]; exact σs.trans hs') (by rw [Fs]; exact m2) hL
      ⟨σ0, σ1, a1, a3, a4, a5, a6, σC⟩
  have e : (D n).xA (D n).A - (D n).xA A' = ((D n).xA (D n).A - (D n).xA A1) - ((D n).xA A' - (D n).xA A1) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

end DSTriviality.PhiFour
