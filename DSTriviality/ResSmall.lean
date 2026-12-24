module

public import DSTriviality.CmpSmall
public import DSTriviality.ResFin
public import DSTriviality.FlowLow

/-!
# The two-point function with a lowered mass at small coupling

One region `V`, bare mass² `-2 - s`.  `RR` is the resolvent built from the two-point function at `-2`.

* `RR_row`: its row bound;
* `RR_cov`: `RR` summed against the source of `G` is close to `G`;
* `RR_two`: the smeared two-point function is close to the smeared `RR`, with an error of the size of the coupling times a logarithm.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom DSTriviality.BF DSTriviality.Exit
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace FlatTriviality

local notation "E4" => Fin 4 → ℝ

/-- The two-point function at `-2`. -/
noncomputable def GG (l mu : ℝ) (V : Finset Z4) : Matrix V V ℝ := PhiFour.Gmat (fun _ => 4 * l) (fun _ => mu) (res (fl (Jc (nphi l mu))) V)
/-- The lowering of the mass. -/
noncomputable def vv (l mu s : ℝ) (V : Finset Z4) (x : V) : ℝ := (Jc (nphi l mu) : ℝ) * s / ((x : Z4) 3 : ℝ) ^ 2
noncomputable def rr (l mu s : ℝ) (V : Finset Z4) : Matrix V V ℝ := (1 - GG l mu V * Matrix.diagonal (vv l mu s V))⁻¹
noncomputable def RR (l mu s : ℝ) (V : Finset Z4) : Matrix V V ℝ := rr l mu s V * GG l mu V

/-- The point of the half-space. -/
noncomputable def sP (L : ℕ) (x : Z4) : E4 := fun i => x i / L

/-- The resolvent is symmetric. -/
lemma res_tr {ι : Type} [Fintype ι] [DecidableEq ι] (G D : Matrix ι ι ℝ) (Gt : G.transpose = G) (Dt : D.transpose = D) (U : IsUnit (1 - G * D).det) : ((1 - G * D)⁻¹ * G).transpose = (1 - G * D)⁻¹ * G := by
  have t : (1 - G * D).transpose = 1 - D * G := by rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Gt, Dt]
  have U' : IsUnit (1 - D * G).det := by rw [← t, Matrix.det_transpose]; exact U
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, t, Gt]
  have h : (1 - G * D) * G = G * (1 - D * G) := by rw [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
  calc G * (1 - D * G)⁻¹ = (1 - G * D)⁻¹ * ((1 - G * D) * G) * (1 - D * G)⁻¹ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ U]
    _ = _ := by rw [h, ← mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ U']

section one
variable {l mu C q s : ℝ} {L H : ℕ} {V : Finset Z4} (hl : 0 < l) (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) (q1 : 1 < q) (q2 : q < 2)
  (sm : l / (Jc (nphi l mu) : ℝ) ^ 2 * (1 + Real.log (1 + H)) ^ 2 ≤ cq C q) (hL : Kq C q ≤ L) (hV : ∀ x ∈ V, 0 < x 3 ∧ x 3 ≤ H) (s0 : 0 ≤ s) (hs : Kq C q * s ≤ 1 / 2)

include hl in
lemma Jp : (0 : ℝ) < Jc (nphi l mu) := by exact_mod_cast Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (Flat.bdd_phi hl mu)

include hl in
lemma GG_eq (x y : V) : GG l mu V x y = Spin.G (nphi l mu) (res (fl (Jc (nphi l mu))) V) x y := (G_S2 hl _ x y).symm

include hl in
lemma GG_gg (x y : V) : (Jc (nphi l mu) : ℝ) * GG l mu V x y = gg l mu (Jc (nphi l mu)) V x y := by rw [GG_eq hl]; unfold gg; rw [gV_in x.2 y.2]

include hl in
lemma GG_nn : EntryNonneg (GG l mu V) := fun x y => by
  have := gg_nn (mu := mu) (J := Jc (nphi l mu)) hl V x y
  rw [← GG_gg hl] at this; exact nonneg_of_mul_nonneg_right this (Jp hl)

include hl in
lemma GG_sy (x y : V) : GG l mu V x y = GG l mu V y x := by rw [GG_eq hl, GG_eq hl, Spin.G_symm]

include hl hV in
lemma sP3 (l0 : (0:ℝ) < L) (x : V) : 0 < sP L x 3 := div_pos (by exact_mod_cast (hV x x.2).1) l0

include hl s0 in
lemma vv_nn (x : V) : 0 ≤ vv l mu s V x := by have := Jp (mu := mu) hl; unfold vv; positivity

include hl I q1 q2 sm hL hV

lemma F3 (w : V) : ∑ x : V, Fc q (sP L x) * GG l mu V x w ≤ Kq C q * (L : ℝ) ^ 2 / Jc (nphi l mu) * pc q (sP L w) := by
  have j0 := Jp (mu := mu) hl
  have l0 : (0 : ℝ) < L := (Kq_pos q1 q2).trans_le hL
  have R := row_small hl I q1 q2 sm hL hV w
  rw [Real.toNNReal_coe] at R
  simp only [GG_eq hl]
  refine R.trans (le_of_eq ?_)
  change _ * pc q (sP L w) = _
  field_simp

include s0

lemma F1 (x : V) : ∑ y : V, GG l mu V x y * vv l mu s V y * pc q (sP L y) ≤ Kq C q * s * pc q (sP L x) := by
  have j0 := Jp (mu := mu) hl
  have l0 : (0 : ℝ) < L := (Kq_pos q1 q2).trans_le hL
  have h := mul_le_mul_of_nonneg_left (F3 hl I q1 q2 sm hL hV x) (by positivity : 0 ≤ (Jc (nphi l mu) : ℝ) * s / (L : ℝ) ^ 2)
  rw [Finset.mul_sum] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (h.trans (le_of_eq ?_))
  · have y0 : (0 : ℝ) < (y : Z4) 3 := by exact_mod_cast (hV y y.2).1
    rw [Fc_eq, GG_sy hl x y]; unfold vv sP; field_simp
  · field_simp

lemma F2 (y : V) : ∑ x : V, Fc q (sP L x) * (GG l mu V x y * vv l mu s V y) ≤ Kq C q * s * Fc q (sP L y) := by
  have j0 := Jp (mu := mu) hl
  have l0 : (0 : ℝ) < L := (Kq_pos q1 q2).trans_le hL
  have y0 : (0 : ℝ) < (y : Z4) 3 := by exact_mod_cast (hV y y.2).1
  have h := mul_le_mul_of_nonneg_right (F3 hl I q1 q2 sm hL hV y) (vv_nn (mu := mu) hl s0 y)
  rw [Finset.sum_mul] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => by ring)) (h.trans (le_of_eq ?_))
  rw [Fc_eq]; unfold vv sP; field_simp

lemma AA (x y : V) : (GG l mu V * Matrix.diagonal (vv l mu s V)) x y = GG l mu V x y * vv l mu s V y := by rw [Matrix.mul_diagonal]

include hs

/-- The resolvent, on functions bounded by the weight. -/
lemma rr_ok : (Summable fun n : ℕ => (GG l mu V * Matrix.diagonal (vv l mu s V)) ^ n) ∧ EntryNonneg (rr l mu s V) ∧ IsUnit (1 - GG l mu V * Matrix.diagonal (vv l mu s V)).det ∧
    ∀ {g : V → ℝ} {c : ℝ}, 0 ≤ c → (∀ x, |g x| ≤ c * pc q (sP L x)) → ∀ x, |∑ y, rr l mu s V x y * g y| ≤ 2 * c * pc q (sP L x) := by
  have l0 : (0 : ℝ) < L := (Kq_pos q1 q2).trans_le hL
  have K0 := (Kq_pos (C := C) q1 q2).le
  obtain ⟨a, b, c, d⟩ := super_r (A := GG l mu V * Matrix.diagonal (vv l mu s V)) (fun x y => by rw [AA hl I q1 q2 sm hL hV s0]; exact mul_nonneg (GG_nn hl x y) (vv_nn hl s0 y))
    (p := fun x => pc q (sP L x)) (fun x => pc_pos (sP3 hl hV l0 x)) (θ := 1 / 2) (by norm_num) (by norm_num) fun x => by
      simp only [AA hl I q1 q2 sm hL hV s0]
      exact (F1 hl I q1 q2 sm hL hV s0 x).trans (mul_le_mul_of_nonneg_right hs (pc_pos (sP3 hl hV l0 x)).le)
  refine ⟨a, b, c, fun {g c} c0 hg x => (d c0 hg x).trans (le_of_eq ?_)⟩
  ring

lemma RR_nn : EntryNonneg (RR l mu s V) := (rr_ok hl I q1 q2 sm hL hV s0 hs).2.1.mul (GG_nn hl)

lemma RR_sy (x y : V) : RR l mu s V x y = RR l mu s V y x := by
  have U := (rr_ok hl I q1 q2 sm hL hV s0 hs).2.2.1
  have Gt : (GG l mu V).transpose = GG l mu V := Matrix.ext fun x y => by rw [Matrix.transpose_apply]; exact GG_sy hl y x
  have e : (RR l mu s V).transpose = RR l mu s V := by unfold RR rr; exact res_tr _ _ Gt (Matrix.diagonal_transpose _) U
  have := congrFun (congrFun e y) x
  rwa [Matrix.transpose_apply] at this

/-- **The row bound of the resolvent.** -/
lemma RR_row {g : V → ℝ} {c : ℝ} (c0 : 0 ≤ c) (hg : ∀ x, |g x| ≤ c * Fc q (sP L x)) (x : V) : |∑ y, RR l mu s V x y * g y| ≤ 2 * (c * (Kq C q * (L : ℝ) ^ 2 / Jc (nphi l mu))) * pc q (sP L x) := by
  have j0 := Jp (mu := mu) hl
  have K0 := (Kq_pos (C := C) q1 q2).le
  have e : ∑ y, RR l mu s V x y * g y = ∑ y, rr l mu s V x y * ∑ z, GG l mu V y z * g z := by
    unfold RR
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  refine (rr_ok hl I q1 q2 sm hL hV s0 hs).2.2.2 (by positivity) (fun y => ?_) x
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := mul_le_mul_of_nonneg_left (F3 hl I q1 q2 sm hL hV y) c0
  rw [Finset.mul_sum] at h
  refine le_trans (Finset.sum_le_sum fun z _ => ?_) (h.trans (le_of_eq (by ring)))
  rw [abs_mul, abs_of_nonneg (GG_nn hl y z), GG_sy hl y z]
  calc _ ≤ GG l mu V z y * (c * Fc q (sP L z)) := mul_le_mul_of_nonneg_left (hg z) (GG_nn hl z y)
    _ = _ := by ring

/-- **The smeared two-point function against the smeared resolvent.** -/
lemma RR_two {f h : V → ℝ} {c c' M : ℝ} (c0 : 0 ≤ c) (c0' : 0 ≤ c') (hf : ∀ x, |f x| ≤ c * Fc q (sP L x)) (hh : ∀ x, |h x| ≤ c' * Fc q (sP L x)) (hM : ∑ x ∈ V, tm q L x ≤ M) :
    |∑ x, ∑ y, f x * h y * ((Jc (nphi l mu) : ℝ) / (L : ℝ) ^ 6 * Spin.G (nphi l mu) (res (phiK (Jc (nphi l mu)) (-2 - s)) V) x y)
      - ∑ x, ∑ y, f x * h y * ((Jc (nphi l mu) : ℝ) / (L : ℝ) ^ 6 * RR l mu s V x y)| ≤ 2 ^ 27 * c * c' * Kq C q ^ 2 * C ^ 2 * s * M * (l / (Jc (nphi l mu) : ℝ) ^ 2 * (1 + Real.log (1 + H))) := by
  have j0 := Jp (mu := mu) hl
  have l0 : (0 : ℝ) < L := (Kq_pos q1 q2).trans_le hL
  have L0 : 0 < L := by exact_mod_cast l0
  have K0 := (Kq_pos (C := C) q1 q2).le
  have J0 : 0 < Jc (nphi l mu) := by exact_mod_cast j0
  obtain ⟨S, r0, U, -⟩ := rr_ok hl I q1 q2 sm hL hV s0 hs
  have C1 := (I hl mu).one
  have k0 : ∀ x y : V, 0 ≤ res (fl (Jc (nphi l mu))) V x y := fun x y => fl_nonneg _ _
  have ks : (res (fl (Jc (nphi l mu))) V).IsSymm := by ext x y; exact fl_symm _ _
  have G2 : ∀ x y : V, Spin.G (nphi l mu) (res (phiK (Jc (nphi l mu)) (-2 - s)) V) x y = PhiFour.S2 (fun _ => 4 * l) (fun _ => mu) (res (fl (Jc (nphi l mu))) V + Matrix.diagonal (vv l mu s V)) x y := fun x y => by
    rw [res_below j0, G_S2 hl, Real.toNNReal_coe]; rfl
  have v0 := vv_nn (V := V) (mu := mu) hl s0
  have V0 : EntryNonneg (Matrix.diagonal (vv l mu s V)) := fun x y => by rw [Matrix.diagonal_apply]; split_ifs <;> [exact v0 x; exact le_rfl]
  set E : V → V → ℝ := fun x y => ∑ w, (rr l mu s V * RR l mu s V) x w * (rr l mu s V * RR l mu s V) y w * ∑ u, vv l mu s V u * RR l mu s V u w ^ 2 with hE
  have R0 := RR_nn hl I q1 q2 sm hL hV s0 hs
  have up : ∀ x y, PhiFour.S2 (fun _ => 4 * l) (fun _ => mu) (res (fl (Jc (nphi l mu))) V + Matrix.diagonal (vv l mu s V)) x y ≤ RR l mu s V x y := fun x y =>
    (PhiFour.comparison (lam := fun _ => 4 * l) (b := fun _ => mu) (fun _ => by positivity) k0 V0 (Matrix.isSymm_diagonal _) S).1 x y
  have lo : ∀ x y, RR l mu s V x y - 12 * l * E x y ≤ PhiFour.S2 (fun _ => 4 * l) (fun _ => mu) (res (fl (Jc (nphi l mu))) V + Matrix.diagonal (vv l mu s V)) x y := fun x y =>
    low_fin hl k0 ks v0 S rfl rfl x y
  set X := 1 + Real.log (1 + H) with hX
  have X1 : 1 ≤ X := le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg H)))
  -- the smeared error
  have er := err_fin (GG_nn (V := V) (mu := mu) hl) (GG_sy hl) v0 (F := fun x => Fc q (sP L x)) (p := fun x => pc q (sP L x)) (β := fun x : V => (((x : Z4) 3 : ℝ) ^ 2)⁻¹) (fun x => Fc_pos (sP3 hl hV l0 x)) (fun x => pc_pos (sP3 hl hV l0 x))
    (θ := 1 / 2) (B := Kq C q * (L : ℝ) ^ 2 / Jc (nphi l mu)) (Λ := s / Jc (nphi l mu) * (2 ^ 17 * C ^ 2 * X)) (by norm_num) (by norm_num) (by positivity)
    (fun y => (F2 hl I q1 q2 sm hL hV s0 y).trans (mul_le_mul_of_nonneg_right hs (Fc_pos (sP3 hl hV l0 y)).le)) (fun x => (F1 hl I q1 q2 sm hL hV s0 x).trans (mul_le_mul_of_nonneg_right hs (pc_pos (sP3 hl hV l0 x)).le))
    (F3 hl I q1 q2 sm hL hV) (fun w => ?_) (r := rr l mu s V) (R := RR l mu s V) rfl rfl (f := fun x => |f x|) (h := fun x => |h x|) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) c0 c0' hf hh
  · have sumw : ∑ w : V, pc q (sP L w) ^ 2 * (((w : Z4) 3 : ℝ) ^ 2)⁻¹ ≤ (L : ℝ) ^ 2 * M := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hM (by positivity))
      rw [Finset.mul_sum, ← Finset.sum_coe_sort V]
      refine Finset.sum_congr rfl fun w _ => ?_
      have w0 : (0 : ℝ) < (w : Z4) 3 := by exact_mod_cast (hV w w.2).1
      have e := Fpc (q := q) L0 (x := w) (hV w w.2).1
      rw [Fc_eq] at e
      change (((w : Z4) 3 / L : ℝ) ^ 2)⁻¹ * pc q (sP L w) * pc q (sP L w) = _ at e
      have : pc q (sP L w) ^ 2 * (((w : Z4) 3 : ℝ) ^ 2)⁻¹ = ((L : ℝ) ^ 2)⁻¹ * ((((w : Z4) 3 / L : ℝ) ^ 2)⁻¹ * pc q (sP L w) * pc q (sP L w)) := by field_simp
      rw [this, e]; field_simp
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ x, ∑ y, (Jc (nphi l mu) : ℝ) / (L : ℝ) ^ 6 * (12 * l) * (|f x| * |h y| * E x y) := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => by
          rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Jc (nphi l mu) : ℝ) / (L : ℝ) ^ 6), G2]
          have a : |PhiFour.S2 (fun _ => 4 * l) (fun _ => mu) (res (fl (Jc (nphi l mu))) V + Matrix.diagonal (vv l mu s V)) x y - RR l mu s V x y| ≤ 12 * l * E x y := by
            have a1 := up x y
            have a2 := lo x y
            rw [abs_le]; constructor <;> linarith
          have := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ |f x| * |h y| * ((Jc (nphi l mu) : ℝ) / (L : ℝ) ^ 6))
          linarith))
      _ = (Jc (nphi l mu) : ℝ) / (L : ℝ) ^ 6 * (12 * l) * ∑ x, ∑ y, |f x| * |h y| * E x y := by simp only [Finset.mul_sum]
      _ ≤ (Jc (nphi l mu) : ℝ) / (L : ℝ) ^ 6 * (12 * l) * (c * c' * (Kq C q * (L : ℝ) ^ 2 / Jc (nphi l mu)) ^ 2 * (s / Jc (nphi l mu) * (2 ^ 17 * C ^ 2 * X)) / (1 - 1 / 2) ^ 6 * ((L : ℝ) ^ 2 * M)) :=
          mul_le_mul_of_nonneg_left (er.trans (mul_le_mul_of_nonneg_left sumw (by positivity))) (by positivity)
      _ = 12 * 2 ^ 23 * (c * c' * Kq C q ^ 2 * C ^ 2 * s * M * (l / (Jc (nphi l mu) : ℝ) ^ 2 * X)) := by field_simp; ring
      _ ≤ 2 ^ 27 * (c * c' * Kq C q ^ 2 * C ^ 2 * s * M * (l / (Jc (nphi l mu) : ℝ) ^ 2 * X)) := by
          have M0 : 0 ≤ M := le_trans (Finset.sum_nonneg fun x hx => tm_nonneg q L (hV x hx).1) hM
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  · -- the bubble
    have F := fac hl (I hl mu) rfl (H := H) (sm.trans (min_le_left _ _)) (by have : 0 < 2 ^ 50 * C ^ 4 := by positivity
                                                                             exact (mul_one_div_cancel this.ne').le)
    have b := bub_low (mu := mu) hl (I hl mu) J0 (V := V) (H := H) (fun x hx => ⟨by have := (hV x hx).1; omega, (hV x hx).2⟩) (fun r hr r4 => ?_) w w.2
    · have h := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ s / Jc (nphi l mu))
      rw [Finset.mul_sum, ← Finset.sum_coe_sort V] at h
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) (h.trans (le_of_eq (by ring)))
      rw [← GG_gg hl]; unfold vv; field_simp
    · have H1 : 1 ≤ H := by have := hV w w.2; omega
      have rH : r ≤ H := by omega
      refine ⟨(F r hr rH).1, ?_⟩
      have P := ph_bound hl (I hl mu) rfl (L := H) (by
        have := mul_le_mul_of_nonneg_left (sm.trans (min_le_left _ _)) (by positivity : 0 ≤ 2 ^ 50 * C ^ 4)
        rw [mul_one_div_cancel (by positivity)] at this
        have p : 0 ≤ C ^ 4 * (l / (Jc (nphi l mu) : ℝ) ^ 2 * (1 + Real.log (1 + H)) ^ 2) := by positivity
        linarith) r hr rH
      have lr : 1 + Real.log (1 + r) ≤ X := by
        have : Real.log (1 + r) ≤ Real.log (1 + H) := Real.log_le_log (by positivity) (by linarith [show (r : ℝ) ≤ H by exact_mod_cast rH])
        linarith
      have t := mul_le_mul_of_nonneg_left (sm.trans (min_le_left _ _)) (by positivity : 0 ≤ 2 ^ 50 * C ^ 4)
      rw [mul_one_div_cancel (by positivity)] at t
      calc _ ≤ 2 ^ 25 * C ^ 4 * (l / (Jc (nphi l mu) : ℝ) ^ 2) * X * X := mul_le_mul_of_nonneg_right ((by linarith [P.2] : _ ≤ 2 ^ 25 * C ^ 4 * (l / (Jc (nphi l mu) : ℝ) ^ 2) * (1 + Real.log (1 + r))).trans (mul_le_mul_of_nonneg_left lr (by positivity))) (by linarith)
        _ = 2 ^ 50 * C ^ 4 * (l / (Jc (nphi l mu) : ℝ) ^ 2 * X ^ 2) / 2 ^ 25 := by ring
        _ ≤ _ := by rw [div_le_iff₀ (by norm_num)]; linarith
end one

/-- **The resolvent against the source of the smeared free covariance.** -/
theorem RR_cov {C α q q' : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) (a1 : 1 / 2 < α) (a2 : α ≤ 1) (q1 : 1 < q) (qq : q < q') (q2 : q' < 2) (qa : q' ≤ 1 + α)
    {ε δ R η : ℝ} (e0 : 0 < ε) (δ0 : 0 < δ) (R0 : 0 ≤ R) (η0 : 0 < η) : ∃ r κ0 L0 τ : ℝ, 0 < r ∧ 0 < κ0 ∧ 0 < τ ∧ ∀ {l mu s : ℝ} {L H : ℕ} {V : Finset Z4}, 0 < l → l / (Jc (nphi l mu) : ℝ) ^ 2 * (1 + Real.log (1 + H)) ^ 2 ≤ κ0 → L0 ≤ L →
      (∀ x ∈ V, 0 < x 3 ∧ x 3 ≤ H) → (∀ x : Z4, (∀ i, |(x i : ℝ)| ≤ r * L) → (L : ℝ) ≤ r * x 3 → x ∈ V) → 0 ≤ s → Kq C q * s ≤ 1 / 2 → |s - α * (1 - α)| ≤ τ →
      ∀ Y : E4, δ ≤ Y 3 → ‖Y‖ ≤ R → ∀ x : V, |∑ v, RR l mu s V x v * ((Jc (nphi l mu) : ℝ) / (L : ℝ) ^ 2 * Sc α ε (sP L v) Y) - Gc α ε (sP L x) Y| ≤ η * pc q (sP L x) := by
  have hα : -(1 / 2) < α := by linarith
  have C1 := (I one_pos 0).one
  have q22 : q < 2 := qq.trans q2
  obtain ⟨r, κ0, L0, r0, k0, H0⟩ := cmp0 I a1 a2 q1 qq q2 qa e0 δ0 R0 (by positivity : 0 < η / 4)
  obtain ⟨c, c0, hc⟩ := dq_low e0 R0
  obtain ⟨Cg, Cg0, hG⟩ := Gc_pc hα (R := R) c0 δ0
  have K0 := Kq_pos (C := C) q1 q22
  refine ⟨r, min κ0 (cq C q), max L0 (Kq C q), η / (4 * (Cg * Kq C q + 1)), r0, lt_min k0 (cq_pos q1 q22 C1), by positivity, ?_⟩
  intro l mu s L H V hl sm hL hV reg s0 hs hτ Y Y1 Y2 x
  have sm' := sm.trans (min_le_right _ _)
  have hL' := (le_max_right _ _).trans hL
  have l0 : (0 : ℝ) < L := K0.trans_le hL'
  have j0 := Jp (mu := mu) hl
  have U0 := H0 hl (sm.trans (min_le_left _ _)) ((le_max_left _ _).trans hL) hV reg Y Y1 Y2
  obtain ⟨-, -, Un, bd⟩ := rr_ok hl I q1 q22 sm' hL' hV s0 hs
  set w : V → ℝ := fun v => Gc α ε (sP L v) Y with hw
  have w1 : ∀ v : V, |w v| ≤ Cg * pc q (sP L v) := fun v => by
    have v0 := sP3 hl hV l0 v
    simp only [hw]
    rw [abs_of_nonneg (Gc_nn hα e0 v0 (δ0.trans_le Y1))]
    exact (hG ε _ Y e0 v0 Y1 ((le_abs_self _).trans ((norm_le_pi_norm Y 3).trans Y2)) (hc _ Y Y2)).trans (mul_le_mul_of_nonneg_left (pc_anti (qq.le.trans qa) v0).1 Cg0)
  set g : V → ℝ := fun v => (Jc (nphi l mu) : ℝ) / (L : ℝ) ^ 2 * Sc α ε (sP L v) Y with hg
  set N : V → ℝ := fun x => ∑ v, GG l mu V x v * ((Jc (nphi l mu) : ℝ) / ((v : Z4) 3 : ℝ) ^ 2 * w v) with hN
  have N1 : ∀ x : V, |N x| ≤ Cg * Kq C q * pc q (sP L x) := fun x => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h := mul_le_mul_of_nonneg_left (F3 hl I q1 q22 sm' hL' hV x) (by positivity : 0 ≤ (Jc (nphi l mu) : ℝ) / (L : ℝ) ^ 2 * Cg)
    rw [Finset.mul_sum] at h
    refine (Finset.sum_le_sum fun v _ => ?_).trans (h.trans (le_of_eq (by field_simp)))
    have v0 : (0 : ℝ) < (v : Z4) 3 := by exact_mod_cast (hV v v.2).1
    rw [abs_mul, abs_mul, abs_of_nonneg (GG_nn hl x v), abs_of_pos (by positivity : 0 < (Jc (nphi l mu) : ℝ) / ((v : Z4) 3 : ℝ) ^ 2), GG_sy hl x v]
    calc _ ≤ GG l mu V v x * ((Jc (nphi l mu) : ℝ) / ((v : Z4) 3 : ℝ) ^ 2 * (Cg * pc q (sP L v))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w1 v) (by positivity)) (GG_nn hl v x)
      _ = _ := by rw [Fc_eq]; unfold sP; field_simp
  -- the equation for `w`
  set A := GG l mu V * Matrix.diagonal (vv l mu s V) with hA
  have Ue : ∀ x : V, Ug l mu (Jc (nphi l mu)) V (lsr L (hY α ε Y)) x = ∑ v, GG l mu V x v * g v + α * (1 - α) * N x := fun x => by
    unfold Ug
    rw [← Finset.sum_coe_sort V, hN, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have v0 : (0 : ℝ) < (v : Z4) 3 := by exact_mod_cast (hV v v.2).1
    rw [← GG_gg hl]
    unfold lsr hY
    rw [ite_eq_left (hV v v.2).1]
    change _ * (((L : ℝ) ^ 2)⁻¹ * (Sc α ε (sP L v) Y + α * (1 - α) * (((v : Z4) 3 / L : ℝ) ^ 2)⁻¹ * w v)) = _
    simp only [hg]
    field_simp
  have Aw : ∀ x, ∑ v, A x v * w v = s * N x := fun x => by
    rw [hN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have : A x v = GG l mu V x v * vv l mu s V v := AA hl I q1 q22 sm' hL' hV s0 x v
    rw [this]; unfold vv; ring
  set e : V → ℝ := fun x => w x - s * N x - ∑ v, GG l mu V x v * g v with he
  have e1 : ∀ x : V, |e x| ≤ η / 2 * pc q (sP L x) := fun x => by
    have h1 := U0 x x.2
    change |_ - w x| ≤ _ * pc q (sP L x) at h1
    rw [Ue] at h1
    have p0 := (pc_pos (q := q) (sP3 hl hV l0 x)).le
    have h2 : |(s - α * (1 - α)) * N x| ≤ η / 4 * pc q (sP L x) := by
      rw [abs_mul]
      calc _ ≤ η / (4 * (Cg * Kq C q + 1)) * (Cg * Kq C q * pc q (sP L x)) := mul_le_mul hτ (N1 x) (abs_nonneg _) (by positivity)
        _ = η / 4 * pc q (sP L x) * (Cg * Kq C q / (Cg * Kq C q + 1)) := by field_simp
        _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have := abs_le.1 h1
    have := abs_le.1 h2
    simp only [he]
    rw [abs_le]; constructor <;> linarith
  have sol : ∀ x, w x = ∑ y, rr l mu s V x y * (∑ v, GG l mu V y v * g v + e y) := fun x => by
    have m : (1 - A).mulVec w = fun y => ∑ v, GG l mu V y v * g v + e y := by
      ext y
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      change w y - ∑ v, A y v * w v = _
      rw [Aw]; simp only [he]; ring
    have m2 : (rr l mu s V).mulVec ((1 - A).mulVec w) = w := by unfold rr; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ Un, Matrix.one_mulVec]
    rw [m] at m2
    exact (congrFun m2 x).symm
  have e2 : ∑ v, RR l mu s V x v * g v = ∑ y, rr l mu s V x y * ∑ z, GG l mu V y z * g z := by
    unfold RR
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have fin := bd (by positivity) e1 x
  change |∑ v, RR l mu s V x v * g v - w x| ≤ _
  rw [e2, sol x]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [sub_add_cancel_left, abs_neg]
  exact fin.trans (le_of_eq (by ring))

end FlatTriviality
