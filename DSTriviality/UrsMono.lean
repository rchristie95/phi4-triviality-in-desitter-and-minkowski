module

public import DSTriviality.UrsInd

/-!
# Signs and monotonicity of all Ursell functions of the Ising model

Let `Lq J W v = -∂_v log Ph J W`, a power series in `z` with polynomials in the source variables as coefficients.  Its coefficients are the numbers `(-1)^(k-1) U_{2k}`, up to positive factors.
`ursell_all`: they are not negative (Shlosman), and they increase with the couplings and with the volume (Camia, Jiang, Newman).
The proof is the induction of the erratum arXiv:2611.09151; the couplings are added one after the other, so no derivative in a coupling is needed.
-/

@[expose] public section

open Finset
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace DSTriviality.Urs

open Current (sg)

variable {V : Type} [Fintype V] [DecidableEq V]

local notation "Rr" => PowerSeries (MvPolynomial V ℂ)

lemma Dv_comm (u v : V) (f : Rr) : Dv u (Dv v f) = Dv v (Dv u f) := by
  ext1 n; rw [coeff_Dv, coeff_Dv, coeff_Dv, coeff_Dv]
  exact MvPolynomial.pderiv_comm _ _ _

lemma Dv_kmul (v : V) (a : ℂ) (f : Rr) : Dv v (kk a * f) = kk a * Dv v f := by rw [Dv_mul, Dv_kk, mul_zero, add_zero]

lemma Dv_X2 (v : V) (f : Rr) : Dv v (PowerSeries.X ^ 2 * f) = PowerSeries.X ^ 2 * Dv v f := by
  have : (PowerSeries.X ^ 2 : Rr) = -(iz * iz) := by rw [iz_sq, neg_neg]
  have z : Dv v (PowerSeries.X ^ 2 : Rr) = 0 := by
    ext1 n; rw [coeff_Dv, PowerSeries.coeff_X_pow]; split_ifs <;> simp
  rw [Dv_mul, z, mul_zero, add_zero]

/-! ### The inverse -/

lemma Ph_inv (J : V → V → ℝ) (W : Finset V) : ∃ Y : Rr, Ph J W * Y = 1 := by
  have h : (((br0 J W fun _ => 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (br0_pos J W).ne'
  refine ⟨PowerSeries.invOfUnit (Ph J W) (Units.map (MvPolynomial.C : ℂ →+* MvPolynomial V ℂ).toMonoidHom (Units.mk0 _ h)), PowerSeries.mul_invOfUnit _ _ ?_⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact c0_br J W _

/-- The inverse of the generating function. -/
noncomputable def Iv (J : V → V → ℝ) (W : Finset V) : Rr := (Ph_inv J W).choose

lemma Ph_Iv (J : V → V → ℝ) (W : Finset V) : Ph J W * Iv J W = 1 := (Ph_inv J W).choose_spec

/-- `-∂_v log Ph`. -/
noncomputable def Lq (J : V → V → ℝ) (W : Finset V) (v : V) : Rr := -(Dv v (Ph J W)) * Iv J W

variable (J : V → V → ℝ) (W : Finset V)

lemma Dv_Ph (v : V) : Dv v (Ph J W) = -(Ph J W * Lq J W v) := by
  unfold Lq; linear_combination (-(Dv v (Ph J W))) * Ph_Iv J W

lemma Lq_eq {v : V} {g : Rr} (h : Dv v (Ph J W) = -(Ph J W * g)) : Lq J W v = g := by
  unfold Lq; rw [h]; linear_combination g * Ph_Iv J W

lemma Dv_Iv (v : V) : Dv v (Iv J W) = Iv J W * Lq J W v := by
  have h := congrArg (Dv v) (Ph_Iv J W)
  rw [Dv_mul, Derivation.map_one_eq_zero, Dv_Ph] at h
  linear_combination Iv J W * h + (-(Dv v (Iv J W)) + Iv J W * Lq J W v) * Ph_Iv J W

variable {J W}

lemma Lq_in {v : V} (hv : v ∈ W) : Lq J W v = -(iz * (br J W (fun s => sg (s v)) * Iv J W)) := by
  unfold Lq Ph; rw [Dv_br, ite_eq_left hv]; simp only [one_mul]; ring

lemma Lq_out {v : V} (hv : v ∉ W) : Lq J W v = 0 := by
  unfold Lq Ph; rw [Dv_br, ite_eq_right hv, neg_zero, zero_mul]

lemma iz_c0 (f : Rr) : PowerSeries.coeff 0 (iz * f) = 0 := by unfold iz; rw [mul_assoc, coeff_kk, PowerSeries.coeff_zero_X_mul, mul_zero]
lemma iz_c1 (f : Rr) (n : ℕ) : PowerSeries.coeff (n + 1) (iz * f) = MvPolynomial.C Complex.I * PowerSeries.coeff n f := by unfold iz; rw [mul_assoc, coeff_kk, PowerSeries.coeff_succ_X_mul]

lemma c0_mul (f g : Rr) : PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by simp [PowerSeries.coeff_mul]

lemma Lq_c0 (v : V) : PowerSeries.coeff 0 (Lq J W v) = 0 := by
  by_cases hv : v ∈ W
  · rw [Lq_in hv, map_neg, iz_c0, neg_zero]
  · rw [Lq_out hv, map_zero]

lemma Lq_c1 (v : V) : PowerSeries.coeff 1 (Lq J W v) = 0 := by
  by_cases hv : v ∈ W
  · rw [Lq_in hv, map_neg, iz_c1, c0_mul, c0_br, br0_odd]; simp
  · rw [Lq_out hv, map_zero]

lemma ep_Lq (v : V) : ep (Lq J W v) = 0 := by
  by_cases hv : v ∈ W
  · rw [Lq_in hv, map_neg, map_mul, map_mul, ep_br, br0_odd]; simp
  · rw [Lq_out hv, map_zero]

lemma ep_Iv : ep (Iv J W) = PowerSeries.C (((br0 J W fun _ => 1)⁻¹ : ℝ) : ℂ) := by
  have h := congrArg ep (Ph_Iv J W)
  have k : (PowerSeries.C (((br0 J W fun _ => 1)⁻¹ : ℝ) : ℂ) : PowerSeries ℂ) * PowerSeries.C (((br0 J W fun _ => 1) : ℝ) : ℂ) = 1 := by
    rw [← map_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ (br0_pos J W).ne', Complex.ofReal_one, map_one]
  unfold Ph at h
  rw [map_mul, ep_br, map_one] at h
  linear_combination (PowerSeries.C (((br0 J W fun _ => 1)⁻¹ : ℝ) : ℂ)) * h - ep (Iv J W) * k

/-! ### The ratios -/

/-- `Ph(W \ U)² / Ph(W)²`. -/
noncomputable def Qr (J : V → V → ℝ) (W U : Finset V) : Rr := Ph J (W \ U) ^ 2 * Iv J W ^ 2

lemma Dv_Qr (U : Finset V) (v : V) : Dv v (Qr J W U) = Qr J W U * (2 * (Lq J W v - Lq J (W \ U) v)) := by
  unfold Qr
  rw [sq, sq, Dv_mul, Dv_mul, Dv_mul, Dv_Iv, Dv_Ph]; ring

lemma C_nonneg {a : ℝ} (h : 0 ≤ a) (k : ℕ) : 0 ≤ PowerSeries.coeff k (PowerSeries.C (a : ℂ) : PowerSeries ℂ) := by
  rw [PowerSeries.coeff_C]; split_ifs <;> [exact Complex.zero_le_real.2 h; exact le_rfl]

lemma two_kk : (2 : Rr) = kk ((2 : ℝ) : ℂ) := by rw [Complex.ofReal_ofNat, kk2]

lemma Qr_T {n : ℕ} (U : Finset V) (h : ∀ v, Tn n (Lq J W v - Lq J (W \ U) v)) : Tn n (Qr J W U) := by
  refine Tn.of_log (g := fun v => 2 * (Lq J W v - Lq J (W \ U) v)) (Dv_Qr U) (fun v => ?_) (fun v => ?_) fun k => ?_
  · rw [two_kk]; exact (h v).kk zero_le_two
  · rw [c0_mul, map_sub, Lq_c0, Lq_c0, sub_zero, mul_zero]
  · unfold Qr Ph
    rw [map_mul, map_pow, map_pow, ep_br, ep_Iv, ← map_pow, ← map_pow, ← map_mul, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    exact C_nonneg (by positivity) k

/-- The second derivatives. -/
lemma D2 (J0 : ∀ x y, 0 ≤ J x y) {u w : V} (hu : u ∈ W) (hw : w ∈ W) : ∃ c : Finset V → ℝ, (∀ U, 0 ≤ c U) ∧ Dv w (Lq J W u) = PowerSeries.X ^ 2 * ∑ U : Finset V, kk ((c U : ℝ) : ℂ) * Qr J W U ∧
    PowerSeries.X ^ 2 * (br J W (fun s => sg (s u) * sg (s w)) * Iv J W) = Dv w (Lq J W u) - Lq J W u * Lq J W w := by
  obtain ⟨c, c0, hc⟩ := star J0 hu hw
  have e1 : Dv w (Lq J W u) = PowerSeries.X ^ 2 * (br J W (fun s => sg (s u) * sg (s w)) * Iv J W) + Lq J W u * Lq J W w := by
    have h : Dv w (Lq J W u) = Dv w (-(iz * (br J W (fun s => sg (s u)) * Iv J W))) := by rw [Lq_in hu]
    have z : Dv w (iz : Rr) = 0 := by
      unfold iz; rw [Dv_kmul]
      have : Dv w (PowerSeries.X : Rr) = 0 := by ext1 n; rw [coeff_Dv, PowerSeries.coeff_X]; split_ifs <;> simp
      rw [this, mul_zero]
    rw [h, map_neg, Dv_mul, Dv_mul, z, Dv_Iv, Dv_br, ite_eq_left hw]
    have e := Lq_in (J := J) hu
    linear_combination (-(br J W (fun s => sg (s u) * sg (s w)) * Iv J W)) * iz_sq (V := V) - (Lq J W w) * e
  refine ⟨c, c0, ?_, by rw [e1]; ring⟩
  have s : ∑ U : Finset V, kk ((c U : ℝ) : ℂ) * Qr J W U = (∑ U : Finset V, kk ((c U : ℝ) : ℂ) * Ph J (W \ U) ^ 2) * Iv J W ^ 2 := by
    rw [sum_mul]; exact sum_congr rfl fun U _ => by unfold Qr; ring
  rw [s, ← hc, e1, Lq_in hu, Lq_in hw]
  linear_combination (br J W (fun s => sg (s u)) * Iv J W * (br J W (fun s => sg (s w)) * Iv J W)) * iz_sq (V := V) - (PowerSeries.X ^ 2 * (br J W (fun s => sg (s u) * sg (s w)) * Iv J W)) * Ph_Iv J W

/-- **Signs**, two degrees higher. -/
lemma sgn_step {n : ℕ} (J0 : ∀ x y, 0 ≤ J x y) (h : ∀ U v, Tn n (Lq J W v - Lq J (W \ U) v)) (v : V) : Tn (n + 2) (Lq J W v) := by
  refine .of_Dv (ep_Lq v) fun w => ?_
  by_cases hv : v ∈ W
  · by_cases hw : w ∈ W
    · obtain ⟨c, c0, e, -⟩ := D2 J0 hv hw
      rw [e, mul_comm]
      refine Tn.gain (.sum _ fun U _ => (Qr_T U (h U)).kk (c0 U)) (fun k _ => ?_) (by rw [PowerSeries.coeff_X_pow]; simp) (by rw [PowerSeries.coeff_X_pow]; simp)
      rw [PowerSeries.coeff_X_pow]; split_ifs
      · simpa using Nn0.C (V := V) zero_le_one
      · exact .zero
    · have : Dv w (Lq J W v) = Lq J W v * Lq J W w := by
        have k := Dv_comm w v (Ph J W)
        have a : Dv w (Ph J W) = 0 := by rw [Dv_Ph, Lq_out hw, mul_zero, neg_zero]
        have b : Dv w (Iv J W) = 0 := by rw [Dv_Iv, Lq_out hw, mul_zero]
        rw [a, map_zero] at k
        have : Dv w (Lq J W v) = 0 := by unfold Lq; rw [Dv_mul, b, map_neg, k, neg_zero, mul_zero, mul_zero, add_zero]
        rw [this, Lq_out hw, mul_zero]
      rw [this, Lq_out hw, mul_zero]; exact .zero _
  · rw [Lq_out hv, map_zero]; exact .zero _

/-! ### The two-point function in the source -/

/-- `⟨σ_x σ_y⟩` in the source. -/
noncomputable def S2 (J : V → V → ℝ) (W : Finset V) (x y : V) : Rr := br J W (fun s => sg (s x) * sg (s y)) * Iv J W

lemma X2_cancel {f g : Rr} (h : PowerSeries.X ^ 2 * f = PowerSeries.X ^ 2 * g) : f = g :=
  mul_left_cancel₀ (pow_ne_zero 2 PowerSeries.X_ne_zero) h

lemma S2_step {n : ℕ} (J0 : ∀ x y, 0 ≤ J x y) (h : ∀ U v, Tn n (Lq J W v - Lq J (W \ U) v)) (hs : ∀ U v, Tn (n + 2) (Lq J (W \ U) v)) {x y : V} (hx : x ∈ W) (hy : y ∈ W) (w : V) : Tn (n + 2) (-(Dv w (S2 J W x y))) := by
  by_cases hw : w ∈ W
  · obtain ⟨c, c0, c1, c2⟩ := D2 J0 hx hy
    obtain ⟨a, a0, a1, -⟩ := D2 J0 hx hw
    obtain ⟨b, b0, b1, -⟩ := D2 J0 hy hw
    have sy : Dv y (Lq J W x) = Dv x (Lq J W y) := by
      have k := Dv_comm y x (Ph J W)
      unfold Lq; rw [Dv_mul, Dv_mul, Dv_Iv, Dv_Iv, map_neg, map_neg, k, Dv_Ph, Dv_Ph]; ring
    have d : ∀ (e : Finset V → ℝ) (v : V), Dv v (∑ U : Finset V, kk ((e U : ℝ) : ℂ) * Qr J W U) = 2 * (∑ U : Finset V, kk ((e U : ℝ) : ℂ) * Qr J W U) * Lq J W v - 2 * ∑ U : Finset V, kk ((e U : ℝ) : ℂ) * (Qr J W U * Lq J (W \ U) v) := fun e v => by
      rw [map_sum, mul_sum, mul_sum, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun U _ => by rw [Dv_kmul, Dv_Qr]; ring
    have e1 : Dv w (Dv y (Lq J W x)) = PowerSeries.X ^ 2 * Dv y (∑ U : Finset V, kk ((a U : ℝ) : ℂ) * Qr J W U) := by rw [Dv_comm, a1, Dv_X2]
    have e2 : Dv w (Dv y (Lq J W x)) = PowerSeries.X ^ 2 * Dv x (∑ U : Finset V, kk ((b U : ℝ) : ℂ) * Qr J W U) := by rw [sy, Dv_comm, b1, Dv_X2]
    rw [d] at e1 e2
    have e3 := congrArg (Dv w) c2
    rw [Dv_X2, map_sub, Dv_mul w (Lq J W x) (Lq J W y), a1, b1] at e3
    have key : -(Dv w (S2 J W x y)) = ∑ U : Finset V, kk ((a U : ℝ) : ℂ) * (Qr J W U * Lq J (W \ U) y) + ∑ U : Finset V, kk ((b U : ℝ) : ℂ) * (Qr J W U * Lq J (W \ U) x) := by
      refine X2_cancel (kk_inj (two_ne_zero (α := ℝ)) ?_)
      rw [← two_kk]; unfold S2
      linear_combination (-2) * e3 - e1 - e2
    rw [key]
    have t : ∀ (e : Finset V → ℝ) (v : V), (∀ U, 0 ≤ e U) → Tn (n + 2) (∑ U : Finset V, kk ((e U : ℝ) : ℂ) * (Qr J W U * Lq J (W \ U) v)) := fun e v he =>
      .sum _ fun U _ => (Tn.gain (Qr_T U (h U)) (hs U v) (Lq_c0 v) (Lq_c1 v)).kk (he U)
    exact (t a y a0).add (t b x b0)
  · have : Dv w (S2 J W x y) = 0 := by
      unfold S2; rw [Dv_mul, Dv_Iv, Lq_out hw, Dv_br, ite_eq_right hw]; ring
    rw [this, neg_zero]; exact .zero _

/-! ### One more coupling -/

/-- Add `δ` to the coupling from `x` to `y`. -/
def addJ (J : V → V → ℝ) (x y : V) (δ : ℝ) (a b : V) : ℝ := J a b + if a = x ∧ b = y then δ else 0

lemma wt_add {x y : V} (hx : x ∈ W) (hy : y ∈ W) (δ : ℝ) (s : V → ZMod 2) : wt (addJ J x y δ) W s = wt J W s * (Real.cosh δ + Real.sinh δ * (sg (s x) * sg (s y))) := by
  have e : Real.cosh δ + Real.sinh δ * (sg (s x) * sg (s y)) = Real.exp (δ * (sg (s x) * sg (s y))) := by rw [exp_ss]; ring
  rw [e]; unfold wt; rw [← Real.exp_add]
  congr 1
  unfold addJ
  simp only [add_mul, sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem x hx fun a _ ha => sum_eq_zero fun b _ => by simp [ha], sum_eq_single_of_mem y hy fun b _ hb => by simp [hb]]
  simp

lemma edge_step {n : ℕ} (J0 : ∀ x y, 0 ≤ J x y) {x y : V} (hx : x ∈ W) (hy : y ∈ W) {δ : ℝ} (δ0 : 0 ≤ δ) (hS : ∀ w, Tn n (-(Dv w (S2 J W x y)))) (v : V) : Tn n (Lq (addJ J x y δ) W v - Lq J W v) := by
  set z0 := br0 J W fun _ => 1
  set s0 := br0 J W fun s => sg (s x) * sg (s y)
  have z0p : 0 < z0 := br0_pos J W
  have s0p : 0 ≤ s0 := by
    have : Cn W fun s => (sg (s x) * sg (s y)) * wt J W s := ((Cn.coord hx).mul (Cn.coord hy)).mul (wt_cn J0 W)
    exact this.sum_nonneg
  set H : Rr := kk ((s0 * z0⁻¹ : ℝ) : ℂ) - S2 J W x y with hH
  have DH : ∀ w, Dv w H = -(Dv w (S2 J W x y)) := fun w => by rw [hH, map_sub, Dv_kk, zero_sub]
  have TH : Tn n H := by
    refine .of_Dv ?_ fun w => by rw [DH]; exact hS w
    rw [hH, map_sub, ep_kk]; unfold S2; rw [map_mul, ep_br, ep_Iv, ← map_mul, ← Complex.ofReal_mul, sub_self]
  have H0 : PowerSeries.coeff 0 H = 0 := by
    have i0 : PowerSeries.coeff 0 (Iv J W) = MvPolynomial.C ((z0⁻¹ : ℝ) : ℂ) := by
      have h := congrArg (PowerSeries.coeff 0) (Ph_Iv J W)
      unfold Ph at h
      rw [c0_mul, c0_br] at h
      have k : (MvPolynomial.C ((z0⁻¹ : ℝ) : ℂ) : MvPolynomial V ℂ) * MvPolynomial.C ((z0 : ℝ) : ℂ) = 1 := by rw [← map_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ z0p.ne', Complex.ofReal_one, map_one]
      have h1 : (PowerSeries.coeff 0 (1 : Rr)) = 1 := by simp
      rw [h1] at h
      linear_combination (MvPolynomial.C ((z0⁻¹ : ℝ) : ℂ)) * h - (PowerSeries.coeff 0 (Iv J W)) * k
    rw [hH, map_sub]; unfold S2
    rw [c0_mul, c0_br, i0, ← map_mul, ← Complex.ofReal_mul]
    have : PowerSeries.coeff 0 (kk ((s0 * z0⁻¹ : ℝ) : ℂ) : Rr) = MvPolynomial.C ((s0 * z0⁻¹ : ℝ) : ℂ) := by
      have := coeff_kk (V := V) ((s0 * z0⁻¹ : ℝ) : ℂ) 1 0
      rw [mul_one] at this; rw [this]; simp
    rw [this, sub_self]
  set ch := Real.cosh δ
  set sh := Real.sinh δ
  have ch0 : 0 < ch := Real.cosh_pos δ
  have sh0 : 0 ≤ sh := Real.sinh_nonneg_iff.2 δ0
  set G : Rr := kk (ch : ℂ) + kk (sh : ℂ) * S2 J W x y with hG
  have eP : Ph (addJ J x y δ) W = Ph J W * G := by
    have : Ph (addJ J x y δ) W = kk (ch : ℂ) * Ph J W + kk (sh : ℂ) * br J W fun s => sg (s x) * sg (s y) := by
      unfold Ph br
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [wt_add hx hy]
      have : (((1 : ℝ) * (wt J W s * (ch + sh * (sg (s x) * sg (s y)))) : ℝ) : ℂ) = (ch : ℂ) * ((1 * wt J W s : ℝ) : ℂ) + (sh : ℂ) * ((sg (s x) * sg (s y) * wt J W s : ℝ) : ℂ) := by push_cast; ring
      rw [this, map_add, map_mul, map_mul]; ring
    rw [this, hG]; unfold S2
    linear_combination (-(kk (sh : ℂ) * br J W fun s => sg (s x) * sg (s y))) * Ph_Iv J W
  set Y : Rr := Ph J W * Iv (addJ J x y δ) W with hY
  have GY : G * Y = 1 := by rw [← Ph_Iv (addJ J x y δ) W, eP, hY]; ring
  set g0 : ℝ := ch + sh * (s0 * z0⁻¹) with hg0
  have g0p : 0 < g0 := by positivity
  have eG : G = kk (g0 : ℂ) - kk (sh : ℂ) * H := by
    rw [hG, hH, hg0, Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul]; ring
  have TY : Tn n Y := by
    refine Tn.of_inv (a := g0⁻¹) (b := g0⁻¹ * sh) (inv_nonneg.2 g0p.le) (by positivity) ?_ TH H0
    have i : (kk ((g0⁻¹ : ℝ) : ℂ) : Rr) * kk (g0 : ℂ) = 1 := by rw [← map_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ g0p.ne', Complex.ofReal_one, map_one]
    rw [eG] at GY
    rw [Complex.ofReal_mul, map_mul]
    linear_combination (kk ((g0⁻¹ : ℝ) : ℂ)) * GY - Y * i
  have eL : Lq (addJ J x y δ) W v - Lq J W v = kk (sh : ℂ) * (Dv v H * Y) := by
    refine sub_eq_of_eq_add (Lq_eq _ _ ?_)
    have : Dv v G = -(kk (sh : ℂ) * Dv v H) := by rw [eG, map_sub, Dv_kk, Dv_kmul, zero_sub]
    rw [eP, Dv_mul, this, Dv_Ph]
    linear_combination (Ph J W * kk (sh : ℂ) * Dv v H) * GY
  rw [eL]
  exact (Tn.mul (by rw [DH]; exact hS v) TY).kk sh0

/-! ### Two separate parts -/

lemma Lq_cut {B T : Finset V} (h : B ⊆ T) (v : V) : Lq (cutJ J B) T v = Lq J B v + Lq J (T \ B) v := by
  have N0 : (kk ((Nn V : ℝ) : ℂ) : Rr) = (Fintype.card (V → ZMod 2) : Rr) := by unfold Nn; rw [Complex.ofReal_natCast, map_natCast]
  have e : kk ((Nn V : ℝ) : ℂ) * Ph (cutJ J B) T = Ph J B * Ph J (T \ B) := by
    have f := factor (B := B) (f := fun s => (kk ((1 * wt J B s : ℝ) : ℂ) * Ex (src B s) : Rr)) (g := fun s => kk ((1 * wt J (T \ B) s : ℝ) : ℂ) * Ex (src (T \ B) s))
      (fun s t e => by dsimp only; rw [wt_dep J B s t e, src_dep B s t e])
      (fun s t e => by
        have k : T \ B ⊆ Bᶜ := fun x hx => mem_compl.2 (mem_sdiff.1 hx).2
        dsimp only; rw [(wt_dep J (T \ B)).mono k s t e, (src_dep (T \ B)).mono k s t e])
    rw [N0]; unfold Ph br
    rw [← f]
    refine congrArg _ (sum_congr rfl fun s _ => ?_)
    have : src T s = src B s + src (T \ B) s := by unfold src; rw [add_comm, sum_sdiff h]
    rw [wt_cut J h, this, Ex_add]; simp only [one_mul, Complex.ofReal_mul, map_mul]; ring
  refine Lq_eq _ _ (kk_inj (Nn_pos (V := V)).ne' ?_)
  rw [← Dv_kmul, e, Dv_mul, Dv_Ph, Dv_Ph]
  linear_combination (Lq J B v + Lq J (T \ B) v) * e

lemma Lq_congr {J J' : V → V → ℝ} (h : ∀ x ∈ W, ∀ y ∈ W, J x y = J' x y) : Lq J W = Lq J' W := by
  have w : wt J W = wt J' W := funext fun s => by unfold wt; congr 1; exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [h x hx y hy]
  have p : Ph J W = Ph J' W := by unfold Ph br; rw [w]
  ext1 v
  exact Lq_eq _ _ (by rw [p]; exact Dv_Ph _ _ _)

/-- **Monotonicity in the couplings**, two degrees higher. -/
lemma mono_step {n : ℕ} (h : ∀ J : V → V → ℝ, (∀ x y, 0 ≤ J x y) → ∀ W U v, Tn n (Lq J W v - Lq J (W \ U) v)) {J' : V → V → ℝ} (J0 : ∀ x y, 0 ≤ J x y) (hJ : ∀ x y, J x y ≤ J' x y) (W : Finset V) (v : V) :
    Tn (n + 2) (Lq J' W v - Lq J W v) := by
  let Jt : Finset (V × V) → V → V → ℝ := fun t a b => if (a, b) ∈ t then J' a b else J a b
  have J00 : ∀ t x y, 0 ≤ Jt t x y := fun t x y => by dsimp only [Jt]; split_ifs <;> [exact (J0 x y).trans (hJ x y); exact J0 x y]
  have k : ∀ t, Tn (n + 2) (Lq (Jt t) W v - Lq J W v) := fun t => by
    induction t using Finset.induction_on with
    | empty => rw [Lq_congr (J := Jt ∅) (J' := J) fun x _ y _ => by simp [Jt], sub_self]; exact .zero _
    | insert p t hp ih =>
      obtain ⟨x, y⟩ := p
      have e : Jt (insert (x, y) t) = addJ (Jt t) x y (J' x y - J x y) := by
        ext a b; simp only [Jt, addJ, mem_insert, Prod.mk.injEq]
        by_cases c : a = x ∧ b = y
        · obtain ⟨rfl, rfl⟩ := c; simp [hp]
        · simp [c]
      have s : Tn (n + 2) (Lq (Jt (insert (x, y) t)) W v - Lq (Jt t) W v) := by
        by_cases c : x ∈ W ∧ y ∈ W
        · rw [e]
          exact edge_step (J00 t) c.1 c.2 (sub_nonneg.2 (hJ x y)) (S2_step (J00 t) (fun U v => h _ (J00 t) W U v) (fun U v => sgn_step (J00 t) (fun U' v => h _ (J00 t) _ U' v) v) c.1 c.2) v
        · rw [Lq_congr (J := Jt (insert (x, y) t)) (J' := Jt t) fun a ha b hb => ?_, sub_self]; · exact .zero _
          have : ¬(a = x ∧ b = y) := fun q => c ⟨q.1 ▸ ha, q.2 ▸ hb⟩
          simp only [Jt, mem_insert, Prod.mk.injEq, this, false_or]
      have := s.add ih
      rwa [sub_add_sub_cancel] at this
  have := k univ
  rwa [Lq_congr (J := Jt univ) (J' := J') fun x _ y _ => by simp [Jt]] at this

/-- Monotonicity in the volume, two degrees higher. -/
lemma vol_step {n : ℕ} (h : ∀ J : V → V → ℝ, (∀ x y, 0 ≤ J x y) → ∀ W U v, Tn n (Lq J W v - Lq J (W \ U) v)) (J0 : ∀ x y, 0 ≤ J x y) (W U : Finset V) (v : V) : Tn (n + 2) (Lq J W v - Lq J (W \ U) v) := by
  have c0 : ∀ x y, 0 ≤ cutJ J (W \ U) x y := fun x y => by unfold cutJ; split_ifs <;> [exact J0 x y; exact le_rfl]
  have c1 : ∀ x y, cutJ J (W \ U) x y ≤ J x y := fun x y => by unfold cutJ; split_ifs <;> [exact le_rfl; exact J0 x y]
  have a := mono_step h c0 c1 W v
  rw [Lq_cut sdiff_subset] at a
  have b := sgn_step (W := W \ (W \ U)) J0 (fun U' v => h J J0 _ U' v) v
  have e : Lq J W v - Lq J (W \ U) v = Lq J W v - (Lq J (W \ U) v + Lq J (W \ (W \ U)) v) + Lq J (W \ (W \ U)) v := by ring
  rw [e]; exact a.add b

lemma T1 {f : Rr} (h0 : PowerSeries.coeff 0 f = 0) (h1 : PowerSeries.coeff 1 f = 0) : Tn 1 f := fun k hk => by
  interval_cases k <;> [rw [h0]; rw [h1]] <;> exact .zero

lemma vol_all (n : ℕ) : ∀ J : V → V → ℝ, (∀ x y, 0 ≤ J x y) → ∀ W U v, Tn (2 * n + 1) (Lq J W v - Lq J (W \ U) v) := by
  induction n with
  | zero => exact fun J _ W U v => T1 (by rw [map_sub, Lq_c0, Lq_c0, sub_zero]) (by rw [map_sub, Lq_c1, Lq_c1, sub_zero])
  | succ n ih => exact fun J J0 W U v => vol_step ih J0 W U v

/-- **Signs and monotonicity of all Ursell functions.** -/
theorem ursell_all (n : ℕ) {J J' : V → V → ℝ} (J0 : ∀ x y, 0 ≤ J x y) (hJ : ∀ x y, J x y ≤ J' x y) (W : Finset V) (v : V) :
    Nn0 (PowerSeries.coeff n (Lq J W v)) ∧ Nn0 (PowerSeries.coeff n (Lq J' W v - Lq J W v)) :=
  ⟨sgn_step (n := 2 * n + 1) J0 (fun U v => vol_all n J J0 W U v) v n (by omega), mono_step (n := 2 * n + 1) (vol_all n) J0 hJ W v n (by omega)⟩

end DSTriviality.Urs
