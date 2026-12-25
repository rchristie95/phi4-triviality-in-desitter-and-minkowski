module

public import DSTriviality.MomChoose
public import DSTriviality.MomSup
public import DSTriviality.PointLim
public import DSTriviality.FlatPt

/-!
# The critical two-point function at weak coupling, point by point, with three logarithms

With `e = l/J_c²`, `L → ∞` and `e² (1 + log(1 + L))³ → 0`: `J_c S(x) L² → 1/(4π²|u|²)` when `x/L → u ≠ 0` (`mom_pt`).

* `th_low`: at the coupling of `choose_J`, `J θ(k/L)` is at least `1` up to a small error, from the flow in the coupling.  The infrared bound (`ir_axis`) gives the other inequality.
* So the block sums below criticality converge to those of the free field (`scale_lim`).  They are lower bounds at the critical coupling, and `sup_lim` is the upper bound.
* `flat_pt3`: the statement for all distances up to `H`, with one constant.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Mom

open Src _root_.FlatTriviality
open Flat hiding ph
open GS hiding bl
open Exit hiding gg
open Current (Z4 zb mem_zb nrm nrm_zero nrm_pos le_nrm)
open Spin (Law gV)

/-- The constant of the error. -/
noncomputable def ck (C k : ℝ) : ℝ := 13824 * (240024 * C ^ 2) ^ 2 * k ^ 2 + 20736 * (240024 * C ^ 2) ^ 2 + 3456 * (240024 * C ^ 2) * C

lemma log_A {L : ℕ} (L1 : 1 ≤ L) {A : ℝ} (hA : A = (1 + Real.log (1 + L)) * (L : ℝ) ^ 2) :
    1 ≤ A ∧ 1 + Real.log (1 + A) ≤ 3 * (1 + Real.log (1 + L)) ∧ Real.log (1 + 8 * A) ≤ 3 * (1 + Real.log (1 + L)) := by
  have l1 : (1 : ℝ) ≤ L := by exact_mod_cast L1
  have g0 : 0 ≤ Real.log (1 + L) := Real.log_nonneg (by linarith)
  have g1 : Real.log (1 + L) ≤ L := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + L by linarith); linarith
  have A1 : 1 ≤ A := by rw [hA]; nlinarith [one_le_pow₀ (n := 2) l1, mul_nonneg g0 (sq_nonneg (L : ℝ))]
  have up : 1 + A ≤ (1 + L) ^ 3 := by rw [hA]; nlinarith [mul_le_mul_of_nonneg_right g1 (sq_nonneg (L : ℝ))]
  have a : Real.log (1 + A) ≤ 3 * Real.log (1 + L) := by
    have := Real.log_le_log (by linarith) up
    rwa [Real.log_pow] at this
  refine ⟨A1, by linarith, ?_⟩
  have b : Real.log (1 + 8 * A) ≤ Real.log 8 + Real.log (1 + A) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]; exact Real.log_le_log (by linarith) (by linarith)
  have c : Real.log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith
  linarith

/-- **The lower bound at the momentum `k/L`.** -/
theorem th_low {l mu : ℝ} (hl : 0 < l) {C : ℝ} (I : IR l mu (Jc (nphi l mu)) C) {J : ℝ≥0} (h1 : J < Jc (nphi l mu)) (h2 : Jc (nphi l mu) < 2 * J) {L : ℕ} (L1 : 1 ≤ L)
    (hA : J * Xi (nphi l mu) J = (1 + Real.log (1 + L)) * (L : ℝ) ^ 2) {k : ℝ} (k0 : 0 < k) (hk : k ^ 2 / 2 ≤ (L : ℝ) ^ 2 * (2 * (1 - Real.cos ((L : ℝ)⁻¹ * k))))
    (s1 : 24 * (240024 * C ^ 2) * (l / (Jc (nphi l mu) : ℝ) ^ 2 * (1 + Real.log (1 + L))) ≤ 1) (s2 : ck C k * ((l / (Jc (nphi l mu) : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + L)) ^ 3) ≤ 1) :
    1 ≤ J * Th (fun x => (SS (nphi l mu) J x).toReal) ((L : ℝ)⁻¹ * k) * (1 + 2 / (k ^ 2 * (1 + Real.log (1 + L))) + ck C k * ((l / (Jc (nphi l mu) : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + L)) ^ 3)) := by
  have hρ := nphi_law (mu := mu) hl
  have hL : LiebLaw (nphi l mu) := lieb_phi hl mu
  have hs := lt_Jc hρ hL (fin_phi hl mu) (bdd_phi hl mu) h1
  set j : ℝ := ((Jc (nphi l mu) : ℝ≥0) : ℝ) with hj
  have j0 : 0 < j := by have := Jc_pos hρ hL (fin_phi hl mu) (bdd_phi hl mu); exact_mod_cast this
  have h2' : j < 2 * J := by rw [hj]; exact_mod_cast h2
  have h1' : (J : ℝ) < j := by rw [hj]; exact_mod_cast h1
  have J0 : (0 : ℝ) < J := by linarith
  have C1 := I.one
  have L0 : (0 : ℝ) < L := by exact_mod_cast L1
  obtain ⟨A1, lA, lA8⟩ := log_A L1 (A := (1 + Real.log (1 + L)) * (L : ℝ) ^ 2) rfl
  have Λ1 : 1 ≤ 1 + Real.log (1 + (L : ℝ)) := by have := Real.log_nonneg (show 1 ≤ 1 + (L : ℝ) by linarith); linarith
  set Λ := 1 + Real.log (1 + (L : ℝ)) with hΛ
  set X := Xi (nphi l mu) J with hX
  have X0 : 0 < X := by
    by_contra n
    have := mul_nonpos_of_nonneg_of_nonpos J0.le (not_lt.1 n)
    linarith
  set b := 240024 * C ^ 2 with hb
  have b0 : 0 < b := by positivity
  set e := l / j ^ 2 with he
  have e0 : 0 < e := by positivity
  have le : l = e * j ^ 2 := by rw [he]; field_simp
  set γ := 2 * (1 - Real.cos ((L : ℝ)⁻¹ * k)) with hγ
  have γ0 : 0 < γ := by
    have : 0 < (L : ℝ) ^ 2 * γ := lt_of_lt_of_le (by positivity) hk
    exact pos_of_mul_pos_right this (sq_nonneg _)
  have γ1 : (L : ℝ) ^ 2 * γ ≤ k ^ 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := (L : ℝ)⁻¹ * k)
    have e : (L : ℝ) ^ 2 * ((L : ℝ)⁻¹ * k) ^ 2 = k ^ 2 := by field_simp
    have := mul_le_mul_of_nonneg_left (by rw [hγ]; linarith : γ ≤ ((L : ℝ)⁻¹ * k) ^ 2) (sq_nonneg (L : ℝ))
    linarith
  set B := b * Λ / j ^ 2 with hB
  set m := C * γ / j with hm
  have F := flow_lat hl hs X0 hL (k := (L : ℝ)⁻¹ * k) (B := B) (m := m) (P := 2 * (γ * J)) (by positivity) (fun F => by
      have := bub_J hl I h1 h2 A1 hA F
      calc _ ≤ 4 * (20002 * C ^ 2 * (1 + Real.log (1 + Λ * (L : ℝ) ^ 2)) / j ^ 2) := mul_le_mul_of_nonneg_left this (by norm_num)
        _ ≤ 4 * (20002 * C ^ 2 * (3 * Λ) / j ^ 2) := by gcongr
        _ = B := by rw [hB, hb]; ring) (fun x => by
      by_cases hx : x = 0
      · subst hx; simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Real.cos_zero, sub_self]; positivity
      · have S1 : j * (SS (nphi l mu) J x).toReal ≤ C / (nrm x : ℝ) ^ 2 :=
          (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (fin_phi hl mu _ _) (SS_le hρ h1.le x)) j0.le).trans (I.far x hx)
        have n0 : (0 : ℝ) < nrm x := by exact_mod_cast nrm_pos hx
        have S0 : 0 ≤ (SS (nphi l mu) J x).toReal := ENNReal.toReal_nonneg
        have c := Real.one_sub_sq_div_two_le_cos (x := (L : ℝ)⁻¹ * k * x 0)
        have c2 : (x 0 : ℝ) ^ 2 ≤ (nrm x : ℝ) ^ 2 := by
          rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          have := le_nrm x 0
          rw [← Int.cast_abs]; rw [Int.abs_eq_natAbs]; exact_mod_cast this
        have c3 : 1 - Real.cos ((L : ℝ)⁻¹ * k * x 0) ≤ γ * (nrm x : ℝ) ^ 2 := by
          have d : ((L : ℝ)⁻¹ * k) ^ 2 / 2 ≤ γ := by
            have e : ((L : ℝ)⁻¹ * k) ^ 2 / 2 = ((L : ℝ) ^ 2)⁻¹ * (k ^ 2 / 2) := by rw [mul_pow, inv_pow]; ring
            rw [e, inv_mul_le_iff₀ (by positivity)]; exact hk
          calc _ ≤ ((L : ℝ)⁻¹ * k) ^ 2 / 2 * (x 0 : ℝ) ^ 2 := by rw [mul_pow] at c; linarith
            _ ≤ _ := mul_le_mul d c2 (sq_nonneg _) γ0.le
        have a := mul_le_mul_of_nonneg_left c3 S0
        rw [hm, le_div_iff₀ j0]
        rw [le_div_iff₀ (by positivity)] at S1
        have := mul_le_mul_of_nonneg_right S1 γ0.le
        have := mul_le_mul_of_nonneg_right a j0.le
        linarith) (by
      have : l * B = b * (e * Λ) := by rw [hB, le]; field_simp
      rw [mul_assoc, this]; linarith) (by nlinarith [mul_pos γ0 J0])
  -- the size of the error
  have er : Er l B m (2 * (γ * J)) X J ≤ γ * J * (ck C k * (e ^ 2 * Λ ^ 3)) := by
    have k1 : (4 * l) ^ 2 * B ^ 2 = 16 * b ^ 2 * (e ^ 2 * Λ ^ 2) := by rw [hB, le]; field_simp; ring
    have k2 : (4 * l) ^ 2 * B * m = 16 * b * C * (e ^ 2 * Λ * γ * j) := by rw [hB, hm, le]; field_simp; ring
    have lg : Real.log (1 + 8 * J * X) ≤ 3 * Λ := by rw [mul_assoc, hA]; exact lA8
    have t1 : γ * (J * X) ≤ k ^ 2 * Λ := by
      rw [hA]; have := mul_le_mul_of_nonneg_right γ1 (by linarith : 0 ≤ Λ); linarith
    have t2 : e ^ 2 * Λ ^ 2 ≤ e ^ 2 * Λ ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Λ1 (by norm_num)) (sq_nonneg _)
    unfold Er
    have e1 : 216 * (4 * l) ^ 2 * B ^ 2 * (2 * (γ * J)) ^ 2 * X = γ * J * (13824 * b ^ 2 * (e ^ 2 * Λ ^ 2) * (γ * (J * X))) := by
      rw [mul_assoc 216, mul_assoc 216, k1]; ring
    have e2 : 216 * (4 * l) ^ 2 * B ^ 2 * (2 * (γ * J)) + 36 * (4 * l) ^ 2 * B * m = γ * J * (6912 * b ^ 2 * (e ^ 2 * Λ ^ 2)) + 576 * b * C * (e ^ 2 * Λ * γ) * j := by
      rw [mul_assoc 216, mul_assoc 216, k1, show 36 * (4 * l) ^ 2 * B * m = 36 * ((4 * l) ^ 2 * B * m) by ring, k2]; ring
    rw [e1, e2]
    have f1 : γ * J * (13824 * b ^ 2 * (e ^ 2 * Λ ^ 2) * (γ * (J * X))) ≤ γ * J * (13824 * b ^ 2 * (e ^ 2 * Λ ^ 2) * (k ^ 2 * Λ)) := by gcongr
    have f2 : 576 * b * C * (e ^ 2 * Λ * γ) * j ≤ 576 * b * C * (e ^ 2 * Λ * γ) * (2 * J) := by gcongr
    have f3 : (γ * J * (6912 * b ^ 2 * (e ^ 2 * Λ ^ 2)) + 576 * b * C * (e ^ 2 * Λ * γ) * j) * Real.log (1 + 8 * J * X)
        ≤ (γ * J * (6912 * b ^ 2 * (e ^ 2 * Λ ^ 2)) + 576 * b * C * (e ^ 2 * Λ * γ) * (2 * J)) * (3 * Λ) := by
      refine mul_le_mul (by linarith) lg (Real.log_nonneg (by have := mul_pos J0 X0; linarith)) (by positivity)
    have f4 := mul_le_mul_of_nonneg_left t2 (show 0 ≤ γ * J * (3456 * b * C) by positivity)
    refine (add_le_add f1 f3).trans ?_
    unfold ck
    rw [← hb]
    have : γ * J * (13824 * b ^ 2 * (e ^ 2 * Λ ^ 2) * (k ^ 2 * Λ)) + (γ * J * (6912 * b ^ 2 * (e ^ 2 * Λ ^ 2)) + 576 * b * C * (e ^ 2 * Λ * γ) * (2 * J)) * (3 * Λ)
        = γ * J * ((13824 * b ^ 2 * k ^ 2 + 20736 * b ^ 2) * (e ^ 2 * Λ ^ 3)) + γ * J * (3456 * b * C) * (e ^ 2 * Λ ^ 2) := by ring
    rw [this]; linarith
  have γJ : 0 < γ * J := mul_pos γ0 J0
  have F := F (by
    refine er.trans_lt ?_
    have := mul_le_mul_of_nonneg_left s2 γJ.le
    linarith)
  refine F.trans ?_
  have Fn := Fh_nonneg (fld_of hρ hs) ![(L : ℝ)⁻¹ * k, 0, 0, 0]
  have x1 : 1 / X ≤ γ * J * (2 / (k ^ 2 * Λ)) := by
    rw [mul_div_assoc', div_le_div_iff₀ X0 (by positivity)]
    have : k ^ 2 * Λ ≤ 2 * γ * (J * X) := by rw [hA]; have := mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ Λ); linarith
    linarith
  unfold Th
  rw [← hγ]
  calc _ ≤ Fh (fun x => (SS (nphi l mu) J x).toReal) ![(L : ℝ)⁻¹ * k, 0, 0, 0] * (γ * J * (2 / (k ^ 2 * Λ)) + γ * J + γ * J * (ck C k * (e ^ 2 * Λ ^ 3))) :=
        mul_le_mul_of_nonneg_left (by linarith) Fn
    _ = _ := by ring

section seq
variable {C : ℝ} {l mu : ℕ → ℝ} (hl : ∀ n, 0 < l n) (I : ∀ n, IR (l n) (mu n) (Jc (nphi (l n) (mu n))) C) {L : ℕ → ℕ} (L1 : ∀ n, 1 ≤ L n) (hL : Tendsto L atTop atTop)
  (small : ∀ n, 2 ^ 49 * C ^ 4 * (l n / (Jc (nphi (l n) (mu n)) : ℝ) ^ 2) * (1 + Real.log 2) ≤ 1) (big : ∀ n, 4 * C < (1 + Real.log (1 + L n)) * (L n : ℝ) ^ 2)
  (h0 : Tendsto (fun n => (l n / (Jc (nphi (l n) (mu n)) : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + L n)) ^ 3) atTop (𝓝 0))
include hl I L1 hL small big h0

/-- Block sums at the critical coupling. -/
theorem blocks3 {m : ℕ} (hm : 1 ≤ m) (k : Z4) :
    Tendsto (fun n => BB (fun x => (SS (nphi (l n) (mu n)) (Jc (nphi (l n) (mu n))) x).toReal) (L n / m) k / ((L n : ℝ) ^ 6 / Jc (nphi (l n) (mu n)))) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)) := by
  have hρ := fun n => nphi_law (mu := mu n) (hl n)
  have hLi : ∀ n, LiebLaw (nphi (l n) (mu n)) := fun n => lieb_phi (hl n) (mu n)
  have fin := fun n => fin_phi (hl n) (mu n)
  have bd := fun n => Flat.bdd_phi (hl n) (mu n)
  choose J h1 h2 hA using fun n => choose_J (hl n) (I n) (small n) (big n)
  set Jn : ℕ → ℝ := fun n => ((Jc (nphi (l n) (mu n)) : ℝ≥0) : ℝ) with hJn
  have Jn0 : ∀ n, 0 < Jn n := fun n => by have := Jc_pos (hρ n) (hLi n) (fin n) (bd n); simp only [hJn]; exact_mod_cast this
  have J0' : ∀ n, 0 < J n := fun n => by
    by_contra h
    have := h2 n
    rw [le_antisymm (not_lt.1 h) zero_le, mul_zero] at this
    exact absurd this (not_lt.2 zero_le)
  have J0 : ∀ n, (0 : ℝ) < J n := fun n => by exact_mod_cast J0' n
  have hs := fun n => lt_Jc (hρ n) (hLi n) (fin n) (bd n) (h1 n)
  set S : ℕ → Z4 → ℝ := fun n x => (SS (nphi (l n) (mu n)) (J n) x).toReal with hS
  have FS : ∀ n, Fld (S n) := fun n => fld_of (hρ n) (hs n)
  have pos0 : ∀ n (J : ℝ≥0), 0 < (SS (nphi (l n) (mu n)) J 0).toReal := fun n J => by rw [← phG_SS]; exact Phi4.G_pos (hl n) le_rfl 0
  have s0 : ∀ n, 0 < S n 0 := fun n => pos0 n _
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  have Li : Tendsto (fun n => (L n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hL)
  have lgt : Tendsto (fun n => 1 + Real.log (1 + (L n : ℝ))) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp hL)))
  have Λ1 : ∀ n, 1 ≤ 1 + Real.log (1 + (L n : ℝ)) := fun n => by have := Real.log_nonneg (show 1 ≤ 1 + (L n : ℝ) by linarith [L0 n]); linarith
  -- one power of the coupling with one logarithm
  have h01 : Tendsto (fun n => l n / Jn n ^ 2 * (1 + Real.log (1 + (L n : ℝ)))) atTop (𝓝 0) := by
    have sq : Tendsto (fun n => √((l n / Jn n ^ 2) ^ 2 * (1 + Real.log (1 + (L n : ℝ))) ^ 3)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h0; rwa [Real.sqrt_zero] at this
    refine squeeze_zero (fun n => mul_nonneg (by have := hl n; positivity) (by linarith [Λ1 n])) (fun n => ?_) sq
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Λ1 n) (by norm_num)) (sq_nonneg _)
  -- `J θ(k/L) → 1`
  have one : ∀ k : ℝ, 0 < k → Tendsto (fun n => J n * Th (S n) ((L n : ℝ)⁻¹ * k)) atTop (𝓝 1) := fun k k0 => by
    have zk : Tendsto (fun n => (L n : ℝ)⁻¹ * k) atTop (𝓝 0) := by simpa using Li.mul_const k
    have up : Tendsto (fun n => 2 - Real.cos ((L n : ℝ)⁻¹ * k)) atTop (𝓝 1) := by
      have := ((Real.continuous_cos.tendsto 0).comp zk).const_sub 2
      rw [Real.cos_zero] at this; norm_num at this; exact this
    have er : Tendsto (fun n => 1 + 2 / (k ^ 2 * (1 + Real.log (1 + (L n : ℝ)))) + ck C k * ((l n / Jn n ^ 2) ^ 2 * (1 + Real.log (1 + (L n : ℝ))) ^ 3)) atTop (𝓝 1) := by
      have a := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (lgt.const_mul_atTop (by positivity : 0 < k ^ 2))).const_add 1
      have := a.add (h0.const_mul (ck C k))
      simpa using this
    have lo := er.inv₀ one_ne_zero
    rw [inv_one] at lo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ (Eventually.of_forall fun n => ir_axis (hρ n) (J0' n) (hs n) _)
    have ev1 := (h01.const_mul (24 * (240024 * C ^ 2))).eventually_le_const (show 24 * (240024 * C ^ 2) * 0 < 1 by norm_num)
    have ev2 := (h0.const_mul (ck C k)).eventually_le_const (show ck C k * 0 < 1 by norm_num)
    have ev3 : ∀ᶠ n in atTop, k ^ 2 / 2 ≤ (L n : ℝ) ^ 2 * (2 * (1 - Real.cos ((L n : ℝ)⁻¹ * k))) := by
      filter_upwards [zk.eventually_le_const one_pos] with n hn
      have p : 0 < (L n : ℝ)⁻¹ * k := mul_pos (inv_pos.2 (L0 n)) k0
      have ab : |(L n : ℝ)⁻¹ * k| ≤ 1 := by rwa [abs_of_pos p]
      have := (abs_le.1 (Real.cos_bound ab)).2
      rw [abs_of_pos p] at this
      have q : ((L n : ℝ)⁻¹ * k) ^ 4 ≤ ((L n : ℝ)⁻¹ * k) ^ 2 := pow_le_pow_of_le_one p.le hn (by norm_num)
      have r : ((L n : ℝ)⁻¹ * k) ^ 2 / 2 ≤ 2 * (1 - Real.cos ((L n : ℝ)⁻¹ * k)) := by have := sq_nonneg ((L n : ℝ)⁻¹ * k); linarith
      have := mul_le_mul_of_nonneg_left r (sq_nonneg (L n : ℝ))
      have e : (L n : ℝ) ^ 2 * (((L n : ℝ)⁻¹ * k) ^ 2 / 2) = k ^ 2 / 2 := by have := (L0 n).ne'; field_simp
      linarith
    filter_upwards [ev1, ev2, ev3] with n e1 e2 e3
    have t := th_low (hl n) (I n) (h1 n) (h2 n) (L1 n) (hA n) k0 e3 e1 e2
    have c0 : 0 ≤ ck C k := by unfold ck; have := (I n).one; positivity
    have q : 0 < 1 + 2 / (k ^ 2 * (1 + Real.log (1 + (L n : ℝ)))) + ck C k * ((l n / Jn n ^ 2) ^ 2 * (1 + Real.log (1 + (L n : ℝ))) ^ 3) := by
      have := Λ1 n; have := hl n; positivity
    rw [inv_le_iff_one_le_mul₀ q]; exact t
  have one1 : Tendsto (fun n => J n * Th (S n) (L n : ℝ)⁻¹) atTop (𝓝 1) := by simpa only [mul_one] using one 1 one_pos
  have tp : ∀ n, 0 < Th (S n) (L n : ℝ)⁻¹ := fun n => Th_pos (FS n) (s0 n) (inv_pos.2 (L0 n)) (by
    have := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ L n by exact_mod_cast L1 n); linarith [Real.pi_gt_three])
  have tk : ∀ k : ℝ, 0 < k → Tendsto (fun n => Th (S n) ((L n : ℝ)⁻¹ * k) / Th (S n) (L n : ℝ)⁻¹) atTop (𝓝 1) := fun k k0 => by
    have := (one k k0).div one1 one_ne_zero
    rw [div_one] at this
    refine this.congr fun n => ?_
    simp only [Pi.div_apply]
    exact mul_div_mul_left _ _ (J0 n).ne'
  have te : Tendsto (fun n => (L n : ℝ)⁻¹ ^ 2 / Th (S n) (L n : ℝ)⁻¹ * Fh (S n) ![Real.pi / 2, 0, 0, 0]) atTop (𝓝 0) := by
    have a := (Li.pow 2).div one1 one_ne_zero
    rw [zero_pow two_ne_zero, zero_div] at a
    refine squeeze_zero (fun n => mul_nonneg (by have := tp n; positivity) (Fh_nonneg (FS n) _)) (fun n => ?_) a
    have b : (J n : ℝ) * Th (S n) (Real.pi / 2) ≤ 2 - Real.cos (Real.pi / 2) := ir_axis (hρ n) (J0' n) (hs n) (Real.pi / 2)
    unfold Th at b
    rw [Real.cos_pi_div_two] at b
    have F0 := Fh_nonneg (FS n) ![Real.pi / 2, 0, 0, 0]
    have b' : (J n : ℝ) * Fh (S n) ![Real.pi / 2, 0, 0, 0] ≤ 1 := by linarith
    simp only [Pi.div_apply]
    have p := tp n
    rw [div_mul_eq_mul_div, div_le_div_iff₀ p (mul_pos (J0 n) p)]
    have := mul_le_mul_of_nonneg_left b' (show 0 ≤ (L n : ℝ)⁻¹ ^ 2 * Th (S n) (L n : ℝ)⁻¹ by positivity)
    linarith
  -- the lower bounds
  set Sc : ℕ → Z4 → ℝ := fun n x => (SS (nphi (l n) (mu n)) (Jc (nphi (l n) (mu n))) x).toReal with hSc
  set a : Z4 → ℕ → ℝ := fun k n => BB (Sc n) (L n / m) k / ((L n : ℝ) ^ 6 / Jn n) with ha
  set c : Z4 → ℕ → ℝ := fun k n => J n * BB (S n) (L n / m) k / (L n : ℝ) ^ 6 with hc
  have low : ∀ k, Tendsto (c k) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j)) := fun k => by
    have := (scale_lim FS s0 L1 hL tk te hm k).mul one1
    rw [mul_one] at this
    refine this.congr fun n => ?_
    simp only [hc, nrmL]
    have := (tp n).ne'; have := (L0 n).ne'
    generalize Th (S n) (L n : ℝ)⁻¹ = t at *
    field_simp
  have ca : ∀ k n, c k n ≤ a k n := fun k n => by
    have : BB (S n) (L n / m) k ≤ BB (Sc n) (L n / m) k := sum_le_sum fun y _ => sum_le_sum fun z _ => ENNReal.toReal_mono (fin n _ _) (SS_le (hρ n) (h1 n).le _)
    have b0 : 0 ≤ BB (S n) (L n / m) k := sum_nonneg fun y _ => sum_nonneg fun z _ => ENNReal.toReal_nonneg
    have hJ : (J n : ℝ) ≤ Jn n := by have := (h1 n).le; simp only [hJn]; exact_mod_cast this
    simp only [ha, hc]
    rw [div_div_eq_mul_div, mul_comm (Flat.BB _ _ _)]
    exact div_le_div_of_nonneg_right (mul_le_mul hJ this b0 (Jn0 n).le) (by have := L0 n; positivity)
  -- the upper bound
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have up : ∀ ε > 0, ∀ᶠ n in atTop, a 0 n + a k n ≤ ((m : ℝ) ^ 6)⁻¹ * (IK (fun j => ((0 : Z4) j : ℝ)) + IK (fun j => (k j : ℝ)) + ε) := fun ε ε0 => by
    set M : ℕ → ℕ := fun n => max 1 (L n / m) with hM
    have M1 : ∀ n, 1 ≤ M n := fun n => le_max_left _ _
    have ex : ∀ n, ∃ J' : ℝ≥0, 0 < J' ∧ J' < Jc (nphi (l n) (mu n)) ∧ Jn n * (BB (Sc n) (M n) 0 + BB (Sc n) (M n) k)
        ≤ J' * (BB (fun x => (SS (nphi (l n) (mu n)) J' x).toReal) (M n) 0 + BB (fun x => (SS (nphi (l n) (mu n)) J' x).toReal) (M n) k) + ε / 2 := fun n => by
      have ne : (𝓝[<] (Jc (nphi (l n) (mu n)))).NeBot := nhdsLT_neBot_of_exists_lt ⟨J n, h1 n⟩
      have B : ∀ k, Tendsto (fun J' : ℝ≥0 => BB (fun x => (SS (nphi (l n) (mu n)) J' x).toReal) (M n) k) (𝓝[<] (Jc (nphi (l n) (mu n)))) (𝓝 (BB (Sc n) (M n) k)) := fun k =>
        tendsto_finsetSum _ fun y _ => tendsto_finsetSum _ fun z _ => SS_left (hρ n) (hLi n) (fin n) (bd n) _
      have T := ((NNReal.continuous_coe.tendsto (Jc (nphi (l n) (mu n)))).mono_left (nhdsWithin_le_nhds (s := Set.Iio _))).mul ((B 0).add (B k))
      have e1 := T.eventually_const_lt (show Jn n * (BB (Sc n) (M n) 0 + BB (Sc n) (M n) k) - ε / 2 < _ from sub_lt_self _ (by linarith))
      have e2 : ∀ᶠ J' in 𝓝[<] (Jc (nphi (l n) (mu n))), J n < J' := nhdsWithin_le_nhds (lt_mem_nhds (h1 n))
      obtain ⟨J', a1, a2, a3⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
      exact ⟨J', (J0' n).trans a2, a3, by linarith⟩
    choose J' g1 g2 g3 using ex
    have hs' := fun n => lt_Jc (hρ n) (hLi n) (fin n) (bd n) (g2 n)
    have hMt : Tendsto M atTop atTop := by
      refine tendsto_atTop_mono (fun n => le_max_right _ _) ((Nat.tendsto_div_const_atTop (by omega : m ≠ 0)).comp hL)
    have U := sup_lim (S := fun n x => (SS (nphi (l n) (mu n)) (J' n) x).toReal) (fun n => fld_of (hρ n) (hs' n)) (fun n => pos0 n _) (j := fun n => J' n) (fun n => by exact_mod_cast g1 n)
      (fun n q => ir_axis (hρ n) (g1 n) (hs' n) q) M1 hMt k (ε := ε / 2) (by linarith)
    filter_upwards [U, hL.eventually_ge_atTop m] with n hn hn2
    have M0 : (0 : ℝ) < M n := by exact_mod_cast M1 n
    have MM : M n = L n / m := max_eq_right ((Nat.one_le_div_iff hm).2 hn2)
    have ML : (M n : ℝ) * m ≤ L n := by rw [MM]; exact_mod_cast Nat.div_mul_le_self (L n) m
    rw [div_le_iff₀ (by positivity)] at hn
    have M6 : (1 : ℝ) ≤ (M n : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast M1 n)
    have K0 : 0 ≤ IK (fun j => ((0 : Z4) j : ℝ)) + IK (fun j => (k j : ℝ)) + ε := by have := IK_nonneg (fun j => ((0 : Z4) j : ℝ)); have := IK_nonneg (fun j => (k j : ℝ)); linarith
    have tot : Jn n * (BB (Sc n) (M n) 0 + BB (Sc n) (M n) k) ≤ (IK (fun j => ((0 : Z4) j : ℝ)) + IK (fun j => (k j : ℝ)) + ε) * (M n : ℝ) ^ 6 := by
      have := g3 n
      have := mul_le_mul_of_nonneg_left M6 (by linarith : 0 ≤ ε / 2)
      linarith
    have l0 := L0 n
    have e : a 0 n + a k n = Jn n * (BB (Sc n) (M n) 0 + BB (Sc n) (M n) k) / (L n : ℝ) ^ 6 := by
      simp only [ha]; rw [← MM, div_div_eq_mul_div, div_div_eq_mul_div]; ring
    rw [e, div_le_iff₀ (by positivity)]
    refine tot.trans ?_
    have := pow_le_pow_left₀ (by positivity) ML 6
    rw [mul_pow] at this
    calc _ ≤ (IK (fun j => ((0 : Z4) j : ℝ)) + IK (fun j => (k j : ℝ)) + ε) * (((m : ℝ) ^ 6)⁻¹ * (L n : ℝ) ^ 6) := mul_le_mul_of_nonneg_left (by rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact this) K0
      _ = _ := by ring
  -- both
  refine Metric.tendsto_atTop'.2 fun ε ε0 => ?_
  have m6 : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((up ((m : ℝ) ^ 6 * (ε / 3)) (by positivity)).and ((low 0).eventually_const_lt (sub_lt_self _ (by linarith : 0 < ε / 3)))).and ((low k).eventually_const_lt (sub_lt_self _ ε0)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨u1, u2⟩, u3⟩ := hN n hn.le
  have c0 := ca 0 n
  have ck := ca k n
  have e : ((m : ℝ) ^ 6)⁻¹ * (IK (fun j => ((0 : Z4) j : ℝ)) + IK (fun j => (k j : ℝ)) + (m : ℝ) ^ 6 * (ε / 3)) = ((m : ℝ) ^ 6)⁻¹ * IK (fun j => ((0 : Z4) j : ℝ)) + ((m : ℝ) ^ 6)⁻¹ * IK (fun j => (k j : ℝ)) + ε / 3 := by field_simp
  rw [e] at u1
  rw [Real.dist_eq, abs_lt]
  change _ < a k n - _ ∧ a k n - _ < _
  constructor <;> linarith

/-- **The limit at a point.** -/
theorem pt3 {x : ℕ → Z4} {u : Fin 4 → ℝ} (u0 : u ≠ 0) (hx : ∀ j, Tendsto (fun n => (x n j : ℝ) / L n) atTop (𝓝 (u j))) :
    Tendsto (fun n => g0 (l n) (mu n) (Jc (nphi (l n) (mu n))) (x n) * (L n : ℝ) ^ 2) atTop (𝓝 (1 / (4 * Real.pi ^ 2 * ∑ j, u j ^ 2))) := by
  have Jn0 : ∀ n, (0 : ℝ) < Jc (nphi (l n) (mu n)) := fun n => by
    have := Jc_pos (nphi_law (hl n)) (lieb_phi (hl n) (mu n)) (fin_phi (hl n) (mu n)) (Flat.bdd_phi (hl n) (mu n)); exact_mod_cast this
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  have := point_limS (S := fun n x => (SS (nphi (l n) (mu n)) (Jc (nphi (l n) (mu n))) x).toReal) (fun n => mon_of (nphi_law (hl n)) (fin_phi (hl n) (mu n) _)) hL
    (N := fun n => (L n : ℝ) ^ 6 / Jc (nphi (l n) (mu n))) (fun n => by have := Jn0 n; have := L0 n; positivity) (fun m hm k => blocks3 hl I L1 hL small big h0 hm k) u0 hx
  refine this.congr fun n => ?_
  have := (Jn0 n).ne'; have := (L0 n).ne'
  unfold g0
  change _ = (Jc (nphi (l n) (mu n)) : ℝ) * (SS (nphi (l n) (mu n)) (Jc (nphi (l n) (mu n))) (x n)).toReal * _
  field_simp

end seq

end DSTriviality.Mom
