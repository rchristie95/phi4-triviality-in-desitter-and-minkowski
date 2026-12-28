import FixedCoupling.RgSmbA20
import FixedCoupling.RgSmbA19
/-!
# P4, part 21: the terms of the score equation in terms of `D(r) = (a²Q(2r)+(2r)⁶)/r⁸`

`smb_tJ` : the part of `J`; `smb_tU` : the part of the lump; `smb_tβ` : the fourth moment.
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ} {C ρ : ℝ} {J u : F.Site a → F.Site a → ℝ} {r : ℕ}

/-- `D(r)`. -/
noncomputable def smb_D (F : sm_Fam) (a t : ℝ) (r : ℕ) : ℝ := (a ^ 2 * smb_Q F a t (2 * r) + ((2 * r : ℕ) : ℝ) ^ 6) / (r : ℝ) ^ 8
lemma smb_D_nn (B : sm_Base F) (O : smb_Ok F a t) : 0 ≤ smb_D F a t r := by
  have := smb_Q_nn B (t := t) (by linarith [O.r1]) (2 * r)
  unfold smb_D; positivity
lemma smb_D_le (B : sm_Base F) (A : smb_At F a t k) (r1 : 1 ≤ r) (hr : a * r ≤ 8) : smb_D F a t r ≤ 429981696 * (a ^ 2 * smb_Q F a t r / (r : ℝ) ^ 8) + 64 / (r : ℝ) ^ 2 := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast r1
  have Q0 := smb_Q_nn B (t := t) (by linarith [A.O.r1]) r
  have h := smb_Qscale B A.O (R := 2 * r) (A.sd r hr)
  have h4 : (2 * (((2 * r : ℕ) : ℝ) + r) + 1) / (r + 1) ≤ 6 := by rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  have h5 : smb_Q F a t (2 * r) ≤ 429981696 * smb_Q F a t r := by
    refine h.trans ?_
    calc _ ≤ 256 * 6 ^ 8 * smb_Q F a t r := by gcongr
      _ = _ := by norm_num
  unfold smb_D
  calc _ ≤ (a ^ 2 * (429981696 * smb_Q F a t r) + ((2 * r : ℕ) : ℝ) ^ 6) / (r : ℝ) ^ 8 := by gcongr
    _ = _ := by push_cast; field_simp; ring

lemma smb_S_nn (B : sm_Base F) (A : smb_At F a t k) : 0 ≤ F.S a t := by
  have h := smb_Q_le_S B (t := t) A.O (r := 0) (by simp)
  have := mul_nonneg (pow_nonneg A.O.a0.le 8) (smb_Q_nn B (t := t) (by linarith [A.O.r1]) 0)
  by_contra c
  push Not at c
  nlinarith

/-- The part of `J`. -/
lemma smb_tJ (B : sm_Base F) (A : smb_At F a t k) (H : smb_LPl F a C ρ J u) (r1 : 1 ≤ r) {R : ℝ} (R0 : 0 < R) (hρ : ρ = R / a) (hC : C * R ≤ 1) (hs : a * smb_s F a ≤ R) :
    smb_N F a t (fun y => ∑ x, smb_β r x * J x y) ^ 2 ≤ smb_c1 k * (625 * C) ^ 2 / R ^ 8 * 10 ^ 19 * (a ^ 2 * (1 + F.S a t)) := by
  have a0 := A.O.a0; have a1 := A.a1; have C1 := H.C1; have ρ1 := H.ρ1
  have ρ0 : 0 < ρ := by linarith
  have c10 := smb_c1_pos A.K.k1
  have S0 := smb_S_nn B A
  set rJ : ℕ := ⌈C * ρ⌉₊ with hrJ
  have e1 : a * ρ = R := by rw [hρ]; field_simp
  have j1 : C * ρ ≤ rJ := Nat.le_ceil _
  have j2 : a * rJ ≤ 2 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C * ρ)).le
    have h2 := mul_le_mul_of_nonneg_left h1 a0.le
    have : a * (C * ρ + 1) = C * (a * ρ) + a := by ring
    rw [this, e1] at h2; linarith
  have j3 : smb_s F a ≤ rJ := by
    have h1 : (smb_s F a : ℝ) ≤ ρ := by rw [hρ, le_div_iff₀ a0]; linarith
    have h2 : ρ ≤ C * ρ := le_mul_of_one_le_left ρ0.le C1
    exact_mod_cast h1.trans (h2.trans j1)
  have h := A.sec B (h := fun y => ∑ x, smb_β r x * J x y) (p := fun x => smb_β r x * (C / ρ ^ 4)) (fun x => mul_nonneg (smb_β_nn x) (by positivity)) j3 (by linarith) (fun y => by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_nonneg (smb_β_nn x), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (smb_β_nn x)
    by_cases h0 : J x y = 0
    · rw [h0, abs_zero]; exact mul_nonneg (by positivity) (by split_ifs <;> norm_num)
    · have : y ∈ smb_cu x rJ := smb_cu_len (by exact_mod_cast (H.js x y h0).trans j1)
      rw [ite_eq_left this, mul_one]; exact H.jb x y)
  rw [← sum_mul] at h
  have b0 : 0 ≤ ∑ x : F.Site a, smb_β r x := sum_nonneg fun x _ => smb_β_nn x
  have q0 := smb_Q_nn B (t := t) (by linarith [A.O.r1]) rJ
  have q1 : a ^ 8 * smb_Q F a t rJ ≤ 4 * (2049 / 2) ^ 6 * F.S a t := smb_Q_le_S B A.O (by linarith)
  have q2 : a ^ 6 * (a ^ 2 * smb_Q F a t rJ + (rJ : ℝ) ^ 6) ≤ 10 ^ 19 * (1 + F.S a t) := by
    have h1 : (a * rJ) ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by positivity) j2 6
    calc _ = a ^ 8 * smb_Q F a t rJ + (a * rJ) ^ 6 := by ring
      _ ≤ _ := by norm_num at q1 h1 ⊢; nlinarith
  refine h.trans ?_
  calc _ ≤ smb_c1 k * (625 * (C / ρ ^ 4)) ^ 2 * (a ^ 2 * smb_Q F a t rJ + (rJ : ℝ) ^ 6) := by gcongr; exact smb_β_sum r1
    _ = smb_c1 k * (625 * C) ^ 2 / R ^ 8 * a ^ 2 * (a ^ 6 * (a ^ 2 * smb_Q F a t rJ + (rJ : ℝ) ^ 6)) := by rw [hρ]; field_simp
    _ ≤ smb_c1 k * (625 * C) ^ 2 / R ^ 8 * a ^ 2 * (10 ^ 19 * (1 + F.S a t)) := by gcongr
    _ = _ := by ring

/-- The part of the lump. -/
lemma smb_tU (B : sm_Base F) (A : smb_At F a t k) (H : smb_LPl F a C ρ J u) (r1 : 1 ≤ r) (sr : smb_s F a ≤ 2 * r) (hr : a * r ≤ 4) {R Cw : ℝ} (hρ : ρ = R / a) (Cw0 : 0 ≤ Cw) {q : F.Site a → ℝ} (hq : ∀ x, |q x| ≤ Cw * a ^ 2) :
    smb_N F a t (fun y => q y * smb_U r u y) ^ 2 ≤ smb_c1 k * (16000 * Cw * C ^ 3 * R ^ 2) ^ 2 * smb_D F a t r := by
  have a0 := A.O.a0; have C1 := H.C1
  have r0 : (0 : ℝ) < r := by exact_mod_cast r1
  have c10 := smb_c1_pos A.K.k1
  have h := A.sec B (h := fun y => q y * smb_U r u y) (p := fun z => Cw * a ^ 2 * ((r : ℝ) ^ 4)⁻¹ * |u 0 z|) (fun x => by positivity) (r := 2 * r) (by exact_mod_cast sr) (by push_cast; linarith) (fun y => by
    rw [abs_mul]
    have e : ∑ x, |smb_β r x * u x y| = ∑ z, |u 0 z| * smb_β r (y - z) := by
      rw [← Equiv.sum_comp (Equiv.subLeft y)]
      refine sum_congr rfl fun z _ => ?_
      have := H.tru 0 z (y - z)
      rw [zero_add, add_sub_cancel] at this
      change |smb_β r (y - z) * u (y - z) y| = _
      rw [this, abs_mul, abs_of_nonneg (smb_β_nn _), mul_comm]
    calc _ ≤ Cw * a ^ 2 * ∑ x, |smb_β r x * u x y| := mul_le_mul (hq y) (abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
      _ = ∑ z, Cw * a ^ 2 * (|u 0 z| * smb_β r (y - z)) := by rw [e, mul_sum]
      _ ≤ _ := by
          refine sum_le_sum fun z _ => ?_
          by_cases h0 : smb_β r (y - z) = 0
          · rw [h0]; simp only [mul_zero]; exact mul_nonneg (by positivity) (by split_ifs <;> norm_num)
          · have h1 := smb_β_sp r1 h0
            have : y ∈ smb_cu z (2 * r) := by
              rw [smb_cu_mem] at h1 ⊢
              intro i; have := h1 i; simpa using this
            rw [ite_eq_left this, mul_one]
            calc _ ≤ Cw * a ^ 2 * (|u 0 z| * ((r : ℝ) ^ 4)⁻¹) := by gcongr; exact smb_β_le _
              _ = _ := by ring)
  rw [← mul_sum] at h
  have us := H.u_sum A.K.s1
  have q0 := smb_Q_nn B (t := t) (by linarith [A.O.r1]) (2 * r)
  have b0 : 0 ≤ ∑ z, |u 0 z| := sum_nonneg fun x _ => abs_nonneg _
  refine h.trans ?_
  calc _ ≤ smb_c1 k * (Cw * a ^ 2 * ((r : ℝ) ^ 4)⁻¹ * (16000 * C ^ 3 * ρ ^ 2)) ^ 2 * (a ^ 2 * smb_Q F a t (2 * r) + ((2 * r : ℕ) : ℝ) ^ 6) := by gcongr
    _ = _ := by rw [hρ]; unfold smb_D; field_simp

/-- The fourth moment. -/
lemma smb_tβ (B : sm_Base F) (A : smb_At F a t k) (r1 : 1 ≤ r) (sr : smb_s F a ≤ 2 * r) (hr : a * r ≤ 4) : F.GGk a t (smb_β r) (smb_β r) ≤ smb_c1 k * smb_D F a t r := by
  classical
  have r0 : (0 : ℝ) < r := by exact_mod_cast r1
  have h := smb_form B A.O A.K (h := smb_β r) (p := fun x => if x = 0 then ((r : ℝ) ^ 4)⁻¹ else 0) (fun x => by split_ifs <;> positivity) sr (A.sd _ (by push_cast; linarith)) (fun y => by
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [abs_of_nonneg (smb_β_nn y)]
    split_ifs with h
    · rw [mul_one]; exact smb_β_le y
    · refine le_of_eq ?_
      by_contra k; rw [mul_zero] at k; exact h (smb_β_sp r1 k))
  simp only [sum_ite_eq', mem_univ, ite_true] at h
  refine h.trans (le_of_eq ?_)
  unfold smb_D; field_simp

/-- The arithmetic at the end. -/
lemma smb_arith {A2 n Nh Nt e1 f c c1 D q x κ : ℝ} (n0 : 0 ≤ n) (Nh0 : 0 ≤ Nh) (Nt0 : 0 ≤ Nt) (e0 : 0 ≤ e1) (f0 : 0 ≤ f) (h1 : A2 ≤ 4 * n ^ 2)
    (h2 : n ^ 2 ≤ n * (Nh + Nt + e1 + f) + c + c1 * D) (hD : D ≤ q * A2 + x) (c10 : 0 ≤ c1) (hN : Nt ^ 2 ≤ κ * D) (κ0 : 0 ≤ κ) (hκ : 16 * κ * q ≤ 1 / 4) (hc1 : 8 * c1 * q ≤ 1 / 4) (A0 : 0 ≤ A2) :
    A2 ≤ 32 * (Nh ^ 2 + e1 ^ 2 + f ^ 2) + 16 * c + (32 * κ + 16 * c1) * x := by
  have h3 : n ^ 2 ≤ (Nh + Nt + e1 + f) ^ 2 + 2 * c + 2 * (c1 * D) := by nlinarith [sq_nonneg (n - (Nh + Nt + e1 + f))]
  have h4 : (Nh + Nt + e1 + f) ^ 2 ≤ 4 * (Nh ^ 2 + Nt ^ 2 + e1 ^ 2 + f ^ 2) := by nlinarith [sq_nonneg (Nh - Nt), sq_nonneg (Nh - e1), sq_nonneg (Nh - f), sq_nonneg (Nt - e1), sq_nonneg (Nt - f), sq_nonneg (e1 - f)]
  have h5 : κ * D ≤ κ * (q * A2 + x) := mul_le_mul_of_nonneg_left hD κ0
  have h6 : c1 * D ≤ c1 * (q * A2 + x) := mul_le_mul_of_nonneg_left hD c10
  have h7 := mul_le_mul_of_nonneg_right hκ A0
  have h8 := mul_le_mul_of_nonneg_right hc1 A0
  nlinarith
end Rg
