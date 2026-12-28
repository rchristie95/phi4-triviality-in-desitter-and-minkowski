import FixedCoupling.RgSmbB17
/-!
# P5, part 18: sums of the pairings against `v`, `|v| ≤ Ω`: `smb_KS`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ} {c C ρ β : ℝ} {J u : F.Site a → F.Site a → ℝ} {Θ : F.Fld a → ℝ} {S : Set (F.Fld a)}

/-- `a³ ∑_{|z| ≤ R+1} Ω(z) K(δ_z, X)`. -/
noncomputable def smb_T (F : sm_Fam) (a t R : ℝ) : ℝ := a ^ 3 * ∑ z, (if F.nr a z ≤ R + 1 then F.Om a z else 0) * smb_κ F a t z
/-- `a⁴ ∑ |v|`. -/
noncomputable def smb_V (F : sm_Fam) (a : ℝ) (v : F.Site a → ℝ) : ℝ := a ^ 4 * ∑ x, |v x|

/-- Moving the weight to the other end of a kernel. -/
lemma smb_mv (W : smb_Cx F a t k c C β J u S Θ) {v : F.Site a → ℝ} {R : ℝ} (hv : ∀ x, |v x| ≤ F.Om a x) (sv : ∀ x, v x ≠ 0 → F.nr a x ≤ R) {r : ℕ} (hr : 4 * (a * r) ≤ 1) {Q : F.Site a → F.Site a → ℝ} {q : ℝ} (q0 : 0 ≤ q) (Q0 : ∀ x y, 0 ≤ Q x y)
    (col : ∀ y, ∑ x, Q x y ≤ q) (rng : ∀ x y, Q x y ≠ 0 → y ∈ smb_cu x r) : a ^ 3 * ∑ x, |v x| * ∑ y, Q x y * smb_κ F a t y ≤ 2049 * q * smb_T F a t R := by
  have a0 := W.A.O.a0
  have h : ∀ x y, |v x| * (Q x y * smb_κ F a t y) ≤ 2049 * (if F.nr a y ≤ R + 1 then F.Om a y else 0) * smb_κ F a t y * Q x y := fun x y => by
    have κ0 := W.κ0 y
    have o0 : 0 ≤ (if F.nr a y ≤ R + 1 then F.Om a y else 0) := by split_ifs; exacts [(smb_Om_pos y).le, le_rfl]
    by_cases h0 : Q x y = 0
    · rw [h0]; simp
    by_cases h1 : v x = 0
    · rw [h1, abs_zero, zero_mul]; have := Q0 x y; positivity
    have m := rng x y h0
    have n1 := smb_nr_cu a0 m
    rw [ite_eq_left (by linarith [sv x h1])]
    have := (hv x).trans (smb_Om_slow a0 (by linarith) m)
    calc _ = |v x| * (smb_κ F a t y * Q x y) := by ring
      _ ≤ 2049 * F.Om a y * (smb_κ F a t y * Q x y) := mul_le_mul_of_nonneg_right this (mul_nonneg κ0 (Q0 x y))
      _ = _ := by ring
  have e0 : ∀ x, |v x| * ∑ y, Q x y * smb_κ F a t y = ∑ y, |v x| * (Q x y * smb_κ F a t y) := fun x => mul_sum _ _ _
  simp only [e0]
  calc _ ≤ a ^ 3 * ∑ x, ∑ y, 2049 * (if F.nr a y ≤ R + 1 then F.Om a y else 0) * smb_κ F a t y * Q x y := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ => h x y) (by positivity)
    _ = a ^ 3 * ∑ y, 2049 * (if F.nr a y ≤ R + 1 then F.Om a y else 0) * smb_κ F a t y * ∑ x, Q x y := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ a ^ 3 * ∑ y, 2049 * (if F.nr a y ≤ R + 1 then F.Om a y else 0) * smb_κ F a t y * q := by
        gcongr with y _
        · have κ0 := W.κ0 y
          have o0 : 0 ≤ (if F.nr a y ≤ R + 1 then F.Om a y else 0) := by split_ifs; exacts [(smb_Om_pos y).le, le_rfl]
          positivity
        · exact col y
    _ = _ := by unfold smb_T; simp only [mul_sum]; exact sum_congr rfl fun y _ => by ring

/-- **The pairings, summed.** -/
theorem smb_KS (W : smb_Cx F a t k c C β J u S Θ) {v : F.Site a → ℝ} {R : ℝ} (hv : ∀ x, |v x| ≤ F.Om a x) (sv : ∀ x, v x ≠ 0 → F.nr a x ≤ R) {r : ℕ} (hr : 4 * (a * r) ≤ 1)
    (Jc : ∀ y, ∑ x, J x y ≤ 2) (Jr : ∀ x y, J x y ≠ 0 → y ∈ smb_cu x r) {Q : F.Site a → F.Site a → ℝ} {q : ℝ} (q0 : 0 ≤ q) (Q0 : ∀ x y, 0 ≤ Q x y)
    (row : ∀ x, ∑ y, Q x y ≤ q) (col : ∀ y, ∑ x, Q x y ≤ q) (rng : ∀ x y, Q x y ≠ 0 → y ∈ smb_cu x r) (D : ℕ) :
    a ^ 3 * ∑ x, |v x| * ∑ y, Q x y * smb_Bd F a t c β J S D x y ≤ smb_c9 D * q * ((smb_α F a c * β)⁻¹ * (8196 * smb_T F a t R) + smb_V F a v / a * √((F.law a t).real S)) := by
  have a0 := W.A.O.a0
  have α0 := W.α0
  have β0 : 0 < β := by linarith [W.β1]
  have c9 := smb_c9_1 D
  set sP := √((F.law a t).real S)
  have sP0 : 0 ≤ sP := Real.sqrt_nonneg _
  have t1 := smb_mv W hv sv (r := r) hr (q := 1) zero_le_one (Q := fun x y => if y = x then 1 else 0) (fun x y => by split_ifs <;> norm_num) (fun y => by simp) fun x y h => by
    have : y = x := by by_contra h'; simp [h'] at h
    rw [this]; exact smb_cu_len (by simp [cov_len])
  have t2 := smb_mv W hv sv hr (by norm_num : (0 : ℝ) ≤ 2) W.J0 Jc Jr
  have t3 := smb_mv W hv sv hr q0 Q0 col rng
  have e1 : ∀ x, ∑ y, (if y = x then (1 : ℝ) else 0) * smb_κ F a t y = smb_κ F a t x := fun x => by simp
  simp only [e1] at t1
  have pt : ∀ x, ∑ y, Q x y * smb_Bd F a t c β J S D x y ≤ smb_c9 D * ((smb_α F a c * β)⁻¹ * (q * smb_κ F a t x + q * ∑ z, J x z * smb_κ F a t z + ∑ y, Q x y * smb_κ F a t y) + q * sP) := fun x => by
    have κ0 := W.κ0 x
    have κJ : 0 ≤ ∑ z, J x z * smb_κ F a t z := sum_nonneg fun z _ => mul_nonneg (W.J0 x z) (W.κ0 z)
    have e : ∑ y, Q x y * smb_Bd F a t c β J S D x y = smb_c9 D * ((smb_α F a c * β)⁻¹ * ((∑ y, Q x y) * smb_κ F a t x + (∑ y, Q x y) * ∑ z, J x z * smb_κ F a t z + ∑ y, Q x y * smb_κ F a t y) + (∑ y, Q x y) * sP) := by
      rw [sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun y _ => by unfold smb_Bd smb_Kt; ring
    rw [e]
    have := row x
    gcongr
  calc _ ≤ a ^ 3 * ∑ x, |v x| * (smb_c9 D * ((smb_α F a c * β)⁻¹ * (q * smb_κ F a t x + q * ∑ z, J x z * smb_κ F a t z + ∑ y, Q x y * smb_κ F a t y) + q * sP)) := by gcongr with x _; exact pt x
    _ = smb_c9 D * ((smb_α F a c * β)⁻¹ * (q * (a ^ 3 * ∑ x, |v x| * smb_κ F a t x) + q * (a ^ 3 * ∑ x, |v x| * ∑ z, J x z * smb_κ F a t z) + a ^ 3 * ∑ x, |v x| * ∑ y, Q x y * smb_κ F a t y) + q * sP * (a ^ 3 * ∑ x, |v x|)) := by
        generalize (fun x => ∑ z, J x z * smb_κ F a t z) = f1
        have : ∀ x, |v x| * (smb_c9 D * ((smb_α F a c * β)⁻¹ * (q * smb_κ F a t x + q * ∑ z, J x z * smb_κ F a t z + ∑ y, Q x y * smb_κ F a t y) + q * sP)) =
          smb_c9 D * (smb_α F a c * β)⁻¹ * q * (|v x| * smb_κ F a t x) + smb_c9 D * (smb_α F a c * β)⁻¹ * q * (|v x| * ∑ z, J x z * smb_κ F a t z) + smb_c9 D * (smb_α F a c * β)⁻¹ * (|v x| * ∑ y, Q x y * smb_κ F a t y) + smb_c9 D * q * sP * |v x| := fun x => by ring
        simp only [this, sum_add_distrib, ← mul_sum]; ring
    _ ≤ smb_c9 D * ((smb_α F a c * β)⁻¹ * (q * (2049 * 1 * smb_T F a t R) + q * (2049 * 2 * smb_T F a t R) + 2049 * q * smb_T F a t R) + q * sP * (a ^ 3 * ∑ x, |v x|)) := by gcongr
    _ = _ := by unfold smb_V; field_simp; ring

/-! ## The gradient kernel -/
lemma smb_Lu_tr (tru : ∀ x y z, u (x + z) (y + z) = u x y) (x y z : F.Site a) : smb_Lu F a u (x + z) (y + z) = smb_Lu F a u x y := by
  unfold smb_Lu
  refine sum_congr rfl fun μ _ => ?_
  rw [smb_L_ap, smb_L_ap, tru, show y + z + Pi.single μ 1 = y + Pi.single μ 1 + z by abel, tru, show y + z - Pi.single μ 1 = y - Pi.single μ 1 + z by abel, tru]
lemma smb_Lu_rng {r : ℕ} (us : ∀ x y, u x y ≠ 0 → y ∈ smb_cu x r) (x y : F.Site a) (h : smb_Lu F a u x y ≠ 0) : y ∈ smb_cu x (r + 2) := by
  obtain ⟨μ, _, hμ⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [smb_L_eq] at hμ
  have h2 : norm_diffs ![(μ, true), (μ, false)] (u x) y ≠ 0 := by
    intro h3; apply hμ
    simp [norm_diffs] at h3
    simp [h3]
  obtain ⟨z, hz, h4⟩ := smb_diffs_loc _ _ _ h2
  exact smb_cu_tri (us x z h4) (smb_cu_symm.1 hz)
end Rg
