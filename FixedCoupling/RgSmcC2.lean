import FixedCoupling.RgSmcC1
import FixedCoupling.RgSmcB11
/-!
# Prop. A, part C2: `U = a 𝔨 g` for `g = Ω·cut`: size, support, `U - a g`, `ΔU`; `𝔨ᵀ = 𝔨`, `𝔨ᵀ(a³Ω³)`; the lump for `|y| ≤ 𝖫`
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- `H` commutes with translation invariant matrices. -/
lemma smc_H_comm {n : ℕ} [NeZero n] {M : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ} (hM : ∀ x y z, M (x + z) (y + z) = M x y) (h : norm_Site 4 n → ℝ) : smc_H (M *ᵥ h) = M *ᵥ smc_H h := by
  have sh : ∀ x e, (M *ᵥ h) (x + e) = ∑ z, M x z * h (z + e) := fun x e => by
    unfold mulVec dotProduct
    rw [← Equiv.sum_comp (Equiv.addRight e)]
    exact sum_congr rfl fun z _ => by simp only [Equiv.coe_addRight]; rw [hM]
  funext x
  have sh' : ∀ e, (M *ᵥ h) (x - e) = ∑ z, M x z * h (z - e) := fun e => by rw [sub_eq_add_neg, sh]; simp only [sub_eq_add_neg]
  unfold smc_H
  simp only [sh, sh']
  simp only [mulVec, dotProduct, mul_add, sum_add_distrib, mul_sum, mul_sub, sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun z _ => by ring
  · rw [sum_comm (s := (univ : Finset (norm_Site 4 n))), sum_comm (s := (univ : Finset (norm_Site 4 n))), sum_comm (s := (univ : Finset (norm_Site 4 n)))]
    congr 2
    exact sum_congr rfl fun i _ => sum_congr rfl fun z _ => by ring

lemma smc_kt (B : sm_Base F) (ok : sma_Ok F a) (tr : ∀ x y z, F.C1 a (x + z) (y + z) = F.C1 a x y) (h : F.Site a → ℝ) : (F.kk a)ᵀ *ᵥ h = F.kk a *ᵥ h := by
  have s0 : (F.C0 a)ᵀ = F.C0 a := by ext x y; rw [transpose_apply, smc_C0eq]; exact smc_C_symm _ _
  have s1 : (F.C1 a)ᵀ = F.C1 a := by
    have := (sma_pd B ok).1.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  unfold sm_Fam.kk
  rw [transpose_mul, transpose_nonsing_inv, s0, s1, ← mulVec_mulVec, ← mulVec_mulVec, smc_C0inv, smc_C0inv]
  exact smc_H_comm tr h

/-- `𝔨ᵀh - h = -(C₀ - C₁) H h`. -/
lemma smc_kf_eq (B : sm_Base F) (ok : sma_Ok F a) (a0 : 0 < a) (tr : ∀ x y z, F.C1 a (x + z) (y + z) = F.C1 a x y) (h : F.Site a → ℝ) (u : F.Site a) : F.kf a h u = h u - ∑ z, (F.C0 a - F.C1 a) u z * smc_H h z := by
  have e1 : F.kf a h u = ((F.kk a)ᵀ *ᵥ h) u := by
    unfold sm_Fam.kf mulVec dotProduct; exact sum_congr rfl fun x _ => mul_comm _ _
  have e2 := smc_Ug (F := F) h u
  rw [smc_Umat] at e2
  rw [e1, smc_kt B ok tr]
  exact mul_left_cancel₀ a0.ne' e2

/-- Size of a slow function under `C₀ - C₁`. -/
lemma smc_W_slow (a0 : 0 < a) (s1 : 1 ≤ smb_s F a) {K : ℝ} (K0 : 0 ≤ K)
    (hW : ∀ x y : F.Site a, |(F.C0 a - F.C1 a) x y| ≤ if (cov_len (y - x) : ℝ) < smb_s F a then K * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ else 0) {f : F.Site a → ℝ} {y : F.Site a} {c : ℝ} (c0 : 0 ≤ c)
    (hf : ∀ z, F.dst a y z ≤ a * smb_s F a → |f z| ≤ c) : |∑ z, (F.C0 a - F.C1 a) y z * f z| ≤ 1000 * K * (smb_s F a : ℝ) ^ 2 * c := by
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast s1
  calc _ ≤ ∑ z, |(F.C0 a - F.C1 a) y z| * |f z| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => (abs_mul _ _).le)
    _ ≤ ∑ z with (cov_len (z - y) : ℝ) < smb_s F a, K * ((1 + (cov_len (z - y) : ℝ)) ^ 2)⁻¹ * c := by
        rw [sum_filter]
        refine sum_le_sum fun z _ => ?_
        have h := hW y z
        split_ifs at h ⊢ with q
        · exact mul_le_mul h (hf z (mul_le_mul_of_nonneg_left q.le a0.le)) (abs_nonneg _) (by positivity)
        · rw [abs_nonpos_iff.1 h, abs_zero, zero_mul]
    _ = K * c * ∑ z with (cov_len (z - y) : ℝ) < smb_s F a, ((1 + (cov_len (z - y) : ℝ)) ^ 2)⁻¹ := by rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    _ = K * c * ∑ z : F.Site a with (cov_len z : ℝ) < smb_s F a, ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ := by
        congr 1; rw [sum_filter, sum_filter]
        exact Equiv.sum_comp (Equiv.subRight y) fun z : F.Site a => if (cov_len z : ℝ) < smb_s F a then ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ else 0
    _ ≤ K * c * (1000 * (smb_s F a : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (smb_len_sum s1 _ fun z hz => (mem_filter.1 hz).2) (by positivity)
    _ = _ := by ring

lemma smc_O_near (a0 : 0 < a) {y z : F.Site a} (h : F.dst a y z ≤ 1) : F.Om a z ≤ 8 * F.Om a y := by
  have h1 := smc_O_harn a0 z y
  rw [smc_d_symm] at h1
  have d0 := smc_d_nn a0.le y z
  have oy := (smc_O_pos (a := a) y).le
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ oy)
  change smc_d a y z ≤ 1 at h; nlinarith

/-- **`𝔨ᵀ(a³Ω³) = a³Ω³ + O(Λ⁻²)`** away from the faces, bounded everywhere. -/
theorem smc_kf_O3 (B : sm_Base F) (ok : sma_Ok F a) (a0 : 0 < a) (a1 : a ≤ 1 / 4) (s1 : 1 ≤ smb_s F a) (as : a * smb_s F a ≤ 1) (sd : 16 ≤ F.side a) (tr : ∀ x y z, F.C1 a (x + z) (y + z) = F.C1 a x y) {K : ℝ} (K0 : 0 ≤ K)
    (hW : ∀ x y : F.Site a, |(F.C0 a - F.C1 a) x y| ≤ if (cov_len (y - x) : ℝ) < smb_s F a then K * ((1 + (cov_len (y - x) : ℝ)) ^ 2)⁻¹ else 0) (u : F.Site a) (hu : 16 * F.nr a u ≤ F.side a) :
    |F.kf a (fun x => a ^ 3 * F.O3 a x) u - a ^ 3 * F.O3 a u| ≤ 256000000 * K * (a * smb_s F a) ^ 2 * (a ^ 3 * F.O3 a u) := by
  have es : F.side a = a * ((F.L ^ F.N a : ℕ) : ℝ) := by unfold sm_Fam.side; push_cast; rfl
  have hn : 12 ≤ F.L ^ F.N a := by
    have : (12 : ℝ) ≤ ((F.L ^ F.N a : ℕ) : ℝ) := by rw [es] at sd; nlinarith [(Nat.cast_nonneg (F.L ^ F.N a) : (0 : ℝ) ≤ _)]
    exact_mod_cast this
  have o := smc_O_pos (a := a) u
  rw [smc_kf_eq B ok a0 tr, sub_sub_cancel_left, abs_neg]
  have h := smc_W_slow (F := F) a0 s1 K0 hW (f := smc_H fun x : F.Site a => a ^ 3 * F.O3 a x) (y := u) (c := a ^ 3 * (500 * a ^ 2 * (8 * F.Om a u) ^ 3)) (by change 0 < F.Om a u at o; positivity) fun z hz => by
    have e : smc_H (fun x : F.Site a => a ^ 3 * F.O3 a x) z = a ^ 3 * smc_H (fun x => smc_O a x ^ 3) z := by
      unfold smc_H; rw [mul_add, mul_sum]
      congr 1
      · change _ * (a ^ 3 * smc_O a z ^ 3) = _; ring
      · exact sum_congr rfl fun i _ => by change 2 * (a ^ 3 * smc_O a z ^ 3) - a ^ 3 * smc_O a _ ^ 3 - a ^ 3 * smc_O a _ ^ 3 = _; ring
    have hz1 : F.dst a u z ≤ 1 := hz.trans as
    have r : F.nr a z ≤ F.nr a u + 1 := (smc_r_tri a0 u z).trans (add_le_add_right hz1 _)
    have h1 := smc_H_O3 a0 a1 hn z (by rw [← es]; change 8 * F.nr a z ≤ _; linarith) (by rw [← es]; linarith)
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
    have := smc_O_near a0 hz1
    have oz := (smc_O_pos (a := a) z).le
    change _ * F.Om a z ^ 3 ≤ _
    change 0 ≤ F.Om a z at oz
    gcongr
  refine h.trans (le_of_eq ?_)
  unfold sm_Fam.O3; ring
end Rg
