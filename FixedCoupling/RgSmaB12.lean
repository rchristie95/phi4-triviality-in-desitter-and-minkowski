import FixedCoupling.RgSmDef2
import FixedCoupling.RgSmaA8
import FixedCoupling.RgSmaB10
import FixedCoupling.RgSmaB11

/-!
# Package P2, part 11: the fields of `sm_LP` at one spacing
-/
open Finset Filter Topology Matrix FlatTriviality
namespace Rg

section
variable {M : ℕ} [NeZero M]

/-- `u = C₁(δ - J)`. -/
noncomputable def sma_u (g J : (Fin 4 → ZMod M) → ℝ) (z : Fin 4 → ZMod M) : ℝ := g z - sma_cv J g z

lemma sma_St_of {b : Fin 4 → ℤ} (hb : cov_IsStep b) : sma_St (mom_pr M b) := by
  obtain ⟨i, rfl | rfl⟩ := hb
  · exact ⟨i, Or.inl (crB_pr_unit i)⟩
  · exact ⟨i, Or.inr (by rw [map_neg, crB_pr_unit])⟩

lemma sma_u_diffs (g J : (Fin 4 → ZMod M) → ℝ) (as : List (Fin 4 → ZMod M)) (z : Fin 4 → ZMod M) : cov_diffs as (sma_u g J) z = cov_diffs as g z - sma_cv J (cov_diffs as g) z := by
  unfold sma_u
  rw [sma_diffs_sub, sma_cv_diffs]; rfl

lemma sma_u_kg (m2 : ℝ) (g J : (Fin 4 → ZMod M) → ℝ) (z : Fin 4 → ZMod M) : sma_kg m2 (sma_u g J) z = sma_kg m2 g z - sma_cv J (sma_kg m2 g) z := by
  rw [← sma_kg_cv]; unfold sma_kg sma_u; simp only [Fin.sum_univ_four]; ring

/-- `∑ |J ∗ f| ≤ ∑ |f|`. -/
lemma sma_cv_L1 {J f : (Fin 4 → ZMod M) → ℝ} (J0 : ∀ z, 0 ≤ J z) (Js : ∑ z, J z ≤ 1) : ∑ z, |sma_cv J f z| ≤ ∑ z, |f z| := by
  have h : ∀ z, |sma_cv J f z| ≤ sma_cv J (fun z => |f z|) z := fun z => (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun w _ => by rw [abs_mul, abs_of_nonneg (J0 w)]))
  refine (sum_le_sum fun z _ => h z).trans ?_
  rw [sma_cv_sum]
  exact mul_le_of_le_one_left (sum_nonneg fun _ _ => abs_nonneg _) Js

/-- `∫ |Δu| ≤ C`. -/
lemma sma_u_L1 {m2 ρ C S Cg Ck : ℝ} {G g J V : (Fin 4 → ZMod M) → ℝ} {Nd : ℕ} (P : sma_JV m2 G ρ C Nd J V) (C1 : 1 ≤ C) (S1 : 1 ≤ S) (hS : S ≤ ρ) (hm : 0 ≤ m2) (hmρ : m2 * ρ ^ 2 ≤ 1)
    (Cg0 : 0 ≤ Cg) (hg : ∀ z, |g z| ≤ Cg / max S (cov_len z : ℝ) ^ 2) (Ck0 : 0 ≤ Ck) (hk : ∀ z, |sma_kg m2 g z| ≤ Ck / S ^ 4) (hr : ∀ z, sma_kg m2 g z ≠ 0 → (cov_len z : ℝ) ≤ Ck * S)
    (ur : ∀ z, sma_u g J z ≠ 0 → (cov_len z : ℝ) ≤ (C + 1) * ρ) :
    ∑ z, |∑ i, (2 * sma_u g J z - sma_u g J (z + cov_unit M i) - sma_u g J (z - cov_unit M i))| ≤ 2 * ((2 * Ck + 1) ^ 4 * Ck) + 4 * (Cg + 360000 * C ^ 5 * Cg) * (2500 * (C + 1) ^ 2) := by
  have r1 : 1 ≤ ρ := S1.trans hS
  have S0 : 0 < S := by linarith
  have e : ∀ z, ∑ i, (2 * sma_u g J z - sma_u g J (z + cov_unit M i) - sma_u g J (z - cov_unit M i)) = (sma_kg m2 g z - sma_cv J (sma_kg m2 g) z) - m2 * sma_u g J z := fun z => by
    rw [← sma_u_kg, sma_kg]; ring
  have k1 : ∑ z, |sma_kg m2 g z| ≤ (2 * Ck + 1) ^ 4 * Ck := by
    refine (sma_ball (r := Ck * S) (by positivity) (by positivity) hk hr).trans ?_
    calc _ ≤ ((2 * Ck + 1) * S) ^ 4 * (Ck / S ^ 4) := by gcongr; nlinarith
      _ = _ := by field_simp
  have k2 := (sma_cv_L1 (f := sma_kg m2 g) P.J0 P.Js).trans k1
  set U := Cg + 360000 * C ^ 5 * Cg with hU
  have U0 : 0 ≤ U := by positivity
  have ub : ∀ z, |sma_u g J z| ≤ U / max S (cov_len z : ℝ) ^ 2 := fun z => by
    refine (abs_sub _ _).trans ((add_le_add (hg z) (sma_cv_all P C1 S1 hS Cg0 hg z)).trans (le_of_eq ?_))
    rw [hU, add_div]
  have k3 : ∑ z, |sma_u g J z| ≤ 4 * U * (2500 * ((C + 1) * ρ) ^ 2) := by
    have h : ∀ z, |sma_u g J z| ≤ 4 * U * if (cov_len z : ℝ) ≤ (C + 1) * ρ then ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ else 0 := fun z => by
      split_ifs with q
      · exact sma_mx1 P C1 S1 hS U0 ub z
      · rw [mul_zero]; exact le_of_eq (abs_eq_zero.2 (by by_contra hc; exact q (ur z hc)))
    refine (sum_le_sum fun z _ => h z).trans ?_
    rw [← mul_sum, ← sum_filter]
    exact mul_le_mul_of_nonneg_left (sma_W2 (by nlinarith)) (by positivity)
  have t : ∀ z, |(sma_kg m2 g z - sma_cv J (sma_kg m2 g) z) - m2 * sma_u g J z| ≤ |sma_kg m2 g z| + |sma_cv J (sma_kg m2 g) z| + m2 * |sma_u g J z| := fun z => by
    refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_of_eq ?_))
    rw [abs_mul, abs_of_nonneg hm]
  simp only [e]
  refine (sum_le_sum fun z _ => t z).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  have k4 : m2 * ∑ z, |sma_u g J z| ≤ 4 * U * (2500 * (C + 1) ^ 2) := by
    calc _ ≤ m2 * (4 * U * (2500 * ((C + 1) * ρ) ^ 2)) := by gcongr
      _ = (m2 * ρ ^ 2) * (4 * U * (2500 * (C + 1) ^ 2)) := by ring
      _ ≤ 1 * (4 * U * (2500 * (C + 1) ^ 2)) := by gcongr
      _ = _ := one_mul _
  linarith
end

section
variable {F : sm_Fam} (B : sm_Base F) {a : ℝ} (h : sma_Ok F a)
include B h
/-- `C₁ (δ_x - J_x) = u_x`. -/
lemma sma_LPeq (J : F.Site a → ℝ) (x y : F.Site a) :
    (F.C1 a)⁻¹.mulVec (fun y => sma_u (sma_g F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2)) J (y - x)) y = (if y = x then 1 else 0) - J (y - x) := by
  set g := sma_g F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2) with hg
  have ev : ∀ z, g (-z) = g z := fun z => crB_G_neg _ _ z
  have e : (fun y => sma_u g J (y - x)) = F.C1 a *ᵥ fun y => (if y = x then 1 else 0) - J (y - x) := by
    funext y
    rw [sma_C1eq B h, mulVec, dotProduct]
    simp only [sma_C1, Matrix.of_apply, ← hg, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    unfold sma_u sma_cv
    congr 1
    · rw [← ev, neg_sub]
    · rw [← Equiv.sum_comp (Equiv.subRight x)]
      refine sum_congr rfl fun w _ => ?_
      simp only [Equiv.subRight_apply]
      rw [mul_comm, ← ev (w - y)]; congr 2; abel
  rw [e, mulVec_mulVec, nonsing_inv_mul _ (sma_pd B h).1.det_pos.ne'.isUnit, one_mulVec]

/-- The range of `u`. -/
lemma sma_u_rng {J V : F.Site a → ℝ} {ρ C : ℝ} {Nd : ℕ} (P : sma_JV (F.m2 a) (sma_Gk (F.L ^ F.N a) (F.m2 a)) ρ C Nd J V) (r1 : 0 ≤ C * ρ) (hS : (F.L : ℝ) ^ (F.J a + F.m a) ≤ ρ) (z : F.Site a)
    (hz : sma_u (sma_g F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2)) J z ≠ 0) : (cov_len z : ℝ) ≤ (C + 1) * ρ := by
  have T0 := sma_T0 B h
  set T := (F.L : ℝ) ^ (F.J a + F.m a) / 2 with hT
  set g := sma_g F.Nc (F.L ^ F.N a) (F.m2 a) T with hg
  set w : F.Site a → ℝ := fun z => sma_W F.Nc (F.L ^ F.N a) (F.m2 a) T 0 z with hw
  have sp : ∀ z, sma_Gk (F.L ^ F.N a) (F.m2 a) z = g z + w z := fun z => sma_Gk_split (sma_Nc B) (sma_m0 B a) (sma_m1 B a) T0 z
  have wr : ∀ z, w z ≠ 0 → (cov_len z : ℝ) ≤ T := fun z hz => by simpa using sma_W_rng T0 hz
  have e : sma_u g J z = V z - w z + sma_cv J w z := by
    have h1 := P.cv z
    have h2 : sma_cv J (sma_Gk (F.L ^ F.N a) (F.m2 a)) z = sma_cv J g z + sma_cv J w z := by
      unfold sma_cv; rw [← sum_add_distrib]; exact sum_congr rfl fun w _ => by rw [sp]; ring
    rw [h2, sp] at h1
    unfold sma_u; linarith
  by_contra hc
  push Not at hc
  apply hz
  have q1 : V z = 0 := by by_contra q; have := P.Vr z q; linarith
  have q2 : w z = 0 := by by_contra q; have := wr z q; linarith
  have q3 : sma_cv J w z = 0 := by by_contra q; have := sma_cv_ne P.Jr wr z q; linarith
  rw [e, q1, q2, q3]; ring
end
end Rg
