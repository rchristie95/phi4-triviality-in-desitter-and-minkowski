import FixedCoupling.RgSmaB7

/-!
# Package P2, part 7: the average `J` with `Nd` differences and the potential `V`, for a propagator with the properties `sma_Pr`
-/
open Finset
namespace Rg

/-- The output: `J ≥ 0`, `V ≥ 0`, both of range `Cρ`, `(-Δ+m²)V = δ - J`, `J ∗ G = G - V`. -/
structure sma_JV {M : ℕ} [NeZero M] (m2 : ℝ) (G : (Fin 4 → ZMod M) → ℝ) (ρ C : ℝ) (Nd : ℕ) (J V : (Fin 4 → ZMod M) → ℝ) : Prop where
  J0 : ∀ z, 0 ≤ J z
  V0 : ∀ z, 0 ≤ V z
  kg : ∀ z, sma_kg m2 V z = (if z = 0 then 1 else 0) - J z
  cv : ∀ z, sma_cv J G z = G z - V z
  Jr : ∀ z, J z ≠ 0 → (cov_len z : ℝ) ≤ C * ρ
  Vr : ∀ z, V z ≠ 0 → (cov_len z : ℝ) ≤ C * ρ
  Js : ∑ z, J z ≤ 1
  Vs : ∑ z, V z ≤ C * ρ ^ 2
  Jd : ∀ as : List (Fin 4 → ZMod M), (∀ b ∈ as, sma_St b) → as.length ≤ Nd → ∀ z, |cov_diffs as J z| ≤ C / ρ ^ (4 + as.length)

theorem sma_core (Nd : ℕ) {K1 c1 : ℝ} (h1 : 1 ≤ K1) (c0 : 0 < c1) (c2 : c1 ≤ 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (m2 : ℝ) (G : (Fin 4 → ZMod M) → ℝ) (ρ : ℝ),
    sma_Pr m2 G K1 → 1 ≤ ρ → 4 ≤ c1 * ρ → m2 * ρ ^ 2 ≤ 1 → (∀ z, (cov_len z : ℝ) ≤ c1 * ρ → 2 ≤ ρ ^ 2 * G z) → ∃ J V, sma_JV m2 G ρ C Nd J V := by
  obtain ⟨η, θ, K, H⟩ := sma_eta
  obtain ⟨C0, hC0, hB⟩ := sma_j_bd H h1 c0 c2
  set B : ℝ := (2 * K1 + 5) ^ 4 * C0 with hBd
  have B0 : 0 ≤ B := by positivity
  have p1 : 0 ≤ ((Nd:ℝ) + 1) * (K1 + 2) := by positivity
  have p2 : 0 ≤ ((Nd:ℝ) + 1) * (2500 * K1 ^ 3) := by positivity
  have p3 : 0 ≤ C0 * (1 + B) ^ Nd := by positivity
  refine ⟨1 + (Nd + 1) * (K1 + 2) + (Nd + 1) * (2500 * K1 ^ 3) + C0 * (1 + B) ^ Nd, by linarith, fun M _ m2 G ρ P hρ hc hm low => ?_⟩
  have r0 : 0 < ρ := by linarith
  set j := sma_kg m2 (sma_F η G ρ) with hj
  set v := fun z => G z - sma_F η G ρ z with hv
  have bd := hB M m2 G ρ P hρ hc hm low
  have j0 : ∀ z, 0 ≤ j z := sma_j_nn H P hρ
  have v0 : ∀ z, 0 ≤ v z := fun z => (sma_v_ok H P hρ z).1
  have jr : ∀ z, j z ≠ 0 → (cov_len z : ℝ) ≤ (K1 + 2) * ρ := fun z hz => (sma_j_rng H P hρ hz).trans (by nlinarith)
  have vr1 : ∀ z, v z ≠ 0 → (cov_len z : ℝ) ≤ K1 * ρ := fun z => (sma_v_ok H P hρ z).2.2
  have vr : ∀ z, v z ≠ 0 → (cov_len z : ℝ) ≤ (K1 + 2) * ρ := fun z hz => (vr1 z hz).trans (by nlinarith)
  have cv : ∀ z, sma_cv j G z = G z - v z := fun z => by
    rw [hj, sma_kg_parts, funext P.eq, sma_cv_delta]; simp only [hv]; ring
  have kv : ∀ z, sma_kg m2 v z = (if z = 0 then 1 else 0) - j z := sma_kgV P.eq cv 0
  have s1 : ∑ z, j z ≤ 1 := by
    have a := sma_kg_sum m2 v
    have b : ∑ z, sma_kg m2 v z = 1 - ∑ z, j z := by
      rw [sum_congr rfl fun z _ => kv z, sum_sub_distrib]; simp
    have c : 0 ≤ m2 * ∑ z, v z := mul_nonneg P.m (sum_nonneg fun z _ => v0 z)
    linarith
  have vs : ∑ z, v z ≤ 2500 * K1 ^ 3 * ρ ^ 2 := by
    have e : ∑ z, v z ≤ ∑ z : Fin 4 → ZMod M with (cov_len z : ℝ) ≤ K1 * ρ, K1 * ((1 + (cov_len z : ℝ)) ^ 2)⁻¹ := by
      rw [sum_filter]
      refine sum_le_sum fun z _ => ?_
      split_ifs with h
      · exact ((sma_v_ok H P hρ z).2.1).trans ((P.G1 z).trans (le_of_eq (div_eq_mul_inv _ _)))
      · exact le_of_eq (by by_contra hz; exact h (vr1 z hz))
    refine e.trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sma_W2 (one_le_mul_of_one_le_of_one_le h1 hρ)) (by linarith)).trans (le_of_eq (by ring))
  have dj : ∀ b, sma_St b → ∑ w, |j (w + b) - j w| ≤ B / ρ := fun b hb => by
    have rr : ∀ z, j (z + b) - j z ≠ 0 → (cov_len z : ℝ) ≤ (K1 + 2) * ρ := fun z hz => by
      by_cases h : j z = 0
      · have h2 : j (z + b) ≠ 0 := fun q => hz (by rw [q, h, sub_zero])
        have := sma_j_rng H P hρ h2
        have := (sma_St_len hb z).2
        nlinarith
      · exact jr z h
    refine (sma_ball (A := C0 / ρ ^ 5) (r := (K1 + 2) * ρ) (by positivity) (by positivity) (fun z => (bd z).2 b hb) rr).trans ?_
    calc _ ≤ ((2 * K1 + 5) * ρ) ^ 4 * (C0 / ρ ^ 5) := by gcongr; nlinarith
      _ = _ := by rw [hBd]; field_simp
  have jA : ∀ z, j z ≤ C0 / ρ ^ 4 := fun z => (le_abs_self _).trans (bd z).1
  have rng : ((Nd:ℝ) + 1) * ((K1 + 2) * ρ) ≤ (1 + (Nd + 1) * (K1 + 2) + (Nd + 1) * (2500 * K1 ^ 3) + C0 * (1 + B) ^ Nd) * ρ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) r0.le
  refine ⟨sma_Jk j Nd, sma_Vk j v Nd, sma_Jk_nn j0 Nd, sma_Vk_nn j0 v0 Nd, sma_kgV P.eq cv Nd, sma_JkG cv Nd, fun z hz => (sma_Jk_rng jr Nd z hz).trans rng,
    fun z hz => (sma_Vk_rng (by positivity) jr vr Nd z hz).trans rng, sma_Jk_sum j0 s1 Nd, ?_, fun as has hl z => ?_⟩
  · refine (sma_Vk_sum j0 v0 s1 Nd).trans ?_
    calc _ ≤ ((Nd:ℝ) + 1) * (2500 * K1 ^ 3 * ρ ^ 2) := by gcongr
      _ = ((Nd:ℝ) + 1) * (2500 * K1 ^ 3) * ρ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine (sma_Jk_diffs (by positivity) (by positivity) j0 s1 jA dj Nd as has hl z).trans ?_
    have e : C0 / ρ ^ 4 * (B / ρ) ^ as.length = C0 * B ^ as.length / ρ ^ (4 + as.length) := by rw [div_pow, pow_add]; field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have q : B ^ as.length ≤ (1 + B) ^ Nd := (pow_le_pow_left₀ B0 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) hl)
    have := mul_le_mul_of_nonneg_left q hC0
    linarith
end Rg
