import FixedCoupling.RgSmaB5

/-!
# Package P2, part 5: `|j| ≤ Cρ⁻⁴`, `|∇j| ≤ Cρ⁻⁵`
-/
open Finset
namespace Rg

section
variable {M : ℕ} [NeZero M] {η θ : ℝ → ℝ} {K : ℝ} (H : sma_Eta η θ K) {m2 K1 : ℝ} {G : (Fin 4 → ZMod M) → ℝ} (P : sma_Pr m2 G K1) {ρ : ℝ} (hρ : 1 ≤ ρ)
include H P hρ

lemma sma_inner {z : Fin 4 → ZMod M} (hz : 2 ≤ ρ ^ 2 * G z) (hb : ∀ b, sma_St b → 2 ≤ ρ ^ 2 * G (z + b)) : sma_kg m2 (sma_F η G ρ) z = m2 * ((ρ ^ 2)⁻¹ * η 2) := by
  have E : ∀ b, sma_St b → sma_Er η θ G ρ b z = 0 := fun b h => by
    unfold sma_Er
    have e : ρ ^ 2 * G z + ρ ^ 2 * (G (z + b) - G z) = ρ ^ 2 * G (z + b) := by ring
    rw [e, (H.hi _ (hb b h)).1, (H.hi _ hz).1, (H.hi _ hz).2]; ring
  rw [sma_j_eq (θ := θ) P hρ z, sum_eq_zero fun i _ => by rw [E _ ⟨i, Or.inl rfl⟩, E _ ⟨i, Or.inr rfl⟩, add_zero], (H.hi _ hz).1, (H.hi _ hz).2]
  ring

/-- Far from the origin, with one constant `A`. -/
lemma sma_outer {A q : ℝ} (hA : 1 ≤ A) (hq : 1 ≤ q) (hAq : A = K1 * q ^ 4) (hm : m2 * ρ ^ 2 ≤ 1) {z : Fin 4 → ZMod M} (hz : ρ ≤ q * (1 + (cov_len z : ℝ))) (z0 : z ≠ 0) :
    |sma_kg m2 (sma_F η G ρ) z| ≤ (8 * K * A ^ 2 + 4 * K * A) / ρ ^ 4 ∧
    ∀ b, sma_St b → z + b ≠ 0 → |sma_kg m2 (sma_F η G ρ) (z + b) - sma_kg m2 (sma_F η G ρ) z| ≤ (24 * K * A ^ 2 + 8 * K * A ^ 3 + 4 * K * A) / ρ ^ 5 := by
  have r0 : 0 < ρ := by linarith
  have r2 : 0 < ρ ^ 2 := by positivity
  have k1 := H.K1
  have k2 := P.K
  set l : ℝ := 1 + (cov_len z : ℝ) with hl
  have l0 : 0 < l := by positivity
  have pw : ∀ k ≤ 4, K1 / l ^ k ≤ A / ρ ^ k := fun k hk => by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ρ ^ k ≤ q ^ k * l ^ k := by rw [← mul_pow]; gcongr
    have h2 : q ^ k ≤ q ^ 4 := pow_le_pow_right₀ hq hk
    calc K1 * ρ ^ k ≤ K1 * (q ^ k * l ^ k) := by gcongr
      _ ≤ K1 * (q ^ 4 * l ^ k) := by gcongr
      _ = A * l ^ k := by rw [hAq]; ring
  have t0 : ∀ w, 0 ≤ ρ ^ 2 * G w := fun w => mul_nonneg r2.le (P.G0 w)
  have tA : ρ ^ 2 * G z ≤ A := by
    have := (P.G1 z).trans (pw 2 (by norm_num))
    calc _ ≤ ρ ^ 2 * (A / ρ ^ 2) := by gcongr
      _ = A := by field_simp
  have dA : ∀ b, sma_St b → |ρ ^ 2 * (G (z + b) - G z)| ≤ A / ρ := fun b hb => by
    have := (P.G2 b hb z).trans (pw 3 (by norm_num))
    rw [abs_mul, abs_of_pos r2]
    calc _ ≤ ρ ^ 2 * (A / ρ ^ 3) := by gcongr
      _ = _ := by field_simp
  have ddA : ∀ b b', sma_St b → sma_St b' → |ρ ^ 2 * (G (z + b) - G z) - ρ ^ 2 * (G (z + b' + b) - G (z + b'))| ≤ A / ρ ^ 2 := fun b b' hb hb' => by
    have := (P.G3 b b' hb hb' z).trans (pw 4 le_rfl)
    rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos r2]
    calc _ ≤ ρ ^ 2 * (A / ρ ^ 4) := by gcongr
      _ = _ := by field_simp
  have s8 : ∀ (f : (Fin 4 → ZMod M) → ℝ) (B : ℝ), (∀ b, sma_St b → |f b| ≤ B) → |∑ i, (f (cov_unit M i) + f (-cov_unit M i))| ≤ 8 * B := fun f B hB => by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * B) fun i _ => ?_).trans (le_of_eq (by simp; ring)))
    have := hB _ ⟨i, Or.inl rfl⟩; have := hB _ ⟨i, Or.inr rfl⟩
    exact (abs_add_le _ _).trans (by linarith)
  have p0 : ∀ w, 0 ≤ (η (ρ ^ 2 * G w) - ρ ^ 2 * G w * θ (ρ ^ 2 * G w)) := fun w => (sma_eta_nn H (t0 w)).1
  have mr : m2 * (ρ ^ 2)⁻¹ ≤ 1 / ρ ^ 4 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ r2 (by positivity)]
    calc m2 * ρ ^ 4 = (m2 * ρ ^ 2) * ρ ^ 2 := by ring
      _ ≤ 1 * ρ ^ 2 := by gcongr
  have mr0 : 0 ≤ m2 * (ρ ^ 2)⁻¹ := mul_nonneg P.m (by positivity)
  constructor
  · rw [sma_j_eq (θ := θ) P hρ z, ite_eq_right z0, mul_zero, add_zero]
    refine (abs_add_le _ _).trans ?_
    have h1 := s8 (fun b => sma_Er η θ G ρ b z) (K * (A / ρ) ^ 2) fun b hb => by
      refine (H.e0 _ _).trans ?_
      have := dA b hb
      rw [← sq_abs]; gcongr
    have h2 : |m2 * ((ρ ^ 2)⁻¹ * (η (ρ ^ 2 * G z) - ρ ^ 2 * G z * θ (ρ ^ 2 * G z)))| ≤ 1 / ρ ^ 4 * (4 * K * A) := by
      rw [← mul_assoc, abs_mul, abs_of_nonneg mr0]
      have := H.p (t0 z) le_rfl
      rw [(H.lo 0 zero_le_one).1, zero_mul, sub_zero, sub_zero, sub_zero, abs_of_nonneg (t0 z)] at this
      have h3 := this.trans (show 4 * K * (ρ ^ 2 * G z) ≤ 4 * K * A by gcongr)
      gcongr
    rw [abs_neg, abs_mul, abs_of_pos (inv_pos.2 r2)]
    calc _ ≤ (ρ ^ 2)⁻¹ * (8 * (K * (A / ρ) ^ 2)) + 1 / ρ ^ 4 * (4 * K * A) := by gcongr
      _ = _ := by field_simp
  · intro b' hb' z1
    rw [sma_j_eq (θ := θ) P hρ z, sma_j_eq (θ := θ) P hρ (z + b'), ite_eq_right z0, ite_eq_right z1]
    have h1 := s8 (fun b => sma_Er η θ G ρ b z - sma_Er η θ G ρ b (z + b')) (K * (3 * A / ρ) * (A / ρ ^ 2) + K * (A / ρ) ^ 2 * (A / ρ)) fun b hb => by
      refine (H.e1 _ _ _ _).trans ?_
      have a1 := dA b hb
      have a2 := ddA b b' hb hb'
      have a3 : |ρ ^ 2 * (G (z + b' + b) - G (z + b'))| ≤ 2 * A / ρ := by
        have e := abs_sub_abs_le_abs_sub (ρ ^ 2 * (G (z + b' + b) - G (z + b'))) (ρ ^ 2 * (G (z + b) - G z))
        rw [abs_sub_comm] at e
        have : A / ρ ^ 2 ≤ A / ρ := by gcongr; nlinarith
        have : 2 * A / ρ = A / ρ + A / ρ := by ring
        linarith
      have a4 : |ρ ^ 2 * G z - ρ ^ 2 * G (z + b')| ≤ A / ρ := by rw [abs_sub_comm, ← mul_sub]; exact dA b' hb'
      have a5 : |ρ ^ 2 * (G (z + b) - G z)| + |ρ ^ 2 * (G (z + b' + b) - G (z + b'))| ≤ 3 * A / ρ := by
        have : 3 * A / ρ = A / ρ + 2 * A / ρ := by ring
        linarith
      rw [← sq_abs (ρ ^ 2 * (G (z + b) - G z))]
      gcongr
    have h2 : |m2 * (ρ ^ 2)⁻¹ * ((η (ρ ^ 2 * G (z + b')) - ρ ^ 2 * G (z + b') * θ (ρ ^ 2 * G (z + b'))) - (η (ρ ^ 2 * G z) - ρ ^ 2 * G z * θ (ρ ^ 2 * G z)))| ≤ 1 / ρ ^ 4 * (4 * K * (A / ρ)) := by
      rw [abs_mul, abs_of_nonneg mr0]
      have := H.p (t0 (z + b')) (t0 z)
      rw [← mul_sub] at this
      have h3 := this.trans (show 4 * K * |ρ ^ 2 * (G (z + b') - G z)| ≤ 4 * K * (A / ρ) by gcongr; exact dA b' hb')
      gcongr
    have e : ∀ s s' p p' : ℝ, -((ρ ^ 2)⁻¹ * s') + 0 + m2 * ((ρ ^ 2)⁻¹ * p') - (-((ρ ^ 2)⁻¹ * s) + 0 + m2 * ((ρ ^ 2)⁻¹ * p)) = (ρ ^ 2)⁻¹ * (s - s') + m2 * (ρ ^ 2)⁻¹ * (p' - p) := fun s s' p p' => by ring
    rw [mul_zero, mul_zero, e, ← sum_sub_distrib]
    simp only [add_sub_add_comm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (inv_pos.2 r2)]
    calc _ ≤ (ρ ^ 2)⁻¹ * (8 * (K * (3 * A / ρ) * (A / ρ ^ 2) + K * (A / ρ) ^ 2 * (A / ρ))) + 1 / ρ ^ 4 * (4 * K * (A / ρ)) := by gcongr
      _ = _ := by field_simp; ring
end

theorem sma_j_bd {η θ : ℝ → ℝ} {K : ℝ} (H : sma_Eta η θ K) {K1 c1 : ℝ} (h1 : 1 ≤ K1) (c0 : 0 < c1) (c2 : c1 ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (m2 : ℝ) (G : (Fin 4 → ZMod M) → ℝ) (ρ : ℝ),
    sma_Pr m2 G K1 → 1 ≤ ρ → 4 ≤ c1 * ρ → m2 * ρ ^ 2 ≤ 1 → (∀ z, (cov_len z : ℝ) ≤ c1 * ρ → 2 ≤ ρ ^ 2 * G z) →
    ∀ z, |sma_kg m2 (sma_F η G ρ) z| ≤ C / ρ ^ 4 ∧ ∀ b, sma_St b → |sma_kg m2 (sma_F η G ρ) (z + b) - sma_kg m2 (sma_F η G ρ) z| ≤ C / ρ ^ 5 := by
  set q := 2 / c1 with hq
  have q1 : 1 ≤ q := by rw [hq, le_div_iff₀ c0]; linarith
  set A := K1 * q ^ 4 with hA
  have A1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ q1)
  have k1 := H.K1
  refine ⟨2 + (24 * K * A ^ 2 + 8 * K * A ^ 3 + 4 * K * A), by positivity, fun M _ m2 G ρ P hρ hc hm low z => ?_⟩
  have r0 : 0 < ρ := by linarith
  have inn : ∀ w : Fin 4 → ZMod M, (cov_len w : ℝ) ≤ c1 * ρ - 1 → sma_kg m2 (sma_F η G ρ) w = m2 * ((ρ ^ 2)⁻¹ * η 2) := fun w hw =>
    sma_inner H P hρ (low w (by linarith)) fun b hb => low _ (by linarith [(sma_St_len hb w).1])
  have z0 : ∀ w : Fin 4 → ZMod M, (0:ℝ) < cov_len w → w ≠ 0 := fun w hw e => by rw [e, cov_len_ok.zero] at hw; simp at hw
  have out : c1 * ρ - 2 < (cov_len z : ℝ) → ρ ≤ q * (1 + (cov_len z : ℝ)) := fun h => by
    rw [hq, div_mul_eq_mul_div, le_div_iff₀ c0]; linarith
  constructor
  · by_cases h : (cov_len z : ℝ) ≤ c1 * ρ - 1
    · rw [inn z h]
      have e2 := sma_eta_nn H (zero_le_two (α := ℝ))
      rw [abs_of_nonneg (mul_nonneg P.m (mul_nonneg (by positivity) e2.2.1)), le_div_iff₀ (by positivity)]
      have : m2 * ((ρ ^ 2)⁻¹ * η 2) * ρ ^ 4 = (m2 * ρ ^ 2) * η 2 := by field_simp
      rw [this]
      have : (m2 * ρ ^ 2) * η 2 ≤ 1 * 2 := mul_le_mul hm e2.2.2 e2.2.1 zero_le_one
      have : 0 ≤ 24 * K * A ^ 2 + 8 * K * A ^ 3 + 4 * K * A := by positivity
      linarith
    · have := (sma_outer H P hρ A1 q1 hA hm (out (by linarith)) (z0 z (by linarith))).1
      refine this.trans ?_
      have h1 : 0 ≤ K * A ^ 2 := by positivity
      have h2 : 0 ≤ 8 * K * A ^ 3 := by positivity
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · intro b hb
    by_cases h : (cov_len z : ℝ) ≤ c1 * ρ - 2
    · rw [inn z (by linarith), inn (z + b) (by linarith [(sma_St_len hb z).1]), sub_self, abs_zero]; positivity
    · have := (sma_outer H P hρ A1 q1 hA hm (out (by linarith)) (z0 z (by linarith))).2 b hb (z0 _ (by linarith [(sma_St_len hb z).2]))
      refine this.trans ?_
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
end Rg
