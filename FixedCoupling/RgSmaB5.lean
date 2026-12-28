import FixedCoupling.RgSmaB2
import FixedCoupling.RgSmaA4

/-!
# Package P2, part 4: one factor `j = (-Δ+m²) F`, `F = ρ⁻² η(ρ² G)`

`j ≥ 0`, of range `Cρ`, `|j| ≤ Cρ⁻⁴`, `|∇j| ≤ Cρ⁻⁵`; `G - F ≥ 0` of range `Cρ`.
-/
open Finset
namespace Rg
variable {M : ℕ} [NeZero M]

def sma_St (b : Fin 4 → ZMod M) : Prop := ∃ i, b = cov_unit M i ∨ b = -cov_unit M i

lemma sma_St_len {b : Fin 4 → ZMod M} (hb : sma_St b) (z : Fin 4 → ZMod M) : (cov_len (z + b) : ℝ) ≤ cov_len z + 1 ∧ (cov_len z : ℝ) ≤ cov_len (z + b) + 1 := by
  have L := cov_len_ok (n := M)
  have h : cov_len b ≤ 1 := by
    obtain ⟨i, rfl | rfl⟩ := hb
    · exact L.step i
    · rw [L.neg]; exact L.step i
  have h1 := L.add z b
  have h2 := L.add (z + b) (-b)
  rw [add_neg_cancel_right, L.neg] at h2
  constructor
  · exact_mod_cast (by omega : cov_len (z + b) ≤ cov_len z + 1)
  · exact_mod_cast (by omega : cov_len z ≤ cov_len (z + b) + 1)

/-- What is used of the propagator of the torus. -/
structure sma_Pr (m2 : ℝ) (G : (Fin 4 → ZMod M) → ℝ) (K1 : ℝ) : Prop where
  K : 1 ≤ K1
  m : 0 ≤ m2
  eq : ∀ z, sma_kg m2 G z = if z = 0 then 1 else 0
  G0 : ∀ z, 0 ≤ G z
  G1 : ∀ z, G z ≤ K1 / (1 + (cov_len z : ℝ)) ^ 2
  G2 : ∀ b, sma_St b → ∀ z, |G (z + b) - G z| ≤ K1 / (1 + (cov_len z : ℝ)) ^ 3
  G3 : ∀ b b', sma_St b → sma_St b' → ∀ z, |(G (z + b' + b) - G (z + b')) - (G (z + b) - G z)| ≤ K1 / (1 + (cov_len z : ℝ)) ^ 4

noncomputable def sma_F (η : ℝ → ℝ) (G : (Fin 4 → ZMod M) → ℝ) (ρ : ℝ) (z : Fin 4 → ZMod M) : ℝ := (ρ ^ 2)⁻¹ * η (ρ ^ 2 * G z)
/-- The remainder in the direction `b`. -/
noncomputable def sma_Er (η θ : ℝ → ℝ) (G : (Fin 4 → ZMod M) → ℝ) (ρ : ℝ) (b z : Fin 4 → ZMod M) : ℝ :=
  η (ρ ^ 2 * G z + ρ ^ 2 * (G (z + b) - G z)) - η (ρ ^ 2 * G z) - θ (ρ ^ 2 * G z) * (ρ ^ 2 * (G (z + b) - G z))

section
variable {η θ : ℝ → ℝ} {K : ℝ} (H : sma_Eta η θ K) {m2 K1 : ℝ} {G : (Fin 4 → ZMod M) → ℝ} (P : sma_Pr m2 G K1) {ρ : ℝ} (hρ : 1 ≤ ρ)
include H
lemma sma_eta_nn {t : ℝ} (t0 : 0 ≤ t) : 0 ≤ η t - t * θ t ∧ 0 ≤ η t ∧ η t ≤ t := by
  have a := H.conc t 0
  have b := H.conc 0 t
  rw [(H.lo 0 zero_le_one).1] at a b
  rw [(H.lo 0 zero_le_one).2] at b
  have := mul_nonneg t0 (H.t0 t)
  refine ⟨by linarith, by linarith, by linarith⟩

include P hρ
omit H in
lemma sma_j_eq (z : Fin 4 → ZMod M) : sma_kg m2 (sma_F η G ρ) z = -((ρ ^ 2)⁻¹ * ∑ i, (sma_Er η θ G ρ (cov_unit M i) z + sma_Er η θ G ρ (-cov_unit M i) z)) + θ (ρ ^ 2 * G z) * (if z = 0 then 1 else 0)
    + m2 * ((ρ ^ 2)⁻¹ * (η (ρ ^ 2 * G z) - ρ ^ 2 * G z * θ (ρ ^ 2 * G z))) := by
  have r : ρ ^ 2 ≠ 0 := by positivity
  rw [← P.eq z]
  unfold sma_kg sma_F sma_Er
  simp only [← sub_eq_add_neg, Fin.sum_univ_four]
  have e : ∀ w, ρ ^ 2 * G z + ρ ^ 2 * (G w - G z) = ρ ^ 2 * G w := fun w => by ring
  simp only [e]
  field_simp
  ring

lemma sma_j_nn (z : Fin 4 → ZMod M) : 0 ≤ sma_kg m2 (sma_F η G ρ) z := by
  have r : 0 < ρ ^ 2 := by positivity
  rw [sma_j_eq (θ := θ) P hρ z]
  have E : ∀ b, sma_Er η θ G ρ b z ≤ 0 := fun b => by
    have := H.conc (ρ ^ 2 * G z) (ρ ^ 2 * G z + ρ ^ 2 * (G (z + b) - G z))
    unfold sma_Er; rw [add_sub_cancel_left] at this; linarith
  have h1 : ∑ i, (sma_Er η θ G ρ (cov_unit M i) z + sma_Er η θ G ρ (-cov_unit M i) z) ≤ 0 := sum_nonpos fun i _ => add_nonpos (E _) (E _)
  have h2 := (sma_eta_nn H (mul_nonneg r.le (P.G0 z))).1
  have h3 : (ρ ^ 2)⁻¹ * ∑ i, (sma_Er η θ G ρ (cov_unit M i) z + sma_Er η θ G ρ (-cov_unit M i) z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
  have h4 : 0 ≤ θ (ρ ^ 2 * G z) * (if z = 0 then (1:ℝ) else 0) := mul_nonneg (H.t0 _) (by split_ifs <;> norm_num)
  have h5 : 0 ≤ m2 * ((ρ ^ 2)⁻¹ * (η (ρ ^ 2 * G z) - ρ ^ 2 * G z * θ (ρ ^ 2 * G z))) := mul_nonneg P.m (mul_nonneg (by positivity) h2)
  linarith

omit H in
/-- Large values of `G` only close to the origin. -/
lemma sma_big {z : Fin 4 → ZMod M} (h : 1 < ρ ^ 2 * G z) : (cov_len z : ℝ) ≤ K1 * ρ := by
  have K1' := P.K
  have a := P.G1 z
  have l0 : (0:ℝ) ≤ cov_len z := Nat.cast_nonneg _
  by_contra hc
  push Not at hc
  have : (K1 * ρ) ^ 2 ≤ (1 + (cov_len z : ℝ)) ^ 2 := by gcongr; linarith
  have h2 : G z ≤ K1 / (K1 * ρ) ^ 2 := a.trans (by gcongr)
  have h3 : ρ ^ 2 * (K1 / (K1 * ρ) ^ 2) = 1 / K1 := by field_simp
  have h4 : ρ ^ 2 * G z ≤ 1 / K1 := by rw [← h3]; gcongr
  have : 1 / K1 ≤ 1 := by rw [div_le_one (by linarith)]; exact K1'
  linarith

lemma sma_v_ok (z : Fin 4 → ZMod M) : 0 ≤ G z - sma_F η G ρ z ∧ G z - sma_F η G ρ z ≤ G z ∧ (G z - sma_F η G ρ z ≠ 0 → (cov_len z : ℝ) ≤ K1 * ρ) := by
  have r : 0 < ρ ^ 2 := by positivity
  have h := sma_eta_nn H (mul_nonneg r.le (P.G0 z))
  have e : G z = (ρ ^ 2)⁻¹ * (ρ ^ 2 * G z) := by field_simp
  refine ⟨?_, ?_, fun hz => sma_big P hρ ?_⟩
  · have := mul_le_mul_of_nonneg_left h.2.2 (inv_nonneg.2 r.le)
    rw [← e] at this; unfold sma_F; linarith
  · have := mul_nonneg (inv_nonneg.2 r.le) h.2.1
    unfold sma_F; linarith
  · by_contra hc
    refine hz ?_
    unfold sma_F
    rw [(H.lo _ (not_lt.1 hc)).1, ← e, sub_self]

lemma sma_j_rng {z : Fin 4 → ZMod M} (hz : sma_kg m2 (sma_F η G ρ) z ≠ 0) : (cov_len z : ℝ) ≤ (K1 + 1) * ρ := by
  have K1' := P.K
  by_contra hc
  push Not at hc
  have z0 : z ≠ 0 := fun h => by
    rw [h, cov_len_ok.zero] at hc; push_cast at hc; nlinarith
  have far : ∀ w : Fin 4 → ZMod M, (cov_len z : ℝ) ≤ cov_len w + 1 → ρ ^ 2 * G w ≤ 1 := fun w hw => by
    by_contra h
    have := sma_big P hρ (not_le.1 h)
    nlinarith
  have t := far z (by linarith)
  have E : ∀ b, sma_St b → sma_Er η θ G ρ b z = 0 := fun b hb => by
    have t2 := far (z + b) (sma_St_len hb z).2
    unfold sma_Er
    have e : ρ ^ 2 * G z + ρ ^ 2 * (G (z + b) - G z) = ρ ^ 2 * G (z + b) := by ring
    rw [e, (H.lo _ t2).1, (H.lo _ t).1, (H.lo _ t).2]; ring
  apply hz
  rw [sma_j_eq (θ := θ) P hρ z, sum_eq_zero fun i _ => by rw [E _ ⟨i, Or.inl rfl⟩, E _ ⟨i, Or.inr rfl⟩, add_zero], ite_eq_right z0, (H.lo _ t).1, (H.lo _ t).2]
  ring
end

end Rg
