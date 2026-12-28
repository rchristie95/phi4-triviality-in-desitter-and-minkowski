import FixedCoupling.RgLsA43
import FixedCoupling.RgLsA44
/-!
Package S4b (first half), part 45: **`sh_LastStep'` from the bounds of one system** (all numbers inserted).
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J} {C a₀ s δ g G lam A₁ : ℝ}
theorem lsA_fin (H : lsA_Bd E m V K C a₀ s δ g G lam A₁ (16 * 8000)) (hl : 1 ≤ E.q.l₀) (hWe : ∀ (b : E.Blk E.J) φ, st_WB (E.w E.J) V b (-φ) = st_WB (E.w E.J) V b φ)
    {C₀ B : ℝ} (c0 : 0 ≤ C₀) {V₀ : E.Pot} (g0 : 0 < g) (O : sh_One E C₀ B δ g G (E.w E.J) V₀ V K) (hK0 : C₀ ≤ C) (hr : ∀ x S, (V₀ x S).im = 0) (hw : (E.w E.J).PosSemidef) (A0 : 0 ≤ A₁)
    {M : ℝ} (hu1 : 1 ≤ sh_u M g) (huX : sh_u M g ≤ (E.L : ℝ) ^ m)
    {Mx : ℝ} (hM : 1 ≤ Mx) (hMx : ∀ χ : E.Fld, (∀ b : E.Blk E.J, E.ξ b χ ≤ 1) → lsA_Mξ E m Mx (6 * 8000) χ)
    {CV : ℝ} (cV : 0 ≤ CV) (hV : ∀ (b : E.Blk E.J) φ, E.T E.J (st_Vb V b) φ ≤ ENNReal.ofReal (CV * g * (1 + E.ξ b φ) ^ 4)) (hs : CV * g * Mx * (E.L : ℝ) ^ (4 * m) ≤ 1)
    (ha : (1 + Real.exp 9 + A₁) * a₀ * (E.L : ℝ) ^ (4 * m) ≤ 1) (hlam : 2 * Real.exp 1 * Real.exp 1 / lam ≤ lsA_x0 / 2)
    {e e₁ w κ C' : ℝ} (e0 : 0 < e) (e10 : 0 < e₁) (w0 : 0 < w) (κ0 : 0 < κ)
    (hA1 : ∀ χ, sh_Ph E m (sh_u M g / sh_S E m) χ ≤ 1 → ∀ a, lsA_N (mom_ga (sh_Γ E m)) 8000 (lsA_TA E m V (sh_Ph E m (sh_u M g / sh_S E m)) χ a) ≤ ENNReal.ofReal e₁)
    (hA2 : ∀ χ, sh_Ph E m ((E.L : ℝ) ^ E.J)⁻¹ χ ≤ 1 → ∀ a, lsA_N (mom_ga (sh_Γ E m)) 8000 (lsA_TA E m V (sh_Ph E m ((E.L : ℝ) ^ E.J)⁻¹) χ a) ≤ ENNReal.ofReal e)
    (hwb : C₀ * g ^ 2 * Mx * (E.L : ℝ) ^ (4 * m) ≤ w)
    (n0 : e ≤ 1) (n1 : w ≤ e) (n2 : 144 * e + (e ^ 12 + w * e ^ 11 + w ^ 2) * (15 + 2 * (Real.exp 1 * Real.exp 1) + 144 * 3 ^ 9) ≤ lsA_x0 / 2)
    (n3 : (e ^ 12 + w * e ^ 11 + w ^ 2) * (15 + 2 * (Real.exp 1 * Real.exp 1) + 144 * 3 ^ 9) ≤ κ * (lsA_x0 / 2)) (n4 : g ^ 3 * Mx * A₁ * (E.L : ℝ) ^ (4 * m) ≤ κ) (n5 : 2 * κ ≤ 1 / 2)
    (n6 : 144 / lsA_x0 * e₁ ≤ 1) (n7 : 144 / lsA_x0 * w ≤ 1) (n8 : 144 / lsA_x0 * e ≤ 1 / 2)
    (n9 : 144 * ((144 / lsA_x0 * e₁) ^ 3 + 144 / lsA_x0 * e₁ * (144 / lsA_x0 * w) + (144 / lsA_x0 * w) ^ 2) ≤ C' * g ^ 3 * (E.L : ℝ) ^ (6 * m) * sh_u M g ^ 6)
    (n10 : 2 * (2 * κ) + 2 * (144 / lsA_x0 * e) ^ 12 ≤ C' * g ^ 3 * (E.L : ℝ) ^ (4 * m) * sh_u M g ^ 9)
    (n11 : 10 ^ 5 * w ≤ C' * g ^ 2 * (E.L : ℝ) ^ (4 * m)) :
    sh_LastStep' E m C' M g V₀ V K (lsA_oW E m V) (lsA_o3 E m V) (lsA_oE E m V K) := by
  have L0 : (0:ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  have x00 : 0 < lsA_x0 := by unfold lsA_x0; positivity
  have hl0 : E.q.l₀ ≠ 0 := by intro h; rw [h] at hl; exact absurd hl (by norm_num)
  have hl1 : (1:ℝ) ≤ E.q.l₀ := by exact_mod_cast hl
  have u0 : 0 < sh_u M g := by linarith
  have R0 : 0 < (E.L : ℝ) ^ E.J := by positivity
  have S0 : 0 < sh_S E m := by unfold sh_S; positivity
  have h1p : 0 < sh_u M g / sh_S E m := div_pos u0 S0
  have h12 : sh_u M g / sh_S E m ≤ ((E.L : ℝ) ^ E.J)⁻¹ := by
    rw [div_le_iff₀ S0, sh_S, pow_add, inv_mul_cancel_left₀ R0.ne']; exact huX
  have h2l : ((E.L : ℝ) ^ E.J)⁻¹ ≤ E.ℓ E.J := by
    have el : (E.ℓ E.J : ℝ) = E.q.l₀ / (E.L:ℝ) ^ E.J := by unfold fl_Par.ℓ mom_l; push_cast; rfl
    rw [el, inv_eq_one_div]; gcongr
  have T1 : ∀ χ ∈ sh_Typ E m M g, lsA_At0 E (sh_Ph E m (sh_u M g / sh_S E m)) χ := fun χ hχ => lsA_mkAt0 h1p le_rfl (h12.trans h2l) hχ
  have T2 : ∀ χ ∈ sh_Typ E m M g, lsA_At0 E (sh_Ph E m ((E.L : ℝ) ^ E.J)⁻¹) χ := fun χ hχ => lsA_mkAt0 h1p h12 h2l hχ
  have hW : ∀ {p : Seminorm ℝ E.Fld} {χ : E.Fld}, lsA_At0 E p χ → ∀ a, lsA_N (mom_ga (sh_Γ E m)) 8000 (lsA_TW E m V p χ a) ≤ ENNReal.ofReal w := fun {p χ} T a => by
    have h := lsA_TW_N T H.pr c0 O.Wl hM (n := 8000) (by norm_num) (hMx χ T.hξ) a
    exact (by simpa using h : _ ≤ _).trans (ENNReal.ofReal_le_ofReal hwb)
  have hW1 : ∀ {p : Seminorm ℝ E.Fld} {χ : E.Fld}, lsA_At0 E p χ → ∀ a, lsA_N (mom_ga (sh_Γ E m)) 1 (lsA_TW E m V p χ a) ≤ ENNReal.ofReal w := fun {p χ} T a => by
    have h := lsA_TW_N T H.pr c0 O.Wl hM (n := 1) le_rfl (lsA_Mξ_mono (by norm_num) (hMx χ T.hξ)) a
    exact (by simpa using h : _ ≤ _).trans (ENNReal.ofReal_le_ofReal hwb)
  have inv : ∀ {z : ℝ}, 0 < z → (lsA_x0 / (144 * z))⁻¹ = 144 / lsA_x0 * z := fun {z} hz => by field_simp
  have mul : ∀ {z : ℝ}, 0 < z → lsA_x0 / (144 * z) * z = lsA_x0 / 144 := fun {z} hz => by field_simp
  have ge : ∀ {z t : ℝ}, 0 < z → 0 < t → 144 / lsA_x0 * z ≤ t⁻¹ → t ≤ lsA_x0 / (144 * z) := fun {z t} hz ht h => by
    rw [← inv hz] at h; exact (inv_le_inv₀ (by positivity) ht).1 h
  have hKr : ∀ X, Conn (st_G E.L E.N E.J) X → ∀ φ, ∃ b ∈ X, (∀ b' ∈ X, E.ξ b' φ ≤ E.ξ b φ) ∧ E.T E.J (K X) φ * ENNReal.ofReal (Real.exp (∑ b ∈ X, sh_Qb G (sh_M E δ g) b φ)) ≤
        ENNReal.ofReal (C * Real.exp X.card * st_A E.q 1 X * sh_m g (E.ξ b φ) * Real.exp (1 / 2 * ∑ b ∈ X, E.D b φ ^ 2)) := fun X hX φ => by
    obtain ⟨b, hb, hm, h⟩ := O.rbX X hX φ
    refine ⟨b, hb, hm, h.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have := (lsA_A0 (q := E.q) H.ρ0 1 X).le
    have := (sh_m_bd g0 (lsA_ξn b φ)).1
    gcongr
  have x8 : 0 ≤ lsA_x0 / (144 * e) := by positivity
  refine lsA_assemble H hl0 (by norm_num) hWe O hr hw u0 (ρ₁ := lsA_x0 / (144 * e₁)) (σ₁ := lsA_x0 / (144 * w)) (ρ₂ := lsA_x0 / (144 * e)) (δ₃ := 2 * κ)
    (ge e10 one_pos (by simpa using n6)) (ge w0 one_pos (by simpa using n7)) (ge e0 two_pos (by simpa using n8)) ?_ ?_ (by positivity) n5 ?_ ?_ ?_ ?_
  · intro Y _ χ hχ
    have T := T1 χ hχ
    exact lsA_h12 H.pr T.cont T.hC (by positivity) (by positivity) (hA1 χ T.hχ) (hW T) (mul e10).le (mul w0).le Y
  · intro Y _ χ hχ
    have T := T2 χ hχ
    exact lsA_h12 H.pr T.cont T.hC x8 x8 (hA2 χ T.hχ) (hW T) (mul e0).le ((mul_le_mul_of_nonneg_left n1 x8).trans (mul e0).le) Y
  · intro Y _ χ hχ
    have T := T2 χ hχ
    exact lsA_h3 H hl0 T.cont T.hC (lsA_mkAt T H.pr cV g0.le hl0 hV hM (lsA_Mξ_mono (by norm_num) (hMx χ T.hξ)) hs) g0 hKr le_rfl hM (lsA_Mξ_mono (by norm_num) (hMx χ T.hξ)) A0 ha hlam
      e0.le w0.le κ0.le le_rfl n1 n0 (hA2 χ T.hχ) (hW T) n2 n3 n4 Y
  · intro Y χ hχ
    have T := T2 χ hχ
    refine (lsA_oW_T T H.pr w0.le hl0 (hW1 T) Y).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  · rw [inv e10, inv w0]; exact n9
  · rw [inv e0]; exact n10
end Rg
