import FixedCoupling.RgSmbB1
/-!
# P5, part 2: `smb_force2`
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
open sY_Idx
variable {E : fl_Par} {m : ℕ} {s C M g G p Cs : ℝ} {c' : ℕ} {t ω : E.Site → ℝ} {V₀ V : E.Pot} {K : E.Act E.J} {QW Q3 EY : Finset (E.Blk (E.J + m)) → E.Fld → ℝ} {ωQ : E.Site → ℝ}
  {Ker : ∀ i : Fin 33, E.Site → (Fin (2 * i + 1) → E.Site) → ℝ} {ϖ : E.Site → ℝ} {zb : ℝ}

/-- **The force on typical fields**, cubic term and gradient term kept, the rest with the density `g²/L^{2J} + pω`. -/
theorem smb_force2 (P2 : 2 ≤ E.q.P) (L : sh_LastStep' E m C M g V₀ V K QW Q3 EY) (T : sh_J E m C c' M g p ω (sh_Q E m V QW Q3) (sh_EE E m EY) ωQ Ker) (Co : sh_Coef E m s C g G p t ω V ϖ zb)
    (C0 : 0 ≤ C) (g0 : 0 ≤ g) (g1 : g ≤ 1) (s0 : 0 ≤ s) (sL : s * (E.L : ℝ) ^ E.J ≤ 1) (L1 : 1 ≤ (E.L : ℝ) ^ E.J) (LS : (E.L : ℝ) ^ E.J ≤ sh_S E m) (gS : g * sh_S E m ≤ (E.L : ℝ) ^ E.J)
    (hw : ∀ x, 0 ≤ p * ω x) (ht : ∀ x, |p * t x| ≤ p * ω x) (Cs0 : 0 ≤ Cs) (hs : ∀ x, sh_S E m ^ 2 * (p * ω x) ≤ Cs) (u1 : 1 ≤ sh_u M g) {χ f H : E.Site → ℝ} (hχ : χ ∈ sh_Typ E m M g) (hf : sh_SmDir E m f H) :
    |fderiv ℝ (fun χ => -sh_V1 E m V χ + sh_Q E m V QW Q3 χ + sh_EE E m EY χ) χ f + ∑ x, G * (χ x ^ 3 - 3 * sh_c1 E m * χ x) * f x - zb * ∑ x, χ x * ∑ μ : Fin 4, st_L μ f x| ≤
      sh_u M g / sh_S E m * (smb_c6 C Cs * sh_u M g ^ (c' + 9)) * ∑ x, (g ^ 2 / (E.L : ℝ) ^ (2 * E.J) + p * ω x) * H x := by
  set S := sh_S E m with hS
  set u := sh_u M g with hu
  set LJ := (E.L : ℝ) ^ E.J with hLJ
  have p2 : (E.L : ℝ) ^ (2 * E.J) = LJ ^ 2 := by rw [hLJ, ← pow_mul, mul_comm]
  have p3 : (E.L : ℝ) ^ (3 * E.J) = LJ ^ 3 := by rw [hLJ, ← pow_mul, mul_comm]
  have LJ0 : 0 < LJ := by linarith
  have S1 : 1 ≤ S := L1.trans LS
  have S0 : 0 < S := by linarith
  have A0 : 0 < u / S := by positivity
  have H0 : ∀ x, 0 ≤ H x := fun x => (by positivity : 0 ≤ S ^ 0 * |norm_diffs Fin.elim0 f x|).trans (hf.bd 0 (by omega) Fin.elim0 x)
  have hh : (u / S).toNNReal ≠ 0 := (Real.toNNReal_pos.2 A0).ne'
  have bχ : ∀ x, smb_B3 χ x (u / S) S := fun x => smb_B3_of S0 P2 fun n hn w => by
    have := (norm_Phi_le_iff hh χ zero_le_one).1 (le_of_lt hχ) n hn w x
    rw [Real.coe_toNNReal _ A0.le, one_mul] at this
    refine le_trans (le_of_eq ?_) this
    rw [hS]; unfold sh_S; push_cast; rfl
  have bf : ∀ x, smb_B3 f x (H x) S := fun x => smb_B3_of S0 P2 fun n hn w => hf.bd n hn w x
  obtain ⟨dQ, dE⟩ := smb_QE_diff L hχ
  obtain ⟨dV, eV⟩ := smb_V1_der E m V χ f
  have e0 : fderiv ℝ (fun χ => -sh_V1 E m V χ + sh_Q E m V QW Q3 χ + sh_EE E m EY χ) χ f = -fderiv ℝ (sh_V1 E m V) χ f + fderiv ℝ (sh_Q E m V QW Q3) χ f + fderiv ℝ (sh_EE E m EY) χ f := by
    have h := (((dV χ).hasFDerivAt.neg).add dQ.hasFDerivAt).add dE.hasFDerivAt
    have : HasFDerivAt (fun χ => -sh_V1 E m V χ + sh_Q E m V QW Q3 χ + sh_EE E m EY χ) _ χ := h
    rw [this.fderiv]; rfl
  set W : E.Site → ℝ := fun x => g ^ 2 / LJ ^ 2 + p * ω x with hW
  have g2 : 0 ≤ g ^ 2 / LJ ^ 2 := by positivity
  have W0 : ∀ x, 0 ≤ W x := fun x => add_nonneg g2 (hw x)
  have S9 : 0 ≤ ∑ x, W x * H x := sum_nonneg fun x _ => mul_nonneg (W0 x) (H0 x)
  -- the integration by parts of the gradient term
  have ib : ∑ x, zb / 2 * ∑ μ : Fin 4, (f x * st_L μ χ x + χ x * st_L μ f x) = zb * ∑ x, χ x * ∑ μ : Fin 4, st_L μ f x := by
    have h1 : ∑ x, ∑ μ : Fin 4, f x * st_L μ χ x = ∑ x, ∑ μ : Fin 4, χ x * st_L μ f x := by
      rw [sum_comm, sum_comm (f := fun x (μ : Fin 4) => χ x * st_L μ f x)]
      exact sum_congr rfl fun μ _ => smb_L_symm μ f χ
    rw [← mul_sum]
    simp only [sum_add_distrib, mul_sum (s := (univ : Finset (Fin 4)))]
    rw [h1]; ring
  have hV : |fderiv ℝ (sh_V1 E m V) χ f - (∑ x, G * (χ x ^ 3 - 3 * sh_c1 E m * χ x) * f x - zb * ∑ x, χ x * ∑ μ : Fin 4, st_L μ f x)| ≤ u / S * ((1 + 60 * C) * u ^ 2) * ∑ x, W x * H x := by
    rw [eV, ← ib, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (smb_loc2 Co C0 g0 g1 s0 sL L1 LS u1 (hw x) (ht x) (bχ x) (bf x)).trans (le_of_eq ?_))
    rw [p2]; ring
  have hQ : |fderiv ℝ (sh_Q E m V QW Q3) χ f| ≤ u / S * (C * (1 + Cs) * u ^ c') * ∑ x, W x * H x := by
    refine (T.J2a χ hχ f H hf).trans ?_
    change u / S * ∑ x, ωQ x * H x ≤ _
    rw [mul_assoc (u / S)]
    refine mul_le_mul_of_nonneg_left ?_ A0.le
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((T.ωb x).trans ?_) (H0 x)
    rw [p2]
    have a1 : g * (p * ω x) ≤ p * ω x := mul_le_of_le_one_left (hw x) g1
    have a2 : S ^ 2 * (p * ω x) ^ 2 ≤ Cs * (p * ω x) := by
      calc _ = S ^ 2 * (p * ω x) * (p * ω x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hs x) (hw x)
    have a3 : 0 ≤ Cs * (g ^ 2 / LJ ^ 2) := by positivity
    calc _ ≤ C * u ^ c' * ((1 + Cs) * W x) := mul_le_mul_of_nonneg_left (by rw [hW]; dsimp only; nlinarith) (by positivity)
      _ = _ := by ring
  have hE : |fderiv ℝ (sh_EE E m EY) χ f| ≤ u / S * (C * u ^ 8) * ∑ x, W x * H x := by
    have h := T.J3a χ hχ f H hf
    rw [p3] at h
    refine h.trans ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (H0 x)
    calc C * u ^ 9 * g ^ 3 / LJ ^ 3 = u / S * (C * u ^ 8) * (g ^ 2 / LJ ^ 2 * (g * S / LJ)) := by field_simp
      _ ≤ u / S * (C * u ^ 8) * (g ^ 2 / LJ ^ 2 * 1) := by gcongr; exact (div_le_one LJ0).2 gS
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (by rw [hW]; dsimp only; linarith [hw x]) (by positivity)
  rw [e0]
  have U : ∀ n ≤ c' + 9, u ^ n ≤ u ^ (c' + 9) := fun n hn => pow_le_pow_right₀ u1 hn
  have cc : (1 + 60 * C) * u ^ 2 + C * (1 + Cs) * u ^ c' + C * u ^ 8 ≤ smb_c6 C Cs * u ^ (c' + 9) := by
    have h1 := mul_le_mul_of_nonneg_left (U 2 (by omega)) (by positivity : 0 ≤ 1 + 60 * C)
    have h2 := mul_le_mul_of_nonneg_left (U c' (by omega)) (by positivity : 0 ≤ C * (1 + Cs))
    have h3 := mul_le_mul_of_nonneg_left (U 8 (by omega)) C0
    unfold smb_c6; linarith
  calc _ = |-(fderiv ℝ (sh_V1 E m V) χ f - (∑ x, G * (χ x ^ 3 - 3 * sh_c1 E m * χ x) * f x - zb * ∑ x, χ x * ∑ μ : Fin 4, st_L μ f x)) + fderiv ℝ (sh_Q E m V QW Q3) χ f + fderiv ℝ (sh_EE E m EY) χ f| := by congr 1; ring
    _ ≤ u / S * ((1 + 60 * C) * u ^ 2) * ∑ x, W x * H x + u / S * (C * (1 + Cs) * u ^ c') * ∑ x, W x * H x + u / S * (C * u ^ 8) * ∑ x, W x * H x :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact hV) hQ)) hE)
    _ = u / S * ((1 + 60 * C) * u ^ 2 + C * (1 + Cs) * u ^ c' + C * u ^ 8) * ∑ x, W x * H x := by ring
    _ ≤ _ := by rw [p2]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cc A0.le) S9
end Rg
