import FixedCoupling.RgSmcA16
import FixedCoupling.RgSmbA20
/-!
# Prop. S, part B1: the force on typical fields; quartic term, its counterterm and the gradient term are kept
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

lemma smc_L_adj {M : ℕ} [NeZero M] (μ : Fin 4) (f χ : norm_Site 4 M → ℝ) : ∑ x, f x * st_L μ χ x = ∑ x, χ x * st_L μ f x := by
  have h1 : ∑ x, f x * χ (x + Pi.single μ 1) = ∑ x, f (x - Pi.single μ 1) * χ x := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : norm_Site 4 M)) fun x => f (x - Pi.single μ 1) * χ x)
    exact sum_congr rfl fun x _ => by simp
  have h2 : ∑ x, f x * χ (x - Pi.single μ 1) = ∑ x, f (x + Pi.single μ 1) * χ x := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.subRight (Pi.single μ 1 : norm_Site 4 M)) fun x => f (x + Pi.single μ 1) * χ x)
    exact sum_congr rfl fun x _ => by simp
  unfold st_L
  have e1 : ∑ x, f x * (χ (x + Pi.single μ 1) + χ (x - Pi.single μ 1) - 2 * χ x) = ∑ x, f x * χ (x + Pi.single μ 1) + ∑ x, f x * χ (x - Pi.single μ 1) - ∑ x, 2 * (f x * χ x) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [e1, h1, h2, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

lemma smc_diag (φ : Fin 4 → ℝ) : ∑ p : sY_Pr 4, (if p.1.1 = p.1.2 then φ p.1.1 else 0) = ∑ μ, φ μ := by
  rw [← sum_filter]
  refine sum_nbij' (fun p => p.1.1) (fun μ => ⟨(μ, μ), le_rfl⟩) (fun _ _ => mem_univ _) (fun μ _ => by simp) (fun p hp => ?_) (fun _ _ => rfl) fun _ _ => rfl
  have := (mem_filter.1 hp).2
  exact Subtype.ext (Prod.ext rfl this)

/-- The main part of the coefficients that are not `two`. -/
noncomputable def smc_co (G zb : ℝ) : sY_Idx 4 → ℝ
  | four => G / 4
  | dd p => if p.1.1 = p.1.2 then -zb / 2 else 0
  | _ => 0

lemma smc_co_sum {M : ℕ} [NeZero M] (G zb : ℝ) (χ f : norm_Site 4 M → ℝ) : ∑ x, ∑ S, smc_co G zb S * smb_dm S χ f x = G * ∑ x, χ x ^ 3 * f x - zb * ∑ x, χ x * ∑ μ, st_L μ f x := by
  have h : ∀ x, ∑ S, smc_co G zb S * smb_dm S χ f x = G * (χ x ^ 3 * f x) + -zb / 2 * ∑ μ, (f x * st_L μ χ x + χ x * st_L μ f x) := fun x => by
    rw [sY_sum_idx]
    have hp : ∑ p : sY_Pr 4, smc_co G zb (dd p) * smb_dm (dd p) χ f x = -zb / 2 * ∑ μ, (f x * st_L μ χ x + χ x * st_L μ f x) := by
      rw [← smc_diag, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : p.1.1 = p.1.2 <;> simp [smc_co, smb_dm, smb_D2, h]
    rw [hp]
    simp only [smc_co, smb_dm, zero_mul, sum_const_zero]; ring
  simp only [h, sum_add_distrib, ← mul_sum]
  have e : ∑ x, ∑ μ, f x * st_L μ χ x = ∑ x, χ x * ∑ μ, st_L μ f x := by
    simp only [mul_sum]
    rw [sum_comm, sum_congr rfl fun μ _ => smc_L_adj μ f χ, sum_comm]
  have e2 : ∑ x, f x * ∑ μ, st_L μ χ x = ∑ x, χ x * ∑ μ, st_L μ f x := by rw [← e]; simp only [mul_sum]
  rw [e2]; ring

/-- The two error densities, `A = u/S`. -/
noncomputable def smc_f0 (LJ A C : ℝ) (c' : ℕ) (u g : ℝ) : ℝ := A * (C * g ^ 2 / LJ ^ 2) + A * (C * u ^ c' * (g ^ 2 / LJ ^ 2)) + C * u ^ 9 * g ^ 3 / LJ ^ 3
noncomputable def smc_f1 (LJ S A C : ℝ) (c' : ℕ) (u g s w : ℝ) : ℝ :=
  A * (C * (s * LJ + g) + 27 * (C * g * LJ ^ 2 * (A ^ 2 + 2 / (LJ * S) + 2 / S ^ 2)) + C * u ^ c' * (g + S ^ 2 * w))

section
variable {E : fl_Par} {m : ℕ} {s C M g G p w : ℝ} {c' : ℕ} {t ω : E.Site → ℝ} {V₀ V : E.Pot} {K : E.Act E.J} {QW Q3 EY : Finset (E.Blk (E.J + m)) → E.Fld → ℝ} {ωQ : E.Site → ℝ}
  {Ker : ∀ i : Fin 33, E.Site → (Fin (2 * i + 1) → E.Site) → ℝ} {ϖ : E.Site → ℝ} {zb : ℝ}

/-- The size of a typical field. -/
lemma smc_typ_le (P2 : 2 ≤ E.q.P) (u0 : 0 < sh_u M g) {χ : E.Site → ℝ} (hχ : χ ∈ sh_Typ E m M g) (x : E.Site) : smb_B3 χ x (sh_u M g / sh_S E m) (sh_S E m) := by
  have L0 : (0 : ℝ) < E.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.L)
  have S0 : 0 < sh_S E m := by unfold sh_S; positivity
  have A0 : 0 < sh_u M g / sh_S E m := by positivity
  refine smb_B3_of S0 P2 fun n hn w => ?_
  have := (norm_Phi_le_iff (Real.toNNReal_pos.2 A0).ne' χ zero_le_one).1 (le_of_lt hχ) n hn w x
  rw [Real.coe_toNNReal _ A0.le, one_mul] at this
  refine le_trans (le_of_eq ?_) this
  unfold sh_S; push_cast; rfl

set_option maxHeartbeats 1000000 in
theorem smc_force (P2 : 2 ≤ E.q.P) (L : sh_LastStep' E m C M g V₀ V K QW Q3 EY) (T : sh_J E m C c' M g p ω (sh_Q E m V QW Q3) (sh_EE E m EY) ωQ Ker) (Co : sh_Coef E m s C g G p t ω V ϖ zb)
    (C0 : 0 ≤ C) (g0 : 0 ≤ g) (s0 : 0 ≤ s) (hw : ∀ x, 0 ≤ p * ω x ∧ p * ω x ≤ w) (u0 : 0 < sh_u M g) (S1 : 1 ≤ sh_S E m) {χ f H : E.Site → ℝ} (hχ : χ ∈ sh_Typ E m M g) (hf : sh_SmDir E m f H) :
    |fderiv ℝ (fun χ => -sh_V1 E m V χ + sh_Q E m V QW Q3 χ + sh_EE E m EY χ) χ f + ∑ x, p * t x * χ x * f x + G * ∑ x, (χ x ^ 3 - 3 * sh_c1 E m * χ x) * f x - zb * ∑ x, χ x * ∑ μ, st_L μ f x| ≤
      ∑ x, H x * (smc_f0 ((E.L : ℝ) ^ E.J) (sh_u M g / sh_S E m) C c' (sh_u M g) g + smc_f1 ((E.L : ℝ) ^ E.J) (sh_S E m) (sh_u M g / sh_S E m) C c' (sh_u M g) g s w * (p * ω x)) := by
  have bχ := smc_typ_le P2 u0 hχ
  set S := sh_S E m with hS
  set u := sh_u M g with hu
  set LJ := (E.L : ℝ) ^ E.J with hLJ
  have L0 : (0 : ℝ) < E.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.L)
  have LJ0 : 0 < LJ := by positivity
  have p2 : (E.L : ℝ) ^ (2 * E.J) = LJ ^ 2 := by rw [hLJ, ← pow_mul, mul_comm]
  have p3 : (E.L : ℝ) ^ (3 * E.J) = LJ ^ 3 := by rw [hLJ, ← pow_mul, mul_comm]
  have S0 : 0 < S := by linarith
  have A0 : 0 < u / S := by positivity
  set A := u / S with hA
  have w0 : 0 ≤ w := (hw 0).1.trans (hw 0).2
  have H0 : ∀ x, 0 ≤ H x := fun x => (by positivity : 0 ≤ S ^ 0 * |norm_diffs Fin.elim0 f x|).trans (hf.bd 0 (by omega) Fin.elim0 x)
  have bf : ∀ x, smb_B3 f x (H x) S := fun x => smb_B3_of S0 P2 fun n hn w => hf.bd n hn w x
  obtain ⟨dQ, dE⟩ := smb_QE_diff L hχ
  obtain ⟨dV, eV⟩ := smb_V1_der E m V χ f
  have e0 : fderiv ℝ (fun χ => -sh_V1 E m V χ + sh_Q E m V QW Q3 χ + sh_EE E m EY χ) χ f = -fderiv ℝ (sh_V1 E m V) χ f + fderiv ℝ (sh_Q E m V QW Q3) χ f + fderiv ℝ (sh_EE E m EY) χ f := by
    have h := (((dV χ).hasFDerivAt.neg).add dQ.hasFDerivAt).add dE.hasFDerivAt
    have : HasFDerivAt (fun χ => -sh_V1 E m V χ + sh_Q E m V QW Q3 χ + sh_EE E m EY χ) _ χ := h
    rw [this.fderiv]; rfl
  have re : ∀ z : ℂ, |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm
  have loc : ∀ x, |∑ S', ((sh_U E m V x S').re - smc_co G zb S') * smb_dm S' χ f x - (p * t x * χ x * f x - 3 * G * sh_c1 E m * χ x * f x)| ≤
      H x * (A * (C * g ^ 2 / LJ ^ 2) + A * (C * (s * LJ + g) + 27 * (C * g * LJ ^ 2 * (A ^ 2 + 2 / (LJ * S) + 2 / S ^ 2))) * (p * ω x)) := fun x => by
    obtain ⟨b2, b4, bd1, bdd, bgg⟩ := smb_dm_le (by linarith) (bχ x) (bf x)
    set v := p * ω x with hv
    have v0 : 0 ≤ v := (hw x).1
    have ev : p * LJ ^ 2 * ω x = LJ ^ 2 * v := by rw [hv]; ring
    have AH : 0 ≤ A * H x := mul_nonneg A0.le (H0 x)
    set e1 := C * g * LJ ^ 2 * (A ^ 2 + 2 / (LJ * S) + 2 / S ^ 2) * v with he1
    have t1 : 0 ≤ C * g * LJ ^ 2 * A ^ 2 * v := by positivity
    have t2 : 0 ≤ C * g * LJ ^ 2 * (2 / (LJ * S)) * v := by positivity
    have t3 : 0 ≤ C * g * LJ ^ 2 * (2 / S ^ 2) * v := by positivity
    have e1' : e1 = C * g * LJ ^ 2 * A ^ 2 * v + C * g * LJ ^ 2 * (2 / (LJ * S)) * v + C * g * LJ ^ 2 * (2 / S ^ 2) * v := by rw [he1]; ring
    have oth : ∀ S', S' ≠ two → |((sh_U E m V x S').re - smc_co G zb S') * smb_dm S' χ f x| ≤ e1 * (A * H x) := fun S' hS' => by
      rw [abs_mul]
      cases S' with
      | one =>
        have : smb_dm one χ f x = 0 := rfl
        rw [this, abs_zero, mul_zero]; exact mul_nonneg (by linarith) AH
      | two => exact absurd rfl hS'
      | four =>
        have h1 : 4 * |(sh_U E m V x four).re - G / 4| ≤ C * g * (LJ ^ 2 * v) := by
          have h2 := Co.quart x
          rw [p2, ev] at h2
          have h3 := (re _).trans h2
          rw [Complex.sub_re, Complex.ofReal_re] at h3
          have e : (4 * sh_U E m V x four).re - G = 4 * ((sh_U E m V x four).re - G / 4) := by simp; ring
          rwa [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h3
        change |(sh_U E m V x four).re - G / 4| * _ ≤ _
        calc _ ≤ |(sh_U E m V x four).re - G / 4| * (4 * (A ^ 3 * H x)) := mul_le_mul_of_nonneg_left b4 (abs_nonneg _)
          _ = 4 * |(sh_U E m V x four).re - G / 4| * (A ^ 2 * (A * H x)) := by ring
          _ ≤ C * g * (LJ ^ 2 * v) * (A ^ 2 * (A * H x)) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = C * g * LJ ^ 2 * A ^ 2 * v * (A * H x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) AH
      | d1 i =>
        have h1 := (re _).trans (Co.done x i)
        rw [p2, ev] at h1
        change |(sh_U E m V x (d1 i)).re - 0| * _ ≤ _
        rw [sub_zero]
        calc _ ≤ C * g * (LJ ^ 2 * v) / LJ * (2 * (A * H x) / S) := mul_le_mul h1 (bd1 i) (abs_nonneg _) (by positivity)
          _ = C * g * LJ ^ 2 * (2 / (LJ * S)) * v * (A * H x) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) AH
      | dd i =>
        have h1 : |(sh_U E m V x (dd i)).re - smc_co G zb (dd i)| ≤ C * g * (LJ ^ 2 * v) := by
          unfold smc_co; dsimp only
          split_ifs with hi
          · have h2 := Co.ddiag x i hi
            rw [p2, ev] at h2
            have h3 := (re _).trans h2
            rwa [Complex.sub_re, Complex.ofReal_re] at h3
          · have h2 := (re _).trans (Co.doff x i hi)
            rw [p2, ev] at h2
            rwa [sub_zero]
        calc _ ≤ C * g * (LJ ^ 2 * v) * (2 * (A * H x) / S ^ 2) := mul_le_mul h1 (bdd i) (abs_nonneg _) (by positivity)
          _ = C * g * LJ ^ 2 * (2 / S ^ 2) * v * (A * H x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) AH
      | gg i =>
        have h1 := (re _).trans (Co.dgg x i)
        rw [p2, ev] at h1
        change |(sh_U E m V x (gg i)).re - 0| * _ ≤ _
        rw [sub_zero]
        calc _ ≤ C * g * (LJ ^ 2 * v) * (2 * (A * H x) / S ^ 2) := mul_le_mul h1 (bgg i) (abs_nonneg _) (by positivity)
          _ = C * g * LJ ^ 2 * (2 / S ^ 2) * v * (A * H x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) AH
    have two' : ((sh_U E m V x two).re - smc_co G zb two) * smb_dm two χ f x - (p * t x * χ x * f x - 3 * G * sh_c1 E m * χ x * f x) = ϖ x * (χ x * f x) := by
      have h := congrArg Complex.re (Co.mass x)
      rw [Complex.ofReal_re] at h
      have e : (2 * sh_U E m V x two).re = 2 * (sh_U E m V x two).re := by simp
      rw [e] at h
      have : smb_dm two χ f x = 2 * χ x * f x := rfl
      have h' : smc_co G zb two = 0 := rfl
      rw [this, h']; linear_combination (χ x * f x) * h
    have tw : |ϖ x * (χ x * f x)| ≤ (C * g ^ 2 / LJ ^ 2 + C * (s * LJ + g) * v) * (A * H x) := by
      rw [abs_mul]
      refine mul_le_mul ?_ (by rw [abs_mul]; exact mul_le_mul (bχ x).z (bf x).z (abs_nonneg _) A0.le) (abs_nonneg _) (by positivity)
      have h := Co.ϖb x
      rwa [p2] at h
    rw [← sum_erase_add _ _ (mem_univ two), add_sub_assoc, two']
    have c27 : ((univ.erase (two : sY_Idx 4)).card : ℝ) ≤ 27 := by
      have : (univ.erase (two : sY_Idx 4)).card ≤ 27 := by decide
      exact_mod_cast this
    have so : |∑ S' ∈ univ.erase two, ((sh_U E m V x S').re - smc_co G zb S') * smb_dm S' χ f x| ≤ 27 * (e1 * (A * H x)) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun S' hS' => oth S' (mem_erase.1 hS').1).trans ?_)
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right c27 (mul_nonneg (by linarith) AH)
    refine (abs_add_le _ _).trans ((add_le_add so tw).trans (le_of_eq ?_)); rw [he1]; ring
  have hV : |fderiv ℝ (sh_V1 E m V) χ f - (∑ x, p * t x * χ x * f x + G * ∑ x, (χ x ^ 3 - 3 * sh_c1 E m * χ x) * f x - zb * ∑ x, χ x * ∑ μ, st_L μ f x)| ≤
      ∑ x, H x * (A * (C * g ^ 2 / LJ ^ 2) + A * (C * (s * LJ + g) + 27 * (C * g * LJ ^ 2 * (A ^ 2 + 2 / (LJ * S) + 2 / S ^ 2))) * (p * ω x)) := by
    have e : fderiv ℝ (sh_V1 E m V) χ f - (∑ x, p * t x * χ x * f x + G * ∑ x, (χ x ^ 3 - 3 * sh_c1 E m * χ x) * f x - zb * ∑ x, χ x * ∑ μ, st_L μ f x) =
        ∑ x, (∑ S', ((sh_U E m V x S').re - smc_co G zb S') * smb_dm S' χ f x - (p * t x * χ x * f x - 3 * G * sh_c1 E m * χ x * f x)) := by
      have k := smc_co_sum G zb χ f
      simp only [sub_mul, sum_sub_distrib] at k ⊢
      rw [eV, k, mul_sub, mul_sum _ (fun x => 3 * sh_c1 E m * χ x * f x)]
      have : ∀ x, G * (3 * sh_c1 E m * χ x * f x) = 3 * G * sh_c1 E m * χ x * f x := fun x => by ring
      simp only [this]; ring
    rw [e]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => loc x)
  have hQ : |fderiv ℝ (sh_Q E m V QW Q3) χ f| ≤ ∑ x, H x * (A * (C * u ^ c' * (g ^ 2 / LJ ^ 2)) + A * (C * u ^ c' * (g + S ^ 2 * w)) * (p * ω x)) := by
    refine (T.J2a χ hχ f H hf).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have h1 := (hw x).1
    have h2 := (hw x).2
    have h := T.ωb x
    rw [p2] at h
    have h' : ωQ x ≤ C * u ^ c' * (g ^ 2 / LJ ^ 2 + g * (p * ω x) + S ^ 2 * (w * (p * ω x))) := h.trans (by rw [sq (p * ω x)]; gcongr)
    calc _ ≤ A * (C * u ^ c' * (g ^ 2 / LJ ^ 2 + g * (p * ω x) + S ^ 2 * (w * (p * ω x))) * H x) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' (H0 x)) A0.le
      _ = _ := by ring
  have hE : |fderiv ℝ (sh_EE E m EY) χ f| ≤ ∑ x, H x * (C * u ^ 9 * g ^ 3 / LJ ^ 3) := by
    have := T.J3a χ hχ f H hf; rw [p3] at this; rwa [← sum_mul, mul_comm]
  rw [e0]
  have fin : ∀ v q e a1 a2 a3 : ℝ, |-v + q + e + a1 + a2 - a3| ≤ |v - (a1 + a2 - a3)| + |q| + |e| := fun v q e a1 a2 a3 => by
    calc _ = |-(v - (a1 + a2 - a3)) + q + e| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (by rw [abs_neg])) le_rfl)
  refine (fin _ _ _ _ _ _).trans ((add_le_add (add_le_add hV hQ) hE).trans (le_of_eq ?_))
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold smc_f0 smc_f1; ring
end
end Rg
