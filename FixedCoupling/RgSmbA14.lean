import FixedCoupling.RgSmbA13
/-!
# P4, part 14: the force on typical fields, at one spacing

`smb_force1`: `D(-V₁+Q+E)(χ)[f] = -∑ p t_x χ_x f_x + error`, `|error| ≤ smb_err · ∑ H`.
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

/-- The bound of the coefficients that are not `two`. -/
noncomputable def smb_e1 (LJ S C G g w A : ℝ) : ℝ := (|G| + C * g * (LJ ^ 2 * w)) * A ^ 2 + 2 * (C * g * (LJ ^ 2 * w)) / (LJ * S) + 2 * (C * g + C * g * (LJ ^ 2 * w)) / S ^ 2
/-- The error of the force. -/
noncomputable def smb_err (LJ S C : ℝ) (c' : ℕ) (u G g s w : ℝ) : ℝ :=
  u / S * (3 * |G| * (C / S ^ 2) + (C * g ^ 2 / LJ ^ 2 + C * (s * LJ + g) * w) + 27 * smb_e1 LJ S C G g w (u / S)) + u / S * (C * u ^ c' * (g ^ 2 / LJ ^ 2 + g * w + S ^ 2 * w ^ 2)) + C * u ^ 9 * g ^ 3 / LJ ^ 3

section
variable {E : fl_Par} {m : ℕ} {s C M g G p w : ℝ} {c' : ℕ} {t ω : E.Site → ℝ} {V₀ V : E.Pot} {K : E.Act E.J} {QW Q3 EY : Finset (E.Blk (E.J + m)) → E.Fld → ℝ} {ωQ : E.Site → ℝ}
  {Ker : ∀ i : Fin 33, E.Site → (Fin (2 * i + 1) → E.Site) → ℝ} {ϖ : E.Site → ℝ} {zb : ℝ}

/-- `Q`, `E` are differentiable at typical fields. -/
lemma smb_QE_diff (L : sh_LastStep' E m C M g V₀ V K QW Q3 EY) {χ : E.Fld} (hχ : χ ∈ sh_Typ E m M g) : DifferentiableAt ℝ (sh_Q E m V QW Q3) χ ∧ DifferentiableAt ℝ (sh_EE E m EY) χ := by
  have U := (sh_Typ_ok E m M g).1.mem_nhds hχ
  have h1 : DifferentiableAt ℝ (sh_EE E m EY) χ := by
    unfold sh_EE
    exact DifferentiableAt.fun_sum fun Y _ => ((L.smE Y).contDiffAt U).differentiableAt (by simp)
  refine ⟨?_, h1⟩
  obtain ⟨c, hc⟩ := L.log_eq
  have h2 : DifferentiableAt ℝ (fun χ => Real.log (sh_Z1 E m V K χ) - c + sh_V1 E m V χ - sh_EE E m EY χ) χ :=
    ((((L.smooth.differentiable (by simp)) χ).log (L.pos χ).ne').sub_const c |>.add ((smb_V1_der E m V χ 0).1 χ)).sub h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [U] with ψ hψ
  rw [hc ψ hψ]; unfold sh_Q sh_EE; ring

theorem smb_force1 (P2 : 2 ≤ E.q.P) (L : sh_LastStep' E m C M g V₀ V K QW Q3 EY) (T : sh_J E m C c' M g p ω (sh_Q E m V QW Q3) (sh_EE E m EY) ωQ Ker) (Co : sh_Coef E m s C g G p t ω V ϖ zb)
    (C0 : 0 ≤ C) (g0 : 0 ≤ g) (s0 : 0 ≤ s) (hw : ∀ x, 0 ≤ p * ω x ∧ p * ω x ≤ w) (u0 : 0 < sh_u M g) (S1 : 1 ≤ sh_S E m) {χ f H : E.Site → ℝ} (hχ : χ ∈ sh_Typ E m M g) (hf : sh_SmDir E m f H) :
    |fderiv ℝ (fun χ => -sh_V1 E m V χ + sh_Q E m V QW Q3 χ + sh_EE E m EY χ) χ f + ∑ x, p * t x * χ x * f x| ≤ smb_err ((E.L : ℝ) ^ E.J) (sh_S E m) C c' (sh_u M g) G g s w * ∑ x, H x := by
  set S := sh_S E m with hS
  set u := sh_u M g with hu
  set LJ := (E.L : ℝ) ^ E.J with hLJ
  have L0 : (0 : ℝ) < E.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.L)
  have LJ0 : 0 < LJ := by positivity
  have p2 : (E.L : ℝ) ^ (2 * E.J) = LJ ^ 2 := by rw [hLJ, ← pow_mul, mul_comm]
  have p3 : (E.L : ℝ) ^ (3 * E.J) = LJ ^ 3 := by rw [hLJ, ← pow_mul, mul_comm]
  have S0 : 0 < S := by linarith
  have A0 : 0 < u / S := by positivity
  have x0 : E.Site := 0
  have w0 : 0 ≤ w := (hw 0).1.trans (hw 0).2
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
  have eq : ∀ x, p * (LJ ^ 2) * ω x = LJ ^ 2 * (p * ω x) := fun x => by ring
  -- the local terms
  have loc : ∀ x, |∑ S', (sh_U E m V x S').re * smb_dm S' χ f x - p * t x * χ x * f x| ≤ u / S * (3 * |G| * (C / S ^ 2) + (C * g ^ 2 / LJ ^ 2 + C * (s * LJ + g) * w) + 27 * smb_e1 LJ S C G g w (u / S)) * H x := fun x => by
    obtain ⟨b2, b4, bd1, bdd, bgg⟩ := smb_dm_le (by linarith) (bχ x) (bf x)
    have qw : LJ ^ 2 * (p * ω x) ≤ LJ ^ 2 * w := mul_le_mul_of_nonneg_left (hw x).2 (by positivity)
    have qg : C * g * (LJ ^ 2 * (p * ω x)) ≤ C * g * (LJ ^ 2 * w) := mul_le_mul_of_nonneg_left qw (by positivity)
    have t1 : 0 ≤ (|G| + C * g * (LJ ^ 2 * w)) * (u / S) ^ 2 := by positivity
    have t2 : 0 ≤ 2 * (C * g * (LJ ^ 2 * w)) / (LJ * S) := by positivity
    have t3 : 0 ≤ 2 * (C * g + C * g * (LJ ^ 2 * w)) / S ^ 2 := by positivity
    have AH : 0 ≤ u / S * H x := mul_nonneg A0.le (H0 x)
    have re : ∀ z : ℂ, |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm
    have oth : ∀ S', S' ≠ two → |(sh_U E m V x S').re * smb_dm S' χ f x| ≤ smb_e1 LJ S C G g w (u / S) * (u / S * H x) := fun S' hS' => by
      rw [abs_mul]
      cases S' with
      | one => 
        have : smb_dm one χ f x = 0 := rfl
        rw [this, abs_zero, mul_zero]; unfold smb_e1; positivity
      | two => exact absurd rfl hS'
      | four =>
        have h1 : 4 * |(sh_U E m V x four).re| ≤ |G| + C * g * (LJ ^ 2 * w) := by
          have h2 := Co.quart x
          rw [p2, eq] at h2
          have h3 := (re _).trans h2
          rw [Complex.sub_re, Complex.ofReal_re] at h3
          have e : (4 * sh_U E m V x four).re = 4 * (sh_U E m V x four).re := by simp
          rw [e] at h3
          have h4 : |4 * (sh_U E m V x four).re| ≤ |G| + |4 * (sh_U E m V x four).re - G| := by have := abs_add_le G (4 * (sh_U E m V x four).re - G); rwa [add_sub_cancel] at this
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4
          linarith
        calc _ ≤ |(sh_U E m V x four).re| * (4 * ((u / S) ^ 3 * H x)) := mul_le_mul_of_nonneg_left b4 (abs_nonneg _)
          _ = 4 * |(sh_U E m V x four).re| * ((u / S) ^ 2 * (u / S * H x)) := by ring
          _ ≤ (|G| + C * g * (LJ ^ 2 * w)) * ((u / S) ^ 2 * (u / S * H x)) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (|G| + C * g * (LJ ^ 2 * w)) * (u / S) ^ 2 * (u / S * H x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold smb_e1; linarith) AH
      | d1 i =>
        have h1 := (re _).trans (Co.done x i)
        rw [p2, eq] at h1
        calc _ ≤ C * g * (LJ ^ 2 * w) / LJ * (2 * (u / S * H x) / S) := mul_le_mul (h1.trans (div_le_div_of_nonneg_right qg LJ0.le)) (bd1 i) (abs_nonneg _) (by positivity)
          _ = 2 * (C * g * (LJ ^ 2 * w)) / (LJ * S) * (u / S * H x) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold smb_e1; linarith) AH
      | dd i =>
        have h1 : |(sh_U E m V x (dd i)).re| ≤ C * g + C * g * (LJ ^ 2 * w) := by
          by_cases hi : i.1.1 = i.1.2
          · have h2 := Co.ddiag x i hi
            rw [p2, eq] at h2
            have h3 := (re _).trans h2
            rw [Complex.sub_re, Complex.ofReal_re] at h3
            have h4 := abs_le.1 h3; have h5 := abs_le.1 Co.zbb
            rw [abs_le]; constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
          · have h2 := (re _).trans (Co.doff x i hi)
            rw [p2, eq] at h2
            have : 0 ≤ C * g := by positivity
            linarith
        calc _ ≤ (C * g + C * g * (LJ ^ 2 * w)) * (2 * (u / S * H x) / S ^ 2) := mul_le_mul h1 (bdd i) (abs_nonneg _) (by positivity)
          _ = 2 * (C * g + C * g * (LJ ^ 2 * w)) / S ^ 2 * (u / S * H x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold smb_e1; linarith) AH
      | gg i =>
        have h1 : |(sh_U E m V x (gg i)).re| ≤ C * g + C * g * (LJ ^ 2 * w) := by
          have h2 := (re _).trans (Co.dgg x i)
          rw [p2, eq] at h2
          have : 0 ≤ C * g := by positivity
          linarith
        calc _ ≤ (C * g + C * g * (LJ ^ 2 * w)) * (2 * (u / S * H x) / S ^ 2) := mul_le_mul h1 (bgg i) (abs_nonneg _) (by positivity)
          _ = 2 * (C * g + C * g * (LJ ^ 2 * w)) / S ^ 2 * (u / S * H x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold smb_e1; linarith) AH
    have two' : (sh_U E m V x two).re * smb_dm two χ f x - p * t x * χ x * f x = (-(3 * G * sh_c1 E m) + ϖ x) * (χ x * f x) := by
      have h := congrArg Complex.re (Co.mass x)
      rw [Complex.ofReal_re] at h
      have e : (2 * sh_U E m V x two).re = 2 * (sh_U E m V x two).re := by simp
      rw [e] at h
      have : smb_dm two χ f x = 2 * χ x * f x := rfl
      rw [this]; linear_combination (χ x * f x) * h
    have tw : |(-(3 * G * sh_c1 E m) + ϖ x) * (χ x * f x)| ≤ (3 * |G| * (C / S ^ 2) + (C * g ^ 2 / LJ ^ 2 + C * (s * LJ + g) * w)) * (u / S * H x) := by
      rw [abs_mul]
      refine mul_le_mul ?_ (by rw [abs_mul]; exact mul_le_mul (bχ x).z (bf x).z (abs_nonneg _) A0.le) (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; exact mul_le_mul_of_nonneg_left Co.c1 (by positivity)
      · have h := Co.ϖb x
        rw [p2] at h
        exact h.trans (by have := mul_le_mul_of_nonneg_left (hw x).2 (by positivity : 0 ≤ C * (s * LJ + g)); linarith)
    rw [← sum_erase_add _ _ (mem_univ two), add_sub_assoc, two']
    have c27 : ((univ.erase (two : sY_Idx 4)).card : ℝ) ≤ 27 := by
      have : (univ.erase (two : sY_Idx 4)).card ≤ 27 := by decide
      exact_mod_cast this
    have e10 : 0 ≤ smb_e1 LJ S C G g w (u / S) := by unfold smb_e1; positivity
    have so : |∑ S' ∈ univ.erase two, (sh_U E m V x S').re * smb_dm S' χ f x| ≤ 27 * (smb_e1 LJ S C G g w (u / S) * (u / S * H x)) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun S' hS' => oth S' (mem_erase.1 hS').1).trans ?_)
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right c27 (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add so tw).trans (le_of_eq ?_)); ring
  have hV : |fderiv ℝ (sh_V1 E m V) χ f - ∑ x, p * t x * χ x * f x| ≤ u / S * (3 * |G| * (C / S ^ 2) + (C * g ^ 2 / LJ ^ 2 + C * (s * LJ + g) * w) + 27 * smb_e1 LJ S C G g w (u / S)) * ∑ x, H x := by
    rw [eV, ← sum_sub_distrib, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => loc x)
  have hQ : |fderiv ℝ (sh_Q E m V QW Q3) χ f| ≤ u / S * (C * u ^ c' * (g ^ 2 / LJ ^ 2 + g * w + S ^ 2 * w ^ 2)) * ∑ x, H x := by
    refine (T.J2a χ hχ f H hf).trans ?_
    change u / S * ∑ x, ωQ x * H x ≤ _
    rw [mul_assoc (u / S)]
    refine mul_le_mul_of_nonneg_left ?_ A0.le
    rw [mul_sum]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ((T.ωb x).trans ?_) (H0 x)
    rw [p2]
    have := (hw x).1
    have := (hw x).2
    gcongr
  have hE : |fderiv ℝ (sh_EE E m EY) χ f| ≤ C * u ^ 9 * g ^ 3 / LJ ^ 3 * ∑ x, H x := by
    have := T.J3a χ hχ f H hf; rwa [p3] at this
  rw [e0]
  calc _ = |-(fderiv ℝ (sh_V1 E m V) χ f - ∑ x, p * t x * χ x * f x) + fderiv ℝ (sh_Q E m V QW Q3) χ f + fderiv ℝ (sh_EE E m EY) χ f| := by congr 1; ring
    _ ≤ |fderiv ℝ (sh_V1 E m V) χ f - ∑ x, p * t x * χ x * f x| + |fderiv ℝ (sh_Q E m V QW Q3) χ f| + |fderiv ℝ (sh_EE E m EY) χ f| := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (by rw [abs_neg])) le_rfl)
    _ ≤ _ := by unfold smb_err; rw [add_mul, add_mul]; exact add_le_add (add_le_add hV hQ) hE
end
end Rg
