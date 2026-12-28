import FixedCoupling.RgLsA27
import FixedCoupling.RgStF3
/-!
Package S4b (first half), part 28: the activities `a_T(χ) = E_ζ m_T(χ, ζ)` are smooth; the exact identity `∏_□ d_□ · E_ζ Z₀(χ + ζ) = Ξ(a)`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J} {C a s δ g G lam A₁ τ₀ : ℝ}
/-- The Taylor norm at `ℓ_J` as a seminorm on the fields. -/
noncomputable abbrev lsA_pJ (E : fl_Par) : Seminorm ℝ E.Fld := st_Ph E.q E.N E.J (E.ℓ E.J)
lemma lsA_pJ_cont : Continuous (lsA_pJ E) := continuousOn_univ.1 ((lsA_pJ E).convexOn.continuousOn isOpen_univ)
lemma lsA_ℓ_ne (h : E.q.l₀ ≠ 0) : E.ℓ E.J ≠ 0 := by
  have hL : (E.L : ℝ≥0) ≠ 0 := by exact_mod_cast NeZero.ne E.L
  unfold fl_Par.ℓ mom_l
  positivity
lemma lsA_pJ_C (h : E.q.l₀ ≠ 0) : ∃ C : ℝ, ∀ x : E.Fld, ‖x‖ ≤ C * lsA_pJ E x := ⟨E.ℓ E.J, fun x => norm_sup_le_Phi (lsA_ℓ_ne h) _ x⟩

/-- Exponentials of functions with a majorant. -/
lemma lsA_exp_bd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : Seminorm ℝ X} {F : X → ℂ} (hF : ContDiff ℝ ∞ F) {B : ℝ} {x : X} (hB : 0 ≤ B) (h : norm_T p F x ≤ ENNReal.ofReal B) :
    norm_T p (fun y => Complex.exp (F y)) x ≤ ENNReal.ofReal (Real.exp B) := by
  have hf : norm_T p F x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine (norm_T_exp p hF x hf).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have h1 : (norm_T p F x).toReal ≤ B := ENNReal.toReal_le_of_le_ofReal hB h
  have := Complex.re_le_norm (F x)
  linarith

variable (H : lsA_Bd E m V K C a s δ g G lam A₁ τ₀) (hl : E.q.l₀ ≠ 0)
include H
lemma lsA_d_sm (a : E.Blk (E.J + m)) : ContDiff ℝ ∞ (lsA_df E m V a) := Complex.contDiff_exp.comp (lsA_EV_sm H.pr a)
include hl
lemma lsA_dU (U : Finset (E.Blk (E.J + m))) : ∃ B : E.Fld → ℝ, Continuous B ∧ (∀ x, 0 ≤ B x) ∧ ∀ x, norm_T (lsA_pJ E) (fun χ => ∏ a ∈ U, lsA_df E m V a χ) x ≤ ENNReal.ofReal (B x) := by
  choose B h1 h2 h3 using fun a => (lsA_EV_det (V := V) H.pr lsA_pJ_cont (lsA_pJ_C hl) a).2
  refine ⟨fun x => ∏ a ∈ U, Real.exp (B a x), by fun_prop, fun x => prod_nonneg fun a _ => (Real.exp_pos _).le, fun x => ?_⟩
  refine (norm_T_prod_le _ U (fun a _ => lsA_d_sm H a) x).trans ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun a _ => (Real.exp_pos _).le]
  exact prod_le_prod fun a _ => lsA_exp_bd (lsA_EV_sm H.pr a) (h2 a x) (h3 a x)

theorem lsA_mT1 (hτ : 16 ≤ τ₀) (T : Finset (E.Blk (E.J + m))) : lsA_T1 (lsA_pJ E) (mom_ga (sh_Γ E m)) (lsA_mf E m V K T) := by
  have e : lsA_mf E m V K T = fun χ ζ => ∑ U ∈ T.powerset, (-1 : ℂ) ^ (T \ U).card * ((∏ a ∈ U, lsA_df E m V a χ) *
      circ (st_G E.L E.N E.J) (fun b => st_I (E.w E.J) V b (χ + ζ)) (fun X => K X (χ + ζ)) (lsA_pre (lsA_up m) U)) := by
    funext χ ζ
    exact lsA_m_moeb (fun a => lsA_hx H.pr a χ ζ) T
  rw [e]
  refine lsA_T1.sum _ fun U _ => ?_
  obtain ⟨B, h1, h2, h3⟩ := lsA_dU H hl U
  refine ((lsA_circ_t1 H hτ (lsA_pre (lsA_up m) U)).dmul (contDiff_prod fun a _ => lsA_d_sm H a) h1 h2 h3).dmul (D := fun _ => (-1 : ℂ) ^ (T \ U).card) contDiff_const (B' := fun _ => 1) continuous_const (fun _ => zero_le_one) fun x => ?_
  rw [norm_T_const]; simp
lemma lsA_af_sm (hτ : 16 ≤ τ₀) (T : Finset (E.Blk (E.J + m))) : ContDiff ℝ ∞ (lsA_af E m V K T) := ((lsA_mT1 H hl hτ T).ex lsA_pJ_cont).2.1

omit H hl in
lemma lsA_af_empty : lsA_af E m V K ∅ = fun _ => 1 := by
  funext χ
  simp [lsA_af, lsA_mf, lsA_m_empty]
/-- **The exact identity.** -/
theorem lsA_Zid (hτ : 16 ≤ τ₀) (χ : E.Fld) : (∏ a : E.Blk (E.J + m), lsA_df E m V a χ) * st_E (sh_Γ E m) (st_Z (E.w E.J) V K) χ = ln_Xi (st_G E.L E.N (E.J + m)) (fun Y => lsA_af E m V K Y χ) univ := by
  have hu : lsA_pre (lsA_up (L := E.L) (N := E.N) (J := E.J) m) univ = univ := by ext b; simp [lsA_mem_pre]
  have sm : ContDiff ℝ ∞ (st_Z (E.w E.J) V K) := by
    have : st_Z (E.w E.J) V K = fun φ : E.Fld => circ (st_G E.L E.N E.J) (fun b => st_I (E.w E.J) V b φ) (fun X => K X φ) univ := by funext φ; rw [st_Z, ← st_circ_eval (st_I (E.w E.J) V) K]
    rw [this]; unfold circ
    exact ContDiff.sum fun X _ => (contDiff_prod fun b _ => lsA_I_sm H.pr b).mul (lsA_ext_smooth H.pr.Kad.smooth X)
  rw [lsA_ga_E _ _ sm.continuous, ← integral_const_mul]
  have e1 : ∀ ζ, (∏ a : E.Blk (E.J + m), lsA_df E m V a χ) * st_Z (E.w E.J) V K (χ + ζ) = ∑ T ∈ (univ : Finset (E.Blk (E.J + m))).powerset, lsA_mf E m V K T χ ζ := fun ζ => by
    have := lsA_expandU (g := st_G E.L E.N E.J) (K := fun X => K X (χ + ζ)) (fun a => lsA_hx H.pr a χ ζ) univ
    rw [hu] at this
    rw [st_Z, ← st_circ_eval (st_I (E.w E.J) V) K]; exact this
  simp only [e1]
  rw [integral_finsetSum _ fun T _ => ((lsA_mT1 H hl hτ T).ex lsA_pJ_cont).1 χ, ln_Xi_eq]
  refine sum_congr rfl fun T _ => ?_
  exact alg_eq_ext_of_mul (F := fun T => lsA_af E m V K T χ) (Λ := univ) (by simp [lsA_af_empty]) (fun A B _ h => lsA_af_mul H.pr h χ) (subset_univ _)
end Rg
