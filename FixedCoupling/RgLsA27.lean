import FixedCoupling.RgLsA26
import FixedCoupling.RgLsA10
import FixedCoupling.RgLsA11
/-!
Package S4b (first half), part 27: the quantitative hypotheses (Lemma 5 and the moments of `D`), and the majorant of `(I ∘ K)(B)(χ + ζ)`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
/-- `α_Y = C e^{|Y|} A(Y) lam^{|Y|}`. -/
noncomputable def lsA_al (E : fl_Par) (C lam : ℝ) (Y : Finset (E.Blk E.J)) : ℝ := C * Real.exp Y.card * st_A E.q 1 Y * lam ^ Y.card
/-- The quantitative hypotheses. -/
structure lsA_Bd (E : fl_Par) (m : ℕ) (V : E.Pot) (K : E.Act E.J) (C a s δ g G lam A₁ τ₀ : ℝ) : Prop where
  pr : lsA_Pr E m V K
  C0 : 0 ≤ C
  a0 : 0 ≤ a
  s0 : 0 ≤ s
  G0 : 0 ≤ G
  ρ0 : 0 < E.q.ρ
  lam1 : 1 ≤ lam
  bI : ∀ (b : E.Blk E.J) φ, E.T E.J (fun ψ => Complex.exp (-st_Vb V b ψ)) φ * (1 + E.T E.J (st_WB (E.w E.J) V b) φ) ≤ ENNReal.ofReal (lsA_Ih E a δ g G b φ)
  bK : ∀ X, Conn (st_G E.L E.N E.J) X → ∀ φ, E.T E.J (K X) φ ≤ ENNReal.ofReal (lsA_Kh E C a s δ g G X φ)
  bA : ∀ (b : E.Blk E.J), ∑ Y ∈ (open Classical in (univ : Finset (Finset (E.Blk E.J))).filter fun Y => Conn (st_G E.L E.N E.J) Y ∧ b ∈ Y), lsA_al E C lam Y * Real.exp (9 * Y.card) ≤ A₁
  hsA : s * A₁ ≤ 1 / 64
  τ0 : 1 ≤ τ₀
  bD : ∀ τ : ℝ, 0 ≤ τ → τ ≤ τ₀ → ∀ X : Finset (E.Blk E.J), ∫⁻ ζ, ENNReal.ofReal (Real.exp (τ * ∑ b ∈ X, E.D b ζ ^ 2)) ∂(mom_ga (sh_Γ E m)) ≤ ENNReal.ofReal (Real.exp X.card)

variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J} {C a s δ g G lam A₁ τ₀ : ℝ}
lemma lsA_D_add (b : E.Blk E.J) (χ ζ : E.Fld) : E.D b (χ + ζ) ≤ E.D b χ + E.D b ζ := map_add_le_add _ _ _
lemma lsA_Dn (b : E.Blk E.J) (χ : E.Fld) : 0 ≤ E.D b χ := apply_nonneg _ _
lemma lsA_D_cont (b : E.Blk E.J) : Continuous (E.D b) :=
  continuousOn_univ.1 ((norm_PhiA (E.ℓ E.J) ((E.L ^ E.J : ℕ) : ℝ≥0) E.q.P (st_nb 16 b) (st_cht b) : Seminorm ℝ E.Fld).convexOn.continuousOn isOpen_univ)
lemma lsA_D_le (b : E.Blk E.J) (χ : E.Fld) : E.D b χ ≤ norm_Phi (E.ℓ E.J) ((E.L ^ E.J : ℕ) : ℝ≥0) E.q.P χ := norm_inf_le _ _ _
lemma lsA_ξ_le (b : E.Blk E.J) (χ : E.Fld) : E.ξ b χ ≤ norm_Phi (E.ℓ E.J) ((E.L ^ E.J : ℕ) : ℝ≥0) E.q.P χ := norm_inf_le _ _ _

variable (H : lsA_Bd E m V K C a s δ g G lam A₁ τ₀)
include H
lemma lsA_Bd.al0 (Y : Finset (E.Blk E.J)) : 0 ≤ lsA_al E C lam Y := by
  have := (lsA_A0 (q := E.q) H.ρ0 1 Y).le
  have := H.C0; have := H.lam1
  unfold lsA_al; positivity
lemma lsA_Bd.A0 (b : E.Blk E.J) : 0 ≤ A₁ := (sum_nonneg fun Y _ => mul_nonneg (H.al0 Y) (Real.exp_pos _).le).trans (H.bA b)
lemma lsA_Bd.bA' (B : Finset (E.Blk E.J)) (b : E.Blk E.J) : ∑ Y ∈ (open Classical in B.powerset.filter fun Y => Conn (st_G E.L E.N E.J) Y ∧ b ∈ Y), lsA_al E C lam Y * Real.exp (9 * Y.card) ≤ A₁ := by
  classical
  refine (sum_le_sum_of_subset_of_nonneg ?_ fun Y _ _ => mul_nonneg (H.al0 Y) (Real.exp_pos _).le).trans (H.bA b)
  intro Y hY
  have := (mem_filter.1 hY).2
  exact mem_filter.2 ⟨mem_univ _, this⟩
/-- `(I ∘ K)(B)` at `χ + ζ`, `D_b(χ) ≤ d`. -/
theorem lsA_circ_bd {d : ℝ} {χ : E.Fld} (hd : ∀ b : E.Blk E.J, E.D b χ ≤ d) (ζ : E.Fld) (B : Finset (E.Blk E.J)) :
    circ (st_G E.L E.N E.J) (fun b => ENNReal.ofReal (lsA_Ih E a δ g G b (χ + ζ))) (fun Y => ENNReal.ofReal lam ^ Y.card * ENNReal.ofReal (lsA_Kh E C a s δ g G Y (χ + ζ))) B ≤
      ENNReal.ofReal (lsA_M (st_G E.L E.N E.J) a d (lsA_al E C lam) B fun b => E.D b ζ) := by
  classical
  have a0 := H.a0; have s0 := H.s0; have C0 := H.C0; have l1 := H.lam1
  have Q0 := fun b => lsA_Q0 E (δ := δ) (g := g) H.G0 b (χ + ζ)
  have e : ∀ Y : Finset (E.Blk E.J), ENNReal.ofReal lam ^ Y.card * ENNReal.ofReal (lsA_Kh E C a s δ g G Y (χ + ζ)) =
      ENNReal.ofReal (Real.exp (-∑ b ∈ Y, lsA_Q E δ g G b (χ + ζ)) * (lsA_al E C lam Y * (s * ∑ b ∈ Y, lsA_Q E δ g G b (χ + ζ) + a * Real.exp (∑ b ∈ Y, 4 * E.D b (χ + ζ) ^ 2)))) := fun Y => by
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity), lsA_Kh, lsA_al, ← mul_sum _ _ (4:ℝ)]
    congr 1; ring
  simp only [e]
  rw [lsA_circ_ofReal (fun b => by unfold lsA_Ih; positivity) fun Y => ?_]
  · refine ENNReal.ofReal_le_ofReal ?_
    refine (lsA_stab (θ := 1/64) (A := A₁) (by norm_num) a0 s0 Q0 H.al0 (fun b _ => ?_) H.hsA (D := fun b => 4 * E.D b (χ + ζ) ^ 2)).trans ?_
    · refine le_trans (sum_le_sum fun Y _ => ?_) (H.bA' B b)
      exact le_mul_of_one_le_right (H.al0 Y) (Real.one_le_exp (by positivity))
    · refine lsA_M_dom a0 H.al0 B fun b => ?_
      have h1 := lsA_D_add b χ ζ
      have h2 := hd b
      have h3 := lsA_Dn b ζ
      have h4 := lsA_Dn b χ
      have h5 := lsA_Dn b (χ + ζ)
      nlinarith [sq_nonneg (d - E.D b ζ)]
  · have := H.al0 Y
    have := sum_nonneg fun b (_ : b ∈ Y) => Q0 b
    positivity

/-- The moments of the majorant. -/
theorem lsA_M_bd {p : ℝ} (hp : 1 ≤ p) (hp' : 16 * p ≤ τ₀) (B : Finset (E.Blk E.J)) :
    lsA_N (mom_ga (sh_Γ E m)) p (fun ζ => ENNReal.ofReal (lsA_M (st_G E.L E.N E.J) a 1 (lsA_al E C lam) B fun b => E.D b ζ)) ≤ ENNReal.ofReal (Real.exp ((1 + Real.exp 9 + A₁) * a * B.card)) :=
  lsA_M_mom H.a0 H.al0 (fun b => (lsA_D_cont b).measurable) hp (fun b _ => H.bA' B b) fun X _ => H.bD _ (by positivity) hp' X

lemma lsA_Bd.TI (b : E.Blk E.J) (φ : E.Fld) : E.T E.J (st_I (E.w E.J) V b) φ ≤ ENNReal.ofReal (lsA_Ih E a δ g G b φ) := by
  refine le_trans ?_ (H.bI b φ)
  have h1 : ContDiff ℝ ∞ fun ψ => Complex.exp (-st_Vb V b ψ) := Complex.contDiff_exp.comp (stD_VX_smooth V (st_bl b)).neg
  refine (norm_T_mul_le _ h1 (contDiff_const.add (lsA_WB_sm H.pr b)) φ).trans (mul_le_mul_right ?_ _)
  refine (norm_T_add_le _ contDiff_const (lsA_WB_sm H.pr b) φ).trans (add_le_add_left (le_of_eq ?_) _)
  rw [norm_T_const]; simp

/-- `(I ∘ K)(B)(χ + ζ)` is smooth in `χ` with an integrable majorant. -/
theorem lsA_circ_t1 (hτ : 16 ≤ τ₀) (B : Finset (E.Blk E.J)) :
    lsA_T1 (st_Ph E.q E.N E.J (E.ℓ E.J)) (mom_ga (sh_Γ E m)) fun χ ζ => circ (st_G E.L E.N E.J) (fun b => st_I (E.w E.J) V b (χ + ζ)) (fun X => K X (χ + ζ)) B := by
  classical
  have sm : ContDiff ℝ ∞ fun φ : E.Fld => circ (st_G E.L E.N E.J) (fun b => st_I (E.w E.J) V b φ) (fun X => K X φ) B := by
    unfold circ
    exact ContDiff.sum fun X _ => (contDiff_prod fun b _ => lsA_I_sm H.pr b).mul (lsA_ext_smooth H.pr.Kad.smooth X)
  set p : Seminorm ℝ E.Fld := st_Ph E.q E.N E.J (E.ℓ E.J)
  have hp : Continuous p := continuousOn_univ.1 (p.convexOn.continuousOn isOpen_univ)
  refine ⟨fun χ => (sm.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable, fun ζ => sm.comp (contDiff_id.add contDiff_const), ?_⟩
  refine ⟨fun χ => Real.exp (16 * p χ ^ 2 * B.card), fun ζ => lsA_M (st_G E.L E.N E.J) a 1 (lsA_al E C lam) B fun b => E.D b ζ, by fun_prop, fun _ => (Real.exp_pos _).le, fun ζ => lsA_M_nonneg H.a0 H.al0 B _, ?_, fun ζ χ => ?_⟩
  · have m : Measurable fun ζ => lsA_M (st_G E.L E.N E.J) a 1 (lsA_al E C lam) B fun b => E.D b ζ := by
      have := fun b : E.Blk E.J => (lsA_D_cont b).measurable
      unfold lsA_M; fun_prop
    refine ⟨m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ζ => lsA_M_nonneg H.a0 H.al0 B _)]
    have := lsA_M_bd H le_rfl (by linarith) B
    simp only [lsA_N, ENNReal.rpow_one, div_one] at this
    exact this.trans_lt ENNReal.ofReal_lt_top
  · have e1 := stG_T_shift p (fun φ => circ (st_G E.L E.N E.J) (fun b => st_I (E.w E.J) V b φ) (fun X => K X φ) B) ζ χ
    refine e1.le.trans ?_
    have e2 : norm_T p (fun φ => circ (st_G E.L E.N E.J) (fun b => st_I (E.w E.J) V b φ) (fun X => K X φ) B) (χ + ζ) ≤
        circ (st_G E.L E.N E.J) (fun b => norm_T p (st_I (E.w E.J) V b) (χ + ζ)) (fun X => norm_T p (K X) (χ + ζ)) B := by
      unfold circ
      refine (lsA_T_sum p _ (fun X _ => (contDiff_prod fun b _ => lsA_I_sm H.pr b).mul (lsA_ext_smooth H.pr.Kad.smooth X)) _).2.trans (sum_le_sum fun X _ => ?_)
      refine (norm_T_mul_le p (contDiff_prod fun b _ => lsA_I_sm H.pr b) (lsA_ext_smooth H.pr.Kad.smooth X) _).trans (mul_le_mul' ?_ (lsA_ext_T p H.pr.Kad.smooth X _))
      exact norm_T_prod_le p _ (fun b _ => lsA_I_sm H.pr b) _
    refine e2.trans ((lsA_circ_mono (fun b _ => H.TI b (χ + ζ)) fun Y _ hY => ?_).trans ((lsA_circ_bd H (fun b => lsA_D_le b χ) ζ B).trans ?_))
    · refine (H.bK Y hY _).trans (le_mul_of_one_le_left zero_le (one_le_pow₀ ?_))
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal H.lam1
    · refine ENNReal.ofReal_le_ofReal ((lsA_M_d H.a0 H.al0 B _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le))
      unfold lsA_M
      have a0 := H.a0
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun Z _ => sum_le_sum fun X _ => mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) ?_ ?_ (by positivity)) (Real.exp_pos _).le) (by positivity)
      · have : (0:ℝ) ≤ Z.card := by positivity
        nlinarith
      · refine prod_le_prod₀ (fun Y _ => by have := H.al0 Y; positivity) fun Y _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by have := H.al0 Y; positivity)
        have : (0:ℝ) ≤ Y.card := by positivity
        nlinarith
      · exact prod_nonneg fun Y _ => by have := H.al0 Y; positivity
end Rg
