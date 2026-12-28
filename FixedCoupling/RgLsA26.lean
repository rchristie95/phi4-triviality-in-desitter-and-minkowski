import FixedCoupling.RgLsA25
/-!
Package S4b (first half), part 26: joint smoothness in `(χ, ζ)`; functions with an integrable majorant; the far blocks factorise.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
section T1
variable {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace Ω] {μ : Measure Ω} {p : Seminorm ℝ X}
/-- Smooth with an integrable majorant. -/
structure lsA_T1 (p : Seminorm ℝ X) (μ : Measure Ω) (F : X → Ω → ℂ) : Prop where
  meas : ∀ x, AEStronglyMeasurable (F x) μ
  sm : ∀ o, ContDiff ℝ ∞ fun x => F x o
  bd : ∃ (B : X → ℝ) (W : Ω → ℝ), Continuous B ∧ (∀ x, 0 ≤ B x) ∧ (∀ o, 0 ≤ W o) ∧ Integrable W μ ∧ ∀ o x, norm_T p (fun y => F y o) x ≤ ENNReal.ofReal (B x * W o)
lemma lsA_Tame.t1 [IsProbabilityMeasure μ] {F : X → Ω → ℂ} (h : lsA_Tame p μ F) : lsA_T1 p μ F := by
  obtain ⟨B, W, h1, h2, h3, h4⟩ := h.bd
  exact ⟨h.meas, h.sm, B, W, h1, h2, h3.nn, h3.int1, h4⟩
lemma lsA_T1.add {F F' : X → Ω → ℂ} (h : lsA_T1 p μ F) (h' : lsA_T1 p μ F') : lsA_T1 p μ fun x o => F x o + F' x o := by
  obtain ⟨B, W, hB, B0, W0, hW, b⟩ := h.bd
  obtain ⟨B', W', hB', B0', W0', hW', b'⟩ := h'.bd
  refine ⟨fun x => (h.meas x).add (h'.meas x), fun o => (h.sm o).add (h'.sm o), fun x => B x + B' x, fun o => W o + W' o, hB.add hB', fun x => add_nonneg (B0 x) (B0' x), fun o => add_nonneg (W0 o) (W0' o), hW.add hW', fun o x => ?_⟩
  refine (norm_T_add_le p (h.sm o) (h'.sm o) x).trans ((add_le_add (b o x) (b' o x)).trans ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg (B0 x) (W0 o)) (mul_nonneg (B0' x) (W0' o))]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [mul_nonneg (B0 x) (W0' o), mul_nonneg (B0' x) (W0 o)]
lemma lsA_T1.dmul {F : X → Ω → ℂ} (h : lsA_T1 p μ F) {D : X → ℂ} (hD : ContDiff ℝ ∞ D) {B' : X → ℝ} (hB' : Continuous B') (B0' : ∀ x, 0 ≤ B' x) (b' : ∀ x, norm_T p D x ≤ ENNReal.ofReal (B' x)) :
    lsA_T1 p μ fun x o => D x * F x o := by
  obtain ⟨B, W, hB, B0, W0, hW, b⟩ := h.bd
  refine ⟨fun x => (h.meas x).const_mul _, fun o => hD.mul (h.sm o), fun x => B' x * B x, W, hB'.mul hB, fun x => mul_nonneg (B0' x) (B0 x), W0, hW, fun o x => ?_⟩
  refine (norm_T_mul_le p hD (h.sm o) x).trans ((mul_le_mul' (b' x) (b o x)).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul (B0' x), mul_assoc]
lemma lsA_T1.zero : lsA_T1 p μ fun (_ : X) (_ : Ω) => (0:ℂ) :=
  ⟨fun _ => aestronglyMeasurable_const, fun _ => contDiff_const, fun _ => 0, fun _ => 0, continuous_const, fun _ => le_rfl, fun _ => le_rfl, integrable_zero _ _ _, fun _ x => by simp [norm_T_const]⟩
lemma lsA_T1.sum {ι : Type*} (s : Finset ι) {F : ι → X → Ω → ℂ} (h : ∀ i ∈ s, lsA_T1 p μ (F i)) : lsA_T1 p μ fun x o => ∑ i ∈ s, F i x o := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lsA_T1.zero
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
lemma lsA_T1.sub {F F' : X → Ω → ℂ} (h : lsA_T1 p μ F) (h' : lsA_T1 p μ F') : lsA_T1 p μ fun x o => F x o - F' x o := by
  have := h.add (h'.dmul (D := fun _ => -1) contDiff_const (B' := fun _ => 1) continuous_const (fun _ => zero_le_one) fun x => by rw [norm_T_const]; simp)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using this
theorem lsA_T1.ex {F : X → Ω → ℂ} (h : lsA_T1 p μ F) (hp : Continuous p) :
    (∀ x, Integrable (F x) μ) ∧ ContDiff ℝ ∞ (fun x => ∫ o, F x o ∂μ) ∧
    ∀ p' : Seminorm ℝ X, Continuous p' → (∃ C : ℝ, ∀ x, ‖x‖ ≤ C * p' x) → (∀ (G : X → ℂ) x, norm_T p' G x ≤ norm_T p G x) →
      ∀ φ, norm_T p' (fun x => ∫ o, F x o ∂μ) φ ≤ ∫⁻ o, norm_T p' (fun x => F x o) φ ∂μ := by
  obtain ⟨B, W, hB, B0, W0, hW, b⟩ := h.bd
  exact stE_smooth p hp h.meas h.sm hW W0 hB b
end T1

variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J} (H : lsA_Pr E m V K)
include H
lemma lsA_WB_sm (b : E.Blk E.J) : ContDiff ℝ ∞ (st_WB (E.w E.J) V b) := (H.WP b).1
lemma lsA_I_sm (b : E.Blk E.J) : ContDiff ℝ ∞ (st_I (E.w E.J) V b) := (Complex.contDiff_exp.comp (stD_VX_smooth V (st_bl b)).neg).mul (contDiff_const.add (lsA_WB_sm H b))
lemma lsA_EV_sm (a : E.Blk (E.J + m)) : ContDiff ℝ ∞ (st_E (sh_Γ E m) (st_VX V (st_bl a))) :=
  (lsA_EV_det (V := V) H (p := norm_Phi 1 1 0) (lsA_Phi_cont _ _ _) ⟨1, fun x => by simpa using norm_sup_le_Phi (h := 1) (R := 1) one_ne_zero 0 x⟩ a).1
lemma lsA_jA (a : E.Blk (E.J + m)) : ContDiff ℝ ∞ fun z : E.Fld × E.Fld => lsA_Af E m V a z.1 z.2 :=
  ((lsA_EV_sm H a).comp contDiff_fst).sub ((stD_VX_smooth V (st_bl a)).comp (contDiff_fst.add contDiff_snd))
lemma lsA_jW (b : E.Blk E.J) : ContDiff ℝ ∞ fun z : E.Fld × E.Fld => st_WB (E.w E.J) V b (z.1 + z.2) := (lsA_WB_sm H b).comp (contDiff_fst.add contDiff_snd)
lemma lsA_jv (a : E.Blk (E.J + m)) : ContDiff ℝ ∞ fun z : E.Fld × E.Fld => lsA_vf E m V a z.1 z.2 := ContDiff.sum fun b _ => lsA_jW H b
lemma lsA_jx (a : E.Blk (E.J + m)) : ContDiff ℝ ∞ fun z : E.Fld × E.Fld => lsA_xf E m V a z.1 z.2 :=
  ((Complex.contDiff_exp.comp (lsA_jA H a)).mul (contDiff_prod fun b _ => contDiff_const.add (lsA_jW H b))).sub contDiff_const
lemma lsA_jP (t t' : ℂ) (a : E.Blk (E.J + m)) : ContDiff ℝ ∞ fun z : E.Fld × E.Fld => lsA_P (t * lsA_Af E m V a z.1 z.2) (t' * lsA_vf E m V a z.1 z.2) :=
  lsA_P_smooth (contDiff_const.mul (lsA_jA H a)) (contDiff_const.mul (lsA_jv H a))
lemma lsA_jm (T : Finset (E.Blk (E.J + m))) : ContDiff ℝ ∞ fun z : E.Fld × E.Fld => lsA_mf E m V K T z.1 z.2 :=
  lsA_m_smooth (E := E.Fld × E.Fld) (fun a => lsA_jx H a) (fun a => Complex.contDiff_exp.comp ((lsA_EV_sm H a).comp contDiff_fst))
    (fun b => (lsA_I_sm H b).comp (contDiff_fst.add contDiff_snd)) (fun X hX => (H.Kad.smooth X hX).comp (contDiff_fst.add contDiff_snd)) T

omit H in
lemma lsA_slice {F : E.Fld × E.Fld → ℂ} (h : ContDiff ℝ ∞ F) : (∀ ζ, ContDiff ℝ ∞ fun χ => F (χ, ζ)) ∧ ∀ χ, Continuous fun ζ => F (χ, ζ) :=
  ⟨fun _ => h.comp (contDiff_id.prodMk contDiff_const), fun _ => h.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- Functions near far sets of big blocks are independent. -/
lemma lsA_far_mul {A B : Finset (E.Blk (E.J + m))} (h : alg_Far (st_G E.L E.N (E.J + m)) A B) {F₁ F₂ : E.Fld → ℂ} (m1 : Continuous F₁) (m2 : Continuous F₂)
    (d1 : norm_Dep F₁ (lsA_YU A)) (d2 : norm_Dep F₂ (lsA_YU B)) :
    ∫ ζ, F₁ ζ * F₂ ζ ∂(mom_ga (sh_Γ E m)) = (∫ ζ, F₁ ζ ∂(mom_ga (sh_Γ E m))) * ∫ ζ, F₂ ζ ∂(mom_ga (sh_Γ E m)) := by
  have m3 : Continuous fun ζ => F₁ ζ * F₂ ζ := m1.mul m2
  rw [mom_ga_eq, integral_map (by fun_prop) m3.aestronglyMeasurable, integral_map (by fun_prop) m1.aestronglyMeasurable, integral_map (by fun_prop) m2.aestronglyMeasurable]
  exact lsA_int_mul H.psd (lsA_YU_far H h) m1.measurable m2.measurable d1 d2

/-- `a_{A ∪ B} = a_A a_B` for far `A`, `B`. -/
theorem lsA_af_mul {A B : Finset (E.Blk (E.J + m))} (h : alg_Far (st_G E.L E.N (E.J + m)) A B) (χ : E.Fld) : lsA_af E m V K (A ∪ B) χ = lsA_af E m V K A χ * lsA_af E m V K B χ := by
  have e : ∀ ζ, lsA_mf E m V K (A ∪ B) χ ζ = lsA_mf E m V K A χ ζ * lsA_mf E m V K B χ ζ := fun ζ => lsA_m_union (fun b b' hb => lsA_up_adj H.hj hb) h
  unfold lsA_af
  simp only [e]
  exact lsA_far_mul H h ((lsA_slice (lsA_jm H A)).2 χ) ((lsA_slice (lsA_jm H B)).2 χ) (fun _ _ q => lsA_m_dep H A (fun _ _ => rfl) q) fun _ _ q => lsA_m_dep H B (fun _ _ => rfl) q

theorem lsA_P_mul (t t' : ℂ) (χ : E.Fld) (A B : Finset (E.Blk (E.J + m))) (h : alg_Far (st_G E.L E.N (E.J + m)) A B) :
    ∫ ζ, ∏ a ∈ A ∪ B, lsA_P (t * lsA_Af E m V a χ ζ) (t' * lsA_vf E m V a χ ζ) ∂(mom_ga (sh_Γ E m)) =
      (∫ ζ, ∏ a ∈ A, lsA_P (t * lsA_Af E m V a χ ζ) (t' * lsA_vf E m V a χ ζ) ∂(mom_ga (sh_Γ E m))) * ∫ ζ, ∏ a ∈ B, lsA_P (t * lsA_Af E m V a χ ζ) (t' * lsA_vf E m V a χ ζ) ∂(mom_ga (sh_Γ E m)) := by
  simp only [prod_union h.disjoint]
  have hc : ∀ A : Finset (E.Blk (E.J + m)), Continuous fun ζ => ∏ a ∈ A, lsA_P (t * lsA_Af E m V a χ ζ) (t' * lsA_vf E m V a χ ζ) := fun A =>
    continuous_finsetProd _ fun a _ => (lsA_slice (lsA_jP H t t' a)).2 χ
  have hd : ∀ A : Finset (E.Blk (E.J + m)), norm_Dep (fun ζ => ∏ a ∈ A, lsA_P (t * lsA_Af E m V a χ ζ) (t' * lsA_vf E m V a χ ζ)) (lsA_YU A) := fun A ζ ζ' q =>
    prod_congr rfl fun a ha => by rw [lsA_A_dep H a (fun _ _ => rfl) fun x hx => q x ⟨a, ha, hx⟩, lsA_v_dep H a (fun _ _ => rfl) fun x hx => q x ⟨a, ha, hx⟩]
  exact lsA_far_mul H h (hc A) (hc B) (hd A) (hd B)
end Rg
