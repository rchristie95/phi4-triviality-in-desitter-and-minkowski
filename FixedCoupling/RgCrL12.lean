import FixedCoupling.RgCrL11
import FixedCoupling.RgCrO6
import FixedCoupling.RgCrE6
/-!
# Package C14, part 12: **`crit_a → crit_b → crit_c → crit_lim`**
-/
open Finset MeasureTheory Filter
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

/-- The sizes of the constants. -/
theorem crL_tri : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => 3 ≤ q.P ∧ 2 * q.P + 15 ≤ 2 * Nc ∧ 81 ≤ L ∧ 80 + 2 * q.P < L ∧ 0 < q.ρ ∧ 1 ≤ q.l₀ := by
  intro P hP Nc hNc k₀ hk hk1
  refine ⟨1, one_pos, fun κ _ _ => ⟨82 + 2 * P, fun L _ hL l₀ hl => ⟨1, le_rfl, fun Cp _ => ⟨1, one_pos, fun ρ hρ _ => ⟨1, one_pos, fun CL CR Cc _ _ _ Mc _ =>
    ⟨hP, hNc, by omega, by show 80 + 2 * P < L; omega, hρ, ?_⟩⟩⟩⟩⟩⟩
  have : (1 : ℝ) ≤ (L : ℝ) ^ (2 * P + 9) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  exact_mod_cast this.trans hl

/-- The context exists. -/
theorem crL_ctx : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∃ A C1 C2 M gs c B, crL_Ctx Nc L q Cp CR A C1 C2 M gs c B := by
  refine fl_mono (fl_and crL_tri (fl_and crO_own crT_Pt)) ?_
  rintro Nc L _ q Cp CL CR Cc Mc hCp _ hCR _ hst ⟨⟨hP, hNc, h1, h2, hρ, hl⟩, ⟨M, g1, M0, g10, own⟩, ⟨g2, g20, pt⟩⟩
  obtain ⟨g3, CB, g30, -, hstep⟩ := hst 1 le_rfl
  obtain ⟨A, A1, hadm⟩ := crE_adm (Nc := Nc) (L := L) (by omega) h1
  have A0 : 0 ≤ A := by linarith
  obtain ⟨C1, C10, H1⟩ := crE_ptL A A0
  obtain ⟨C2, C20, H2⟩ := crE_RL A A0
  obtain ⟨c, B, c0, hβ⟩ := crA_A1 Nc (by omega) L h1
  obtain ⟨gs, gs0, G1, G2, G3, G4⟩ : ∃ gs : ℝ, 0 < gs ∧ gs ≤ g1 ∧ gs ≤ g2 ∧ gs ≤ g3 ∧ gs ≤ 1 :=
    ⟨min g1 (min g2 (min g3 1)), lt_min g10 (lt_min g20 (lt_min g30 one_pos)), by simp only [min_le_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨A, C1, C2, M, gs, c, max B 1, ⟨hP, hNc, h1, h2, hl, hρ, hCp, hCR, A0, C10, C20, M0, gs0, G4, c0, lt_max_of_lt_right one_pos,
    fun N j σ m2 sc g gp hg hgs => own N j σ m2 sc g gp hg (hgs.trans G1), fun N j σ m2 sc g gp hg hgs h h' v K ad => ?_, ?_,
    fun N j σ m2 hj t => ?_, fun N j σ m2 hj t => hadm N j σ m2 ⟨t.s0, t.s1, t.m0, t.m1⟩ hj, H1, H2⟩⟩
  · have o := crE_kp_ok (Cp := Cp) sc hCR.le hstep hg (hgs.trans G3) h h' ad
    exact ⟨o.1, o.2.1, o.2.2.1⟩
  · intro N j ok σ m2 T g v K σ₀ m₀ T₀ g₀ v₀ K₀ h h0
    exact pt N j σ m2 T g v K σ₀ m₀ T₀ g₀ v₀ K₀ (fun n => ⟨(h n).1, (h n).2.1, (h n).2.2.1.trans G2, (h n).2.2.2⟩) ⟨h0.1, h0.2.1, h0.2.2.1.trans G2, h0.2.2.2⟩
  · have b := hβ N j σ m2 hj t.s0 t.s1 t.m0 t.m1 inferInstance
    exact ⟨b.1, b.2.trans (le_max_left _ _)⟩

theorem crL_Inf.mono {Nc L : ℕ} [NeZero L] {Cp C C' lam σ : ℝ} {g : ℕ → ℝ} {V : ℕ → ℝ × ℝ × ℝ} (h : crL_Inf Nc L Cp C lam σ g V) (hC : C ≤ C') :
    crL_Inf Nc L Cp C' lam σ g V :=
  { h with
    near := fun j => (h.near j).trans (by gcongr)
    z := fun j => (h.z j).trans (by have := (h.pos j).le; gcongr)
    nu := fun j => (h.nu j).trans (by have := (h.pos j).le; gcongr) }

/-- **(a), the limits.** -/
theorem crL_lim (ha : crit_a) (hb : crit_b) (hc : crit_c) : crit_lim := by
  refine fl_mono (fl_and (fl_and ha hb) (fl_and hc crL_ctx)) ?_
  rintro Nc L _ q Cp CL CR Cc Mc hCp _ hCR _ hst ⟨⟨⟨Ca, la, Ca0, la0, ha⟩, hb⟩, hc, ⟨A, C1, C2, M, gs, c, B, X⟩⟩ C hC
  set D := max C Ca with hD
  have D0 : 0 < D := lt_max_of_lt_left hC
  obtain ⟨Cb, lb, Cb0, lb0, hb⟩ := hb D D0
  obtain ⟨Cd, lc, Cd0, lc0, hc⟩ := hc D D0
  obtain ⟨lu, lu0, hu⟩ := crL_unique X D0.le
  have g0 := X.g0
  obtain ⟨ls, ls0, G1, G2, G3, G4, G5, G6⟩ : ∃ ls : ℝ, 0 < ls ∧ ls ≤ la ∧ ls ≤ lb ∧ ls ≤ lc ∧ ls ≤ lu ∧ ls ≤ gs / 2 ∧ ls ≤ 1 / (4 * D) :=
    ⟨min la (min lb (min lc (min lu (min (gs / 2) (1 / (4 * D)))))), lt_min la0 (lt_min lb0 (lt_min lc0 (lt_min lu0 (lt_min (by positivity) (by positivity))))),
      by simp only [min_le_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨ls, ls0, fun lam l0 l1 => ?_⟩
  have G7 := l1.trans G6
  rw [le_div_iff₀ (by positivity)] at G7
  have lD : crL_lm D gs lam := ⟨D0, l0, by linarith, by linarith⟩
  have CD : C ≤ D := le_max_left _ _
  have lC : crL_lm C gs lam := ⟨hC, l0, by linarith, by nlinarith⟩
  obtain ⟨nc, -, -, hc⟩ := hc lam l0 (l1.trans G3)
  have I : crL_In Nc L q Cp CR D lam (Cb + Cd) nc := by
    refine ⟨fun N hN σ m2 t => ?_, fun N hN σ m2 a1 a2 a3 a4 gb V K h k hk => ?_, fun N hN σ m2 a1 a2 a3 a4 gb V K h => ?_⟩
    · obtain ⟨gb, V, K, h⟩ := ha lam l0 (l1.trans G1) N hN σ m2 t.s0 t.s1 t.m0 t.m1
      exact ⟨gb, V, K, h.mono Ca0 (le_max_right _ _)⟩
    · refine (hb lam l0 (l1.trans G2) N hN σ m2 a1 a2 a3 a4 gb V K h k hk).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (h.pos (N - 1) (by omega)).le
    · refine (hc N hN σ m2 a1 a2 a3 a4 gb V K h).trans ?_
      gcongr; linarith
  have un : ∀ σ g V g' V', (L : ℝ)⁻¹ < σ → σ ≤ 1 → crL_Inf Nc L Cp D lam σ g V → crL_Inf Nc L Cp D lam σ g' V' → V 0 = V' 0 :=
    fun σ g V g' V' a1 a2 => hu lam l0 (l1.trans G4) σ a1 a2 g V g' V'
  obtain ⟨p, hp, hz⟩ : ∃ p : ℝ × ℝ, |p.1| ≤ C * (2 * lam) ∧ ∀ σ g V, (L : ℝ)⁻¹ < σ → σ ≤ 1 → crL_Inf Nc L Cp C lam σ g V → (V 0).2 = p := by
    by_cases ex : ∃ σ g V, (L : ℝ)⁻¹ < σ ∧ σ ≤ 1 ∧ crL_Inf Nc L Cp C lam σ g V
    · obtain ⟨σ, g, V, a1, a2, h⟩ := ex
      exact ⟨(V 0).2, (h.z 0).trans (mul_le_mul_of_nonneg_left h.up hC.le), fun σ' g' V' b1 b2 h' =>
        crL_two_sig X lD I un b1 b2 a1 a2 (h'.mono CD) (h.mono CD)⟩
    · exact ⟨0, by simp; positivity, fun σ g V a1 a2 h => absurd ⟨σ, g, V, a1, a2, h⟩ ex⟩
  refine ⟨p.1, p.2, hp, fun σ₀ hσ₀ ε hε => ?_⟩
  by_contra hcon
  push Not at hcon
  choose N hN s m s0 s1 m0 m1 gb V K hG hV using fun n : ℕ => hcon (n + 2)
  obtain ⟨σ, hσ, φ, hφ, hs⟩ := isCompact_Icc.tendsto_subseq (x := s) (s := Set.Icc σ₀ 1) fun n => ⟨s0 n, s1 n⟩
  have Sq : crL_Sq Nc L q Cp CR C lam N s m gb V K := ⟨hN, fun n => ⟨hσ₀.trans_le (s0 n), s1 n, m0 n, m1 n⟩, hG⟩
  obtain ⟨ψ, hψ, g, W, hi, hl⟩ := crL_cpt X lC (Sq.shift fun n => hφ.id_le n) (hσ₀.trans_le hσ.1) hs
  have e := hz σ g W (hσ₀.trans_le hσ.1) hσ.2 hi
  have l1 := ((continuous_fst.comp continuous_snd).tendsto _).comp hl
  have l2 := ((continuous_snd.comp continuous_snd).tendsto _).comp hl
  simp only [Function.comp, e] at l1 l2
  have e1 := (l1.sub_const p.1).abs.eventually (gt_mem_nhds (show |p.1 - p.1| < ε by simpa using hε))
  have e2 := (l2.sub_const p.2).abs.eventually (gt_mem_nhds (show |p.2 - p.2| < ε by simpa using hε))
  obtain ⟨n, h1, h2⟩ := (e1.and e2).exists
  exact absurd h2.le (not_le.2 (hV (φ (ψ n)) h1.le))
end Rg
