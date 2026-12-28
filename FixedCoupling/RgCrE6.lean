import FixedCoupling.RgCrE5
import FixedCoupling.RgCrE1
import FixedCoupling.RgCrA8
/-!
# Package C6, part 6: the constants of one step, collected (`crE_Pk`, `crE_pack`)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- The conditions on the parameters of the torus. -/
structure crE_cd (L N : ℕ) (σ m2 : ℝ) : Prop where
  s0 : (L : ℝ)⁻¹ < σ
  s1 : σ ≤ 1
  m0 : 0 ≤ m2
  m1 : m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹

/-- The coefficients are bounded. -/
theorem crE_adm {Nc L : ℕ} [NeZero L] (hNc : 9 ≤ Nc) (hL : 81 ≤ L) : ∃ A : ℝ, 1 ≤ A ∧ ∀ N j σ m2, crE_cd L N σ m2 → j + 1 < N →
    flow_Adm A 1 (crit_coef Nc L N j σ m2) := by
  obtain ⟨T, hT⟩ := crA_A2 Nc hNc L hL
  have L0 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  refine ⟨1 + (L : ℝ) ^ 2 + (L : ℝ) ^ 2 * |T| + ((L : ℝ) ^ 2) ^ 2 * |T| + |T|, by linarith [abs_nonneg T, mul_nonneg L0 (abs_nonneg T), mul_nonneg (sq_nonneg ((L : ℝ) ^ 2)) (abs_nonneg T)], fun N j σ m2 h hj => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hT N j σ m2 hj h.s0 h.s1 h.m0 h.m1 inferInstance
  have T0 := abs_nonneg T
  have LT : 0 ≤ (L : ℝ) ^ 2 * |T| := by positivity
  have LT2 : 0 ≤ ((L : ℝ) ^ 2) ^ 2 * |T| := by positivity
  have t : T ≤ 1 + (L : ℝ) ^ 2 + (L : ℝ) ^ 2 * |T| + ((L : ℝ) ^ 2) ^ 2 * |T| + |T| := by linarith [le_abs_self T]
  have elam : (crit_coef Nc L N j σ m2).lam = (L : ℝ) ^ 2 := rfl
  refine ⟨zero_le_one, le_rfl, ?_, h1.trans t, h2.trans t, h3.trans t, h4.trans t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try rw [mul_one]
  · rw [elam, abs_of_nonneg L0]; linarith
  · rw [show (crit_coef Nc L N j σ m2).γ = 1 / 3 from rfl, abs_of_pos (by norm_num)]; linarith
  · exact h5.trans t
  · exact h6.trans t
  · exact h7.trans t
  · exact h8.trans t
  · exact h9.trans t
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul, elam, abs_of_nonneg L0]
    have := mul_le_mul_of_nonneg_left (h2.trans (le_abs_self T)) L0
    linarith [h1.trans (le_abs_self T)]
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul, elam, abs_of_nonneg (sq_nonneg _)]
    have := mul_le_mul_of_nonneg_left (h4.trans (le_abs_self T)) (sq_nonneg ((L : ℝ) ^ 2))
    linarith [h3.trans (le_abs_self T)]

theorem crE_ab {Nc L : ℕ} [NeZero L] {A : ℝ} (hA : 1 ≤ A) {N : ℕ} {σ m2 : ℝ} 
    (H : ∀ j, j + 1 < N → flow_Adm A 1 (crit_coef Nc L N j σ m2)) {j : ℕ} (hj : j < N) :
    |crE_a Nc L N σ m2 j| ≤ A ∧ |crE_b Nc L N σ m2 j| ≤ A := by
  cases j with
  | zero => obtain ⟨a, b⟩ := crE_ab0 Nc L N σ m2; rw [a, b, abs_zero]; constructor <;> linarith
  | succ j =>
    have := H j hj
    exact ⟨this.ha', by rw [← (crE_b_eq Nc L N σ m2 j).2]; exact this.hb'⟩

theorem crE_scale {L N j P : ℕ} [NeZero L] {σ m2 : ℝ} (h1 : 81 ≤ L) (h2 : 80 + 2 * P < L) (h : crE_cd L N σ m2) (hj : j + 1 < N) :
    mom_Scale P L N j j σ 0 m2 (cov_Tj L σ (j + 1)) 1 :=
  (crit_ok (Nc := 0) (N := N) (J := j) (q := ⟨P, 1, 1, 1, 1⟩) (Cp := 1) (by omega) h1 h2 h.s0 h.s1 h.m0 h.m1).sc j le_rfl

/-- One step, all that is used. -/
structure crE_Pk (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CR A M gs : ℝ) : Prop where
  A1 : 1 ≤ A
  M0 : 0 ≤ M
  gs0 : 0 < gs
  gs1 : gs ≤ 1
  gr : 32 * A * Cp ^ 2 * gs ≤ 1 / 4 ∧ Cp * gs ≤ flow_rad A / 2
  adm : ∀ N j σ m2, crE_cd L N σ m2 → j + 1 < N → flow_Adm A 1 (crit_coef Nc L N j σ m2)
  step : ∀ N j σ m2, crE_cd L N σ m2 → j + 1 < N → ∀ g gp, 0 < g → g ≤ gs → g / 2 ≤ gp → gp ≤ g →
    ∀ (K K' : st_Act L N j) (U U' : ℝ × ℝ × ℝ), crE_Kd q g CR K → crE_Ud Cp g U → crE_Kd q g CR K' → crE_Ud Cp g U' →
      (st_Adm (crE_kp Nc L N σ m2 j K U) ∧ (∀ X φ, (crE_kp Nc L N σ m2 j K U X φ).im = 0) ∧
        (∀ T, st_pres L N (j + 1) T → st_SymK T (crE_kp Nc L N σ m2 j K U) (crE_kp Nc L N σ m2 j K U)) ∧ st_nK q 1 gp (crE_kp Nc L N σ m2 j K U) ≠ ⊤) ∧
      ct_V (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V (crE_in Nc L N σ m2 j U)) K = crit_V (crE_vp Nc L N σ m2 j K U) ∧
      st_nK q 1 gp (crE_kp Nc L N σ m2 j 0 U) ≤ ENNReal.ofReal (CR * gp ^ 3) ∧
      st_nK q 1 gp (crE_kp Nc L N σ m2 j K U - crE_kp Nc L N σ m2 j K' U') ≤
        ENNReal.ofReal (1 / 16) * st_nK q 1 g (K - K') + ENNReal.ofReal (M * g ^ 2 * ‖U - U'‖) ∧
      ‖crE_sc L (j + 1) (crE_vp Nc L N σ m2 j K U)‖ ≤ M * g ∧
      ‖crE_rho Nc L N σ m2 j K U‖ ≤ M * g ^ 3 ∧
      ‖crE_rho Nc L N σ m2 j K U - crE_rho Nc L N σ m2 j K' U'‖ ≤ M * (st_nK q 1 g (K - K')).toReal + M * g ^ 2 * ‖U - U'‖

theorem crE_pack {Nc L : ℕ} [NeZero L] {q : st_Prm} {Cp CL CR Cc A : ℝ} {Mc : ℕ → ℕ → ℝ} (hP : 3 ≤ q.P) (hNc : 2 * q.P + 15 ≤ 2 * Nc) (h1 : 81 ≤ L) (h2 : 80 + 2 * q.P < L)
    (hl : 1 ≤ q.l₀) (hC : 2 ≤ Cp) (hR : 0 < CR) (hst : fl_StepOK Nc L q Cp CL CR Cc Mc) (hown : ∃ M gs : ℝ, 0 < M ∧ 0 < gs ∧ crE_Own Nc L q Cp CR M gs)
    (hA : 1 ≤ A) (hadm : ∀ N j σ m2, crE_cd L N σ m2 → j + 1 < N → flow_Adm A 1 (crit_coef Nc L N j σ m2)) :
    ∃ M gs, crE_Pk Nc L q Cp CR A M gs := by
  obtain ⟨M, g1, M0, g10, hown⟩ := hown
  obtain ⟨g2, CB, g20, -, hstep⟩ := hst 1 le_rfl
  have A0 : 0 ≤ A := by linarith
  obtain ⟨C1, C10, H1⟩ := crE_ptL A A0
  obtain ⟨C2, C20, H2⟩ := crE_RL A A0
  have r0 := flow_rad_pos A0
  -- a bound for `g`
  have bd : ∀ {c d : ℝ}, 0 ≤ c → 0 < d → 0 < d / (c + 1) ∧ ∀ g, 0 ≤ g → g ≤ d / (c + 1) → c * g ≤ d := fun hc hd => ⟨by positivity, fun g g0 h => by
    rw [le_div_iff₀ (by positivity)] at h; nlinarith⟩
  have C0 : 0 ≤ Cp := by linarith
  obtain ⟨a1, b1⟩ := bd (c := Cp) (d := flow_rad A / 2) C0 (by linarith)
  obtain ⟨a2, b2⟩ := bd (c := 32 * A * Cp ^ 2) (d := 1 / 4) (by positivity) (by norm_num)
  obtain ⟨a3, b3⟩ := bd (c := 2 * Cp) (d := 1) (by positivity) (by norm_num)
  obtain ⟨a4, b4⟩ := bd (c := C1 * (2 * Cp)) (d := 1 / 2) (by positivity) (by norm_num)
  obtain ⟨a5, b5⟩ := bd (c := 8 * (L : ℝ) ^ 2 * M * CR) (d := 1 / 2) (by positivity) (by norm_num)
  obtain ⟨gs, gs0, G⟩ : ∃ gs : ℝ, 0 < gs ∧ gs ≤ g1 ∧ gs ≤ g2 ∧ gs ≤ 1 ∧ gs ≤ flow_rad A / 2 / (Cp + 1) ∧ gs ≤ 1 / 4 / (32 * A * Cp ^ 2 + 1) ∧
      gs ≤ 1 / (2 * Cp + 1) ∧ gs ≤ 1 / 2 / (C1 * (2 * Cp) + 1) ∧ gs ≤ 1 / 2 / (8 * (L : ℝ) ^ 2 * M * CR + 1) :=
    ⟨min g1 (min g2 (min 1 (min _ (min _ (min _ (min _ _)))))), lt_min g10 (lt_min g20 (lt_min one_pos (lt_min a1 (lt_min a2 (lt_min a3 (lt_min a4 a5)))))),
      by simp only [min_le_iff, le_refl, true_or, or_true, and_self]⟩
  obtain ⟨G1, G2, G3, G4, G5, G6, G7, G8⟩ := G
  set m1 := 2 * M * (q.l₀ : ℝ) ^ 4
  set m2' := 2 * C1 * Cp + 8 * (L : ℝ) ^ 2 * M * CR
  set m3 := (1 + 8 * A) * (8 * (L : ℝ) ^ 2 * M * CR) + 8 * C2 * Cp ^ 3
  set m4 := (1 + 16 * A) * (2 * (L : ℝ) ^ 2 * M)
  set m5 := m4 * (2 * (q.l₀ : ℝ) ^ 4) + 16 * A * (8 * (L : ℝ) ^ 2 * M * CR) * C1 + 8 * C2 * Cp ^ 2
  have p1 : 0 ≤ m1 := by positivity
  have p2 : 0 ≤ m2' := by positivity
  have p3 : 0 ≤ m3 := by positivity
  have p4 : 0 ≤ m4 := by positivity
  have p5 : 0 ≤ m5 := by positivity
  refine ⟨m1 + m2' + m3 + m4 + m5, gs, hA, by positivity, gs0, G3, ⟨b2 _ gs0.le G5, b1 _ gs0.le G4⟩, hadm,
    fun N j σ m2 h hj g gp hg hgs hgp hgp' K K' U U' hK hU hK' hU' => ?_⟩
  have hsc := crE_scale (P := q.P) h1 h2 h hj
  have hc := hadm N j σ m2 h hj
  have s1 := b1 g hg.le (hgs.trans G4)
  have s2 := b2 g hg.le (hgs.trans G5)
  have s3 := b3 g hg.le (hgs.trans G6)
  have s4 := b4 g hg.le (hgs.trans G7)
  have s5 := b5 g hg.le (hgs.trans G8)
  obtain ⟨r1, r2, r3, r4, r5⟩ := crE_step hNc hl hown M0.le hR.le A0 hC C10 C20 H1 H2 hsc hc hg (hgs.trans G1) hgp hgp' (hgs.trans G3) s1 s2
    (by linarith) (by linarith) s5 K K' U U' hK hU hK' hU'
  have ha := hc.ha; have hb := hc.hb
  rw [(crE_a_eq Nc L N σ m2 j).1] at ha
  rw [(crE_b_eq Nc L N σ m2 j).1] at hb
  have ad := crE_Ad_of A0 hC hg s1 s2 ha hb hU hK (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2)
  have u0 := norm_nonneg (U - U')
  have n0 : 0 ≤ (st_nK q 1 g (K - K')).toReal := ENNReal.toReal_nonneg
  refine ⟨crE_kp_ok hsc hR.le hstep hg (hgs.trans G2) hgp hgp' ad, (hown N j σ m2 hsc g gp hg (hgs.trans G1) hgp hgp').2.1 _ _ ad, r1,
    r2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)), r3.trans ?_, r4.trans ?_, r5.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show m1 ≤ m1 + m2' + m3 + m4 + m5 by linarith) (sq_nonneg g)) u0
  · calc _ = m2' * g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hg.le
  · exact mul_le_mul_of_nonneg_right (show m3 ≤ m1 + m2' + m3 + m4 + m5 by linarith) (by positivity)
  · calc _ ≤ (m1 + m2' + m3 + m4 + m5) * (st_nK q 1 g (K - K')).toReal + (m1 + m2' + m3 + m4 + m5) * (g ^ 2 * ‖U - U'‖) :=
          add_le_add (mul_le_mul_of_nonneg_right (show m4 ≤ m1 + m2' + m3 + m4 + m5 by linarith) n0)
            (mul_le_mul_of_nonneg_right (show m5 ≤ m1 + m2' + m3 + m4 + m5 by linarith) (by positivity))
      _ = _ := by ring
end Rg
