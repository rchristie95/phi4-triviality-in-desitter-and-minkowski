import FixedCoupling.RgCrL4
import FixedCoupling.RgCrL6
/-!
# Package C14, part 7: flows on the infinite lattice, and one such flow in the coordinates `U = T(x)`
-/
open Finset MeasureTheory Filter
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

/-- A massless flow of infinite length: its steps are those of every torus on which they are defined. -/
structure crL_Inf (Nc L : ℕ) [NeZero L] (Cp C lam σ : ℝ) (g : ℕ → ℝ) (V : ℕ → ℝ × ℝ × ℝ) : Prop where
  start : g 0 = (V 0).1 ∧ (V 0).1 = lam * (1 + (V 0).2.1) ^ 2
  up : g 0 ≤ 2 * lam
  pos : ∀ j, 0 < g j
  ratio : ∀ j, g j / 2 ≤ g (j + 1) ∧ g (j + 1) ≤ g j
  recur : ∀ j, g (j + 1) = g j - (crit_coef Nc L (j + 2) j σ 0).β * g j ^ 2
  near : ∀ j, |(V j).1 - g j| ≤ C * (g j ^ 2 * |Real.log (g j)|)
  z : ∀ j, |(V j).2.1| ≤ C * g j
  nu : ∀ j, |(V j).2.2| ≤ C * g j / (L : ℝ) ^ (2 * j)
  dm : ∀ j, crL_Dm L j Cp (g j) (V j)
  step : ∀ N j, j + 1 < N → V (j + 1) = crL_vp Nc L N σ 0 j (V j) (crL_K Nc L N σ 0 V j)

/-- Smallness of a coupling. -/
structure crL_Sm (A C1 E D C gs x : ℝ) : Prop where
  s1 : x ≤ gs
  s2 : D * x ≤ 1
  s3 : C1 * (D * x) ≤ 1 / 2
  s4 : E * x ≤ 1 / 2
  s5 : 8 * A * (D * x) ≤ 1 / 2
  s6 : C * (x * |Real.log x|) ≤ 1 / 4
  s7 : 1 ≤ |Real.log x|

theorem crL_Sm_ex (A C1 E D C : ℝ) {gs : ℝ} (hgs : 0 < gs) : ∃ xs : ℝ, 0 < xs ∧ ∀ x, 0 < x → x ≤ xs → crL_Sm A C1 E D C gs x := by
  have ide : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have li : ∀ c b : ℝ, 0 < b → ∀ᶠ x in 𝓝[>] (0 : ℝ), c * x < b := fun c b hb => (ide.const_mul c).eventually (gt_mem_nhds (by simpa using hb))
  have lo : Tendsto (fun x : ℝ => x * |Real.log x|) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).abs
    rw [zero_mul, abs_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [abs_mul, abs_of_pos (show (0:ℝ) < x from hx)]
  have ev := ((((((li 1 gs hgs).and (li D 1 one_pos)).and (li (C1 * D) (1 / 2) (by norm_num))).and (li E (1 / 2) (by norm_num))).and
    (li (8 * A * D) (1 / 2) (by norm_num))).and ((lo.const_mul C).eventually (gt_mem_nhds (show C * 0 < 1 / 4 by norm_num)))).and
    (ide.eventually (gt_mem_nhds (Real.exp_pos (-1))))
  obtain ⟨xs, xs0, hxs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ev
  refine ⟨xs, xs0, fun x h0 h1 => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := hxs ⟨h0, h1⟩
  refine ⟨by linarith, a2.le, by linarith, a4.le, by linarith, a6.le, ?_⟩
  have := Real.log_lt_log h0 a7
  rw [Real.log_exp] at this
  rw [abs_of_neg (by linarith)]; linarith

section
variable {Nc L N : ℕ} [NeZero L] {q : st_Prm} {Cp CR A C1 C2 M gs c B σ m2 lam C : ℝ} {g : ℕ → ℝ} {V : ℕ → ℝ × ℝ × ℝ}

theorem crL_Dm_sc {j : ℕ} {G : ℝ} {v : ℝ × ℝ × ℝ} (hG : 0 < G) (hC : 1 ≤ Cp) (h : crL_Dm L j Cp G v) : ‖crE_sc L j v‖ ≤ (4 + Cp) * G := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := crE_Lp (L := L) (2 * j)
  refine crE_le (abs_le.2 ⟨?_, ?_⟩) (h3.trans (by nlinarith)) ?_
  · show _ ≤ v.1; nlinarith
  · show v.1 ≤ _; nlinarith
  · show |(L : ℝ) ^ (2 * j) * v.2.2| ≤ _
    rw [abs_mul, abs_of_pos this]
    calc _ ≤ (L : ℝ) ^ (2 * j) * (Cp * G / (L : ℝ) ^ (2 * j)) := by gcongr
      _ = Cp * G := by field_simp
      _ ≤ _ := by nlinarith

/-- The coefficients of the triangular map. -/
noncomputable def crL_c (Nc L : ℕ) [NeZero L] (σ : ℝ) : bbs_Coef where
  β j := (crit_coef Nc L (j + 2) j σ 0).β
  θ j := (crit_coef Nc L (j + 2) j σ 0).θ
  η j := (crit_coef Nc L (j + 2) j σ 0).η
  ξ j := (crit_coef Nc L (j + 2) j σ 0).ξ
  π j := (crit_coef Nc L (j + 2) j σ 0).π
  Λ := (L : ℝ) ^ 2
  γ := 1 / 3
theorem crL_phi (σ : ℝ) (j : ℕ) (U) : bbs_phi (crL_c Nc L σ) j U = flow_tri (crit_coef Nc L (j + 2) j σ 0) U := rfl

/-- `U_j`. -/
noncomputable def crL_U (Nc L : ℕ) [NeZero L] (σ : ℝ) (V : ℕ → ℝ × ℝ × ℝ) (j : ℕ) : ℝ × ℝ × ℝ := crL_T Nc L (j + 1) σ 0 j (V j)

theorem crL_tor0 (h0 : (L : ℝ)⁻¹ < σ) (h1 : σ ≤ 1) (N : ℕ) : crL_Tor L N σ 0 := ⟨h0, h1, le_rfl, by positivity⟩

theorem crL_U_eq (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (h0 : (L : ℝ)⁻¹ < σ) (h1 : σ ≤ 1) (j : ℕ) :
    crL_U Nc L σ V j = crL_T Nc L (j + 2) σ 0 j (V j) := by
  unfold crL_U crL_T
  cases j with
  | zero => rw [(crE_ab0 _ _ _ _ _).1, (crE_ab0 _ _ _ _ _).1, (crE_ab0 _ _ _ _ _).2, (crE_ab0 _ _ _ _ _).2]
  | succ j =>
    obtain ⟨-, a, b⟩ := crL_ceq X (crL_tor0 h0 h1 (j + 1 + 2)) (show j + 1 + 1 ≤ j + 1 + 2 by omega) j (by omega)
    rw [a, b]

theorem crL_U_adm (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (h0 : (L : ℝ)⁻¹ < σ) (h1 : σ ≤ 1) (j : ℕ) :
    |crE_a Nc L (j + 2) σ 0 j| ≤ A ∧ |crE_b Nc L (j + 2) σ 0 j| ≤ A := by
  have := X.adm (j + 2) j σ 0 (by omega) (crL_tor0 h0 h1 _)
  have a := this.ha; have b := this.hb
  rw [(crE_a_eq _ _ _ _ _ _).1] at a
  rw [(crE_b_eq _ _ _ _ _ _).1] at b
  exact ⟨a, b⟩

theorem crL_Inf.anti (h : crL_Inf Nc L Cp C lam σ g V) (j : ℕ) : g j ≤ g 0 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (h.ratio j).2.trans ih

theorem crL_cube {a b : ℝ} (ha : 0 < a) (h : a / 2 ≤ b) : a ^ 3 ≤ 8 * b ^ 3 ∧ a ^ 2 ≤ 4 * b ^ 2 := by
  have h1 : a ^ 3 ≤ (2 * b) ^ 3 := pow_le_pow_left₀ ha.le (by linarith) 3
  have h2 : a ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left₀ ha.le (by linarith) 2
  exact ⟨by linarith [show (2 * b) ^ 3 = 8 * b ^ 3 by ring], by linarith [show (2 * b) ^ 2 = 4 * b ^ 2 by ring]⟩

/-- One flow in the variables `U`. -/
theorem crL_seq (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (h0 : (L : ℝ)⁻¹ < σ) (h1 : σ ≤ 1) (hC : 0 ≤ C) (h : crL_Inf Nc L Cp C lam σ g V)
    (s : ∀ j, crL_Sm A C1 (8 * (L : ℝ) ^ 2 * M * CR) (4 + Cp) C gs (g j)) {M' : ℝ}
    (hM' : 8 * ((1 + 8 * A) * (8 * (L : ℝ) ^ 2 * M * CR) + C2 * (4 + Cp) ^ 3) ≤ M') :
    crL_Seq (crL_c Nc L σ) (2 * C + 8 * A * (4 + Cp) ^ 2) M' lam g (crL_U Nc L σ V) := by
  have A0 := X.A0
  have x := fun j => crL_Dm_sc (h.pos j) X.Cp1 (h.dm j)
  have dU : ∀ j, ‖crL_U Nc L σ V j - crE_sc L j (V j)‖ ≤ 8 * A * (4 + Cp) ^ 2 * g j ^ 2 := fun j => by
    obtain ⟨a, b⟩ := crL_U_adm X h0 h1 j
    rw [crL_U_eq X h0 h1, crL_T, crE_T_eq, add_sub_cancel_left]
    refine (crE_Q0 A0 a b _).trans ?_
    calc _ ≤ 8 * A * ((4 + Cp) * g j) ^ 2 := by gcongr; exact x j
      _ = _ := by ring
  have g1 : ∀ j, g j ≤ 1 := fun j => (s j).s1.trans X.g1
  have K0 : 0 ≤ 8 * A * (4 + Cp) ^ 2 := by positivity
  have co := fun j => crE_co (crL_U Nc L σ V j - crE_sc L j (V j))
  have tri : ∀ a b c : ℝ, |a| ≤ |a - b| + |b - c| + |c| := fun a b c => by
    have := abs_add_le (a - b) b; have := abs_add_le (b - c) c; simp only [sub_add_cancel] at *; linarith
  have g2 : ∀ j, 8 * A * (4 + Cp) ^ 2 * g j ^ 2 ≤ 8 * A * (4 + Cp) ^ 2 * g j := fun j => by
    have := (h.pos j).le
    gcongr; rw [sq]; exact mul_le_of_le_one_left this (g1 j)
  have z0 : crL_U Nc L σ V 0 = V 0 := by
    unfold crL_U crL_T
    rw [(crE_ab0 _ _ _ _ _).1, (crE_ab0 _ _ _ _ _).2, crE_T_eq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [crE_Q, crE_sc]
  refine ⟨?_, h.recur, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [z0]
    refine ⟨h.start.1.symm, h.start.1.trans h.start.2, (h.z 0).trans ?_⟩
    have l0 : 0 ≤ lam := by linarith [h.up, h.pos 0]
    calc _ ≤ C * (2 * lam) := by gcongr; exact h.up
      _ ≤ (2 * C + 8 * A * (4 + Cp) ^ 2) * lam := by nlinarith [mul_nonneg K0 l0]
  · have a := (co j).1.trans (dU j)
    simp only [Prod.fst_sub] at a
    change |(crL_U Nc L σ V j).1 - (V j).1| ≤ _ at a
    have w : g j ^ 2 ≤ bbs_w g j := le_mul_of_one_le_right (sq_nonneg _) (s j).s7
    have n := h.near j
    change _ ≤ C * bbs_w g j at n
    have w0 := (sq_nonneg (g j)).trans w
    calc |(crL_U Nc L σ V j).1 - g j| ≤ |(crL_U Nc L σ V j).1 - (V j).1| + |(V j).1 - g j| := abs_sub_le _ _ _
      _ ≤ 8 * A * (4 + Cp) ^ 2 * bbs_w g j + C * bbs_w g j := add_le_add (a.trans (by gcongr)) n
      _ ≤ _ := by nlinarith [mul_nonneg hC w0]
  · have a := (co j).2.1.trans (dU j)
    simp only [Prod.fst_sub, Prod.snd_sub] at a
    change |(crL_U Nc L σ V j).2.1 - (V j).2.1| ≤ _ at a
    have := abs_add_le ((crL_U Nc L σ V j).2.1 - (V j).2.1) (V j).2.1
    rw [sub_add_cancel] at this
    nlinarith [h.z j, g2 j, mul_nonneg hC (h.pos j).le]
  · have a := (co j).2.2.trans (dU j)
    simp only [Prod.snd_sub] at a
    change |(crL_U Nc L σ V j).2.2 - (L : ℝ) ^ (2 * j) * (V j).2.2| ≤ _ at a
    have := abs_add_le ((crL_U Nc L σ V j).2.2 - (L : ℝ) ^ (2 * j) * (V j).2.2) ((L : ℝ) ^ (2 * j) * (V j).2.2)
    rw [sub_add_cancel] at this
    have Lp := crE_Lp (L := L) (2 * j)
    have n : |(L : ℝ) ^ (2 * j) * (V j).2.2| ≤ C * g j := by
      rw [abs_mul, abs_of_pos Lp]
      calc _ ≤ (L : ℝ) ^ (2 * j) * (C * g j / (L : ℝ) ^ (2 * j)) := by gcongr; exact h.nu j
        _ = _ := by field_simp
    nlinarith [g2 j, mul_nonneg hC (h.pos j).le]
  · have t := crL_tor0 (L := L) h0 h1 (j + 2)
    have Kd := crL_climb X t (J := j) (by omega) (fun i _ => ⟨h.pos i, (s i).s1⟩) (fun i _ => h.ratio i) (fun i _ => h.dm i) j le_rfl
    have ad := crL_Ad X (h.pos j) (h.dm j) Kd (crit_w Nc L (j + 2) j σ 0) (crit_G Nc L (j + 2) j σ 0)
    have ad0 := crL_Ad X (h.pos j) (h.dm j) (crE_Kd_zero (N := j + 2) q (g j) CR) (crit_w Nc L (j + 2) j σ 0) (crit_G Nc L (j + 2) j σ 0)
    have := (crL_step X.hNc X.l1 X.own X.M0.le X.CR0.le A0 X.C10 X.C20 (by linarith [X.Cp1]) X.H1 X.H2 (X.sc t (by omega)) (X.adm _ _ _ _ (by omega) t)
      (h.pos j) (s j).s1 (h.ratio j).1 (h.ratio j).2 (g1 j) (s j).s2 (s j).s3 (s j).s4 (x j) (x j) ad ad0 ad ad0).1
    rw [← h.step (j + 2) j (by omega), ← crL_U_eq X h0 h1] at this
    rw [crL_phi]
    refine LE.le.trans (b := _) this ?_
    have cu := (crL_cube (h.pos j) (h.ratio j).1).1
    have CR0 := X.CR0; have M0 := X.M0; have C20 := X.C20; have Cp1 := X.Cp1
    have p := (h.pos (j + 1)).le
    simp only [bbs_u, flow_chi_top, one_mul]
    calc _ ≤ ((1 + 8 * A) * (8 * (L : ℝ) ^ 2 * M * CR) + C2 * (4 + Cp) ^ 3) * (8 * g (j + 1) ^ 3) := by gcongr
      _ = 8 * ((1 + 8 * A) * (8 * (L : ℝ) ^ 2 * M * CR) + C2 * (4 + Cp) ^ 3) * g (j + 1) ^ 3 := by ring
      _ ≤ _ := by gcongr
end
end Rg
