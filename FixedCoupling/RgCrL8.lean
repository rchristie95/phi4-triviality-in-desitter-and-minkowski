import FixedCoupling.RgCrL7
/-!
# Package C14, part 8: a flow on the infinite lattice is determined by `lam`, `σ`
-/
open Finset MeasureTheory Filter
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

section
variable {Nc L : ℕ} [NeZero L] {q : st_Prm} {Cp CR A C1 C2 M gs c B σ lam C : ℝ} {g g' : ℕ → ℝ} {V V' : ℕ → ℝ × ℝ × ℝ}

/-- The bound for `K_j - K'_j`, on all tori at once. -/
noncomputable def crL_k (L : ℕ) (E : ℝ) (G : ℕ → ℝ) (V V' : ℕ → ℝ × ℝ × ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => 1 / 16 * crL_k L E G V V' j + E * (G j ^ 2 * ‖crE_sc L j (V j) - crE_sc L j (V' j)‖)

theorem crL_k_nn {E : ℝ} (hE : 0 ≤ E) (G : ℕ → ℝ) (V V') : ∀ j, 0 ≤ crL_k L E G V V' j
  | 0 => le_rfl
  | j + 1 => by
    have := crL_k_nn hE G V V' j
    unfold crL_k; positivity

/-- The reference coupling for two flows. -/
structure crL_Two (L : ℕ) (Cp : ℝ) (g g' G : ℕ → ℝ) (V V' : ℕ → ℝ × ℝ × ℝ) : Prop where
  pos : ∀ j, 0 < G j
  ratio : ∀ j, G j / 2 ≤ G (j + 1) ∧ G (j + 1) ≤ G j
  up : ∀ j, G j ≤ 3 / 2 * g j
  dm : ∀ j, crL_Dm L j Cp (G j) (V j)
  dm' : ∀ j, crL_Dm L j Cp (G j) (V' j)

theorem crL_Dm_up {j : ℕ} {a G v1 : ℝ} {v : ℝ × ℝ × ℝ} (h : crL_Dm L j Cp a v) (hC : 0 ≤ Cp) (haG : a ≤ G) (h1 : G / 4 ≤ v.1) : crL_Dm L j Cp G v := by
  have := crE_Lp (L := L) (2 * j)
  exact ⟨h1, h.2.1.trans (by linarith), h.2.2.1.trans (by gcongr), h.2.2.2.trans (by gcongr)⟩

theorem crL_two (hC : 0 ≤ Cp) (h : crL_Inf Nc L Cp C lam σ g V) (h' : crL_Inf Nc L Cp C lam σ g' V')
    (s : ∀ j, C * (g j * |Real.log (g j)|) ≤ 1 / 4) (s' : ∀ j, C * (g' j * |Real.log (g' j)|) ≤ 1 / 4) (n : ∀ j, |g' j - g j| ≤ 1 / 2 * g j) :
    crL_Two L Cp g g' (fun j => max (g j) (g' j)) V V' := by
  have near : ∀ {g V}, crL_Inf Nc L Cp C lam σ g V → (∀ j, C * (g j * |Real.log (g j)|) ≤ 1 / 4) → ∀ j, 3 / 4 * g j ≤ (V j).1 := fun h s j => by
    have a := abs_le.1 (h.near j)
    have p := (h.pos j).le
    have := mul_le_mul_of_nonneg_right (s j) p
    nlinarith
  refine ⟨fun j => lt_max_of_lt_left (h.pos j), fun j => ⟨?_, max_le_max (h.ratio j).2 (h'.ratio j).2⟩, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · show max (g j) (g' j) / 2 ≤ max (g (j + 1)) (g' (j + 1))
    rcases max_cases (g j) (g' j) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact (h.ratio j).1.trans (le_max_left _ _)
    · exact (h'.ratio j).1.trans (le_max_right _ _)
  · have := abs_le.1 (n j)
    exact max_le (by linarith [h.pos j]) (by linarith)
  · have := abs_le.1 (n j)
    have t := near h s j
    have : max (g j) (g' j) ≤ 3 / 2 * g j := max_le (by linarith [h.pos j]) (by linarith)
    exact crL_Dm_up (v1 := 0) (h.dm j) hC (le_max_left _ _) (by linarith [h.pos j])
  · have := abs_le.1 (n j)
    have t := near h' s' j
    have : max (g j) (g' j) ≤ 2 * g' j := max_le (by linarith [h.pos j]) (by linarith [h'.pos j])
    exact crL_Dm_up (v1 := 0) (h'.dm j) hC (le_max_right _ _) (by linarith [h'.pos j])

/-- `K_j - K'_j` on every torus. -/
theorem crL_kd (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (h0 : (L : ℝ)⁻¹ < σ) (h1 : σ ≤ 1) {G : ℕ → ℝ} (w : crL_Two L Cp g g' G V V') (hG : ∀ j, G j ≤ gs)
    {N : ℕ} : ∀ j, j < N → st_nK q 1 (G j) (crL_K Nc L N σ 0 V j - crL_K Nc L N σ 0 V' j) ≤ ENNReal.ofReal (crL_k L (M * (q.l₀ : ℝ) ^ 4) G V V' j) := by
  intro j
  have M0 := X.M0.le
  induction j with
  | zero => intro _; rw [crL_K, crL_K, sub_self, stH_nK_zero]; exact zero_le
  | succ j ih =>
    intro hj
    have t := crL_tor0 (L := L) h0 h1 N
    have Kd := crL_climb X t (J := j) (by omega) (fun i _ => ⟨w.pos i, hG i⟩) (fun i _ => w.ratio i) (fun i _ => w.dm i) j le_rfl
    have Kd' := crL_climb X t (J := j) (by omega) (fun i _ => ⟨w.pos i, hG i⟩) (fun i _ => w.ratio i) (fun i _ => w.dm' i) j le_rfl
    have ad := crL_Ad X (w.pos j) (w.dm j) Kd (crit_w Nc L N j σ 0) (crit_G Nc L N j σ 0)
    have ad' := crL_Ad X (w.pos j) (w.dm' j) Kd' (crit_w Nc L N j σ 0) (crit_G Nc L N j σ 0)
    have b := (crL_dl X.l1 X.own M0 (X.sc t hj) (w.pos j) (hG j) (w.ratio j).1 (w.ratio j).2 ad ad').2
    have kn := crL_k_nn (L := L) (E := M * (q.l₀ : ℝ) ^ 4) (by positivity) G V V' j
    refine LE.le.trans (b := _) b ((add_le_add (mul_le_mul_right (ih (by omega)) _) le_rfl).trans ?_)
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [crL_k]; ring

/-- Two flows in the variables `U`. -/
theorem crL_kd2 (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (h0 : (L : ℝ)⁻¹ < σ) (h1 : σ ≤ 1) (h : crL_Inf Nc L Cp C lam σ g V) (h' : crL_Inf Nc L Cp C lam σ g' V')
    {G : ℕ → ℝ} (w : crL_Two L Cp g g' G V V') (s : ∀ j, crL_Sm A C1 (8 * (L : ℝ) ^ 2 * M * CR) (4 + Cp) C gs (G j)) {E m1 m2 R M' : ℝ}
    (hE : E = M * (q.l₀ : ℝ) ^ 4) (hR : 108 * E * (4 + Cp) ≤ R)
    (e1 : m1 = (1 + 16 * A) * (2 * (L : ℝ) ^ 2 * M))
    (e2 : m2 = (1 + 16 * A) * (2 * (L : ℝ) ^ 2 * M) * (q.l₀ : ℝ) ^ 4 + 8 * A * (8 * (L : ℝ) ^ 2 * M * CR) * C1 + C2 * (4 + Cp) ^ 2)
    (hM' : 18 * E + m1 + 18 * m2 ≤ M') :
    crL_Kd (crL_c Nc L σ) (1 / 16) R M' g (crL_U Nc L σ V) (crL_U Nc L σ V') (crL_k L E G V V') := by
  have A0 := X.A0; have M0 := X.M0; have CR0 := X.CR0; have C10 := X.C10; have C20 := X.C20; have Cp1 := X.Cp1
  have E0 : 0 ≤ E := by rw [hE]; positivity
  have m10 : 0 ≤ m1 := by rw [e1]; positivity
  have m20 : 0 ≤ m2 := by rw [e2]; positivity
  have kn := crL_k_nn (L := L) E0 G V V'
  have x := fun j => crL_Dm_sc (w.pos j) Cp1 (w.dm j)
  have x' := fun j => crL_Dm_sc (w.pos j) Cp1 (w.dm' j)
  have G2 : ∀ j, G j ^ 2 ≤ 9 * g (j + 1) ^ 2 := fun j => by
    have a := pow_le_pow_left₀ (w.pos j).le (w.up j) 2
    have b := (crL_cube (h.pos j) (h.ratio j).1).2
    calc _ ≤ _ := a
      _ = 9 / 4 * g j ^ 2 := by ring
      _ ≤ _ := by linarith
  have dx : ∀ j, ‖crE_sc L j (V j) - crE_sc L j (V' j)‖ ≤ 2 * ‖crL_U Nc L σ V j - crL_U Nc L σ V' j‖ := fun j => by
    obtain ⟨a, b⟩ := crL_U_adm X h0 h1 j
    rw [crL_U_eq X h0 h1, crL_U_eq X h0 h1, crL_T, crL_T, crE_T_eq, crE_T_eq]
    have q1 := crE_Q1 A0 a b (x j) (x' j)
    generalize crE_sc L j (V j) = y at *
    generalize crE_sc L j (V' j) = y' at *
    generalize crE_Q (crE_a Nc L (j + 2) σ 0 j) (crE_b Nc L (j + 2) σ 0 j) y = z at *
    generalize crE_Q (crE_a Nc L (j + 2) σ 0 j) (crE_b Nc L (j + 2) σ 0 j) y' = z' at *
    have t := norm_sub_le (y + z - (y' + z')) (z - z')
    rw [show y + z - (y' + z') - (z - z') = y - y' by abel] at t
    have := mul_le_mul_of_nonneg_right (s j).s5 (norm_nonneg (y - y'))
    linarith
  have w2 : ∀ j, G j ^ 2 * ‖crE_sc L j (V j) - crE_sc L j (V' j)‖ ≤ 18 * (g (j + 1) ^ 2 * ‖crL_U Nc L σ V j - crL_U Nc L σ V' j‖) := fun j => by
    calc _ ≤ 9 * g (j + 1) ^ 2 * (2 * ‖crL_U Nc L σ V j - crL_U Nc L σ V' j‖) := mul_le_mul (G2 j) (dx j) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨rfl, kn, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · simp only [bbs_u, flow_chi_top, one_mul]
    have R0 : 0 ≤ R := by have : 0 ≤ 108 * E * (4 + Cp) := by positivity
                          linarith
    induction j with
    | zero => have := (h.pos 0).le; rw [crL_k]; positivity
    | succ j ih =>
      have cu := (crL_cube (h.pos j) (h.ratio j).1).1
      have gp := (h.pos j).le
      have dn : ‖crE_sc L j (V j) - crE_sc L j (V' j)‖ ≤ 3 * (4 + Cp) * g j := by
        refine (norm_sub_le _ _).trans ((add_le_add (x j) (x' j)).trans ?_)
        have : (4 + Cp) * G j ≤ (4 + Cp) * (3 / 2 * g j) := by gcongr; exact w.up j
        linarith
      have a := pow_le_pow_left₀ (w.pos j).le (w.up j) 2
      rw [crL_k]
      calc _ ≤ 1 / 16 * (R * g j ^ 3) + E * ((3 / 2 * g j) ^ 2 * (3 * (4 + Cp) * g j)) := by gcongr
        _ = (R / 16 + 27 / 4 * E * (4 + Cp)) * g j ^ 3 := by ring
        _ ≤ (R / 8) * g j ^ 3 := by gcongr; linarith
        _ ≤ (R / 8) * (8 * g (j + 1) ^ 3) := by gcongr
        _ = _ := by ring
  · simp only [flow_chi_top, one_mul]
    rw [crL_k]
    have p : 0 ≤ g (j + 1) ^ 2 * ‖crL_U Nc L σ V j - crL_U Nc L σ V' j‖ := by positivity
    calc _ ≤ 1 / 16 * crL_k L E G V V' j + E * (18 * (g (j + 1) ^ 2 * ‖crL_U Nc L σ V j - crL_U Nc L σ V' j‖)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left (w2 j) E0)
      _ = 1 / 16 * crL_k L E G V V' j + 18 * E * (g (j + 1) ^ 2 * ‖crL_U Nc L σ V j - crL_U Nc L σ V' j‖) := by ring
      _ ≤ 1 / 16 * crL_k L E G V V' j + M' * (g (j + 1) ^ 2 * ‖crL_U Nc L σ V j - crL_U Nc L σ V' j‖) := by gcongr; linarith
      _ = _ := by ring
  · simp only [flow_chi_top, one_mul]
    have t := crL_tor0 (L := L) h0 h1 (j + 2)
    have hG := fun i => (s i).s1
    have Kd := crL_climb X t (J := j) (by omega) (fun i _ => ⟨w.pos i, hG i⟩) (fun i _ => w.ratio i) (fun i _ => w.dm i) j le_rfl
    have Kd' := crL_climb X t (J := j) (by omega) (fun i _ => ⟨w.pos i, hG i⟩) (fun i _ => w.ratio i) (fun i _ => w.dm' i) j le_rfl
    have z := crE_Kd_zero (L := L) (N := j + 2) (j := j) q (G j) CR
    have := (crL_step X.hNc X.l1 X.own M0.le CR0.le A0 C10 C20 (by linarith) X.H1 X.H2 (X.sc t (by omega)) (X.adm _ _ _ _ (by omega) t)
      (w.pos j) (hG j) (w.ratio j).1 (w.ratio j).2 ((hG j).trans X.g1) (s j).s2 (s j).s3 (s j).s4 (x j) (x' j)
      (crL_Ad X (w.pos j) (w.dm j) Kd (crit_w Nc L (j + 2) j σ 0) (crit_G Nc L (j + 2) j σ 0))
      (crL_Ad X (w.pos j) (w.dm j) z (crit_w Nc L (j + 2) j σ 0) (crit_G Nc L (j + 2) j σ 0))
      (crL_Ad X (w.pos j) (w.dm' j) Kd' (crit_w Nc L (j + 2) j σ 0) (crit_G Nc L (j + 2) j σ 0))
      (crL_Ad X (w.pos j) (w.dm' j) z (crit_w Nc L (j + 2) j σ 0) (crit_G Nc L (j + 2) j σ 0))).2
    rw [← h.step (j + 2) j (by omega), ← h'.step (j + 2) j (by omega), ← crL_U_eq X h0 h1, ← crL_U_eq X h0 h1, ← e2, ← e1] at this
    rw [crL_phi, crL_phi]
    refine LE.le.trans (b := _) this ?_
    have kk := ENNReal.toReal_le_of_le_ofReal (hE ▸ kn j) (crL_kd X h0 h1 w hG (N := j + 2) j (by omega))
    rw [← hE] at kk
    have p : 0 ≤ g (j + 1) ^ 2 * ‖crL_U Nc L σ V j - crL_U Nc L σ V' j‖ := by positivity
    have k0 := kn j
    calc _ ≤ m1 * crL_k L E G V V' j + m2 * (18 * (g (j + 1) ^ 2 * ‖crL_U Nc L σ V j - crL_U Nc L σ V' j‖)) := add_le_add (mul_le_mul_of_nonneg_left kk m10) (mul_le_mul_of_nonneg_left (w2 j) m20)
      _ = m1 * crL_k L E G V V' j + 18 * m2 * (g (j + 1) ^ 2 * ‖crL_U Nc L σ V j - crL_U Nc L σ V' j‖) := by ring
      _ ≤ M' * crL_k L E G V V' j + M' * (g (j + 1) ^ 2 * ‖crL_U Nc L σ V j - crL_U Nc L σ V' j‖) := by gcongr <;> linarith
      _ = _ := by ring

/-- **Uniqueness of the critical flow of infinite length.** -/
theorem crL_unique (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (hC : 0 ≤ C) : ∃ ls : ℝ, 0 < ls ∧ ∀ lam : ℝ, 0 < lam → lam ≤ ls →
    ∀ σ : ℝ, (L : ℝ)⁻¹ < σ → σ ≤ 1 → ∀ g V g' V', crL_Inf Nc L Cp C lam σ g V → crL_Inf Nc L Cp C lam σ g' V' → V 0 = V' 0 := by
  have A0 := X.A0; have M0 := X.M0; have CR0 := X.CR0; have C10 := X.C10; have C20 := X.C20; have Cp1 := X.Cp1
  have L1 : (81 : ℝ) ≤ L := by exact_mod_cast X.hL
  obtain ⟨xs, xs0, hx⟩ := crL_Sm_ex A C1 (8 * (L : ℝ) ^ 2 * M * CR) (4 + Cp) C X.g0
  set E := M * (q.l₀ : ℝ) ^ 4 with hE
  set m1 := (1 + 16 * A) * (2 * (L : ℝ) ^ 2 * M) with e1
  set m2 := (1 + 16 * A) * (2 * (L : ℝ) ^ 2 * M) * (q.l₀ : ℝ) ^ 4 + 8 * A * (8 * (L : ℝ) ^ 2 * M * CR) * C1 + C2 * (4 + Cp) ^ 2 with e2
  set a1 := 8 * ((1 + 8 * A) * (8 * (L : ℝ) ^ 2 * M * CR) + C2 * (4 + Cp) ^ 3) with ea
  have E0 : 0 ≤ E := by positivity
  have m10 : 0 ≤ m1 := by positivity
  have m20 : 0 ≤ m2 := by positivity
  have a10 : 0 ≤ a1 := by positivity
  obtain ⟨ls, ls0, hu⟩ := crL_uniq (Λ := (L : ℝ) ^ 2) (γ := 1 / 3) (B := B) (cc := c) (T := A) (κ := 1 / 16) (R := 108 * E * (4 + Cp))
    (M := a1 + (18 * E + m1 + 18 * m2)) (C := 2 * C + 8 * A * (4 + Cp) ^ 2) (e := 1 / 2) 0 (by nlinarith) (by norm_num) X.B0 X.c0 A0 (by norm_num) (by norm_num)
    (by positivity) (by positivity) (by positivity) (by norm_num)
  refine ⟨min ls (xs / 3), lt_min ls0 (by positivity), fun lam l0 l1 σ h0 h1 g V g' V' h h' => ?_⟩
  have l2 := l1.trans (min_le_right _ _)
  have co := fun j => X.adm (j + 2) j σ 0 (by omega) (crL_tor0 h0 h1 _)
  have be := fun j => X.β (j + 2) j σ 0 (by omega) (crL_tor0 h0 h1 _)
  have s : ∀ {g V}, crL_Inf Nc L Cp C lam σ g V → ∀ j, crL_Sm A C1 (8 * (L : ℝ) ^ 2 * M * CR) (4 + Cp) C gs (g j) := fun h j =>
    hx _ (h.pos j) (by linarith [h.anti j, h.up])
  have res := hu lam l0 (l1.trans (min_le_left _ _)) (crL_c Nc L σ) rfl rfl
    ⟨X.B0, X.c0, fun j => X.c0.le.trans (be j).1, fun j => by rw [flow_chi_top, mul_one]; exact (be j).2, ⟨∅, by simp, fun j _ _ => (be j).1⟩⟩
    (fun j => by have := (co j).hθ; rwa [mul_one] at this) (fun j => by have := (co j).hη; rwa [mul_one] at this)
    (fun j => by have := (co j).hξ; rwa [mul_one] at this) (fun j => by have := (co j).hπ; rwa [mul_one] at this) g g' _ _
    (crL_seq X h0 h1 hC h (s h) (by linarith)) (crL_seq X h0 h1 hC h' (s h') (by linarith)) (fun n => by
      have w := crL_two (by linarith) h h' (fun j => (s h j).s6) (fun j => (s h' j).s6) (fun j => (n j).2)
      refine ⟨_, crL_kd2 X h0 h1 h h' w (fun j => hx _ (w.pos j) ?_) hE le_rfl e1 e2 (by linarith)⟩
      linarith [w.up j, h.anti j, h.up])
  have z0 : ∀ V : ℕ → ℝ × ℝ × ℝ, crL_U Nc L σ V 0 = V 0 := fun V => by
    unfold crL_U crL_T
    rw [(crE_ab0 _ _ _ _ _).1, (crE_ab0 _ _ _ _ _).2, crE_T_eq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [crE_Q, crE_sc]
  rwa [z0, z0] at res
end
end Rg
