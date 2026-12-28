import FixedCoupling.RgCrE5
/-!
# Package C14, part 5: one step in the coordinates `x = (g, z, L^(2j) ν)`, for pairs in the whole domain of `crit_own`
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

section
variable {Nc L N j : ℕ} [NeZero L] {q : st_Prm} {A Cp CR M C1 C2 D g gp gs σ m2 : ℝ}

/-- `V₊` in coordinates. -/
noncomputable def crL_vp (Nc L N : ℕ) [NeZero L] (σ m2 : ℝ) (j : ℕ) (v : ℝ × ℝ × ℝ) (K : st_Act L N j) : ℝ × ℝ × ℝ :=
  ct_crd (ct_V (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V v) K)
/-- `K₊`. -/
noncomputable def crL_kp (Nc L N : ℕ) [NeZero L] (σ m2 : ℝ) (j : ℕ) (v : ℝ × ℝ × ℝ) (K : st_Act L N j) : st_Act L N (j + 1) :=
  ct_K (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V v) K
/-- The change of variables at scale `j`. -/
noncomputable def crL_T (Nc L N : ℕ) [NeZero L] (σ m2 : ℝ) (j : ℕ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  flow_T (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) (crE_sc L j v)

/-- `V₊` at `K = 0`. -/
theorem crL_vp0 (hNc : 2 * q.P + 15 ≤ 2 * Nc) (hsc : mom_Scale q.P L N j j σ 0 m2 (cov_Tj L σ (j + 1)) 1) (v : ℝ × ℝ × ℝ) :
    crE_sc L (j + 1) (crL_vp Nc L N σ m2 j v 0) = flow_pt (crit_coef Nc L N j σ m2) (crE_sc L j v) := by
  have h := crS_second q.P Nc L N j σ m2 hNc hsc (crE_sc L j v).1 (crE_sc L j v).2.1 (crE_sc L j v).2.2
  have e0 : ((crE_sc L j v).1, (crE_sc L j v).2.1, (crE_sc L j v).2.2 / (L : ℝ) ^ (2 * j)) = v := crE_us_sc j v
  simp only [e0] at h
  have e : ct_V (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V v) (0 : st_Act L N j) = _ := h
  unfold crL_vp
  rw [e, ct_crd_V]
  exact crE_sc_us (L := L) (j + 1) (flow_pt (crit_coef Nc L N j σ m2) (crE_sc L j v))

/-- Differences of the coordinates of `V₊`. -/
theorem crL_dl (hl : 1 ≤ q.l₀) (hown : crE_Own Nc L q Cp CR M gs) (hM : 0 ≤ M)
    (hsc : mom_Scale q.P L N j j σ 0 m2 (cov_Tj L σ (j + 1)) 1) (hg : 0 < g) (hgs : g ≤ gs) (h1 : g / 2 ≤ gp) (h2 : gp ≤ g)
    {v v' : ℝ × ℝ × ℝ} {K K' : st_Act L N j}
    (h : crit_Ad q g Cp (4 * CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) v K)
    (h' : crit_Ad q g Cp (4 * CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) v' K') :
    ‖(crE_sc L (j + 1) (crL_vp Nc L N σ m2 j v K) - crE_sc L (j + 1) (crL_vp Nc L N σ m2 j v 0)) -
      (crE_sc L (j + 1) (crL_vp Nc L N σ m2 j v' K') - crE_sc L (j + 1) (crL_vp Nc L N σ m2 j v' 0))‖ ≤
      2 * (L : ℝ) ^ 2 * M * ((st_nK q 1 g (K - K')).toReal + g ^ 2 * ((q.l₀ : ℝ) ^ 4 * ‖crE_sc L j v - crE_sc L j v'‖)) ∧
    st_nK q 1 gp (crL_kp Nc L N σ m2 j v K - crL_kp Nc L N σ m2 j v' K') ≤
      ENNReal.ofReal (1 / 16) * st_nK q 1 g (K - K') + ENNReal.ofReal (M * g ^ 2 * ((q.l₀ : ℝ) ^ 4 * ‖crE_sc L j v - crE_sc L j v'‖)) := by
  obtain ⟨a, b⟩ := (hown N j σ m2 hsc g gp hg hgs h1 h2).2.2 _ _ _ _ h h'
  have n := crE_nV_le (L := L) (N := N) hl j v v'
  constructor
  · have c := crE_crd_le (L := L) (N := N) hl j _ |>.trans (mul_le_mul_of_nonneg_left b (by positivity))
    rw [crE_crd_sub, crE_crd_sub, crE_crd_sub] at c
    refine LE.le.trans (b := _) c ?_
    rw [← mul_assoc]
    gcongr
  · refine a.trans ?_
    gcongr

/-- One point. -/
theorem crL_one (hNc : 2 * q.P + 15 ≤ 2 * Nc) (hl : 1 ≤ q.l₀) (hown : crE_Own Nc L q Cp CR M gs) (hM : 0 ≤ M) (hR : 0 ≤ CR)
    (hC1 : 0 ≤ C1)
    (H1 : ∀ c, flow_Adm A 1 c → ∀ x y : ℝ × ℝ × ℝ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖flow_pt c x - flow_pt c y‖ ≤ C1 * ‖x - y‖)
    (hsc : mom_Scale q.P L N j j σ 0 m2 (cov_Tj L σ (j + 1)) 1) (hc : flow_Adm A 1 (crit_coef Nc L N j σ m2))
    (hg : 0 < g) (hgs : g ≤ gs) (h1 : g / 2 ≤ gp) (h2 : gp ≤ g) (s0 : g ≤ 1) (s3 : D * g ≤ 1) (s4 : C1 * (D * g) ≤ 1 / 2)
    (s5 : 8 * (L : ℝ) ^ 2 * M * CR * g ≤ 1 / 2) {v : ℝ × ℝ × ℝ} {K : st_Act L N j} (hv : ‖crE_sc L j v‖ ≤ D * g)
    (h : crit_Ad q g Cp (4 * CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) v K)
    (h0 : crit_Ad q g Cp (4 * CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) v (0 : st_Act L N j)) :
    let X := crE_sc L (j + 1) (crL_vp Nc L N σ m2 j v K); let P := crE_sc L (j + 1) (crL_vp Nc L N σ m2 j v 0)
    P = flow_pt (crit_coef Nc L N j σ m2) (crE_sc L j v) ∧ ‖X - P‖ ≤ 8 * (L : ℝ) ^ 2 * M * CR * g ^ 3 ∧ ‖P‖ ≤ 1 / 2 ∧ ‖X‖ ≤ 1 ∧
      crL_T Nc L N σ m2 (j + 1) (crL_vp Nc L N σ m2 j v K) - flow_tri (crit_coef Nc L N j σ m2) (crL_T Nc L N σ m2 j v) =
        (flow_T (crE_a Nc L N σ m2 (j + 1)) (crE_b Nc L N σ m2 (j + 1)) X - flow_T (crE_a Nc L N σ m2 (j + 1)) (crE_b Nc L N σ m2 (j + 1)) P)
        + flow_R (crit_coef Nc L N j σ m2) (crE_sc L j v) := by
  intro X P
  have eP : P = flow_pt (crit_coef Nc L N j σ m2) (crE_sc L j v) := crL_vp0 hNc hsc v
  have dl := (crL_dl hl hown hM hsc hg hgs h1 h2 h h0).1
  simp only [sub_self, sub_zero, norm_zero, mul_zero, add_zero] at dl
  have nk : (st_nK q 1 g K).toReal ≤ 4 * CR * g ^ 3 := ENNReal.toReal_le_of_le_ofReal (by positivity) h.1.small
  have dX : ‖X - P‖ ≤ 8 * (L : ℝ) ^ 2 * M * CR * g ^ 3 := by
    refine LE.le.trans (b := _) dl ?_
    calc _ ≤ 2 * (L : ℝ) ^ 2 * M * (4 * CR * g ^ 3) := by gcongr
      _ = _ := by ring
  have g3 : g ^ 3 ≤ g := by
    have : g ^ 2 ≤ 1 := pow_le_one₀ hg.le s0
    nlinarith
  have dX' : 8 * (L : ℝ) ^ 2 * M * CR * g ^ 3 ≤ 8 * (L : ℝ) ^ 2 * M * CR * g := by gcongr
  have nP : ‖P‖ ≤ 1 / 2 := by
    have := H1 _ hc (crE_sc L j v) 0 (hv.trans s3) (by simp)
    rw [crE_pt0, sub_zero, sub_zero, ← eP] at this
    exact this.trans ((mul_le_mul_of_nonneg_left hv hC1).trans s4)
  have nX : ‖X‖ ≤ ‖P‖ + ‖X - P‖ := by
    have := norm_add_le P (X - P); rwa [add_sub_cancel] at this
  refine ⟨eP, dX, nP, by linarith, ?_⟩
  have r := flow_R_eq (crit_coef Nc L N j σ m2) (crE_sc L j v)
  rw [(crE_a_eq Nc L N σ m2 j).1, (crE_a_eq Nc L N σ m2 j).2, (crE_b_eq Nc L N σ m2 j).1, (crE_b_eq Nc L N σ m2 j).2, ← eP] at r
  rw [r]
  show flow_T _ _ X - _ = _
  unfold crL_T
  abel

/-- **The bounds of one step.** -/
theorem crL_step (hNc : 2 * q.P + 15 ≤ 2 * Nc) (hl : 1 ≤ q.l₀) (hown : crE_Own Nc L q Cp CR M gs) (hM : 0 ≤ M) (hR : 0 ≤ CR)
    (hA : 0 ≤ A) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hD : 0 ≤ D)
    (H1 : ∀ c, flow_Adm A 1 c → ∀ x y : ℝ × ℝ × ℝ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖flow_pt c x - flow_pt c y‖ ≤ C1 * ‖x - y‖)
    (H2 : ∀ c, flow_Adm A 1 c → ∀ r : ℝ, r ≤ 1 → ∀ x y : ℝ × ℝ × ℝ, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖flow_R c x‖ ≤ C2 * r ^ 3 ∧ ‖flow_R c x - flow_R c y‖ ≤ C2 * r ^ 2 * ‖x - y‖)
    (hsc : mom_Scale q.P L N j j σ 0 m2 (cov_Tj L σ (j + 1)) 1) (hc : flow_Adm A 1 (crit_coef Nc L N j σ m2))
    (hg : 0 < g) (hgs : g ≤ gs) (h1 : g / 2 ≤ gp) (h2 : gp ≤ g) (s0 : g ≤ 1) (s3 : D * g ≤ 1) (s4 : C1 * (D * g) ≤ 1 / 2)
    (s5 : 8 * (L : ℝ) ^ 2 * M * CR * g ≤ 1 / 2) {v v' : ℝ × ℝ × ℝ} {K K' : st_Act L N j} (hv : ‖crE_sc L j v‖ ≤ D * g) (hv' : ‖crE_sc L j v'‖ ≤ D * g)
    (h : crit_Ad q g Cp (4 * CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) v K)
    (h0 : crit_Ad q g Cp (4 * CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) v (0 : st_Act L N j))
    (h' : crit_Ad q g Cp (4 * CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) v' K')
    (h0' : crit_Ad q g Cp (4 * CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) v' (0 : st_Act L N j)) :
    ‖crL_T Nc L N σ m2 (j + 1) (crL_vp Nc L N σ m2 j v K) - flow_tri (crit_coef Nc L N j σ m2) (crL_T Nc L N σ m2 j v)‖ ≤
      ((1 + 8 * A) * (8 * (L : ℝ) ^ 2 * M * CR) + C2 * D ^ 3) * g ^ 3 ∧
    ‖(crL_T Nc L N σ m2 (j + 1) (crL_vp Nc L N σ m2 j v K) - flow_tri (crit_coef Nc L N j σ m2) (crL_T Nc L N σ m2 j v)) -
      (crL_T Nc L N σ m2 (j + 1) (crL_vp Nc L N σ m2 j v' K') - flow_tri (crit_coef Nc L N j σ m2) (crL_T Nc L N σ m2 j v'))‖ ≤
      (1 + 16 * A) * (2 * (L : ℝ) ^ 2 * M) * (st_nK q 1 g (K - K')).toReal +
      ((1 + 16 * A) * (2 * (L : ℝ) ^ 2 * M) * (q.l₀ : ℝ) ^ 4 + 8 * A * (8 * (L : ℝ) ^ 2 * M * CR) * C1 + C2 * D ^ 2) *
        (g ^ 2 * ‖crE_sc L j v - crE_sc L j v'‖) := by
  have ha' := hc.ha'; have hb' := hc.hb'
  rw [(crE_a_eq Nc L N σ m2 j).2] at ha'
  rw [(crE_b_eq Nc L N σ m2 j).2] at hb'
  obtain ⟨eP, dX, nP, nX, eR⟩ := crL_one hNc hl hown hM hR hC1 H1 hsc hc hg hgs h1 h2 s0 s3 s4 s5 hv h h0
  obtain ⟨eP', dX', nP', nX', eR'⟩ := crL_one hNc hl hown hM hR hC1 H1 hsc hc hg hgs h1 h2 s0 s3 s4 s5 hv' h' h0'
  have b1 := (crL_dl hl hown hM hsc hg hgs h1 h2 h h').1
  have ff := H1 _ hc _ _ (hv.trans s3) (hv'.trans s3)
  rw [← eP, ← eP'] at ff
  obtain ⟨R1, R2⟩ := H2 _ hc _ s3 _ _ hv hv'
  rw [eR, eR']
  clear eR eR' eP eP'
  generalize crE_sc L (j + 1) (crL_vp Nc L N σ m2 j v K) = X at *
  generalize crE_sc L (j + 1) (crL_vp Nc L N σ m2 j v 0) = P at *
  generalize crE_sc L (j + 1) (crL_vp Nc L N σ m2 j v' K') = X' at *
  generalize crE_sc L (j + 1) (crL_vp Nc L N σ m2 j v' 0) = P' at *
  have n0 : 0 ≤ (st_nK q 1 g (K - K')).toReal := ENNReal.toReal_nonneg
  generalize (st_nK q 1 g (K - K')).toReal = n at *
  have u0 := norm_nonneg (crE_sc L j v - crE_sc L j v')
  generalize ‖crE_sc L j v - crE_sc L j v'‖ = u at *
  have E0 : 0 ≤ 8 * (L : ℝ) ^ 2 * M * CR := by positivity
  generalize 8 * (L : ℝ) ^ 2 * M * CR = E at *
  have m0 : 0 ≤ 2 * (L : ℝ) ^ 2 * M := by positivity
  generalize 2 * (L : ℝ) ^ 2 * M = m at *
  constructor
  · refine (norm_add_le _ _).trans ?_
    have := crE_TL hA ha' hb' nX (nP.trans (by norm_num))
    calc _ ≤ (1 + 8 * A) * (E * g ^ 3) + C2 * (D * g) ^ 3 := add_le_add (this.trans (by gcongr)) R1
      _ = _ := by ring
  · rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    have g3 : E * g ^ 3 ≤ E * g ^ 2 := by
      have : g ^ 3 ≤ g ^ 2 := pow_le_pow_of_le_one hg.le s0 (by norm_num)
      gcongr
    have g31 : E * g ^ 2 ≤ 1 := by nlinarith
    have key := crE_rho_alg hA ha' hb' nX (nP.trans (by norm_num)) b1 ff (dX'.trans (g3.trans g31))
    have t := dX'.trans g3
    have a2 : ‖X' - P'‖ * (C1 * u) ≤ E * g ^ 2 * (C1 * u) := by gcongr
    have a4 : 8 * A * (‖X' - P'‖ * (C1 * u)) ≤ 8 * A * (E * g ^ 2 * (C1 * u)) := by gcongr
    calc _ ≤ ((1 + 16 * A) * (m * (n + g ^ 2 * ((q.l₀ : ℝ) ^ 4 * u))) + 8 * A * (E * g ^ 2 * (C1 * u))) + C2 * (D * g) ^ 2 * u :=
          add_le_add (key.trans (by linarith)) R2
      _ = _ := by ring
end
end Rg
