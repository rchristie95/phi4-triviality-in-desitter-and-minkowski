import FixedCoupling.RgCrE4
/-!
# Package C6, part 5: the bounds of one step (`crE_step`)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

theorem crE_num {A C1 C2 Cp D l M g n u v p x y : ℝ} (hA : 0 ≤ A) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hD : 0 ≤ D) (hl : 0 ≤ l) (hM : 0 ≤ M) (hv0 : 0 ≤ v)
    (hx : x ≤ (1 + 16 * A) * (M * (n + g ^ 2 * (l * v))) + 8 * A * (p * (C1 * v))) (hy : y ≤ C2 * (2 * (Cp * g)) ^ 2 * v) (hv : v ≤ 2 * u)
    (hp : p ≤ D * g ^ 2) :
    x + y ≤ (1 + 16 * A) * M * n + ((1 + 16 * A) * M * (2 * l) + 16 * A * D * C1 + 8 * C2 * Cp ^ 2) * (g ^ 2 * u) := by
  have a1 : M * (n + g ^ 2 * (l * v)) ≤ M * (n + g ^ 2 * (l * (2 * u))) := by gcongr
  have a2 : p * (C1 * v) ≤ D * g ^ 2 * (C1 * (2 * u)) := by gcongr
  have a3 : (1 + 16 * A) * (M * (n + g ^ 2 * (l * v))) ≤ (1 + 16 * A) * (M * (n + g ^ 2 * (l * (2 * u)))) := by gcongr
  have a4 : 8 * A * (p * (C1 * v)) ≤ 8 * A * (D * g ^ 2 * (C1 * (2 * u))) := by gcongr
  have a5 : C2 * (2 * (Cp * g)) ^ 2 * v ≤ C2 * (2 * (Cp * g)) ^ 2 * (2 * u) := by gcongr
  calc x + y ≤ ((1 + 16 * A) * (M * (n + g ^ 2 * (l * (2 * u)))) + 8 * A * (D * g ^ 2 * (C1 * (2 * u)))) + C2 * (2 * (Cp * g)) ^ 2 * (2 * u) := by linarith
    _ = _ := by ring

/-- The algebra of `ρ`: `X`, `P` are the new coordinates with `K` and with `0`; `R` is the error at `K = 0`. -/
theorem crE_rho_alg {A a b d f : ℝ} (hA : 0 ≤ A) (ha : |a| ≤ A) (hb : |b| ≤ A) {X P X' P' : ℝ × ℝ × ℝ} (hX : ‖X‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    (h1 : ‖(X - P) - (X' - P')‖ ≤ d) (h2 : ‖P - P'‖ ≤ f) (h3 : ‖X' - P'‖ ≤ 1) :
    ‖(flow_T a b X - flow_T a b P) - (flow_T a b X' - flow_T a b P')‖ ≤ (1 + 16 * A) * d + 8 * A * (‖X' - P'‖ * f) := by
  have d0 := (norm_nonneg _).trans h1
  have f0 := (norm_nonneg _).trans h2
  have h4 : ‖X - X'‖ ≤ d + f := by
    have : X - X' = ((X - P) - (X' - P')) + (P - P') := by abel
    rw [this]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have q := crE_Q2 hA ha hb hX hP h4 (h2.trans (by linarith))
  have e : (flow_T a b X - flow_T a b P) - (flow_T a b X' - flow_T a b P') =
      ((X - P) - (X' - P')) + ((crE_Q a b X - crE_Q a b P) - (crE_Q a b X' - crE_Q a b P')) := by simp only [crE_T_eq]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have n0 := norm_nonneg (X' - P')
  have : 8 * A * (1 * ‖(X - P) - (X' - P')‖ + ‖X' - P'‖ * (d + f)) ≤ 8 * A * (d + (d + ‖X' - P'‖ * f)) := by
    gcongr
    · linarith
    · nlinarith
  linarith

section
variable {Nc L N j : ℕ} [NeZero L] {q : st_Prm} {A Cp CR M C1 C2 g gp σ m2 : ℝ}

/-- `V₊` at `K = 0`: the exact second-order map. -/
theorem crE_vp0 (hNc : 2 * q.P + 15 ≤ 2 * Nc) (hsc : mom_Scale q.P L N j j σ 0 m2 (cov_Tj L σ (j + 1)) 1) (U : ℝ × ℝ × ℝ) :
    crE_sc L (j + 1) (crE_vp Nc L N σ m2 j 0 U) = flow_pt (crit_coef Nc L N j σ m2) (flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) U) := by
  have h := crS_second q.P Nc L N j σ m2 hNc hsc (flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) U).1
    (flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) U).2.1 (flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) U).2.2
  have e : ct_V (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V (crE_in Nc L N σ m2 j U)) (0 : st_Act L N j) = _ := h
  unfold crE_vp
  rw [e, ct_crd_V]
  exact crE_sc_us (L := L) (j + 1) (flow_pt (crit_coef Nc L N j σ m2) (flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) U))

/-- The coordinates of `V₊`: distance from the second-order map, and its variation. -/
theorem crE_dl (hl : 1 ≤ q.l₀) {gs : ℝ} (hown : crE_Own Nc L q Cp CR M gs) (hM : 0 ≤ M)
    (hsc : mom_Scale q.P L N j j σ 0 m2 (cov_Tj L σ (j + 1)) 1) (hg : 0 < g) (hgs : g ≤ gs) (h1 : g / 2 ≤ gp) (h2 : gp ≤ g)
    {U U' : ℝ × ℝ × ℝ} {K K' : st_Act L N j}
    (h : crit_Ad q g Cp (4 * CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crE_in Nc L N σ m2 j U) K)
    (h' : crit_Ad q g Cp (4 * CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crE_in Nc L N σ m2 j U') K') :
    let V := flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) U; let V' := flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) U'
    let X := crE_sc L (j + 1) (crE_vp Nc L N σ m2 j K U); let P := crE_sc L (j + 1) (crE_vp Nc L N σ m2 j 0 U)
    let X' := crE_sc L (j + 1) (crE_vp Nc L N σ m2 j K' U'); let P' := crE_sc L (j + 1) (crE_vp Nc L N σ m2 j 0 U')
    ‖(X - P) - (X' - P')‖ ≤ 2 * (L : ℝ) ^ 2 * M * ((st_nK q 1 g (K - K')).toReal + g ^ 2 * ((q.l₀ : ℝ) ^ 4 * ‖V - V'‖)) ∧
    st_nK q 1 gp (crE_kp Nc L N σ m2 j K U - crE_kp Nc L N σ m2 j K' U') ≤
      ENNReal.ofReal (1 / 16) * st_nK q 1 g (K - K') + ENNReal.ofReal (M * g ^ 2 * ((q.l₀ : ℝ) ^ 4 * ‖V - V'‖)) := by
  intro V V' X P X' P'
  obtain ⟨a, b⟩ := (hown N j σ m2 hsc g gp hg hgs h1 h2).2.2 _ _ _ _ h h'
  have n := crE_nV_le (L := L) (N := N) hl j (crE_in Nc L N σ m2 j U) (crE_in Nc L N σ m2 j U')
  have e1 : crE_sc L j (crE_in Nc L N σ m2 j U) = V := crE_sc_us j _
  have e2 : crE_sc L j (crE_in Nc L N σ m2 j U') = V' := crE_sc_us j _
  rw [e1, e2] at n
  constructor
  · have c := crE_crd_le (L := L) (N := N) hl j _ |>.trans (mul_le_mul_of_nonneg_left b (by positivity))
    rw [crE_crd_sub, crE_crd_sub, crE_crd_sub] at c
    refine LE.le.trans (b := _) c ?_
    rw [← mul_assoc]
    gcongr
  · refine a.trans ?_
    gcongr

set_option maxHeartbeats 1000000 in
/-- The bounds of one step. `C1`: Lipschitz constant of the second-order map; `C2`: that of the error `R`. -/
theorem crE_step (hNc : 2 * q.P + 15 ≤ 2 * Nc) (hl : 1 ≤ q.l₀) {gs : ℝ} (hown : crE_Own Nc L q Cp CR M gs) (hM : 0 ≤ M) (hR : 0 ≤ CR)
    (hA : 0 ≤ A) (hC : 2 ≤ Cp) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (H1 : ∀ c, flow_Adm A 1 c → ∀ x y : ℝ × ℝ × ℝ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖flow_pt c x - flow_pt c y‖ ≤ C1 * ‖x - y‖)
    (H2 : ∀ c, flow_Adm A 1 c → ∀ r : ℝ, r ≤ 1 → ∀ x y : ℝ × ℝ × ℝ, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖flow_R c x‖ ≤ C2 * r ^ 3 ∧ ‖flow_R c x - flow_R c y‖ ≤ C2 * r ^ 2 * ‖x - y‖)
    (hsc : mom_Scale q.P L N j j σ 0 m2 (cov_Tj L σ (j + 1)) 1) (hc : flow_Adm A 1 (crit_coef Nc L N j σ m2))
    (hg : 0 < g) (hgs : g ≤ gs) (h1 : g / 2 ≤ gp) (h2 : gp ≤ g) (s0 : g ≤ 1)
    (s1 : Cp * g ≤ flow_rad A / 2) (s2 : 32 * A * Cp ^ 2 * g ≤ 1 / 4) (s3 : 2 * (Cp * g) ≤ 1) (s4 : C1 * (2 * (Cp * g)) ≤ 1 / 2)
    (s5 : 8 * (L : ℝ) ^ 2 * M * CR * g ≤ 1 / 2) :
    ∀ (K K' : st_Act L N j) (U U' : ℝ × ℝ × ℝ), crE_Kd q g CR K → crE_Ud Cp g U → crE_Kd q g CR K' → crE_Ud Cp g U' →
      st_nK q 1 gp (crE_kp Nc L N σ m2 j 0 U) ≤ ENNReal.ofReal (CR * gp ^ 3) ∧
      st_nK q 1 gp (crE_kp Nc L N σ m2 j K U - crE_kp Nc L N σ m2 j K' U') ≤
        ENNReal.ofReal (1 / 16) * st_nK q 1 g (K - K') + ENNReal.ofReal (2 * M * (q.l₀ : ℝ) ^ 4 * g ^ 2 * ‖U - U'‖) ∧
      ‖crE_sc L (j + 1) (crE_vp Nc L N σ m2 j K U)‖ ≤ 2 * C1 * Cp * g + 8 * (L : ℝ) ^ 2 * M * CR * g ∧
      ‖crE_rho Nc L N σ m2 j K U‖ ≤ ((1 + 8 * A) * (8 * (L : ℝ) ^ 2 * M * CR) + 8 * C2 * Cp ^ 3) * g ^ 3 ∧
      ‖crE_rho Nc L N σ m2 j K U - crE_rho Nc L N σ m2 j K' U'‖ ≤
        (1 + 16 * A) * (2 * (L : ℝ) ^ 2 * M) * (st_nK q 1 g (K - K')).toReal +
        ((1 + 16 * A) * (2 * (L : ℝ) ^ 2 * M) * (2 * (q.l₀ : ℝ) ^ 4) + 16 * A * (8 * (L : ℝ) ^ 2 * M * CR) * C1 + 8 * C2 * Cp ^ 2) * (g ^ 2 * ‖U - U'‖) := by
  have ha := hc.ha; have hb := hc.hb; have ha' := hc.ha'; have hb' := hc.hb'
  rw [(crE_a_eq Nc L N σ m2 j).1] at ha
  rw [(crE_b_eq Nc L N σ m2 j).1] at hb
  rw [(crE_a_eq Nc L N σ m2 j).2] at ha'
  rw [(crE_b_eq Nc L N σ m2 j).2] at hb'
  set D := 8 * (L : ℝ) ^ 2 * M * CR with hD
  have D0 : 0 ≤ D := by positivity
  -- one point
  have one : ∀ (K : st_Act L N j) (U : ℝ × ℝ × ℝ), crE_Kd q g CR K → crE_Ud Cp g U →
      let V := flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) U
      let X := crE_sc L (j + 1) (crE_vp Nc L N σ m2 j K U); let P := crE_sc L (j + 1) (crE_vp Nc L N σ m2 j 0 U)
      crit_Ad q g Cp (4 * CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crE_in Nc L N σ m2 j U) K ∧ ‖V‖ ≤ 2 * (Cp * g) ∧
      P = flow_pt (crit_coef Nc L N j σ m2) V ∧ ‖X - P‖ ≤ D * g ^ 3 ∧ ‖P‖ ≤ 1 / 2 ∧ ‖X‖ ≤ 1 ∧ ‖X‖ ≤ 2 * C1 * Cp * g + D * g ∧
      crE_rho Nc L N σ m2 j K U = (flow_T (crE_a Nc L N σ m2 (j + 1)) (crE_b Nc L N σ m2 (j + 1)) X - flow_T (crE_a Nc L N σ m2 (j + 1)) (crE_b Nc L N σ m2 (j + 1)) P)
        + flow_R (crit_coef Nc L N j σ m2) V := by
    intro K U hK hU V X P
    have ad := crE_Ad_of hA hC hg s1 s2 ha hb hU hK (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2)
    have ad0 := crE_Ad_of hA hC hg s1 s2 ha hb hU (crE_Kd_zero q g CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2)
    obtain ⟨i1, -, -, i4⟩ := crE_in_bd hA hC hg s1 s2 ha hb hU
    have eP : P = flow_pt (crit_coef Nc L N j σ m2) V := crE_vp0 hNc hsc U
    have dl := (crE_dl hl hown hM hsc hg hgs h1 h2 ad ad0).1
    simp only [sub_self, sub_zero, norm_zero, mul_zero, add_zero] at dl
    have nk : (st_nK q 1 g K).toReal ≤ 4 * CR * g ^ 3 := ENNReal.toReal_le_of_le_ofReal (by positivity) hK.small
    have dX : ‖X - P‖ ≤ D * g ^ 3 := by
      refine LE.le.trans (b := _) dl ?_
      calc _ ≤ 2 * (L : ℝ) ^ 2 * M * (4 * CR * g ^ 3) := by gcongr
        _ = _ := by rw [hD]; ring
    have g3 : g ^ 3 ≤ g := by
      have : g ^ 2 ≤ 1 := pow_le_one₀ hg.le s0
      nlinarith
    have dX' : D * g ^ 3 ≤ D * g := by gcongr
    have nP : ‖P‖ ≤ 2 * C1 * Cp * g := by
      have := H1 _ hc V 0 (i4.trans s3) (by simp)
      rw [crE_pt0, sub_zero, sub_zero, ← eP] at this
      calc _ ≤ _ := this
        _ ≤ C1 * (2 * (Cp * g)) := by gcongr
        _ = _ := by ring
    have nX : ‖X‖ ≤ ‖P‖ + ‖X - P‖ := by
      have := norm_add_le P (X - P); rwa [add_sub_cancel] at this
    refine ⟨ad, i4, eP, dX, by linarith, by linarith, by linarith, ?_⟩
    have r := flow_R_eq (crit_coef Nc L N j σ m2) V
    rw [(crE_a_eq Nc L N σ m2 j).1, (crE_a_eq Nc L N σ m2 j).2, (crE_b_eq Nc L N σ m2 j).1, (crE_b_eq Nc L N σ m2 j).2, ← eP,
      flow_T_inv hA ha (i1.trans (by linarith [flow_rad_pos hA]))] at r
    rw [r]
    show flow_T _ _ X - _ = _
    abel
  intro K K' U U' hK hU hK' hU'
  obtain ⟨ad, v, eP, dX, nP, nX, nX', eR⟩ := one K U hK hU
  obtain ⟨ad', v', eP', dX', nP', nX1, -, eR'⟩ := one K' U' hK' hU'
  have ad0 := (one 0 U (crE_Kd_zero q g CR) hU).1
  obtain ⟨b1, b2⟩ := crE_dl hl hown hM hsc hg hgs h1 h2 ad ad'
  have rr := flow_rad_pos hA
  have vv : ‖flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) U - flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) U'‖ ≤ 2 * ‖U - U'‖ :=
    crE_invL hA ha hb ((crE_in_bd hA hC hg s1 s2 ha hb hU).1.trans s1) ((crE_in_bd hA hC hg s1 s2 ha hb hU').1.trans s1)
  have ff := H1 _ hc _ _ (v.trans s3) (v'.trans s3)
  rw [← eP, ← eP'] at ff
  set V := flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) U
  set V' := flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) U'
  set X := crE_sc L (j + 1) (crE_vp Nc L N σ m2 j K U)
  set P := crE_sc L (j + 1) (crE_vp Nc L N σ m2 j 0 U)
  set X' := crE_sc L (j + 1) (crE_vp Nc L N σ m2 j K' U')
  set P' := crE_sc L (j + 1) (crE_vp Nc L N σ m2 j 0 U')
  obtain ⟨R1, R2⟩ := H2 _ hc _ s3 V V' v v'
  have n0 : 0 ≤ (st_nK q 1 g (K - K')).toReal := ENNReal.toReal_nonneg
  set n := (st_nK q 1 g (K - K')).toReal
  have u0 := norm_nonneg (U - U')
  set u := ‖U - U'‖
  refine ⟨(hown N j σ m2 hsc g gp hg hgs h1 h2).1 _ ad0, b2.trans ?_, nX', ?_, ?_⟩
  · refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    calc M * g ^ 2 * ((q.l₀ : ℝ) ^ 4 * ‖V - V'‖) ≤ M * g ^ 2 * ((q.l₀ : ℝ) ^ 4 * (2 * u)) := by gcongr
      _ = _ := by ring
  · rw [eR]
    refine (norm_add_le _ _).trans ?_
    have := crE_TL hA ha' hb' nX (nP.trans (by norm_num))
    calc _ ≤ (1 + 8 * A) * (D * g ^ 3) + C2 * (2 * (Cp * g)) ^ 3 := add_le_add (this.trans (by gcongr)) R1
      _ = _ := by ring
  · rw [eR, eR', add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    have g3 : D * g ^ 3 ≤ D * g ^ 2 := by
      have : g ^ 3 ≤ g ^ 2 := pow_le_pow_of_le_one hg.le s0 (by norm_num)
      gcongr
    have g31 : D * g ^ 2 ≤ 1 := by nlinarith
    have key := crE_rho_alg hA ha' hb' nX (nP.trans (by norm_num)) b1 ff (dX'.trans (g3.trans g31))
    exact crE_num (M := 2 * (L : ℝ) ^ 2 * M) (l := (q.l₀ : ℝ) ^ 4) hA hC1 hC2 D0 (by positivity) (by positivity) (norm_nonneg (V - V')) key R2 vv (dX'.trans g3)
end
end Rg
