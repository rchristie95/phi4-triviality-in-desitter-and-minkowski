import RealTime.MassPBox
import RealTime.MassInputs
import RealTime.MassQG
/-!
# Large masses, part 2: the second moments on the tori and on `ℤ⁴`

`TorLim`: the second moment on a family of tori for `τ < 1`, `t ≥ 0`, and for `-3/2 < τ`, `t ≤ 0`; for the latter also the one of every smooth test function.  `all_inputs2`: one field strength for all.  `zs_ratio`: the scales of two families agree in the limit.
`up_lim`, `up_conv`: the second moment on `ℤ⁴` for `t ≤ 0`, in both directions.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace RealTime.Mass
open Rg

/-- From the equation of the second moment to its limit. -/
lemma lim_of {X u ε : ℕ → ℝ} {v w : ℝ} (v0 : 0 < v) (w0 : 0 < w) (X0 : ∀ᶠ n in atTop, 0 ≤ X n) (hu : Tendsto u atTop (𝓝 w)) (he : Tendsto ε atTop (𝓝 0)) (h : ∀ᶠ n in atTop, |u n * X n - v| ≤ ε n * (1 + X n)) :
    Tendsto X atTop (𝓝 (v / w)) := by
  have bd : ∀ᶠ n in atTop, |u n * X n - v| ≤ |ε n| * (1 + (v + w) / (w / 4)) := by
    filter_upwards [X0, hu.eventually (lt_mem_nhds (show w / 2 < w by linarith)), he.eventually (Ioo_mem_nhds (show -(w / 4) < 0 by linarith) (show 0 < w / 4 by linarith)), h] with n h0 h1 h2 h3
    have k := (abs_le.1 h3).2
    have b : X n ≤ (v + w) / (w / 4) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right h1.le h0, mul_le_mul_of_nonneg_right h2.2.le (show 0 ≤ 1 + X n by linarith)]
    calc _ ≤ ε n * (1 + X n) := h3
      _ ≤ |ε n| * (1 + X n) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have z : Tendsto (fun n => |ε n| * (1 + (v + w) / (w / 4))) atTop (𝓝 0) := by simpa using he.abs.mul_const (1 + (v + w) / (w / 4))
  have l : Tendsto (fun n => u n * X n) atTop (𝓝 v) := by
    have := (squeeze_zero_norm' bd z).add_const v
    simpa using this
  refine (l.div hu w0.ne').congr' ?_
  filter_upwards [hu.eventually (lt_mem_nhds w0)] with n hn
  exact mul_div_cancel_left₀ _ (ne_of_gt hn)

/-- What is used of the second moments on a family of tori. -/
structure TorLim (T : bx_Fam) (l b r : ℝ) : Prop where
  u : ∀ a z, T.u a z = 1
  ra : Tendsto T.ra (𝓝[>] 0) (𝓝 r)
  zs : Third T.zs
  S0 : ∃ Λ, ∀ᶠ a in 𝓝[>] 0, (T.sys l (2 * b - 8) a 0).S ≤ Λ
  mono : ∀ a, Monotone fun t => (T.sys l (2 * b - 8) a t).S
  lim : ∀ (a t : ℕ → ℝ) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ((∀ n, 0 ≤ t n) ∧ τ < 1 ∨ (∀ n, t n ≤ 0) ∧ -(3 / 2) < τ ∧ τ < 1) → Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 τ) →
    Tendsto (fun n => (T.sys l (2 * b - 8) (a n) (t n)).S) atTop (𝓝 (r * bx_vv / (2 * (1 - τ))))
  two : ∀ (h : C(S4, ℝ)) (G H : R5 → ℝ) (a t : ℕ → ℝ) (τ : ℝ), ContDiff ℝ (⊤ : ℕ∞) G → ContDiff ℝ (⊤ : ℕ∞) H → (∀ p : S4, h p = H p) → (∀ p : S4, H p = -sphLap G p + 2 * (1 - τ) * G p) →
    (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, t n ≤ 0) → -(3 / 2) < τ → Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 τ) →
    Tendsto (fun n => ∫ φ, (T.sys l (2 * b - 8) (a n) (t n)).fld h φ ^ 2 ∂(T.sys l (2 * b - 8) (a n) (t n)).P) atTop (𝓝 (r * ∫ p : S4, G p * h p ∂area))

/-- **The tori of the flow.** -/
theorem torLim {F : sm_Fam} (B : sm_Base F) (BN : N.sm_BaseN F) (H0 : sm_S0 F) (A : sm_Av F 1) (t1 : ℝ → ℝ) {b : ℝ} (hν : F.νc = 2 * b - 8) : TorLim (F.T t1) F.l b F.r := by
  have v := bx_vv_pos
  have rp : 0 < F.r := by linarith [B.r0.1]
  have hSS : ∀ a t, ((F.T t1).sys F.l (2 * b - 8) a t).S = F.S a t := fun a t => by rw [← hν]; rfl
  refine ⟨fun _ _ => rfl, B.ra, B.zs, ?_, fun a => ?_, fun a t τ a0 ha ht hτ => ?_, fun h G H a t τ hG hH eh e a0 ha t0 τ0 hτ => ?_⟩
  · obtain ⟨C, hC⟩ := H0
    exact ⟨C, hC.mono fun a h => by rw [hSS]; exact h⟩
  · simp only [hSS]; exact sm_S_mono B a
  on_goal 2 =>
    have k := N.tor_two B BN hG hH (τ := τ) (fun p => by rw [e p]; ring) a0 ha t0 τ0 hτ
    have ei : ∫ p : S4, H p * G p ∂area = ∫ p : S4, G p * h p ∂area := integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [eh p, mul_comm])
    rw [ei] at k
    refine k.congr fun n => ?_
    rw [← hν]
    exact smc_int (F := F) _ _ fun ω => by
      have := smc_fld F (a n) (t n) h eh ω
      exact congrArg (· ^ 2) this.symm
  have ha' := ev_of a0 ha
  have hτ : Tendsto (fun n => F.tau (a n) (t n)) atTop (𝓝 τ) := hτ
  simp only [hSS]
  have τ1 : τ < 1 := by rcases ht with h | h; exacts [h.2, h.2.2]
  have ev := ha'.eventually (sm_ev B)
  have X0 : ∀ᶠ n in atTop, 0 ≤ F.S (a n) (t n) / F.ra (a n) := by
    filter_upwards [ev] with n ⟨_, _, r1, _, _, _⟩
    exact div_nonneg (sm_S_nn _ _) (by linarith)
  have u : Tendsto (fun n => 2 * (1 - F.tau (a n) (t n))) atTop (𝓝 (2 * (1 - τ))) := (hτ.const_sub 1).const_mul 2
  have key : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, |2 * (1 - F.tau (a n) (t n)) * (F.S (a n) (t n) / F.ra (a n)) - bx_vv| ≤ ε n * (1 + F.S (a n) (t n) / F.ra (a n)) := by
    rcases ht with ⟨t0, -⟩ | ⟨t0, τ0, -⟩
    · obtain ⟨s1, hs, hs1⟩ := sm_hit B one_pos H0 A
      obtain ⟨ε, e0, hε⟩ := sm_key B one_pos A
      refine ⟨fun n => ε (a n), e0.comp ha', ?_⟩
      filter_upwards [ev, ha'.eventually hs, ha'.eventually hε, hτ.eventually (gt_mem_nhds (show τ < (1 + τ) / 2 by linarith)), (hs1.comp ha').eventually (lt_mem_nhds (show (1 + τ) / 2 < 1 by linarith))]
        with n ⟨_, l1, r1, r2, z0, G0⟩ h ⟨_, k⟩ x1 x2
      have x2 : (1 + τ) / 2 < F.tau (a n) (s1 (a n)) := x2
      have r0 : 0 < F.ra (a n) := by linarith
      have le : t n ≤ s1 (a n) := by
        by_contra hn
        push Not at hn
        have : F.tau (a n) (s1 (a n)) ≤ F.tau (a n) (t n) := by unfold sm_Fam.tau; gcongr
        linarith
      exact k _ (h.2.2 _ ⟨t0 n, le⟩)
    · obtain ⟨K', hS⟩ := smb_S0 B
      have D := sma_dict B
      obtain ⟨C, hC⟩ := N.sm_eqN B D BN one_pos (smb_propD B D (sma_LPex B) one_pos) (sma_cdec B 1) hS
      refine ⟨fun n => |C| * (smb_y (a n))⁻¹, by simpa using ((tendsto_inv_atTop_zero.comp (y_top.comp ha')).const_mul |C|), ?_⟩
      filter_upwards [ev, ha'.eventually hC, hτ.eventually (lt_mem_nhds τ0), X0] with n ⟨_, l1, r1, r2, z0, G0⟩ k h x0
      have rg : F.RngN (a n) (t n) := ⟨t0 n, by
        unfold sm_Fam.tau at h
        rw [lt_div_iff₀ (by linarith)] at h; linarith⟩
      have y0 : 0 ≤ |C| * (smb_y (a n))⁻¹ := mul_nonneg (abs_nonneg _) (inv_nonneg.2 (Real.rpow_nonneg (by linarith) _))
      calc _ ≤ C * (smb_y (a n))⁻¹ := k _ rg
        _ ≤ |C| * (smb_y (a n))⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.2 (Real.rpow_nonneg (by linarith) _))
        _ ≤ _ := le_mul_of_one_le_right y0 (by linarith)
  obtain ⟨ε, e0, hε⟩ := key
  have L := (B.ra.comp ha').mul (lim_of v (by linarith : 0 < 2 * (1 - τ)) X0 u e0 hε)
  rw [← mul_div_assoc] at L
  refine L.congr' ?_
  filter_upwards [ev] with n ⟨_, _, r1, _, _, _⟩
  have : F.ra (a n) ≠ 0 := by linarith
  simp only [Function.comp_apply]; field_simp

/-- **One field strength for everything**, with tori of arbitrarily large side for all `τ > -3/2`. -/
theorem all_inputs2 : ∃ ls Cr : ℝ, 0 < ls ∧ ∀ l, 0 < l → l ≤ ls → ∀ b, Critical (phiSpin (l / 4) b) 1 →
    ∃ r : ℝ, 0 < r ∧ |r - 1| ≤ Cr * l ∧ sh_InputsAt l b r (sm_cg r) ∧ (∃ T : bx_Fam, bx_Geo T 12 ∧ (∀ a z, T.u a z = 1) ∧ TorNeg T l b (r * bx_vv / 2)) ∧
      ∀ q₀ : ℕ, ∃ (q : ℕ) (T : bx_Fam), q₀ ≤ q ∧ 12 ≤ q ∧ sh_Geo T q ∧ TorLim T l b r := by
  obtain ⟨Nc, L, q, Cp, CR, Cg, Ct, l1, p1, H⟩ := N.sm_familyN crE_crit_a crF_c crF_lim crG_asy (sm_flow_last flD_OutThm flP_prod lsA_LastThm)
  obtain ⟨l2, p2, R⟩ := sm_run main_parts Nc L q Cp CR Cg Ct
  refine ⟨min l1 l2, 2 * Cg, lt_min p1 p2, fun l l0 hl b hb => ?_⟩
  obtain ⟨r, r0, r1, H⟩ := H l l0 (hl.trans (min_le_left _ _)) (2 * b - 8) (by
    have : (8 + (2 * b - 8)) / 2 = b := by ring
    unfold crit_rho; rw [this]; exact hb)
  have geo : ∀ F : sm_Fam, sm_Base F → sh_Geo (F.T fun a => 2 * F.zs a / F.ra a) F.pw := fun F B => by
    have z : ∀ᶠ a in 𝓝[>] 0, 0 < 2 * F.zs a / F.ra a := by
      filter_upwards [sm_ev B] with a ⟨a0, l1, r1, r2, z0, G0⟩
      have : 0 < F.ra a := by linarith
      positivity
    exact sm_geo B z (tendsto_const_nhds.congr' (by
      filter_upwards [sm_ev B] with a ⟨a0, l1, r1, r2, z0, G0⟩
      have : 0 < F.ra a := by linarith
      unfold sm_Fam.tau; field_simp))
  refine ⟨r, by linarith, r1, fun K hK => ⟨10, fun pw hpw => ?_⟩, ?_, fun q₀ => ?_⟩
  · obtain ⟨F, e1, e2, e3, e4, e5, e6, e7, el, eν, er, ep, B, -⟩ := H pw hpw
    obtain ⟨S0, M1, h⟩ := R F e1 e2 e3 e4 e5 e6 e7 (by rw [el]; exact hl.trans (min_le_right _ _)) B
    have := sm_facts B hK S0 (h K hK).1 (h K hK).2 M1
    rwa [el, eν, er, ep] at this
  · obtain ⟨F, -, -, -, -, -, -, -, el, eν, er, ep, B, BN⟩ := H 12 (by norm_num)
    have G := geo F B
    rw [ep] at G
    have t := tor_neg B BN (fun a => 2 * F.zs a / F.ra a) eν
    rw [el, er] at t
    exact ⟨_, G.tobx_Geo, fun _ _ => rfl, t⟩
  · obtain ⟨F, e1, e2, e3, e4, e5, e6, e7, el, eν, er, ep, B, BN⟩ := H (max q₀ 12) (by omega)
    obtain ⟨S0, M1, h⟩ := R F e1 e2 e3 e4 e5 e6 e7 (by rw [el]; exact hl.trans (min_le_right _ _)) B
    have G := geo F B
    rw [ep] at G
    have t := torLim B BN S0 (h 1 one_pos).1 (fun a => 2 * F.zs a / F.ra a) eν
    rw [el, er] at t
    exact ⟨_, _, le_max_left _ _, le_max_right _ _, G, t⟩

/-- States for a bare mass of either sign. -/
lemma ex_st {l b : ℝ} (hl : 0 < l) (hb : Critical (phiSpin (l / 4) b) 1) (a t : ℝ) : ∃ σ, bx_IsSt l b a t σ := by
  have hl4' : 0 < l / 4 := by positivity
  rcases le_total 0 t with t0 | t0
  · obtain ⟨σ, hσ⟩ := DSTriviality.Phi4.exists_state (l := l / 4) (mu := 2 * b) (J := 1) (t := (0, t)) (a := a) hl4' ⟨le_rfl, t0⟩
    exact ⟨σ, (phi_stateK hl4' fun x y => by simpa using siteK_cp 1 t a x y).2 hσ⟩
  · exact ((heavy_phi_site hl4' b).1.2.2.1 1 a (2 - t) hb (by linarith)).2

section
variable {l b r : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) {T : bx_Fam} {q : ℕ} (G : sh_Geo T q) (hq : 12 ≤ q) (L : TorLim T l b r)
include r0 L

omit hl hl4 hb G hq in
lemma TorLim.pos {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) : ∀ᶠ n in atTop, 0 < T.zs (a n) ∧ r / 2 < T.ra (a n) := by
  have ha' := ev_of a0 ha
  filter_upwards [(L.zs.atTop.comp ha').eventually_gt_atTop 0, (L.ra.comp ha').eventually (lt_mem_nhds (show r / 2 < r by linarith))] with n h1 h2
  exact ⟨h1, h2⟩

include hl hl4 hb G hq
omit r0 in
/-- On `ℤ⁴` the second moment has the limit of the tori, `t ≤ 0`. -/
theorem up_near {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, t n ≤ 0) (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n)) :
    Tendsto (fun n => (bx_latSys (a n) (σ n)).S - (T.sys l (2 * b - 8) (a n) (t n)).S) atTop (𝓝 0) := by
  obtain ⟨Λ, hΛ⟩ := L.S0
  refine Metric.tendsto_nhds.2 fun ε e0 => ?_
  filter_upwards [(ev_of a0 ha).eventually (lat_near hl hl4 hb G.tobx_Geo L.u hq hΛ (half_pos e0))] with n hn
  rw [Real.dist_eq, sub_zero]
  exact (hn _ _ (t0 n) (hσ n)).trans_lt (half_lt_self e0)
end

/-- **The scales of the two families agree.**  A lemma with hypotheses: tori with `TorLim` for arbitrarily large `q` (`TT`), `Third Zs`, and the law of Case 1 for this `Zs` (`H`); all three are discharged in `full_mass_law`.
The ratio has the limit `1` for the one family of tori that is produced here. -/
theorem zs_ratio {l b r : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) (TT : ∀ q₀ : ℕ, ∃ (q : ℕ) (T : bx_Fam), q₀ ≤ q ∧ 12 ≤ q ∧ sh_Geo T q ∧ TorLim T l b r) {Zs : ℝ → ℝ} (hZ : Third Zs)
    (H : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) →
      (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → τ < 1 → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) → bx_Case1 r (2 * (1 - τ)) fun n => bx_latSys (a n) (σ n)) :
    ∃ (q : ℕ) (T : bx_Fam), 12 ≤ q ∧ sh_Geo T q ∧ TorLim T l b r ∧ ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → Tendsto (fun n => 2 * T.zs (a n) / T.ra (a n) / Zs (a n)) atTop (𝓝 1) := by
  obtain ⟨q₁, h1⟩ := bxS_seq hl hl4 hb 2 (2 / r)
  obtain ⟨q, T, q1, q2, G, L⟩ := TT q₁
  refine ⟨q, T, q2, G, L, fun a a0 ha => ?_⟩
  have p := L.pos r0 a0 ha
  set t : ℕ → ℝ := fun n => max 0 (T.zs (a n) / T.ra (a n)) with ht
  have t0 : ∀ n, 0 ≤ t n := fun n => le_max_left _ _
  have e : ∀ᶠ n in atTop, t n = T.zs (a n) / T.ra (a n) := by
    filter_upwards [p] with n ⟨z0, h⟩
    have : 0 < T.ra (a n) := by linarith
    exact max_eq_right (by positivity)
  choose σ hσ using fun n => ex_st hl hb (a n) (t n)
  have lT := L.lim a t (1 / 2) a0 ha (Or.inl ⟨t0, by norm_num⟩) (tendsto_const_nhds.congr' (by
    filter_upwards [e, p] with n e ⟨z0, h⟩
    have : 0 < T.ra (a n) := by linarith
    rw [e]; unfold bx_Fam.tau; field_simp))
  have hL := sh1_LL a0 ha
  have d := h1 q q1 T G a t σ a0 ha t0 hσ (by
    filter_upwards [e, p] with n e ⟨z0, h⟩
    have : 0 < T.ra (a n) := by linarith
    rw [e, div_mul_eq_mul_div, div_le_div_iff₀ this r0]
    nlinarith [mul_lt_mul_of_pos_left h z0]) (by
    filter_upwards [lT.eventually (gt_mem_nhds (lt_add_one _)), hL.eventually_ge_atTop (r * bx_vv / (2 * (1 - 1 / 2)) + 1)] with n h1 h2
    exact Or.inr (h1.le.trans h2)) 2 le_rfl fun _ => 1
  simp only [← bxS_mm_S] at d
  have lI : Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 (r * bx_vv / 1)) := by
    have := lT.add d
    rw [add_zero, show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num] at this
    exact this.congr fun n => by ring
  have k := ((tau_case1 hl hb r0 hZ H one_pos a0 ha t0 hσ lI).2).const_mul 2
  rw [show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num] at k
  refine k.congr' ?_
  filter_upwards [e] with n e
  rw [e]; ring
end RealTime.Mass
