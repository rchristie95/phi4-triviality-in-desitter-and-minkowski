import RealTime.HeavyLaw
/-!
# All masses, part 2: the limits on `ℤ⁴`

`AllLaw`: the law, for sequences `t_n` of any sign.  `all_law`: its proof from `Mass.MassLawAt` and the tori `TorLimH`.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace RealTime.Heavy
open Rg RealTime.Mass

/-- To prove a limit along a sequence it is enough to do it on subsequences on which `t` has a sign. -/
lemma of_sign {X : Type*} {t : ℕ → ℝ} {f : ℕ → X} {l : Filter X} (H : ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ((∀ n, 0 ≤ t (u n)) ∨ ∀ n, t (u n) ≤ 0) → Tendsto (fun n => f (u n)) atTop l) : Tendsto f atTop l := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  by_cases h : ∃ᶠ n in atTop, 0 ≤ t (ns n)
  · obtain ⟨φ, h1, h2⟩ := extraction_of_frequently_atTop h
    exact ⟨φ, H (fun n => ns (φ n)) (hns.comp h1.tendsto_atTop) (Or.inl h2)⟩
  · obtain ⟨φ, h1, h2⟩ := extraction_of_eventually_atTop (not_frequently.1 h)
    exact ⟨φ, H (fun n => ns (φ n)) (hns.comp h1.tendsto_atTop) (Or.inr fun n => (not_le.1 (h2 n)).le)⟩

lemma area_const (c : ℝ) : ∫ _ : S4, c ∂area = c * bx_vv := by
  rw [integral_const, smul_eq_mul, mul_comm, show area.real Set.univ = bx_vv from bx_area]

/-- The constant function gives the average over the whole sphere. -/
lemma zero_of_free {r M2 : ℝ} (M0 : 0 < M2) {a : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (L : FreeLimit r M2 a σ) (c : ℝ) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((c * (a n ^ 3 * sphField (a n) 1 φ) : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(c ^ 2 * (r * bx_vv / M2)) / 2))) := by
  have lap : ∀ p : S4, sphLap (fun _ => c / M2) p = 0 := fun p => by unfold sphLap; simp
  have k := L (fun _ => c / M2) (fun _ => c) (c • 1) contDiff_const contDiff_const (fun p => by simp) (fun p => by rw [lap p]; field_simp; ring)
  have i : ∫ p : S4, c / M2 * (c • (1 : C(S4, ℝ))) p ∂area = c / M2 * c * bx_vv := by
    rw [← area_const]; exact integral_congr_ae (ae_of_all _ fun p => by simp)
  rw [i] at k
  have f : ∀ n φ, a n ^ 3 * sphField (a n) (c • 1) φ = c * (a n ^ 3 * sphField (a n) 1 φ) := fun n φ => bxS_lin_lat (a n) (σ n) c 1 φ
  simp only [f] at k
  rw [show c ^ 2 * (r * bx_vv / M2) = r * (c / M2 * c * bx_vv) by ring]
  exact k

section
variable {l b r : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) {T : bx_Fam} {q : ℕ} (G : sh_Geo T q) (hq : 12 ≤ q) (L : TorLimH T l b r)
include hl hl4 hb G hq L

/-- The second moment on `ℤ⁴`, `t ≤ 0`. -/
theorem up_tau {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} {τ : ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, t n ≤ 0) (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n))
    (τ1 : τ < 1) (hτ : Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 τ)) : Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 (r * bx_vv / (2 * (1 - τ)))) := by
  have := (L.lim a t τ a0 ha t0 τ1 hτ).add (up_near hl hl4 hb G hq L.base a0 ha t0 hσ)
  rw [add_zero] at this
  exact this.congr fun n => by ring

/-- The second moment of the average of every smooth function, `t ≤ 0`. -/
theorem up_var {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} {τ : ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, t n ≤ 0) (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n))
    (hτ : Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 τ)) (h : C(S4, ℝ)) {J H : R5 → ℝ} (hJ : ContDiff ℝ (⊤ : ℕ∞) J) (hH : ContDiff ℝ (⊤ : ℕ∞) H) (eh : ∀ p : S4, h p = H p) (e : ∀ p : S4, H p = -sphLap J p + 2 * (1 - τ) * J p) :
    Tendsto (fun n => ∫ φ, (bx_latSys (a n) (σ n)).fld h φ ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * ∫ p : S4, J p * h p ∂area)) := by
  obtain ⟨Λ, hΛ⟩ := L.base.S0
  have k := L.two h J H a t τ hJ hH eh e a0 ha t0 hτ
  have d : Tendsto (fun n => ∫ φ, (bx_latSys (a n) (σ n)).fld h φ ^ 2 ∂(σ n : Measure (Site → ℝ)) - ∫ φ, (T.sys l (2 * b - 8) (a n) (t n)).fld h φ ^ 2 ∂(T.sys l (2 * b - 8) (a n) (t n)).P) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε e0 => ?_
    have e1 : 0 < ε / (1 + ‖h‖ ^ 2) := by positivity
    filter_upwards [(ev_of a0 ha).eventually (lat_near_h hl hl4 hb G.tobx_Geo L.base.u hq hΛ e1)] with n hn
    rw [Real.dist_eq, sub_zero]
    refine (hn _ _ (t0 n) (hσ n) h).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖h‖]
  have := d.add k
  rw [zero_add] at this
  exact this.congr fun n => by ring
end

/-- **The scales of the two families agree.**  A lemma with hypotheses: tori with `TorLim` for arbitrarily large `q` (`TT`), `Third Zs`, and the law of Case 1 for this `Zs` (`H`); all three are discharged in `RealTime/HeavyMain.lean`.
The ratio has the limit `1` for the one family of tori that is produced here. -/
theorem zs_ratio {l b r : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) (TT : ∀ q₀ : ℕ, ∃ (q : ℕ) (T : bx_Fam), q₀ ≤ q ∧ 12 ≤ q ∧ sh_Geo T q ∧ TorLimH T l b r) {Zs : ℝ → ℝ} (hZ : Third Zs)
    (H : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) →
      (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → τ < 1 → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) → bx_Case1 r (2 * (1 - τ)) fun n => bx_latSys (a n) (σ n)) :
    ∃ (q : ℕ) (T : bx_Fam), 12 ≤ q ∧ sh_Geo T q ∧ TorLimH T l b r ∧ ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → Tendsto (fun n => 2 * T.zs (a n) / T.ra (a n) / Zs (a n)) atTop (𝓝 1) := by
  obtain ⟨q₁, h1⟩ := bxS_seq hl hl4 hb 2 (2 / r)
  obtain ⟨q, T, q1, q2, G, L⟩ := TT q₁
  refine ⟨q, T, q2, G, L, fun a a0 ha => ?_⟩
  have L := L.base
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
/-- **The law for all masses**, for one coupling: `t_n` of any sign. -/
structure AllLaw (l b r : ℝ) (Zs : ℝ → ℝ) : Prop where
  law : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → τ < 1 → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) →
    FreeLimit r (2 * (1 - τ)) a σ ∧ ZeroModeLimit r (2 * (1 - τ)) a σ
  conv : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (M2 : ℝ), 0 < M2 → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, bx_IsSt l b (a n) (t n) (σ n)) →
    Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 (r * bx_vv / M2)) → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 (1 - M2 / 2))
  off : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → Tendsto (fun n => t n / Zs (a n)) atTop atBot → ∀ h : C(S4, ℝ),
    Tendsto (fun n => ∫ φ, (bx_latSys (a n) (σ n)).fld h φ ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * sphField (a n) h φ : ℝ) : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 1)
  off_conv : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, bx_IsSt l b (a n) (t n) (σ n)) →
    Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 0) → Tendsto (fun n => t n / Zs (a n)) atTop atBot

/-- **The law for all masses.**  The hypotheses `TT`, `hZ`, `H` are discharged in `RealTime/HeavyMain.lean`. -/
theorem all_law {l b r : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) (TT : ∀ q₀ : ℕ, ∃ (q : ℕ) (T : bx_Fam), q₀ ≤ q ∧ 12 ≤ q ∧ sh_Geo T q ∧ TorLimH T l b r) {Zs : ℝ → ℝ} (hZ : Third Zs)
    (H : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) →
      (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → τ < 1 → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) → bx_Case1 r (2 * (1 - τ)) fun n => bx_latSys (a n) (σ n)) :
    AllLaw l b r Zs ∧ ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, t n ≤ 0) → (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → τ < 1 →
      Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) → ∀ (F H : R5 → ℝ) (h : C(S4, ℝ)), ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) H → (∀ p : S4, h p = H p) → (∀ p : S4, H p = -sphLap F p + 2 * (1 - τ) * F p) →
        Tendsto (fun n => ∫ φ, (bx_latSys (a n) (σ n)).fld h φ ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * ∫ p : S4, F p * h p ∂area)) := by
  have v := bx_vv_pos
  obtain ⟨q, T, hq, G, LH, R⟩ := zs_ratio hl hl4 hb r0 TT hZ H
  have L := LH.base
  have zp : ∀ {a : ℕ → ℝ}, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ᶠ n in atTop, 0 < Zs (a n) := fun a0 ha => (hZ.atTop.comp (ev_of a0 ha)).eventually_gt_atTop 0
  -- `τ` of the tori against `t/Zs`
  have eq : ∀ {a : ℕ → ℝ} (t : ℕ → ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ᶠ n in atTop, t n / Zs (a n) = T.tau (a n) (t n) * (2 * T.zs (a n) / T.ra (a n) / Zs (a n)) := fun {a} t a0 ha => by
    filter_upwards [L.pos r0 a0 ha, zp a0 ha] with n ⟨z0, h⟩ h2
    have : 0 < T.ra (a n) := by linarith
    unfold bx_Fam.tau; field_simp
  have tT : ∀ {a t : ℕ → ℝ} {τ : ℝ}, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) → Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 τ) := fun {a t τ} a0 ha hτ => by
    have := hτ.div (R a a0 ha) one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [eq t a0 ha, (R a a0 ha).eventually (lt_mem_nhds one_pos)] with n e h
    simp only [Pi.div_apply]
    rw [e, mul_div_cancel_right₀ _ (ne_of_gt h)]
  have var : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, t n ≤ 0) → (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → τ < 1 →
      Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) → ∀ (F H : R5 → ℝ) (h : C(S4, ℝ)), ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) H → (∀ p : S4, h p = H p) → (∀ p : S4, H p = -sphLap F p + 2 * (1 - τ) * F p) →
        Tendsto (fun n => ∫ φ, (bx_latSys (a n) (σ n)).fld h φ ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * ∫ p : S4, F p * h p ∂area)) :=
    fun a t σ τ a0 ha t0 hσ _ hτ F H h sF sH eh e => up_var hl hl4 hb G hq LH a0 ha t0 hσ (tT a0 ha hτ) h sF sH eh e
  -- the law for one sign
  have sec : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → τ < 1 → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) →
      Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 (r * bx_vv / (2 * (1 - τ)))) := fun a t σ τ a0 ha hσ τ1 hτ => of_sign (t := t) fun u hu s => by
    rcases s with s | s
    · exact (H (fun n => a (u n)) _ (fun n => σ (u n)) τ (fun _ => a0 _) (ha.comp hu) s (fun _ => hσ _) τ1 (hτ.comp hu)).1
    · exact up_tau hl hl4 hb G hq LH (fun _ => a0 _) (ha.comp hu) s (fun _ => hσ _) τ1 (tT (fun _ => a0 _) (ha.comp hu) (hτ.comp hu))
  have free : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → τ < 1 → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) →
      FreeLimit r (2 * (1 - τ)) a σ := fun a t σ τ a0 ha hσ τ1 hτ F K h sF sK eh e => of_sign (t := t) fun u hu s => by
    rcases s with s | s
    · exact case1_free (l := l) (b := b) r0 (by linarith) (H (fun n => a (u n)) _ (fun n => σ (u n)) τ (fun _ => a0 _) (ha.comp hu) s (fun _ => hσ _) τ1 (hτ.comp hu)) F K h sF sK eh e
    · exact up_chf hl hl4 hb r0 G hq L (fun _ => a0 _) (ha.comp hu) s (fun _ => hσ _) h (var _ _ _ τ (fun _ => a0 _) (ha.comp hu) s (fun _ => hσ _) τ1 (hτ.comp hu) F K h sF sK eh e)
  -- states with `t = κ Zs` for large `n`
  have cmp : ∀ (a : ℕ → ℝ) (κ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → κ ≤ 0 → ∃ (s : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, s n ≤ 0) ∧ (∀ n, bx_IsSt l b (a n) (s n) (μ n)) ∧
      (∀ᶠ n in atTop, s n = κ * Zs (a n)) ∧ Tendsto (fun n => (T.sys l (2 * b - 8) (a n) (s n)).S) atTop (𝓝 (r * bx_vv / (2 * (1 - κ)))) := fun a κ a0 ha k0 => by
    have e : ∀ᶠ n in atTop, min 0 (κ * Zs (a n)) = κ * Zs (a n) := (zp a0 ha).mono fun n hn => min_eq_right (mul_nonpos_of_nonpos_of_nonneg k0 hn.le)
    choose μ hμ using fun n => ex_st hl hb (a n) (min 0 (κ * Zs (a n)))
    refine ⟨_, μ, fun n => min_le_left _ _, hμ, e, LH.lim a _ κ a0 ha (fun n => min_le_left _ _) (by linarith) (tT a0 ha (tendsto_const_nhds.congr' ?_))⟩
    filter_upwards [e, zp a0 ha] with n h1 h2
    rw [h1, mul_div_cancel_right₀ _ h2.ne']
  have near : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (w : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, t n ≤ 0) → (∀ n, bx_IsSt l b (a n) (t n) (σ n)) →
      (Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 w) ↔ Tendsto (fun n => (T.sys l (2 * b - 8) (a n) (t n)).S) atTop (𝓝 w)) := fun a t σ w a0 ha t0 hσ => by
    have d := up_near hl hl4 hb G hq L a0 ha t0 hσ
    constructor <;> intro h
    · have := h.sub d; rw [sub_zero] at this; exact this.congr fun n => by ring
    · have := h.add d; rw [add_zero] at this; exact this.congr fun n => by ring
  -- the second moment tends to zero exactly if `t/Zs → -∞`
  have off : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, t n ≤ 0) → (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → Tendsto (fun n => t n / Zs (a n)) atTop atBot →
      Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 0) := fun a t σ a0 ha t0 hσ hτ => by
    refine (near a t σ 0 a0 ha t0 hσ).2 (tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun n => hx.trans_le (integral_nonneg fun _ => sq_nonneg _), fun x hx => ?_⟩)
    obtain ⟨s, μ, s0, hμ, e, Ls⟩ := cmp a (-(r * bx_vv / x)) a0 ha (neg_nonpos.2 (by positivity))
    have lt : r * bx_vv / (2 * (1 - -(r * bx_vv / x))) < x := by
      have p : 0 < r * bx_vv / x := by positivity
      rw [div_lt_iff₀ (by linarith)]
      have : x * (r * bx_vv / x) = r * bx_vv := by field_simp
      nlinarith [mul_pos r0 v]
    filter_upwards [e, zp a0 ha, hτ.eventually_le_atBot (-(r * bx_vv / x)), Ls.eventually (gt_mem_nhds lt)] with n e1 e2 e3 e4
    rw [div_le_iff₀ e2, ← e1] at e3
    exact (L.mono (a n) e3).trans_lt e4
  have pos_low : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) → (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → ¬ Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 0) :=
    fun a t σ a0 ha t0 hσ h => by
      choose μ hμ using fun n => ex_st hl hb (a n) 0
      have l0 := sec a (fun _ => 0) μ 0 a0 ha hμ one_pos (by simp)
      have := le_of_tendsto_of_tendsto l0 h (by
        filter_upwards [ha.eventually (ge_mem_nhds one_pos)] with n h2
        exact bxS_S_mono hl (a0 n) h2 le_rfl (t0 n) (hμ n) (hσ n))
      have p : 0 < r * bx_vv / (2 * (1 - 0)) := by positivity
      linarith
  have bot_neg : ∀ {a t : ℕ → ℝ}, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) → ¬ Tendsto (fun n => t n / Zs (a n)) atTop atBot := fun {a t} a0 ha t0 h => by
    obtain ⟨n, h1, h2⟩ := ((zp a0 ha).and (h.eventually_lt_atBot 0)).exists
    exact absurd (div_nonneg (t0 n) h1.le) (not_le.2 h2)
  refine ⟨⟨fun a t σ τ a0 ha hσ τ1 hτ => ?_, fun a t σ M2 M0 a0 ha hσ S => ?_, fun a t σ a0 ha hσ hτ h => ?_, fun a t σ a0 ha hσ S => ?_⟩, var⟩
  · have L := free a t σ τ a0 ha hσ τ1 hτ
    exact ⟨L, zero_of_free (by linarith) L, sec a t σ τ a0 ha hσ τ1 hτ⟩
  · refine of_sign (t := t) fun u hu s => ?_
    have a0' : ∀ n, 0 < a (u n) := fun _ => a0 _
    have ha' := ha.comp hu
    have S' := S.comp hu
    rcases s with s | s
    · exact (tau_case1 hl hb r0 hZ H M0 a0' ha' s (fun _ => hσ _) S').2
    have ST := (near _ _ _ _ a0' ha' s fun _ => hσ _).1 S'
    have z := zp a0' ha'
    have M1 : 2 ≤ M2 := by
      obtain ⟨w, μ, w0, hμ, e, Lw⟩ := cmp _ 0 a0' ha' le_rfl
      have := le_of_tendsto_of_tendsto ST Lw (by
        filter_upwards [e] with n e
        exact L.mono _ (by rw [e, zero_mul]; exact s n))
      rw [sub_zero, mul_one, div_le_div_iff₀ M0 two_pos] at this
      exact le_of_mul_le_mul_left this (by positivity)
    refine tendsto_order.2 ⟨fun τ' h => ?_, fun τ' h => ?_⟩
    · obtain ⟨w, μ, w0, hμ, e, Lw⟩ := cmp _ τ' a0' ha' (by linarith)
      have lt : r * bx_vv / (2 * (1 - τ')) < r * bx_vv / M2 := div_lt_div_of_pos_left (by positivity) M0 (by linarith)
      filter_upwards [e, z, Lw.eventually (gt_mem_nhds (left_lt_add_div_two.2 lt)), ST.eventually (lt_mem_nhds (add_div_two_lt_right.2 lt))] with n e1 e3 e4 e5
      refine not_le.1 fun k => ?_
      rw [div_le_iff₀ e3, ← e1] at k
      have := L.mono (a (u n)) k
      dsimp only at this
      linarith
    · rcases lt_or_ge 0 τ' with h1 | h1
      · exact z.mono fun n h => (div_nonpos_of_nonpos_of_nonneg (s n) h.le).trans_lt h1
      · obtain ⟨w, μ, w0, hμ, e, Lw⟩ := cmp _ τ' a0' ha' h1
        have lt : r * bx_vv / M2 < r * bx_vv / (2 * (1 - τ')) := div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
        filter_upwards [e, z, ST.eventually (gt_mem_nhds (left_lt_add_div_two.2 lt)), Lw.eventually (lt_mem_nhds (add_div_two_lt_right.2 lt))] with n e1 e3 e4 e5
        refine not_le.1 fun k => ?_
        rw [le_div_iff₀ e3, ← e1] at k
        have := L.mono (a (u n)) k
        dsimp only at this
        linarith
  · have key : ∀ u : ℕ → ℕ, Tendsto u atTop atTop → (∀ n, t (u n) ≤ 0) → Tendsto (fun n => ∫ φ, (bx_latSys (a (u n)) (σ (u n))).fld h φ ^ 2 ∂(σ (u n) : Measure (Site → ℝ))) atTop (𝓝 0) := fun u hu s => by
      have S := (off _ _ _ (fun _ => a0 _) (ha.comp hu) s (fun n => hσ (u n)) (hτ.comp hu)).const_mul (‖h‖ ^ 2)
      rw [mul_zero] at S
      refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _) ?_ S
      filter_upwards [(ha.comp hu).eventually (ge_mem_nhds one_pos)] with n h2
      exact var_le hl hb (a0 _) h2 (s n) (hσ _) h
    refine ⟨of_sign (t := t) fun u hu s => ?_, of_sign (t := t) fun u hu s => ?_⟩
    · rcases s with s | s
      · exact absurd (hτ.comp hu) (bot_neg (fun _ => a0 _) (ha.comp hu) s)
      · exact key u hu s
    · rcases s with s | s
      · exact absurd (hτ.comp hu) (bot_neg (fun _ => a0 _) (ha.comp hu) s)
      · have := up_chf hl hl4 hb r0 G hq L (fun _ => a0 _) (ha.comp hu) s (fun _ => hσ _) h (key u hu s)
        simpa using this
  · refine of_sign (t := t) fun u hu s => ?_
    have a0' : ∀ n, 0 < a (u n) := fun _ => a0 _
    have ha' := ha.comp hu
    rcases s with s | s
    · exact absurd (S.comp hu) (pos_low _ _ _ a0' ha' s fun _ => hσ _)
    have ST := (near _ _ _ _ a0' ha' s fun _ => hσ _).1 (S.comp hu)
    refine tendsto_atBot.2 fun x => ?_
    obtain ⟨w, μ, w0, hμ, e, Lw⟩ := cmp _ (min x 0) a0' ha' (min_le_right _ _)
    have p : 0 < r * bx_vv / (2 * (1 - min x 0)) := div_pos (by positivity) (by linarith [min_le_right x 0])
    filter_upwards [e, zp a0' ha', ST.eventually (gt_mem_nhds (half_pos p)), Lw.eventually (lt_mem_nhds (half_lt_self p))] with n e1 e3 e4 e5
    refine le_trans (not_lt.1 fun k => ?_) (min_le_left x 0)
    have k := k.le
    rw [le_div_iff₀ e3, ← e1] at k
    have := L.mono (a (u n)) k
    dsimp only at this
    linarith
end RealTime.Heavy
