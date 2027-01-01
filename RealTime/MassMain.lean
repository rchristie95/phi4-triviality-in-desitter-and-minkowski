import RealTime.MassPLim
import RealTime.MassQR
import RealTime.MassStatement
/-!
# Renormalised masses on the sphere at a fixed small bare coupling: the proofs

`bounded_mass_small : BoundedMassSmall`, `mass_law : MassLaw`, `solvable : Solvable`, `full_mass_law : FullMassLaw`, the statements of `RealTime/MassStatement.lean`.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace RealTime.Mass
open Rg

theorem solvable : Solvable := fun _ h0 _ hH => reso_all h0 hH

/-- Case 1 gives the free field. -/
lemma case1_free {l b r M2 : ℝ} (r0 : 0 < r) (M0 : 0 < M2) {a : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (C : bx_Case1 r M2 fun n => bx_latSys (a n) (σ n)) : FreeLimit r M2 a σ := by
  intro F H h sF sH eH e'
  have e : ∀ p : S4, h p = -sphLap F p + M2 * F p := fun p => (eH p).trans (e' p)
  have sF2 : ContDiff ℝ 2 F := sF.of_le ((WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))
  have f1 : (fun p : S4 => -sphLap F p + M2 * F p) = h := funext fun p => (e p).symm
  have a1 := bx_sobo_eq (M2 := M2) M0.le sF2
  rw [f1] at a1
  simp only [← e] at a1
  have hh : bx_Smooth h := ⟨H, sH, eH⟩
  have cF : Continuous fun p : S4 => F p := sF2.continuous.comp continuous_subtypeVal
  have lF : Continuous fun p : S4 => sphLap F p := DSTriviality.S4.lap_cont sF2
  have p0 : 0 ≤ bx_sobo M2 h := by
    rw [a1]
    have f : ∀ p : S4, F p * h p = F p * -sphLap F p + M2 * F p ^ 2 := fun p => by rw [e]; ring
    simp only [f]
    rw [int_ad (g := fun p : S4 => F p * -sphLap F p) (by fun_prop) (by fun_prop), integral_const_mul]
    exact add_nonneg (lap_pos sF2) (mul_nonneg M0.le (integral_nonneg fun p => sq_nonneg _))
  have := case1_chf (s := fun n => bx_latSys (a n) (σ n)) (fun n => inferInstanceAs (IsProbabilityMeasure (σ n : Measure (Site → ℝ)))) (fun n f => bxS_lat_meas _ _ f) C hh (mul_nonneg r0.le p0)
  rw [a1] at this
  exact this

section
variable {l b r cg : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) (g0 : 0 < cg) (I : sh_InputsAt l b r cg)
include hl hl4 hb r0 g0 I

theorem law_at' : ∃ Zs, MassLawAt l b r Zs ∧ ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) →
    (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → τ < 1 → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) → bx_Case1 r (2 * (1 - τ)) fun n => bx_latSys (a n) (σ n) := by
  obtain ⟨Zs, hZ, H⟩ := case1_tau hl hl4 hb r0 g0 I
  refine ⟨Zs, ⟨hZ, fun a t σ τ a0 ha t0 hσ τ1 hτ => case1_free (l := l) (b := b) r0 (by linarith) (H a t σ τ a0 ha t0 hσ τ1 hτ), fun a t σ M2 M0 a0 ha t0 hσ S => tau_case1 hl hb r0 hZ H M0 a0 ha t0 hσ S,
    fun M2 M0 M2' a a0 ha => ?_⟩, H⟩
  have hl4' : 0 < l / 4 := by positivity
  have z0 := (hZ.atTop.comp (ev_of a0 ha)).eventually_gt_atTop 0
  have s0 : ∀ n, 0 ≤ max 0 ((1 - M2 / 2) * Zs (a n)) := fun n => le_max_left _ _
  have ex : ∀ n, ∃ σ, bx_IsSt l b (a n) (max 0 ((1 - M2 / 2) * Zs (a n))) σ := fun n => by
    obtain ⟨σ', h⟩ := DSTriviality.Phi4.exists_state (mu := 2 * b) (J := 1) (t := (0, max 0 ((1 - M2 / 2) * Zs (a n)))) (a := a n) hl4' ⟨le_rfl, s0 n⟩
    exact ⟨σ', (phi_stateK hl4' fun x y => by have := siteK_cp 1 (max 0 ((1 - M2 / 2) * Zs (a n))) (a n) x y; simpa using this).2 h⟩
  choose σ hσ using ex
  have e : ∀ᶠ n in atTop, max 0 ((1 - M2 / 2) * Zs (a n)) = (1 - M2 / 2) * Zs (a n) := by
    filter_upwards [z0] with n hn
    exact max_eq_right (mul_nonneg (by linarith) (le_of_lt hn))
  refine ⟨_, σ, s0, e, hσ, ?_⟩
  have := H a _ σ (1 - M2 / 2) a0 ha s0 hσ (by linarith) (tendsto_const_nhds.congr' (by
    filter_upwards [e, z0] with n h1 h2
    have h2 : 0 < Zs (a n) := h2
    rw [h1, mul_div_cancel_right₀ _ h2.ne']))
  rw [show 2 * (1 - (1 - M2 / 2)) = M2 by ring] at this
  exact case1_free (l := l) (b := b) r0 M0 this

theorem law_at : ∃ Zs, MassLawAt l b r Zs := by
  obtain ⟨Zs, h, -⟩ := law_at' hl hl4 hb r0 g0 I
  exact ⟨Zs, h⟩
end

/-- **Masses above the conformal one.**  The hypotheses `TT`, `hZ`, `H` are discharged in `full_mass_law`. -/
theorem large_at {l b r : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) (TT : ∀ q₀ : ℕ, ∃ (q : ℕ) (T : bx_Fam), q₀ ≤ q ∧ 12 ≤ q ∧ sh_Geo T q ∧ TorLim T l b r) {Zs : ℝ → ℝ} (hZ : Third Zs)
    (H : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) →
      (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → τ < 1 → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) → bx_Case1 r (2 * (1 - τ)) fun n => bx_latSys (a n) (σ n)) : LargeMassAt l b r Zs := by
  obtain ⟨q, T, hq, G, L, R⟩ := zs_ratio hl hl4 hb r0 TT hZ H
  -- `τ` of the tori against `t/Zs`
  have eq : ∀ {a : ℕ → ℝ} (t : ℕ → ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ᶠ n in atTop, t n / Zs (a n) = T.tau (a n) (t n) * (2 * T.zs (a n) / T.ra (a n) / Zs (a n)) := fun {a} t a0 ha => by
    filter_upwards [L.pos r0 a0 ha, (hZ.atTop.comp (ev_of a0 ha)).eventually_gt_atTop 0] with n ⟨z0, h⟩ h2
    have h2 : 0 < Zs (a n) := h2
    have : 0 < T.ra (a n) := by linarith
    unfold bx_Fam.tau; field_simp
  have law : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, t n ≤ 0) → (∀ n, bx_IsSt l b (a n) (t n) (σ n)) →
      -(3 / 2) < τ → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) → FreeLimit r (2 * (1 - τ)) a σ ∧ ZeroModeLimit r (2 * (1 - τ)) a σ := fun a t σ τ a0 ha t0 hσ h hτ => by
    have z := (hZ.atTop.comp (ev_of a0 ha)).eventually_gt_atTop 0
    have τ0 : τ ≤ 0 := le_of_tendsto hτ (z.mono fun n hn => div_nonpos_of_nonpos_of_nonneg (t0 n) (le_of_lt hn))
    have hT : Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 τ) := by
      have := hτ.div (R a a0 ha) one_ne_zero
      rw [div_one] at this
      refine this.congr' ?_
      filter_upwards [eq t a0 ha, (R a a0 ha).eventually (lt_mem_nhds one_pos)] with n e h
      simp only [Pi.div_apply]
      rw [e, mul_div_cancel_right₀ _ (ne_of_gt h)]
    have S := up_tau hl hl4 hb G hq L a0 ha t0 hσ h (by linarith) hT
    refine ⟨fun J H f sJ sH eh e => (up_free hl hl4 hb r0 G hq L a0 ha t0 hσ h hT f sJ sH eh e).2, fun c => ?_, S⟩
    have f : ∀ n φ, (bx_latSys (a n) (σ n)).fld (c • 1) φ = c * (a n ^ 3 * sphField (a n) 1 φ) := fun n φ => bxS_lin_lat _ _ c 1 φ
    have V : Tendsto (fun n => ∫ φ, (bx_latSys (a n) (σ n)).fld (c • 1) φ ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (c ^ 2 * (r * bx_vv / (2 * (1 - τ))))) := by
      refine (S.const_mul (c ^ 2)).congr fun n => ?_
      rw [show (bx_latSys (a n) (σ n)).S = ∫ φ, (a n ^ 3 * sphField (a n) 1 φ) ^ 2 ∂(σ n : Measure (Site → ℝ)) from rfl, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      exact (mul_pow c _ 2).symm.trans (congrArg (· ^ 2) (f n φ)).symm
    have C := up_chf hl hl4 hb r0 G hq L a0 ha t0 hσ (c • 1) V
    have f' : ∀ n φ, a n ^ 3 * sphField (a n) (c • 1) φ = c * (a n ^ 3 * sphField (a n) 1 φ) := f
    simp only [f'] at C
    exact C
  refine ⟨fun a t σ a0 ha t0 hσ h => up_gauss hl hl4 hb r0 G hq L a0 ha t0 hσ h, law, fun a t σ M2 M0 M5 a0 ha t0 hσ S => ?_, fun M2 h2 h5 a a0 ha => ?_⟩
  · obtain ⟨h1, h2⟩ := up_conv hl hl4 hb r0 G hq L M0 M5 a0 ha t0 hσ S
    refine ⟨h1, ?_⟩
    have := h2.mul (R a a0 ha)
    rw [mul_one] at this
    exact this.congr' ((eq t a0 ha).mono fun n e => e.symm)
  · have z0 := (hZ.atTop.comp (ev_of a0 ha)).eventually_gt_atTop 0
    have e : ∀ᶠ n in atTop, min 0 ((1 - M2 / 2) * Zs (a n)) = (1 - M2 / 2) * Zs (a n) := by
      filter_upwards [z0] with n hn
      exact min_eq_right (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hn))
    choose σ hσ using fun n => ex_st hl hb (a n) (min 0 ((1 - M2 / 2) * Zs (a n)))
    refine ⟨_, σ, fun n => min_le_left _ _, e, hσ, ?_⟩
    have := law a _ σ (1 - M2 / 2) a0 ha (fun n => min_le_left _ _) hσ (by linarith) (tendsto_const_nhds.congr' (by
      filter_upwards [e, z0] with n h1 h2
      have h2 : 0 < Zs (a n) := h2
      rw [h1, mul_div_cancel_right₀ _ h2.ne']))
    rwa [show 2 * (1 - (1 - M2 / 2)) = M2 by ring] at this

/-- **All masses `0 < M² < 5`**, unconditionally. -/
theorem full_mass_law : FullMassLaw := by
  obtain ⟨ls, Cr, l0, H⟩ := all_inputs2
  refine ⟨min ls 4, Cr, by positivity, fun g p hg b hb => ?_⟩
  have h1 := hg.le.trans (min_le_left _ _)
  have h4 := hg.le.trans (min_le_right _ _)
  obtain ⟨r, r0, r1, I, ⟨T, G, hu, hT⟩, TT⟩ := H g p h1 b hb
  have g0 := sm_cg_pos r0
  obtain ⟨Zs, hZ, h⟩ := law_at' p h4 hb r0 g0 I
  exact ⟨r, Zs, r0, r1, hZ, large_at p h4 hb r0 TT hZ.third h, bma p h4 hb r0 (at_inputs p h4 hb r0 g0 I hT) G hu le_rfl⟩

/-- **The mass law and the bounded masses**, unconditionally. -/
theorem mass_law : MassLaw := by
  obtain ⟨g₀, C, p, H⟩ := full_mass_law
  refine ⟨g₀, C, p, fun g g0 hg b hb => ?_⟩
  obtain ⟨r, Zs, h1, h2, h3, -, h5⟩ := H g g0 hg b hb
  exact ⟨r, Zs, h1, h2, h3, h5⟩

/-- **Bounded bare masses of either sign at a fixed small coupling**, unconditionally. -/
theorem bounded_mass_small : BoundedMassSmall := by
  obtain ⟨g₀, C, p, H⟩ := mass_law
  refine ⟨g₀, p, fun g g0 hg => ?_⟩
  obtain ⟨b, hb, un⟩ := sh_crit_unique g0
  obtain ⟨r, _, _, _, _, h⟩ := H g g0 hg b hb
  exact ⟨⟨b, hb, un⟩, r, fun b' hb' => by rw [un b' hb']; exact h⟩
end RealTime.Mass
