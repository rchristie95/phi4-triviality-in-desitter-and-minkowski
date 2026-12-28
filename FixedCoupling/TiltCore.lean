import FixedCoupling.BridgeSphereLaw
import FixedCoupling.StatementSphereTilt

/-!
`paper_lim'` is `FlatTriviality.paper_lim` of `BridgeSphereLaw.lean` with one more conclusion, `SecB`: the second moments of the two averages are bounded, uniformly in the regions.
The proof is a copy of the proof there; only the end of `lawU'` is new.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

/-- The second moments of the two averages are bounded, for all large `n` in all regions that contain the cube. -/
def SecB (l b J a : ℕ → ℝ) (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (m : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, ∀ᶠ n in atTop, m n ≤ 2 ∧ ∀ Λ : Finset Site, cube (N n) ⊆ Λ → I4 / 2 ≤ volL (a n) Λ ∧ volL (a n) Λ ≤ I4 + 1 ∧ sqL (l n) (b n) (J n) (a n) (m n) Λ ≤ K ∧ sqU (l n) (b n) (J n) (a n) (m n) (u n) Λ ≤ K

theorem paper_lim' {l b J a : ℕ → ℝ} (s : SeqInf l b J a) : ∃ (N : ℕ → ℕ) (u : ℕ → Site → ℝ) (τ : ℕ → ℝ),
    -- the size of the cubes, and the lowest modes of the infinite lattice
    Tendsto (fun n => a n * N n) atTop atTop ∧ (∀ᶠ n in atTop, IsLowInf (l n) (b n) (J n) (a n) (u n) (τ n)) ∧ Tendsto τ atTop (𝓝 (1 / 2)) ∧
    -- (b), the lowest mode tends to one
    (∀ᶠ n in atTop, Summable fun x => vS (a n) x * (u n x - 1) ^ 2) ∧ Tendsto (fun n => ∑' x, vS (a n) x * (u n x - 1) ^ 2) atTop (𝓝 0) ∧
    (∀ r ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Site, (∀ i, |a n * x i| ≤ r) → |u n x - 1| ≤ ε) ∧
    -- (a) and (b), the masses and the laws
    (∀ κ : ℝ, ∃ M2 : ℕ → ℝ, Tendsto M2 atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, Tendsto (sqU (l n) (b n) (J n) (a n) (M2 n) (u n)) atTop (𝓝 (meanL κ fun y => y ^ 2))) ∧ ((LawU l b J a N u M2 κ ∧ ∀ᶠ n in atTop, LimD (l n) (b n) (J n) (a n) (M2 n) (u n)) ∧ SecB l b J a N u M2)) ∧
    -- (c)
    ∃ c : ℕ → ℝ, Tendsto (fun n => c n * √(lamL (l n) (J n))) atTop (𝓝 0) ∧ ∀ κ : ℝ, (LawU l b J a N u (fun n => (c n + κ) * √(lamL (l n) (J n))) κ ∧ ∀ᶠ n in atTop, LimD (l n) (b n) (J n) (a n) ((c n + κ) * √(lamL (l n) (J n))) (u n)) ∧ SecB l b J a N u (fun n => (c n + κ) * √(lamL (l n) (J n))) := by
  have I0 := I4_pos
  have hl := s.quartic
  have a0 := s.pos
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have L0 : ∀ n, 0 < lamL (l n) (J n) := fun n => lam_pos (hl n) (J0 n)
  have r0 : ∀ n, 0 < √(lamL (l n) (J n)) := fun n => Real.sqrt_pos.2 (L0 n)
  have rt : Tendsto (fun n => √(lamL (l n) (J n))) atTop (𝓝 0) := by have h := (Real.continuous_sqrt.tendsto 0).comp (inf_lam s).1; rw [Real.sqrt_zero] at h; exact h
  obtain ⟨N, w, σ, U, e, size, s1, B1, U0, ev, σt, et, one, core⟩ := full_core s
  have m0 : ∀ n x, 0 ≤ vS (a n) x := fun n x => by rw [vS_ms]; exact (ms_pos (a0 n) x).le
  have t0 : ∀ n x, 0 ≤ vS (a n) x * (w n x - 1) ^ 2 := fun n x => mul_nonneg (m0 n x) (sq_nonneg _)
  have sone : ∀ᶠ n in atTop, Summable fun x => vS (a n) x * (w n x - 1) ^ 2 := one.mono fun n h => summable_of_sum_le (t0 n) h
  -- in `L¹`
  set δ : ℕ → ℝ := fun n => √((I4 + 1) * e n) with hδ
  have dt : Tendsto δ atTop (𝓝 0) := by have h := (Real.continuous_sqrt.tendsto _).comp (et.const_mul (I4 + 1)); rw [mul_zero, Real.sqrt_zero] at h; exact h
  have one1 : ∀ᶠ n in atTop, ∀ S : Finset Site, ∑ x ∈ S, vS (a n) x * |w n x - 1| ≤ δ n := by
    obtain ⟨_, a₂, _, a20, _, hv⟩ := vol_ev one_pos
    filter_upwards [one, s.lim.eventually_le_const a20] with n h1 h2 S
    refine Real.le_sqrt_of_sq_le ?_
    have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun x => √(vS (a n) x)) fun x => √(vS (a n) x) * |w n x - 1|
    have c1 : ∀ x, √(vS (a n) x) * (√(vS (a n) x) * |w n x - 1|) = vS (a n) x * |w n x - 1| := fun x => by rw [← mul_assoc, Real.mul_self_sqrt (m0 n x)]
    have c2 : ∀ x, (√(vS (a n) x) * |w n x - 1|) ^ 2 = vS (a n) x * (w n x - 1) ^ 2 := fun x => by rw [mul_pow, Real.sq_sqrt (m0 n x), sq_abs]
    simp only [c1, c2, Real.sq_sqrt (m0 n _)] at cs
    refine cs.trans ?_
    have h3 : ∑ x ∈ S, vS (a n) x ≤ I4 + 1 := by simp only [vS_ms]; exact (hv (a n) (a0 n) h2 S).1
    exact mul_le_mul h3 (h1 S) (Finset.sum_nonneg fun x _ => t0 n x) (by positivity)
  have wU : ∀ᶠ n in atTop, ∀ x, |w n x| ≤ U := ev.mono fun n h => h.2
  -- the laws
  have lawU : ∀ (κ : ℝ) (m : ℕ → ℝ), Tendsto m atTop (𝓝 0) → (∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) fun φ => f (avgL (l n) (J n) (a n) (cube (N n)) φ)) atTop (𝓝 (meanL κ f))) → LawU l b J a N w m κ := fun κ m mt law F hF c t => by
    have H := core κ m mt law
    have hS := (law (fun y => y ^ 2) (by fun_prop) sq_growth).eventually_le_const (lt_add_one _)
    obtain ⟨D, D0, hD⟩ := gLap_bd hF
    have fD : ∀ p : S4, |(fun p : S4 => -sphLap F p + c) p| ≤ D + |c| := fun p => (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact (hD p).2.1) le_rfl)
    have D0' : 0 ≤ D + |c| := by positivity
    set X := Real.exp (-(∫ p : S4, F p * -sphLap F p ∂area) / 2) * meanL κ fun y => Real.cos (t * y) with hX
    have cl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |cosU (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ - X| < ε := fun ε ε0 => by
      filter_upwards [(H.modes F hF c t).1 (ε / 2) (half_pos ε0), close_seq s1 B1 U0 wU dt one1 mt hS (d := (ε / 4) ^ 2 / (t ^ 2 + 1)) (by positivity)] with n h1 h2 Λ hΛ
      have q1 := (h1 Λ hΛ).1
      have q2 := site_cos (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - m n) (rhoU (l n) (J n) (a n) Λ (w n) t fun p => -sphLap F p + c) (rhoL (l n) (J n) (a n) Λ (w n) t fun p => -sphLap F p + c) (by positivity : 0 < ε / 4)
      have e1 : (fun x => rhoU (l n) (J n) (a n) Λ (w n) t (fun p => -sphLap F p + c) x - rhoL (l n) (J n) (a n) Λ (w n) t (fun p => -sphLap F p + c) x) = fun x => t * (√√(lamL (l n) (J n)) / volL (a n) Λ) * (w n x - 1) := by
        ext x; unfold rhoU; ring
      rw [e1] at q2
      change _ ≤ QM (l n) (b n) (J n) (a n) (fun x => t * (√√(lamL (l n) (J n)) / volL (a n) Λ) * (w n x - 1)) (2 - m n) Λ / (ε / 4) + ε / 4 at q2
      rw [QM_smul (hl n) (J0 n) (a0 n), sub_sub_cancel] at q2
      have e2 : (t * (√√(lamL (l n) (J n)) / volL (a n) Λ)) ^ 2 = t ^ 2 * (√(lamL (l n) (J n)) / volL (a n) Λ ^ 2) := by rw [mul_pow, div_pow, Real.sq_sqrt (r0 n).le]
      rw [e2, mul_assoc] at q2
      have q3 : t ^ 2 * (√(lamL (l n) (J n)) / volL (a n) Λ ^ 2 * QM (l n) (b n) (J n) (a n) (fun x => w n x - 1) (2 - m n) Λ) / (ε / 4) ≤ ε / 4 := by
        rw [div_le_iff₀ (by positivity)]
        refine (mul_le_mul_of_nonneg_left (h2 Λ hΛ) (sq_nonneg t)).trans ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (ε / 4)]
      have q4 : |cosU (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ - cosL (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ| ≤ ε / 4 + ε / 4 := by
        unfold cosU cosL
        simp only [obsU, obs]
        linarith
      have := abs_sub_le (cosU (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ) (cosL (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ) X
      linarith
    have r2 : ∀ᶠ n in atTop, ∃ L : ℝ, Tendsto (cosU (l n) (b n) (J n) (a n) (m n) (w n) t fun p => -sphLap F p + c) atTop (𝓝 L) := by
      filter_upwards [lim_all' s1 B1 mt hS, ev, mt.eventually_le_const two_pos, H.avg (fun y => y ^ 2) (by fun_prop) sq_growth 1 one_pos, vol_ok s1] with n h1 h2 h3 h4 h5
      refine limU (V0 := cube (N n)) (K := ((meanL κ fun y => y ^ 2) + 1) * (I4 + 1) ^ 2 / √(lamL (l n) (J n))) (hl n) (J0 n) (a0 n) h3 h2.1 h2.2 (fun V hV => ?_) (fun D0 hf t => h1 U0 D0 hf t (w n) h2.2) D0' fD t
      have v0 : 0 < volL (a n) V := by linarith [(h5 V hV).1]
      have k := (abs_lt.1 (h4 V hV)).2
      change sqL (l n) (b n) (J n) (a n) (m n) V - _ < _ at k
      have k1 := sqL_SV (l n) (b n) (J n) (a n) (2 - m n) (hl n) (J0 n) (a0 n) V
      rw [sub_sub_cancel] at k1
      have k2 : SV (l n) (b n) (J n) (a n) (2 - m n) V = sqL (l n) (b n) (J n) (a n) (m n) V * volL (a n) V ^ 2 / √(lamL (l n) (J n)) := by
        have := r0 n
        rw [k1]; field_simp
      rw [k2]
      have kp : 0 < (meanL κ fun y => y ^ 2) + 1 := by rw [meanL_eq]; have := qav_pos I0 (κ * I4); linarith
      exact div_le_div_of_nonneg_right (mul_le_mul (by linarith) (pow_le_pow_left₀ v0.le (h5 V hV).2 2) (sq_nonneg _) kp.le) (r0 n).le
    refine ⟨fun ε ε0 => (cl ε ε0).mono fun n h Λ hΛ => ⟨h Λ hΛ, ?_⟩, ?_⟩
    · unfold sinU
      simp only [obsU]
      have := site_sin (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - m n) (rhoU (l n) (J n) (a n) Λ (w n) t fun p => -sphLap F p + c)
      rwa [sub_sub_cancel] at this
    · refine ⟨fun n => limUnder atTop (cosU (l n) (b n) (J n) (a n) (m n) (w n) t fun p => -sphLap F p + c), r2.mono fun n h => tendsto_nhds_limUnder h, Metric.tendsto_nhds.2 fun ε ε0 => ?_⟩
      filter_upwards [r2, cl (ε / 2) (half_pos ε0)] with n h1 h2
      have h := ((tendsto_nhds_limUnder h1).sub_const X).abs
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (le_of_tendsto h ?_) (half_lt_self ε0)
      filter_upwards [eventually_ge_atTop (cube (N n))] with Λ hΛ using (h2 Λ hΛ).le
  -- the same, with what is needed at a fixed `n`
  have lawU' : ∀ (κ : ℝ) (m : ℕ → ℝ), Tendsto m atTop (𝓝 0) → (∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) fun φ => f (avgL (l n) (J n) (a n) (cube (N n)) φ)) atTop (𝓝 (meanL κ f))) →
      (LawU l b J a N w m κ ∧ ∀ᶠ n in atTop, LimD (l n) (b n) (J n) (a n) (m n) (w n)) ∧ SecB l b J a N w m := fun κ m mt law => ⟨⟨lawU κ m mt law, by
    have H := core κ m mt law
    have hS := (law (fun y => y ^ 2) (by fun_prop) sq_growth).eventually_le_const (lt_add_one _)
    filter_upwards [lim_all' s1 B1 mt hS, ev, mt.eventually_le_const two_pos, H.avg (fun y => y ^ 2) (by fun_prop) sq_growth 1 one_pos, vol_ok s1] with n h1 h2 h3 h4 h5
    have hK : ∀ V, cube (N n) ⊆ V → SV (l n) (b n) (J n) (a n) (2 - m n) V ≤ ((meanL κ fun y => y ^ 2) + 1) * (I4 + 1) ^ 2 / √(lamL (l n) (J n)) := fun V hV => by
      have v0 : 0 < volL (a n) V := by linarith [(h5 V hV).1]
      have k := (abs_lt.1 (h4 V hV)).2
      change sqL (l n) (b n) (J n) (a n) (m n) V - _ < _ at k
      have k1 := sqL_SV (l n) (b n) (J n) (a n) (2 - m n) (hl n) (J0 n) (a0 n) V
      rw [sub_sub_cancel] at k1
      have k2 : SV (l n) (b n) (J n) (a n) (2 - m n) V = sqL (l n) (b n) (J n) (a n) (m n) V * volL (a n) V ^ 2 / √(lamL (l n) (J n)) := by
        have := r0 n
        rw [k1]; field_simp
      rw [k2]
      have kp : 0 < (meanL κ fun y => y ^ 2) + 1 := by rw [meanL_eq]; have := qav_pos I0 (κ * I4); linarith
      exact div_le_div_of_nonneg_right (mul_le_mul (by linarith) (pow_le_pow_left₀ v0.le (h5 V hV).2 2) (sq_nonneg _) kp.le) (r0 n).le
    exact ⟨U, _, I4 / 2, cube (N n), U0, half_pos I0, h3, h2.2, fun V hV => ⟨(h5 V hV).1, hK V hV⟩, fun f D D0 hf t =>
      limU (V0 := cube (N n)) (hl n) (J0 n) (a0 n) h3 h2.1 h2.2 hK (fun D0 hf t => h1 U0 D0 hf t (w n) h2.2) D0 hf t⟩⟩, by
    have H := core κ m mt law
    have hS := (law (fun y => y ^ 2) (by fun_prop) sq_growth).eventually_le_const (lt_add_one _)
    refine ⟨2 * ((meanL κ fun y => y ^ 2) + 1) + 2, ?_⟩
    filter_upwards [mt.eventually_le_const two_pos, H.avg (fun y => y ^ 2) (by fun_prop) sq_growth 1 one_pos, vol_ok s1, close_seq s1 B1 U0 wU dt one1 mt hS (d := 1) one_pos] with n h1 h2 h3 h4
    refine ⟨h1, fun Λ hΛ => ⟨(h3 Λ hΛ).1, (h3 Λ hΛ).2, ?_⟩⟩
    have k1 := (abs_lt.1 (h2 Λ hΛ)).2
    have k2 := h4 Λ hΛ
    change sqL (l n) (b n) (J n) (a n) (m n) Λ - _ < _ at k1
    have e1 := sqL_SV (l n) (b n) (J n) (a n) (2 - m n) (hl n) (J0 n) (a0 n) Λ
    have e2 := sqU_QM (b := b n) (A := 2 - m n) (hl n) (J0 n) (a0 n) (w n) Λ
    rw [sub_sub_cancel] at e1 e2
    have g0 : 0 ≤ √(lamL (l n) (J n)) / volL (a n) Λ ^ 2 := by positivity
    have p := mul_le_mul_of_nonneg_left (site_two (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - m n) (fun _ => 1) (fun x => w n x - 1)) g0
    have f1 : (fun x => (1:ℝ) + (w n x - 1)) = w n := by ext x; ring
    rw [f1] at p
    change _ * QM (l n) (b n) (J n) (a n) (w n) (2 - m n) Λ ≤ _ * (2 * SV (l n) (b n) (J n) (a n) (2 - m n) Λ + 2 * QM (l n) (b n) (J n) (a n) (fun x => w n x - 1) (2 - m n) Λ) at p
    have q0 : 0 ≤ sqL (l n) (b n) (J n) (a n) (m n) Λ := by rw [e1]; exact mul_nonneg g0 (SV_nn (hl n) (J0 n) (a0 n) _ _)
    constructor
    · linarith
    · rw [e2]; linarith⟩
  refine ⟨N, w, σ, size, ev.mono fun n h => h.1, σt, sone, squeeze_zero' (.of_forall fun n => tsum_nonneg (t0 n)) (by filter_upwards [one, sone] with n h1 h2 using h2.tsum_le_of_sum_le h1) et,
    fun r ε ε0 => lowInf_unif s U0 ev σt dt one1 r ε0, fun κ => ?_, ?_⟩
  · obtain ⟨M, Mt, -, law⟩ := light_mean.2 _ _ _ _ _ _ s1 κ
    have mt : ∀ θ : ℝ, Tendsto (fun n => M n + θ * √(lamL (l n) (J n))) atTop (𝓝 0) := fun θ => by simpa using Mt.add (rt.const_mul θ)
    obtain ⟨C, I⟩ := ir_unif
    obtain ⟨R, a₁, R0, a10, lip⟩ := mass_lip I
    have sm := fun θ : ℝ => (core (κ + θ) _ (mt θ) (law θ)).avg (fun y => y ^ 2) (by fun_prop) sq_growth
    have smW : ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |sqU (l n) (b n) (J n) (a n) (M n + θ * √(lamL (l n) (J n))) (w n) Λ - meanL (κ + θ) fun y => y ^ 2| < ε := fun θ ε ε0 => by
      set ς := meanL (κ + θ) fun y => y ^ 2 with hς
      have ς0 : 0 < ς := by rw [hς, meanL_eq]; exact qav_pos I0 _
      -- `η` and `d`
      set η := min 1 (ε / (16 * (ς + 1))) with hη
      have η0 : 0 < η := lt_min one_pos (by positivity)
      have η1 : η ≤ 1 := min_le_left _ _
      have η2 : η * (ς + 1) ≤ ε / 16 := by
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans (le_of_eq ?_)
        field_simp
      have hS := (law θ (fun y => y ^ 2) (by fun_prop) sq_growth).eventually_le_const (lt_add_one _)
      set d := min 1 (ε / 16) / (1 + 1 / η) with hd
      have i0 : 0 < 1 + 1 / η := by positivity
      have d0 : 0 < d := div_pos (lt_min one_pos (by positivity)) i0
      have dd : (1 + 1 / η) * d = min 1 (ε / 16) := by rw [hd]; field_simp
      filter_upwards [sm θ (min 1 (ε / 4)) (lt_min one_pos (by positivity)), close_seq s1 B1 U0 wU dt one1 (mt θ) hS d0] with n h1 h2 Λ hΛ
      have k1 := h1 Λ hΛ; have k2 := h2 Λ hΛ
      set m := M n + θ * √(lamL (l n) (J n)) with hm
      change |sqL (l n) (b n) (J n) (a n) m Λ - ς| < _ at k1
      have g0 : 0 ≤ √(lamL (l n) (J n)) / volL (a n) Λ ^ 2 := by positivity
      have e1 := sqL_SV (l n) (b n) (J n) (a n) (2 - m) (hl n) (J0 n) (a0 n) Λ
      have e2 := sqU_QM (b := b n) (A := 2 - m) (hl n) (J0 n) (a0 n) (w n) Λ
      rw [sub_sub_cancel] at e1 e2
      have p1 := mul_le_mul_of_nonneg_left (site_twoE (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - m) (fun _ => 1) (fun x => w n x - 1) η0) g0
      have p2 := mul_le_mul_of_nonneg_left (site_twoE (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - m) (w n) (fun x => -1 * (w n x - 1)) η0) g0
      have f1 : (fun x => (1:ℝ) + (w n x - 1)) = w n := by ext x; ring
      have f2 : (fun x => w n x + -1 * (w n x - 1)) = fun _ => 1 := by ext x; ring
      rw [f1] at p1
      rw [f2, QM_smul (hl n) (J0 n) (a0 n)] at p2
      change _ ≤ _ * ((1 + η) * SV (l n) (b n) (J n) (a n) (2 - m) Λ + _) at p1
      change _ * SV (l n) (b n) (J n) (a n) (2 - m) Λ ≤ _ at p2
      set g := √(lamL (l n) (J n)) / volL (a n) Λ ^ 2
      set S := SV (l n) (b n) (J n) (a n) (2 - m) Λ
      set Q := QM (l n) (b n) (J n) (a n) (w n) (2 - m) Λ
      set q := QM (l n) (b n) (J n) (a n) (fun x => w n x - 1) (2 - m) Λ
      have k3 : (1 + 1 / η) * (g * q) ≤ min 1 (ε / 16) := dd ▸ mul_le_mul_of_nonneg_left k2 i0.le
      have j1 := min_le_left 1 (ε / 16); have j2 := min_le_right 1 (ε / 16)
      have j3 := min_le_left 1 (ε / 4); have j4 := min_le_right 1 (ε / 4)
      rw [e1] at k1
      rw [e2]
      have k4 := abs_lt.1 k1
      have p1' : g * Q ≤ g * S + η * (g * S) + (1 + 1 / η) * (g * q) := by linarith
      have p2' : g * S ≤ g * Q + η * (g * Q) + (1 + 1 / η) * (g * q) := by linarith
      have S1 : g * S ≤ ς + 1 := by linarith
      have S2 := mul_le_mul_of_nonneg_left S1 η0.le
      have Q1 : g * Q ≤ 3 * (ς + 1) := by
        have := mul_le_mul_of_nonneg_right η1 (by linarith : 0 ≤ ς + 1)
        linarith
      have Q2 := mul_le_mul_of_nonneg_left Q1 η0.le
      rw [abs_lt]
      constructor <;> linarith
    obtain ⟨m, ex, near⟩ := exact_coreW (b := b) (N := N) hl J0 a0 s.lim (fun θ => (mt θ).eventually_le_const two_pos) (by
      filter_upwards [s.lim.eventually_le_const a10, (mt (-1)).eventually_const_le (by norm_num : (-1:ℝ) < 0)] with n h1 h2
      exact ⟨R, 3, R0, by linarith, fun V A0 h h3 => lip V (hl n) (s.crit n) (a0 n) h1 A0 h h3⟩) sm (ev.mono fun n h x => ⟨h.1.nonneg x, (le_abs_self _).trans (h.2 x)⟩) smW
    obtain ⟨m0, h⟩ := near_seq s1 rt Mt law near
    refine ⟨m, m0, ex, lawU' κ m m0 ?_⟩
    simpa only [zero_mul, add_zero] using (h 0).2
  · obtain ⟨M, Mt, -, law⟩ := light_mean.2 _ _ _ _ _ _ s1 0
    have e1 : ∀ (κ : ℝ) n, (M n / √(lamL (l n) (J n)) + κ) * √(lamL (l n) (J n)) = M n + κ * √(lamL (l n) (J n)) := fun κ n => by have := r0 n; field_simp
    refine ⟨fun n => M n / √(lamL (l n) (J n)), Mt.congr fun n => (div_mul_cancel₀ _ (r0 n).ne').symm, fun κ => ?_⟩
    simp only [e1]
    refine lawU' κ _ (by simpa using Mt.add (rt.const_mul κ)) ?_
    have := law κ
    rwa [zero_add] at this

end FlatTriviality
