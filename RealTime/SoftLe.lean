import RealTime.SoftLc
import RealTime.SoftLd
import RealTime.SoftUpper
/-!
# Soft walls at a small fixed bare coupling: the proof

`soft_law : SoftLaw`, the statement of `RealTime/SoftLawStatement.lean`.
-/
set_option linter.unusedVariables false
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.Soft
open Rg RealTime.Mass DSTriviality DSTriviality.Flat

open Classical in
/-- The potential as a family of couplings in the form of `BridgeSphere2.lean`. -/
noncomputable def potF (Zs : ℝ → ℝ) (V : (Fin 4 → ℝ) → ℝ) (J a _M2 : ℝ) (x y : Site) : ℝ := if nbr x y then J else if x = y then -(a ^ 2 * |Zs a| * V fun i => a * x i) else 0

lemma potF_le (Zs : ℝ → ℝ) {V : (Fin 4 → ℝ) → ℝ} (V0 : ∀ y, 0 ≤ V y) : FlatTriviality.LeS (potF Zs V) := by
  intro J a M2 J0 _
  have p : ∀ x : Site, 0 ≤ a ^ 2 * |Zs a| * V fun i => a * x i := fun x => mul_nonneg (by positivity) (V0 _)
  refine ⟨fun x y _ _ h => ?_, fun x y _ _ => ?_, fun x y _ _ => ?_⟩
  · unfold potF; rw [ite_eq_right h]; split_ifs <;> [exact J0; exact le_rfl]
  · unfold potF fl
    rw [Real.coe_toNNReal _ J0]
    by_cases k : nbr x y
    · rw [ite_eq_left k, ite_eq_left ((nbr_iff x y).1 k)]
    · rw [ite_eq_right k, ite_eq_right fun q => k ((nbr_iff x y).2 q)]
      split_ifs
      · linarith [p x]
      · exact le_rfl
  · unfold potF
    have s : nbr x y ↔ nbr y x := by rw [nbr_iff, nbr_iff]; exact ⟨fun h => Spin.nn_symm.1 h, fun h => Spin.nn_symm.1 h⟩
    by_cases h : x = y
    · rw [h]
    · by_cases k : nbr x y
      · rw [ite_eq_left k, ite_eq_left (s.1 k)]
      · rw [ite_eq_right k, ite_eq_right fun q => k (s.2 q), ite_eq_right h, ite_eq_right fun q => h q.symm]

lemma potF_one {Zs : ℝ → ℝ} {V : (Fin 4 → ℝ) → ℝ} {a M2 : ℝ} (h : 0 ≤ Zs a) : potF Zs V 1 a M2 = potK a (Zs a) V := by
  ext x y; unfold potF potK; rw [abs_of_nonneg h]

lemma pot_exist {l b : ℝ} (hl : 0 < l) (a m : ℝ) {V : (Fin 4 → ℝ) → ℝ} (m0 : 0 ≤ m) (V0 : ∀ y, 0 ≤ V y) : ∃ σ, StateK (phiSpin l b) (potK a m V) σ := by
  have g := good_phi hl b
  obtain ⟨M, hM⟩ := g.bdd (1 : ℝ).toNNReal
  have H := potF_le (fun _ => m) V0 1 a 2 zero_le_one le_rfl
  rw [potF_one (Zs := fun _ => m) m0] at H
  obtain ⟨μ, φ, hφ, h⟩ := Dom.exists_lim g.nice H hM (V := cube) fun _ _ _ => trivial
  exact ⟨μ, φ, hφ.tendsto_atTop, (lim_iff g.nice g.same).1 h⟩

/-- **One potential**, both conclusions. -/
theorem soft_one {F : sm_Fam} {b : ℝ} (hb : Critical (phiSpin (F.l / 4) b) 1) (eν : F.νc = 2 * b - 8) (hq : 12 ≤ F.pw) (HF : ∀ Pv : Soft.V.Prof, ∃ C₁, sm_Base { F with Ct := C₁ } ∧ Soft.V.BaseV { F with Ct := C₁ } Pv) {V : (Fin 4 → ℝ) → ℝ}
    (sV : ContDiff ℝ (⊤ : ℕ∞) V) (cV : HasCompactSupport V) (V0 : ∀ y, 0 ≤ V y) {a : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0))
    (hσ : ∀ n, StateK (phiSpin (F.l / 4) b) (potK (a n) (F.zs (a n) / F.ra (a n)) V) (σ n)) {J h u : (Fin 4 → ℝ) → ℝ} (cJ : Continuous J) (kJ : HasCompactSupport J) (ch : Continuous h) (kh : HasCompactSupport h) (e : Solves V J u) :
    Tendsto (fun n => ∫ φ, aver (a n) J φ * aver (a n) h φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (F.r * ∫ x, h x * u x)) := by
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  obtain ⟨v, sv, hv, v0⟩ := lift_smooth sV cV 2
  obtain ⟨M, M1, hM⟩ := bdS sv
  have M0 : 0 < M := by linarith
  have cp : HasCompactSupport fun y => v (stereo y) / M := by
    refine cV.mono fun y hy k => hy ?_
    have q := hv y
    rw [k] at q
    have := (mul_eq_zero.1 q).resolve_left (pow_pos (S4.W_pos y) 2).ne'
    dsimp only
    rw [this, zero_div]
  set Pv : Soft.V.Prof := ⟨fun x => v x / M, sv.div_const M, fun p => div_nonneg (v0 V0 p) M0.le, fun p => by rw [div_le_one M0]; exact (le_abs_self _).trans (hM p), cp, M, M1⟩ with hP
  obtain ⟨C₁, B, BN⟩ := HF Pv
  set F' : sm_Fam := { F with Ct := C₁ } with hF'
  have hb' : Critical (phiSpin (F'.l / 4) b) 1 := hb
  obtain ⟨J', hJ'⟩ := lift_test ⟨⟨J, cJ⟩, kJ⟩
  obtain ⟨H', hH'⟩ := lift_test ⟨⟨h, ch⟩, kh⟩
  have hJ' : ∀ y, S4.W y ^ 3 * J' (S4.sp y) = J y := hJ'
  have hH' : ∀ y, S4.W y ^ 3 * H' (S4.sp y) = h y := hH'
  have L : Lifted V J (S4.res v sv.continuous) J' := ⟨hv, hJ'⟩
  obtain ⟨G, hG, uG⟩ := of_flat L cJ kJ sV.continuous cV e
  set t : ℕ → ℝ := fun n => -M * (F.zs (a n) / F.ra (a n)) with ht
  have ev := ha'.eventually (sm_ev B)
  have zz : ∀ᶠ n in atTop, 0 < F'.zs (a n) ∧ 0 < F'.ra (a n) := ev.mono fun n ev => ⟨ev.2.2.2.2.1, by linarith [ev.2.2.1]⟩
  have t0 : ∀ᶠ n in atTop, t n ≤ 0 := zz.mono fun n hn => by
    have : 0 < F.zs (a n) / F.ra (a n) := div_pos hn.1 hn.2
    simp only [ht]; nlinarith
  have hτ : ∀ᶠ n in atTop, F'.tau (a n) (t n) = -M / 2 := zz.mono fun n hn => by
    have h1 : 0 < F.zs (a n) := hn.1
    have h2 : 0 < F.ra (a n) := hn.2
    show F.ra (a n) * t n / (2 * F.zs (a n)) = -M / 2
    simp only [ht]; field_simp
  have T := Soft.V.tor_cont (H := H') B BN (τ := -M / 2) (by linarith) (by show -M ≤ 2 * (-M / 2); linarith) sv (fun p => by show v p = -2 * (-M / 2) * (v p / M); field_simp) hG a0 ha t0 hτ
  have er : ∫ p : S4, H' p * G p ∂area = ∫ x, h x * u x := by
    rw [S4.area_chart (h := fun p : S4 => H' p * G p) (H'.continuous.mul G.continuous).measurable]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [← hH', uG]; ring
  rw [er] at T
  have T : Tendsto (fun n => Soft.V.TT2 F' Pv (a n) (t n) (S4.hc J') (S4.hc H')) atTop (𝓝 (F.r * ∫ x, h x * u x)) := T
  set N := max ‖J'‖ ‖H'‖ with hN
  have d : Tendsto (fun n => ∫ φ, aver (a n) J φ * aver (a n) h φ ∂(σ n : Measure (Site → ℝ)) - Soft.V.TT2 F' Pv (a n) (t n) (S4.hc J') (S4.hc H')) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
    filter_upwards [ha'.eventually (Soft.V.lat_near_pot B Pv hb' eν hq (show 0 < ε / 2 / (1 + N ^ 2) by positivity)), t0] with n hn t0
    have := (hn (t n) t0 (F.zs (a n) / F.ra (a n)) V (fun y => by
      have h2 : S4.W y ^ 2 * v (stereo y) = V y := hv y
      have h3 : conf y = S4.W y := rfl
      show _ = -(-M * _) * (conf y ^ 2 * (v (stereo y) / M))
      rw [← h2, h3]; field_simp) (σ n) (hσ n) (S4.hc J') (S4.hc H') N (fun p => by rw [S4.hc_sph]; exact (J'.norm_coe_le_norm p).trans (le_max_left _ _)) (fun p => by rw [S4.hc_sph]; exact (H'.norm_coe_le_norm p).trans (le_max_right _ _))
      J h kJ kh (fun y => by rw [S4.hc_sph]; exact (hJ' y).symm) fun y => by rw [S4.hc_sph]; exact (hH' y).symm).2
    rw [Real.dist_eq, sub_zero]
    refine this.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg N]
  have := d.add T
  rw [zero_add] at this
  exact this.congr fun n => by ring

/-- **Gaussian limits with a potential**, if the variances converge. -/
theorem soft_gauss {l b r : ℝ} (hl : 0 < l) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) (hr : Scale.SphereNearAll (phiSpin (l / 4) b) r siteK) {V : (Fin 4 → ℝ) → ℝ} (V0 : ∀ y, 0 ≤ V y) {Zs : ℝ → ℝ} {a : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)}
    (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (z0 : ∀ n, 0 ≤ Zs (a n)) (hσ : ∀ n, StateK (phiSpin (l / 4) b) (potK (a n) (Zs (a n)) V) (σ n)) {J : (Fin 4 → ℝ) → ℝ} (cJ : Continuous J) (kJ : HasCompactSupport J) {v : ℝ}
    (hv : Tendsto (fun n => ∫ φ, aver (a n) J φ * aver (a n) J φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 v)) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (aver (a n) J φ : ℂ)) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-v / 2))) := by
  have hl4 : 0 < l / 4 := by positivity
  have g := good_phi hl4 b
  obtain ⟨⟨μ, hμ⟩, -⟩ := (heavy_phi_site hl4 b).1.2.2.1 1 1 2 hb le_rfl
  obtain ⟨h, hh⟩ := lift_test ⟨⟨J, cJ⟩, kJ⟩
  have av : ∀ n φ, a n ^ 3 * sphField (a n) h φ = aver (a n) J φ := fun n φ => by rw [lift_field hh]; rfl
  have sq : SeqS (phiSpin (l / 4) b) (potF Zs V) 1 a (fun _ => 2) (fun _ => μ) σ := ⟨hb, a0, ha, fun n => le_rfl, fun _ => hμ, fun n => by rw [potF_one (z0 n)]; exact hσ n⟩
  obtain ⟨L, -, G⟩ := near_s (potF_le Zs V0) (seq_fix g (goodS_phi hl4 b) sq) h
  have U := (hr a a0 ha (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds (fun _ => μ) fun n => state0 hl hμ (a n)).1
  have A0 : 0 < r * greenCov 1 1 := by rw [Scale.green_area]; have := S4.area_pos; positivity
  set A := r * greenCov 1 1
  have ue : ∀ n, (a n ^ 3 * √(FlatTriviality.NS μ (a n))) ^ 2 = a n ^ 6 * ∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(μ : Measure (Site → ℝ)) := fun n => by
    unfold FlatTriviality.NS
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]; ring
  have Np : ∀ᶠ n in atTop, 0 < FlatTriviality.NS μ (a n) := (U.eventually_const_lt A0).mono fun n h => by
    by_contra k
    have z : √(FlatTriviality.NS μ (a n)) = 0 := Real.sqrt_eq_zero'.2 (not_lt.1 k)
    rw [← ue, z] at h; simp at h
  have s1 : Tendsto (fun n => a n ^ 3 * √(FlatTriviality.NS μ (a n))) atTop (𝓝 √A) := by
    refine ((Real.continuous_sqrt.tendsto _).comp U).congr fun n => ?_
    simp only [Function.comp, ← ue]
    exact Real.sqrt_sq (by have := a0 n; positivity)
  have e : ∀ᶠ n in atTop, ∀ φ, a n ^ 3 * √(FlatTriviality.NS μ (a n)) * FlatTriviality.sphT μ (a n) h φ = a n ^ 3 * sphField (a n) h φ := Np.mono fun n p φ => by
    unfold FlatTriviality.sphT
    have := (Real.sqrt_pos.2 p).ne'
    unfold FlatTriviality.NS at this ⊢
    field_simp
  have C := Small.chf_lim (ν := σ) (X := fun n => FlatTriviality.sphT μ (a n) h) (s := fun n => a n ^ 3 * √(FlatTriviality.NS μ (a n))) (r := √A) (v := v)
    (L.mono fun n k => by rw [FlatTriviality.sphT_ser]; exact k.meas) (L.mono fun n k => by simp only [FlatTriviality.sphT_ser]; exact k.int) s1 (Real.sqrt_pos.2 A0)
    (by
      refine hv.congr' (e.mono fun n k => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      dsimp only
      rw [← av, ← k]; ring)
    (G √A)
  refine C.congr' (e.mono fun n k => ?_)
  simp only [k, av]

set_option maxHeartbeats 800000 in
/-- **Soft walls at every small fixed bare coupling**, unconditionally. -/
theorem soft_law : SoftLaw := by
  obtain ⟨Nc, L, q, Cp, CR, Cg, Ct, ls, p1, H⟩ := V.familyV crE_crit_a crF_c crF_lim crG_asy
  obtain ⟨l₀, l0, C', S⟩ := Scale.no_exceptional_scales
  refine ⟨min ls l₀, |C'|, lt_min p1 l0, fun g g0 hg b hb => ?_⟩
  have h1 := hg.le.trans (min_le_left _ _)
  have h2 := hg.le.trans (min_le_right _ _)
  have g4 : 0 < g / 4 := by positivity
  obtain ⟨r, r0, r1, r2, A⟩ := (S (g / 4) g4 (by linarith)).2 b hb
  have FL := flat_limit g4 hb r0 (Wall.zeta_tend (Gap.phi_transform g4 b) hb A.zeta)
  rw [show 4 * (g / 4) = g by ring] at FL
  obtain ⟨r', -, -, H⟩ := H g g0 h1 (2 * b - 8) (by
    have : (8 + (2 * b - 8)) / 2 = b := by ring
    unfold crit_rho; rw [this]; exact hb)
  obtain ⟨F, -, -, -, -, -, -, -, el, eν, er, ep, HF⟩ := H 12 (by norm_num)
  subst el
  obtain ⟨Q⟩ : Nonempty V.Prof := ⟨{ f := fun _ => 0, smooth := contDiff_const, nn := fun _ => le_rfl, le := fun _ => zero_le_one, cpt := HasCompactSupport.zero, Λ := 1, Λ1 := le_rfl }⟩
  obtain ⟨C₁, B, BN⟩ := HF Q
  have er' : F.r = r := strength_eq B BN (F := { F with Ct := C₁ }) hb eν ep.ge A.near.1
  have ra : Tendsto F.ra (𝓝[>] 0) (𝓝 F.r) := B.ra
  have zs : Third F.zs := B.zs
  -- a version that is nonnegative everywhere
  set Zs : ℝ → ℝ := fun a => max 0 (F.zs a / F.ra a) with hZ
  have pos : ∀ᶠ a in 𝓝[>] 0, 0 < F.zs a ∧ 0 < F.ra a := (sm_ev B).mono fun n ev => ⟨ev.2.2.2.2.1, by linarith [show 1 / 4 ≤ F.ra n from ev.2.2.1]⟩
  have eZ : ∀ᶠ a in 𝓝[>] 0, Zs a = F.zs a / F.ra a := pos.mono fun a h => max_eq_right (div_pos h.1 h.2).le
  have two : ∀ V : (Fin 4 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) V → HasCompactSupport V → (∀ y, 0 ≤ V y) →
    ∀ (a : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, StateK (phiSpin (F.l / 4) b) (potK (a n) (Zs (a n)) V) (σ n)) →
    ∀ J h u : (Fin 4 → ℝ) → ℝ, Continuous J → HasCompactSupport J → Continuous h → HasCompactSupport h → Solves V J u →
      Tendsto (fun n => ∫ φ, aver (a n) J φ * aver (a n) h φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * ∫ x, h x * u x)) := fun V sV cV V0 a σ a0 ha hσ J h u cJ kJ ch kh e => by
    have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
    obtain ⟨n₀, hn⟩ := eventually_atTop.1 (ha'.eventually eZ)
    rw [← er', ← tendsto_add_atTop_iff_nat n₀]
    exact soft_one hb eν ep.ge HF sV cV V0 (fun n => a0 _) ((tendsto_add_atTop_iff_nat n₀).2 ha) (σ := fun n => σ (n + n₀)) (fun n => by rw [← hn (n + n₀) (by omega)]; exact hσ _) cJ kJ ch kh e
  refine ⟨r, Zs, r0, ?_, FL, ⟨?_, fun V J sV cV V0 cJ kJ => ?_, fun V F _ sF cF => solves_classical sF cF, fun a m V m0 V0 => pot_exist g4 a m m0 V0, two, fun V sV cV V0 a σ a0 ha hσ J u cJ kJ e => ?_⟩⟩
  · rw [abs_le]
    have := le_abs_self C'
    have a0 := abs_nonneg C'
    constructor <;> nlinarith
  · obtain ⟨c, C, c0, hc⟩ := zs
    have rp : 0 < F.r := by rw [er']; exact r0
    refine ⟨c / (2 * F.r), |C| / (F.r / 2), by positivity, ?_⟩
    filter_upwards [hc, eZ, pos, ra.eventually (Ioo_mem_nhds (show F.r / 2 < F.r by linarith) (show F.r < 2 * F.r by linarith)), bxS_LL.eventually_ge_atTop 1] with a ⟨h1, h2⟩ h3 ⟨h4, h5⟩ ⟨h6, h7⟩ x1
    have eL : bx_LL a = Real.log (1 / a) := rfl
    rw [h3, ← eL]
    have y0 : 0 ≤ bx_LL a ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
    constructor
    · rw [div_mul_eq_mul_div]; gcongr
    · rw [div_mul_eq_mul_div]
      have : F.zs a ≤ |C| * bx_LL a ^ (1 / 3 : ℝ) := h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) y0)
      gcongr
  · obtain ⟨v, sv, hv, v0⟩ := lift_smooth sV cV 2
    obtain ⟨J', hJ'⟩ := lift_test ⟨⟨J, cJ⟩, kJ⟩
    have L : Lifted V J (S4.res v sv.continuous) J' := ⟨hv, hJ'⟩
    obtain ⟨G, hG, un⟩ := sph_sol (v := S4.res v sv.continuous) (v0 V0) J'
    refine ⟨_, flat_of L hG, fun u hu => ?_⟩
    obtain ⟨G', hG', uG⟩ := of_flat L cJ kJ sV.continuous cV hu
    rw [un G' hG'] at uG
    exact funext uG
  · have l0' : 0 < F.l := B.l0
    have z0 : ∀ n, 0 ≤ Zs (a n) := fun n => le_max_left _ _
    have tw := two V sV cV V0 a σ a0 ha hσ J J u cJ kJ cJ kJ e
    clear_value Zs
    exact soft_gauss (l := F.l) l0' hb r0 A.near.1 V0 a0 ha z0 hσ cJ kJ tw

end RealTime.Soft
