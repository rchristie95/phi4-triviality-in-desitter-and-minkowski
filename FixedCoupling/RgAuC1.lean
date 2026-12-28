import FixedCoupling.RgShDef
import FixedCoupling.RgShCl
import FixedCoupling.RgSh13
/-!
# Audit, reader 3: consistency of `sh_MainClaim`. Everything here has `bx_MainAt l b r cg` as a hypothesis; nothing here proves the Claim.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open scoped ContDiff
namespace Rg

/-! ## 1. The variance of the limit is positive -/
lemma auC_open : area.IsOpenPosMeasure := by unfold area; infer_instance

lemma auC_sq_pos {h : C(S4, ℝ)} (h0 : h ≠ 0) : 0 < ∫ p, h p ^ 2 ∂area := by
  have := auC_open
  have hn : ∃ p, h p ≠ 0 := by
    by_contra k; push Not at k; exact h0 (ContinuousMap.ext k)
  obtain ⟨p, hp⟩ := hn
  exact (h.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (HasCompactSupport.of_compactSpace _) (fun p => sq_nonneg _) (x := p) (pow_ne_zero 2 hp)

/-- `(h, (-∇²+M²)⁻¹ h) > 0`, and the supremum is that of a bounded set. -/
theorem auC_sobo_pos {M2 : ℝ} (hM : 0 < M2) {h : C(S4, ℝ)} (sm : bx_Smooth h) (h0 : h ≠ 0) : 0 < bx_sobo M2 h := by
  obtain ⟨H, cH, eH⟩ := sm
  have c2 : ContDiff ℝ 2 H := cH.of_le (by exact WithTop.coe_le_coe.2 le_top)
  set I := ∫ p, h p ^ 2 ∂area with hI
  have I0 : 0 < I := auC_sq_pos h0
  have dec : ∀ G : R5 → ℝ, ContDiff ℝ 2 G → ∫ p : S4, G p * (-sphLap G p + M2 * G p) ∂area = ∫ p : S4, G p * -sphLap G p ∂area + M2 * ∫ p : S4, G p ^ 2 ∂area := fun G hG => by
    have cG := c_sph hG
    have lG : Continuous fun p : S4 => sphLap G p := DSTriviality.S4.lap_cont hG
    rw [← integral_const_mul, ← int_ad (by fun_prop) (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun p => by ring)
  have bdd : BddAbove {v | ∃ F : R5 → ℝ, ContDiff ℝ 2 F ∧ v = 2 * ∫ p : S4, h p * F p ∂area - ∫ p : S4, F p * (-sphLap F p + M2 * F p) ∂area} := by
    refine ⟨I / M2, ?_⟩
    rintro v ⟨F, hF, rfl⟩
    have cF := c_sph hF
    have ch := h.continuous
    have p1 := lap_pos hF
    rw [dec F hF]
    have : 2 * ∫ p : S4, h p * F p ∂area ≤ ∫ p : S4, ((1 / M2) * h p ^ 2 + M2 * F p ^ 2) ∂area := by
      rw [← integral_const_mul]
      refine integral_mono (c_intg (by fun_prop)) (c_intg (by fun_prop)) fun p => ?_
      have : (1 / M2) * h p ^ 2 + M2 * F p ^ 2 - 2 * (h p * F p) = (1 / M2) * (h p - M2 * F p) ^ 2 := by field_simp; ring
      have q : 0 ≤ (1 / M2) * (h p - M2 * F p) ^ 2 := by positivity
      show 2 * (h p * F p) ≤ (1 / M2) * h p ^ 2 + M2 * F p ^ 2
      linarith
    rw [int_ad (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul] at this
    have e : I / M2 = 1 / M2 * I := by ring
    rw [e]; linarith
  set A := ∫ p : S4, H p * (-sphLap H p + M2 * H p) ∂area with hA
  have A0 : 0 ≤ A := by
    rw [hA, dec H c2]
    have := lap_pos c2
    have : 0 ≤ ∫ p : S4, H p ^ 2 ∂area := integral_nonneg fun p => sq_nonneg _
    positivity
  set ε := I / (A + 1) with hε
  have e0 : 0 < ε := by positivity
  have mem : 2 * (ε * I) - ε ^ 2 * A ∈ {v | ∃ F : R5 → ℝ, ContDiff ℝ 2 F ∧ v = 2 * ∫ p : S4, h p * F p ∂area - ∫ p : S4, F p * (-sphLap F p + M2 * F p) ∂area} := by
    refine ⟨fun x => ε * H x, contDiff_const.mul c2, ?_⟩
    congr 1
    · congr 1
      rw [hI, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun p => by simp only [eH]; ring)
    · rw [hA, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun p => by simp only [lap_smul c2]; ring)
  refine lt_of_lt_of_le ?_ (le_csSup bdd mem)
  have : ε * A ≤ I := by rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  nlinarith

/-- The massless case, on functions of mean zero. -/
theorem auC_sobo_pos0 {h : C(S4, ℝ)} (sm : bx_Smooth h) (m0 : ∫ p, h p ∂area = 0) (h0 : h ≠ 0) : 0 < bx_sobo 0 h := by
  obtain ⟨H, cH, eH⟩ := sm
  have c2 : ContDiff ℝ 2 H := cH.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have e : (fun p : S4 => h p) = fun p : S4 => H p := funext eH
  have m0' : ∫ p : S4, H p ∂area = 0 := by rw [← e]; exact m0
  have k := bx_sobo_invL c2 m0'
  obtain ⟨F, sF⟩ := solves_ex c2
  have nn : 0 ≤ invL (fun p : S4 => H p) fun p => H p := invL_nn sF
  have e' : bx_sobo 0 h = invL (fun p : S4 => H p) fun p => H p := by rw [← k]; exact congrArg (bx_sobo 0) e
  rw [e']
  refine lt_of_le_of_ne nn fun z => h0 ?_
  obtain ⟨c, hc⟩ := (inv_facts.2.2.2.2 H c2).1 z.symm
  have c0 : c = 0 := by
    simp only [hc, integral_const, smul_eq_mul] at m0'
    exact (mul_eq_zero.1 m0').resolve_left area_p.ne'
  ext p; rw [eH, hc, c0]; rfl

/-- Joint convergence gives the second moment of one average. -/
theorem auC_var {s : ℕ → bx_Sys} {c : ℕ → ℝ} {π : Measure ℝ} [IsProbabilityMeasure π] {r M2 : ℝ} {h : C(S4, ℝ)} (r0 : 0 ≤ r) (s0 : 0 ≤ bx_sobo M2 h)
    (J : bx_JLim s c π r M2 (fun _ : Fin 1 => h)) :
    (∀ᶠ n in atTop, Integrable (fun o => (s n).fld h o ^ 2) (s n).P) ∧ Tendsto (fun n => ∫ o, (s n).fld h o ^ 2 ∂(s n).P) atTop (𝓝 (r * bx_sobo M2 h)) := by
  obtain ⟨ν, m, J⟩ := J
  have J := J (fun x => x.2 0 ^ 2) (by fun_prop) ⟨1, 2, fun x => by
    have : |x.2 0| ≤ ‖x‖ := (norm_le_pi_norm x.2 0).trans (norm_snd_le x)
    rw [abs_pow, one_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2⟩
  refine ⟨J.1, ?_⟩
  have e : ∫ x : ℝ × (Fin 1 → ℝ), x.2 0 ^ 2 ∂π.prod (ν : Measure (Fin 1 → ℝ)) = r * bx_sobo M2 h := by
    have a1 : ∫ x : ℝ × (Fin 1 → ℝ), x.2 0 ^ 2 ∂π.prod (ν : Measure (Fin 1 → ℝ)) = ∫ y : Fin 1 → ℝ, y 0 ^ 2 ∂(ν : Measure (Fin 1 → ℝ)) := by
      have := integral_fun_snd (μ := π) (ν := (ν : Measure (Fin 1 → ℝ))) (fun y : Fin 1 → ℝ => y 0 ^ 2)
      simpa using this
    have m1 := m fun _ => 1
    simp only [Fin.sum_univ_one, one_mul] at m1
    have a2 : ∫ y : Fin 1 → ℝ, y 0 ^ 2 ∂(ν : Measure (Fin 1 → ℝ)) = ∫ y, y ^ 2 ∂(ν : Measure (Fin 1 → ℝ)).map fun x => x 0 :=
      (integral_map (μ := (ν : Measure (Fin 1 → ℝ))) (φ := fun x => x 0) (f := fun y : ℝ => y ^ 2) (measurable_pi_apply 0).aemeasurable (by fun_prop)).symm
    have v := variance_fun_id_gaussianReal (μ := 0) (v := (r * bx_sobo M2 h).toNNReal)
    rw [variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal] at v
    rw [a1, a2, m1, v]
    exact Real.coe_toNNReal _ (mul_nonneg r0 s0)
  rw [← e]; exact J.2

/-! ## 2. The hypothesis of `main` holds for the sequences of `mass` and `light` -/
section
variable {l b r cg : ℝ}

lemma auC_LL {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) : Tendsto (fun n => √(bx_LL (a n))) atTop atTop := by
  refine Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ?_)
  simp only [one_div]
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩)

theorem auC_hyp1 {M2 : ℝ} {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) {s : ℕ → bx_Sys} (h : bx_Case1 r M2 s) :
    ∀ᶠ n in atTop, (s n).S ≤ 1 * √(bx_LL (a n)) := by
  filter_upwards [h.1.eventually (gt_mem_nhds (lt_add_one _)), (auC_LL a0 ha).eventually_ge_atTop (r * bx_vv / M2 + 1)] with n h1 h2
  linarith

theorem auC_hyp3 {κ : ℝ} {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) {s : ℕ → bx_Sys} (h : bx_Case3 r cg κ a s) :
    ∀ᶠ n in atTop, (s n).S ≤ (bx_cκ cg κ + 1) * √(bx_LL (a n)) := by
  filter_upwards [h.1.eventually (gt_mem_nhds (lt_add_one _)), (auC_LL a0 ha).eventually_gt_atTop 0] with n h1 h2
  exact ((div_lt_iff₀ h2).1 h1).le

/-- All hypotheses of `main` hold together, for every `M² ∈ (0,2]`, and `S` tends to a POSITIVE number (so `S = 0` by a Lean convention is excluded). -/
theorem auC_fires1 (r0 : 0 < r) (H : bx_MainAt l b r cg) {M2 : ℝ} (h0 : 0 < M2) (h2 : M2 ≤ 2) (a : ℕ → ℝ) (a0 : ∀ n, 0 < a n) (a1 : ∀ n, a n ≤ 1) (ha : Tendsto a atTop (𝓝 0)) :
    ∃ (t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 ≤ t n) ∧ (∀ n, bx_IsSt l b (a n) (t n) (σ n)) ∧
      (∀ᶠ n in atTop, (bx_latSys (a n) (σ n)).S ≤ 1 * √(bx_LL (a n))) ∧ 0 < r * bx_vv / M2 ∧ bx_Case1 r M2 fun n => bx_latSys (a n) (σ n) := by
  obtain ⟨t, t0, h⟩ := H.mass M2 h0 h2 a a0 ha
  choose σ hσ using fun n => (H.exist (a n) (t n) (a0 n) (a1 n) (t0 n)).1
  have := bx_vv_pos
  exact ⟨t, σ, t0, hσ, auC_hyp1 a0 ha (h σ hσ), by positivity, h σ hσ⟩

theorem auC_fires3 (g0 : 0 < cg) (H : bx_MainAt l b r cg) (κ : ℝ) (a : ℕ → ℝ) (a0 : ∀ n, 0 < a n) (a1 : ∀ n, a n ≤ 1) (ha : Tendsto a atTop (𝓝 0)) :
    ∃ (t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 ≤ t n) ∧ (∀ n, bx_IsSt l b (a n) (t n) (σ n)) ∧
      (∀ᶠ n in atTop, (bx_latSys (a n) (σ n)).S ≤ (bx_cκ cg κ + 1) * √(bx_LL (a n))) ∧ 0 < bx_cκ cg κ ∧ bx_Case3 r cg κ a fun n => bx_latSys (a n) (σ n) := by
  obtain ⟨t, t0, h⟩ := H.light κ a a0 ha
  choose σ hσ using fun n => (H.exist (a n) (t n) (a0 n) (a1 n) (t0 n)).1
  exact ⟨t, σ, t0, hσ, auC_hyp3 a0 ha (h σ hσ), (bx_cκ_anti g0).2.2.2 κ, h σ hσ⟩

/-- `S` is an integral of an integrable function: it is never `0` by convention, for `a ≤ 1`. -/
theorem auC_S_int (H : bx_MainAt l b r cg) {a t : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (t0 : 0 ≤ t) {σ : ProbabilityMeasure (Site → ℝ)} (h : bx_IsSt l b a t σ) (f : C(S4, ℝ)) (m : ℕ) :
    Integrable (fun φ => |(bx_latSys a σ).fld f φ| ^ m) (bx_latSys a σ).P := by
  have := (((H.exist a t a0 a1 t0).2 σ h).2 f m).const_mul (|a ^ 3| ^ m)
  refine this.congr (ae_of_all _ fun φ => ?_)
  show |a ^ 3| ^ m * |sphField a f φ| ^ m = |a ^ 3 * sphField a f φ| ^ m
  rw [abs_mul, mul_pow]

/-- The intermediate case occurs too. It is not claimed in the text or in `sh_MainAt`; it follows from `mass` and `main`. -/
theorem auC_case2 (r0 : 0 < r) (g0 : 0 < cg) (H : bx_MainAt l b r cg) : ∃ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
    (∀ n, 0 ≤ t n) ∧ (∀ n, bx_IsSt l b (a n) (t n) (σ n)) ∧ bx_Case2 r a fun n => bx_latSys (a n) (σ n) := by
  have v0 := bx_vv_pos
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have e0 : ∀ n, 0 < e n := fun n => by positivity
  have e1 : ∀ n, e n ≤ 1 := fun n => by rw [he]; exact (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have eT : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have key : ∀ k : ℕ, ∃ (a t : ℝ) (σ : ProbabilityMeasure (Site → ℝ)), 0 < a ∧ a ≤ e k ∧ 0 ≤ t ∧ bx_IsSt l b a t σ ∧ (k : ℝ) * (r * bx_vv / 2) - 1 ≤ (bx_latSys a σ).S ∧
      (bx_latSys a σ).S ≤ e k * √(bx_LL a) := fun k => by
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    obtain ⟨t, σ, t0, hσ, -, -, c⟩ := auC_fires1 r0 H (M2 := 2 / ((k : ℝ) + 1)) (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith) e e0 e1 eT
    set B := r * bx_vv / (2 / ((k : ℝ) + 1)) with hB
    have eB : B = ((k : ℝ) + 1) * (r * bx_vv / 2) := by rw [hB]; field_simp
    have p : 0 < r * bx_vv / 2 := by positivity
    obtain ⟨n, h1, h2, h3, h4⟩ := ((c.1.eventually (lt_mem_nhds (sub_one_lt B))).and ((c.1.eventually (gt_mem_nhds (lt_add_one B))).and
      ((eT.eventually (ge_mem_nhds (e0 k))).and ((auC_LL e0 eT).eventually_ge_atTop ((B + 1) / e k))))).exists
    refine ⟨e n, t n, σ n, e0 n, h3, t0 n, hσ n, ?_, ?_⟩
    · refine le_trans ?_ h1.le
      rw [eB]; nlinarith
    · rw [div_le_iff₀ (e0 k)] at h4
      linarith
  choose a t σ a0 ae t0 hσ lo up using key
  have aT : Tendsto a atTop (𝓝 0) := squeeze_zero (fun n => (a0 n).le) ae eT
  have LT := auC_LL a0 aT
  have ST : Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop atTop := by
    refine tendsto_atTop_mono lo ?_
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).atTop_add tendsto_const_nhds
  have S0 : Tendsto (fun n => (bx_latSys (a n) (σ n)).S / √(bx_LL (a n))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ eT
    · filter_upwards [ST.eventually_ge_atTop 0] with n h using div_nonneg h (Real.sqrt_nonneg _)
    · filter_upwards [LT.eventually_gt_atTop 0] with n h
      rw [div_le_iff₀ h]; exact up n
  obtain ⟨j, hj, c⟩ := H.main a t σ 1 a0 aT t0 hσ (by
    filter_upwards with n
    exact (up n).trans (mul_le_mul_of_nonneg_right (e1 n) (Real.sqrt_nonneg _))) id strictMono_id
  have hj' := hj.tendsto_atTop
  refine ⟨a ∘ j, t ∘ j, σ ∘ j, fun n => a0 _, aT.comp hj', fun n => t0 _, fun n => hσ _, ?_⟩
  rcases c with ⟨M2, _, _, c⟩ | c | ⟨κ, c⟩
  · exact absurd c.1 (not_tendsto_nhds_of_tendsto_atTop (ST.comp hj') _)
  · exact c
  · exact absurd (tendsto_nhds_unique c.1 (S0.comp hj')) ((bx_cκ_anti g0).2.2.2 κ).ne'


end

/-! ## 3. The quartic law: moments, not Gaussian; the claim determines `cg` -/
/-- `∫ y^m d(quartP κ)`. -/
noncomputable def auC_m (κ : ℝ) (m : ℕ) : ℝ := ∫ y, y ^ m ∂quartP κ

lemma auC_int (κ : ℝ) (m : ℕ) : Integrable fun y : ℝ => y ^ m * quartL κ y := by
  rw [quartL_q]; exact lat_c_int I4_pos _ m

lemma auC_Z (κ : ℝ) : 0 < ∫ y, quartL κ y := by
  have h : Integrable (quartL κ) := by simpa using auC_int κ 0
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 0) (by unfold quartL; fun_prop) h (fun y => (Real.exp_pos _).le) (Real.exp_pos _).ne'

lemma auC_m_eq (κ : ℝ) (m : ℕ) : auC_m κ m = (∫ y, y ^ m * quartL κ y) / ∫ y, quartL κ y := muL_int κ _

/-- `⟨y⁴⟩ + κ⟨y²⟩ = 1/𝗏`, `⟨y⁶⟩ + κ⟨y⁴⟩ = 3⟨y²⟩/𝗏`. -/
lemma auC_ibp (κ : ℝ) (m : ℕ) : bx_vv * (auC_m κ (m + 4) + κ * auC_m κ (m + 2)) = (m + 1) * auC_m κ m := by
  have d : ∀ y : ℝ, HasDerivAt (fun y => y ^ (m + 1) * quartL κ y) ((m + 1) * (y ^ m * quartL κ y) - bx_vv * (y ^ (m + 4) * quartL κ y + κ * (y ^ (m + 2) * quartL κ y))) y := fun y => by
    have q : HasDerivAt (quartL κ) (-(bx_vv * (y ^ 3 + κ * y)) * quartL κ y) y := by
      have h := ((((hasDerivAt_pow 4 y).div_const 4).add (((hasDerivAt_pow 2 y).const_mul κ).div_const 2)).const_mul (-bx_vv)).exp
      have e : quartL κ = fun y => Real.exp (-bx_vv * (y ^ 4 / 4 + κ * y ^ 2 / 2)) := by
        ext z; unfold quartL bx_vv; congr 1; ring
      rw [e]
      refine h.congr_deriv ?_
      simp only [Pi.add_apply]; push_cast; ring
    refine ((hasDerivAt_pow (m + 1) y).mul q).congr_deriv ?_
    push_cast; ring
  have i1 := auC_int κ (m + 1)
  have i0 := auC_int κ m
  have i4 := auC_int κ (m + 4)
  have i2 := auC_int κ (m + 2)
  have z := integral_eq_zero_of_hasDerivAt_of_integrable d ((i0.const_mul _).sub ((i4.add (i2.const_mul κ)).const_mul _)) i1
  have z1 : ∫ y, (y ^ (m + 4) * quartL κ y + κ * (y ^ (m + 2) * quartL κ y)) = (∫ y, y ^ (m + 4) * quartL κ y) + κ * ∫ y, y ^ (m + 2) * quartL κ y := by
    rw [← integral_const_mul]; exact integral_add i4 (i2.const_mul κ)
  have z2 := integral_sub (i0.const_mul ((m : ℝ) + 1)) ((i4.add (i2.const_mul κ)).const_mul bx_vv)
  have z := z2.symm.trans z
  rw [integral_const_mul, integral_const_mul] at z
  have z : ((m : ℝ) + 1) * (∫ y, y ^ m * quartL κ y) - bx_vv * ∫ y, (y ^ (m + 4) * quartL κ y + κ * (y ^ (m + 2) * quartL κ y)) = 0 := z
  rw [z1] at z
  have Z := auC_Z κ
  rw [auC_m_eq, auC_m_eq, auC_m_eq]
  field_simp
  linarith

lemma auC_m0 (κ : ℝ) : auC_m κ 0 = 1 := by
  rw [auC_m_eq]; simp only [pow_zero, one_mul]; exact div_self (auC_Z κ).ne'

lemma auC_m2_pos (κ : ℝ) : 0 < auC_m κ 2 := by
  rw [auC_m_eq]
  refine div_pos (integral_pos_of_integrable_nonneg_ne_zero (x := 1) (by unfold quartL; fun_prop) (auC_int κ 2) (fun y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) ?_) (auC_Z κ)
  rw [one_pow, one_mul]; exact (Real.exp_pos _).ne'

/-- Strict Cauchy-Schwarz. -/
lemma auC_cs (κ : ℝ) : auC_m κ 4 ^ 2 < auC_m κ 2 * auC_m κ 6 := by
  have p2 := auC_m2_pos κ
  set a := auC_m κ 2 with ha
  set b := auC_m κ 4 with hb
  have i2 := auC_int κ 2
  have i4 := auC_int κ 4
  have i6 := auC_int κ 6
  have e : (fun y : ℝ => y ^ 2 * (a * y ^ 2 - b) ^ 2 * quartL κ y) = fun y => (a ^ 2 * (y ^ 6 * quartL κ y) - 2 * a * b * (y ^ 4 * quartL κ y)) + b ^ 2 * (y ^ 2 * quartL κ y) := by ext y; ring
  have I : Integrable fun y : ℝ => y ^ 2 * (a * y ^ 2 - b) ^ 2 * quartL κ y := by
    rw [e]; exact ((i6.const_mul _).sub (i4.const_mul _)).add (i2.const_mul _)
  have ex : ∃ x : ℝ, x ^ 2 * (a * x ^ 2 - b) ^ 2 ≠ 0 := by
    by_contra k; push Not at k
    have k1 := k 1; have k2 := k 2
    have h1 : a - b = 0 := by nlinarith [sq_nonneg (a - b)]
    have h2 : a * 4 - b = 0 := by nlinarith [sq_nonneg (a * 4 - b)]
    linarith
  obtain ⟨x, hx⟩ := ex
  have P : 0 < ∫ y : ℝ, y ^ 2 * (a * y ^ 2 - b) ^ 2 * quartL κ y :=
    integral_pos_of_integrable_nonneg_ne_zero (x := x) (by unfold quartL; fun_prop) I (fun y => mul_nonneg (by positivity) (Real.exp_pos _).le) (mul_ne_zero hx (Real.exp_pos _).ne')
  have z1 := integral_add ((i6.const_mul (a ^ 2)).sub (i4.const_mul (2 * a * b))) (i2.const_mul (b ^ 2))
  have z2 := integral_sub (i6.const_mul (a ^ 2)) (i4.const_mul (2 * a * b))
  rw [integral_const_mul, integral_const_mul] at z2
  have z3 : ∫ y : ℝ, y ^ 2 * (a * y ^ 2 - b) ^ 2 * quartL κ y = _ := (congrArg (fun f : ℝ → ℝ => ∫ y, f y) e).trans (z1.trans (congrArg₂ (· + ·) z2 (integral_const_mul _ _)))
  rw [z3] at P
  have Z := auC_Z κ
  have q : ∀ m, ∫ y, y ^ m * quartL κ y = auC_m κ m * ∫ y, quartL κ y := fun m => by rw [auC_m_eq, div_mul_cancel₀ _ Z.ne']
  rw [q, q, q, ← ha, ← hb] at P
  have P' : 0 < (a * (a * auC_m κ 6 - b ^ 2)) * ∫ y, quartL κ y := by nlinarith
  have := (pos_iff_pos_of_mul_pos ((mul_pos_iff_of_pos_right Z).1 P')).1 p2
  linarith

/-- The law of the light window is not Gaussian, for any `κ`. -/
theorem auC_not_gauss (κ : ℝ) (v : NNReal) : quartP κ ≠ gaussianReal 0 v := fun h => by
  have g : ∀ m, auC_m κ m = ∫ y, y ^ m ∂gaussianReal 0 v := fun m => by unfold auC_m; rw [h]
  have sc : ∀ m : ℕ, ∫ y, y ^ m ∂gaussianReal 0 v = √v ^ m * ∫ y, y ^ m ∂gaussianReal 0 1 := fun m => by
    have := gaussianReal_map_const_mul (μ := 0) (v := 1) (√v)
    have e : (NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _)) * 1 = v := by
      ext; simp
    rw [mul_zero, e] at this
    rw [← this, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [mul_pow])
  have g2 := sh1_gm 1
  have g4 := sh1_gm 2
  have g6 := sh1_gm 3
  norm_num [Finset.prod_range_succ] at g2 g4 g6
  have m2 : auC_m κ 2 = √v ^ 2 := by rw [g, sc]; norm_num [g2]
  have m4 : auC_m κ 4 = √v ^ 4 * 3 := by rw [g, sc]; norm_num [g4]
  have m6 : auC_m κ 6 = √v ^ 6 * 15 := by rw [g, sc]; norm_num [g6]
  have a := auC_ibp κ 0
  have b := auC_ibp κ 2
  have p := auC_m2_pos κ
  have v0 := bx_vv_pos
  norm_num [auC_m0] at a b
  rw [m2] at p
  rw [m4, m2] at a
  rw [m6, m4, m2] at b
  have : bx_vv * (6 * √v ^ 6) = 0 := by linear_combination b - 3 * √v ^ 2 * a
  have : 0 < bx_vv * (6 * (√(v : ℝ) ^ 2) ^ 3) := by positivity
  nlinarith

/-- Convergence of the moments of the average, from case 3. -/
lemma auC_mom {r cg κ : ℝ} {a : ℕ → ℝ} {s : ℕ → bx_Sys} (h : bx_Case3 r cg κ a s) (m : ℕ) :
    Tendsto (fun n => ∫ o, ((cg / bx_LL (a n)) ^ (1 / 4 : ℝ) / bx_vv * (s n).fld 1 o) ^ m ∂(s n).P) atTop (𝓝 (auC_m κ m)) := by
  obtain ⟨ν, -, J⟩ := h.2 0 (fun _ => 0) (fun i => i.elim0)
  have J := (J (fun x => x.1 ^ m) (by fun_prop) ⟨1, m, fun x => by
    rw [abs_pow, one_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [norm_fst_le x, Real.norm_eq_abs x.1]) m⟩).2
  have e := integral_fun_fst (μ := quartP κ) (ν := (ν : Measure (Fin 0 → ℝ))) (fun y : ℝ => y ^ m)
  rw [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at e
  rw [e] at J
  exact J

/-- **`cg` is determined**: the light window cannot have the laws of the claim for two values of `cg`. -/
theorem auC_cg_unique {l b r cg r' cg' : ℝ} (g0 : 0 < cg) (H : bx_MainAt l b r cg) (g0' : 0 < cg') (H' : bx_MainAt l b r' cg') : cg' = cg := by
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have e0 : ∀ n, 0 < e n := fun n => by positivity
  have e1 : ∀ n, e n ≤ 1 := fun n => by rw [he]; exact (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have eT : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨t, σ, t0, hσ, hS, c0, c⟩ := auC_fires3 g0 H 0 e e0 e1 eT
  obtain ⟨j, hj, c'⟩ := H'.main e t σ _ e0 eT t0 hσ hS id strictMono_id
  have hj' := hj.tendsto_atTop
  have L := auC_LL e0 eT
  have R := c.1.comp hj'
  rcases c' with ⟨M2, _, _, c'⟩ | c' | ⟨κ, c'⟩
  · exact absurd (tendsto_nhds_unique R (c'.1.div_atTop (L.comp hj'))) c0.ne'
  · exact absurd (tendsto_nhds_unique R c'.2.1) c0.ne'
  set q := (cg' / cg) ^ (1 / 4 : ℝ) with hq
  have q0 : 0 < q := by positivity
  have M : ∀ m, auC_m κ m = q ^ m * auC_m 0 m := fun m => by
    refine tendsto_nhds_unique (auC_mom c' m) ((((auC_mom c m).comp hj').const_mul (q ^ m)).congr' ?_)
    filter_upwards [hj'.eventually (L.eventually_gt_atTop 0)] with n hn
    have hn : 0 < bx_LL (e (j n)) := Real.sqrt_pos.1 hn
    have k : (cg' / bx_LL (e (j n))) ^ (1 / 4 : ℝ) = q * (cg / bx_LL (e (j n))) ^ (1 / 4 : ℝ) := by
      rw [hq, ← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
    simp only [Function.comp_apply, id]
    rw [k, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun o => by simp only; ring)
  have a := auC_ibp 0 0
  have b := auC_ibp 0 2
  have a' := auC_ibp κ 0
  have b' := auC_ibp κ 2
  have cs := auC_cs 0
  have v0 := bx_vv_pos
  norm_num [auC_m0] at a b a' b'
  rw [M 4, M 2] at a'
  rw [M 6, M 4, M 2] at b'
  set x := auC_m 0 2
  set y := auC_m 0 4
  set z := auC_m 0 6
  have h1 : (q ^ 4 - 1) * y + κ * q ^ 2 * x = 0 := by
    have : bx_vv * ((q ^ 4 - 1) * y + κ * q ^ 2 * x) = 0 := by linear_combination a' - a
    exact (mul_eq_zero.1 this).resolve_left v0.ne'
  have h2 : (q ^ 4 - 1) * z + κ * q ^ 2 * y = 0 := by
    have : bx_vv * q ^ 2 * ((q ^ 4 - 1) * z + κ * q ^ 2 * y) = 0 := by linear_combination b' - q ^ 2 * b
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have h3 : (q ^ 4 - 1) * (y ^ 2 - x * z) = 0 := by linear_combination y * h1 - x * h2
  have h4 : q ^ 4 = 1 := by
    have := (mul_eq_zero.1 h3).resolve_right (by linarith)
    linarith
  have h5 : q ^ 4 = cg' / cg := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [h5, div_eq_one_iff_eq g0.ne'] at h4
  exact h4

/-- The laws in cases 1 to 3 are not degenerate: the variance of every average is positive. -/
theorem auC_nondeg {r cg : ℝ} (r0 : 0 < r) {a : ℕ → ℝ} {s : ℕ → bx_Sys} {h : C(S4, ℝ)} (sm : bx_Smooth h) (h0 : h ≠ 0) :
    (∀ M2, 0 < M2 → bx_Case1 r M2 s → ∃ v, 0 < v ∧ Tendsto (fun n => ∫ o, (s n).fld h o ^ 2 ∂(s n).P) atTop (𝓝 v)) ∧
    (∫ p, h p ∂area = 0 → (bx_Case2 r a s ∨ ∃ κ, bx_Case3 r cg κ a s) → ∃ v, 0 < v ∧ Tendsto (fun n => ∫ o, (s n).fld h o ^ 2 ∂(s n).P) atTop (𝓝 v)) := by
  refine ⟨fun M2 hM c => ?_, fun m0 c => ?_⟩
  · have p := auC_sobo_pos hM sm h0
    exact ⟨_, mul_pos r0 p, (auC_var r0.le p.le (c.2 1 (fun _ => h) fun _ => sm)).2⟩
  · have p := auC_sobo_pos0 sm m0 h0
    refine ⟨_, mul_pos r0 p, ?_⟩
    rcases c with c | ⟨κ, c⟩
    · exact (auC_var r0.le p.le (c.2.2 1 (fun _ => h) fun _ => ⟨sm, m0⟩)).2
    · have := bx_quartP_prob κ
      exact (auC_var r0.le p.le (c.2 1 (fun _ => h) fun _ => ⟨sm, m0⟩)).2
end Rg
