module

public import DSTriviality.SphFlat

/-!
# The sphere with a heavier field: the statements of `StatementSphere2.lean` hold

`heavy_phi_site`, `heavy_phi_bond`, `heavy_ising`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom
open DSTriviality.Current (Z4 zb mem_zb zb_mono zb_top nrm nrm_le le_nrm Conf chiB zb_card)
open DSTriviality.Phi4 (Cfg)

namespace FlatTriviality

/-- The couplings are at most those of `ℤ⁴`. -/
def LeS (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ J a M2, 0 ≤ J → 2 ≤ M2 → Below J.toNNReal (K J a M2) fun _ => True

/-- The mass term is at most `J T (1 + 2A)²/((u₃ + s)(v₃ + s))`, for `u = v` and neighbours above the plane `x₃ = -s`. -/
def MassS (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ (J a M2 T A : ℝ) (s : ℤ), 0 ≤ J → 0 < a → 2 ≤ M2 → M2 ≤ 2 + T → 0 ≤ s → a * s ≤ A → ∀ u v : Z4, 0 < u 3 + s → 0 < v 3 + s →
  fl J.toNNReal u v - K J a M2 u v ≤ if nrm (u - v) ≤ 1 then J * (T * (1 + 2 * A) ^ 2) / (((u 3 + s : ℤ) : ℝ) * ((v 3 + s : ℤ) : ℝ)) else 0

/-- The weight of the average, in the unit `√S`. -/
noncomputable def WS (S a : ℝ) (h : C(S4, ℝ)) (x : Z4) : ℝ := 1 / √S * (cf a x ^ 3 * h (stereo fun i => a * x i))

lemma sphT_ser (μ : ProbabilityMeasure (Site → ℝ)) (a : ℝ) (h : C(S4, ℝ)) : sphT μ a h = ser (WS (NS μ a) a h) := by
  ext φ
  unfold sphT ser WS sphField
  rw [div_eq_mul_one_div, mul_comm, ← tsum_mul_left]
  exact tsum_congr fun x => by unfold cf NS sphField; ring

lemma sphField_ser (a : ℝ) (h : C(S4, ℝ)) : sphField a h = ser fun x => cf a x ^ 3 * h (stereo fun i => a * x i) := rfl

lemma h_bd (h : C(S4, ℝ)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p, |h p| ≤ B := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
  exact ⟨M, (norm_nonneg _).trans (hM (stereo 0) (Set.mem_univ _)), fun p => hM p (Set.mem_univ _)⟩

lemma cf_sum {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) : Summable fun x : Z4 => cf a x ^ 3 := by simp only [cf_Om]; exact Current.Om_summable ha h1

/-- Linear combinations. -/
noncomputable def comb {k : ℕ} (c : Fin k → ℝ) (h : Fin k → C(S4, ℝ)) : C(S4, ℝ) := ⟨fun p => ∑ i, c i * h i p, by fun_prop⟩

lemma comb_ser {k : ℕ} (c : Fin k → ℝ) (h : Fin k → C(S4, ℝ)) (S a : ℝ) {φ : Cfg} (s : ∀ i, Summable fun x => WS S a (h i) x * φ x) :
    ser (WS S a (comb c h)) φ = ∑ i, c i * ser (WS S a (h i)) φ := by
  unfold ser
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun i _ => (s i).mul_left (c i)]
  refine tsum_congr fun x => ?_
  unfold WS comb
  simp only [ContinuousMap.coe_mk, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- What the proof uses, for laws `ρ n` that may change with `n`. -/
structure SeqG (ρ ρ' : ℕ → Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) (J a M2 : ℕ → ℝ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop where
  good : ∀ n, Good (ρ n) (ρ' n)
  J0 : ∀ n, 0 ≤ J n
  pos : ∀ n, 0 < a n
  lim : Tendsto a atTop (𝓝 0)
  mass : ∀ n, 2 ≤ M2 n
  flat : ∀ n, State (ρ n) (J n) (μ n)
  heavy : ∀ n, StateK (ρ n) (K (J n) (a n) (M2 n)) (σ n)
  est : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ (w : Z4 → ℝ) (A : ℝ) (m : ℕ), 0 ≤ A → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ A * cf (a n) x ^ 3) →
      ∫ σ, lin (zb m) w σ ^ 2 ∂(μ n : Measure Cfg) ≤ A ^ 2 * NS (μ n) (a n) ∧
      3 * (∫ σ, lin (zb m) w σ ^ 2 ∂(μ n : Measure Cfg)) ^ 2 - ∫ σ, lin (zb m) w σ ^ 4 ∂(μ n : Measure Cfg) ≤ A ^ 4 * (e n * NS (μ n) (a n) ^ 2)
  up : ∀ᶠ n in atTop, 0 < NS (μ n) (a n)

section main
variable {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (gs : GoodS ρ ρ') {K : ℝ → ℝ → ℝ → Site → Site → ℝ} (hK : LeS K)

include g in
lemma lim_of_flat {J : ℝ} (J0 : 0 ≤ J) {μ : ProbabilityMeasure (Site → ℝ)} (h : State ρ J μ) : IsLim g.nice.law (fl J.toNNReal) (fun _ => True) μ := by
  obtain ⟨m, hm, st⟩ := h
  exact ⟨_, exh_cube hm, (lim_iff g.nice g.same).2 fun F => by simpa only [flat_K ρ J0] using st F⟩

include g in
lemma lim_of_heavy {k : Site → Site → ℝ} {σ : ProbabilityMeasure (Site → ℝ)} (h : StateK ρ k σ) : IsLim g.nice.law k (fun _ => True) σ := by
  obtain ⟨m, hm, st⟩ := h
  exact ⟨_, exh_cube hm, (lim_iff g.nice g.same).2 st⟩

include g hK in
lemma heavy_l2 {J a M2 : ℝ} {σ : ProbabilityMeasure (Site → ℝ)} (hJ : 0 ≤ J) (a0 : 0 < a) (a1 : a ≤ 1) (hM2 : 2 ≤ M2) (h : StateK ρ (K J a M2) σ) (S : ℝ) (f : C(S4, ℝ)) :
    L2sum (σ : Measure Cfg) (WS S a f) ∧ L2sum (σ : Measure Cfg) fun x => cf a x ^ 3 * f (stereo fun i => a * x i) := by
  obtain ⟨M, hM⟩ := g.bdd J.toNNReal
  obtain ⟨B, B0, hB⟩ := h_bd f
  have s : Summable fun x : Z4 => cf a x ^ 3 * f (stereo fun i => a * x i) := Summable.of_norm_bounded ((cf_sum a0 a1).mul_right B) fun x => by
    have := pow_pos (cf_pos a x) 3
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos this]
    exact mul_le_mul_of_nonneg_left (hB _) this.le
  have t := lim_two g.nice (hK J a M2 hJ hM2) hM (lim_of_heavy g h)
  exact ⟨l2sum t (s.mul_left _), l2sum t s⟩

include hK in
/-- The general theorem for one function on the sphere. -/
theorem near_s {ρ ρ' : ℕ → Measure ℝ} {J a M2 : ℕ → ℝ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqG ρ ρ' K J a M2 μ σ) (h : C(S4, ℝ)) :
    (∀ᶠ n in atTop, L2sum (σ n : Measure Cfg) (WS (NS (μ n) (a n)) (a n) h)) ∧
    (∃ C, ∀ᶠ n in atTop, ∫ φ, sphT (μ n) (a n) h φ ^ 2 ∂(σ n : Measure Cfg) ≤ C) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * sphT (μ n) (a n) h φ : ℝ) * Complex.I) ∂(σ n : Measure Cfg)
      - (Real.exp (-(∫ φ, sphT (μ n) (a n) h φ ^ 2 ∂(σ n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  have N := fun n => (s.good n).nice
  have J0 := s.J0
  choose M hM using fun n => (s.good n).bdd (J n).toNNReal
  obtain ⟨B, B0, hB⟩ := h_bd h
  obtain ⟨e, he, ev⟩ := s.est
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((ev.and (s.lim.eventually_le_const one_pos)).and s.up)
  have G := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  have S0 : ∀ n, 0 < NS (μ (n + n₀)) (a (n + n₀)) := fun n => (G n).2
  obtain ⟨c1, c2, c3⟩ := tail_core_seq (ρ := fun n => ρ' (n + n₀)) (J := fun n => (J (n + n₀)).toNNReal) (k := fun n => K (J (n + n₀)) (a (n + n₀)) (M2 (n + n₀))) (M := fun n => M (n + n₀)) (ν := fun n => σ (n + n₀)) (μ := fun n => μ (n + n₀)) (fun n => N (n + n₀))
    (fun n => hK _ _ _ (J0 _) (s.mass _)) (fun n => hM _) (fun n => lim_of_heavy (s.good _) (s.heavy _)) (fun n => lim_of_flat (s.good _) (J0 _) (s.flat _))
    (R := fun n x => 1 / √(NS (μ (n + n₀)) (a (n + n₀))) * cf (a (n + n₀)) x ^ 3) (W := fun n => WS (NS (μ (n + n₀)) (a (n + n₀))) (a (n + n₀)) h)
    (fun n => (cf_sum (s.pos _) (G n).1.2).mul_left _) (he.comp (tendsto_add_atTop_nat n₀)) (fun n w A m A0 w0 wA => by
      have S := S0 n
      set q := NS (μ (n + n₀)) (a (n + n₀)) with hq
      obtain ⟨b1, b2⟩ := (G n).1.1 w (A * (1 / √q)) m (by positivity) w0 fun x => (wA x).trans (le_of_eq (by ring))
      have s2 : (1 / √q) ^ 2 * q = 1 := by rw [div_pow, one_pow, Real.sq_sqrt S.le]; field_simp
      refine ⟨b1.trans (le_of_eq ?_), b2.trans (le_of_eq ?_)⟩
      · rw [mul_pow, mul_assoc, s2, mul_one]
      · calc _ = A ^ 4 * e (n + n₀) * ((1 / √q) ^ 2 * q) ^ 2 := by ring
          _ = _ := by rw [s2]; simp) B0 (fun n x => by
      have := pow_pos (cf_pos (a (n + n₀)) x) 3
      unfold WS
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / √(NS (μ (n + n₀)) (a (n + n₀)))), abs_of_pos this]
      calc _ ≤ 1 / √(NS (μ (n + n₀)) (a (n + n₀))) * (cf (a (n + n₀)) x ^ 3 * B) := by gcongr; exact hB _
        _ = _ := by ring)
  refine ⟨eventually_atTop.2 ⟨n₀, fun m hm => ?_⟩, ⟨4 * B ^ 2, eventually_atTop.2 ⟨n₀, fun m hm => ?_⟩⟩, fun u => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm; exact c1 n
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm; rw [sphT_ser]; exact c2 n
  · rw [← tendsto_add_atTop_iff_nat n₀]
    simp only [sphT_ser]; exact c3 u

include g gs in
/-- The case of one law. -/
lemma seq_fix {J : ℝ} {a M2 : ℕ → ℝ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqS ρ K J a M2 μ σ) : SeqG (fun _ => ρ) (fun _ => ρ') K (fun _ => J) a M2 μ σ where
  good _ := g
  J0 _ := s.crit.1.1.le
  pos := s.pos
  lim := s.lim
  mass := s.mass
  flat := s.flat
  heavy := s.heavy
  est := gs.flat J a μ s.crit s.pos s.lim s.flat
  up := by
    obtain ⟨C, C0, up⟩ := gs.up
    exact (s.lim.eventually_le_const one_pos).mono fun n a1 => (up J _ _ s.crit (s.pos _) a1 (s.flat _)).1

set_option maxHeartbeats 2000000 in
include hK in
/-- Bounded variances, and characteristic functions close to those of normal laws. -/
theorem near_all {ρ ρ' : ℕ → Measure ℝ} {J a M2 : ℕ → ℝ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqG ρ ρ' K J a M2 μ σ) (h : C(S4, ℝ)) :
    (∃ C : ℝ, ∀ᶠ n in atTop, ∫ φ, sphT (μ n) (a n) h φ ^ 2 ∂(σ n : Measure (Site → ℝ)) ≤ C) ∧
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * sphT (μ n) (a n) h φ) ∂(σ n : Measure (Site → ℝ))
      - Real.exp (-(∫ φ, sphT (μ n) (a n) h φ ^ 2 ∂(σ n : Measure (Site → ℝ))) / 2)) atTop (𝓝 0) := by
  obtain ⟨-, b, c⟩ := near_s hK s h
  refine ⟨b, (c 1).congr fun n => ?_⟩
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [one_mul, mul_comm]
  · rw [one_pow, mul_one]

include g gs hK in
theorem heavy_near : HeavyNear ρ K := fun _ _ _ _ _ s h => near_all hK (seq_fix g gs s) h

include hK in
/-- Limits are Gaussian, and lower bounds for the variances hold for the limit. -/
theorem gauss_s {ρ ρ' : ℕ → Measure ℝ} {J a M2 : ℕ → ℝ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqG ρ ρ' K J a M2 μ σ) {k : ℕ} {h : Fin k → C(S4, ℝ)}
    {ν : ProbabilityMeasure (Fin k → ℝ)} (lim : ToLawS a μ σ h ν) (c : Fin k → ℝ) : ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v ∧
      ∀ c₀ : ℝ, (∀ᶠ n in atTop, c₀ ≤ ∫ φ, sphT (μ n) (a n) (comb c h) φ ^ 2 ∂(σ n : Measure Cfg)) → c₀ ≤ v := by
  obtain ⟨-, ⟨C, hC⟩, b⟩ := near_s hK s (comb c h)
  have L := eventually_all.2 fun i => (near_s hK s (h i)).1
  set V : ℕ → ℝ := fun n => ∫ φ, sphT (μ n) (a n) (comb c h) φ ^ 2 ∂(σ n : Measure Cfg) with hV
  have Vb : ∀ᶠ n in atTop, V n ∈ Set.Icc 0 C := hC.mono fun n h => ⟨integral_nonneg fun _ => sq_nonneg _, h⟩
  obtain ⟨v, hv, φ, hφ, Lv⟩ := isCompact_Icc.tendsto_subseq' Vb.frequently
  refine ⟨v.toNNReal, ?_, fun c₀ h => by rw [Real.coe_toNNReal v hv.1]; exact ge_of_tendsto Lv (hφ.tendsto_atTop.eventually h)⟩
  have mc : Measurable fun x : Fin k → ℝ => ∑ i, c i * x i := by fun_prop
  have : IsProbabilityMeasure ((ν : Measure (Fin k → ℝ)).map fun x => ∑ i, c i * x i) := (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun ?_
  ext u
  rw [charFun_gaussianReal, charFun_apply_real, integral_map mc.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  let E : BoundedContinuousFunction (Fin k → ℝ) ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I)) (by fun_prop) 1 fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have l1 := (lim E).comp hφ.tendsto_atTop
  have l2 := (b u).comp hφ.tendsto_atTop
  have l3 : Tendsto (fun m => (Real.exp (-V (φ m) * u ^ 2 / 2) : ℂ)) atTop (𝓝 (Real.exp (-v * u ^ 2 / 2) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((Lv.neg.mul_const _).div_const 2))
  have l4 := l2.add l3
  rw [zero_add] at l4
  have e := tendsto_nhds_unique l1 (l4.congr' ?_)
  · have e' : ∫ x, Complex.exp ((u : ℂ) * ((∑ i, c i * x i : ℝ) : ℂ) * Complex.I) ∂(ν : Measure (Fin k → ℝ)) = (Real.exp (-v * u ^ 2 / 2) : ℂ) := by
      rw [← e]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change _ = Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I)
      push_cast; rfl
    rw [e', Real.coe_toNNReal v hv.1]
    push_cast; congr 1; ring
  · filter_upwards [hφ.tendsto_atTop.eventually L] with m hm
    simp only [Function.comp_apply]
    change _ - (Real.exp (-V (φ m) * u ^ 2 / 2) : ℂ) + _ = _
    rw [sub_add_cancel]
    refine integral_congr_ae ((ae_all_iff.2 fun i => (hm i).sum).mono fun τ hτ => ?_)
    change _ = Complex.exp ((u * ∑ i, c i * sphT (μ (φ m)) (a (φ m)) (h i) τ : ℝ) * Complex.I)
    simp only [sphT_ser]
    rw [← comb_ser c h _ _ hτ]

include g gs hK in
theorem heavy_gauss : HeavyGauss ρ K := fun _ _ _ _ _ s _ _ _ lim c => (gauss_s hK (seq_fix g gs s) lim c).imp fun _ h => h.1

include hK in
/-- Limits along subsequences exist. -/
theorem exist_all {ρ ρ' : ℕ → Measure ℝ} {J a M2 : ℕ → ℝ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqG ρ ρ' K J a M2 μ σ) {k : ℕ} (h : Fin k → C(S4, ℝ)) :
    ∃ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono s ∧ ToLawS (fun n => a (s n)) (fun n => μ (s n)) (fun n => σ (s n)) h ν := by
  choose C hC using fun i => (near_s hK s (h i)).2.1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((eventually_all.2 fun i => (near_s hK s (h i)).1).and (eventually_all.2 hC))
  have G := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  set X : ℕ → Cfg → Fin k → ℝ := fun n φ i => sphT (μ (n + n₀)) (a (n + n₀)) (h i) φ with hX
  have Xl : ∀ n i, (fun φ => X n φ i) = ser (WS (NS (μ (n + n₀)) (a (n + n₀))) (a (n + n₀)) (h i)) := fun n i => by rw [← sphT_ser]
  have Xm : ∀ n, AEMeasurable (X n) (σ (n + n₀) : Measure Cfg) := fun n => aemeasurable_pi_iff.2 fun i => by rw [Xl]; exact ((G n).1 i).meas.aemeasurable
  have Xi : ∀ n i, Integrable (fun φ => X n φ i ^ 2) (σ (n + n₀) : Measure Cfg) := fun n i => by
    have := ((G n).1 i).int
    rw [← Xl] at this; exact this
  let P : ℕ → ProbabilityMeasure (Fin k → ℝ) := fun n => ⟨(σ (n + n₀) : Measure Cfg).map (X n), (Measure.isProbabilityMeasure_map_iff (Xm n)).2 inferInstance⟩
  have tight : IsTightMeasureSet {((μ : ProbabilityMeasure (Fin k → ℝ)) : Measure (Fin k → ℝ)) | μ ∈ Set.range P} := by
    refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
    have up : Tendsto (fun r : ℝ => ENNReal.ofReal ((∑ i, C i) / r ^ 2)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_const_nhds (x := (∑ i, C i : ℝ)) |>.div_atTop (tendsto_pow_atTop (two_ne_zero)))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine iSup₂_le fun μ' hμ' => ?_
    obtain ⟨_, ⟨n, rfl⟩, rfl⟩ := hμ'
    set Q : Cfg → ℝ := fun φ => ∑ i, X n φ i ^ 2 with hQ
    have q0 : ∀ φ, 0 ≤ Q φ := fun φ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have QI : Integrable Q (σ (n + n₀) : Measure Cfg) := integrable_finsetSum _ fun i _ => Xi n i
    have qi : ∫ φ, Q φ ∂(σ (n + n₀) : Measure Cfg) ≤ ∑ i, C i := by
      rw [hQ, integral_finsetSum _ fun i _ => Xi n i]
      exact Finset.sum_le_sum fun i _ => (G n).2 i
    have M := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ q0) QI (r ^ 2)
    change (σ (n + n₀) : Measure Cfg).map (X n) {x | r < ‖x‖} ≤ _
    rw [Measure.map_apply_of_aemeasurable (Xm n) (measurableSet_lt measurable_const measurable_norm)]
    have sub : X n ⁻¹' {x | r < ‖x‖} ⊆ {φ | r ^ 2 ≤ Q φ} := fun φ hφ => by
      have hφ : r < ‖X n φ‖ := hφ
      change r ^ 2 ≤ Q φ
      by_contra k'
      rw [not_le] at k'
      refine absurd hφ (not_lt.2 ((pi_norm_le_iff_of_nonneg hr.le).2 fun i => ?_))
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ hr.le
      exact (Finset.single_le_sum (f := fun i => X n φ i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans k'.le
    refine (measure_mono sub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact M.trans qi
  obtain ⟨ν, -, ψ, hψ, Lm⟩ := (isCompact_closure_of_isTightMeasureSet tight).tendsto_subseq (x := P) fun m => subset_closure ⟨m, rfl⟩
  refine ⟨fun m => ψ m + n₀, ν, fun x y h => Nat.add_lt_add_right (hψ h) n₀, fun F => ?_⟩
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 Lm F).congr fun m => ?_
  exact integral_map (Xm (ψ m)) F.continuous.aestronglyMeasurable

include g gs hK in
theorem heavy_exist : HeavyExist ρ K := by
  have N := g.nice
  refine ⟨fun J a M2 hJ hM2 => ?_, fun J a M2 σ hJ a0 a1 hM2 hσ h => ?_, fun J a M2 μ σ s k h => ?_⟩
  · obtain ⟨M, hM⟩ := g.bdd J.toNNReal
    constructor
    · obtain ⟨μ, φ, hφ, h⟩ := exists_lim N (below_fl J.toNNReal) hM (V := cube) fun _ _ _ => trivial
      refine ⟨μ, φ, hφ.tendsto_atTop, fun F => ?_⟩
      simpa only [flat_K ρ hJ.1.1.le] using (lim_iff N g.same).1 h F
    · obtain ⟨μ, φ, hφ, h⟩ := exists_lim N (hK J a M2 hJ.1.1.le hM2) hM (V := cube) fun _ _ _ => trivial
      exact ⟨μ, φ, hφ.tendsto_atTop, (lim_iff N g.same).1 h⟩
  · have L := (heavy_l2 g hK hJ.1.1.le a0 a1 hM2 hσ 1 h).2
    exact ⟨L.sum, L.int⟩
  · exact exist_all hK (seq_fix g gs s) h

/-! ### The lower bound -/

lemma stereo_cont : Continuous stereo := S4.sp_cont

lemma conf_cont : Continuous conf := S4.W_cont

lemma conf_pos (y : Fin 4 → ℝ) : 0 < conf y := S4.W_pos y

/-- A function that is not zero is not zero at a point with coordinates. -/
lemma chart_pt {h : C(S4, ℝ)} (hp : ∃ p, h p ≠ 0) : ∃ y, h (stereo y) ≠ 0 := by
  by_contra k
  push Not at k
  obtain ⟨p, hp⟩ := hp
  have np : (p : R5) = S4.pole := by
    by_contra q
    obtain ⟨y, hy⟩ := S4.st_surj (p := (p : R5)) (by simp) q
    have : stereo y = p := Subtype.ext hy
    exact hp (this ▸ k y)
  -- the pole is a limit
  have l0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have l : Tendsto (fun n : ℕ => stereo fun i => if i = 0 then (n : ℝ) else 0) atTop (𝓝 p) := by
    refine tendsto_subtype_rng.2 ?_
    rw [np]
    have e : ∀ᶠ n : ℕ in atTop, (!₂[2 * ((n : ℝ)⁻¹) ^ 2 / ((n : ℝ)⁻¹ ^ 2 + 1) - 1, 2 * (n : ℝ)⁻¹ / ((n : ℝ)⁻¹ ^ 2 + 1), 0, 0, 0] : R5) = (stereo fun i => if i = 0 then (n : ℝ) else 0 : R5) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      have c : conf (fun i => if i = 0 then (n : ℝ) else 0) = 2 / (1 + (n : ℝ) ^ 2) := by unfold conf; simp
      unfold stereo
      simp only [c]
      ext i
      fin_cases i <;> simp <;> field_simp
    refine Tendsto.congr' e ?_
    have ct : Continuous fun t : ℝ => (!₂[2 * t ^ 2 / (t ^ 2 + 1) - 1, 2 * t / (t ^ 2 + 1), 0, 0, 0] : R5) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      have p : ∀ t : ℝ, t ^ 2 + 1 ≠ 0 := fun t => by positivity
      fin_cases i
      · exact ((by fun_prop : Continuous fun t : ℝ => 2 * t ^ 2).div (by fun_prop) p).sub continuous_const
      · exact (by fun_prop : Continuous fun t : ℝ => 2 * t).div (by fun_prop) p
      all_goals exact continuous_const
    have := (ct.tendsto 0).comp l0
    refine this.congr_dist ?_ |>.trans (le_of_eq ?_)
    · simp
    · congr 1; unfold S4.pole; norm_num
  have := (h.continuous.tendsto p).comp l
  exact hp (tendsto_nhds_unique this (tendsto_const_nhds.congr fun n => (k _).symm))

include hK in
/-- **The variance does not go to zero**, uniformly in the law: the constants depend on `c`, `C`, `D`, `T` and `h`. -/
theorem low_all (hM : MassS K) {c C D : ℝ} (c1 : 1 ≤ c) (D0 : 0 < D) (T : ℝ) (h : C(S4, ℝ)) (h0 : ∀ p, 0 ≤ h p) (hp : ∃ p, h p ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {ρ ρ' : Measure ℝ}, Good ρ ρ' → Nadd ρ' → ReflLaw ρ' → (∀ J x, SS ρ' J x ≠ ∞) → ∀ {J a M2 : ℝ} {μ σ : ProbabilityMeasure (Site → ℝ)},
      0 < J → Low (GJ ρ' J.toNNReal) J.toNNReal c C → (a ≤ 1 → 0 < NS μ a ∧ ∀ m : ℕ, 1 ≤ m → m * a ≤ 1 → NS μ a * a ^ 6 * (m : ℝ) ^ 2 ≤ D * chiB (GJ ρ' J.toNNReal) m) →
      0 < a → a ≤ a₀ → 2 ≤ M2 → M2 ≤ 2 + T → StateK ρ (K J a M2) σ → c₀ ≤ ∫ φ, sphT μ a h φ ^ 2 ∂(σ : Measure (Site → ℝ)) := by
  classical
  rcases lt_or_ge T 0 with T0 | T0
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 => by linarith⟩
  obtain ⟨p, hp⟩ := chart_pt hp
  -- the weight is positive near `p`
  set F : (Fin 4 → ℝ) → ℝ := fun y => conf y ^ 3 * h (stereo y) with hF
  have Fc : Continuous F := (conf_cont.pow 3).mul (h.continuous.comp stereo_cont)
  have F0 : ∀ y, 0 ≤ F y := fun y => mul_nonneg (pow_pos (conf_pos y) 3).le (h0 _)
  have Fp : 0 < F p := mul_pos (pow_pos (conf_pos p) 3) (lt_of_le_of_ne (h0 _) (Ne.symm hp))
  set α := F p / 2 with hα
  have α0 : 0 < α := half_pos Fp
  obtain ⟨ε, ε0, hε⟩ := Metric.continuousAt_iff.1 Fc.continuousAt α α0
  have near : ∀ y : Fin 4 → ℝ, (∀ i, |y i - p i| < ε) → α ≤ F y := fun y hy => by
    have := hε ((dist_pi_lt_iff ε0).2 fun i => by rw [Real.dist_eq]; exact hy i)
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).1
    linarith
  -- constants
  set A := |p 3| + 2 with hA
  have T1 : 0 ≤ T * (1 + 2 * A) ^ 2 := mul_nonneg T0 (sq_nonneg _)
  obtain ⟨Q, Q8, est⟩ := est_shift (C := C) c1 T1
  have Q0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  set δ := min 1 (min (ε / 4) (1 / (8 * Q))) with hδ
  have δ0 : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have δ1 : 2 * δ ≤ ε / 2 := by linarith [(min_le_right 1 _).trans (min_le_left (ε / 4) (1 / (8 * Q)))]
  have δ2 : Q * δ ≤ 1 / 8 := by
    refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) Q0.le).trans (le_of_eq ?_); field_simp
  have δ3 : δ ≤ 1 := min_le_left _ _
  refine ⟨α ^ 2 * δ ^ 6 / (8 * D), by positivity, min (1 / 8) (min (δ / 2) (ε / 4)), lt_min (by norm_num) (lt_min (by positivity) (by positivity)), fun {ρ ρ'} g add refl fin {J a M2 μ σ} J0 H up a0 aa M2l M2u sσ => ?_⟩
  have N := g.nice
  have a1 : a ≤ 1 / 8 := aa.trans (min_le_left _ _)
  have a2 : a ≤ δ / 2 := aa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have a3 : a ≤ ε / 4 := aa.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the cube
  set m := ⌊δ / a⌋₊ with hm
  have m1 : (m : ℝ) * a ≤ δ := by rw [← le_div_iff₀ a0]; exact Nat.floor_le (by positivity)
  have m2 : δ < (m + 1) * a := by rw [← div_lt_iff₀ a0]; exact Nat.lt_floor_add_one _
  have m3 : 1 ≤ m := by
    have : (0 : ℝ) < m := by
      by_contra q
      have : (m : ℝ) = 0 := le_antisymm (not_lt.1 q) (Nat.cast_nonneg _)
      rw [this] at m2; linarith
    exact_mod_cast this
  have m0 : (0 : ℝ) < m := by exact_mod_cast m3
  have m4 : δ / 2 ≤ m * a := by linarith
  set q : Z4 := fun i => ⌊p i / a⌋ with hq
  have q1 : ∀ i, (q i : ℝ) * a ≤ p i := fun i => by rw [← le_div_iff₀ a0]; exact Int.floor_le _
  have q2 : ∀ i, p i < (q i + 1) * a := fun i => by rw [← div_lt_iff₀ a0]; exact Int.lt_floor_add_one _
  -- the plane
  set s : ℤ := ⌈(|p 3| + 1) / a⌉ with hs
  have s1 : |p 3| + 1 ≤ s * a := by rw [← div_le_iff₀ a0]; exact Int.le_ceil _
  have s2 : (s : ℝ) * a < |p 3| + 1 + a := by
    have := Int.ceil_lt_add_one ((|p 3| + 1) / a)
    have := mul_lt_mul_of_pos_right this a0
    rwa [add_mul, one_mul, div_mul_cancel₀ _ a0.ne'] at this
  have s0 : 0 ≤ s := Int.ceil_nonneg (by positivity)
  have sA : a * s ≤ A := by rw [mul_comm, hA]; linarith
  have qs : 1 < (((q 3 + s : ℤ) : ℝ) + 1) * a := by
    push_cast
    have := q2 3
    have := neg_abs_le (p 3)
    nlinarith
  have qs0 : 0 ≤ q 3 + s := by
    by_contra k
    have : (q 3 + s : ℤ) + 1 ≤ 0 := by omega
    have : (((q 3 + s : ℤ) : ℝ) + 1) ≤ 0 := by exact_mod_cast this
    nlinarith
  set k := ((q 3 + s) / 2).toNat with hk
  have k1 : 2 * (k : ℤ) ≤ q 3 + s := by omega
  have k2 : q 3 + s ≤ 2 * (k : ℤ) + 1 := by omega
  have k3 : Q * m ≤ k := by
    have b1 : ((q 3 + s : ℤ) : ℝ) ≤ 2 * k + 1 := by exact_mod_cast k2
    have b2 : 1 < (2 * k + 1 + 1) * a := qs.trans_le (by gcongr)
    have b3 : (Q : ℝ) * m * a ≤ 1 / 8 := by
      calc (Q : ℝ) * m * a = Q * (m * a) := by ring
        _ ≤ Q * δ := by gcongr
        _ ≤ _ := δ2
    have : (Q : ℝ) * m ≤ k := by
      refine le_of_mul_le_mul_right ?_ a0
      nlinarith
    exact_mod_cast this
  have inQ : ∀ x ∈ QQ q m, α ≤ F fun i => a * x i := fun x hx => near _ fun i => by
    have b1 := (le_nrm (x - q) i).trans (mem_QQ.1 hx)
    rw [Pi.sub_apply] at b1
    have b2 : |x i - q i| ≤ 2 * (m : ℤ) := by rw [Int.abs_eq_natAbs]; omega
    have b3 : |(x i : ℝ) - q i| ≤ 2 * m := by exact_mod_cast b2
    obtain ⟨b4, b5⟩ := abs_le.1 b3
    have c1 := q1 i
    have c2 := q2 i
    rw [abs_lt]
    constructor <;> nlinarith
  -- the models
  set b := chiB (GJ ρ' J.toNNReal) m with hb
  have Jr : ((J.toNNReal : ℝ≥0) : ℝ) = J := Real.coe_toNNReal _ J0.le
  obtain ⟨e1, e2, e3⟩ := est H m3 k3 k1
  obtain ⟨Sp, Su⟩ := up (by linarith)
  have Su := Su m m3 (by linarith)
  set S := NS μ a with hS
  obtain ⟨M, hMb⟩ := g.bdd J.toNNReal
  have lσ := lim_of_heavy g sσ
  have htp : ∀ x : Z4, 0 < ht (s - k) (3, false) x ↔ (k : ℤ) < x 3 + s := fun x => by
    have : ht (s - k) (3, false) x = s - k + x 3 := by simp [ht, sgq]
    rw [this]; omega
  have key := fun (n : ℕ) (hn : QQ q m ⊆ zb n) => low_state (J := J.toNNReal) (M := M) N add refl (fin _) (hK J a M2 J0.le M2l) hMb lσ (n := s - k) (q := (3, false))
    (fun x _ => trivial) (Q := QQ q m) (s := zb n) (fun x hx => (htp x).2 (by
      have := (le_nrm (x - q) 3).trans (mem_QQ.1 hx)
      rw [Pi.sub_apply] at this
      have := (Nat.mul_le_mul_right m Q8).trans k3
      omega)) hn (fun _ _ => trivial) (w := WS S a h) (fun x => mul_nonneg (by positivity) (F0 fun i => a * x i)) (c := 1 / √S * α) (by positivity)
    (fun x hx => mul_le_mul_of_nonneg_left (inQ x hx) (by positivity)) (E := 4 * (m : ℝ) ^ 4 * b) fun W hW => e3 (fun u hu => (htp u).1 (hW u hu)) fun u hu v hv => by
      have b1 := (htp u).1 (hW u hu)
      have b2 := (htp v).1 (hW v hv)
      rw [Jr]
      exact hM J a M2 T A s J0.le a0 M2l M2u s0 sA u v (by omega) (by omega)
  have L := (heavy_l2 g hK J0.le a0 (by linarith) M2l sσ S h).1
  rw [sphT_ser]
  refine ge_of_tendsto L.sq ((zb_top.eventually (eventually_ge_atTop (QQ q m))).mono fun n hn => ?_)
  refine le_trans ?_ (key n hn)
  have b1 : 8 * (m : ℝ) ^ 4 * b ≤ ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, (SS ρ' J.toNNReal (x - y)).toReal - ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, (SS ρ' J.toNNReal (x - rth (s - k) (3, false) y)).toReal - 4 * (m : ℝ) ^ 4 * b := by
    change _ ≤ ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, GJ ρ' J.toNNReal (x - y) - ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, GJ ρ' J.toNNReal (x - rth (s - k) (3, false) y) - _
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b1 (sq_nonneg _))
  have sS : (1 / √S * α) ^ 2 = α ^ 2 / S := by rw [mul_pow, div_pow, one_pow, Real.sq_sqrt Sp.le]; ring
  rw [sS, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) Sp]
  have m5 : δ ^ 6 ≤ 64 * (m * a) ^ 6 := by
    have := pow_le_pow_left₀ (by positivity) m4 6
    calc δ ^ 6 = 64 * (δ / 2) ^ 6 := by ring
      _ ≤ _ := by gcongr
  calc α ^ 2 * δ ^ 6 * S ≤ α ^ 2 * (64 * (m * a) ^ 6) * S := by gcongr
    _ = 64 * α ^ 2 * (m : ℝ) ^ 4 * (S * a ^ 6 * (m : ℝ) ^ 2) := by ring
    _ ≤ 64 * α ^ 2 * (m : ℝ) ^ 4 * (D * b) := by gcongr
    _ = _ := by ring

include g gs hK in
theorem heavy_low (g2 : Good2 ρ ρ') (hM : MassS K) : HeavyLow ρ K := by
  intro T h h0 hp
  obtain ⟨c, C, c1, low⟩ := g2.low
  obtain ⟨D, D0, up⟩ := gs.up
  obtain ⟨c₀, p, a₀, q, H⟩ := low_all (C := C) hK hM c1 D0 T h h0 hp
  exact ⟨c₀, p, a₀, q, fun J a M2 μ σ crit a0 aa m1 m2 sμ sσ => H g g2.add g2.refl g2.fin crit.1.1 (low J crit.1) (fun a1 => up J a μ crit a0 a1 sμ) a0 aa m1 m2 sσ⟩

include hK in
/-- Normal limits after division by the standard deviation, from a lower bound. -/
theorem normal_all {ρ ρ' : ℕ → Measure ℝ} {J a M2 : ℕ → ℝ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqG ρ ρ' K J a M2 μ σ) {h : C(S4, ℝ)} {c : ℝ} (c0 : 0 < c)
    (lw : ∀ᶠ n in atTop, c ≤ ∫ φ, sphT (μ n) (a n) h φ ^ 2 ∂(σ n : Measure Cfg)) (u : ℝ) :
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * (u * (sphT (μ n) (a n) h φ / √(∫ φ, sphT (μ n) (a n) h φ ^ 2 ∂(σ n : Measure (Site → ℝ)))) : ℝ)) ∂(σ n : Measure (Site → ℝ))) atTop
      (𝓝 (Real.exp (-u ^ 2 / 2))) := by
  obtain ⟨l, ⟨C, hC⟩, b⟩ := near_s hK s h
  refine std_lim (P := fun n => (σ n : Measure Cfg)) (X := fun n => sphT (μ n) (a n) h) ?_ c0 lw hC b u
  filter_upwards [l] with n hn
  rw [sphT_ser]
  exact (memLp_two_iff_integrable_sq hn.meas).2 hn.int

include g gs hK in
theorem heavy_all (g2 : Good2 ρ ρ') (hM : MassS K) : Heavy ρ K := by
  have Lw := heavy_low g gs hK g2 hM
  have lo : ∀ {J a M2 μ σ}, SeqS ρ K J a M2 μ σ → ∀ {T : ℝ}, (∀ n, M2 n ≤ 2 + T) → ∀ {h : C(S4, ℝ)}, (∀ p, 0 ≤ h p) → (∃ p, h p ≠ 0) →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ∫ φ, sphT (μ n) (a n) h φ ^ 2 ∂(σ n : Measure Cfg) := fun s T hT h h0 hp => by
    obtain ⟨c, c0, a₀, a00, k⟩ := Lw T h h0 hp
    exact ⟨c, c0, (s.lim.eventually_le_const a00).mono fun n hn => k _ _ _ _ _ s.crit (s.pos n) hn (s.mass n) (hT n) (s.flat n) (s.heavy n)⟩
  refine ⟨⟨heavy_gauss g gs hK, heavy_near g gs hK, heavy_exist g gs hK⟩, Lw, fun J a M2 μ σ s T hT h h0 hp u => ?_, fun J a M2 μ σ s T hT k h ν lim c c0 cn => ?_⟩
  · obtain ⟨c, c0, lw⟩ := lo s hT h0 hp
    exact normal_all hK (seq_fix g gs s) c0 lw u
  · obtain ⟨v, e, hv⟩ := gauss_s hK (seq_fix g gs s) lim c
    obtain ⟨d, d0, hd⟩ := lo s hT (h := comb c h) c0 cn
    exact ⟨v, by exact_mod_cast d0.trans_le (hv d hd), e⟩

end main

/-! ### The models -/

lemma le_site : LeS siteK := by
  intro J a M2 J0 hM
  refine ⟨fun x y _ _ h => ?_, fun x y _ _ => ?_, fun x y _ _ => ?_⟩
  · unfold siteK; rw [ite_eq_right h]; split_ifs <;> [exact J0; exact le_rfl]
  · unfold siteK fl
    rw [Real.coe_toNNReal _ J0]
    by_cases k : nbr x y
    · rw [ite_eq_left k, ite_eq_left ((nbr_iff x y).1 k)]
    rw [ite_eq_right k, ite_eq_right fun h => k ((nbr_iff x y).2 h)]
    split_ifs
    · have : 0 ≤ J * (a ^ 2 * (M2 - 2) * cf a x ^ 2) := mul_nonneg J0 (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _))
      linarith
    · exact le_rfl
  · unfold siteK
    by_cases h : x = y
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      by_cases k : nbr x y
      · rw [ite_eq_left k, ite_eq_left (nbr_symm.1 k)]
      · rw [ite_eq_right k, ite_eq_right fun h => k (nbr_symm.1 h)]

lemma le_bond : LeS bondK := by
  intro J a M2 J0 hM
  refine ⟨fun x y _ _ _ => ?_, fun x y _ _ => ?_, fun x y _ _ => ?_⟩
  · unfold bondK; split_ifs <;> [exact mul_nonneg J0 (le_max_left _ _); exact le_rfl]
  · unfold bondK fl
    rw [Real.coe_toNNReal _ J0]
    by_cases k : nbr x y
    · rw [ite_eq_left k, ite_eq_left ((nbr_iff x y).1 k)]
      refine mul_le_of_le_one_right J0 (max_le zero_le_one ?_)
      have : 0 ≤ a ^ 2 * (M2 - 2) * (cf a x * cf a y) / 8 :=
        div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (mul_pos (cf_pos a x) (cf_pos a y)).le) (by norm_num)
      linarith
    · rw [ite_eq_right k, ite_eq_right fun h => k ((nbr_iff x y).2 h)]
  · unfold bondK
    by_cases k : nbr x y
    · rw [ite_eq_left k, ite_eq_left (nbr_symm.1 k), mul_comm (cf a x)]
    · rw [ite_eq_right k, ite_eq_right fun h => k (nbr_symm.1 h)]

/-- The conformal factor against the height above a plane. -/
lemma cf_ht {a A : ℝ} {s : ℤ} (sA : a * s ≤ A) (s0 : 0 ≤ s) (a0 : 0 < a) {u : Z4} (hu : 0 < u 3 + s) : a * cf a u ≤ (1 + 2 * A) / ((u 3 + s : ℤ) : ℝ) := by
  have p : (0 : ℝ) < ((u 3 + s : ℤ) : ℝ) := by exact_mod_cast hu
  have e : 0 < 1 + ∑ i, (a * (u i : ℝ)) ^ 2 := by positivity
  have t : (a * (u 3 : ℝ)) ^ 2 ≤ ∑ i, (a * (u i : ℝ)) ^ 2 := Finset.single_le_sum (f := fun i => (a * (u i : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 3)
  have A0 : 0 ≤ A := (mul_nonneg a0.le (by exact_mod_cast s0)).trans sA
  unfold cf conf
  rw [le_div_iff₀ p, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ e]
  push_cast
  nlinarith [sq_nonneg (a * (u 3 : ℝ) - 1), mul_nonneg A0 ((sq_nonneg (a * (u 3 : ℝ))).trans t)]

lemma cf_ht2 {a A T m2 J : ℝ} {s : ℤ} (sA : a * s ≤ A) (s0 : 0 ≤ s) (a0 : 0 < a) (J0 : 0 ≤ J) (h0 : 0 ≤ m2) (hT : m2 ≤ T) {u v : Z4} (hu : 0 < u 3 + s) (hv : 0 < v 3 + s) :
    J * (a ^ 2 * m2 * (cf a u * cf a v)) ≤ J * (T * (1 + 2 * A) ^ 2) / (((u 3 + s : ℤ) : ℝ) * ((v 3 + s : ℤ) : ℝ)) := by
  have p : (0 : ℝ) < ((u 3 + s : ℤ) : ℝ) := by exact_mod_cast hu
  have q : (0 : ℝ) < ((v 3 + s : ℤ) : ℝ) := by exact_mod_cast hv
  have A0 : 0 ≤ A := (mul_nonneg a0.le (by exact_mod_cast s0)).trans sA
  have x := mul_le_mul (cf_ht sA s0 a0 hu) (cf_ht sA s0 a0 hv) (mul_pos a0 (cf_pos a v)).le (div_nonneg (by linarith) p.le)
  have y : 0 ≤ a * cf a u * (a * cf a v) := (mul_pos (mul_pos a0 (cf_pos a u)) (mul_pos a0 (cf_pos a v))).le
  calc _ = J * (m2 * (a * cf a u * (a * cf a v))) := by ring
    _ ≤ J * (T * ((1 + 2 * A) / ((u 3 + s : ℤ) : ℝ) * ((1 + 2 * A) / ((v 3 + s : ℤ) : ℝ)))) := mul_le_mul_of_nonneg_left (mul_le_mul hT x y (h0.trans hT)) J0
    _ = _ := by field_simp

lemma mass_nn {J T A : ℝ} {s : ℤ} (J0 : 0 ≤ J) (T0 : 0 ≤ T) {u v : Z4} (hu : 0 < u 3 + s) (hv : 0 < v 3 + s) :
    0 ≤ if nrm (u - v) ≤ 1 then J * (T * (1 + 2 * A) ^ 2) / (((u 3 + s : ℤ) : ℝ) * ((v 3 + s : ℤ) : ℝ)) else 0 := by
  have p : (0 : ℝ) < ((u 3 + s : ℤ) : ℝ) := by exact_mod_cast hu
  have q : (0 : ℝ) < ((v 3 + s : ℤ) : ℝ) := by exact_mod_cast hv
  split_ifs
  · exact div_nonneg (mul_nonneg J0 (mul_nonneg T0 (sq_nonneg _))) (mul_pos p q).le
  · exact le_rfl

lemma mass_site : MassS siteK := by
  intro J a M2 T A s J0 a0 h1 h2 s0 sA u v hu hv
  have P := mass_nn (A := A) J0 (by linarith : 0 ≤ T) hu hv
  unfold siteK fl
  rw [Real.coe_toNNReal _ J0]
  by_cases k : nbr u v
  · rw [ite_eq_left k, ite_eq_left ((nbr_iff u v).1 k), sub_self]; exact P
  · rw [ite_eq_right k, ite_eq_right fun h => k ((nbr_iff u v).2 h)]
    by_cases e : u = v
    · subst e
      rw [ite_eq_left rfl, ite_eq_left (by rw [sub_self, Current.nrm_zero]; exact zero_le_one), zero_sub, neg_neg, sq (cf a u)]
      exact cf_ht2 sA s0 a0 J0 (by linarith) (by linarith) hu hv
    · rw [ite_eq_right e, sub_zero]; exact P

lemma mass_bond : MassS bondK := by
  intro J a M2 T A s J0 a0 h1 h2 s0 sA u v hu hv
  have P := mass_nn (A := A) J0 (by linarith : 0 ≤ T) hu hv
  unfold bondK fl
  rw [Real.coe_toNNReal _ J0]
  by_cases k : nbr u v
  · rw [ite_eq_left k, ite_eq_left ((nbr_iff u v).1 k), ite_eq_left (nbr_near k)]
    refine le_trans ?_ (cf_ht2 sA s0 a0 J0 (by linarith : 0 ≤ M2 - 2) (by linarith) hu hv)
    have m := le_max_right 0 (1 - a ^ 2 * (M2 - 2) * (cf a u * cf a v) / 8)
    have n : 0 ≤ a ^ 2 * (M2 - 2) * (cf a u * cf a v) := mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (mul_pos (cf_pos a u) (cf_pos a v)).le
    nlinarith
  · rw [ite_eq_right k, ite_eq_right fun h => k ((nbr_iff u v).2 h), sub_zero]
    exact P

/-- **`φ⁴` on the sphere with bare mass `M² ≥ 2` in a site term**: `exp(-l φ⁴ - b φ²)` with any `l > 0` and any real `b`, at its critical coupling. -/
theorem heavy_phi_site {l : ℝ} (hl : 0 < l) (b : ℝ) : Heavy (phiSpin l b) siteK := heavy_all (good_phi hl b) (goodS_phi hl b) le_site (good2_phi hl b) mass_site

/-- **`φ⁴` on the sphere with bare mass `M² ≥ 2` in the couplings.** -/
theorem heavy_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : Heavy (phiSpin l b) bondK := heavy_all (good_phi hl b) (goodS_phi hl b) le_bond (good2_phi hl b) mass_bond

/-- **Ising spins on the sphere with bare mass `M² ≥ 2` in the couplings.** -/
theorem heavy_ising : Heavy isingSpin bondK := heavy_all good_ising goodS_ising le_bond good2_ising mass_bond

end FlatTriviality
