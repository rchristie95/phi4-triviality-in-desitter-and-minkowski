module

public import DSTriviality.StatementRegion
public import DSTriviality.DomAll
public import DSTriviality.BridgeAdS2

/-!
# Fields in arbitrary regions: the statements of `StatementRegion.lean`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom
open DSTriviality.Current (Z4 zb mem_zb nrm)
open DSTriviality.Phi4 (Cfg)

namespace FlatTriviality

lemma TR_eq (S : ℝ) (L : ℕ) (D : Set Site) (f : (Fin 4 → ℝ) → ℝ) : TR S L D f = TD S L D f := rfl

lemma below_reg {J : ℝ} (J0 : 0 ≤ J) (L : ℕ) {c : Site → Site → ℝ} {v : Site → ℝ} (hc : ∀ x y, 0 ≤ c x y ∧ c x y ≤ J ∧ c x y = c y x) (hv : ∀ x, 0 ≤ v x) (D : Set Site) : Below J.toNNReal (regK J L c v) (· ∈ D) := by
  refine ⟨fun x y _ _ h => ?_, fun x y _ _ => ?_, fun x y _ _ => ?_⟩
  · unfold regK; rw [ite_eq_right h]; split_ifs <;> [exact (hc x y).1; exact le_rfl]
  · unfold regK fl
    rw [Real.coe_toNNReal _ J0]
    by_cases k : nbr x y
    · rw [ite_eq_left k, ite_eq_left ((nbr_iff x y).1 k)]; exact (hc x y).2.1
    rw [ite_eq_right k, ite_eq_right fun h => k ((nbr_iff x y).2 h)]
    split_ifs
    · have : 0 ≤ J * (1 / (L : ℝ)) ^ 2 * v x := mul_nonneg (mul_nonneg J0 (sq_nonneg _)) (hv x)
      linarith
    · exact le_rfl
  · unfold regK
    by_cases h : x = y
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      by_cases k : nbr x y
      · rw [ite_eq_left k, ite_eq_left (nbr_symm.1 k)]; exact (hc x y).2.2
      · rw [ite_eq_right k, ite_eq_right fun h => k (nbr_symm.1 h)]

/-- What the proof needs from the laws. -/
structure GoodSeq (ρ ρ' : ℕ → Measure ℝ) : Prop where
  good : ∀ n, Good (ρ n) (ρ' n)
  pos : ∀ n, Pos4 (ρ' n)
  est : ∀ (J : ℕ → ℝ) (L : ℕ → ℕ) (μ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, AtMostCritical (ρ n) (J n)) → Tendsto L atTop atTop → (∀ n, State (ρ n) (J n) (μ n)) →
    ∀ g : (Fin 4 → ℝ) → ℝ, Continuous g → HasCompactSupport g → (∀ y, 0 ≤ g y) → ∃ (K : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 2 ∂(μ n : Measure Cfg) ≤ K ∧
      3 * (∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 2 ∂(μ n : Measure Cfg)) ^ 2 - ∫ σ, TT (Sig (μ n) (L n)) (L n) g σ ^ 4 ∂(μ n : Measure Cfg) ≤ e n

section main
variable {ρ ρ' : ℕ → Measure ℝ} (G : GoodSeq ρ ρ') {J : ℕ → ℝ} {L : ℕ → ℕ} {D : ℕ → Set Site} {c : ℕ → Site → Site → ℝ} {v : ℕ → Site → ℝ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqReg ρ J L D c v μ σ)
include G s

lemma reg_lim (n : ℕ) : IsLim (G.good n).nice.law (regK (J n) (L n) (c n) (v n)) (· ∈ D n) (σ n) := by
  obtain ⟨V, h1, h2, st⟩ := s.reg n
  exact ⟨V, ⟨h1, h2⟩, (lim_iff (G.good n).nice (G.good n).same).2 st⟩

/-- One test function. -/
theorem reg_one {f : (Fin 4 → ℝ) → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    (∃ C : ℝ, ∀ᶠ n in atTop, ∫ φ, TD (Sig (μ n) (L n)) (L n) (D n) f φ ^ 2 ∂(σ n : Measure Cfg) ≤ C) ∧
    ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * TD (Sig (μ n) (L n)) (L n) (D n) f φ : ℝ) * Complex.I) ∂(σ n : Measure Cfg)
      - (Real.exp (-(∫ φ, TD (Sig (μ n) (L n)) (L n) (D n) f φ ^ 2 ∂(σ n : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := by
  have N := fun n => (G.good n).nice
  choose M hM using fun n => (G.good n).bdd (J n).toNNReal
  have lμ : ∀ n, IsLim (N n).law (fl (J n).toNNReal) (fun _ => True) (μ n) := fun n => by
    obtain ⟨m, hm, st⟩ := s.flat n
    refine ⟨_, exh_cube hm, (lim_iff (N n) (G.good n).same).2 fun F => ?_⟩
    simpa only [flat_K (ρ n) (s.crit n).1.le] using st F
  exact dom_all N G.pos (fun n => below_reg (s.crit n).1.le (L n) (s.bond n) (s.mass n) (D n)) hM (reg_lim G s) lμ s.scale (flatIn_of N hM lμ s.scale (G.est J L μ s.crit s.scale s.flat)) hc hs

/-- The smeared field is a finite sum, and it has a second moment. -/
lemma reg_int {f : (Fin 4 → ℝ) → ℝ} (hs : HasCompactSupport f) {n : ℕ} (hn : 0 < L n) :
    Measurable (TD (Sig (μ n) (L n)) (L n) (D n) f) ∧ Integrable (fun φ => TD (Sig (μ n) (L n)) (L n) (D n) f φ ^ 2) (σ n : Measure Cfg) := by
  classical
  obtain ⟨R, hR⟩ := supp_cube hs
  obtain ⟨M, hM⟩ := (G.good n).bdd (J n).toNNReal
  rw [TD_lin hR hn]
  exact ⟨(lin_loc _ _).1.measurable, lim_int (G.good n).nice (below_reg (s.crit n).1.le (L n) (s.bond n) (s.mass n) (D n)) hM (reg_lim G s n) ((lin_loc _ _).pow 2)⟩

omit G s in
/-- Linear combinations of smeared fields. -/
lemma TD_sum {k : ℕ} {F : Fin k → (Fin 4 → ℝ) → ℝ} (hs : ∀ i, HasCompactSupport (F i)) {L : ℕ} (hL : 0 < L) (S : ℝ) (D : Set Site) (c : Fin k → ℝ) (φ : Cfg) :
    TD S L D (fun y => ∑ i, c i * F i y) φ = ∑ i, c i * TD S L D (F i) φ := by
  classical
  choose R hR using fun i => supp_cube (hs i)
  have hR' : ∀ i y, F i y ≠ 0 → ∀ j, |y j| ≤ ((∑ i, R i : ℕ) : ℝ) := fun i y hy j => (hR i y hy j).trans (by exact_mod_cast Finset.single_le_sum (f := R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hR2 : ∀ y, ∑ i, c i * F i y ≠ 0 → ∀ j, |y j| ≤ ((∑ i, R i : ℕ) : ℝ) := fun y hy j => by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact hR' i y (right_ne_zero_of_mul hi) j
  rw [TD_lin hR2 hL]
  simp only [fun i => TD_lin (hR' i) hL D S]
  unfold lin
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- Every limit is Gaussian. -/
theorem reg_gauss {k : ℕ} {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i)) {ν : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (fun i => TD (Sig (μ n) (L n)) (L n) (D n) (f i) φ) ∂(σ n : Measure Cfg)) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) (c : Fin k → ℝ) :
    ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  set F : (Fin 4 → ℝ) → ℝ := fun y => ∑ i, c i * f i y with hF
  have Fc : Continuous F := continuous_finsetSum _ fun i _ => (hc i).const_mul _
  have Fs : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion fun i => (hs i).isCompact) fun y hy => ?_
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ (right_ne_zero_of_mul hi)⟩
  obtain ⟨⟨C, hC⟩, b⟩ := reg_one G s Fc Fs
  set V : ℕ → ℝ := fun n => ∫ φ, TD (Sig (μ n) (L n)) (L n) (D n) F φ ^ 2 ∂(σ n : Measure Cfg) with hV
  have Vb : ∀ᶠ n in atTop, V n ∈ Set.Icc 0 C := hC.mono fun n h => ⟨integral_nonneg fun _ => sq_nonneg _, h⟩
  obtain ⟨v, hv, φ, hφ, Lv⟩ := isCompact_Icc.tendsto_subseq' Vb.frequently
  refine ⟨v.toNNReal, ?_⟩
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
  · filter_upwards [hφ.tendsto_atTop.eventually (s.scale.eventually_gt_atTop 0)] with m hm
    simp only [Function.comp_apply]
    change _ - (Real.exp (-V (φ m) * u ^ 2 / 2) : ℂ) + _ = _
    rw [sub_add_cancel]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    change _ = Complex.exp ((u * ∑ i, c i * TD (Sig (μ (φ m)) (L (φ m))) (L (φ m)) (D (φ m)) (f i) τ : ℝ) * Complex.I)
    rw [← TD_sum hs hm]

/-- Limits along subsequences exist. -/
theorem reg_exist {k : ℕ} {f : Fin k → (Fin 4 → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i)) :
    ∃ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono s ∧ ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun n => ∫ φ, F (fun i => TD (Sig (μ (s n)) (L (s n))) (L (s n)) (D (s n)) (f i) φ) ∂(σ (s n) : Measure Cfg)) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ)))) := by
  choose C hC using fun i => (reg_one G s (hc i) (hs i)).1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((s.scale.eventually_gt_atTop 0).and (eventually_all.2 hC))
  have G' := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  set X : ℕ → Cfg → Fin k → ℝ := fun n φ i => TD (Sig (μ (n + n₀)) (L (n + n₀))) (L (n + n₀)) (D (n + n₀)) (f i) φ with hX
  have Xm : ∀ n, Measurable (X n) := fun n => measurable_pi_iff.2 fun i => (reg_int G s (hs i) (G' n).1).1
  have Xi : ∀ n i, Integrable (fun φ => X n φ i ^ 2) (σ (n + n₀) : Measure Cfg) := fun n i => (reg_int G s (hs i) (G' n).1).2
  let P : ℕ → ProbabilityMeasure (Fin k → ℝ) := fun n => ⟨(σ (n + n₀) : Measure Cfg).map (X n), (Measure.isProbabilityMeasure_map_iff (Xm n).aemeasurable).2 inferInstance⟩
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
      exact Finset.sum_le_sum fun i _ => (G' n).2 i
    have M := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ q0) QI (r ^ 2)
    change (σ (n + n₀) : Measure Cfg).map (X n) {x | r < ‖x‖} ≤ _
    rw [Measure.map_apply (Xm n) (measurableSet_lt measurable_const measurable_norm)]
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
  exact integral_map (Xm (ψ m)).aemeasurable F.continuous.aestronglyMeasurable

/-- Normal limits after division by the standard deviation. -/
theorem reg_std {f : (Fin 4 → ℝ) → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) {δ : ℝ} (δ0 : 0 < δ) (lo : ∀ᶠ n in atTop, δ ≤ ∫ φ, TD (Sig (μ n) (L n)) (L n) (D n) f φ ^ 2 ∂(σ n : Measure Cfg))
    (F : BoundedContinuousFunction ℝ ℝ) : Tendsto (fun n => ∫ φ, F (TD (Sig (μ n) (L n)) (L n) (D n) f φ / √(∫ φ, TD (Sig (μ n) (L n)) (L n) (D n) f φ ^ 2 ∂(σ n : Measure Cfg))) ∂(σ n : Measure Cfg))
      atTop (𝓝 (∫ x, F x ∂gaussianReal 0 1)) := by
  obtain ⟨⟨C, hC⟩, b⟩ := reg_one G s hc hs
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (s.scale.eventually_gt_atTop 0)
  have L0 := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  set X : ℕ → Cfg → ℝ := fun n => TD (Sig (μ (n + n₀)) (L (n + n₀))) (L (n + n₀)) (D (n + n₀)) f with hX
  have Xm : ∀ n, Measurable (X n) := fun n => (reg_int G s hs (L0 n)).1
  have ad := tendsto_add_atTop_nat n₀
  have st := std_lim (P := fun n => (σ (n + n₀) : Measure Cfg)) (X := X) (.of_forall fun n => (memLp_two_iff_integrable_sq (Xm n).aestronglyMeasurable).2 (reg_int G s hs (L0 n)).2) δ0 (ad.eventually lo) (ad.eventually hC)
    fun u => (b u).comp ad
  set Y : ℕ → Cfg → ℝ := fun n φ => X n φ / √(∫ φ, X n φ ^ 2 ∂(σ (n + n₀) : Measure Cfg)) with hY
  have Ym : ∀ n, Measurable (Y n) := fun n => (Xm n).div_const _
  let P : ℕ → ProbabilityMeasure ℝ := fun n => ⟨(σ (n + n₀) : Measure Cfg).map (Y n), (Measure.isProbabilityMeasure_map_iff (Ym n).aemeasurable).2 inferInstance⟩
  let γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have T : Tendsto P atTop (𝓝 γ) := ProbabilityMeasure.tendsto_of_tendsto_charFun fun u => by
    have e : charFun (γ : Measure ℝ) u = (Real.exp (-u ^ 2 / 2) : ℂ) := by
      change charFun (gaussianReal 0 1) u = _
      rw [charFun_gaussianReal]; push_cast; congr 1; ring
    rw [e]
    refine (st u).congr fun n => ?_
    change _ = charFun ((σ (n + n₀) : Measure Cfg).map (Y n)) u
    rw [charFun_apply_real, integral_map (Ym n).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    have hy : Y n φ = X n φ / √(∫ φ, X n φ ^ 2 ∂(σ (n + n₀) : Measure Cfg)) := rfl
    dsimp only
    rw [hy]
    push_cast; congr 1; ring
  rw [← tendsto_add_atTop_iff_nat n₀]
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).1 T F).congr fun n => ?_
  exact integral_map (Ym n).aemeasurable F.continuous.aestronglyMeasurable

end main

lemma region_of {ρ ρ' : ℕ → Measure ℝ} (G : GoodSeq ρ ρ') : RegionGauss ρ := fun _ _ _ _ _ _ _ s =>
  ⟨fun _ hc hs => reg_one G s hc hs, fun _ _ hc hs => ⟨reg_exist G s hc hs, fun _ lim c => reg_gauss G s hc hs lim c⟩, fun _ hc hs _ δ0 lo F => reg_std G s hc hs δ0 lo F⟩

lemma exist_of {ρ ρ' : Measure ℝ} (g : Good ρ ρ') : RegionExist ρ := fun J L D c v J0 hc hv => by
  classical
  obtain ⟨M, hM⟩ := g.bdd J.toNNReal
  have ex : Exh (· ∈ D) fun i => {x ∈ zb i | x ∈ D} :=
    ⟨fun _ _ hx => (Finset.mem_filter.1 hx).2, fun x hx => (eventually_ge_atTop (nrm x)).mono fun _ hi => Finset.mem_filter.2 ⟨mem_zb.2 hi, hx⟩⟩
  obtain ⟨σ, φ, hφ, h⟩ := exists_lim g.nice (below_reg J0 L hc hv D) hM ex.1
  exact ⟨σ, _, fun i => ex.1 (φ i), fun x hx => hφ.tendsto_atTop.eventually (ex.2 x hx), (lim_iff g.nice g.same).1 h⟩

/-- **Theorem `thm:gauss`** in arbitrary regions. -/
theorem region_gauss : Region :=
  ⟨fun l b hl => region_of (ρ' := fun n => GS.nphi (l n) (2 * b n)) ⟨fun n => good_phi (hl n) (b n), fun n => pos_phi (hl n) _, fun _ _ _ hJ hL hμ => flat_phi_seqL hl hJ hL hμ⟩,
    region_of (ρ' := fun _ => Spin.ising 1) ⟨fun _ => good_ising, fun _ => pos_ising, fun J L μ hJ hL hμ => flat_ising_ok J L μ hJ hL hμ⟩,
    fun l b hl => exist_of (good_phi hl b), exist_of good_ising⟩

end FlatTriviality
