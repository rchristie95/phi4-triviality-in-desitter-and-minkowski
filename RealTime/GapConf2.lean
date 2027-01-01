import RealTime.GapConf

/-!
# Theorem conf in units of `ζ(a)^(1/2)`
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal CompactlySupported

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Dom FlatTriviality
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm)
open DSTriviality.Phi4 (Cfg)

/-! ### Covariances -/

lemma unit_pos : 0 < unit := by unfold unit; have := box_int_pos; positivity

lemma covA_eq (g : ℝ → ℝ) (f h : (Fin 4 → ℝ) → ℝ) : covA g f h = unit * covH g f h := by
  unfold covA covH; rw [mul_div_cancel₀ _ unit_pos.ne']

lemma massless_eq (f g : Test) : massless f g = unit * freeCov f g := by
  unfold massless freeCov unit
  rw [mul_assoc, mul_div_cancel₀ _ box_int_pos.ne', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  unfold invSq
  dsimp only
  rw [one_div, mul_inv, one_div]; ring

lemma thR_th : thR = FlatTriviality.th := rfl

lemma covA_half {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) : covA greenHalf f h = massless (WW hf) (WW hh) := by
  rw [covA_eq, massless_eq, (fc_image hf hh).2.1]

lemma covA_two {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) : covA green2 f h = massless (WW hf) (WW hh) - massless (WW hf) ((WW hh).comp thR) := by
  obtain ⟨-, e1, e2, e3⟩ := fc_image hf hh
  rw [covA_eq, massless_eq, massless_eq, thR_th, e1, e2, e3]; ring

lemma WW_in {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) : In (WW hf) := (ww_ts f).trans hf.2.2

lemma abs_inside {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) : Inside fun y => |f y| := by
  have s : tsupport (fun y => |f y|) ⊆ tsupport f := closure_mono fun y hy h => hy (by change |f y| = 0; rw [h, abs_zero])
  exact ⟨hf.1.abs, hf.2.1.mono' ((subset_tsupport _).trans s), s.trans hf.2.2⟩

lemma WW_pos {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (f0 : ∀ y, 0 ≤ f y) : PosIn (WW hf) := by
  refine ⟨fun y => ?_, WW_in hf⟩
  change 0 ≤ ww f y
  by_cases k : f y = 0
  · simp [ww, k]
  · have : 0 < y 3 := hf.2.2 (subset_tsupport f k)
    have := f0 y
    unfold ww; positivity

lemma WW_abs {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) : absT (WW hf) = WW (abs_inside hf) := by
  ext y
  change |ww f y| = ww (fun y => |f y|) y
  by_cases k : f y = 0
  · simp [ww, k]
  · have : 0 < y 3 := hf.2.2 (subset_tsupport f k)
    unfold ww; rw [abs_mul, abs_of_pos (by positivity)]

lemma chiH_eq {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) {a : ℝ} (a0 : 0 < a) (J : ℝ) (φ : Site → ℝ) : chiH J a f φ = chi J a (WW hf) φ := by
  unfold chiH chi
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  change _ = _ * (((a * (x 3 : ℝ)) ^ 3)⁻¹ * f (fun i => a * x i) * φ x)
  by_cases k : f (fun i => a * x i) = 0
  · rw [k]; ring
  · have : 0 < a * (x 3 : ℝ) := hf.2.2 (subset_tsupport f k)
    have h3 : (x 3 : ℝ) ≠ 0 := (pos_of_mul_pos_right this a0.le).ne'
    field_simp

/-- The two combinations in one field. -/
lemma chi_HH {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) {a : ℝ} (a0 : 0 < a) (J : ℝ) (φ : Site → ℝ) :
    chi J a (HH (WW hf) (WW hh)) φ = chiH J a f (fun x => (φ x + φ (flp x)) / √2) + chiH J a h (fun x => (φ x - φ (flp x)) / √2) := by
  classical
  rw [chiH_eq hf a0, chiH_eq hh a0]
  obtain ⟨R1, -, h1, -⟩ := test_sup (WW hf)
  obtain ⟨R2, -, h2, -⟩ := test_sup (WW hh)
  obtain ⟨V', hV'⟩ := ptr_fin a0 (max R1 R2)
  set n := V'.sup nrm
  have hV : ∀ x ∉ zb n, max R1 R2 ≤ ‖ptr a x‖ := fun x hx => hV' x fun k => hx (mem_zb.2 (Finset.le_sup (f := nrm) k))
  have o1 : ∀ x ∉ zb n, WW hf (ptr a x) = 0 := fun x hx => h1 _ ((le_max_left _ _).trans (hV x hx))
  have o2 : ∀ x ∉ zb n, WW hh (ptr a x) = 0 := fun x hx => h2 _ ((le_max_right _ _).trans (hV x hx))
  have tp : ∀ x, FlatTriviality.th (ptr a x) = ptr a (flp x) := fun x => by
    ext i; rw [th_app]; unfold ptr flp
    by_cases h : i = 3
    · subst h; simp
    · simp [h]
  have fo : ∀ x, x ∉ zb n → flp x ∉ zb n := fun x hx k => hx (by rw [← flp_flp x]; exact flp_zb k)
  rw [chi_fin _ (V := zb n) o1, chi_fin _ (V := zb n) o2, chi_fin _ (V := zb n) fun x hx => by
    rw [HH_app, tp, o1 x hx, o2 x hx, o1 _ (fo x hx), o2 _ (fo x hx)]; ring]
  unfold lin
  have e : ∀ x, √J * a ^ 3 * HH (WW hf) (WW hh) (ptr a x) * φ x = √J * a ^ 3 * (1 / √2 * ((WW hf (ptr a x) + WW hh (ptr a x)) * φ x))
      + √J * a ^ 3 * (1 / √2 * ((WW hf (ptr a (flp x)) - WW hh (ptr a (flp x))) * φ (flp (flp x)))) := fun x => by rw [HH_app, tp, flp_flp]; ring
  simp only [e, Finset.sum_add_distrib]
  rw [sum_flp n fun x => √J * a ^ 3 * (1 / √2 * ((WW hf (ptr a x) - WW hh (ptr a x)) * φ (flp x))), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-! ### Laws -/

/-- The law of a linear combination of the components of a limit. -/
lemma gauss_lim {k : ℕ} {X : ℕ → Cfg → Fin k → ℝ} {P : ℕ → ProbabilityMeasure Cfg} {ν : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, Tendsto (fun n => ∫ φ, F (X n φ) ∂(P n : Measure Cfg)) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin k → ℝ))))) (c : Fin k → ℝ) {V : ℕ → ℝ} {C : ℝ}
    (Vb : ∀ᶠ n in atTop, V n ∈ Set.Icc 0 C) (ch : ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * ∑ i, c i * X n φ i : ℝ) * Complex.I) ∂(P n : Measure Cfg) - (Real.exp (-V n * u ^ 2 / 2) : ℂ)) atTop (𝓝 0)) :
    ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  obtain ⟨-, hv⟩ := mom_lim lim c Vb ch
  set v := ∫ x, (∑ i, c i * x i) ^ 2 ∂(ν : Measure (Fin k → ℝ))
  have v0 : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  refine ⟨v.toNNReal, ?_⟩
  have mc : Measurable fun x : Fin k → ℝ => ∑ i, c i * x i := by fun_prop
  have pm : IsProbabilityMeasure ((ν : Measure (Fin k → ℝ)).map fun x => ∑ i, c i * x i) := (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun ?_
  ext u
  rw [charFun_gaussianReal, charFun_apply_real, integral_map mc.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  let E : BoundedContinuousFunction (Fin k → ℝ) ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I)) (by fun_prop) 1 fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have q : Tendsto (fun n => (Real.exp (-V n * u ^ 2 / 2) : ℂ)) atTop (𝓝 (∫ x, Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I) ∂(ν : Measure (Fin k → ℝ)))) := by
    have := (lim E).sub (ch u)
    rw [sub_zero] at this
    exact this.congr fun n => sub_sub_cancel _ _
  have l3 : Tendsto (fun m => (Real.exp (-V m * u ^ 2 / 2) : ℂ)) atTop (𝓝 (Real.exp (-v * u ^ 2 / 2) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((hv.neg.mul_const _).div_const 2))
  have e := tendsto_nhds_unique q l3
  have e' : ∫ x, Complex.exp ((u : ℂ) * ((∑ i, c i * x i : ℝ) : ℂ) * Complex.I) ∂(ν : Measure (Fin k → ℝ)) = (Real.exp (-v * u ^ 2 / 2) : ℂ) := by
    rw [← e]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change _ = Complex.exp ((u * ∑ i, c i * x i : ℝ) * Complex.I)
    push_cast; rfl
  rw [e', Real.coe_toNNReal v v0]
  push_cast; congr 1; ring

/-- Linear combinations of test functions. -/
lemma chi_comb {k : ℕ} {J a : ℝ} (a0 : 0 < a) (F : Fin k → Test) (c : Fin k → ℝ) (φ : Cfg) : chi J a (∑ i, c i • F i) φ = ∑ i, c i * chi J a (F i) φ := by
  classical
  choose V hV using fun i => fin_scale a0 (F i)
  set W := Finset.univ.biUnion V
  have o : ∀ i, ∀ x ∉ W, F i (ptr a x) = 0 := fun i x hx => hV i x fun k => hx (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, k⟩)
  have ap : ∀ y, (∑ i, c i • F i : Test) y = ∑ i, c i * F i y := fun y => by
    rw [CompactlySupportedContinuousMap.sum_apply]; rfl
  rw [chi_fin _ (V := W) fun x hx => by rw [ap]; exact Finset.sum_eq_zero fun i _ => by rw [o i x hx, mul_zero]]
  simp only [fun i => chi_fin (J := J) (a := a) (F i) (o i) φ]
  unfold lin
  simp only [Finset.mul_sum, ap, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

lemma comb_in {k : ℕ} {F : Fin k → Test} (hF : ∀ i, In (F i)) (c : Fin k → ℝ) : In (∑ i, c i • F i) := by
  have cl : IsClosed (⋃ i, tsupport (F i)) := isClosed_iUnion_of_finite fun i => isClosed_tsupport _
  refine (closure_minimal (fun y hy => ?_) cl).trans (Set.iUnion_subset hF)
  have ap : (∑ i, c i • F i : Test) y = ∑ i, c i * F i y := by rw [CompactlySupportedContinuousMap.sum_apply]; rfl
  rw [Function.mem_support, ap] at hy
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ (right_ne_zero_of_mul hi)⟩

section main
variable {ρ ρ' : Measure ℝ} (M : Mod ρ ρ') (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (kl : Le K) (hK : ∀ J x y, 0 ≤ J → HS x → HS y → K J (-2) x y = fl J.toNNReal x y)

include g kl in
lemma chi_L2 {J a : ℝ} (hJ : 0 ≤ J) (a0 : 0 < a) {σ : ProbabilityMeasure (Site → ℝ)} (hσ : AdsState ρ (K J (-2)) σ) (F : Test) (z : ℝ) : Measurable (fun φ => chi J a F φ / z) ∧ MemLp (fun φ => chi J a F φ / z) 2 (σ : Measure Cfg) := by
  obtain ⟨V, hV⟩ := fin_scale a0 F
  have e : (fun φ : Cfg => chi J a F φ / z) = fun φ => z⁻¹ * lin V (fun x => √J * a ^ 3 * F (ptr a x)) φ := by ext φ; rw [chi_fin F hV]; ring
  rw [e]
  have h := lin_loc V fun x => √J * a ^ 3 * F (ptr a x)
  exact ⟨h.1.measurable.const_mul _, ((memLp_two_iff_integrable_sq h.1.aestronglyMeasurable).2 (by simpa only [sq] using lin_II g kl hJ hσ V _ _)).const_mul _⟩

include M g g2 kl hK in
/-- **The half-space model in units of `ζ(a)^(1/2)`**: limits exist, are Gaussian, and their covariances are the limits of the covariances. -/
theorem half_law {J : ℝ} (hJ : Critical ρ J) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) (cr : Slow ρ J a) {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hσ : ∀ n, AdsState ρ (K J (-2)) (σ n))
    {k : ℕ} {F : Fin k → Test} (hF : ∀ i, In (F i)) :
    (∃ ms : ℕ → ℕ, StrictMono ms ∧ ∃ ν : ProbabilityMeasure (Fin k → ℝ), ∀ G : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun n => ∫ φ, G (fun i => chi J (a (ms n)) (F i) φ / √(zeta ρ J (a (ms n)))) ∂(σ (ms n) : Measure (Site → ℝ))) atTop (𝓝 (∫ x, G x ∂(ν : Measure (Fin k → ℝ))))) ∧
    ∀ ms : ℕ → ℕ, StrictMono ms → ∀ ν : ProbabilityMeasure (Fin k → ℝ), (∀ G : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun n => ∫ φ, G (fun i => chi J (a (ms n)) (F i) φ / √(zeta ρ J (a (ms n)))) ∂(σ (ms n) : Measure (Site → ℝ))) atTop (𝓝 (∫ x, G x ∂(ν : Measure (Fin k → ℝ))))) →
      (∀ c : Fin k → ℝ, ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v) ∧
      ∀ i j, Integrable (fun x => x i * x j) (ν : Measure (Fin k → ℝ)) ∧
        Tendsto (fun n => (zeta ρ J (a (ms n)))⁻¹ * ∫ φ, chi J (a (ms n)) (F i) φ * chi J (a (ms n)) (F j) φ ∂(σ (ms n) : Measure (Site → ℝ))) atTop (𝓝 (∫ x, x i * x j ∂(ν : Measure (Fin k → ℝ)))) := by
  have J0 : 0 < J := hJ.1.1
  have N := fun {F : Test} (hF : In F) => chi_near M g g2 kl hK hJ ap a0 cr hσ hF
  have L2 := fun n (F : Test) => chi_L2 g kl J0.le (ap n) (hσ n) F √(zeta ρ J (a n))
  have z0 : ∀ᶠ n in atTop, 0 < zeta ρ J (a n) := by
    have T := (transform_of M).2 J hJ
    filter_upwards [a0.eventually_lt_const Real.pi_pos] with n hn using T.2.2.2.2.2.2.1 _ (ap n) hn
  constructor
  · obtain ⟨ms, ν, h1, h2⟩ := exist_law (P := σ) (X := fun n φ i => chi J (a n) (F i) φ / √(zeta ρ J (a n))) (fun n => measurable_pi_iff.2 fun i => (L2 n (F i)).1)
      (fun n i => (L2 n (F i)).2.integrable_sq) fun i => (N (hF i)).1
    exact ⟨ms, h1, ν, h2⟩
  · intro ms hms ν lim
    have comb : ∀ c : Fin k → ℝ, ∃ C, (∀ᶠ n in atTop, ∫ φ, (∑ i, c i * (chi J (a (ms n)) (F i) φ / √(zeta ρ J (a (ms n))))) ^ 2 ∂(σ (ms n) : Measure Cfg) ∈ Set.Icc 0 C) ∧
        ∀ u : ℝ, Tendsto (fun n => ∫ φ, Complex.exp ((u * ∑ i, c i * (chi J (a (ms n)) (F i) φ / √(zeta ρ J (a (ms n)))) : ℝ) * Complex.I) ∂(σ (ms n) : Measure Cfg)
          - (Real.exp (-(∫ φ, (∑ i, c i * (chi J (a (ms n)) (F i) φ / √(zeta ρ J (a (ms n))))) ^ 2 ∂(σ (ms n) : Measure Cfg)) * u ^ 2 / 2) : ℂ)) atTop (𝓝 0) := fun c => by
      obtain ⟨⟨C, hC⟩, b⟩ := N (comb_in hF c)
      have e : ∀ n φ, chi J (a n) (∑ i, c i • F i) φ / √(zeta ρ J (a n)) = ∑ i, c i * (chi J (a n) (F i) φ / √(zeta ρ J (a n))) := fun n φ => by
        rw [chi_comb (ap n), Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      simp only [e] at hC b
      exact ⟨C, (hms.tendsto_atTop.eventually hC).mono fun n h => ⟨integral_nonneg fun _ => sq_nonneg _, h⟩, fun u => (b u).comp hms.tendsto_atTop⟩
    refine ⟨fun c => ?_, fun i j => ?_⟩
    · obtain ⟨C, h1, h2⟩ := comb c
      exact gauss_lim lim c h1 h2
    · have one : ∀ e : ℝ, Integrable (fun x => (x i + e * x j) ^ 2) (ν : Measure (Fin k → ℝ)) ∧
          Tendsto (fun n => ∫ φ, (chi J (a (ms n)) (F i) φ / √(zeta ρ J (a (ms n))) + e * (chi J (a (ms n)) (F j) φ / √(zeta ρ J (a (ms n))))) ^ 2 ∂(σ (ms n) : Measure Cfg)) atTop (𝓝 (∫ x, (x i + e * x j) ^ 2 ∂(ν : Measure (Fin k → ℝ)))) := fun e => by
        classical
        set c : Fin k → ℝ := fun l => (if l = i then 1 else 0) + e * if l = j then 1 else 0
        have s : ∀ x : Fin k → ℝ, ∑ l, c l * x l = x i + e * x j := fun x => by
          simp only [c, add_mul, Finset.sum_add_distrib, mul_assoc, ite_mul, one_mul, zero_mul, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        obtain ⟨C, h1, h2⟩ := comb c
        have key := mom_lim lim c h1 h2
        simp only [s] at key
        exact key
      obtain ⟨i1, l1⟩ := one 1
      obtain ⟨i2, l2⟩ := one (-1)
      have e : ∀ a b : ℝ, a * b = 1 / 4 * ((a + 1 * b) ^ 2 - (a + -1 * b) ^ 2) := fun a b => by ring
      refine ⟨((i1.sub i2).const_mul (1 / 4)).congr (ae_of_all _ fun x => (e (x i) (x j)).symm), ?_⟩
      have e1 : ∫ x : Fin k → ℝ, x i * x j ∂(ν : Measure (Fin k → ℝ)) = 1 / 4 * (∫ x : Fin k → ℝ, (x i + 1 * x j) ^ 2 ∂(ν : Measure (Fin k → ℝ)) - ∫ x : Fin k → ℝ, (x i + -1 * x j) ^ 2 ∂(ν : Measure (Fin k → ℝ))) := by
        rw [← integral_sub i1 i2, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => e (x i) (x j))
      rw [e1]
      refine ((l1.sub l2).const_mul (1 / 4)).congr' ?_
      filter_upwards [hms.tendsto_atTop.eventually z0] with n zn
      have I : ∀ e : ℝ, Integrable (fun φ : Cfg => (chi J (a (ms n)) (F i) φ / √(zeta ρ J (a (ms n))) + e * (chi J (a (ms n)) (F j) φ / √(zeta ρ J (a (ms n))))) ^ 2) (σ (ms n) : Measure Cfg) := fun e =>
        ((L2 (ms n) (F i)).2.add ((L2 (ms n) (F j)).2.const_mul e)).integrable_sq
      rw [← integral_sub (I 1) (I (-1)), ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      dsimp only
      rw [← e, div_mul_div_comm, Real.mul_self_sqrt zn.le]; ring

include M g g2 kl hK in
/-- **Theorem conf in units of `ζ(a)^(1/2)`.** -/
theorem conf_crit : ConfCrit ρ K := fun J hJ a ap a0 cr => by
  refine ⟨fun μ hμ => ⟨fun f hf => ?_, fun f h hf hh => ?_⟩, fun σ hσ k f hf => ?_⟩
  · have := (critA_of M J hJ a ap a0 cr).2.2.2 μ hμ (WW hf)
    rw [← covA_half hf hf] at this
    simpa only [chiH_eq hf (ap _)] using this
  · have := (critA_of M J hJ a ap a0 cr).2.2.2 μ hμ (HH (WW hf) (WW hh))
    rw [massless_eq, HH_cov hf hh, mul_add, ← covA_eq, ← covA_eq, neg_add, add_div, Real.exp_add] at this
    refine (Tendsto.congr (fun n => ?_) this).trans (by push_cast; exact le_rfl)
    simp only [chi_HH hf hh (ap n)]
  · obtain ⟨h1, h2⟩ := half_law M g g2 kl hK hJ ap a0 cr hσ fun i => WW_in (hf i)
    simp only [fun n i φ => chiH_eq (hf i) (ap n) J φ]
    refine ⟨h1, fun ms hms ν lim => ?_⟩
    obtain ⟨k1, k2⟩ := h2 ms hms ν lim
    refine ⟨k1, fun i j => ?_⟩
    obtain ⟨i1, l1⟩ := k2 i j
    have B := fun (ε : ℝ) (ε0 : 0 < ε) => hms.tendsto_atTop.eventually (refl_crit M g g2 kl hK J hJ a ap a0 cr σ hσ (WW (hf i)) (WW (hf j)) (WW_in (hf i)) (WW_in (hf j)) ε ε0)
    refine ⟨i1, fun p q => ?_, ?_⟩
    · have P := WW_pos (hf i) p
      have Q := WW_pos (hf j) q
      rw [covA_half (hf i) (hf j), covA_two (hf i) (hf j)]
      constructor
      · refine le_of_forall_sub_le fun ε ε0 => ge_of_tendsto l1 ((B ε ε0).mono fun n h => (h.2 P Q).1)
      · refine le_of_forall_pos_le_add fun ε ε0 => le_of_tendsto l1 ((B ε ε0).mono fun n h => (h.2 P Q).2)
    · rw [covA_half (hf i) (hf j), covA_half (abs_inside (hf i)) (abs_inside (hf j)), covA_two (abs_inside (hf i)) (abs_inside (hf j)), ← WW_abs (hf i), ← WW_abs (hf j), sub_sub_cancel]
      exact le_of_forall_pos_le_add fun ε ε0 => le_of_tendsto (l1.sub_const _).abs ((B ε ε0).mono fun n h => h.1)

end main
end RealTime.Gap
