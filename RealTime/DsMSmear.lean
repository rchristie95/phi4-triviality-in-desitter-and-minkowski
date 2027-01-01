import RealTime.DsMOsc

/-!
# The smeared mode functions

For a test function `g` on Minkowski space, supported away from `x₀ = 0`, `wM m g s` is the vector `∫ g(x) kM m (x₀ + s, x⃗) dx`; it exists also for real `s`, in particular
for `s = 0`, because of the bound `Jo_bd`.  `wM_cont`: continuity up to the boundary; `wM_eq`: the integral for `Im s > 0`.
-/

open MeasureTheory Filter Topology DSTriviality.Mink
open scoped RealInnerProductSpace ComplexConjugate ContDiff

namespace RealTime.DsM

variable {m : ℝ} {g : (Fin 4 → ℝ) → ℝ} {s : ℂ} {δ B : ℝ}

/-- The point `(x₀ + s, x⃗)`. -/
noncomputable def tpt (s : ℂ) (x : Fin 4 → ℝ) : Fin 4 → ℂ := ![x 0 + s, x 1, x 2, x 3]

lemma tpt_spi (s : ℂ) (x) : spi (tpt s x) = 0 := by ext i; fin_cases i <;> simp [spi, sp, tpt]
lemma tpt_gap (s : ℂ) (x) : gap (tpt s x) = s.im := by unfold gap; rw [tpt_spi]; simp [tpt]
lemma tpt_tb (h : 0 < s.im) (x) : Tb (tpt s x) := by unfold Tb; rw [tpt_spi]; simpa [tpt] using h

/-- The smeared integrand. -/
noncomputable def sm (m : ℝ) (g : (Fin 4 → ℝ) → ℝ) (s : ℂ) (p : P) (t : ℝ) : ℂ :=
  ((4 * Real.pi ^ 2)⁻¹ : ℝ) * ((√‖p‖ : ℂ) * ((cM m t : ℂ) * (Complex.exp (Complex.I * (s * (‖p‖ * Real.cosh t : ℝ))) * Jo (3 / 2) g s (‖p‖ * Real.cosh t) p)))

lemma ig_tpt (s x p t) : ig m (tpt s x) p t = ((4 * Real.pi ^ 2)⁻¹ : ℝ) * ((√‖p‖ : ℂ) * ((cM m t : ℂ) * (Complex.exp (Complex.I * (s * (‖p‖ * Real.cosh t : ℝ))) * (pw (3 / 2) s x * Ex (‖p‖ * Real.cosh t) p x)))) := by
  have e : mo (tpt s x) p t = Complex.exp (Complex.I * (s * (‖p‖ * Real.cosh t : ℝ))) * Ex (‖p‖ * Real.cosh t) p x := by
    unfold mo Ex; rw [← Complex.exp_add]; simp only [tpt, Matrix.cons_val]; congr 1; ring
  have e' : amp (tpt s x 0) = pw (3 / 2) s x := rfl
  unfold ig; rw [e, e']; ring

lemma sm_eq (g s p t) : sm m g s p t = ∫ x, (g x : ℂ) * ig m (tpt s x) p t := by
  have e : ∀ x, (g x : ℂ) * ig m (tpt s x) p t = (((4 * Real.pi ^ 2)⁻¹ : ℝ) * ((√‖p‖ : ℂ) * ((cM m t : ℂ) * Complex.exp (Complex.I * (s * (‖p‖ * Real.cosh t : ℝ)))))) * ((g x : ℂ) * (pw (3 / 2) s x * Ex (‖p‖ * Real.cosh t) p x)) := fun x => by
    rw [ig_tpt]; ring
  simp only [e]; rw [integral_const_mul]; unfold sm Jo; ring

/-- The constant of the bound. -/
noncomputable def CS (g : (Fin 4 → ℝ) → ℝ) (δ B : ℝ) : ℝ := (4 * Real.pi ^ 2)⁻¹ * CJ g δ B

lemma CS_nonneg (h : Tf g) (d : 0 < δ) (o : Ok g s δ B) : 0 ≤ CS g δ B := by
  have := (norm_nonneg _).trans (Jo_bd h d o 0 0)
  have pi0 := Real.pi_pos
  have : 0 ≤ CJ g δ B := by simpa using this
  unfold CS; positivity

lemma sm_bd (h : Tf g) (d : 0 < δ) (o : Ok g s δ B) (p t) : ‖sm m g s p t‖ ≤ CS g δ B * Dk (kap m) p t := by
  have pi0 := Real.pi_pos
  have c := Real.cosh_pos t
  have j := Jo_bd h d o (‖p‖ * Real.cosh t) p
  have j0 := (norm_nonneg _).trans j
  have e : ‖Complex.exp (Complex.I * (s * (‖p‖ * Real.cosh t : ℝ)))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.I_mul_re, Complex.im_mul_ofReal]
    have := mul_nonneg o.1 (mul_nonneg (norm_nonneg p) c.le); linarith
  unfold sm
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
  have cc := cM_le m t
  calc _ ≤ (4 * Real.pi ^ 2)⁻¹ * (√‖p‖ * (Real.cosh (kap m * t) * (1 * (CJ g δ B * (1 + (‖p‖ * Real.cosh t) ^ 2)⁻¹)))) := by gcongr
    _ = _ := by unfold CS Dk; ring

lemma sm_meas (m) (h : Tf g) (s) : StronglyMeasurable fun z : P × ℝ => sm m g s z.1 z.2 := by
  have J : StronglyMeasurable fun z : P × ℝ => Jo (3 / 2) g s (‖z.1‖ * Real.cosh z.2) z.1 := by
    refine StronglyMeasurable.integral_prod_right (f := fun (z : P × ℝ) x => (g x : ℂ) * (pw (3 / 2) s x * Ex (‖z.1‖ * Real.cosh z.2) z.1 x)) (Measurable.stronglyMeasurable ?_)
    have e : Continuous fun y : (P × ℝ) × (Fin 4 → ℝ) => Ex (‖y.1.1‖ * Real.cosh y.1.2) y.1.1 y.2 := by
      unfold Ex
      have a : ∀ i : Fin 4, Continuous fun y : (P × ℝ) × (Fin 4 → ℝ) => (y.2 i : ℂ) := fun i => by fun_prop
      have b : ∀ i : Fin 3, Continuous fun y : (P × ℝ) × (Fin 4 → ℝ) => (y.1.1 i : ℂ) := fun i => by fun_prop
      have c : Continuous fun y : (P × ℝ) × (Fin 4 → ℝ) => ((‖y.1.1‖ * Real.cosh y.1.2 : ℝ) : ℂ) := by fun_prop
      have d : Continuous fun y : (P × ℝ) × (Fin 4 → ℝ) => (y.2 0 : ℂ) * ((‖y.1.1‖ * Real.cosh y.1.2 : ℝ) : ℂ) - ((y.2 1 : ℂ) * (y.1.1 0 : ℂ) + (y.2 2 : ℂ) * (y.1.1 1 : ℂ) + (y.2 3 : ℂ) * (y.1.1 2 : ℂ)) :=
        ((a 0).mul c).sub ((((a 1).mul (b 0)).add ((a 2).mul (b 1))).add ((a 3).mul (b 2)))
      exact Complex.continuous_exp.comp (continuous_const.mul d)
    exact (Complex.measurable_ofReal.comp (h.1.continuous.measurable.comp measurable_snd)).mul (((pw_meas _ s).comp measurable_snd).mul e.measurable)
  unfold sm
  have a : Continuous fun z : P × ℝ => (√‖z.1‖ : ℂ) := by fun_prop
  have b : Continuous fun z : P × ℝ => (cM m z.2 : ℂ) := Complex.continuous_ofReal.comp ((cM_cont m).comp continuous_snd)
  have c : Continuous fun z : P × ℝ => Complex.exp (Complex.I * (s * (‖z.1‖ * Real.cosh z.2 : ℝ))) := by fun_prop
  exact (a.stronglyMeasurable.mul (b.stronglyMeasurable.mul (c.stronglyMeasurable.mul J))).const_mul _

lemma Wp_mem (km : kap m < 3 / 2) (h : Tf g) (d : 0 < δ) (o : Ok g s δ B) : MemLp (fun p => ∫ t, sm m g s p t) 2 cone := by
  have C0 := CS_nonneg h d o
  refine ((Ek_mem (kap_nonneg m) km).const_mul (CS g δ B)).mono (StronglyMeasurable.integral_prod_right (f := fun p t => sm m g s p t) (sm_meas m h s)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  by_cases hp : p = 0
  · subst hp
    have : ∀ t, sm m g s 0 t = 0 := fun t => by unfold sm; simp
    simp only [this, integral_zero, norm_zero]; exact norm_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg C0 (Ek_nonneg _ _))]
  unfold Ek; rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((Dk_int (kap_nonneg m) km hp).const_mul _) (ae_of_all _ fun t => sm_bd h d o p t)

/-- The smeared vector. -/
noncomputable def wM (m : ℝ) (g : (Fin 4 → ℝ) → ℝ) (s : ℂ) : OneP := open Classical in if h : MemLp (fun p => ∫ t, sm m g s p t) 2 cone then h.toLp _ else 0

lemma sm_pair_int (km : kap m < 3 / 2) (h : Tf g) (d : 0 < δ) (o : Ok g s δ B) (ψ : OneP) : Integrable (fun z : P × ℝ => conj (ψ z.1) * sm m g s z.1 z.2) (cone.prod volume) := by
  refine ((joint_int (kap_nonneg m) km (Lp.memLp ψ)).const_mul (CS g δ B)).mono' ?_ (ae_of_all _ fun z => ?_)
  · have a : AEStronglyMeasurable (fun z : P × ℝ => conj (ψ z.1)) (cone.prod volume) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ)).comp_fst
    exact a.mul (sm_meas m h s).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_conj]
    calc _ ≤ ‖ψ z.1‖ * (CS g δ B * Dk (kap m) z.1 z.2) := mul_le_mul_of_nonneg_left (sm_bd h d o _ _) (norm_nonneg _)
      _ = _ := by ring

lemma wM_pair (km : kap m < 3 / 2) (h : Tf g) (d : 0 < δ) (o : Ok g s δ B) (ψ : OneP) : inner ℂ ψ (wM m g s) = ∫ z : P × ℝ, conj (ψ z.1) * sm m g s z.1 z.2 ∂cone.prod volume := by
  have M := Wp_mem km h d o
  rw [integral_prod _ (sm_pair_int km h d o ψ), ip_eq]
  unfold wM; rw [dite_eq_left M]
  refine integral_congr_ae ?_
  filter_upwards [M.coeFn_toLp] with p hp
  rw [hp, integral_const_mul]

/-- **Continuity up to the boundary.** -/
theorem wM_cont (km : kap m < 3 / 2) (h : Tf g) (d : 0 < δ) {S : Set ℂ} (o : ∀ s ∈ S, Ok g s δ B) (ψ : OneP) : ContinuousOn (fun s => inner ℂ ψ (wM m g s)) S := by
  refine ContinuousOn.congr (f := fun s => ∫ z : P × ℝ, conj (ψ z.1) * sm m g s z.1 z.2 ∂cone.prod volume) ?_ fun s hs => wM_pair km h d (o s hs) ψ
  refine continuousOn_of_dominated (bound := fun z : P × ℝ => CS g δ B * (‖ψ z.1‖ * Dk (kap m) z.1 z.2)) (fun s hs => (sm_pair_int km h d (o s hs) ψ).aestronglyMeasurable) (fun s hs => ae_of_all _ fun z => ?_)
    ((joint_int (kap_nonneg m) km (Lp.memLp ψ)).const_mul _) (ae_of_all _ fun z => ?_)
  · rw [norm_mul, Complex.norm_conj]
    calc _ ≤ ‖ψ z.1‖ * (CS g δ B * Dk (kap m) z.1 z.2) := mul_le_mul_of_nonneg_left (sm_bd h d (o s hs) _ _) (norm_nonneg _)
      _ = _ := by ring
  · have J : ContinuousOn (fun s => Jo (3 / 2) g s (‖z.1‖ * Real.cosh z.2) z.1) S := by
      unfold Jo
      refine continuousOn_of_dominated (bound := fun x => (δ ^ (3 / 2 : ℝ) + B ^ (3 / 2 : ℝ)) * ‖g x‖) (fun s hs => (Jo_int h d (o s hs) _ _ _).aestronglyMeasurable) (fun s hs => ae_of_all _ (Jo_le1 d (o s hs) _ _ _)) (h.int.norm.const_mul _) (ae_of_all _ fun x => ?_)
      by_cases k : g x = 0
      · simp only [k, Complex.ofReal_zero, zero_mul]; exact continuousOn_const
      · refine continuousOn_const.mul (ContinuousOn.mul (fun s hs => ?_) continuousOn_const)
        have sl : -Complex.I * (x 0 + s) ∈ Complex.slitPlane := by
          refine slit_of (by simpa using (o s hs).1) fun q => ?_
          have := ((o s hs).2 x (subset_tsupport _ k)).1; rw [q, norm_zero] at this; linarith
        unfold pw
        have c : ContinuousAt (fun s : ℂ => -Complex.I * ((x 0 : ℂ) + s)) s := (by fun_prop : Continuous fun s : ℂ => -Complex.I * ((x 0 : ℂ) + s)).continuousAt
        exact (ContinuousAt.comp (g := fun z : ℂ => z ^ ((3 / 2 : ℝ) : ℂ)) (f := fun s : ℂ => -Complex.I * ((x 0 : ℂ) + s)) (continuousAt_cpow_const sl) c).continuousWithinAt
    unfold sm
    exact continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.mul ((by fun_prop : Continuous fun s : ℂ => Complex.exp (Complex.I * (s * (‖z.1‖ * Real.cosh z.2 : ℝ)))).continuousOn.mul J))))

/-- For `Im s > 0` the smeared vector is the integral. -/
theorem wM_eq (km : kap m < 3 / 2) (h : Tf g) (d : 0 < δ) (o : Ok g s δ B) (s0 : 0 < s.im) (ψ : OneP) : inner ℂ ψ (wM m g s) = ∫ x, (g x : ℂ) * inner ℂ ψ (kM m (tpt s x)) := by
  set A := δ ^ (3 / 2 : ℝ) + B ^ (3 / 2 : ℝ) with hA
  have I : Integrable (Function.uncurry fun (z : P × ℝ) x => (g x : ℂ) * (conj (ψ z.1) * ig m (tpt s x) z.1 z.2)) ((cone.prod volume).prod volume) := by
    have pi0 := Real.pi_pos
    refine (((joint_int (kap_nonneg m) km (Lp.memLp ψ)).mul_prod h.int.norm).const_mul ((4 * Real.pi ^ 2)⁻¹ * A * (1 + 2 / s.im ^ 2))).mono' ?_ (ae_of_all _ fun y => ?_)
    · have a : AEStronglyMeasurable (fun y : (P × ℝ) × (Fin 4 → ℝ) => conj (ψ y.1.1)) ((cone.prod volume).prod volume) :=
        ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ)).comp_fst (ν := (volume : Measure ℝ))).comp_fst (ν := (volume : Measure (Fin 4 → ℝ)))
      have b : Measurable fun y : (P × ℝ) × (Fin 4 → ℝ) => ig m (tpt s y.2) y.1.1 y.1.2 := by
        simp only [ig_tpt]
        have c1 : Measurable fun y : (P × ℝ) × (Fin 4 → ℝ) => (cM m y.1.2 : ℂ) := (Complex.continuous_ofReal.comp ((cM_cont m).comp (by fun_prop : Continuous fun y : (P × ℝ) × (Fin 4 → ℝ) => y.1.2))).measurable
        have c2 := (pw_meas (3 / 2) s).comp (measurable_snd : Measurable fun y : (P × ℝ) × (Fin 4 → ℝ) => y.2)
        have c3 : Measurable fun y : (P × ℝ) × (Fin 4 → ℝ) => Ex (‖y.1.1‖ * Real.cosh y.1.2) y.1.1 y.2 := by unfold Ex; fun_prop
        have c4 : Measurable fun y : (P × ℝ) × (Fin 4 → ℝ) => (√‖y.1.1‖ : ℂ) := by fun_prop
        have c5 : Measurable fun y : (P × ℝ) × (Fin 4 → ℝ) => Complex.exp (Complex.I * (s * (‖y.1.1‖ * Real.cosh y.1.2 : ℝ))) := by fun_prop
        exact (c4.mul (c1.mul (c5.mul (c2.mul c3)))).const_mul _
      exact ((Complex.measurable_ofReal.comp (h.1.continuous.measurable.comp measurable_snd)).aestronglyMeasurable).mul (a.mul b.aestronglyMeasurable)
    · simp only [Function.uncurry]
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real]
      by_cases k : g y.2 = 0
      · simp [k]
      have am : ‖amp (tpt s y.2 0)‖ ≤ A := by
        change ‖pw (3 / 2) s y.2‖ ≤ A
        rw [pw_norm]; exact two_side d (o.2 _ (subset_tsupport _ k)).1 (o.2 _ (subset_tsupport _ k)).2
      have := ig_bd (m := m) (w := tpt s y.2) s0 (tpt_gap s y.2).ge am y.1.1 y.1.2
      calc _ ≤ ‖g y.2‖ * (‖ψ y.1.1‖ * ((4 * Real.pi ^ 2)⁻¹ * A * (1 + 2 / s.im ^ 2) * Dk (kap m) y.1.1 y.1.2)) := by gcongr
        _ = _ := by ring
  rw [wM_pair km h d o]
  have e1 : ∀ z : P × ℝ, conj (ψ z.1) * sm m g s z.1 z.2 = ∫ x, (g x : ℂ) * (conj (ψ z.1) * ig m (tpt s x) z.1 z.2) := fun z => by
    rw [sm_eq, ← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  simp only [e1]
  rw [integral_integral_swap I]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [integral_const_mul, kM_pair km ψ (tpt_tb s0 x)]

/-- Real shifts are translations of the test function. -/
lemma wM_shift (m : ℝ) (g : (Fin 4 → ℝ) → ℝ) (c : ℝ) : wM m g (c : ℂ) = wM m (fun x => g (x - Pi.single 0 c)) 0 := by
  have e : sm m g (c : ℂ) = sm m (fun x => g (x - Pi.single 0 c)) 0 := funext fun p => funext fun t => by
    unfold sm; rw [← Jo_shift]; simp
  unfold wM; rw [e]

/-- On the boundary the support has to avoid `x₀ = 0`. -/
lemma ok_near (h : Tf g) (n : ∀ x ∈ tsupport g, x 0 ≠ 0) : ∃ δ B, 0 < δ ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1, Ok g (Complex.I * ε) δ B := by
  rcases (tsupport g).eq_empty_or_nonempty with k | k
  · exact ⟨1, 1, one_pos, fun ε he => ⟨by simpa using he.1, fun x hx => by rw [k] at hx; exact hx.elim⟩⟩
  have c : Continuous fun x : Fin 4 → ℝ => |x 0| := by fun_prop
  obtain ⟨x0, h0, m0⟩ := h.2.isCompact.exists_isMinOn k c.continuousOn
  obtain ⟨x1, h1, m1⟩ := h.2.isCompact.exists_isMaxOn k c.continuousOn
  refine ⟨|x0 0|, |x1 0| + 1, abs_pos.2 (n x0 h0), fun ε he => ⟨by simpa using he.1, fun x hx => ⟨?_, ?_⟩⟩⟩
  · refine (m0 hx).trans ?_
    have := Complex.abs_re_le_norm ((x 0 : ℂ) + Complex.I * ε); simpa using this
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real]; exact m1 hx
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg he.1]; exact he.2

/-- **The boundary value**: the inner products with the smeared vector are limits from the tube. -/
theorem wM_lim (km : kap m < 3 / 2) (h : Tf g) (n : ∀ x ∈ tsupport g, x 0 ≠ 0) (ψ : OneP) :
    Tendsto (fun ε : ℝ => ∫ x, (g x : ℂ) * inner ℂ ψ (kM m (tpt (Complex.I * ε) x))) (𝓝[>] 0) (𝓝 (inner ℂ ψ (wM m g 0))) := by
  obtain ⟨δ, B, d, o⟩ := ok_near h n
  have c := wM_cont km h d (S := (fun ε : ℝ => Complex.I * ε) '' Set.Icc 0 1) (by rintro _ ⟨ε, he, rfl⟩; exact o ε he) ψ
  have c0 := c (Complex.I * ((0 : ℝ) : ℂ)) ⟨0, by simp, rfl⟩
  have t : Tendsto (fun ε : ℝ => Complex.I * (ε : ℂ)) (𝓝[>] 0) (𝓝[(fun ε : ℝ => Complex.I * ε) '' Set.Icc 0 1] (Complex.I * ((0 : ℝ) : ℂ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun ε : ℝ => Complex.I * (ε : ℂ)).tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε he using ⟨ε, ⟨he.1.le, he.2.le⟩, rfl⟩
  have l := c0.tendsto.comp t
  simp only [Complex.ofReal_zero, mul_zero] at l
  refine l.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε he
  exact wM_eq km h d (o ε ⟨he.1.le, he.2.le⟩) (by simpa using he.1) ψ

lemma wM_mem (km : kap m < 3 / 2) (h : Tf g) (n : ∀ x ∈ tsupport g, x 0 ≠ 0) : wM m g 0 ∈ Ks m := by
  have q : ∀ ψ ∈ (Ks m)ᗮ, inner ℂ ψ (wM m g 0) = 0 := fun ψ hψ => by
    refine tendsto_nhds_unique (wM_lim km h n ψ) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε he
    have z : ∀ x, inner ℂ ψ (kM m (tpt (Complex.I * ε) x)) = 0 := fun x => by
      have := (Submodule.mem_orthogonal _ _).1 hψ _ (kM_mem (m := m) (tpt_tb (s := Complex.I * ε) (by simpa using he) x))
      rw [← inner_conj_symm, this, map_zero]
    simp [z]
  have : wM m g 0 ∈ (Ks m)ᗮᗮ := (Submodule.mem_orthogonal _ _).2 q
  have cl : IsClosed (Ks m : Set OneP) := Submodule.isClosed_topologicalClosure _
  rwa [Submodule.orthogonal_orthogonal_eq_closure, cl.submodule_topologicalClosure_eq] at this

end RealTime.DsM
