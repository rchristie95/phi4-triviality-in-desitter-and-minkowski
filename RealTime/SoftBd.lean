import RealTime.SoftBc
import DSTriviality.CurvSphere
/-!
# The data of the soft wall for given test functions

`dir_form`: `∫ h (−Δ+2)⁻¹(f − θf)` on the sphere is the form of the Dirichlet Green function.  `wall_data`: for test functions `f, h ≥ 0` inside the half-space there are a potential with support behind the wall and smooth functions as in `V.half_le` with total `≤ form greenDir f h + ε`.
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ContDiff
namespace RealTime.Soft
open RealTime.Mass Rg DSTriviality.S4

/-- `∫ h (−Δ+2)⁻¹ g`. -/
lemma gr_pair (g h : C(S4, ℝ)) : ∫ q, h q * gr g q ∂area = greenCov g h := by
  unfold greenCov gr
  rw [integral_prod_symm _ (DSTriviality.Mink.sphCov_int g h)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; ring)

lemma th_W (y : Fin 4 → ℝ) : W (th y) = W y := by
  unfold W
  congr 2
  rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [th_app]

lemma th_sp (y : Fin 4 → ℝ) : sp (th y) = tm th5 (sp y) := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  change (sp (th y) : R5) i = th5 (sp y : R5) i
  rw [th5_app]
  have w := th_W y
  fin_cases i
  · change W (th y) - 1 = W y - 1; rw [w]
  · change W (th y) * th y 0 = W y * y 0; rw [w, th_app]; simp
  · change W (th y) * th y 1 = W y * y 1; rw [w, th_app]; simp
  · change W (th y) * th y 2 = W y * y 2; rw [w, th_app]; simp
  · change W (th y) * th y 3 = -(W y * y 3); rw [w, th_app]; simp

lemma refl_th (y : Fin 4 → ℝ) : refl3 y = th y := by
  ext i; rw [th_app]; unfold refl3
  by_cases h : i = 3
  · subst h; simp
  · simp [h]

open DSTriviality DSTriviality.Flat in
/-- **The Dirichlet Green function on the sphere.** -/
theorem dir_form {f h : Test} {F H : C(S4, ℝ)} (hF : ∀ y, S4.W y ^ 3 * F (sp y) = f y) (hH : ∀ y, S4.W y ^ 3 * H (sp y) = h y) : ∫ q, H q * gr (F - turn th5 F) q ∂area = form greenDir f h := by
  have cov : ∀ {f : Test} {F : C(S4, ℝ)}, (∀ y, S4.W y ^ 3 * F (sp y) = f y) → greenCov F H = (4 * Real.pi ^ 2)⁻¹ * ∫ z : PP, f z.1 * h z.2 * invSq z := fun {f F} hF => by
    unfold greenCov
    rw [chart_cov]
    simp only [hF, hH]
    rw [Flat.kmu_int]
  have hT : ∀ y, S4.W y ^ 3 * (turn th5 F) (sp y) = (f.comp th) y := fun y => by
    change S4.W y ^ 3 * F (tm th5 (sp y)) = f (FlatTriviality.th y)
    rw [← th_sp, ← th_W, hF]
  have a1 : ∀ q, H q * gr (F - turn th5 F) q = H q * gr F q - H q * gr (turn th5 F) q := fun q => by
    have := congrArg (fun g : C(S4, ℝ) => g q) (map_sub grC F (turn th5 F))
    have : gr (F - turn th5 F) q = gr F q - gr (turn th5 F) q := this
    rw [this]; ring
  simp only [a1]
  rw [integral_sub (f := fun q => H q * gr F q) (g := fun q => H q * gr (turn th5 F) q) (intS (H.continuous.mul (gr_cont _))) (intS (H.continuous.mul (gr_cont _))), gr_pair, gr_pair, cov hF, cov hT]
  have i1 := tens_int f h
  have i2 := tens_int (f.comp th) h
  have mp : MeasurePreserving (Prod.map FlatTriviality.th id) (volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ))) volume := th_vol.prod (MeasurePreserving.id _)
  have em : MeasurableEmbedding (Prod.map FlatTriviality.th id : (Fin 4 → ℝ) × (Fin 4 → ℝ) → _) := (th.prodCongr (Homeomorph.refl _)).measurableEmbedding
  have e2 : ∀ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), (f.comp th) (Prod.map FlatTriviality.th id z).1 * h (Prod.map FlatTriviality.th id z).2 * invSq (Prod.map FlatTriviality.th id z) = f z.1 * h z.2 * invSq (z.1, FlatTriviality.th z.2) := fun z => by
    change f (FlatTriviality.th (FlatTriviality.th z.1)) * h z.2 * invSq (FlatTriviality.th z.1, z.2) = _
    rw [th_th']
    congr 1
    unfold invSq
    congr 1
    rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [th_app]; ring
  have i2' : Integrable fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => f z.1 * h z.2 * invSq (z.1, FlatTriviality.th z.2) := ((mp.integrable_comp_emb em).2 i2).congr (ae_of_all _ e2)
  have v2 : ∫ z : PP, (f.comp th) z.1 * h z.2 * invSq z = ∫ z : PP, f z.1 * h z.2 * invSq (z.1, FlatTriviality.th z.2) := by
    rw [← mp.integral_comp em]
    exact integral_congr_ae (ae_of_all _ e2)
  rw [v2, ← mul_sub, ← integral_sub i1 i2', ← integral_const_mul]
  unfold form
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  unfold greenDir greenFlat invSq
  rw [refl_th]
  simp only [one_div, mul_inv]
  ring

/-- `co` inverts the chart. -/
lemma sp_co {p : S4} (h : 0 < 1 + (p : R5) 0) : sp (co p) = p := by
  have s := sph_sum p
  have e : ∑ i, co p i ^ 2 = (1 - (p : R5) 0) / (1 + (p : R5) 0) := by
    have : ∑ i, co p i ^ 2 = (∑ i : Fin 4, (p : R5) i.succ ^ 2) / (1 + (p : R5) 0) ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by unfold co; rw [div_pow]
    rw [this, show ∑ i : Fin 4, (p : R5) i.succ ^ 2 = (1 - (p : R5) 0) * (1 + (p : R5) 0) by linarith]
    field_simp
  have w : W (co p) = 1 + (p : R5) 0 := by unfold W; rw [e]; field_simp; ring
  refine Subtype.ext (PiLp.ext fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [sp_zero, w]; ring
  · have e : (sp (co p) : R5) j.succ = W (co p) * co p j := by fin_cases j <;> rfl
    rw [e, w]; unfold co; field_simp

/-- **The lift of a test function inside**, with support in `{s ≥ c}`. -/
theorem lift_in {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (f0 : ∀ x, 0 ≤ f x) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c, 0 < c → c ≤ c₁ → ∃ F : C(S4, ℝ), (∀ y, W y ^ 3 * F (sp y) = f y) ∧ (∀ p, 0 ≤ F p) ∧ ∀ p : S4, (p : R5) 4 ≤ 2 * c → F p = 0 := by
  obtain ⟨F, hF⟩ := lift_test ⟨⟨f, hf.1⟩, hf.2.1⟩
  have hF : ∀ y, W y ^ 3 * F (sp y) = f y := hF
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ y, f y ≠ 0 → m ≤ W y * y 3 := by
    rcases (tsupport f).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy => absurd (subset_tsupport f hy) (by rw [h]; exact Set.notMem_empty y)⟩
    · obtain ⟨y, hy, my⟩ := hf.2.1.isCompact.exists_isMinOn h (f := fun y => W y * y 3) (W_cont.mul (continuous_apply 3)).continuousOn
      exact ⟨_, mul_pos (W_pos y) (hf.2.2 hy), fun z hz => my (subset_tsupport f hz)⟩
  refine ⟨m / 4, by positivity, fun c c0 cm => ?_⟩
  have c4 : Continuous fun p : S4 => (p : R5) 4 := by fun_prop
  have s4 : ∀ y, (sp y : R5) 4 = W y * y 3 := fun y => rfl
  set χ : S4 → ℝ := fun p => Real.smoothTransition ((p : R5) 4 / c - 2) with hχ
  have cχ : Continuous χ := Real.smoothTransition.continuous.comp ((c4.div_const c).sub continuous_const)
  have χz : ∀ p : S4, (p : R5) 4 ≤ 2 * c → χ p = 0 := fun p hp => Real.smoothTransition.zero_of_nonpos (by have : (p : R5) 4 / c ≤ 2 := by rw [div_le_iff₀ c0]; exact hp
                                                                                                           linarith)
  refine ⟨⟨fun p => χ p * F p, cχ.mul F.continuous⟩, fun y => ?_, fun p => ?_, fun p hp => ?_⟩
  · change W y ^ 3 * (χ (sp y) * F (sp y)) = _
    by_cases h : f y = 0
    · have := hF y
      rw [h] at this ⊢
      rw [(mul_eq_zero.1 this).resolve_left (pow_pos (W_pos y) 3).ne']; ring
    · have : χ (sp y) = 1 := Real.smoothTransition.one_of_one_le (by
        have : 3 ≤ (sp y : R5) 4 / c := by rw [le_div_iff₀ c0, s4]; have := hm y h; linarith
        linarith)
      rw [this, one_mul, hF]
  · change 0 ≤ χ p * F p
    rcases le_or_gt ((p : R5) 4) (2 * c) with h | h
    · rw [χz p h, zero_mul]
    · refine mul_nonneg (Real.smoothTransition.nonneg _) ?_
      have q : 0 < 1 + (p : R5) 0 := by
        by_contra k
        have := pole_of (not_lt.1 k)
        rw [this] at h
        simp [po, pole] at h; linarith
      have := hF (co p)
      rw [sp_co q] at this
      have a := f0 (co p)
      rw [← this] at a
      exact nonneg_of_mul_nonneg_right a (pow_pos (W_pos _) 3)
  · change χ p * F p = 0
    rw [χz p hp, zero_mul]

/-- **Smooth functions above.** -/
theorem above {F : C(S4, ℝ)} {c : ℝ} (c0 : 0 < c) (F0 : ∀ p, 0 ≤ F p) (Fz : ∀ p : S4, (p : R5) 4 ≤ 2 * c → F p = 0) {η : ℝ} (η0 : 0 < η) :
    ∃ u : R5 → ℝ, ∃ su : ContDiff ℝ (⊤ : ℕ∞) u, (∀ p : S4, F p ≤ u p) ∧ (∀ p : S4, (p : R5) 4 ≤ c → u p = 0) ∧ ‖res u su.continuous - F‖ ≤ 2 * η := by
  have m : F ∈ smA.topologicalClosure := by rw [smA_top]; trivial
  obtain ⟨g, hg, dg⟩ := Metric.mem_closure_iff.1 m η η0
  obtain ⟨g', sg, eg⟩ := hg
  have near : ∀ p : S4, |F p - g' p| ≤ η := fun p => by
    have : ‖(F - g) p‖ ≤ ‖F - g‖ := (F - g).norm_coe_le_norm p
    rw [← dist_eq_norm] at this
    have e : g p = g' p := by rw [eg]; rfl
    rw [← e]
    exact this.trans dg.le
  set χ : R5 → ℝ := fun x => Real.smoothTransition (x 4 / c - 1) with hχ
  have sχ : ContDiff ℝ (⊤ : ℕ∞) χ := Real.smoothTransition.contDiff.comp ((ContDiff.div_const (by fun_prop) c).sub contDiff_const)
  have χ0 : ∀ x, 0 ≤ χ x := fun x => Real.smoothTransition.nonneg _
  have χ1 : ∀ x, χ x ≤ 1 := fun x => Real.smoothTransition.le_one _
  have hz : ∀ p : S4, (p : R5) 4 ≤ c → χ p = 0 := fun p hp => Real.smoothTransition.zero_of_nonpos (by
    have : (p : R5) 4 / c ≤ 1 := by rw [div_le_one c0]; exact hp
    linarith)
  have su : ContDiff ℝ (⊤ : ℕ∞) fun x => χ x * (g' x + η) := sχ.mul (sg.add contDiff_const)
  have lo : ∀ p : S4, F p ≤ χ p * (g' p + η) := fun p => by
    have h := abs_le.1 (near p)
    rcases le_total ((p : R5) 4) (2 * c) with k | k
    · rw [Fz p k]
      exact mul_nonneg (χ0 _) (by have := Fz p k; rw [this] at h; linarith)
    · have : χ p = 1 := Real.smoothTransition.one_of_one_le (by
        have : 2 ≤ (p : R5) 4 / c := by rw [le_div_iff₀ c0]; exact k
        linarith)
      rw [this]; linarith
  refine ⟨_, su, lo, fun p hp => by rw [hz p hp, zero_mul], (ContinuousMap.norm_le _ (by positivity)).2 fun p => ?_⟩
  change |χ p * (g' p + η) - F p| ≤ 2 * η
  have h := abs_le.1 (near p)
  rw [abs_of_nonneg (by linarith [lo p])]
  have := mul_le_of_le_one_left (show 0 ≤ g' p + η by linarith [F0 p]) (χ1 p)
  linarith

/-- The bilinear form is continuous. -/
lemma pair_cont : Continuous fun q : C(S4, ℝ) × C(S4, ℝ) => ∫ p, q.2 p * gr (q.1 - turn th5 q.1) p ∂area := by
  have e : (fun q : C(S4, ℝ) × C(S4, ℝ) => ∫ p, q.2 p * gr (q.1 - turn th5 q.1) p ∂area) = fun q => (inC (q.2 * grC (q.1 - turn th5 q.1))) po := rfl
  rw [e]
  have t : Continuous fun g : C(S4, ℝ) => turn th5 g := by
    have : (fun g : C(S4, ℝ) => turn th5 g) = fun g => g.comp ⟨tm th5, tm_cont th5⟩ := rfl
    rw [this]; exact ContinuousMap.continuous_precomp _
  exact (continuous_eval_const po).comp (inC.continuous.comp (continuous_snd.mul (grC.continuous.comp (continuous_fst.sub (t.comp continuous_fst)))))

/-- **The data.** -/
theorem wall_data {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) (f0 : ∀ x, 0 ≤ f x) (h0 : ∀ x, 0 ≤ h x) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ (Pv : V.Prof) (τ : ℝ) (G G' A A' E : R5 → ℝ), (∀ y : Fin 4 → ℝ, 0 < y 3 → Pv.f (stereo y) = 0) ∧ ContDiff ℝ (⊤ : ℕ∞) G ∧ ContDiff ℝ (⊤ : ℕ∞) G' ∧ ContDiff ℝ (⊤ : ℕ∞) A ∧ ContDiff ℝ (⊤ : ℕ∞) A' ∧ ContDiff ℝ (⊤ : ℕ∞) E ∧
      (∀ p : S4, A p = -sphLap G p + 2 * G p - 2 * τ * (Pv.f p * G p) + E p) ∧ (∀ p : S4, A' p = -sphLap G' p + 2 * G' p) ∧ τ ≤ 0 ∧ -Pv.Λ ≤ 2 * τ ∧ (∀ p : S4, 0 ≤ A p) ∧ (∀ p : S4, 0 ≤ A' p) ∧ (∀ p : S4, 0 ≤ E p) ∧
      (∀ y, f y ≤ conf y ^ 3 * A (stereo y)) ∧ (∀ y, h y ≤ conf y ^ 3 * A' (stereo y)) ∧ ∫ p : S4, A' p * G p ∂area + ∫ p : S4, E p * G' p ∂area ≤ form greenDir f h + ε := by
  obtain ⟨c1, c10, H1⟩ := lift_in hf f0
  obtain ⟨c2, c20, H2⟩ := lift_in hh h0
  set c := min c1 c2
  have c0 : 0 < c := lt_min c10 c20
  obtain ⟨F, eF, F0, Fz⟩ := H1 c c0 (min_le_left _ _)
  obtain ⟨H, eH, H0, Hz⟩ := H2 c c0 (min_le_right _ _)
  have DF := dir_form (f := ⟨⟨f, hf.1⟩, hf.2.1⟩) (h := ⟨⟨h, hh.1⟩, hh.2.1⟩) eF eH
  have DF : ∫ q, H q * gr (F - turn th5 F) q ∂area = form greenDir f h := DF
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 (pair_cont.continuousAt (x := (F, H))) (ε / 4) (by positivity)
  obtain ⟨u, su, uF, uz, du⟩ := above c0 F0 Fz (η := δ / 4) (by positivity)
  obtain ⟨u', su', uH, uz', du'⟩ := above c0 H0 Hz (η := δ / 4) (by positivity)
  have u0 : ∀ p : S4, 0 ≤ u p := fun p => (F0 p).trans (uF p)
  have u0' : ∀ p : S4, 0 ≤ u' p := fun p => (H0 p).trans (uH p)
  obtain ⟨P, sP, eP, odd, pos⟩ := odd_sol su u0 uz c0
  have gP : ∀ q : S4, gr (res u su.continuous - turn th5 (res u su.continuous)) q = P q := fun q => by
    rw [← (green_all (c2_of sP) q).2]
    exact integral_congr_ae (ae_of_all _ fun p => by have := eP p; unfold L2 at this; dsimp only; rw [this]; rfl)
  have I1 : ∫ p : S4, u' p * P p ∂area ≤ form greenDir f h + ε / 4 := by
    have := hδ (x := (res u su.continuous, res u' su'.continuous)) (by
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]; constructor <;> dsimp only <;> linarith)
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).2
    simp only [gP] at this
    rw [DF] at this
    have e : ∫ p : S4, (res u' su'.continuous) p * P p ∂area = ∫ p : S4, u' p * P p ∂area := rfl
    linarith
  -- the barrier
  obtain ⟨M, M1, hM⟩ := bdS su'
  set V := area.real (Set.univ : Set S4)
  have V0 : 0 ≤ V := measureReal_nonneg
  set κ := ε / 4 / (M * (1 + 4 * c) * (V + 1)) with hκ
  have κ0 : 0 < κ := by positivity
  obtain ⟨G, W', sG, sW, W0, Wz, G0, Gup, Gsup⟩ := barrier su u0 uz c0 sP eP odd pos κ0
  obtain ⟨G', sG', eG'⟩ := reso_all (M2 := 2) (by norm_num) su'
  obtain ⟨Pv, τ, A, E, wall, sA, sE, eA, eA2, τ0, τ1, E0, hE⟩ := cut_pole sG sW sG' W0 Wz G0 (ε := ε / 4) (by positivity)
  have uA : ∀ p : S4, u p ≤ A p := fun p => by rw [eA]; exact Gsup p
  have chart : ∀ {f : (Fin 4 → ℝ) → ℝ} {F : C(S4, ℝ)} {A : R5 → ℝ}, (∀ y, W y ^ 3 * F (sp y) = f y) → (∀ p : S4, F p ≤ A p) → ∀ y, f y ≤ conf y ^ 3 * A (stereo y) := fun {f F A} e h y => by
    rw [← e]; exact mul_le_mul_of_nonneg_left (h (sp y)) (pow_pos (W_pos y) 3).le
  refine ⟨Pv, τ, G, G', A, u', E, wall, sG, sG', sA, su', sE, eA2, eG', τ0, τ1, fun p => (u0 p).trans (uA p), u0', E0, chart eF fun p => (uF p).trans (uA p), chart eH uH, ?_⟩
  have I2 : ∫ p : S4, u' p * G p ∂area ≤ ∫ p : S4, u' p * P p ∂area + ε / 4 := by
    have k : ∀ p : S4, u' p * G p ≤ u' p * P p + M * (κ * (1 + 4 * c)) := fun p => by
      rcases le_total ((p : R5) 4) c with h | h
      · rw [uz' p h]; have : 0 ≤ M * (κ * (1 + 4 * c)) := by positivity
        linarith
      · have a := Gup p (by linarith)
        have s1 : (p : R5) 4 ≤ 1 := by
          have := PiLp.norm_apply_le (p : R5) 4
          rw [sph_norm] at this; exact (le_abs_self _).trans this
        have b : G p ≤ P p + κ * (1 + 4 * c) := by nlinarith
        have d := (le_abs_self _).trans (hM p)
        have e := mul_le_mul_of_nonneg_left b (u0' p)
        have f := mul_le_mul_of_nonneg_right d (show 0 ≤ κ * (1 + 4 * c) by positivity)
        linarith
    have i1 := intS ((c_sphere su').mul (c_sphere sG))
    have i2 : Integrable (fun p : S4 => u' p * P p) area := intS ((c_sphere su').mul (c_sphere sP))
    have j := integral_mono i1 (i2.add (integrable_const (M * (κ * (1 + 4 * c))))) k
    have e : ∫ p : S4, (u' p * P p + M * (κ * (1 + 4 * c))) ∂area = ∫ p : S4, u' p * P p ∂area + V * (M * (κ * (1 + 4 * c))) := by
      rw [integral_add i2 (integrable_const _), integral_const, smul_eq_mul]
    have j : ∫ p : S4, u' p * G p ∂area ≤ ∫ p : S4, (u' p * P p + M * (κ * (1 + 4 * c))) ∂area := j
    rw [e] at j
    have l : V * (M * (κ * (1 + 4 * c))) ≤ ε / 4 := by
      have : V * (M * (κ * (1 + 4 * c))) = ε / 4 * (V / (V + 1)) := by rw [hκ]; field_simp
      rw [this]
      exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)
    linarith
  linarith

end RealTime.Soft
