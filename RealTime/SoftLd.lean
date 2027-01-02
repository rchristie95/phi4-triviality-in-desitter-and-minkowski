import RealTime.SoftLb
import RealTime.SoftLawStatement
/-!
# The equation `(-Δ + V) u = J` on `ℝ⁴` and on the sphere

`lift_smooth`: smooth functions of `ℝ⁴` with compact support as smooth functions on the sphere.  `flat_sphere`: `u = Ω G∘st`.  `solves_unique`, `solves_classical`.
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped ContDiff
namespace RealTime.Soft
open RealTime.Mass Rg DSTriviality.S4

/-- **The smooth lift.** -/
theorem lift_smooth {F : (Fin 4 → ℝ) → ℝ} (sF : ContDiff ℝ (⊤ : ℕ∞) F) (cF : HasCompactSupport F) (k : ℕ) :
    ∃ G : R5 → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ (∀ y, W y ^ k * G (stereo y) = F y) ∧ ((∀ y, 0 ≤ F y) → ∀ p : S4, 0 ≤ G p) := by
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ y, F y ≠ 0 → m ≤ W y := by
    rcases (tsupport F).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy => absurd (subset_tsupport F hy) (by rw [h]; exact Set.notMem_empty y)⟩
    · obtain ⟨y, hy, my⟩ := cF.isCompact.exists_isMinOn h (f := fun y => W y) W_cont.continuousOn
      exact ⟨_, W_pos y, fun z hz => my (subset_tsupport F hz)⟩
  set χ : R5 → ℝ := fun x => Real.smoothTransition (4 * (1 + x 0) / m - 2) with hχ
  have s0 : ContDiff ℝ (⊤ : ℕ∞) fun x : R5 => 1 + x 0 := contDiff_const.add (by fun_prop)
  have sχ : ContDiff ℝ (⊤ : ℕ∞) χ := Real.smoothTransition.contDiff.comp (((contDiff_const.mul s0).div_const m).sub contDiff_const)
  have χz : ∀ x : R5, 1 + x 0 ≤ m / 2 → χ x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos (by
    have : 4 * (1 + x 0) / m ≤ 2 := by rw [div_le_iff₀ m0]; linarith
    linarith)
  set c : R5 → Fin 4 → ℝ := fun x i => x i.succ / (1 + x 0) with hc
  refine ⟨fun x => χ x * (F (c x) / (1 + x 0) ^ k), contDiff_iff_contDiffAt.2 fun x => ?_, fun y => ?_, fun F0 p => ?_⟩
  · rcases lt_or_ge (1 + x 0) (m / 2) with h | h
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(s0.continuous.continuousAt (x := x)).eventually_lt_const h] with z hz
      rw [χz z hz.le, zero_mul]
    · have ne : 1 + x 0 ≠ 0 := by linarith
      refine sχ.contDiffAt.mul (ContDiffAt.div (sF.contDiffAt.comp x (contDiffAt_pi.2 fun i => ?_)) (s0.contDiffAt.pow k) (pow_ne_zero k ne))
      exact ContDiffAt.div (by fun_prop) s0.contDiffAt ne
  · have e1 : c (stereo y) = y := co_sp y
    have e2 : 1 + (stereo y : R5) 0 = W y := by change 1 + (W y - 1) = _; ring
    dsimp only
    rw [e1, e2]
    have := W_pos y
    by_cases h : F y = 0
    · rw [h]; simp
    · have : χ (stereo y) = 1 := Real.smoothTransition.one_of_one_le (by
        rw [e2]
        have : 4 ≤ 4 * W y / m := by rw [le_div_iff₀ m0]; linarith [hm y h]
        linarith)
      rw [this]; field_simp
  · dsimp only
    rcases le_or_gt (1 + (p : R5) 0) (m / 2) with h | h
    · rw [χz _ h, zero_mul]
    · exact mul_nonneg (Real.smoothTransition.nonneg _) (div_nonneg (F0 _) (pow_nonneg (by linarith) _))

/-- **The Green function in the chart.** -/
lemma gr_chart (q : C(S4, ℝ)) (x : Fin 4 → ℝ) : W x * gr q (sp x) = ∫ y, greenFlat x y * (W y ^ 3 * q (sp y)) := by
  unfold gr
  rw [area_chart (h := fun p : S4 => green p (sp x) * q p) ((green_meas1 _).mul q.continuous.measurable), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h1 := W_pos x; have h2 := W_pos y
  have pi0 := Real.pi_pos
  have d : ‖((sp y : S4) : R5) - sp x‖ ^ 2 = W y * W x * ∑ i, (y i - x i) ^ 2 := st_dist y x
  have s : ∑ i, (y i - x i) ^ 2 = ∑ i, (x i - y i) ^ 2 := Finset.sum_congr rfl fun i _ => by ring
  dsimp only
  unfold green greenFlat
  rw [d, s]
  by_cases h : ∑ i, (x i - y i) ^ 2 = 0
  · rw [h]; simp
  · field_simp

/-- Functions on the sphere that agree in the chart have the same potential. -/
lemma gr_ae {q q' : C(S4, ℝ)} (h : ∀ y, q (sp y) = q' (sp y)) : grC q = grC q' := by
  ext p
  by_cases hp : 0 < 1 + (p : R5) 0
  · rw [← sp_co hp]
    have a := gr_chart q (co p); have b := gr_chart q' (co p)
    simp only [h] at a
    exact mul_left_cancel₀ (W_pos (co p)).ne' (a.trans b.symm)
  · have ne : ∀ᵐ z : S4 ∂area, z ≠ po := by
      rw [ae_iff]; simp only [not_not]
      exact pt_null po
    refine integral_congr_ae (ne.mono fun z hz => ?_)
    have z0 : 0 < 1 + (z : R5) 0 := by by_contra k; exact hz (pole_of (not_lt.1 k))
    dsimp only
    rw [← sp_co z0, h]

/-- The data of a potential and a source on the sphere. -/
structure Lifted (V J : (Fin 4 → ℝ) → ℝ) (v J' : C(S4, ℝ)) : Prop where
  pot : ∀ y, W y ^ 2 * v (sp y) = V y
  src : ∀ y, W y ^ 3 * J' (sp y) = J y

variable {V J : (Fin 4 → ℝ) → ℝ} {v J' : C(S4, ℝ)}

/-- From the sphere to `ℝ⁴`. -/
theorem flat_of (L : Lifted V J v J') {G : C(S4, ℝ)} (e : G = grC (J' - v * G)) : Solves V J fun x => W x * G (sp x) := by
  refine ⟨W_cont.mul (G.continuous.comp sp_cont), fun x => ?_⟩
  have h : G (sp x) = gr (J' - v * G) (sp x) := congrArg (fun g : C(S4, ℝ) => g (sp x)) e
  dsimp only
  rw [h, gr_chart]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← L.pot, ← L.src]
  change _ * (W y ^ 3 * (J' (sp y) - v (sp y) * G (sp y))) = _
  ring

/-- **Every solution comes from the sphere.** -/
theorem of_flat (L : Lifted V J v J') (cJ : Continuous J) (kJ : HasCompactSupport J) (cV : Continuous V) (kV : HasCompactSupport V) {u : (Fin 4 → ℝ) → ℝ} (h : Solves V J u) :
    ∃ G : C(S4, ℝ), G = grC (J' - v * G) ∧ ∀ x, u x = W x * G (sp x) := by
  obtain ⟨q, hq⟩ := lift_test ⟨⟨fun y => J y - V y * u y, cJ.sub (cV.mul h.1)⟩, by
    have := kJ.add ((kV.mul_right (f' := u)).neg)
    have e : J + -(V * u) = fun y => J y - V y * u y := by ext y; simp [sub_eq_add_neg]
    rw [e] at this; exact this⟩
  have hq : ∀ y, W y ^ 3 * q (sp y) = J y - V y * u y := hq
  have uG : ∀ x, u x = W x * grC q (sp x) := fun x => by
    rw [h.2 x]
    have := gr_chart q x
    simp only [hq] at this
    exact this.symm
  refine ⟨grC q, gr_ae fun y => ?_, uG⟩
  have h1 := W_pos y
  have a := hq y
  rw [uG y, ← L.pot, ← L.src] at a
  change q (sp y) = J' (sp y) - v (sp y) * grC q (sp y)
  have : W y ^ 3 * q (sp y) = W y ^ 3 * (J' (sp y) - v (sp y) * grC q (sp y)) := by rw [a]; ring
  exact mul_left_cancel₀ (pow_pos h1 3).ne' this

lemma lap_line {G : R5 → ℝ} (sG : ContDiff ℝ (⊤ : ℕ∞) G) (y : Fin 4 → ℝ) : lap (fun x => W x * G (stereo x)) y = -(W y ^ 3 * (-sphLap G (stereo y) + 2 * G (stereo y))) := by
  rw [← d2_sum (c2_of sG) y]
  unfold lap
  refine Finset.sum_congr rfl fun i _ => ?_
  have g2 := c2_of sG
  have up : ∀ s : ℝ, Function.update y i s = ln y i (s - y i) := fun s => by
    ext j; unfold ln
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have e : ∀ x, W x * G (stereo x) = W x * DSTriviality.S4.ext G (st x) := fun x => by rw [ext_st]; rfl
  have D1 : ∀ s, HasDerivAt (fun s => W (Function.update y i s) * G (stereo (Function.update y i s))) (d1 G i (Function.update y i s)) s := fun s => by
    have := (shift_deriv y i (f := fun x => W x * DSTriviality.S4.ext G (st x)) (g := d1 G i) (fun z => d1_line g2 z i) (s - y i)).comp_sub_const s (y i)
    simp only [e, up]; exact this
  have D2 : HasDerivAt (fun s => d1 G i (Function.update y i s)) (d2 G i (Function.update y i (y i))) (y i) := by
    have := (shift_deriv y i (f := d1 G i) (g := d2 G i) (fun z => d2_line g2 z i) (y i - y i)).comp_sub_const (y i) (y i)
    simp only [up]; exact this
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun s => W (Function.update y i s) * G (stereo (Function.update y i s))) = fun s => d1 G i (Function.update y i s) from funext fun s => (D1 s).deriv, D2.deriv, Function.update_eq_self]

/-- **The integral equation is `(-Δ + V) u = J`.** -/
theorem solves_classical {V F : (Fin 4 → ℝ) → ℝ} (sF : ContDiff ℝ (⊤ : ℕ∞) F) (cF : HasCompactSupport F) : Solves V (fun x => -lap F x + V x * F x) F := by
  refine ⟨sF.continuous, fun x => ?_⟩
  obtain ⟨G, sG, hG, -⟩ := lift_smooth sF cF 1
  simp only [pow_one] at hG
  have eF : F = fun x => W x * G (stereo x) := funext fun x => (hG x).symm
  obtain ⟨D, sD, hD⟩ := lap_ext sG
  have sq : ContDiff ℝ (⊤ : ℕ∞) fun p => -D p + 2 * G p := sD.neg.add (contDiff_const.mul sG)
  have a := grC_L sG (q := res _ sq.continuous) (fun p => by change -D p + 2 * G p = _; rw [hD]) (sp x)
  have b := gr_chart (res _ sq.continuous) x
  have a' : gr (res _ sq.continuous) (sp x) = G (sp x) := a
  rw [a'] at b
  refine (hG x).symm.trans (b.trans (integral_congr_ae (ae_of_all _ fun y => ?_)))
  dsimp only
  congr 1
  have l : lap F y = -(W y ^ 3 * (-sphLap G (stereo y) + 2 * G (stereo y))) := by conv_lhs => rw [eF]
                                                                                  exact lap_line sG y
  rw [l]
  change W y ^ 3 * (-D (stereo y) + 2 * G (stereo y)) = _
  rw [hD]; ring
end RealTime.Soft
