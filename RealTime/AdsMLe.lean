import RealTime.AdsMPh
import RealTime.AdsMLd
/-!
# The lower bound

`low_law`: in the half-space model with the bare mass `-2 + m_n`, `m_n/scl(a_n) → α(α-1)`, `α ≥ 1`: `liminf ⟨φ(f)φ(h)⟩ ≥ r ∬ f h KA α` for smooth `f, h ≥ 0` with compact support in the half-space.
-/
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.AdsM
open Rg RealTime.Mass RealTime.Soft DSTriviality DSTriviality.Flat
open DSTriviality.Current (Z4)

lemma uG_out (α : ℝ) (f : E4 → ℝ) {y : E4} (h : y 3 ≤ 0) : uG α f y = 0 := by
  unfold uG
  have : ∀ w, KH α (y, w) = 0 := fun w => Set.indicator_of_notMem (by intro k; exact absurd k.1 (not_lt.2 h)) _
  simp only [this, zero_mul, integral_zero]

lemma lap_up {F : E4 → ℝ} (sF : ContDiff ℝ (⊤ : ℕ∞) F) (s : ℝ) (y : E4) : lap (fun z => F (up3 s z)) y = lap F (up3 s y) := by
  have p : ∀ G : E4 → ℝ, ∀ i, pd i (fun z => G (up3 s z)) = fun z => pd i G (up3 s z) := fun G i => by
    ext z; unfold pd up3; rw [fderiv_comp_add_right]
  rw [lap_pd sF, lap_pd (up3_smooth sF s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [p F i, p (pd i F) i]

lemma flat_form_int {f h : E4 → ℝ} (cf : Continuous f) (kf : HasCompactSupport f) (ch : Continuous h) (kh : HasCompactSupport h) : Integrable fun z : E4 × E4 => f z.1 * h z.2 * greenFlat z.1 z.2 := by
  have := (DSTriviality.Flat.tens_int ⟨⟨f, cf⟩, kf⟩ ⟨⟨h, ch⟩, kh⟩).const_mul (1 / (4 * Real.pi ^ 2))
  refine this.congr (ae_of_all _ fun z => ?_)
  show 1 / (4 * Real.pi ^ 2) * (f z.1 * h z.2 * invSq z) = _
  unfold invSq greenFlat; rw [← one_div_mul_one_div]; ring

lemma greenFlat_nn (x y : E4) : 0 ≤ greenFlat x y := by
  unfold greenFlat
  have : 0 ≤ ∑ i, (x i - y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have := Real.pi_pos
  positivity

lemma in_bound {f : E4 → ℝ} (hf : Inside f) : ∃ c : ℝ, 0 < c ∧ ∀ y : E4, y 3 ≤ c → f y = 0 := by
  obtain ⟨ρ, δ, M, T⟩ := tst_in hf
  exact ⟨δ / 2, by have := T.δ0; positivity, fun y hy => by by_contra k; have := T.low y k; have := T.δ0; linarith⟩

set_option maxHeartbeats 1000000 in
/-- **The lower bound.** -/
theorem low_law {F : sm_Fam} {b : ℝ} (C : Ctx F b) {a m : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (m0 : ∀ n, 0 ≤ m n) {α : ℝ} (α1 : 1 ≤ α) (hM : Tendsto (fun n => m n / scl F (a n)) atTop (𝓝 (α * (α - 1))))
    (hσ : ∀ n, AdsState (phiSpin (F.l / 4) b) (phiK 1 (-2 + m n)) (σ n)) {f h : E4 → ℝ} (sf : ContDiff ℝ (⊤ : ℕ∞) f) (hf : Inside f) (f0 : ∀ y, 0 ≤ f y) (sh : ContDiff ℝ (⊤ : ℕ∞) h) (hh : Inside h) (h0 : ∀ y, 0 ≤ h y) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ n in atTop, F.r * TG α f h - η ≤ A2 (σ n) (a n) f h := by
  set M := α * (α - 1) with hMd
  have M0 : 0 ≤ M := mul_nonneg (by linarith) (by linarith)
  have r0 := C.r0
  set u := uG α f with hu
  have un : ∀ y, 0 ≤ u y := uG_nn α1 f0
  have us : ∀ y : E4, 0 < y 3 → ContDiffAt ℝ (⊤ : ℕ∞) u y := fun y y0 => uG_smooth α1 sf hf.2.1 y0
  obtain ⟨Cu, Cu0, hCu⟩ := uG_le α1 sf hf
  set Ih := ∫ y, h y with hIh
  have Ih0 : 0 ≤ Ih := integral_nonneg h0
  -- the level
  set δ := η / (4 * (F.r * (Ih + 1))) with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨d, R, d0, R0, lev, sU, iU⟩ := Ph_comp us Cu0 (fun y y0 => (le_abs_self _).trans (hCu y y0)) (fun y hy => uG_out α f hy) δ0
  set U : E4 → ℝ := fun y => Ph δ (u y) with hU
  have Uz : ∀ y, U y ≠ 0 → d ≤ y 3 ∧ ∑ i, y i ^ 2 ≤ R := fun y hy => lev y (by by_contra k; exact hy (Ph_zero δ0 (not_le.1 k).le))
  obtain ⟨Bu, hBu⟩ := iU.2.1.exists_bound_of_continuous iU.1
  have Bu0 : 0 ≤ Bu := (norm_nonneg _).trans (hBu 0)
  obtain ⟨c1, c10, of⟩ := in_bound hf
  obtain ⟨c2, c20, oh⟩ := in_bound hh
  set c := min (min c1 c2) (d / 2) with hc
  have c0 : 0 < c := by positivity
  -- the error
  set χ := chI (d / 2) (2 * R + 2) with hχ
  have χi : Inside χ := chI_in (by positivity) _
  set E0 := M * Bu * (16 / d ^ 3) with hE0
  have E00 : 0 ≤ E0 := by positivity
  obtain ⟨R', B', B0', HB⟩ := dom_bump sh.continuous hh.2.1
  obtain ⟨hb, -⟩ := HB R' B' le_rfl le_rfl
  set X := bump R' B' with hX
  have X0 := bump_nn R' B0'
  set G := form greenFlat χ X with hG
  have G0 : 0 ≤ G := integral_nonneg fun z => mul_nonneg (mul_nonneg (chI_nn _ _ _) (X0 _)) (greenFlat_nn _ _)
  set ε := min (min (1 / 2) (c / 4)) (min (d / 4) (η / (4 * (F.r * (E0 * G + 1))))) with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have ε2 : ε ≤ c / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have ε3 : ε ≤ d / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have ε4 : ε ≤ η / (4 * (F.r * (E0 * G + 1))) := (min_le_right _ _).trans (min_le_right _ _)
  have L := low_eps C a0 ha m0 M0 hM hσ (e := fun y => ε * E0 * χ y) (c := c) (ε := ε) sf hf.2.1 f0 sh hh.2.1 h0 sU iU.2.1 (continuous_const.mul χi.1) (cmul_cpt χi.2.1 _) (fun y => mul_nonneg (by positivity) (chI_nn _ _ _)) ε0 ε1 (by linarith)
    (fun y hy => of y (hy.trans ((min_le_left _ _).trans (min_le_left _ _)))) (fun y hy => oh y (hy.trans ((min_le_left _ _).trans (min_le_right _ _)))) (fun y hy => by
      by_contra k; have := (Uz y k).1; have : c ≤ d / 2 := min_le_right _ _; linarith) (fun y hy => by rw [ins_out χi y hy, mul_zero]) (fun y => by
    -- the supersolution property
    have ly := lap_up sU ε y
    rw [show (fun y => U (up3 ε y)) = fun z => U (up3 ε z) from rfl, ly]
    set z := up3 ε y with hz
    have z3 : z 3 = y 3 + ε := up33 ε y
    have fn := f0 z
    have cn : 0 ≤ ε * E0 * χ y := mul_nonneg (by positivity) (chI_nn _ _ _)
    by_cases z0 : 0 < z 3
    · have l := lap_Ph (δ := δ) us z0
      have l : lap U z = dPh δ (u z) * lap u z + ddPh δ (u z) * ∑ i, pd i u z ^ 2 := l
      have pde := uG_pde α1 sf hf z0
      rw [← hu, ← hMd] at pde
      have p1 := dPh_nn δ (u z)
      have p2 := dPh_le δ (u z)
      have q : 0 ≤ ddPh δ (u z) * ∑ i, pd i u z ^ 2 := mul_nonneg (ddPh_nn δ0 _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have v0 : 0 ≤ M / z 3 ^ 2 := by positivity
      have b1 : -lap U z + M / z 3 ^ 2 * U z ≤ f z := by
        have up := Ph_up δ0 (un z)
        have e : lap u z = M / z 3 ^ 2 * u z - f z := by linarith
        rw [l, e]
        have h1 : M / z 3 ^ 2 * U z ≤ M / z 3 ^ 2 * (u z * dPh δ (u z)) := mul_le_mul_of_nonneg_left up v0
        have h2 : dPh δ (u z) * f z ≤ 1 * f z := mul_le_mul_of_nonneg_right p2 fn
        nlinarith
      have b2 : M / ε ^ 2 * qe ε (y 3) * U z - M / z 3 ^ 2 * U z ≤ ε * E0 * χ y := by
        by_cases k : U z = 0
        · rw [k]; simpa using cn
        obtain ⟨k1, k2⟩ := Uz z k
        have y1 : d / 2 ≤ y 3 := by linarith
        have χ1 : χ y = 1 := chI_one (by positivity) (by linarith) (by
          have : ∀ i, y i ^ 2 ≤ 2 * z i ^ 2 + 2 * (if i = 3 then ε ^ 2 else 0) := fun i => by
            by_cases h : i = 3
            · subst h; rw [ite_eq_left rfl, z3]; nlinarith [sq_nonneg (y 3 + 2 * ε)]
            · have : z i = y i := by rw [hz]; unfold up3; simp [h]
              rw [ite_eq_right h, this]; nlinarith [sq_nonneg (y i)]
          refine (Finset.sum_le_sum fun i _ => this i).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          nlinarith)
        rw [χ1, mul_one]
        have Un : 0 ≤ U z := Ph_nn δ0 _
        have Ub : U z ≤ Bu := (le_abs_self _).trans (hBu z)
        have yp : 0 < y 3 := by linarith
        have e : M / ε ^ 2 * qe ε (y 3) - M / z 3 ^ 2 = M * (1 / (ε ^ 2 + y 3 ^ 2) - 1 / z 3 ^ 2) := by unfold qe; field_simp
        have g : 1 / (ε ^ 2 + y 3 ^ 2) - 1 / z 3 ^ 2 ≤ ε * (16 / d ^ 3) := by
          rw [z3, div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
          have h1 : d ^ 3 ≤ 8 * y 3 ^ 3 := by
            have := pow_le_pow_left₀ (by positivity) y1 3
            nlinarith
          have h2 : y 3 ^ 3 * y 3 ≤ (ε ^ 2 + y 3 ^ 2) * (y 3 + ε) ^ 2 := by
            calc _ = y 3 ^ 2 * y 3 ^ 2 := by ring
              _ ≤ _ := by gcongr <;> nlinarith
          calc _ = ε * (2 * y 3) := by ring
            _ ≤ ε * (16 / d ^ 3 * (y 3 ^ 3 * y 3)) := by
              refine mul_le_mul_of_nonneg_left ?_ ε0.le
              have : 2 ≤ 16 / d ^ 3 * y 3 ^ 3 := by rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
              nlinarith
            _ ≤ ε * (16 / d ^ 3 * ((ε ^ 2 + y 3 ^ 2) * (y 3 + ε) ^ 2)) := by gcongr
            _ = _ := by ring
        calc _ = (M / ε ^ 2 * qe ε (y 3) - M / z 3 ^ 2) * U z := by ring
          _ = M * U z * (1 / (ε ^ 2 + y 3 ^ 2) - 1 / z 3 ^ 2) := by rw [e]; ring
          _ ≤ M * U z * (ε * (16 / d ^ 3)) := mul_le_mul_of_nonneg_left g (by positivity)
          _ ≤ M * Bu * (ε * (16 / d ^ 3)) := by gcongr
          _ = _ := by rw [hE0]; ring
      show -lap U z + M / ε ^ 2 * qe ε (y 3) * U z ≤ f z + ε * E0 * χ y
      linarith
    · have near : U =ᶠ[𝓝 z] fun _ => 0 := by
        have : ∀ᶠ w : E4 in 𝓝 z, w 3 < d := (isOpen_lt (continuous_apply 3) continuous_const).mem_nhds (by show z 3 < d; linarith [not_lt.1 z0])
        filter_upwards [this] with w hw
        by_contra k; linarith [(Uz w k).1]
      show -lap U z + M / ε ^ 2 * qe ε (y 3) * U z ≤ f z + ε * E0 * χ y
      rw [lap_near near, lap_zero, near.eq_of_nhds]; linarith) (show 0 < η / 4 by positivity)
  filter_upwards [L] with n hn
  refine le_trans ?_ hn
  -- the main term
  have iu : Integrable fun y => u y * h y := by
    have s := cut_smooth sh hh.2.2 us
    exact (s.continuous.integrable_of_hasCompactSupport hh.2.1.mul_right).congr (ae_of_all _ fun y => mul_comm _ _)
  have ih : Integrable h := hh.1.integrable_of_hasCompactSupport hh.2.1
  have m1 : TG α f h - 2 * δ * Ih ≤ ∫ x, h x * U x := by
    rw [uG_TG α1 hf hh, hIh, ← integral_const_mul, ← integral_sub iu (ih.const_mul _)]
    refine integral_mono (iu.sub (ih.const_mul _)) ((hh.1.mul iU.1).integrable_of_hasCompactSupport hh.2.1.mul_right) fun y => ?_
    have := mul_le_mul_of_nonneg_left (Ph_low δ0 (u y)) (h0 y)
    show u y * h y - 2 * δ * h y ≤ h y * U y
    linarith
  have m2 : F.r * (2 * δ * Ih) ≤ η / 2 := by
    have : F.r * (2 * δ * (Ih + 1)) = η / 2 := by rw [hδ]; field_simp; norm_num
    have : F.r * (2 * δ * Ih) ≤ F.r * (2 * δ * (Ih + 1)) := by gcongr; linarith
    linarith
  have m3 : form greenFlat (fun y => ε * E0 * χ y) (fun y => h (up3 ε y)) ≤ ε * E0 * G := by
    rw [hG]; unfold Soft.form
    rw [← integral_const_mul]
    refine integral_mono (flat_form_int (continuous_const.mul χi.1) (cmul_cpt χi.2.1 _) (up3_smooth sh ε).continuous (up3_homeo ε hh.2.1)) ((flat_form_int χi.1 χi.2.1 (bump_smooth R' B').continuous (bump_cpt R' B')).const_mul _) fun z => ?_
    have := (le_abs_self _).trans (hb ε ε0.le (by linarith) z.2).1
    have c1 := chI_nn (d / 2) (2 * R + 2) z.1
    calc ε * E0 * χ z.1 * h (up3 ε z.2) * greenFlat z.1 z.2 ≤ ε * E0 * χ z.1 * X z.2 * greenFlat z.1 z.2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (mul_nonneg (by positivity) c1)) (greenFlat_nn _ _)
      _ = _ := by ring
  have m4 : F.r * (ε * E0 * G) ≤ η / 4 := by
    have h1 : F.r * (ε * (E0 * G + 1)) ≤ F.r * (η / (4 * (F.r * (E0 * G + 1))) * (E0 * G + 1)) := by gcongr
    have h2 : F.r * (η / (4 * (F.r * (E0 * G + 1))) * (E0 * G + 1)) = η / 4 := by field_simp
    have h3 : F.r * (ε * E0 * G) ≤ F.r * (ε * (E0 * G + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ r0.le
      linarith
    linarith
  have m5 := mul_le_mul_of_nonneg_left m1 r0.le
  have m6 := mul_le_mul_of_nonneg_left m3 r0.le
  linarith [mul_sub F.r (TG α f h) (2 * δ * Ih)]

end RealTime.AdsM
