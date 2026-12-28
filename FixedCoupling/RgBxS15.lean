import FixedCoupling.RgBxS14
/-!
# Package B-b, part 15: `bxS_boxShort : sh_BoxShort`, with `λ_* = 4`
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace Rg

section
variable {l b r cg : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) (g0 : 0 < cg) (I : sh_InputsAt l b r cg)
include hl hl4 hb r0 g0 I

/-- Every sequence with `S ≤ C 𝖫^{1/2}`. -/
theorem bxS_main (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (C : ℝ) (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, 0 ≤ t n) (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n))
    (hS : ∀ᶠ n in atTop, (bx_latSys (a n) (σ n)).S ≤ C * √(bx_LL (a n))) (i : ℕ → ℕ) (hi : StrictMono i) : ∃ j : ℕ → ℕ, StrictMono j ∧
      bxS_Cs r cg (a ∘ (i ∘ j)) fun n => bx_latSys (a ((i ∘ j) n)) (σ ((i ∘ j) n)) := by
  have H : bxS_Sq l b C a t σ := ⟨a0, ha, t0, hσ, hS⟩
  obtain ⟨j, T, hj, cs, -, dS⟩ := bxS_sub hl hl4 hb r0 g0 I H 0 hi
  have hu := (hi.comp hj).tendsto_atTop
  have Q := H.sub hu
  have q := Real.tendsto_sqrt_atTop.comp (sh1_LL Q.a0 Q.ha)
  have z : ∀ {c : ℝ}, Tendsto (fun n => (T.sys l (2 * b - 8) (a (i (j n))) (t (i (j n)))).S / √(bx_LL (a (i (j n))))) atTop (𝓝 c) →
      Tendsto (fun n => (bx_latSys (a (i (j n))) (σ (i (j n)))).S / √(bx_LL (a (i (j n))))) atTop (𝓝 c) := fun {c} h => by
    have := h.add (dS.mul (tendsto_inv_atTop_zero.comp q))
    rw [mul_zero, add_zero] at this
    exact this.congr fun n => by simp only [Function.comp_apply]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  refine ⟨j, hj, ?_⟩
  rcases cs with ⟨M2, M0, M1, c1⟩ | c2 | ⟨κ, c3⟩
  · refine Or.inl ⟨M2, M0, M1, bxS_lat1 hl hl4 hb r0 g0 I Q M0 ?_⟩
    have := c1.1.add dS
    rw [add_zero] at this
    exact this.congr fun n => by simp only [Function.comp_apply]; ring
  · refine Or.inr (Or.inl (bxS_lat2 hl hl4 hb r0 g0 I Q ?_ (z c2.2.1)))
    exact (c2.1.atTop_add dS).congr fun n => by simp only [Function.comp_apply]; ring
  · exact Or.inr (Or.inr ⟨κ, bxS_lat3 hl hl4 hb r0 g0 I Q (z c3.1)⟩)

/-- Every `M² ∈ (0, 2]` occurs. -/
theorem bxS_mass (M2 : ℝ) (M0 : 0 < M2) (M1 : M2 ≤ 2) (a : ℕ → ℝ) (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) : ∃ t : ℕ → ℝ, (∀ n, 0 ≤ t n) ∧
    ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → bx_Case1 r M2 fun n => bx_latSys (a n) (σ n) := by
  obtain ⟨T, q, G, F, B⟩ := bxS_tori hl hl4 hb r0 g0 I 0 one_pos
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  have zr := ha'.eventually (bxS_t1 r0 G F)
  set τ := 1 - M2 / 2 with hτ
  have τ0 : 0 ≤ τ := by linarith
  have τ1 : τ < 1 := by linarith
  set t : ℕ → ℝ := fun n => max 0 (τ * (2 * T.zs (a n)) / T.ra (a n)) with ht
  have t0 : ∀ n, 0 ≤ t n := fun n => le_max_left _ _
  have te : ∀ᶠ n in atTop, t n = τ * (2 * T.zs (a n)) / T.ra (a n) := by
    filter_upwards [zr] with n ⟨z0, h1, _⟩
    have : 0 < T.ra (a n) := by linarith
    exact max_eq_right (by positivity)
  have ta : ∀ᶠ n in atTop, T.tau (a n) (t n) = τ := by
    filter_upwards [zr, te] with n ⟨z0, h1, _⟩ h2
    have : 0 < T.ra (a n) := by linarith
    rw [h2]; unfold bx_Fam.tau; field_simp
  have lT := sh1_S_lim hl F a0 ha t0 τ1 (tendsto_const_nhds.congr' (by filter_upwards [ta] with n h using h.symm))
  rw [show 2 * (1 - τ) = M2 by rw [hτ]; ring] at lT
  have hL := sh1_LL a0 ha
  refine ⟨t, t0, fun σ hσ => ?_⟩
  have d := (B a t σ a0 ha t0 hσ (by
    filter_upwards [zr, te] with n ⟨z0, h1, _⟩ h2
    have : 0 < T.ra (a n) := by linarith
    rw [h2, div_mul_eq_mul_div, div_le_div_iff₀ this r0]
    nlinarith [mul_pos z0 r0, mul_le_mul_of_nonneg_right τ1.le (mul_pos z0 r0).le, mul_lt_mul_of_pos_left h1 z0]) (by
    filter_upwards [lT.eventually (gt_mem_nhds (lt_add_one _)), hL.eventually_ge_atTop (r * bx_vv / M2 + 1)] with n h1 h2
    exact Or.inr (h1.le.trans h2))).2
  have lI : Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 (r * bx_vv / M2)) := by
    have := lT.add d
    rw [add_zero] at this
    exact this.congr fun n => by ring
  refine bxS_lat1 (C := 1) hl hl4 hb r0 g0 I ⟨a0, ha, t0, hσ, ?_⟩ M0 lI
  filter_upwards [lI.eventually (gt_mem_nhds (lt_add_one _)), (Real.tendsto_sqrt_atTop.comp hL).eventually_ge_atTop (r * bx_vv / M2 + 1)] with n h1 h2
  rw [one_mul]; exact h1.le.trans h2

/-- Every `κ` occurs. -/
theorem bxS_light (κ : ℝ) (a : ℕ → ℝ) (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) : ∃ t : ℕ → ℝ, (∀ n, 0 ≤ t n) ∧
    ∀ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → bx_Case3 r cg κ a fun n => bx_latSys (a n) (σ n) := by
  classical
  have c0 := (bx_cκ_anti g0).2.2.2 κ
  set c := bx_cκ cg κ with hc
  obtain ⟨T, q, G, F, B⟩ := bxS_tori hl hl4 hb r0 g0 I 0 (show 0 < c + 1 by linarith)
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  have hL := sh1_LL a0 ha
  have sq := Real.tendsto_sqrt_atTop.comp hL
  have l0 := sh1_S_lim hl F a0 ha (t := fun _ => 0) (fun _ => le_rfl) zero_lt_one (by simp only [bx_Fam.tau, mul_zero, zero_div]; exact tendsto_const_nhds)
  have ex : ∀ᶠ n in atTop, ∃ t ∈ Set.Icc 0 (T.t1 (a n)), (T.sys l (2 * b - 8) (a n) t).S = c * √(bx_LL (a n)) := by
    filter_upwards [ha'.eventually (bx_S_cont (νc := 2 * b - 8) hl G.tobx_Geo), ha'.eventually G.t1, ha'.eventually F.t1e, l0.eventually (gt_mem_nhds (lt_add_one _)),
      sq.eventually_ge_atTop ((r * bx_vv / (2 * (1 - 0)) + 1) / c), sq.eventually_gt_atTop 0] with n h1 h2 h3 h4 h5 h6
    have h5 : (r * bx_vv / (2 * (1 - 0)) + 1) / c ≤ √(bx_LL (a n)) := h5
    have h6 : 0 < √(bx_LL (a n)) := h6
    rw [div_le_iff₀ c0] at h5
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc h2.le h1.1.continuousOn (show c * √(bx_LL (a n)) ∈ Set.Icc _ _ from ⟨by linarith, by rw [h3]; nlinarith⟩)
    exact ⟨t, ht, e⟩
  set t : ℕ → ℝ := fun n => if h : ∃ t ∈ Set.Icc 0 (T.t1 (a n)), (T.sys l (2 * b - 8) (a n) t).S = c * √(bx_LL (a n)) then h.choose else 0 with ht
  have t0 : ∀ n, 0 ≤ t n := fun n => by
    simp only [ht]; split_ifs with h
    · exact h.choose_spec.1.1
    · exact le_rfl
  have te : ∀ᶠ n in atTop, t n ≤ T.t1 (a n) ∧ (T.sys l (2 * b - 8) (a n) (t n)).S = c * √(bx_LL (a n)) := by
    filter_upwards [ex] with n h
    have e : t n = h.choose := by simp only [ht]; rw [dite_eq_left h]
    rw [e]; exact ⟨h.choose_spec.1.2, h.choose_spec.2⟩
  refine ⟨t, t0, fun σ hσ => ?_⟩
  have d := (B a t σ a0 ha t0 hσ (by
    filter_upwards [te, ha'.eventually (bxS_t1 r0 G F)] with n h1 h2 using h1.1.trans h2.2.2) (by
    filter_upwards [te, bxS_sqrt a0 ha c] with n h1 h2
    exact Or.inr (by rw [h1.2]; exact h2))).2
  have lI : Tendsto (fun n => (bx_latSys (a n) (σ n)).S / √(bx_LL (a n))) atTop (𝓝 c) := by
    have := (d.mul (tendsto_inv_atTop_zero.comp sq)).add_const c
    rw [mul_zero, zero_add] at this
    refine this.congr' ?_
    filter_upwards [te, sq.eventually_gt_atTop 0] with n h1 h2
    have h2 : 0 < √(bx_LL (a n)) := h2
    simp only [Function.comp_apply]
    rw [h1.2]; field_simp; ring
  refine bxS_lat3 (C := c + 1) hl hl4 hb r0 g0 I ⟨a0, ha, t0, hσ, ?_⟩ lI
  filter_upwards [lI.eventually (gt_mem_nhds (lt_add_one _)), sq.eventually_gt_atTop 0] with n h1 h2
  exact ((div_lt_iff₀ h2).1 h1).le
end

/-- **`sh_BoxShort`**: from the torus to the infinite lattice. -/
theorem bxS_boxShort : sh_BoxShort := ⟨4, by norm_num, fun _ hl hl4 _ hb _ _ r0 g0 I =>
  { exist := sh_st_exist hl hb
    main := fun a t σ C a0 ha t0 hσ hS i hi => bxS_main hl hl4 hb r0 g0 I a t σ C a0 ha t0 hσ hS i hi
    mass := bxS_mass hl hl4 hb r0 g0 I
    light := bxS_light hl hl4 hb r0 g0 I }⟩

/-- The Claim follows from the interface alone. -/
theorem bxS_claim (I : sh_SDInputs) : sh_MainClaim := sh_claim_of_parts bxS_boxShort I
end Rg
