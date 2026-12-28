import FixedCoupling.RgSh16

/-!
# Package S1, part 7: `sh_TorCases` is true: `sh1_tor_cases`

* `S` bounded along the sequence: `τ → τ' ≤ 1` along a subsequence, and `τ' = 1` is impossible, since `S` increases in `t` and `S → r𝗏/(2(1-θ))` at `τ = θ`. Case 1.
* `S → ∞`, `S/√𝖫 → 0`: Case 2 (`sh1_case2`).  * `S/√𝖫 → c > 0`: Case 3 along a subsequence (`sh1_case3`).
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace Rg

/-- The scale of `Y`. -/
noncomputable def sh1_D (cg a : ℝ) : ℝ := (cg / bx_LL a) ^ (1 / 4 : ℝ) / bx_vv

lemma sh1_LL {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) : Tendsto (fun n => bx_LL (a n)) atTop atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  simp only [one_div]
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩)

lemma sh1_D_sq {cg a : ℝ} (g0 : 0 < cg) (hL : 0 < bx_LL a) : 0 < sh1_D cg a ∧ ∀ S : ℝ, sh1_D cg a ^ 2 * S = √cg / bx_vv ^ 2 * (S / √(bx_LL a)) := by
  have v := bx_vv_pos
  have x0 : 0 < cg / bx_LL a := by positivity
  refine ⟨by unfold sh1_D; positivity, fun S => ?_⟩
  have e : ((cg / bx_LL a) ^ (1 / 4 : ℝ)) ^ 2 = √cg / √(bx_LL a) := by
    rw [← Real.sqrt_div g0.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul x0.le]; norm_num
  unfold sh1_D; rw [div_pow, e]; ring

section
variable {T : bx_Fam} {g νc r cg K : ℝ} (hg : 0 < g) (g0 : 0 < cg) (R : sh_SDFacts T g νc r cg K) {a t : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0))
  (ht : ∀ n, t n ∈ Set.Icc 0 (T.t1 (a n)))
include hg R a0 ha ht

/-- The laws of `Y_n`, with everything that is needed. -/
lemma sh1_seq : ∃ (P : ℕ → Measure ℝ) (κ ε C : ℕ → ℝ), (∀ n, IsProbabilityMeasure (P n)) ∧ (∀ n (m : ℕ), ∫ y, y ^ m ∂P n = ∫ o, (sh1_D cg (a n) * (T.sys g νc (a n) (t n)).fld 1 o) ^ m ∂(T.sys g νc (a n) (t n)).P) ∧
    (∀ n, lat_subG (P n) (∫ y, y ^ 2 ∂P n)) ∧ (∀ n, ∫ y, y ^ 2 ∂P n = sh1_D cg (a n) ^ 2 * (T.sys g νc (a n) (t n)).S) ∧ (∀ n (m : ℕ), ∫ y, y ^ (2 * m + 1) ∂P n = 0) ∧
    Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧ (∀ m, 6 ^ m * m.factorial ≤ C m) ∧
    ∀ m : ℕ, ∀ᶠ n in atTop, |∫ y, y ^ (2 * m + 4) ∂P n + κ n * ∫ y, y ^ (2 * m + 2) ∂P n - (2 * m + 1) / bx_vv * ∫ y, y ^ (2 * m) ∂P n| ≤ C m * ε n * (∫ y, y ^ 2 ∂P n) ^ m := by
  obtain ⟨ε, κ, hε, hav⟩ := R.avg
  choose C hC using hav
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  have mX := fun n => sh1_meas T (g := g) νc (a n) (t n) 1
  have mY := fun n => (mX n).const_mul (sh1_D cg (a n))
  have Ps := fun n => sh1_prob T hg νc (a n) (t n)
  let P : ℕ → Measure ℝ := fun n => (T.sys g νc (a n) (t n)).P.map fun o => sh1_D cg (a n) * (T.sys g νc (a n) (t n)).fld 1 o
  have mo : ∀ n (m : ℕ), ∫ y, y ^ m ∂P n = ∫ o, (sh1_D cg (a n) * (T.sys g νc (a n) (t n)).fld 1 o) ^ m ∂(T.sys g νc (a n) (t n)).P := fun n m => integral_map (mY n).aemeasurable (by fun_prop)
  have two : ∀ n, ∫ y, y ^ 2 ∂P n = sh1_D cg (a n) ^ 2 * (T.sys g νc (a n) (t n)).S := fun n => by
    rw [mo]; unfold bx_Sys.S; rw [← integral_const_mul]; simp only [mul_pow]
  refine ⟨P, fun n => κ (a n) (t n), fun n => |ε (a n)|, fun m => |C m| + 6 ^ m * m.factorial, fun n => (Measure.isProbabilityMeasure_map_iff (mY n).aemeasurable).2 (Ps n), mo, fun n => ?_, two, fun n m => ?_, ?_, fun n => abs_nonneg _,
    fun m => le_add_of_nonneg_left (abs_nonneg _), fun m => ?_⟩
  · rw [two]
    have := sh1_subG_mul (sh1_subG T hg νc (a n) (t n) (a0 n)) (sh1_D cg (a n))
    rwa [Measure.map_map (by fun_prop) (mX n)] at this
  · rw [mo]; simp only [mul_pow]; rw [integral_const_mul, sh1_odd, mul_zero]
  · have := (hε.comp ha').abs; rwa [abs_zero] at this
  · filter_upwards [ha'.eventually (hC m)] with n hn
    have := hn (t n) (ht n)
    simp only [mo]
    refine this.trans ?_
    have M0 : 0 ≤ (∫ o, (sh1_D cg (a n) * (T.sys g νc (a n) (t n)).fld 1 o) ^ 2 ∂(T.sys g νc (a n) (t n)).P) ^ m := pow_nonneg (integral_nonneg fun o => sq_nonneg _) m
    refine mul_le_mul_of_nonneg_right ?_ M0
    calc _ ≤ |C m * ε (a n)| := le_abs_self _
      _ = |C m| * |ε (a n)| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)

include g0

/-- **Case 2.** -/
theorem sh1_case2 (hS : Tendsto (fun n => (T.sys g νc (a n) (t n)).S) atTop atTop) (hr : Tendsto (fun n => (T.sys g νc (a n) (t n)).S / √(bx_LL (a n))) atTop (𝓝 0)) :
    bx_Case2 r a fun n => T.sys g νc (a n) (t n) := by
  refine ⟨hS, hr, fun k h hh => ?_⟩
  obtain ⟨P, κ, ε, C, Pp, mo, sg, two, od, hε, ε0, C1, av⟩ := sh1_seq hg R a0 ha ht
  have hD : ∀ᶠ n in atTop, 0 < sh1_D cg (a n) ∧ ∀ S : ℝ, sh1_D cg (a n) ^ 2 * S = √cg / bx_vv ^ 2 * (S / √(bx_LL (a n))) := by
    filter_upwards [(sh1_LL a0 ha).eventually_gt_atTop 0] with n hn using sh1_D_sq g0 hn
  have p1 : ∀ᶠ n in atTop, 0 < ∫ y, y ^ 2 ∂P n := by
    filter_upwards [hD, hS.eventually_gt_atTop 0] with n h1 h2
    rw [two]; exact mul_pos (pow_pos h1.1 2) h2
  have l1 : Tendsto (fun n => ∫ y, y ^ 2 ∂P n) atTop (𝓝 0) := by
    have := hr.const_mul (√cg / bx_vv ^ 2)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hD] with n h1
    rw [two, h1.2]
  have gs := sh1_gauss (M := fun m n => ∫ y, y ^ (2 * m) ∂P n) (κ := κ) (ε := ε) hε (fun n => by simp) p1 l1 C (fun m => by
    filter_upwards [p1] with n hn
    refine ⟨integral_nonneg fun y => by dsimp only; rw [pow_mul]; positivity, (sh1_newm (sg n) hn m).trans ?_⟩
    simp only [mul_one]
    rw [mul_pow, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (C1 m) (pow_nonneg hn.le m)) (fun m => by
    filter_upwards [av m] with n hn
    simpa only [mul_add, mul_one, Nat.reduceMul] using hn)
  refine sh1_light hg R a0 ha ht hS (d := fun n => 1 / √(T.sys g νc (a n) (t n)).S) (θ := 1) ?_ inferInstance bx_exp_gauss (fun e => ?_) hh
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hS.eventually_gt_atTop 0] with n hn
    exact (one_div_mul_cancel (Real.sqrt_pos.2 hn).ne').symm
  · rcases Nat.even_or_odd' e with ⟨m, rfl | rfl⟩
    · rw [sh1_gm]
      refine (gs m).congr' ?_
      filter_upwards [hD, hS.eventually_gt_atTop 0] with n h1 h2
      have d0 := (pow_pos h1.1 2).ne'
      simp only [mul_one]
      rw [two, mo]
      simp only [mul_pow, pow_mul]
      rw [integral_const_mul, integral_const_mul, div_pow, one_pow, Real.sq_sqrt h2.le, one_div (T.sys g νc (a n) (t n)).S, inv_pow]
      have s0 := h2.ne'
      field_simp
    · rw [sh1_gm_odd]
      refine tendsto_const_nhds.congr fun n => ?_
      simp only [mul_pow]; rw [integral_const_mul, sh1_odd, mul_zero]

/-- **Case 3**, along a subsequence. -/
theorem sh1_case3 (hS : Tendsto (fun n => (T.sys g νc (a n) (t n)).S) atTop atTop) {c : ℝ} (c0 : 0 < c) (hr : Tendsto (fun n => (T.sys g νc (a n) (t n)).S / √(bx_LL (a n))) atTop (𝓝 c)) :
    ∃ (κ : ℝ) (j : ℕ → ℕ), StrictMono j ∧ bx_Case3 r cg κ (a ∘ j) fun n => T.sys g νc (a (j n)) (t (j n)) := by
  obtain ⟨P, κ, ε, C, Pp, mo, sg, two, od, hε, ε0, C1, av⟩ := sh1_seq hg R a0 ha ht
  have hD : ∀ᶠ n in atTop, 0 < sh1_D cg (a n) ∧ ∀ S : ℝ, sh1_D cg (a n) ^ 2 * S = √cg / bx_vv ^ 2 * (S / √(bx_LL (a n))) := by
    filter_upwards [(sh1_LL a0 ha).eventually_gt_atTop 0] with n hn using sh1_D_sq g0 hn
  have v := bx_vv_pos
  have sg0 : 0 < √cg := Real.sqrt_pos.2 g0
  have l1 : Tendsto (fun n => ∫ y, y ^ 2 ∂P n) atTop (𝓝 (√cg / bx_vv ^ 2 * c)) := by
    refine (hr.const_mul (√cg / bx_vv ^ 2)).congr' ?_
    filter_upwards [hD] with n h1
    rw [two, h1.2]
  obtain ⟨κ', j, hj, e, l⟩ := sh1_quart (by positivity) sg (fun _ => rfl) l1 od (κ := κ) fun m => by
    have u := (hε.const_mul (C m)).mul (l1.pow m)
    rw [mul_zero, zero_mul] at u
    exact squeeze_zero_norm' (av m) u
  have hS' := hS.comp hj.tendsto_atTop
  refine ⟨κ', j, hj, ?_, fun k h hh => ?_⟩
  · have e1 : ∫ y, y ^ 2 ∂quartP κ' = meanL κ' fun y => y ^ 2 := muL_int κ' _
    have : c = bx_cκ cg κ' := by unfold bx_cκ; rw [← e1, ← e]; field_simp
    rw [← this]; exact hr.comp hj.tendsto_atTop
  · refine sh1_light hg R (a := a ∘ j) (t := t ∘ j) (fun n => a0 _) (ha.comp hj.tendsto_atTop) (fun n => ht _) hS' (d := fun n => sh1_D cg (a (j n))) (θ := √(√cg / bx_vv ^ 2 * c)) ?_ inferInstance (bx_exp_quart κ') (fun e => ?_) hh
    · refine ((Real.continuous_sqrt.tendsto _).comp (l1.comp hj.tendsto_atTop)).congr' ?_
      filter_upwards [hj.tendsto_atTop.eventually hD] with n h1
      simp only [Function.comp_apply]
      rw [two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1.1.le]
    · exact (l e).congr fun n => mo _ _
end

/-- **`sh_TorCases`**: every sequence on the path has a subsequence in one of the three cases. -/
theorem sh1_tor_cases : sh_TorCases := by
  intro T q g νc r cg K hg r0 g0 K0 G R a t a0 ha ht
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  have hL := sh1_LL a0 ha
  have S0 : ∀ n, 0 ≤ (T.sys g νc (a n) (t n)).S := fun n => integral_nonneg fun o => sq_nonneg _
  have v := bx_vv_pos
  by_cases B : ∃ B, ∀ n, (T.sys g νc (a n) (t n)).S ≤ B
  · obtain ⟨B, hB⟩ := B
    have zr : ∀ᶠ n in atTop, 0 < T.zs (a n) ∧ 0 < T.ra (a n) := by
      obtain ⟨c, C, c0, hz⟩ := G.zs
      filter_upwards [ha'.eventually hz, hL.eventually_gt_atTop 0, (R.ra.comp ha').eventually (lt_mem_nhds r0)] with n h1 h2 h3
      exact ⟨lt_of_lt_of_le (by positivity) h1.1, h3⟩
    have le1 : ∀ᶠ n in atTop, 0 ≤ T.tau (a n) (t n) ∧ T.tau (a n) (t n) ≤ T.tau (a n) (T.t1 (a n)) := by
      filter_upwards [zr] with n ⟨z0, ra0⟩
      have h1 := (ht n).1; have h2 := (ht n).2
      unfold bx_Fam.tau
      exact ⟨by positivity, by gcongr⟩
    have t1l := G.tau.comp ha'
    have mem : ∀ᶠ n in atTop, T.tau (a n) (t n) ∈ Set.Icc (0:ℝ) 2 := by
      filter_upwards [le1, t1l.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with n h1 h2
      exact ⟨h1.1, h1.2.trans (le_of_lt h2)⟩
    obtain ⟨τ, τm, j, hj, lj⟩ := isCompact_Icc.tendsto_subseq' mem.frequently
    have jt := hj.tendsto_atTop
    have τ1 : τ ≤ 1 := le_of_tendsto_of_tendsto lj (t1l.comp jt) (by filter_upwards [jt.eventually le1] with n h1 using h1.2)
    have τ2 : τ < 1 := by
      refine lt_of_le_of_ne τ1 fun e => ?_
      have B0 : 0 ≤ B := (S0 0).trans (hB 0)
      -- `θ < 1` with `r 𝗏/(2(1-θ)) > B`
      set δ := r * bx_vv / (2 * (B + 1)) with hδ
      have δ0 : 0 < δ := by positivity
      let t' : ℕ → ℝ := fun n => max 0 ((1 - δ) * (2 * T.zs (a n)) / T.ra (a n))
      have δ1 : 1 - δ < 1 := by linarith
      rcases le_total (1 - δ) 0 with hneg | hpos
      · -- already at `t = 0` the value is too large
        have δ2 : 1 ≤ δ := by linarith
        have z : ∀ n, T.tau (a n) 0 = 0 := fun n => by unfold bx_Fam.tau; simp
        have l := sh1_S_lim hg R a0 ha (t := fun _ => 0) (fun _ => le_rfl) zero_lt_one (by simp only [z]; exact tendsto_const_nhds)
        have : r * bx_vv / (2 * (1 - 0)) ≤ B := le_of_tendsto l (by
          filter_upwards [ha'.eventually (bx_S_cont (νc := νc) hg G.tobx_Geo)] with n hn
          exact (hn.2 (ht n).1).trans (hB n))
        rw [hδ, le_div_iff₀ (by positivity)] at δ2
        linarith
      · have tt : ∀ᶠ n in atTop, T.tau (a n) (t' n) = 1 - δ := by
          filter_upwards [zr] with n ⟨z0, ra0⟩
          have : 0 ≤ (1 - δ) * (2 * T.zs (a n)) / T.ra (a n) := by positivity
          simp only [t', max_eq_right this]
          unfold bx_Fam.tau; field_simp
        have l := (sh1_S_lim hg R a0 ha (t := t') (fun _ => le_max_left _ _) δ1 (tendsto_const_nhds.congr' (by filter_upwards [tt] with n hn using hn.symm))).comp jt
        have : r * bx_vv / (2 * (1 - (1 - δ))) ≤ B := le_of_tendsto l (by
          filter_upwards [jt.eventually (ha'.eventually (bx_S_cont (νc := νc) hg G.tobx_Geo)), jt.eventually tt, jt.eventually zr, lj.eventually (lt_mem_nhds (by rw [e]; exact δ1 : 1 - δ < τ))] with n hn h1 h2 h3
          refine le_trans (hn.2 ?_) (hB (j n))
          simp only [Function.comp_apply] at h3
          rw [← h1] at h3
          unfold bx_Fam.tau at h3
          have p : 0 < 2 * T.zs (a (j n)) := by linarith [h2.1]
          have := (div_lt_div_iff_of_pos_right p).1 h3
          exact (lt_of_mul_lt_mul_left this h2.2.le).le)
        have e2 : r * bx_vv / (2 * (1 - (1 - δ))) = B + 1 := by rw [sub_sub_cancel, hδ]; field_simp
        linarith
    refine ⟨j, hj, Or.inl ⟨2 * (1 - τ), by linarith, by linarith [τm.1], ?_⟩⟩
    exact sh1_case1 hg R (a := a ∘ j) (t := t ∘ j) (fun n => a0 _) (ha.comp jt) (fun n => (ht _).1) τ2 lj
  · have fr : ∀ m : ℕ, ∃ᶠ n in atTop, (m : ℝ) ≤ (T.sys g νc (a n) (t n)).S := fun m => by
      rw [frequently_atTop]
      intro N
      by_contra hc
      push Not at hc
      refine B ⟨m + ∑ i ∈ Finset.range N, (T.sys g νc (a i) (t i)).S, fun n => ?_⟩
      have s0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range N) => S0 i
      rcases lt_or_ge n N with h | h
      · have := Finset.single_le_sum (fun i _ => S0 i) (Finset.mem_range.2 h)
        have : (0:ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      · linarith [hc n h]
    obtain ⟨i, hi, hiS⟩ := extraction_forall_of_frequently fr
    have it := hi.tendsto_atTop
    have Si : Tendsto (fun n => (T.sys g νc (a (i n)) (t (i n))).S) atTop atTop := tendsto_atTop_mono hiS tendsto_natCast_atTop_atTop
    have mem : ∀ᶠ n in atTop, (T.sys g νc (a (i n)) (t (i n))).S / √(bx_LL (a (i n))) ∈ Set.Icc 0 K := by
      filter_upwards [it.eventually (ha'.eventually R.t1), it.eventually (hL.eventually_gt_atTop 0)] with n h1 h2
      have q := Real.sqrt_pos.2 h2
      exact ⟨div_nonneg (S0 _) q.le, (div_le_iff₀ q).2 (h1 _ (ht _))⟩
    obtain ⟨c, cm, j, hj, lj⟩ := isCompact_Icc.tendsto_subseq' mem.frequently
    have ijt := it.comp hj.tendsto_atTop
    have Sij := Si.comp hj.tendsto_atTop
    rcases cm.1.eq_or_lt with c0 | c0
    · refine ⟨i ∘ j, hi.comp hj, Or.inr (Or.inl ?_)⟩
      exact sh1_case2 hg g0 R (a := a ∘ (i ∘ j)) (t := t ∘ (i ∘ j)) (fun n => a0 _) (ha.comp ijt) (fun n => ht _) Sij (by rw [c0]; exact lj)
    · obtain ⟨κ, l, hl, h3⟩ := sh1_case3 hg g0 R (a := a ∘ (i ∘ j)) (t := t ∘ (i ∘ j)) (fun n => a0 _) (ha.comp ijt) (fun n => ht _) Sij c0 lj
      exact ⟨(i ∘ j) ∘ l, (hi.comp hj).comp hl, Or.inr (Or.inr ⟨κ, h3⟩)⟩
end Rg
