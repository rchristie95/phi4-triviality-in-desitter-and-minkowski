import FixedCoupling.RgAuB5
import FixedCoupling.RgValDef
/-! # The bridge: `Rg.sh_MainClaimV` implies the independent restatement `RgAu.MainClaim` -/
open MeasureTheory Filter Topology FlatTriviality ProbabilityTheory
namespace RgAu
open Rg DSTriviality DSTriviality.PhiFour

lemma glue {f : ℕ → ℝ} {x : ℝ} (h : ∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧ Tendsto (f ∘ s ∘ t) atTop (𝓝 x)) : Tendsto f atTop (𝓝 x) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, -, hφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨t, -, ht⟩ := h _ hφ
  exact ⟨φ ∘ t, ht⟩

/-- A choice that is nearly best at every spacing. -/
lemma pick (f : ℝ → ℝ → ℝ) (f0 : ∀ a t, 0 ≤ f a t) : ∃ T : ℝ → ℝ, (∀ a, 0 ≤ T a) ∧ ∀ a, 0 < a → ∀ t, 0 ≤ t → f a (T a) ≤ f a t + a := by
  have : ∀ a, ∃ T, 0 ≤ T ∧ (0 < a → ∀ t, 0 ≤ t → f a T ≤ f a t + a) := fun a => by
    by_cases ha : 0 < a
    · have ne : (f a '' Set.Ici 0).Nonempty := ⟨_, 0, Set.self_mem_Ici, rfl⟩
      have bd : BddBelow (f a '' Set.Ici 0) := ⟨0, by rintro _ ⟨t, -, rfl⟩; exact f0 a t⟩
      obtain ⟨_, ⟨T, T0, rfl⟩, hT⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf (f a '' Set.Ici 0)) ha)
      exact ⟨T, T0, fun _ t t0 => hT.le.trans (add_le_add (csInf_le bd ⟨t, t0, rfl⟩) le_rfl)⟩
    · exact ⟨0, le_rfl, fun h => absurd h ha⟩
  choose T h1 h2 using this
  exact ⟨T, h1, h2⟩

lemma ToZero.sub {a : ℕ → ℝ} (h : ToZero a) {s : ℕ → ℕ} (hs : StrictMono s) : ToZero (a ∘ s) := ⟨fun j => h.1 _, h.2.comp hs.tendsto_atTop⟩
lemma ToZero.ev {a : ℕ → ℝ} (h : ToZero a) : ∀ᶠ j in atTop, a j < 1 := h.2.eventually (gt_mem_nhds one_pos)
lemma ToZero.log {a : ℕ → ℝ} (h : ToZero a) : Tendsto (fun j => √(Real.log (1 / a j))) atTop atTop := by
  refine Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ?_)
  simp only [one_div]
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨h.2, Eventually.of_forall h.1⟩)

/-- The running coupling `cg / log (1/a)`. -/
noncomputable def gg (cg a : ℝ) : ℝ := if 0 < a ∧ a < 1 then cg / Real.log (1 / a) else 1
lemma gg_pos {cg : ℝ} (g0 : 0 < cg) (a : ℝ) : 0 < gg cg a := by
  unfold gg
  split_ifs with h
  · exact div_pos g0 (Real.log_pos (by rw [lt_div_iff₀ h.1]; linarith [h.2]))
  · exact one_pos
lemma gg_lim (cg : ℝ) : Tendsto (fun a => gg cg a * Real.log (1 / a)) (𝓝[>] 0) (𝓝 cg) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with a ha
  have : 0 < Real.log (1 / a) := Real.log_pos (by rw [lt_div_iff₀ ha.1]; linarith [ha.2])
  unfold gg
  rw [ite_eq_left ⟨ha.1, ha.2⟩, div_mul_cancel₀ _ this.ne']

variable {l b r cg : ℝ} {a z : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)}

lemma SS_ev (hl : 0 < l) (r0 : 0 < r) (ha : ToZero a) (z0 : ∀ j, 0 ≤ z j) (hσ : ∀ j, bx_IsSt l b (a j) (2 * z j / r) (σ j)) :
    ∀ᶠ j in atTop, SS l (2 * b - 8) r (a j) (z j) = (bx_latSys (a j) (σ j)).S := by
  filter_upwards [ha.ev] with j hj using SS_eq hl r0 (ha.1 j) hj.le (z0 j) (hσ j)

lemma conv_of (hl : 0 < l) (r0 : 0 < r) (ha : ToZero a) (z0 : ∀ j, 0 ≤ z j) (hσ : ∀ j, bx_IsSt l b (a j) (2 * z j / r) (σ j)) {c c' : ℕ → ℝ} (cc : c =ᶠ[atTop] c')
    {π : Measure ℝ} {M2 : ℝ} {k : ℕ} (F : Fin k → E5 → ℝ) (hF : ∀ i, Smooth (F i)) (H : 0 < M2 ∨ M2 = 0 ∧ ∀ i, sphInt (F i) = 0)
    (J : bx_JLim (fun j => bx_latSys (a j) (σ j)) c' π r M2 fun i => pull (F i) (hF i)) :
    ∃ Q, IsFreeLaw r M2 F Q ∧ Conv l (2 * b - 8) r a z c F (π.prod Q) := by
  obtain ⟨ν, h1, h2⟩ := J
  refine ⟨ν, law_free r0 F hF H ν h1, fun G hG => ?_⟩
  obtain ⟨cG, C, m, hC⟩ := id hG
  have C0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0 0)
  refine (h2 (fun x => G x.1 x.2) cG ⟨C * 2 ^ m, m, fun x => ?_⟩).2.congr' ?_
  · refine (hC x.1 x.2).trans ?_
    rw [mul_assoc, ← mul_pow]
    have h1 := norm_fst_le x
    have h2 := norm_snd_le x
    rw [Real.norm_eq_abs] at h1
    gcongr
    linarith
  · filter_upwards [ha.ev, cc] with j hj e
    rw [state_eq hl r0 (ha.1 j) hj.le (z0 j) (hσ j) (c j) F hF G hG, e]
    rfl

lemma case1 (hl : 0 < l) (r0 : 0 < r) (ha : ToZero a) (z0 : ∀ j, 0 ≤ z j) (hσ : ∀ j, bx_IsSt l b (a j) (2 * z j / r) (σ j)) {M2 : ℝ} (hM : 0 < M2)
    (h : bx_Case1 r M2 fun j => bx_latSys (a j) (σ j)) : Case1 l (2 * b - 8) r a z M2 :=
  ⟨⟨_, h.1.congr' ((SS_ev hl r0 ha z0 hσ).mono fun _ e => e.symm)⟩, fun _ F hF => conv_of hl r0 ha z0 hσ (Eventually.of_forall fun _ => rfl) F hF (.inl hM) (h.2 _ _ fun i => pull_smooth _ _)⟩

lemma mean0 {k : ℕ} {F : Fin k → E5 → ℝ} (hF : ∀ i, Smooth (F i)) (h0 : ∀ i, sphInt (F i) = 0) (i : Fin k) : bx_Smooth (pull (F i) (hF i)) ∧ ∫ p, pull (F i) (hF i) p ∂area = 0 :=
  ⟨pull_smooth _ _, (sphInt_eq _ (hF i).continuous).symm.trans (h0 i)⟩

lemma case2 (hl : 0 < l) (r0 : 0 < r) (ha : ToZero a) (z0 : ∀ j, 0 ≤ z j) (hσ : ∀ j, bx_IsSt l b (a j) (2 * z j / r) (σ j))
    (h : bx_Case2 r a fun j => bx_latSys (a j) (σ j)) : Case2 l (2 * b - 8) r a z := by
  have e := SS_ev hl r0 ha z0 hσ
  refine ⟨h.1.congr' (e.mono fun _ e => e.symm), h.2.1.congr' (e.mono fun j e => congrArg (· / √(bx_LL (a j))) e.symm), fun k F hF h0 => ?_⟩
  exact conv_of hl r0 ha z0 hσ (e.mono fun j e => by rw [e, one_div]) F hF (.inr ⟨rfl, h0⟩) (h.2.2 _ _ (mean0 hF h0))

lemma case3 (hl : 0 < l) (r0 : 0 < r) (g0 : 0 < cg) (ha : ToZero a) (z0 : ∀ j, 0 ≤ z j) (hσ : ∀ j, bx_IsSt l b (a j) (2 * z j / r) (σ j)) {κ : ℝ}
    (h : bx_Case3 r cg κ a fun j => bx_latSys (a j) (σ j)) : Case3 l (2 * b - 8) r (gg cg) a z κ := by
  have e := SS_ev hl r0 ha z0 hσ
  refine ⟨⟨_, (bx_cκ_anti g0).2.2.2 κ, h.1.congr' (e.mono fun j e => congrArg (· / √(bx_LL (a j))) e.symm)⟩, fun k F hF h0 => ?_⟩
  rw [quart_eq]
  exact conv_of hl r0 ha z0 hσ (ha.ev.mono fun j e => by unfold gg; rw [ite_eq_left ⟨ha.1 j, e⟩]; rfl) F hF (.inr ⟨rfl, h0⟩) (h.2 _ _ (mean0 hF h0))

lemma ex12 {μ : ℝ} {M2 : ℝ} (h1 : Case1 l μ r a z M2) (h2 : Case2 l μ r a z) : False := by
  obtain ⟨⟨s, hs⟩, -⟩ := h1
  exact not_tendsto_nhds_of_tendsto_atTop h2.1 _ hs
lemma ex13 {μ : ℝ} (ha : ToZero a) {g : ℝ → ℝ} {M2 κ : ℝ} (h1 : Case1 l μ r a z M2) (h3 : Case3 l μ r g a z κ) : False := by
  obtain ⟨⟨s, hs⟩, -⟩ := h1
  obtain ⟨⟨c, c0, hc⟩, -⟩ := h3
  exact c0.ne' (tendsto_nhds_unique hc (hs.div_atTop ha.log))
lemma ex23 {μ : ℝ} {g : ℝ → ℝ} {κ : ℝ} (h2 : Case2 l μ r a z) (h3 : Case3 l μ r g a z κ) : False := by
  obtain ⟨⟨c, c0, hc⟩, -⟩ := h3
  exact c0.ne' (tendsto_nhds_unique hc h2.2.1)

/-- **`Rg.sh_MainClaimV` implies the restatement.** -/
theorem bridge (H : sh_MainClaimV) : MainClaim := by
  obtain ⟨ls, l0, Cr, H⟩ := H
  refine ⟨ls, l0, Cr, fun l hl hls => ?_⟩
  obtain ⟨⟨b, hb, -⟩, H⟩ := H l hl hls
  obtain ⟨r, r0, r1, M, Z⟩ := H b hb
  obtain ⟨cg, hcg⟩ : ∃ cg, cg = 8 * Real.pi ^ 2 / 9 / r ^ 2 := ⟨_, rfl⟩
  have g0 : 0 < cg := by rw [hcg]; positivity
  rw [← hcg] at M
  have ex : ∀ a t : ℝ, ∃ σ, 0 ≤ t → bx_IsSt l b a t σ := fun a t => by
    by_cases t0 : 0 ≤ t
    · have hl4 : 0 < l / 4 := by positivity
      obtain ⟨σ, h⟩ := DSTriviality.Phi4.exists_state (mu := 2 * b) (J := 1) (t := (0, t)) (a := a) hl4 ⟨le_rfl, t0⟩
      exact ⟨σ, fun _ => (phi_stateK hl4 fun x y => by have := siteK_cp 1 t a x y; simpa using this).2 h⟩
    · obtain ⟨σ, -⟩ := DSTriviality.Phi4.exists_state (mu := 2 * b) (J := 1) (t := 0) (a := a) (show 0 < l / 4 by positivity) le_rfl
      exact ⟨σ, fun h => absurd h t0⟩
  choose τ hτ using ex
  have sq : ∀ (a z : ℕ → ℝ), (∀ j, 0 ≤ z j) → ∀ j, bx_IsSt l b (a j) (2 * z j / r) (τ (a j) (2 * z j / r)) := fun a z z0 j => hτ _ _ (by have := z0 j; positivity)
  refine ⟨2 * b - 8, crit_iff hl hb, r, r0, r1, gg cg, gg_pos g0, by rw [← div_div, ← hcg]; exact gg_lim cg, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have s0 : ∀ j, bx_IsSt l b (a j) (2 * (0 : ℝ) / r) (τ (a j) 0) := fun j => by rw [mul_zero, zero_div]; exact hτ _ _ le_rfl
    have c := Z a ha.1 ha.2 _ fun j => hτ (a j) 0 le_rfl
    refine ⟨?_, case1 (z := fun _ => 0) hl r0 ha (fun _ => le_rfl) s0 two_pos c⟩
    exact c.1.congr' ((SS_ev (z := fun _ => 0) hl r0 ha (fun _ => le_rfl) s0).mono fun _ e => e.symm)
  · intro a z a0 a1 z0 c k F hF G hG
    exact ⟨_, box_state hl r0 a0 a1 z0 (hτ _ _ (by positivity)) c F hF G hG⟩
  · intro a z ha z0 hC s hs
    obtain ⟨C, hC⟩ := hC
    have e := SS_ev hl r0 ha z0 (sq a z z0)
    obtain ⟨t, ht, h⟩ := M.main a (fun j => 2 * z j / r) _ C ha.1 ha.2 (fun j => by have := z0 j; positivity) (sq a z z0) (by filter_upwards [hC, e] with j h e; rw [e] at h; exact h) s hs
    have ha' := ha.sub (hs.comp ht)
    refine ⟨t, ht, ?_⟩
    rcases h with ⟨M2, m0, m2, h⟩ | h | ⟨κ, h⟩
    · have h := case1 (z := z ∘ s ∘ t) hl r0 ha' (fun j => z0 _) (fun j => sq a z z0 _) m0 h
      exact .inl ⟨⟨M2, m0, m2, h⟩, ex12 h, fun ⟨κ, h'⟩ => ex13 ha' h h'⟩
    · have h := case2 (z := z ∘ s ∘ t) hl r0 ha' (fun j => z0 _) (fun j => sq a z z0 _) h
      exact .inr (.inl ⟨h, fun ⟨_, _, _, h'⟩ => ex12 h' h, fun ⟨κ, h'⟩ => ex23 h h'⟩)
    · have h := case3 (z := z ∘ s ∘ t) hl r0 g0 ha' (fun j => z0 _) (fun j => sq a z z0 _) h
      exact .inr (.inr ⟨⟨κ, h⟩, fun ⟨_, _, _, h'⟩ => ex13 ha' h' h, fun h' => ex23 h' h⟩)
  · intro M2 m0 m2
    set v := r * bx_vv / M2
    obtain ⟨T, T0, hT⟩ := pick (fun a t => |(bx_latSys a (τ a t)).S - v|) fun _ _ => abs_nonneg _
    have z0 : ∀ a, 0 ≤ r * T a / 2 := fun a => by have := T0 a; positivity
    have zT : ∀ a, 2 * (r * T a / 2) / r = T a := fun a => by field_simp
    refine ⟨fun a => r * T a / 2, z0, fun a ha => ?_⟩
    obtain ⟨t', t0', h'⟩ := M.mass M2 m0 m2 a ha.1 ha.2
    have h' := h' _ fun j => hτ (a j) (t' j) (t0' j)
    have S1 : Tendsto (fun j => (bx_latSys (a j) (τ (a j) (T (a j)))).S) atTop (𝓝 v) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun j => hT (a j) (ha.1 j) (t' j) (t0' j)) ?_
      have := (tendsto_iff_dist_tendsto_zero.1 h'.1).add ha.2
      rw [add_zero] at this
      exact this
    have sT := sq a (fun j => r * T (a j) / 2) fun j => z0 _
    simp only [zT] at sT
    have sT' : ∀ j, bx_IsSt l b (a j) (2 * (r * T (a j) / 2) / r) (τ (a j) (T (a j))) := fun j => by rw [zT]; exact sT j
    have bd : ∀ᶠ j in atTop, (bx_latSys (a j) (τ (a j) (T (a j)))).S ≤ 1 * √(bx_LL (a j)) := by
      filter_upwards [S1.eventually (gt_mem_nhds (lt_add_one v)), ha.log.eventually_ge_atTop (v + 1)] with j h1 h2
      rw [one_mul]; exact h1.le.trans h2
    refine ⟨⟨v, S1.congr' ((SS_ev hl r0 ha (fun j => z0 _) sT').mono fun _ e => e.symm)⟩, fun k F hF => ?_⟩
    have c' := case1 (z := fun j => r * t' j / 2) hl r0 ha (fun j => by have := t0' j; positivity) (fun j => by rw [show 2 * (r * t' j / 2) / r = t' j by field_simp]; exact hτ _ _ (t0' j)) m0 h'
    obtain ⟨Q, hQ, -⟩ := c'.2 k F hF
    refine ⟨Q, hQ, fun G hG => glue fun s hs => ?_⟩
    obtain ⟨t, ht, h⟩ := M.main a (fun j => T (a j)) _ 1 ha.1 ha.2 (fun j => T0 _) sT bd s hs
    have ha' := ha.sub (hs.comp ht)
    have S2 := S1.comp (hs.comp ht).tendsto_atTop
    refine ⟨t, ht, ?_⟩
    rcases h with ⟨M2', m0', -, h⟩ | h | ⟨κ, h⟩
    · have e : M2' = M2 := by
        have e := tendsto_nhds_unique h.1 S2
        have rv : r * bx_vv ≠ 0 := (mul_pos r0 bx_vv_pos).ne'
        rw [div_eq_div_iff m0'.ne' m0.ne'] at e
        exact (mul_left_cancel₀ rv e).symm
      subst e
      obtain ⟨Q', hQ', hc⟩ := (case1 (z := fun j => r * T (a (s (t j))) / 2) hl r0 ha' (fun j => z0 _) (fun j => sT' _) m0 h).2 k F hF
      rw [free_unique hQ hQ']
      exact hc G hG
    · exact (not_tendsto_nhds_of_tendsto_atTop h.1 _ S2).elim
    · exact ((bx_cκ_anti g0).2.2.2 κ).ne' (tendsto_nhds_unique h.1 (S2.div_atTop ha'.log)) |>.elim
  · intro κ
    set v := bx_cκ cg κ with hv
    have v0 : 0 < v := (bx_cκ_anti g0).2.2.2 κ
    obtain ⟨T, T0, hT⟩ := pick (fun a t => |(bx_latSys a (τ a t)).S / √(bx_LL a) - v|) fun _ _ => abs_nonneg _
    have z0 : ∀ a, 0 ≤ r * T a / 2 := fun a => by have := T0 a; positivity
    have zT : ∀ a, 2 * (r * T a / 2) / r = T a := fun a => by field_simp
    refine ⟨fun a => r * T a / 2, z0, fun a ha => ?_⟩
    obtain ⟨t', t0', h'⟩ := M.light κ a ha.1 ha.2
    have h' := h' _ fun j => hτ (a j) (t' j) (t0' j)
    have S1 : Tendsto (fun j => (bx_latSys (a j) (τ (a j) (T (a j)))).S / √(bx_LL (a j))) atTop (𝓝 v) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun j => hT (a j) (ha.1 j) (t' j) (t0' j)) ?_
      have := (tendsto_iff_dist_tendsto_zero.1 h'.1).add ha.2
      rw [add_zero] at this
      exact this
    have sT := sq a (fun j => r * T (a j) / 2) fun j => z0 _
    simp only [zT] at sT
    have sT' : ∀ j, bx_IsSt l b (a j) (2 * (r * T (a j) / 2) / r) (τ (a j) (T (a j))) := fun j => by rw [zT]; exact sT j
    have bd : ∀ᶠ j in atTop, (bx_latSys (a j) (τ (a j) (T (a j)))).S ≤ (v + 1) * √(bx_LL (a j)) := by
      filter_upwards [S1.eventually (gt_mem_nhds (lt_add_one v)), ha.log.eventually_gt_atTop 0] with j h1 h2
      exact ((div_lt_iff₀ h2).1 h1).le
    refine ⟨⟨v, v0, S1.congr' ((SS_ev hl r0 ha (fun j => z0 _) sT').mono fun j e => congrArg (· / √(bx_LL (a j))) e.symm)⟩, fun k F hF h0 => ?_⟩
    have c' := case3 (z := fun j => r * t' j / 2) hl r0 g0 ha (fun j => by have := t0' j; positivity) (fun j => by rw [show 2 * (r * t' j / 2) / r = t' j by field_simp]; exact hτ _ _ (t0' j)) h'
    obtain ⟨Q, hQ, -⟩ := c'.2 k F hF h0
    refine ⟨Q, hQ, fun G hG => glue fun s hs => ?_⟩
    obtain ⟨t, ht, h⟩ := M.main a (fun j => T (a j)) _ (v + 1) ha.1 ha.2 (fun j => T0 _) sT bd s hs
    have ha' := ha.sub (hs.comp ht)
    have S2 := S1.comp (hs.comp ht).tendsto_atTop
    refine ⟨t, ht, ?_⟩
    rcases h with ⟨M2', m0', -, h⟩ | h | ⟨κ', h⟩
    · exact (v0.ne' (tendsto_nhds_unique S2 (h.1.div_atTop ha'.log))).elim
    · exact (v0.ne' (tendsto_nhds_unique S2 h.2.1)).elim
    · have e : κ' = κ := (bx_cκ_anti g0).1.injective (tendsto_nhds_unique h.1 S2)
      subst e
      obtain ⟨Q', hQ', hc⟩ := (case3 (z := fun j => r * T (a (s (t j))) / 2) hl r0 g0 ha' (fun j => z0 _) (fun j => sT' _) h).2 k F hF h0
      rw [free_unique hQ hQ']
      exact hc G hG
end RgAu
