import FixedCoupling.RgBxS13
/-!
# Package B-b, part 14: `sh_BoxShort`

`bxS_sub` : along a subsequence the state is close to a torus which is in one of the three cases.  `bxS_lat1`, `bxS_lat2`, `bxS_lat3` : the cases on the lattice are determined by `S`.
`bxS_boxShort` : **`sh_BoxShort`**, with `λ_* = 4`.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace Rg

/-- The three cases. -/
def bxS_Cs (r cg : ℝ) (a : ℕ → ℝ) (s : ℕ → bx_Sys) : Prop := (∃ M2, 0 < M2 ∧ M2 ≤ 2 ∧ bx_Case1 r M2 s) ∨ bx_Case2 r a s ∨ ∃ κ, bx_Case3 r cg κ a s

/-- What is assumed of a sequence of states. -/
structure bxS_Sq (l b C : ℝ) (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) : Prop where
  a0 : ∀ n, 0 < a n
  ha : Tendsto a atTop (𝓝 0)
  t0 : ∀ n, 0 ≤ t n
  st : ∀ n, bx_IsSt l b (a n) (t n) (σ n)
  S : ∀ᶠ n in atTop, (bx_latSys (a n) (σ n)).S ≤ C * √(bx_LL (a n))

lemma bxS_Sq.sub {l b C : ℝ} {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (H : bxS_Sq l b C a t σ) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    bxS_Sq l b C (a ∘ u) (t ∘ u) (σ ∘ u) := ⟨fun _ => H.a0 _, H.ha.comp hu, fun _ => H.t0 _, fun _ => H.st _, hu.eventually H.S⟩

/-- `C 𝖫^{1/2} ≤ 𝖫`. -/
lemma bxS_sqrt {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (C : ℝ) : ∀ᶠ n in atTop, C * √(bx_LL (a n)) ≤ bx_LL (a n) := by
  have hL := sh1_LL a0 ha
  filter_upwards [(Real.tendsto_sqrt_atTop.comp hL).eventually_ge_atTop C, hL.eventually_ge_atTop 0] with n h1 h2
  calc _ ≤ √(bx_LL (a n)) * √(bx_LL (a n)) := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt h2

/-- If `S/√𝖫` has a positive limit, `S → ∞`. -/
lemma bxS_inf_of {a S : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) {c : ℝ} (c0 : 0 < c) (h : Tendsto (fun n => S n / √(bx_LL (a n))) atTop (𝓝 c)) : Tendsto S atTop atTop := by
  have q := Real.tendsto_sqrt_atTop.comp (sh1_LL a0 ha)
  refine (h.pos_mul_atTop c0 q).congr' ?_
  filter_upwards [q.eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (ne_of_gt hn)

section
variable {l b r cg : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) (g0 : 0 < cg) (I : sh_InputsAt l b r cg)
include hl hl4 hb r0 g0 I

/-- A torus for the window `K` and the order `M`. -/
theorem bxS_tori (M : ℕ) {K : ℝ} (K0 : 0 < K) : ∃ (T : bx_Fam) (q : ℕ), sh_Geo T q ∧ sh_SDFacts T l (2 * b - 8) r cg K ∧
    ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) →
    (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → (∀ᶠ n in atTop, t n ≤ 8 / r * T.zs (a n)) →
    (∀ᶠ n in atTop, (bx_latSys (a n) (σ n)).S ≤ bx_LL (a n) ∨ (T.sys l (2 * b - 8) (a n) (t n)).S ≤ bx_LL (a n)) →
      (∀ m ≤ M, ∀ h : Fin m → C(S4, ℝ), Tendsto (fun n => bxS_mm (bx_latSys (a n) (σ n)) h - bxS_mm (T.sys l (2 * b - 8) (a n) (t n)) h) atTop (𝓝 0)) ∧
      Tendsto (fun n => (bx_latSys (a n) (σ n)).S - (T.sys l (2 * b - 8) (a n) (t n)).S) atTop (𝓝 0) := by
  obtain ⟨q₀, h0⟩ := I K K0
  obtain ⟨q₁, h1⟩ := bxS_seq hl hl4 hb (M + 2) (8 / r)
  obtain ⟨T, G, F⟩ := h0 (max q₀ q₁) (le_max_left _ _)
  refine ⟨T, _, G, F, fun a t σ a0 ha t0 hσ ht hS => ?_⟩
  have k := h1 _ (le_max_right _ _) T G a t σ a0 ha t0 hσ ht hS
  refine ⟨fun m hm h => k m (by omega) h, ?_⟩
  simp only [bxS_mm_S]
  exact k 2 (by omega) _

/-- **Comparison with a torus in one of the three cases**, along a further subsequence. -/
theorem bxS_sub {C : ℝ} {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (H : bxS_Sq l b C a t σ) (M : ℕ) {i : ℕ → ℕ} (hi : StrictMono i) :
    ∃ (j : ℕ → ℕ) (T : bx_Fam), StrictMono j ∧ bxS_Cs r cg (fun n => a (i (j n))) (fun n => T.sys l (2 * b - 8) (a (i (j n))) (t (i (j n)))) ∧
      (∀ m ≤ M, ∀ h : Fin m → C(S4, ℝ), Tendsto (fun n => bxS_mm (bx_latSys (a (i (j n))) (σ (i (j n)))) h - bxS_mm (T.sys l (2 * b - 8) (a (i (j n))) (t (i (j n)))) h) atTop (𝓝 0)) ∧
      Tendsto (fun n => (bx_latSys (a (i (j n))) (σ (i (j n)))).S - (T.sys l (2 * b - 8) (a (i (j n))) (t (i (j n)))).S) atTop (𝓝 0) := by
  have K0 : 0 < |C| + 1 := by positivity
  obtain ⟨T, q, G, F, B⟩ := bxS_tori hl hl4 hb r0 g0 I M K0
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨H.ha, Eventually.of_forall H.a0⟩
  have be := bxS_below hl hl4 hb r0 (by linarith [le_abs_self C]) K0 G F (fun a t σ h1 h2 h3 h4 h5 h6 => (B a t σ h1 h2 h3 h4 h5 h6).2) H.a0 H.ha H.t0 H.st H.S
  obtain ⟨N, hN⟩ := eventually_atTop.1 be
  have hu : StrictMono fun n => i (n + N) := fun x y h => hi (by omega)
  have ge : ∀ n, N ≤ i (n + N) := fun n => by have := hi.id_le (n + N); simp only [id] at this; omega
  obtain ⟨j, hj, cs⟩ := sh1_tor_cases T q l (2 * b - 8) r cg (|C| + 1) hl r0 g0 K0 G F (fun n => a (i (n + N))) (fun n => t (i (n + N))) (fun n => H.a0 _) (H.ha.comp hu.tendsto_atTop)
    fun n => ⟨H.t0 _, hN _ (ge n)⟩
  have hv := hu.comp hj
  have hj' : StrictMono fun n => j n + N := fun x y h => by have := hj h; dsimp only; omega
  have Q := H.sub hv.tendsto_atTop
  have k := B _ _ _ Q.a0 Q.ha Q.t0 Q.st (by
    filter_upwards [hv.tendsto_atTop.eventually be, hv.tendsto_atTop.eventually (ha'.eventually (bxS_t1 r0 G F))] with n h1 h2
    exact h1.trans h2.2.2) (by
    filter_upwards [Q.S, bxS_sqrt Q.a0 Q.ha C] with n h1 h2
    exact Or.inl (h1.trans h2))
  exact ⟨fun n => j n + N, T, hj', cs, k.1, k.2⟩

/-- Laws on the lattice from laws on the tori. -/
theorem bxS_latJ {C : ℝ} {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (H : bxS_Sq l b C a t σ) {d : ℕ → ℝ} {π : Measure ℝ} {M2 : ℝ} {k : ℕ} {h : Fin k → C(S4, ℝ)}
    (hπ : IsProbabilityMeasure π) (eπ : ∀ u : ℝ, Integrable (fun y => Real.exp (u * y)) π)
    (hc : ∀ (u : ℕ → ℕ) (s : ℕ → bx_Sys), Tendsto u atTop atTop → bxS_Cs r cg (fun n => a (u n)) s → Tendsto (fun n => (bx_latSys (a (u n)) (σ (u n))).S - (s n).S) atTop (𝓝 0) →
      (∀ n, IsProbabilityMeasure (s n).P) → (∀ n g, Measurable ((s n).fld g)) → (∀ n (g : C(S4, ℝ)) (m : ℕ), Integrable (fun o => |(s n).fld g o| ^ m) (s n).P) →
      bx_JLim s (fun n => d (u n)) π r M2 h ∧ ∃ D, ∀ᶠ n in atTop, |d (u n)| ≤ D) :
    bx_JLim (fun n => bx_latSys (a n) (σ n)) d π r M2 h := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (H.ha.eventually (ge_mem_nhds one_pos))
  refine bxS_jl_shift N (bxS_core hπ eπ (fun n => inferInstanceAs (IsProbabilityMeasure (σ (n + N) : Measure (Site → ℝ)))) (fun n g => bxS_lat_meas _ _ g)
    (fun n g m => bxS_lat_am hl hb (H.a0 _) (hN _ (Nat.le_add_left _ _)) (H.t0 _) (H.st _) g m) fun M i hi => ?_)
  have hi' : StrictMono fun n => i n + N := fun x y h => by have := hi h; dsimp only; omega
  obtain ⟨j, T, hj, cs, mm, S⟩ := bxS_sub hl hl4 hb r0 g0 I H M hi'
  have hu := (hi'.comp hj).tendsto_atTop
  obtain ⟨J, D, hD⟩ := hc (fun n => i (j n) + N) _ hu cs S (fun n => sh1_prob T hl _ _ _) (fun n => sh1_meas T _ _ _) (fun n => sh1_am T hl _ _ _)
  refine ⟨j, _, J, hj.tendsto_atTop, fun m e p hm => ?_⟩
  have z := mm (e + m) (by omega) (Fin.append (fun _ : Fin e => (1 : C(S4, ℝ))) fun q => h (p q))
  simp only [bxS_mm_e, ← mul_sub]
  have bd : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun n => d (i (j n) + N) ^ e) := by
    refine isBoundedUnder_of_eventually_le (a := max D 0 ^ e) ?_
    filter_upwards [hD] with n hn
    simp only [Function.comp_apply, norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hn.trans (le_max_left _ _)) e
  exact isBoundedUnder_le_mul_tendsto_zero bd z

/-- Case 1 on the lattice. -/
theorem bxS_lat1 {C : ℝ} {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (H : bxS_Sq l b C a t σ) {M2 : ℝ} (M0 : 0 < M2)
    (hS : Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 (r * bx_vv / M2))) : bx_Case1 r M2 fun n => bx_latSys (a n) (σ n) := by
  refine ⟨hS, fun k h hh => bxS_latJ hl hl4 hb r0 g0 I H inferInstance bx_exp_dirac fun u s hu cs dS _ _ _ => ⟨?_, 0, Eventually.of_forall fun n => by simp⟩⟩
  have v := bx_vv_pos
  have lS : Tendsto (fun n => (s n).S) atTop (𝓝 (r * bx_vv / M2)) := by simpa using (hS.comp hu).sub dS
  rcases cs with ⟨M2', M0', -, c1⟩ | c2 | ⟨κ, c3⟩
  · have e := tendsto_nhds_unique c1.1 lS
    have : M2' = M2 := by
      rw [div_eq_div_iff M0'.ne' M0.ne'] at e
      exact (mul_left_cancel₀ (by positivity) e).symm
    rw [this] at c1
    exact c1.2 k h hh
  · exact absurd lS (not_tendsto_nhds_of_tendsto_atTop c2.1 _)
  · exact absurd lS (not_tendsto_nhds_of_tendsto_atTop (bxS_inf_of (fun n => H.a0 _) (H.ha.comp hu) ((bx_cκ_anti g0).2.2.2 κ) c3.1) _)

/-- Case 2 on the lattice. -/
theorem bxS_lat2 {C : ℝ} {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (H : bxS_Sq l b C a t σ)
    (hS : Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop atTop) (hr : Tendsto (fun n => (bx_latSys (a n) (σ n)).S / √(bx_LL (a n))) atTop (𝓝 0)) :
    bx_Case2 r a fun n => bx_latSys (a n) (σ n) := by
  refine ⟨hS, hr, fun k h hh => bxS_latJ hl hl4 hb r0 g0 I H inferInstance bx_exp_gauss fun u s hu cs dS Ps ms im => ?_⟩
  have Su := hS.comp hu
  have lS : Tendsto (fun n => (s n).S) atTop atTop := by
    have : Tendsto (fun n => (bx_latSys (a (u n)) (σ (u n))).S + -((bx_latSys (a (u n)) (σ (u n))).S - (s n).S)) atTop atTop := Su.atTop_add dS.neg
    exact this.congr fun n => by ring
  refine ⟨?_, 1, ?_⟩
  · rcases cs with ⟨M2', M0', -, c1⟩ | c2 | ⟨κ, c3⟩
    · exact absurd c1.1 (not_tendsto_nhds_of_tendsto_atTop lS _)
    · refine bx_jlim_scale inferInstance bx_exp_gauss Ps ms im (c2.2.2 k h hh) (q := fun n => √((s n).S / (bx_latSys (a (u n)) (σ (u n))).S)) ?_ ?_
      · have z : Tendsto (fun n => 1 - ((bx_latSys (a (u n)) (σ (u n))).S - (s n).S) * (bx_latSys (a (u n)) (σ (u n))).S⁻¹) atTop (𝓝 1) := by
          simpa using (dS.mul (tendsto_inv_atTop_zero.comp Su)).const_sub 1
        have z' := (Real.continuous_sqrt.tendsto 1).comp z
        rw [Real.sqrt_one] at z'
        refine z'.congr' ?_
        filter_upwards [Su.eventually_gt_atTop 0] with n hn
        have hn : 0 < (bx_latSys (a (u n)) (σ (u n))).S := hn
        simp only [Function.comp_apply]
        congr 1
        field_simp; ring
      · filter_upwards [lS.eventually_gt_atTop 0] with n h1
        rw [Real.sqrt_div h1.le]
        have := (Real.sqrt_pos.2 h1).ne'
        field_simp
    · have q := Real.tendsto_sqrt_atTop.comp (sh1_LL (a := fun n => a (u n)) (fun n => H.a0 _) (H.ha.comp hu))
      have z : Tendsto (fun n => (s n).S / √(bx_LL (a (u n)))) atTop (𝓝 0) := by
        have := (hr.comp hu).sub (dS.mul (tendsto_inv_atTop_zero.comp q))
        rw [mul_zero, sub_zero] at this
        exact this.congr fun n => by simp only [Function.comp_apply]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      exact absurd (tendsto_nhds_unique c3.1 z) ((bx_cκ_anti g0).2.2.2 κ).ne'
  · filter_upwards [Su.eventually_ge_atTop 1] with n hn
    have hn : 1 ≤ (bx_latSys (a (u n)) (σ (u n))).S := hn
    have := Real.one_le_sqrt.2 hn
    rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]; exact this

/-- Case 3 on the lattice. -/
theorem bxS_lat3 {C : ℝ} {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (H : bxS_Sq l b C a t σ) {κ : ℝ}
    (hr : Tendsto (fun n => (bx_latSys (a n) (σ n)).S / √(bx_LL (a n))) atTop (𝓝 (bx_cκ cg κ))) : bx_Case3 r cg κ a fun n => bx_latSys (a n) (σ n) := by
  refine ⟨hr, fun k h hh => bxS_latJ hl hl4 hb r0 g0 I H inferInstance (bx_exp_quart κ) fun u s hu cs dS Ps ms im => ?_⟩
  obtain ⟨an, -, -, cp⟩ := bx_cκ_anti g0
  have hL := sh1_LL (a := fun n => a (u n)) (fun n => H.a0 _) (H.ha.comp hu)
  have q := Real.tendsto_sqrt_atTop.comp hL
  have z : Tendsto (fun n => (s n).S / √(bx_LL (a (u n)))) atTop (𝓝 (bx_cκ cg κ)) := by
    have := (hr.comp hu).sub (dS.mul (tendsto_inv_atTop_zero.comp q))
    rw [mul_zero, sub_zero] at this
    exact this.congr fun n => by simp only [Function.comp_apply]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have lS := bxS_inf_of (S := fun n => (s n).S) (fun n => H.a0 _) (H.ha.comp hu) (cp κ) z
  refine ⟨?_, 1, ?_⟩
  · rcases cs with ⟨M2', M0', -, c1⟩ | c2 | ⟨κ', c3⟩
    · exact absurd c1.1 (not_tendsto_nhds_of_tendsto_atTop lS _)
    · exact absurd (tendsto_nhds_unique z c2.2.1) (cp κ).ne'
    · have : κ' = κ := an.injective (tendsto_nhds_unique c3.1 z)
      rw [this] at c3
      exact c3.2 k h hh
  · have v := bx_vv_pos
    have l1 : Tendsto (fun n => (cg / bx_LL (a (u n))) ^ (1 / 4 : ℝ) / bx_vv) atTop (𝓝 0) := by
      have := ((hL.const_div_atTop cg).rpow_const (p := 1 / 4) (Or.inr (by norm_num))).div_const bx_vv
      rwa [Real.zero_rpow (by norm_num), zero_div] at this
    have := l1.abs
    rw [abs_zero] at this
    exact this.eventually_le_const one_pos
end
end Rg
