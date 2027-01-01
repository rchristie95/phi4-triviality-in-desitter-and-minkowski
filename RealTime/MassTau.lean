import FixedCoupling.RgVal1
/-!
# Renormalised masses on the sphere, part 1: which bare mass gives which mass

`case1_tau`: if `t_n / Zs(a_n) → τ < 1`, `t_n ≥ 0`, the fields converge to the free field with the mass `M² = 2(1-τ)`.  `tau_case1`: the converse.
`Zs ≍ log(1/a)^{1/3}`.
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace RealTime.Mass
open Rg

/-- The scale of the bare mass has the exponent `1/3`. -/
def Third (Zs : ℝ → ℝ) : Prop := ∃ c C : ℝ, 0 < c ∧ ∀ᶠ a in 𝓝[>] 0, c * bx_LL a ^ (1 / 3 : ℝ) ≤ Zs a ∧ Zs a ≤ C * bx_LL a ^ (1 / 3 : ℝ)

lemma ev_of {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩

lemma Third.atTop {Zs : ℝ → ℝ} (H : Third Zs) : Tendsto Zs (𝓝[>] 0) atTop := by
  obtain ⟨c, C, c0, h⟩ := H
  refine tendsto_atTop_mono' _ (h.mono fun a h => h.1) ?_
  exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp bxS_LL).const_mul_atTop c0

section
variable {l b r cg : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) (g0 : 0 < cg) (I : sh_InputsAt l b r cg)
include hl hl4 hb r0 g0 I

/-- **Case 1 from the limit of `t_n / Zs(a_n)`.** -/
theorem case1_tau : ∃ Zs : ℝ → ℝ, Third Zs ∧ ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) →
    (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → τ < 1 → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) → bx_Case1 r (2 * (1 - τ)) fun n => bx_latSys (a n) (σ n) := by
  obtain ⟨T, q, G, F, B⟩ := bxS_tori hl hl4 hb r0 g0 I 0 one_pos
  have zr := bxS_t1 r0 G F
  have v := bx_vv_pos
  refine ⟨fun a => 2 * T.zs a / T.ra a, ?_, fun a t σ τ a0 ha t0 hσ τ1 hτ => ?_⟩
  · obtain ⟨c, C, c0, hz⟩ := G.zs
    refine ⟨c / r, 4 * C / r, by positivity, ?_⟩
    filter_upwards [hz, zr, F.ra.eventually (gt_mem_nhds (show r < 2 * r by linarith))] with a h1 ⟨z0, h2, _⟩ h3
    have ra0 : 0 < T.ra a := by linarith
    constructor
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ r0 ra0]
      nlinarith [mul_le_mul_of_nonneg_right h1.1 ra0.le, mul_lt_mul_of_pos_left h3 z0]
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ ra0 r0]
      nlinarith [mul_le_mul_of_nonneg_right h1.2 r0.le, mul_lt_mul_of_pos_left h2 z0, mul_le_mul_of_nonneg_right h1.2 ra0.le]
  have ha' := ev_of a0 ha
  have hL := sh1_LL a0 ha
  have hz := ha'.eventually zr
  have hτ' : Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 τ) := by
    refine hτ.congr' ?_
    filter_upwards [hz] with n ⟨z0, h2, _⟩
    have ra0 : 0 < T.ra (a n) := by linarith
    unfold bx_Fam.tau; field_simp
  have M0 : 0 < 2 * (1 - τ) := by linarith
  have lT := sh1_S_lim hl F a0 ha t0 τ1 hτ'
  have d := (B a t σ a0 ha t0 hσ (by
    filter_upwards [hz, hτ'.eventually (gt_mem_nhds τ1)] with n ⟨z0, h1, _⟩ h2
    have ra0 : 0 < T.ra (a n) := by linarith
    unfold bx_Fam.tau at h2
    rw [div_lt_one (by positivity)] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ r0]
    nlinarith [t0 n, mul_le_mul_of_nonneg_right h1.le (t0 n)]) (by
    filter_upwards [lT.eventually (gt_mem_nhds (lt_add_one _)), hL.eventually_ge_atTop (r * bx_vv / (2 * (1 - τ)) + 1)] with n h1 h2
    exact Or.inr (h1.le.trans h2))).2
  have lI : Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 (r * bx_vv / (2 * (1 - τ)))) := by
    have := lT.add d
    rw [add_zero] at this
    exact this.congr fun n => by ring
  refine bxS_lat1 (C := 1) hl hl4 hb r0 g0 I ⟨a0, ha, t0, hσ, ?_⟩ M0 lI
  filter_upwards [lI.eventually (gt_mem_nhds (lt_add_one _)), (Real.tendsto_sqrt_atTop.comp hL).eventually_ge_atTop (r * bx_vv / (2 * (1 - τ)) + 1)] with n h1 h2
  rw [one_mul]; exact h1.le.trans h2

omit hl4 g0 I in
/-- **The converse**: the limit law determines the limit of `t_n / Zs(a_n)`. -/
theorem tau_case1 {Zs : ℝ → ℝ} (hZ : Third Zs)
    (H : ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) →
      (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → τ < 1 → Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 τ) → bx_Case1 r (2 * (1 - τ)) fun n => bx_latSys (a n) (σ n))
    {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} {M2 : ℝ} (M0 : 0 < M2) (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, 0 ≤ t n)
    (hσ : ∀ n, bx_IsSt l b (a n) (t n) (σ n)) (S : Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 (r * bx_vv / M2))) :
    M2 ≤ 2 ∧ Tendsto (fun n => t n / Zs (a n)) atTop (𝓝 (1 - M2 / 2)) := by
  have v := bx_vv_pos
  have ha' := ev_of a0 ha
  have hl4' : 0 < l / 4 := by positivity
  have z0 := (hZ.atTop.comp ha').eventually_gt_atTop 0
  have a1 := ha.eventually (ge_mem_nhds one_pos)
  have ex : ∀ (s : ℕ → ℝ), (∀ n, 0 ≤ s n) → ∃ σ' : ℕ → ProbabilityMeasure (Site → ℝ), ∀ n, bx_IsSt l b (a n) (s n) (σ' n) := fun s hs => by
    have : ∀ n, ∃ σ', bx_IsSt l b (a n) (s n) σ' := fun n => by
      obtain ⟨σ', h⟩ := DSTriviality.Phi4.exists_state (mu := 2 * b) (J := 1) (t := (0, s n)) (a := a n) hl4' ⟨le_rfl, hs n⟩
      exact ⟨σ', (phi_stateK hl4' fun x y => by have := siteK_cp 1 (s n) (a n) x y; simpa using this).2 h⟩
    choose σ' h using this
    exact ⟨σ', h⟩
  -- the comparison sequence with the limit `τ'`
  have cmp : ∀ τ', 0 ≤ τ' → τ' < 1 → ∃ (s : ℕ → ℝ) (σ' : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 ≤ s n) ∧ (∀ n, bx_IsSt l b (a n) (s n) (σ' n)) ∧ (∀ᶠ n in atTop, s n = τ' * Zs (a n)) ∧
      Tendsto (fun n => (bx_latSys (a n) (σ' n)).S) atTop (𝓝 (r * bx_vv / (2 * (1 - τ')))) := fun τ' h0 h1 => by
    obtain ⟨σ', h⟩ := ex (fun n => max 0 (τ' * Zs (a n))) fun n => le_max_left _ _
    have e : ∀ᶠ n in atTop, max 0 (τ' * Zs (a n)) = τ' * Zs (a n) := by
      filter_upwards [z0] with n hn
      have hn : 0 < Zs (a n) := hn
      exact max_eq_right (by positivity)
    refine ⟨_, σ', fun n => le_max_left _ _, h, e, (H a _ σ' τ' a0 ha (fun n => le_max_left _ _) h h1 (tendsto_const_nhds.congr' ?_)).1⟩
    filter_upwards [e, z0] with n h1 h2
    have h2 : 0 < Zs (a n) := h2
    rw [h1, mul_div_cancel_right₀ _ h2.ne']
  have M1 : M2 ≤ 2 := by
    obtain ⟨s, σ', s0, hs, e, L⟩ := cmp 0 le_rfl one_pos
    have := le_of_tendsto_of_tendsto L S (by
      filter_upwards [e, a1] with n h1 h2
      exact bxS_S_mono hl (a0 n) h2 (s0 n) (by rw [h1, zero_mul]; exact t0 n) (hs n) (hσ n))
    rw [sub_zero, mul_one, div_le_div_iff₀ two_pos M0] at this
    exact le_of_mul_le_mul_left this (by positivity)
  refine ⟨M1, ?_⟩
  have up : ∀ τ', 1 - M2 / 2 < τ' → ∀ᶠ n in atTop, t n / Zs (a n) < τ' := fun τ' h => by
    rcases le_or_gt 1 τ' with h1 | h1
    · obtain ⟨τ1, hτ1, hτ2⟩ := exists_between (show 1 - M2 / 2 < 1 by linarith)
      have : ∀ᶠ n in atTop, t n / Zs (a n) < τ1 := by
        obtain ⟨s, σ', s0, hs, e, L⟩ := cmp τ1 (by linarith) hτ2
        have lt : r * bx_vv / M2 < r * bx_vv / (2 * (1 - τ1)) := div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
        filter_upwards [e, a1, z0, S.eventually (gt_mem_nhds (left_lt_add_div_two.2 lt)), L.eventually (lt_mem_nhds (add_div_two_lt_right.2 lt))] with n e1 e2 e3 e4 e5
        have e3 : 0 < Zs (a n) := e3
        by_contra k
        rw [not_lt, le_div_iff₀ e3, ← e1] at k
        have := bxS_S_mono hl (a0 n) e2 (s0 n) k (hs n) (hσ n)
        linarith
      exact this.mono fun n h => h.trans (hτ2.trans_le h1)
    · obtain ⟨s, σ', s0, hs, e, L⟩ := cmp τ' (by linarith) h1
      have lt : r * bx_vv / M2 < r * bx_vv / (2 * (1 - τ')) := div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
      filter_upwards [e, a1, z0, S.eventually (gt_mem_nhds (left_lt_add_div_two.2 lt)), L.eventually (lt_mem_nhds (add_div_two_lt_right.2 lt))] with n e1 e2 e3 e4 e5
      have e3 : 0 < Zs (a n) := e3
      by_contra k
      rw [not_lt, le_div_iff₀ e3, ← e1] at k
      have := bxS_S_mono hl (a0 n) e2 (s0 n) k (hs n) (hσ n)
      linarith
  have lo : ∀ τ', τ' < 1 - M2 / 2 → ∀ᶠ n in atTop, τ' < t n / Zs (a n) := fun τ' h => by
    rcases lt_or_ge τ' 0 with h1 | h1
    · filter_upwards [z0] with n hn
      exact h1.trans_le (div_nonneg (t0 n) (le_of_lt hn))
    · obtain ⟨s, σ', s0, hs, e, L⟩ := cmp τ' h1 (by linarith)
      have lt : r * bx_vv / (2 * (1 - τ')) < r * bx_vv / M2 := div_lt_div_of_pos_left (by positivity) M0 (by linarith)
      filter_upwards [e, a1, z0, L.eventually (gt_mem_nhds (left_lt_add_div_two.2 lt)), S.eventually (lt_mem_nhds (add_div_two_lt_right.2 lt))] with n e1 e2 e3 e4 e5
      have e3 : 0 < Zs (a n) := e3
      by_contra k
      rw [not_lt, div_le_iff₀ e3, ← e1] at k
      have := bxS_S_mono hl (a0 n) e2 (t0 n) k (hσ n) (hs n)
      linarith
  exact tendsto_order.2 ⟨fun _ h => lo _ h, fun _ h => up _ h⟩
end
end RealTime.Mass
