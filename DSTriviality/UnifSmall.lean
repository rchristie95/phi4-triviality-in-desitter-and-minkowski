module

public import DSTriviality.UnifLoc

/-!
# `W/S² → 0` for all critical `φ⁴` models at once

The constants in (C1) to (C6) are common to all critical `φ⁴` models (`facts_phi_unif`), so nothing has to be fixed: the parameters `l_n > 0` and `μ_n` may change with the
spacing in any way, and `J_n` is the critical coupling of the model with these parameters.

* `phi_seq_triv`: `W/S² → 0` from (R) and `t_n a_n → 0`; `phi_unif` is the same statement with a bound that is uniform in the model.
* `phi_seq_small`: for `t_n ≤ t₀` (R) holds and `W/S² → 0`, with one `t₀` for all models and nothing assumed; `phi_small_unif` is the uniform form.
* `phi_seq_b`, `phi_seq_small_b`: the fields are Gaussian in the limit.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (gInf Om Om_pos)
open GS (nphi nphi_law cp MB)

variable {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ}

/-- A lower bound at distances up to `ℓ` that depends only on `c₂`. -/
lemma Facts.low {J : ℝ≥0} {G₀ : Z4 → ℝ} (F : Facts C₁ c₂ c₄ P c₀ c₅ c₆ J G₀) (h2 : 0 < c₂) {ℓ : ℕ} {v : Z4} (hv : nrm v ≤ ℓ) :
    min (1 / 8) (c₂ / ((ℓ : ℝ) + 1) ^ 3) ≤ J * G₀ v := by
  by_cases z : v = 0
  · subst z; exact (min_le_left _ _).trans F.crit.C10
  · have n0 : (0 : ℝ) < nrm v := by exact_mod_cast nrm_pos z
    have : (nrm v : ℝ) ≤ ℓ + 1 := by exact_mod_cast hv.trans (Nat.le_succ _)
    exact (min_le_right _ _).trans ((div_le_div_of_nonneg_left h2.le (by positivity) (pow_le_pow_left₀ n0.le this 3)).trans (F.C2 v z))

/-- What `loc_one` needs, for the critical `φ⁴` models. -/
lemma phi_loc {l mu a : ℝ} {t : ℝ × ℝ} {Sig : ℝ≥0} (hl : 0 < l) (h2 : 0 < c₂) (F : Facts C₁ c₂ c₄ P c₀ c₅ c₆ (Jc (nphi l mu)) (Phi4.phG0 l mu (Jc (nphi l mu)))) (hR : PhiR Sig l mu a t) (a1 : a ≤ 1) :
    Loc C₁ Sig (Jc (nphi l mu)) (Phi4.phG0 l mu (Jc (nphi l mu))) (Phi4.phG l mu (Jc (nphi l mu)) t a) a (t.1 + t.2) where
  Jp := ising_pos_Jc F
  ha := hR.1
  h1 := a1
  s0 := add_nonneg hR.2.1.1 hR.2.1.2
  G0 := F.pos h2
  C1 := F.C1
  C1' := F.C1'
  sym := gInf_symm' _ _
  diag M M0 h := gInf_diag (nphi_law hl) M0 h
  bd := ⟨_, (zero_le_one.trans (GS.MB_pos hl hR.2.1)), Phi4.phG_le hl hR.2.1⟩
  add := phG_added hl mu _ hR.2.1 _
  griff := Phi4.bond_griff hl hR.2.1
  R := by rw [Phi4.flat_fun hl]; exact hR.2.2

section seq
variable {l mu a : ℕ → ℝ} {t : ℕ → ℝ × ℝ} {Sig : ℝ≥0}

/-- `W/S² → 0` from (R) and the two conditions on `t`. -/
lemma phi_seq_of (h1 : 0 < C₁) (h2 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) (F : ∀ {l : ℝ}, 0 < l → ∀ mu, Facts C₁ c₂ c₄ P c₀ c₅ c₆ (Jc (nphi l mu)) (Phi4.phG0 l mu (Jc (nphi l mu))))
    (hl : ∀ n, 0 < l n) (ha : Tendsto a atTop (𝓝 0)) (hR : ∀ᶠ n in atTop, PhiR Sig (l n) (mu n) (a n) (t n))
    (L1 : Tendsto (fun n => ((t n).1 + (t n).2) * a n ^ 2) atTop (𝓝 0))
    (L2 : Tendsto (fun n => (((t n).1 + (t n).2) * a n) ^ 2 * (SP (Jc (nphi (l n) (mu n))) (flat (Phi4.phG0 (l n) (mu n) (Jc (nphi (l n) (mu n))))) (a n)).toReal) atTop (𝓝 0)) :
    Phi4.Triv l mu a t fun n => Jc (nphi (l n) (mu n)) := by
  refine Phi4.phi_triv (Sig := Sig) (P := P) (c₀ := c₀) (c₅ := c₅) h1 h2 h4 h6 ha ((hR.and (small_t L1)).mono fun n h => ?_) fun ℓ δ hδ => ?_
  · have G := F (hl n) (mu n)
    exact ⟨⟨hl n, h.1.1, h.1.2.1, G.C1, G.C1', G.C2, G.C3, G.C4, G.crit, h.1.2.2⟩,
      le_trans (mul_le_mul_of_nonneg_right (by have : 0 ≤ (t n).2 := h.1.2.1.2; linarith) (sq_nonneg _)) h.2⟩
  · obtain ⟨τ, τ0, H⟩ := loc_one h1 (m := min (1 / 8) (c₂ / ((ℓ : ℝ) + 1) ^ 3)) (by positivity) hδ Sig ℓ
    have a2 : Tendsto (fun n => a n ^ 2) atTop (𝓝 0) := by simpa using ha.pow 2
    filter_upwards [hR, ha.eventually_le_const zero_lt_one, a2.eventually_le_const τ0, L1.eventually_le_const τ0, L2.eventually_le_const τ0] with n r a1 e1 e2 e3
    exact H (phi_loc (hl n) h2 (F (hl n) (mu n)) r a1) e1 e2 e3 fun v hv => (F (hl n) (mu n)).low h2 hv

/-- **`W/S² → 0` for critical `φ⁴` models with any parameters `l_n > 0`, `μ_n`**, from (R) and `t_n a_n → 0`. -/
theorem phi_seq_triv (hl : ∀ n, 0 < l n) (ha : Tendsto a atTop (𝓝 0)) (hR : ∀ᶠ n in atTop, PhiR Sig (l n) (mu n) (a n) (t n))
    (ta : Tendsto (fun n => ((t n).1 + (t n).2) * a n) atTop (𝓝 0)) : Phi4.Triv l mu a t fun n => Jc (nphi (l n) (mu n)) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi_unif
  refine phi_seq_of h1 h2 h4 h6 F hl ha hR ?_ ?_
  · have := ta.mul ha
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  · have L : Tendsto (fun n => (((t n).1 + (t n).2) * a n) ^ 2 * (2400000000 * C₁)) atTop (𝓝 0) := by simpa using (ta.pow 2).mul_const (2400000000 * C₁)
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) ?_ L
    filter_upwards [hR, ha.eventually_le_const zero_lt_one] with n r a1
    have G := F (hl n) (mu n)
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) (S0_le r.1 a1 (G.pos h2) h1.le G.C1 G.C1')) (sq_nonneg _)

/-- **Their fields are Gaussian in the limit**, from (R) and `W/S² → 0`. -/
theorem phi_seq_b (hl : ∀ n, 0 < l n) (ha : Tendsto a atTop (𝓝 0)) (hR : ∀ᶠ n in atTop, PhiR Sig (l n) (mu n) (a n) (t n)) (T : Phi4.Triv l mu a t fun n => Jc (nphi (l n) (mu n)))
    {μ : ℕ → ProbabilityMeasure Phi4.Cfg} (hμ : ∀ᶠ n in atTop, Phi4.IsState (l n) (mu n) (Jc (nphi (l n) (mu n))) (t n) (a n) (μ n))
    {h : ℕ → Z4 → ℝ} {H δ ρ : ℝ} {z : Fin 4 → ℝ} (h0 : ∀ n x, 0 ≤ h n x) (hh : ∀ n x, h n x ≤ H) (hδ : 0 < δ) (hρ : 0 < ρ)
    (low : ∀ n (x : Z4), (∀ i, |a n * x i - z i| ≤ ρ) → δ ≤ h n x) (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ σ, f (Phi4.Phi (Jc (nphi (l n) (mu n))) (a n) (h n) σ / √(∫ τ, Phi4.Phi (Jc (nphi (l n) (mu n))) (a n) (h n) τ ^ 2 ∂(μ n : Measure Phi4.Cfg)))
      ∂(μ n : Measure Phi4.Cfg)) atTop (𝓝 (∫ x, f x ∂gaussianReal 0 1)) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi_unif
  refine Phi4.phi_b (C₁ := C₁) (P := P) (c₀ := c₀) (c₅ := c₅) (c₆ := c₆) (Sig := Sig) (J := fun n => Jc (nphi (l n) (mu n))) h2 h4 ha T (hR.mono fun n h => ?_) hμ h0 hh hδ hρ low f
  have G := F (hl n) (mu n)
  exact ⟨hl n, h.1, h.2.1, G.C1, G.C1', G.C2, G.C3, G.C4, G.crit, h.2.2⟩

end seq

/-- **(R) at small offsets, with one bound `t₀` and one `Σ` for all critical `φ⁴` models.** -/
theorem phi_R_unif : ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ Sig : ℝ≥0, ∀ {l mu a : ℝ} {t : ℝ × ℝ}, 0 < l → 0 < a → a ≤ 1 → 0 ≤ t → t.1 + t.2 ≤ t₀ → PhiR Sig l mu a t := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi_unif
  set M := cR c₄ with hM
  set τ : ℝ := 1 / (41472 * M + 1) with hτ
  have M0 : (0 : ℝ) ≤ M := M.2
  have τ0 : 0 < τ := by positivity
  have τM : 41472 * (M * τ) ≤ 1 := by rw [hτ, ← mul_assoc, mul_one_div, div_le_one (by positivity)]; linarith
  refine ⟨τ / (2400000000 * C₁), by positivity, 2 * M, fun {l mu a t} hl an a1 tn ts => ⟨an, tn, fun x => ?_⟩⟩
  have G := F hl mu
  have hs : ENNReal.ofReal (t.1 + t.2) * SP (Jc (nphi l mu)) (flat (Phi4.phG0 l mu (Jc (nphi l mu)))) a ≤ ENNReal.ofReal τ := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ts) (S0_le an a1 (G.pos h2) h1.le G.C1 G.C1')).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
  rw [← Phi4.flat_fun hl]
  refine resp_small (M := M) an a1 (add_nonneg tn.1 tn.2) (phG0_even hl mu _) (gInf_symm' _ _) (Phi4.phG_le hl tn) (phG_added hl mu _ tn _)
    (fun x => resp_flat an a1 (G.pos h2) h4.le G.C3 G.C4 x) ?_ x
  calc _ ≤ 41472 * ((M : ℝ≥0∞) * ENNReal.ofReal τ) := by gcongr
    _ = ENNReal.ofReal (41472 * (M * τ)) := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul M0, ENNReal.ofReal_coe_nnreal]; simp
    _ ≤ 1 := ENNReal.ofReal_le_one.2 τM

/-- **All critical `φ⁴` models on the sphere at small offsets**: (R) holds and `W/S² → 0`, for any parameters `l_n > 0`, `μ_n`, with one `t₀` and nothing assumed. -/
theorem phi_seq_small : ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ Sig : ℝ≥0, ∀ {l mu a : ℕ → ℝ} {t : ℕ → ℝ × ℝ}, (∀ n, 0 < l n) → Tendsto a atTop (𝓝 0) →
    (∀ᶠ n in atTop, 0 < a n ∧ 0 ≤ t n ∧ (t n).1 + (t n).2 ≤ t₀) →
    (∀ᶠ n in atTop, PhiR Sig (l n) (mu n) (a n) (t n)) ∧ Phi4.Triv l mu a t fun n => Jc (nphi (l n) (mu n)) := by
  obtain ⟨t₀, p, Sig, H⟩ := phi_R_unif
  refine ⟨t₀, p, Sig, fun {l mu a t} hl ha h => ?_⟩
  have R : ∀ᶠ n in atTop, PhiR Sig (l n) (mu n) (a n) (t n) := by
    filter_upwards [h, ha.eventually_le_const zero_lt_one] with n hn a1 using H (hl n) hn.1 a1 hn.2.1 hn.2.2
  refine ⟨R, phi_seq_triv hl ha R ?_⟩
  have L : Tendsto (fun n => t₀ * a n) atTop (𝓝 0) := by simpa using ha.const_mul t₀
  exact squeeze_zero' (h.mono fun n hn => mul_nonneg (add_nonneg hn.2.1.1 hn.2.1.2) hn.1.le) (h.mono fun n hn => mul_le_mul_of_nonneg_right hn.2.2 hn.1.le) L

/-- **Their fields are Gaussian in the limit**, with nothing assumed. -/
theorem phi_seq_small_b : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ {l mu a : ℕ → ℝ} {t : ℕ → ℝ × ℝ}, (∀ n, 0 < l n) → Tendsto a atTop (𝓝 0) →
    (∀ᶠ n in atTop, 0 < a n ∧ 0 ≤ t n ∧ (t n).1 + (t n).2 ≤ t₀) →
    ∀ {μ : ℕ → ProbabilityMeasure Phi4.Cfg}, (∀ᶠ n in atTop, Phi4.IsState (l n) (mu n) (Jc (nphi (l n) (mu n))) (t n) (a n) (μ n)) →
    ∀ {h : ℕ → Z4 → ℝ} {H δ ρ : ℝ} {z : Fin 4 → ℝ}, (∀ n x, 0 ≤ h n x) → (∀ n x, h n x ≤ H) → 0 < δ → 0 < ρ →
    (∀ n (x : Z4), (∀ i, |a n * x i - z i| ≤ ρ) → δ ≤ h n x) → ∀ f : BoundedContinuousFunction ℝ ℝ,
    Tendsto (fun n => ∫ σ, f (Phi4.Phi (Jc (nphi (l n) (mu n))) (a n) (h n) σ / √(∫ τ, Phi4.Phi (Jc (nphi (l n) (mu n))) (a n) (h n) τ ^ 2 ∂(μ n : Measure Phi4.Cfg)))
      ∂(μ n : Measure Phi4.Cfg)) atTop (𝓝 (∫ x, f x ∂gaussianReal 0 1)) := by
  obtain ⟨t₀, p, Sig, T⟩ := phi_seq_small
  refine ⟨t₀, p, fun {l mu a t} hl ha hh μ hμ h H δ ρ z k0 k1 k2 k3 low f => ?_⟩
  obtain ⟨R, W⟩ := T (mu := mu) hl ha hh
  exact phi_seq_b hl ha R W hμ k0 k1 k2 k3 low f

/-- **The uniform statement**: `W/S² ≤ ε` for all critical `φ⁴` models with (R), if `a` and `t a` are at most `η`; `η` depends on `Σ` and `ε` only. -/
theorem phi_unif (Sig : ℝ≥0) {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ {l mu a : ℝ} {t : ℝ × ℝ}, 0 < l → PhiR Sig l mu a t → a ≤ η → (t.1 + t.2) * a ≤ η →
    (WP (Jc (nphi l mu)) (Phi4.phU l mu (Jc (nphi l mu)) t a) a).toReal / Phi4.Sr l mu (Jc (nphi l mu)) t a ^ 2 ≤ ε := by
  by_contra! hc
  choose l mu a t hl hR ha ht hw using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have la : Tendsto a atTop (𝓝 0) := squeeze_zero (fun n => (hR n).1.le) ha z
  have lt : Tendsto (fun n => ((t n).1 + (t n).2) * a n) atTop (𝓝 0) := squeeze_zero (fun n => mul_nonneg (add_nonneg (hR n).2.1.1 (hR n).2.1.2) (hR n).1.le) ht z
  obtain ⟨n, hn⟩ := ((phi_seq_triv hl la (Eventually.of_forall hR) lt).lim.eventually (gt_mem_nhds hε)).exists
  exact absurd hn (not_lt.2 (hw n).le)

/-- **The uniform statement at small offsets**, with nothing assumed. -/
theorem phi_small_unif : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ {ε : ℝ}, 0 < ε → ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {l mu a : ℝ} {t : ℝ × ℝ}, 0 < l → 0 < a → a ≤ a₀ → 0 ≤ t → t.1 + t.2 ≤ t₀ →
    (WP (Jc (nphi l mu)) (Phi4.phU l mu (Jc (nphi l mu)) t a) a).toReal / Phi4.Sr l mu (Jc (nphi l mu)) t a ^ 2 ≤ ε := by
  obtain ⟨t₀, p, Sig, H⟩ := phi_R_unif
  refine ⟨t₀, p, fun {ε} hε => ?_⟩
  obtain ⟨η, η0, U⟩ := phi_unif Sig hε
  refine ⟨min (min 1 η) (η / t₀), by positivity, fun {l mu a t} hl an a0 tn ts => ?_⟩
  have a1 := a0.trans ((min_le_left _ _).trans (min_le_left _ _))
  refine U hl (H hl an a1 tn ts) (a0.trans ((min_le_left _ _).trans (min_le_right _ _))) ?_
  calc _ ≤ t₀ * a := mul_le_mul_of_nonneg_right ts an.le
    _ ≤ t₀ * (η / t₀) := mul_le_mul_of_nonneg_left (a0.trans (min_le_right _ _)) p.le
    _ = η := mul_div_cancel₀ _ p.ne'

end DSTriviality.Flat
