import RealTime.SoftPj
import RealTime.HeavyMain
/-!
# The scale of the mass law is the one of the tori

`mass_scale`: for tori of large enough `q` with the second moments of `TorLim`, and any scale `Zs` with `AllMassAt`, the field strengths agree and `2 z_* / r_a / Zs → 1`.
-/
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
namespace RealTime.Soft.P
open Rg RealTime.Mass RealTime.Heavy

/-- The second moment on `ℤ⁴`, `t ≥ 0`. -/
theorem lat_second {l b r : ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) : ∃ q₁ : ℕ, ∀ q, q₁ ≤ q → ∀ T : bx_Fam, sh_Geo T q → TorLim T l b r →
    ∀ (a t : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (τ : ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) → (∀ n, bx_IsSt l b (a n) (t n) (σ n)) → τ < 1 →
      Tendsto (fun n => T.tau (a n) (t n)) atTop (𝓝 τ) → Tendsto (fun n => (bx_latSys (a n) (σ n)).S) atTop (𝓝 (r * bx_vv / (2 * (1 - τ)))) := by
  obtain ⟨q₁, h1⟩ := bxS_seq hl hl4 hb 2 (4 / r)
  refine ⟨q₁, fun q q1 T G L a t σ τ a0 ha t0 hσ τ1 hτ => ?_⟩
  have p := L.pos r0 a0 ha
  have lT := L.lim a t τ a0 ha (Or.inl ⟨t0, τ1⟩) hτ
  have hL := sh1_LL a0 ha
  have d := h1 q q1 T G a t σ a0 ha t0 hσ (by
    filter_upwards [hτ.eventually (gt_mem_nhds τ1), p] with n e ⟨z0, h⟩
    have e : T.ra (a n) * t n / (2 * T.zs (a n)) < 1 := e
    rw [div_lt_one (by positivity)] at e
    rw [div_mul_eq_mul_div, le_div_iff₀ r0]
    nlinarith [mul_le_mul_of_nonneg_right h.le (t0 n)]) (by
    filter_upwards [lT.eventually (gt_mem_nhds (lt_add_one _)), hL.eventually_ge_atTop (r * bx_vv / (2 * (1 - τ)) + 1)] with n h1 h2
    exact Or.inr (h1.le.trans h2)) 2 le_rfl fun _ => 1
  simp only [← bxS_mm_S] at d
  have := lT.add d
  rw [add_zero] at this
  exact this.congr fun n => by ring

/-- The two scales. -/
theorem mass_scale {l b r r' : ℝ} {Zs : ℝ → ℝ} (hl : 0 < l) (hl4 : l ≤ 4) (hb : Critical (phiSpin (l / 4) b) 1) (r0 : 0 < r) (r0' : 0 < r') (M : AllMassAt l b r' Zs) :
    ∃ q₁ : ℕ, ∀ q, q₁ ≤ q → ∀ T : bx_Fam, sh_Geo T q → TorLim T l b r → r' = r ∧ Tendsto (fun a => T.zs a / T.ra a / Zs a) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  obtain ⟨q₁, H⟩ := lat_second hl hl4 hb r0
  have v := bx_vv_pos
  have v' : 8 * Real.pi ^ 2 / 3 = bx_vv := rfl
  refine ⟨q₁, fun q q1 T G L => ?_⟩
  have er : r' = r := by
    set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have ap : ∀ n, 0 < a n := fun n => by simp only [a]; positivity
    have a0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    choose σ hσ using fun n => ex_st hl hb (a n) 0
    have h1 := H q q1 T G L a (fun _ => 0) σ 0 ap a0 (fun _ => le_rfl) hσ one_pos (by unfold bx_Fam.tau; simp)
    have h2 := (M.law a (fun _ => 0) σ 0 ap a0 hσ one_pos (by simp)).2.1.2
    have e : r * bx_vv / (2 * (1 - 0)) = r' * (8 * Real.pi ^ 2 / 3) / (2 * (1 - 0)) := tendsto_nhds_unique h1 h2
    rw [v'] at e
    have : r * bx_vv = r' * bx_vv := by linarith
    exact (mul_right_cancel₀ v.ne' this).symm
  refine ⟨er, tendsto_of_seq_tendsto fun a ha => ?_⟩
  have ha0 := tendsto_nhdsWithin_iff.1 ha
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ha0.2
  rw [← tendsto_add_atTop_iff_nat n₀]
  have a0 : ∀ n, 0 < a (n + n₀) := fun n => hn₀ _ (by omega)
  have ha := (tendsto_add_atTop_iff_nat n₀).2 ha0.1
  have p := L.pos r0 a0 ha
  set t : ℕ → ℝ := fun n => max 0 (T.zs (a (n + n₀)) / T.ra (a (n + n₀))) with ht
  have e : ∀ᶠ n in atTop, t n = T.zs (a (n + n₀)) / T.ra (a (n + n₀)) := by
    filter_upwards [p] with n ⟨z0, h⟩
    have : 0 < T.ra (a (n + n₀)) := by linarith
    exact max_eq_right (by positivity)
  choose σ hσ using fun n => ex_st hl hb (a (n + n₀)) (t n)
  have h1 := H q q1 T G L _ t σ (1 / 2) a0 ha (fun n => le_max_left _ _) hσ (by norm_num) (tendsto_const_nhds.congr' (by
    filter_upwards [e, p] with n e ⟨z0, h⟩
    have : 0 < T.ra (a (n + n₀)) := by linarith
    rw [e]; unfold bx_Fam.tau; field_simp))
  have h2 := M.conv _ t σ 1 one_pos a0 ha hσ (by
    rw [er, v']
    have h1 : Tendsto (fun n => ∫ φ, (a (n + n₀) ^ 3 * sphField (a (n + n₀)) 1 φ) ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (r * bx_vv / (2 * (1 - 1 / 2)))) := h1
    rwa [show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num] at h1)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h2
  refine h2.congr' ?_
  filter_upwards [e] with n e
  rw [e]; rfl
end RealTime.Soft.P
