import FixedCoupling.RgStH8i
/-!
# Package 8, file 8j: the moments of the noise near a small polymer, in the norm of the next scale (`stH_noise`)
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
theorem stH_noise_exp (P Nc : ℕ) (hNc : 2 * P + 15 ≤ 2 * Nc) : ∃ L₀ : ℕ, ∀ E : st_Env, E.Ok → E.q.P = P → E.Nc = Nc → L₀ ≤ E.L →
    ∀ (Y : Finset E.Bk), Y.card ≤ 16 →
      Integrable (fun ζ => Real.exp (2 * E.php false (st_sq Y) (WithLp.ofLp ζ) ^ 2)) (st_P E.Γ) ∧
        ∫ ζ, Real.exp (2 * E.php false (st_sq Y) (WithLp.ofLp ζ) ^ 2) ∂(st_P E.Γ) ≤ 2 ^ 16 := by
  classical
  obtain ⟨c₁, C, hc₁, -, H⟩ := mom_lemma3_poly (cov_cut_f0 (show 2 ≤ Nc by omega)) (cov_f0_zero Nc) P 16 hNc
  obtain ⟨L₁, hL₁⟩ := mom_large hc₁ 2 P
  refine ⟨L₁, ?_⟩
  rintro E hE rfl rfl hL Y hY
  have hj := (stE_j hE).le
  have hL1 := hE.sc.hL
  obtain ⟨n0, -, h3⟩ := hL₁ E.L E.N E.j E.j E.σ E.aD E.a E.T 1 hE.sc hL E.q.l₀ 2 hE.l0 (by norm_num) le_rfl
  obtain ⟨a1, a2, a3⟩ := H E.L E.N E.j E.j E.σ E.aD E.a E.T 1 hE.sc E.q.l₀ (2 * E.L ^ (2 * E.q.P + 2)) n0 (by positivity) h3 (Y.image st_cor)
    (card_image_le.trans hY) (by intro x hx; obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_coe.1 hx); exact st_cor_grid b) (st_sq Y) (by
      rintro x ⟨b, hb, hx⟩
      refine ⟨st_cor b, mem_image_of_mem _ hb, ?_⟩
      have : x ∈ st_nb 16 b := stF_nb_mono (by norm_num) b hx
      rw [← stE_nb_box] at this; exact mem_coe.1 this)
  have hle : ∀ ζ : EuclideanSpace ℝ E.Site, Real.exp (2 * E.php false (st_sq Y) (WithLp.ofLp ζ) ^ 2) ≤
      Real.exp (2 * E.L ^ (2 * E.q.P + 2) * mom_nrm E.q.P E.q.l₀ E.L E.j (st_sq Y) (WithLp.ofLp ζ) ^ 2) := fun ζ => by
    refine Real.exp_le_exp.2 ?_
    have h0 : 0 ≤ E.php false (st_sq Y) (WithLp.ofLp ζ) := apply_nonneg _ _
    have h1 : E.php false (st_sq Y) (WithLp.ofLp ζ) ≤ (E.L : ℝ) ^ (1 + E.q.P) * mom_nrm E.q.P E.q.l₀ E.L E.j (st_sq Y) (WithLp.ofLp ζ) :=
      mom_plus n0 (by omega) E.j E.q.P (st_sq Y) (WithLp.ofLp ζ)
    have h2 := pow_le_pow_left₀ h0 h1 2
    calc _ ≤ 2 * ((E.L : ℝ) ^ (1 + E.q.P) * mom_nrm E.q.P E.q.l₀ E.L E.j (st_sq Y) (WithLp.ofLp ζ)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul]; ring_nf
  have hc : Continuous fun ζ : EuclideanSpace ℝ E.Site => E.php false (st_sq Y) (WithLp.ofLp ζ) := mom_cont _
  have hi : Integrable (fun ζ => Real.exp (2 * E.php false (st_sq Y) (WithLp.ofLp ζ) ^ 2)) (st_P E.Γ) := by
    refine Integrable.mono' a1 (Real.continuous_exp.comp (continuous_const.mul (hc.pow 2))).aestronglyMeasurable (Filter.Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]; exact hle ζ
  refine ⟨hi, (integral_mono hi a1 hle).trans (a2.trans (a3.trans ?_))⟩
  exact pow_le_pow_right₀ (by norm_num) (card_image_le.trans hY)

theorem stH_noise : st_lvl0 fun E C => ∀ Y : Finset E.Bk, Y.card ≤ 16 →
    ∫⁻ ζ, ENNReal.ofReal ((1 + E.php false (st_sq Y) (WithLp.ofLp ζ)) ^ 50 * Real.exp (5 * ∑ b ∈ Y, E.nz E.j b (WithLp.ofLp ζ) ^ 2)) ∂(st_P E.Γ) ≤
      ENNReal.ofReal C := by
  refine stE_mk fun P Nc k₀ κ hP hNc _ _ _ => ?_
  obtain ⟨L₁, H1⟩ := stH_noise_exp P Nc hNc
  obtain ⟨L₂, H2⟩ := stE_mom P Nc hNc 10
  have K1 : 1 ≤ Real.exp ((50 : ℝ) ^ 2 / 4) := Real.one_le_exp (by norm_num)
  refine ⟨Real.exp ((50 : ℝ) ^ 2 / 4) * 2 ^ 16, by nlinarith, max L₁ L₂, fun _ _ => 1, fun _ _ => one_pos, fun E hE h1 h2 _ _ hL _ Y hY => ?_⟩
  obtain ⟨i1, b1⟩ := H1 E hE h1 h2 ((le_max_left _ _).trans hL) Y hY
  obtain ⟨i2, b2⟩ := H2 E hE h1 h2 ((le_max_right _ _).trans hL) 10 (by norm_num) le_rfl Y E.j (Or.inl rfl)
  have b2 := b2.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hY)
  set K := Real.exp ((50 : ℝ) ^ 2 / 4) with hK
  have hle : ∀ ζ : EuclideanSpace ℝ E.Site, (1 + E.php false (st_sq Y) (WithLp.ofLp ζ)) ^ 50 * Real.exp (5 * ∑ b ∈ Y, E.nz E.j b (WithLp.ofLp ζ) ^ 2) ≤
      K / 2 * (Real.exp (2 * E.php false (st_sq Y) (WithLp.ofLp ζ) ^ 2) + Real.exp (10 * ∑ b ∈ Y, E.nz E.j b (WithLp.ofLp ζ) ^ 2)) := fun ζ => by
    set x := E.php false (st_sq Y) (WithLp.ofLp ζ)
    set S := ∑ b ∈ Y, E.nz E.j b (WithLp.ofLp ζ) ^ 2
    have h0 : 0 ≤ x := apply_nonneg _ _
    have := mom_pow_exp h0 (r := 50) (by norm_num)
    rw [show ((50 : ℝ)) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    push_cast at this
    have e1 : Real.exp (2 * x ^ 2) = Real.exp (x ^ 2) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    have e2 : Real.exp (10 * S) = Real.exp (5 * S) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [e1, e2]
    have p1 := Real.exp_pos (x ^ 2); have p2 := Real.exp_pos (5 * S)
    calc _ ≤ (K * Real.exp (x ^ 2)) * Real.exp (5 * S) := mul_le_mul_of_nonneg_right this p2.le
      _ = K * (Real.exp (x ^ 2) * Real.exp (5 * S)) := by ring
      _ ≤ K * ((Real.exp (x ^ 2) ^ 2 + Real.exp (5 * S) ^ 2) / 2) := by gcongr; nlinarith [sq_nonneg (Real.exp (x ^ 2) - Real.exp (5 * S))]
      _ = _ := by ring
  refine (lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (hle ζ)).trans ?_
  have i3 : Integrable (fun ζ : EuclideanSpace ℝ E.Site => K / 2 * (Real.exp (2 * E.php false (st_sq Y) (WithLp.ofLp ζ) ^ 2) + Real.exp (10 * ∑ b ∈ Y, E.nz E.j b (WithLp.ofLp ζ) ^ 2))) (st_P E.Γ) := (i1.add i2).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal i3 (Filter.Eventually.of_forall fun ζ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul, integral_add i1 i2]
  calc _ ≤ K / 2 * (2 ^ 16 + 2 ^ 16) := by gcongr
    _ = _ := by ring
end Rg
