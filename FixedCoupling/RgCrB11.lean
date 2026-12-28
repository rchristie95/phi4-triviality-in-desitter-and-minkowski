import FixedCoupling.RgCrB8
import FixedCoupling.RgCrB9
import FixedCoupling.RgCrB10
/-!
# Package C8: **`crit_b`**
At the site mass of the flow the two-point function of the torus at the lowest momenta is that of the free covariance `(1+z₀)(-Δ+m²)⁻¹`, up to a relative
error `O(ḡ_{N-1})`.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedVariables false
namespace Rg

/-- Averages of the last weight over the remaining field, from the pointwise bounds. -/
theorem crB_avg {Ω W : Type*} [MeasurableSpace Ω] [AddCommGroup W] [Module ℝ W] {μ : Measure Ω} [IsProbabilityMeasure μ] {x : Ω → W} {Z : W → ℂ} {Φ : Ω → ℝ} {g A b : ℝ}
    (hm : ∀ ψ, AEStronglyMeasurable (fun ζ => Z (ψ + x ζ)) μ) (hb : ∀ φ, ‖Z φ‖ ≤ b) (hΦ : Integrable Φ μ) (h2 : ∫ ζ, Φ ζ ∂μ ≤ 2) (hg : 0 ≤ g * A)
    (h1 : ∀ ζ, ‖Z (x ζ) - 1‖ ≤ g * A * Φ ζ) : ‖∫ ζ, Z (0 + x ζ) ∂μ - 1‖ ≤ 2 * (g * A) ∧
    ∀ (w : W) (s : ℝ), (∀ ζ, ‖Z (x ζ + s • w) + Z (x ζ + (-s) • w) - 2 * Z (x ζ)‖ ≤ g * A * Φ ζ * s ^ 2) →
      ‖∫ ζ, Z (s • w + x ζ) ∂μ + ∫ ζ, Z ((-s) • w + x ζ) ∂μ - 2 * ∫ ζ, Z (0 + x ζ) ∂μ‖ ≤ 2 * (g * A) * s ^ 2 := by
  have I : ∀ ψ, Integrable (fun ζ => Z (ψ + x ζ)) μ := fun ψ => Integrable.of_bound (hm ψ) b (ae_of_all _ fun ζ => hb _)
  constructor
  · have e : ∫ ζ, Z (0 + x ζ) ∂μ - 1 = ∫ ζ, (Z (0 + x ζ) - 1) ∂μ := by rw [integral_sub (I 0) (integrable_const _)]; simp
    rw [e]
    refine (norm_integral_le_of_norm_le (hΦ.const_mul (g * A)) (ae_of_all _ fun ζ => by rw [zero_add]; exact h1 ζ)).trans ?_
    rw [integral_const_mul]; nlinarith
  · intro w s h
    have e : ∫ ζ, Z (s • w + x ζ) ∂μ + ∫ ζ, Z ((-s) • w + x ζ) ∂μ - 2 * ∫ ζ, Z (0 + x ζ) ∂μ =
        ∫ ζ, (Z (s • w + x ζ) + Z ((-s) • w + x ζ) - 2 * Z (0 + x ζ)) ∂μ := by
      rw [integral_sub (f := fun ζ => Z (s • w + x ζ) + Z ((-s) • w + x ζ)) (g := fun ζ => 2 * Z (0 + x ζ)) ((I _).add (I _)) ((I 0).const_mul 2),
        integral_add (I _) (I _), integral_const_mul]
    rw [e]
    refine (norm_integral_le_of_norm_le (hΦ.const_mul (g * A * s ^ 2)) (ae_of_all _ fun ζ => ?_)).trans ?_
    · rw [zero_add, add_comm (s • w), add_comm ((-s) • w)]; exact (h ζ).trans (le_of_eq (by ring))
    · rw [integral_const_mul]
      have : 0 ≤ g * A * s ^ 2 := by positivity
      nlinarith

set_option maxHeartbeats 1600000 in
/-- **(b)** on one torus. -/
theorem crB_b : crit_b := by
  intro P hP Nc hNc k₀ hk hk1
  obtain ⟨κs, a1, S1⟩ := crB_Z P hP Nc hNc k₀ hk hk1
  refine ⟨κs, a1, fun κ hκ hκ' => ?_⟩
  obtain ⟨L₁, S1⟩ := S1 κ hκ hκ'
  have hN2 : 2 ≤ Nc := by omega
  obtain ⟨τ, hτ, S2⟩ := crB_point P
  obtain ⟨L₂, S3⟩ := crB_mom (Nh := Nc) (cov_cut_f0 hN2) (cov_f0_zero _) (P := P) (by omega) hτ
  refine ⟨max (max L₁ L₂) (100 + 2 * P), fun L _ hL l₀ hl₀ => ⟨1, le_rfl, fun Cp hCp => ?_⟩⟩
  have hL1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL2 : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL3 : 100 + 2 * P ≤ L := (le_max_right _ _).trans hL
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have L0 : (0 : ℝ) < L := by linarith
  have l1 : (1 : ℝ) ≤ l₀ := (one_le_pow₀ L1).trans hl₀
  have l0 : (0 : ℝ) < l₀ := by linarith
  obtain ⟨ρs, a2, S1⟩ := S1 L hL1 l₀ hl₀ Cp hCp
  refine ⟨ρs, a2, fun ρ hρ hρ' => ⟨1, one_pos, fun CL CR Cc _ hR _ Mc hOK C hC => ?_⟩⟩
  obtain ⟨B, g₁, hB, a3, a3', S1⟩ := S1 ρ hρ hρ' C hC
  set q : st_Prm := ⟨P, l₀, k₀, κ, ρ⟩ with hq
  obtain ⟨A, hA, S2⟩ := S2 L (by omega) q rfl (by exact_mod_cast l1) hk B hB
  obtain ⟨g₂, a4, S4⟩ := crB_F hN2 hOK
  set D : ℝ := ((l₀ : ℝ) / k₀) ^ 4 + 4 * A + 2 * C + 1 / g₁ + 1 / g₂ with hD
  have D0 : 0 < D := by positivity
  refine ⟨8 * A, 1 / (2 * D), by positivity, by positivity, fun lam hlam hls N hN σ m2 hσ hσ1 hm hm1 gb V K hG k hkk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 2 := ⟨N - 2, by omega⟩
  have lamD : 2 * lam * D ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hls; linarith
  have g0 := hG.pos 0 (by omega)
  -- all couplings are small
  have t1 : 0 ≤ ((l₀ : ℝ) / k₀) ^ 4 := by positivity
  have t2 : 0 < 1 / g₁ := by positivity
  have t3 : 0 < 1 / g₂ := by positivity
  have g0l : gb 0 ≤ 2 * lam := hG.g0 (by omega) hlam (by
    refine le_trans ?_ lamD
    have : C ≤ D := by rw [hD]; linarith
    nlinarith)
  have gs : ∀ i ≤ j + 1, 0 < gb i ∧ gb i * D ≤ 1 := fun i hi => by
    have a := (hG.near 0 i (by omega)).1
    rw [zero_add] at a
    exact ⟨hG.pos i (by omega), (mul_le_mul_of_nonneg_right (a.trans g0l) D0.le).trans lamD⟩
  have use : ∀ i ≤ j + 1, ∀ x, 0 ≤ x → x ≤ D → x * gb i ≤ 1 := fun i hi x hx h => by
    obtain ⟨a, b⟩ := gs i hi
    calc _ ≤ D * gb i := by gcongr
      _ = gb i * D := mul_comm _ _
      _ ≤ 1 := b
  have G1 : ∀ i ≤ j + 1, gb i ≤ g₁ := fun i hi => by
    have := use i hi (1 / g₁) t2.le (by rw [hD]; linarith)
    rwa [one_div, inv_mul_le_iff₀ a3, mul_one] at this
  have G2 : gb 0 ≤ g₂ := by
    have := use 0 (by omega) (1 / g₂) t3.le (by rw [hD]; linarith)
    rwa [one_div, inv_mul_le_iff₀ a4, mul_one] at this
  set g := gb (j + 1) with hg
  have gp : 0 < g := (gs _ le_rfl).1
  have gA : 4 * A * g ≤ 1 := use _ le_rfl _ (by positivity) (by rw [hD]; linarith)
  have m0 : 0 < m2 := lt_of_lt_of_le (by positivity) hm
  have m1 : m2 ≤ 1 := hm1.trans (inv_le_one_of_one_le₀ (one_le_pow₀ L1))
  have z1 : 0 < 1 + (V 0).2.1 := by
    have a := (hG.z_le 0 (by omega)).1
    have b := use 0 (by omega) (2 * C) (by positivity) (by rw [hD]; linarith)
    have := (abs_le.1 a).1; linarith
  -- the last weight
  have sc := (crit_ok (Nc := Nc) (Cp := Cp) (q := q) (le_refl (j + 2)) (by omega : 81 ≤ L) (by show 80 + 2 * P < L; omega) hσ hσ1 m0.le hm1).sc j le_rfl
  have ra := hG.ratio j (by omega)
  obtain ⟨sZ, Zh, Zl⟩ := S1 j σ m2 (gb j) g sc (gs j (by omega)).1 (G1 j (by omega)) ra.1 (ra.2.trans (by linarith [(gs j (by omega)).1])) (V (j + 1)) (K (j + 1))
    (hG.K_dom (j + 1) (by omega)).1 (hG.K_dom (j + 1) (by omega)).2 (hG.K_le (j + 1) (by omega))
  obtain ⟨⟨Cb, hCb⟩, r, b, r0, Zb, hF⟩ := S4 j C lam σ m2 gb V K (by omega) (by show 80 + 2 * P < L; omega) hσ hσ1 m0 hm1 hG G2
  set Z : st_Fn L (j + 2) := st_Z (st_wj Nc L (j + 2) (j + 1) σ 0 m2) (crit_V (V (j + 1))) (K (j + 1)) with hZ
  have Pt := S2 j g gp (use _ le_rfl _ t1 (by rw [hD]; linarith)) Z sZ Zh Zl
  obtain ⟨iΦ, eΦ⟩ := S3 L (j + 1) σ m2 l₀ hL2 (by omega) (by omega) hσ hσ1 hm m1 hl₀ (crB_X L (j + 2) (j + 1)) crB_X_grid crB_X_card
  set μ : Measure (EuclideanSpace ℝ (norm_Site 4 (L ^ (j + 2)))) :=
    multivariateGaussian 0 (Matrix.of fun x y => crB_G (st_cuth Nc) (cov_f0 Nc) (L ^ (j + 2)) m2 (σ * L ^ (j + 1) / 2) (y - x)) with hμ
  obtain ⟨M1, M2⟩ := crB_avg (μ := μ) (x := fun ζ => WithLp.ofLp ζ) (Z := Z)
    (fun ψ => (sZ.continuous.measurable.comp (measurable_const.add (WithLp.measurable_ofLp 2 _))).aestronglyMeasurable) Zb iΦ eΦ (mul_pos gp hA).le fun ζ => (Pt (WithLp.ofLp ζ)).1
  set I0 : ℂ := ∫ ζ, Z (0 + WithLp.ofLp ζ) ∂μ with hI0
  have re0 : 1 / 2 ≤ I0.re := by
    have a := (Complex.abs_re_le_norm _).trans M1
    rw [Complex.sub_re, Complex.one_re] at a
    have := (abs_le.1 a).1; linarith
  set F : st_Fld L (j + 2) → ℝ := fun ψ => ∫ ζ, Real.exp (-crB_U (V 0).1 (V 0).2.1 (V 0).2.2 (ψ + WithLp.ofLp ζ))
          ∂(multivariateGaussian 0 (cov_lam (cov_unit (L ^ (j + 2))) 1 m2)⁻¹) with hFdef
  have F0r : F 0 = r * I0.re := by
    have := congrArg Complex.re (hF 0)
    rwa [Complex.ofReal_re, Complex.re_ofReal_mul] at this
  have F0p : 0 < F 0 := by rw [F0r]; exact mul_pos r0 (by linarith)
  -- the size of the test functions
  set ℓ : ℝ≥0 := mom_l l₀ L (j + 1) with hℓ
  have eℓ : (ℓ : ℝ) = l₀ * ((L : ℝ) ^ (j + 1))⁻¹ := flB_l_eq (q := q)
  have ℓ0 : (0 : ℝ) < ℓ := by rw [eℓ]; positivity
  have key := crB_quot (M := L ^ (j + 2)) (lam := lam) (m2 := m2) (g := (V 0).1) (z := (V 0).2.1) (ν := (V 0).2.2) m0 z1 hG.start.2 hCb k
    (B := r * (2 * (g * A)) / (ℓ : ℝ) ^ 2) (t₀ := ℓ) (F0 := F 0) ℓ0 (by simp only [hFdef, zero_add]) F0p fun α t ht => by
      set v : st_Fld L (j + 2) := fun x => Real.cos (crit_ph k x + α) with hv
      have s1 : |t / ℓ| ≤ 1 := by rw [abs_div, abs_of_pos ℓ0, div_le_one ℓ0]; exact ht
      have w1 : st_Ph q (j + 2) (j + 1) ℓ ((ℓ : ℝ) • v) ≤ 1 := by
        have a := crB_cos_Phi (M := L ^ (j + 2)) hkk α (l := ℓ) (NNReal.coe_ne_zero.1 ℓ0.ne') (R := L ^ (j + 1)) (by
          have p4 := Real.pi_le_four
          have : (8 : ℝ) ≤ L := by exact_mod_cast (by omega : 8 ≤ L)
          push_cast
          calc 2 * Real.pi * (L : ℝ) ^ (j + 1) ≤ L * (L : ℝ) ^ (j + 1) := by gcongr; linarith
            _ = _ := by ring) P
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ℓ0]
        calc _ ≤ (ℓ : ℝ) * (ℓ : ℝ)⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ ℓ0.ne'
      have h := M2 ((ℓ : ℝ) • v) (t / ℓ) fun ζ => (Pt (WithLp.ofLp ζ)).2 _ w1 _ s1
      have e1 : (t / (ℓ : ℝ)) • (ℓ : ℝ) • v = t • v := by rw [smul_smul, div_mul_cancel₀ _ ℓ0.ne']
      have e2 : (-(t / (ℓ : ℝ))) • (ℓ : ℝ) • v = (-t) • v := by rw [smul_smul, neg_mul, div_mul_cancel₀ _ ℓ0.ne']
      rw [e1, e2] at h
      have c : ((F (t • v) + F ((-t) • v) - 2 * F 0 : ℝ) : ℂ) =
          (r : ℂ) * (∫ ζ, Z (t • v + WithLp.ofLp ζ) ∂μ + ∫ ζ, Z ((-t) • v + WithLp.ofLp ζ) ∂μ - 2 * I0) := by
        push_cast
        rw [hF (t • v), hF ((-t) • v), hF 0]; ring
      show |F (t • v) + F ((-t) • v) - 2 * F 0| ≤ _
      rw [← Real.norm_eq_abs, ← Complex.norm_real, c, norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le]
      calc _ ≤ r * (2 * (g * A) * (t / ℓ) ^ 2) := by gcongr
        _ = _ := by rw [div_pow]; ring
  refine key.trans ?_
  -- arithmetic
  set y := crit_sy (L ^ (j + 2)) k + m2 with hy
  have ym : m2 ≤ y := by have := crI_sy0 (M := L ^ (j + 2)) k; linarith
  have big : 1 ≤ y * (((L ^ (j + 2) : ℕ)) : ℝ) ^ 4 * (ℓ : ℝ) ^ 2 := by
    have a : ((L : ℝ) ^ (2 * (j + 2) + 2))⁻¹ * (((L ^ (j + 2) : ℕ)) : ℝ) ^ 4 * (ℓ : ℝ) ^ 2 = l₀ ^ 2 := by
      rw [eℓ]; push_cast
      have : (L : ℝ) ^ (2 * (j + 2) + 2) * ((L : ℝ) ^ (j + 1)) ^ 2 = ((L : ℝ) ^ (j + 2)) ^ 4 := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      rw [mul_pow, ← this]; field_simp
    calc (1 : ℝ) ≤ (l₀ : ℝ) ^ 2 := one_le_pow₀ l1
      _ = _ := a.symm
      _ ≤ _ := by gcongr; exact hm.trans ym
  have M0 : (0 : ℝ) < (((L ^ (j + 2) : ℕ)) : ℝ) ^ 4 := by push_cast; positivity
  have y0 : 0 < y := lt_of_lt_of_le m0 ym
  rw [div_le_iff₀ (by positivity), F0r]
  show _ ≤ 8 * A * g * _
  have e : 2 * (r * (2 * (g * A)) / (ℓ : ℝ) ^ 2) = 4 * r * g * A * ((ℓ : ℝ) ^ 2)⁻¹ := by ring
  rw [e]
  have f : ((ℓ : ℝ) ^ 2)⁻¹ ≤ y * (((L ^ (j + 2) : ℕ)) : ℝ) ^ 4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; exact big
  calc _ ≤ 4 * r * g * A * (y * (((L ^ (j + 2) : ℕ)) : ℝ) ^ 4) * (2 * I0.re) := by
        have : (1 : ℝ) ≤ 2 * I0.re := by linarith
        refine (mul_le_mul_of_nonneg_left f (by positivity)).trans (le_mul_of_one_le_right (by positivity) this)
    _ = _ := by ring
end Rg
