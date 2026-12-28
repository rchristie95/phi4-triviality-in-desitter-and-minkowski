import FixedCoupling.RgMom6

/-!
`notes/t3_covariance.md`, the last part of **Lemma 3** and **Proposition 5** (T3 for regulators), on the torus.

* `mom_lemma3_large`, `mom_lemma3_large_poly`: for `l₀ ≥ L^(2P+9)` the exponential moments of Lemma 3 are at most
  `2^|X|` for all `τ ≤ τ₀`, `L ≥ L(τ₀)`, for the norms with `l`, with `l₊`, and for small polymers.
* `mom_lemma3_moments`: `E ‖ζ‖^r ≤ C_r` for both norms, `C_r` independent of `L` and `j`.
* `mom_prop5`: `E₊ sup_s ∏_(b ∈ X) 𝒢^(q)(b, φ + s(b)ζ) (1 + ‖ζ‖_(l,Φ(nb b)))^r (1 + ‖ζ‖_(l₊,Φ₊(nb b)))^r'
  ≤ C^|X| 𝒢^(2q)(X, φ)`, the supremum over all functions `s` from the blocks to `[0, 1]` inside the expectation.
  `C` depends on `r`, `r'` only. `mom_prop5_G` is the same for `G^q`, `G^(2q)`. `r' = 0` is the first statement
  of the text, `r' > 0` the one with the additional factor.
* `mom_cG_prod`: `𝒢^(q)(X, ·)` with a field for each block is the product over the blocks.
* `mom_sup_meas`: the supremum is measurable, so the expectation in `mom_prop5` is an ordinary one.
* `mom_g_small`: "`g ≤ g_*(L)`" of the text gives the hypothesis `κ₀ (l/𝔥)² ≤ 1` used here.

Differences from the text: the expectation is written as an integral with values in `[0, ∞]`. The noise may have the
covariance `s Γ_(j+1)`, `s ≤ 1/d_j` (see `RgMom5`). Schwarz' inequality is replaced by `ab ≤ (a² + b²)/2`.
`nb b` is any set between the block and the blocks at distance at most 16.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Rg

variable {N : ℕ} {h f : ℝ → ℝ}

/-- `L ≥ L(τ₀)` and `l₀ ≥ L^(2P+9)` give both conditions of Lemma 3. -/
lemma mom_large {c₁ : ℝ} (hc₁ : 0 < c₁) (τ₀ : ℝ) (P : ℕ) : ∃ L₀ : ℕ, ∀ (L Nt j jm : ℕ) (σ aD a T s : ℝ),
    mom_Scale P L Nt j jm σ aD a T s → L₀ ≤ L → ∀ (l₀ : ℝ≥0) (τ : ℝ), (L:ℝ) ^ (2 * P + 9) ≤ l₀ → 0 ≤ τ →
    τ ≤ τ₀ → l₀ ≠ 0 ∧ τ * (σ ^ (2 * P + 10))⁻¹ * L ^ 4 ≤ c₁ * l₀ ^ 2 ∧
      τ * L ^ (2 * P + 2) * (σ ^ (2 * P + 10))⁻¹ * L ^ 4 ≤ c₁ * l₀ ^ 2 := by
  refine ⟨⌈τ₀ / c₁⌉₊, fun L Nt j jm σ aD a T s K hL₀ l₀ τ hl₀ hτ hτ₀ => ?_⟩
  have hL : (81:ℝ) ≤ L := by exact_mod_cast K.hL
  have hp : (0:ℝ) < L ^ (2 * P + 9) := by positivity
  have h1 : τ₀ / c₁ ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hL₀)
  rw [div_le_iff₀ hc₁] at h1
  have h2 : τ * L ^ (2 * P + 2) * (L:ℝ) ^ (2 * P + 14) ≤ c₁ * l₀ ^ 2 := by
    calc τ * L ^ (2 * P + 2) * (L:ℝ) ^ (2 * P + 14) = τ * L ^ (4 * P + 16) := by
          rw [mul_assoc, ← pow_add]; congr 2; ring
      _ ≤ (L * c₁) * L ^ (4 * P + 16) := by gcongr; exact hτ₀.trans h1
      _ = c₁ * L ^ (4 * P + 17) := by rw [pow_succ _ (4 * P + 16)]; ring
      _ ≤ c₁ * L ^ (4 * P + 18) := by gcongr <;> linarith
      _ = c₁ * ((L:ℝ) ^ (2 * P + 9)) ^ 2 := by rw [← pow_mul]; congr 2; ring
      _ ≤ _ := by gcongr
  have h3 := mom_cond K (by positivity) h2
  refine ⟨fun h => ?_, ?_, h3⟩
  · rw [h, NNReal.coe_zero] at hl₀; linarith
  · refine le_trans ?_ h3
    have h4 : (1:ℝ) ≤ L ^ (2 * P + 2) := one_le_pow₀ (by linarith)
    have := K.σ0
    gcongr
    exact le_mul_of_one_le_right hτ h4

/-- **Lemma 3** for `l₀ ≥ L^(2P+9)`, `τ ≤ τ₀`, `L ≥ L(τ₀)`: the norms with `l` and with `l₊`. -/
theorem mom_lemma3_large (H : cov_Cut N h f) (h0 : f 0 ≠ 0) (P : ℕ) (hN : 2 * P + 15 ≤ 2 * N) (τ₀ : ℝ) :
    ∃ L₀ : ℕ, ∀ (L Nt j jm : ℕ) [NeZero L] (σ aD a T s : ℝ),
      mom_Scale P L Nt j jm σ aD a T s → L₀ ≤ L → ∀ (l₀ : ℝ≥0) (τ : ℝ), (L:ℝ) ^ (2 * P + 9) ≤ l₀ → 0 ≤ τ →
      τ ≤ τ₀ → ∀ X : Finset (norm_Site 4 (L ^ Nt)),
      (X : Set (norm_Site 4 (L ^ Nt))) ⊆ mom_grid (L ^ j) →
      ∀ nb : norm_Site 4 (L ^ Nt) → Set (norm_Site 4 (L ^ Nt)),
      (∀ b ∈ X, nb b ⊆ mom_box b (-16 * (L ^ j : ℕ)) (17 * (L ^ j : ℕ))) → ∀ i ∈ ({j, j + 1} : Set ℕ),
      Integrable (fun ζ => Real.exp (τ * ∑ b ∈ X, mom_nrm P l₀ L i (nb b) (WithLp.ofLp ζ) ^ 2))
          (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ∧
        ∫ ζ, Real.exp (τ * ∑ b ∈ X, mom_nrm P l₀ L i (nb b) (WithLp.ofLp ζ) ^ 2)
          ∂(multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ≤ 2 ^ X.card := by
  obtain ⟨c₁, C, hc₁, hC0, hC⟩ := mom_lemma3 H h0 P hN
  obtain ⟨c₂, C', hc₂, hC0', hC'⟩ := mom_lemma3_plus H h0 P hN
  obtain ⟨L₁, hL₁⟩ := mom_large hc₁ τ₀ P
  obtain ⟨L₂, hL₂⟩ := mom_large hc₂ τ₀ P
  refine ⟨max L₁ L₂, fun L Nt j jm _ σ aD a T s K hL l₀ τ hl₀ hτ hτ₀ X hX nb hnb i hi => ?_⟩
  obtain ⟨h1, h2, _⟩ := hL₁ L Nt j jm σ aD a T s K ((le_max_left _ _).trans hL) l₀ τ hl₀ hτ hτ₀
  obtain ⟨_, _, h3⟩ := hL₂ L Nt j jm σ aD a T s K ((le_max_right _ _).trans hL) l₀ τ hl₀ hτ hτ₀
  rcases hi with rfl | hi
  · obtain ⟨a1, a2, a3⟩ := hC L Nt i jm σ aD a T s K l₀ τ h1 hτ h2 X hX nb hnb
    exact ⟨a1, a2.trans a3⟩
  · obtain rfl : i = j + 1 := hi
    obtain ⟨a1, a2, a3⟩ := hC' L Nt j jm σ aD a T s K l₀ τ h1 hτ h3 X hX nb hnb
    exact ⟨a1, a2.trans a3⟩

/-- **Lemma 3** for `l₀ ≥ L^(2P+9)`, `τ ≤ τ₀`, `L ≥ L(τ₀, m)`: small polymers with at most `m` blocks. -/
theorem mom_lemma3_large_poly (H : cov_Cut N h f) (h0 : f 0 ≠ 0) (P m : ℕ) (hN : 2 * P + 15 ≤ 2 * N) (τ₀ : ℝ) :
    ∃ L₀ : ℕ, ∀ (L Nt j jm : ℕ) [NeZero L] (σ aD a T s : ℝ),
      mom_Scale P L Nt j jm σ aD a T s → L₀ ≤ L → ∀ (l₀ : ℝ≥0) (τ : ℝ), (L:ℝ) ^ (2 * P + 9) ≤ l₀ → 0 ≤ τ →
      τ ≤ τ₀ → ∀ B : Finset (norm_Site 4 (L ^ Nt)), B.card ≤ m →
      (B : Set (norm_Site 4 (L ^ Nt))) ⊆ mom_grid (L ^ j) → ∀ Y : Set (norm_Site 4 (L ^ Nt)),
      (∀ x ∈ Y, ∃ b ∈ B, x ∈ mom_box b (-16 * (L ^ j : ℕ)) (17 * (L ^ j : ℕ))) →
      Integrable (fun ζ => Real.exp (τ * mom_nrm P l₀ L j Y (WithLp.ofLp ζ) ^ 2))
          (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ∧
        ∫ ζ, Real.exp (τ * mom_nrm P l₀ L j Y (WithLp.ofLp ζ) ^ 2)
          ∂(multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ≤ 2 ^ B.card := by
  obtain ⟨c₁, C, hc₁, hC0, hC⟩ := mom_lemma3_poly H h0 P m hN
  obtain ⟨L₁, hL₁⟩ := mom_large hc₁ τ₀ P
  refine ⟨L₁, fun L Nt j jm _ σ aD a T s K hL l₀ τ hl₀ hτ hτ₀ B hBm hB Y hY => ?_⟩
  obtain ⟨h1, h2, _⟩ := hL₁ L Nt j jm σ aD a T s K hL l₀ τ hl₀ hτ hτ₀
  obtain ⟨a1, a2, a3⟩ := hC L Nt j jm σ aD a T s K l₀ τ h1 hτ h2 B hBm hB Y hY
  exact ⟨a1, a2.trans a3⟩

/-- `(1 + x)^r ≤ C(r) e^(x²)`. -/
lemma mom_pow_exp {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    (1 + x) ^ r ≤ Real.exp (r ^ 2 / 4) * Real.exp (x ^ 2) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc (1 + x) ^ r ≤ Real.exp x ^ r := Real.rpow_le_rpow (by linarith) h1 hr
    _ = Real.exp (x * r) := (Real.exp_mul x r).symm
    _ ≤ Real.exp (r ^ 2 / 4 + x ^ 2) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg (r / 2 - x)])
    _ = _ := Real.exp_add _ _

/-- **Lemma 3, moments**: `E ‖ζ‖^r ≤ C_r`, for the norms with `l` and `l₊`. -/
theorem mom_lemma3_moments (H : cov_Cut N h f) (h0 : f 0 ≠ 0) (P : ℕ) (hN : 2 * P + 15 ≤ 2 * N) {r : ℝ}
    (hr : 0 ≤ r) :
    ∃ L₀ : ℕ, ∀ (L Nt j jm : ℕ) [NeZero L] (σ aD a T s : ℝ),
      mom_Scale P L Nt j jm σ aD a T s → L₀ ≤ L → ∀ l₀ : ℝ≥0, (L:ℝ) ^ (2 * P + 9) ≤ l₀ →
      ∀ b ∈ (mom_grid (L ^ j) : Set (norm_Site 4 (L ^ Nt))), ∀ Y : Set (norm_Site 4 (L ^ Nt)),
      Y ⊆ mom_box b (-16 * (L ^ j : ℕ)) (17 * (L ^ j : ℕ)) → ∀ i ∈ ({j, j + 1} : Set ℕ),
      Integrable (fun ζ => mom_nrm P l₀ L i Y (WithLp.ofLp ζ) ^ r)
          (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ∧
        ∫ ζ, mom_nrm P l₀ L i Y (WithLp.ofLp ζ) ^ r
          ∂(multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ≤ 2 * Real.exp (r ^ 2 / 4) := by
  classical
  obtain ⟨L₀, hL₀⟩ := mom_lemma3_large H h0 P hN 1
  refine ⟨L₀, fun L Nt j jm _ σ aD a T s K hL l₀ hl₀ b hb Y hY i hi => ?_⟩
  obtain ⟨h1, h2⟩ := hL₀ L Nt j jm σ aD a T s K hL l₀ 1 hl₀ zero_le_one le_rfl {b} (by simpa using hb)
    (fun _ => Y) (by simpa using hY) i hi
  simp only [Finset.sum_singleton, one_mul, Finset.card_singleton, pow_one] at h1 h2
  have h3 : ∀ ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ Nt)), mom_nrm P l₀ L i Y (WithLp.ofLp ζ) ^ r ≤
      Real.exp (r ^ 2 / 4) * Real.exp (mom_nrm P l₀ L i Y (WithLp.ofLp ζ) ^ 2) := fun ζ => by
    have h4 : 0 ≤ mom_nrm P l₀ L i Y (WithLp.ofLp ζ) := apply_nonneg _ _
    exact (Real.rpow_le_rpow h4 (by linarith) hr).trans (mom_pow_exp h4 hr)
  have hi : Integrable (fun ζ => mom_nrm P l₀ L i Y (WithLp.ofLp ζ) ^ r)
      (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) := by
    refine (h1.const_mul (Real.exp (r ^ 2 / 4))).mono' ((mom_cont _).rpow_const fun _ => Or.inr hr).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (apply_nonneg _ _) _)]
    exact h3 ζ
  refine ⟨hi, (integral_mono hi (h1.const_mul _) h3).trans ?_⟩
  rw [integral_const_mul, mul_comm]
  gcongr

/-! ### Proposition 5 -/

section prop5

/-- `𝒢^(q)(X, ·)` is the product over the blocks. -/
lemma mom_cG_prod {β : Type*} {d M : ℕ} [NeZero M] (κ : ℝ) (hh l R : ℝ≥0) (P : ℕ) (bl : β → Finset (norm_Site d M))
    (nb : β → Set (norm_Site d M)) (c : β → norm_Site d M → Fin d → ℝ) (q : ℝ) (X : Finset β)
    (φ : β → norm_Site d M → ℝ) :
    norm_cG κ hh l R P bl nb c q X φ = ∏ b ∈ X, norm_cG κ hh l R P bl nb c q {b} φ := by
  have e : ∀ Y : Finset β, norm_cG κ hh l R P bl nb c q Y φ = Real.exp (∑ b ∈ Y,
      (-κ * norm_avg (bl b) hh (φ b) * (1 / q) + 1 / 2 * norm_PhiA l R P (nb b) (c b) (φ b) ^ 2 * q)) := by
    intro Y
    rw [norm_cG, norm_H, norm_Gt, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [e, Finset.sum_singleton]
  exact Real.exp_sum _ _

/-- "`g` small": with `l = l₀ L^(-j)` and `𝔥 = k₀ g^(-1/4) L^(-j)` the hypothesis `κ₀ (l/𝔥)² ≤ 1` of
Proposition 5 holds for `g ≤ g_*`, `g_*` depending on `l₀`, `k₀`, `κ₀` only. -/
lemma mom_g_small {l₀ k₀ κ : ℝ} (hκ : 0 ≤ κ) : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g Lj : ℝ, 0 < g → g ≤ g₀ →
    0 < Lj → κ * (l₀ * Lj⁻¹ / (k₀ * g ^ (-1 / 4 : ℝ) * Lj⁻¹)) ^ 2 ≤ 1 := by
  set A := κ * (l₀ / k₀) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨((A + 1)⁻¹) ^ 2, by positivity, fun g Lj hg hg₀ hLj => ?_⟩
  rw [norm_scale_ratio hg hLj, ← mul_assoc, ← hA]
  have h1 : g ^ (1 / 2 : ℝ) ≤ (A + 1)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]; exact hg₀
  calc A * g ^ (1 / 2 : ℝ) ≤ A * (A + 1)⁻¹ := by gcongr
    _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith

variable {M : ℕ} [NeZero M] {β : Type*}

/-- The powers of the norms of the noise. -/
noncomputable def mom_pw (p p' : β → Seminorm ℝ (norm_Site 4 M → ℝ)) (r r' : ℝ) (X : Finset β)
    (ζ : norm_Site 4 M → ℝ) : ℝ := ∏ b ∈ X, (1 + p b ζ) ^ r * (1 + p' b ζ) ^ r'

omit [NeZero M] in
lemma mom_pw_le (p p' : β → Seminorm ℝ (norm_Site 4 M → ℝ)) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (X : Finset β) (ζ : norm_Site 4 M → ℝ) : mom_pw p p' r r' X ζ ≤
      Real.exp (r ^ 2 / 4 + r' ^ 2 / 4) ^ X.card * (Real.exp (∑ b ∈ X, p b ζ ^ 2) *
        Real.exp (∑ b ∈ X, p' b ζ ^ 2)) := by
  have h1 : ∀ b ∈ X, (1 + p b ζ) ^ r * (1 + p' b ζ) ^ r' ≤ Real.exp (r ^ 2 / 4 + r' ^ 2 / 4) *
      (Real.exp (p b ζ ^ 2) * Real.exp (p' b ζ ^ 2)) := fun b _ => by
    have a1 := mom_pow_exp (apply_nonneg (p b) ζ) hr
    have a2 := mom_pow_exp (apply_nonneg (p' b) ζ) hr'
    have a3 : 0 ≤ (1 + p' b ζ) ^ r' := Real.rpow_nonneg (by linarith [apply_nonneg (p' b) ζ]) _
    refine (mul_le_mul a1 a2 a3 (by positivity)).trans (le_of_eq ?_)
    rw [Real.exp_add]; ring
  refine (Finset.prod_le_prod₀ (fun b _ => ?_) h1).trans (le_of_eq ?_)
  · have := apply_nonneg (p b) ζ
    have := apply_nonneg (p' b) ζ
    positivity
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum]

omit [NeZero M] in
/-- From a pointwise bound `F s ζ ≤ A e^(τ ∑ ‖ζ‖²) ∏ (1 + ‖ζ‖)^r (1 + ‖ζ‖₊)^r'`, uniform in `s`, to the
expectation of the supremum. -/
lemma mom_sup_core (μ : Measure (EuclideanSpace ℝ (norm_Site 4 M)))
    (p p' : β → Seminorm ℝ (norm_Site 4 M → ℝ)) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (X : Finset β) {τ A : ℝ}
    (hA : 0 ≤ A) {ι : Type*} (F : ι → (norm_Site 4 M → ℝ) → ℝ)
    (hF : ∀ s ζ, F s ζ ≤ A * Real.exp (τ * ∑ b ∈ X, p b ζ ^ 2))
    (h1 : Integrable (fun ζ => Real.exp (2 * (τ + 1) * ∑ b ∈ X, p b (WithLp.ofLp ζ) ^ 2)) μ)
    (h1' : ∫ ζ, Real.exp (2 * (τ + 1) * ∑ b ∈ X, p b (WithLp.ofLp ζ) ^ 2) ∂μ ≤ 2 ^ X.card)
    (h2 : Integrable (fun ζ => Real.exp (2 * ∑ b ∈ X, p' b (WithLp.ofLp ζ) ^ 2)) μ)
    (h2' : ∫ ζ, Real.exp (2 * ∑ b ∈ X, p' b (WithLp.ofLp ζ) ^ 2) ∂μ ≤ 2 ^ X.card) :
    ∫⁻ ζ, ⨆ s, ENNReal.ofReal (F s (WithLp.ofLp ζ) * mom_pw p p' r r' X (WithLp.ofLp ζ)) ∂μ ≤
      ENNReal.ofReal ((2 * Real.exp (r ^ 2 / 4 + r' ^ 2 / 4)) ^ X.card * A) := by
  set D := Real.exp (r ^ 2 / 4 + r' ^ 2 / 4) ^ X.card with hD
  have hD0 : 0 ≤ D := by positivity
  set G : EuclideanSpace ℝ (norm_Site 4 M) → ℝ := fun ζ => A * D * (1 / 2 *
    (Real.exp (2 * (τ + 1) * ∑ b ∈ X, p b (WithLp.ofLp ζ) ^ 2) +
      Real.exp (2 * ∑ b ∈ X, p' b (WithLp.ofLp ζ) ^ 2))) with hG
  have hGi : Integrable G μ := ((h1.add h2).const_mul _).const_mul _
  have hG0 : ∀ ζ, 0 ≤ G ζ := fun ζ => by positivity
  have hle : ∀ ζ s, F s (WithLp.ofLp ζ) * mom_pw p p' r r' X (WithLp.ofLp ζ) ≤ G ζ := by
    intro ζ s
    have a0 : 0 ≤ mom_pw p p' r r' X (WithLp.ofLp ζ) := Finset.prod_nonneg fun b _ => by
      have := apply_nonneg (p b) (WithLp.ofLp ζ)
      have := apply_nonneg (p' b) (WithLp.ofLp ζ)
      positivity
    have a1 := mul_le_mul (hF s (WithLp.ofLp ζ)) (mom_pw_le p p' hr hr' X (WithLp.ofLp ζ)) a0 (by positivity)
    refine a1.trans ?_
    set S := ∑ b ∈ X, p b (WithLp.ofLp ζ) ^ 2
    set S' := ∑ b ∈ X, p' b (WithLp.ofLp ζ) ^ 2
    have a2 : Real.exp (τ * S) * (Real.exp S * Real.exp S') ≤
        1 / 2 * (Real.exp (2 * (τ + 1) * S) + Real.exp (2 * S')) := by
      have e1 : Real.exp (2 * (τ + 1) * S) = (Real.exp (τ * S) * Real.exp S) ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
      have e2 : Real.exp (2 * S') = Real.exp S' ^ 2 := by
        rw [← Real.exp_natCast_mul]; congr 1
      rw [e1, e2]
      nlinarith [sq_nonneg (Real.exp (τ * S) * Real.exp S - Real.exp S')]
    calc _ = A * D * (Real.exp (τ * S) * (Real.exp S * Real.exp S')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a2 (by positivity)
  calc _ ≤ ∫⁻ ζ, ENNReal.ofReal (G ζ) ∂μ :=
        lintegral_mono fun ζ => iSup_le fun s => ENNReal.ofReal_le_ofReal (hle ζ s)
    _ = ENNReal.ofReal (∫ ζ, G ζ ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hGi (Filter.Eventually.of_forall hG0)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hG, integral_const_mul, integral_const_mul, integral_add h1 h2, mul_pow, ← hD]
        calc _ ≤ A * D * (1 / 2 * (2 ^ X.card + 2 ^ X.card)) := by gcongr
          _ = _ := by ring

/-- The supremum over `s` is measurable in the noise. -/
lemma mom_sup_meas {ι : Type*} (F : ι → EuclideanSpace ℝ (norm_Site 4 M) → ℝ) (hF : ∀ s, Continuous (F s)) :
    Measurable fun ζ => ⨆ s, ENNReal.ofReal (F s ζ) :=
  (lowerSemicontinuous_iSup fun s =>
    (ENNReal.continuous_ofReal.comp (hF s)).lowerSemicontinuous).measurable

lemma mom_cont_shift {d : ℕ} (p : Seminorm ℝ (norm_Site d M → ℝ)) (φ : norm_Site d M → ℝ) (s : ℝ) :
    Continuous fun ζ : EuclideanSpace ℝ (norm_Site d M) => p (φ + s • WithLp.ofLp ζ) :=
  (p.convexOn.locallyLipschitz.continuous).comp
    (continuous_const.add ((PiLp.continuous_ofLp 2 _).const_smul s))

/-- The integrand of Proposition 5 is continuous in the noise, so `mom_sup_meas` applies. -/
lemma mom_prop5_cont (κ : ℝ) (hh l R : ℝ≥0) (P : ℕ) (bl : β → Finset (norm_Site 4 M))
    (nb : β → Set (norm_Site 4 M)) (c : β → norm_Site 4 M → Fin 4 → ℝ) (q : ℝ) (X : Finset β)
    (φ : norm_Site 4 M → ℝ) (p p' : β → Seminorm ℝ (norm_Site 4 M → ℝ)) (r r' : ℝ) (s : β → ℝ) :
    Continuous fun ζ : EuclideanSpace ℝ (norm_Site 4 M) =>
      norm_cG κ hh l R P bl nb c q X (fun b => φ + s b • WithLp.ofLp ζ) *
        mom_pw p p' r r' X (WithLp.ofLp ζ) := by
  have h1 : Continuous fun ζ : EuclideanSpace ℝ (norm_Site 4 M) =>
      norm_H κ hh bl X (fun b => φ + s b • WithLp.ofLp ζ) := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun b _ => ?_))
    unfold norm_avg
    refine Continuous.div_const (continuous_finsetSum _ fun x _ => ?_) _
    refine Continuous.pow (Continuous.div_const ?_ _) 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have h2 : Continuous fun ζ : EuclideanSpace ℝ (norm_Site 4 M) =>
      norm_Gt l R P nb c X (fun b => φ + s b • WithLp.ofLp ζ) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun b _ =>
      (mom_cont_shift _ φ (s b)).pow 2))
  have h3 : ∀ (p : Seminorm ℝ (norm_Site 4 M → ℝ)) (r : ℝ),
      Continuous fun ζ : EuclideanSpace ℝ (norm_Site 4 M) => (1 + p (WithLp.ofLp ζ)) ^ r := fun p r =>
    (continuous_const.add (mom_cont p)).rpow_const fun ζ => Or.inl
      (by linarith [apply_nonneg p (WithLp.ofLp ζ)] : (0:ℝ) < 1 + p (WithLp.ofLp ζ)).ne'
  unfold norm_cG mom_pw
  refine ((h1.rpow_const fun ζ => Or.inl (Real.exp_pos _).ne').mul
    (h2.rpow_const fun ζ => Or.inl (Real.exp_pos _).ne')).mul ?_
  exact continuous_finsetProd _ fun b _ => (h3 _ _).mul (h3 _ _)

/-- The pointwise step: Lemma 4 with `γ = q` and `t = 1/q`. -/
lemma mom_cG_shift {κ : ℝ} (hκ : 0 ≤ κ) {l : ℝ≥0} (hl : l ≠ 0) (hh R : ℝ≥0) (P : ℕ)
    (hg : κ * ((l:ℝ) / hh) ^ 2 ≤ 1) (bl : β → Finset (norm_Site 4 M)) (nb : β → Set (norm_Site 4 M))
    (hbn : ∀ b, ↑(bl b) ⊆ nb b) (c : β → norm_Site 4 M → Fin 4 → ℝ) (X : Finset β) {q : ℝ} (hq : 1 ≤ q)
    (φ ζ : norm_Site 4 M → ℝ) (s : β → ℝ) (hs : ∀ b, s b ∈ Set.Icc (0 : ℝ) 1) :
    norm_cG κ hh l R P bl nb c q X (fun b => φ + s b • ζ) ≤
      norm_cG κ hh l R P bl nb c (2 * q) X (fun _ => φ) *
        Real.exp ((q + 1) * ∑ b ∈ X, norm_PhiY l R P (nb b) ζ ^ 2) := by
  have hq0 : 0 < q := by linarith
  have h1 := norm_reg_H hκ hl R hh P bl nb hbn X φ ζ s hs (t := 1 / q) (by positivity)
  have h2 := norm_reg_Gt l R P nb c X φ ζ s hs hq0
  set S := ∑ b ∈ X, norm_PhiY l R P (nb b) ζ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ∑ b ∈ X, norm_PhiA l R P (nb b) (c b) ζ ^ 2 ≤ S := Finset.sum_le_sum fun b _ =>
    pow_le_pow_left₀ (apply_nonneg _ _) (norm_PhiA_le l R P (nb b) (c b) ζ) 2
  have h4 : 1 / q * κ * ((l:ℝ) / hh) ^ 2 * S ≤ S := by
    have h5 : 1 / q ≤ 1 := (div_le_one hq0).2 hq
    have h6 : 1 / q * (κ * ((l:ℝ) / hh) ^ 2) ≤ 1 := by
      have := mul_le_mul h5 hg (by positivity) zero_le_one
      rwa [one_mul] at this
    calc _ = 1 / q * (κ * ((l:ℝ) / hh) ^ 2) * S := by ring
      _ ≤ 1 * S := by gcongr
      _ = S := one_mul S
  have e1 : (1:ℝ) / (2 * q) = 1 / q / 2 := by field_simp
  have a1 : 0 ≤ norm_H κ hh bl X fun _ => φ := (Real.exp_pos _).le
  have a2 : 0 ≤ norm_Gt l R P nb c X fun _ => φ := (Real.exp_pos _).le
  have a3 : 0 ≤ norm_Gt l R P nb c X fun b => φ + s b • ζ := (Real.exp_pos _).le
  rw [norm_cG, norm_cG, e1]
  refine (mul_le_mul h1 h2 (Real.rpow_nonneg a3 _) (by positivity)).trans ?_
  have h7 : Real.exp (1 / q * κ * ((l:ℝ) / hh) ^ 2 * S) *
      Real.exp (q * ∑ b ∈ X, norm_PhiA l R P (nb b) (c b) ζ ^ 2) ≤ Real.exp ((q + 1) * S) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left h3 hq0.le
    linarith
  calc _ = norm_H κ hh bl X (fun _ => φ) ^ (1 / q / 2) * norm_Gt l R P nb c X (fun _ => φ) ^ (2 * q) *
        (Real.exp (1 / q * κ * ((l:ℝ) / hh) ^ 2 * S) *
          Real.exp (q * ∑ b ∈ X, norm_PhiA l R P (nb b) (c b) ζ ^ 2)) := by ring
    _ ≤ _ := by gcongr

end prop5

/-- **Proposition 5** of the T3 note (T3 for the regulators `𝒢`), with the supremum over `s` inside the
expectation. -/
theorem mom_prop5 (H : cov_Cut N h f) (h0 : f 0 ≠ 0) (P : ℕ) (hN : 2 * P + 15 ≤ 2 * N) {q r r' : ℝ}
    (hq : 1 ≤ q) (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    ∃ L₀ : ℕ, ∀ (L Nt j jm : ℕ) [NeZero L] (σ aD a T s₀ : ℝ),
      mom_Scale P L Nt j jm σ aD a T s₀ → L₀ ≤ L → ∀ (l₀ hh : ℝ≥0) (κ : ℝ), (L:ℝ) ^ (2 * P + 9) ≤ l₀ →
      0 ≤ κ → κ * ((mom_l l₀ L j : ℝ) / hh) ^ 2 ≤ 1 → ∀ X : Finset (norm_Site 4 (L ^ Nt)),
      (X : Set (norm_Site 4 (L ^ Nt))) ⊆ mom_grid (L ^ j) →
      ∀ nb : norm_Site 4 (L ^ Nt) → Set (norm_Site 4 (L ^ Nt)),
      (∀ b, ↑(mom_box b 0 (L ^ j : ℕ)) ⊆ nb b) →
      (∀ b, nb b ⊆ mom_box b (-16 * (L ^ j : ℕ)) (17 * (L ^ j : ℕ))) →
      ∀ (c : norm_Site 4 (L ^ Nt) → norm_Site 4 (L ^ Nt) → Fin 4 → ℝ) (φ : norm_Site 4 (L ^ Nt) → ℝ),
      ∫⁻ ζ, ⨆ s : norm_Site 4 (L ^ Nt) → Set.Icc (0:ℝ) 1, ENNReal.ofReal
          (norm_cG κ hh (mom_l l₀ L j) ((L ^ j : ℕ) : ℝ≥0) P (fun b => mom_box b 0 (L ^ j : ℕ)) nb c q X
              (fun b => φ + (s b : ℝ) • WithLp.ofLp ζ) *
            ∏ b ∈ X, (1 + mom_nrm P l₀ L j (nb b) (WithLp.ofLp ζ)) ^ r *
              (1 + mom_nrm P l₀ L (j + 1) (nb b) (WithLp.ofLp ζ)) ^ r')
          ∂(multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s₀)) ≤
        ENNReal.ofReal ((2 * Real.exp (r ^ 2 / 4 + r' ^ 2 / 4)) ^ X.card *
          norm_cG κ hh (mom_l l₀ L j) ((L ^ j : ℕ) : ℝ≥0) P (fun b => mom_box b 0 (L ^ j : ℕ)) nb c (2 * q) X
            (fun _ => φ)) := by
  obtain ⟨L₀, hL₀⟩ := mom_lemma3_large H h0 P hN (2 * (q + 1 + 1))
  refine ⟨L₀, fun L Nt j jm _ σ aD a T s₀ K hL l₀ hh κ hl₀ hκ hg X hX nb hbn hnb c φ => ?_⟩
  have hL1 : (81:ℝ) ≤ L := by exact_mod_cast K.hL
  have hl₀' : l₀ ≠ 0 := by
    rintro rfl
    have : (0:ℝ) < L ^ (2 * P + 9) := by positivity
    simp only [NNReal.coe_zero] at hl₀; linarith
  obtain ⟨h1, h1'⟩ := hL₀ L Nt j jm σ aD a T s₀ K hL l₀ (2 * (q + 1 + 1)) hl₀ (by linarith) le_rfl X hX nb
    (fun b _ => hnb b) j (Or.inl rfl)
  obtain ⟨h2, h2'⟩ := hL₀ L Nt j jm σ aD a T s₀ K hL l₀ 2 hl₀ (by norm_num) (by linarith) X hX nb
    (fun b _ => hnb b) (j + 1) (Or.inr rfl)
  exact mom_sup_core (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s₀))
    (fun b => mom_nrm P l₀ L j (nb b)) (fun b => mom_nrm P l₀ L (j + 1) (nb b)) hr hr' X (τ := q + 1)
    (mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) (Real.rpow_nonneg (Real.exp_pos _).le _))
    (fun (s : norm_Site 4 (L ^ Nt) → Set.Icc (0:ℝ) 1) ζ => norm_cG κ hh (mom_l l₀ L j) ((L ^ j : ℕ) : ℝ≥0) P
      (fun b => mom_box b 0 (L ^ j : ℕ)) nb c q X (fun b => φ + (s b : ℝ) • ζ))
    (fun s ζ => mom_cG_shift hκ (mom_l_ne hl₀' (by have := K.hL; omega) j) hh _ P hg _ nb hbn c X hq φ ζ
      (fun b => s b) fun b => (s b).2) h1 h1' h2 h2'

/-- **Proposition 5** for powers of the growing regulator `G`. -/
theorem mom_prop5_G (H : cov_Cut N h f) (h0 : f 0 ≠ 0) (P : ℕ) (hN : 2 * P + 15 ≤ 2 * N) {q r r' : ℝ}
    (hq : 1 ≤ q) (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    ∃ L₀ : ℕ, ∀ (L Nt j jm : ℕ) [NeZero L] (σ aD a T s₀ : ℝ),
      mom_Scale P L Nt j jm σ aD a T s₀ → L₀ ≤ L → ∀ l₀ : ℝ≥0, (L:ℝ) ^ (2 * P + 9) ≤ l₀ →
      ∀ X : Finset (norm_Site 4 (L ^ Nt)), (X : Set (norm_Site 4 (L ^ Nt))) ⊆ mom_grid (L ^ j) →
      ∀ nb : norm_Site 4 (L ^ Nt) → Set (norm_Site 4 (L ^ Nt)),
      (∀ b, nb b ⊆ mom_box b (-16 * (L ^ j : ℕ)) (17 * (L ^ j : ℕ))) → ∀ φ : norm_Site 4 (L ^ Nt) → ℝ,
      ∫⁻ ζ, ⨆ s : norm_Site 4 (L ^ Nt) → Set.Icc (0:ℝ) 1, ENNReal.ofReal
          (norm_G (mom_l l₀ L j) ((L ^ j : ℕ) : ℝ≥0) P nb X (fun b => φ + (s b : ℝ) • WithLp.ofLp ζ) ^ q *
            ∏ b ∈ X, (1 + mom_nrm P l₀ L j (nb b) (WithLp.ofLp ζ)) ^ r *
              (1 + mom_nrm P l₀ L (j + 1) (nb b) (WithLp.ofLp ζ)) ^ r')
          ∂(multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s₀)) ≤
        ENNReal.ofReal ((2 * Real.exp (r ^ 2 / 4 + r' ^ 2 / 4)) ^ X.card *
          norm_G (mom_l l₀ L j) ((L ^ j : ℕ) : ℝ≥0) P nb X (fun _ => φ) ^ (2 * q)) := by
  obtain ⟨L₀, hL₀⟩ := mom_lemma3_large H h0 P hN (2 * (2 * q + 1))
  refine ⟨L₀, fun L Nt j jm _ σ aD a T s₀ K hL l₀ hl₀ X hX nb hnb φ => ?_⟩
  obtain ⟨h1, h1'⟩ := hL₀ L Nt j jm σ aD a T s₀ K hL l₀ (2 * (2 * q + 1)) hl₀ (by linarith) le_rfl X hX nb
    (fun b _ => hnb b) j (Or.inl rfl)
  obtain ⟨h2, h2'⟩ := hL₀ L Nt j jm σ aD a T s₀ K hL l₀ 2 hl₀ (by norm_num) (by linarith) X hX nb
    (fun b _ => hnb b) (j + 1) (Or.inr rfl)
  exact mom_sup_core (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s₀))
    (fun b => mom_nrm P l₀ L j (nb b)) (fun b => mom_nrm P l₀ L (j + 1) (nb b)) hr hr' X (τ := 2 * q)
    (Real.rpow_nonneg (Real.exp_pos _).le _)
    (fun (s : norm_Site 4 (L ^ Nt) → Set.Icc (0:ℝ) 1) ζ =>
      norm_G (mom_l l₀ L j) ((L ^ j : ℕ) : ℝ≥0) P nb X (fun b => φ + (s b : ℝ) • ζ) ^ q)
    (fun s ζ => norm_reg_G _ _ P nb X φ ζ (fun b => s b) (fun b => (s b).2) (by linarith)) h1 h1' h2 h2'

end Rg
