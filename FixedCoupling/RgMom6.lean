import FixedCoupling.RgMom5

/-!
`notes/t3_covariance.md`, **Lemma 3** (exponential moments), on the torus `(ℤ/L^N)⁴`.

`ζ` is centred Gaussian with the covariance `mom_cov` `= s Γ_(j+1)`, `0 ≤ s ≤ 1/d_j` (`s = 1`: `ζ` of the text,
`s = 1/d_j`: the normalised noise), `R = L^j`, `l = l₀ L^(-j)`, `X` a set of blocks of scale `j`, `nb b` any set
of sites in the blocks at distance at most 16 from `b` (so `b^□` and `b^(□,1)`).
* `mom_lemma3`: `E exp(τ ∑_(b ∈ X) ‖ζ‖²_(l,Φ(nb b))) ≤ exp(C τ l₀⁻² σ^(-2P-10) |X|) ≤ 2^|X|`.
* `mom_lemma3_plus`: the same with `l₊`, `Φ₊`.
* `mom_lemma3_poly`: the same for one set `Y` in the neighbourhood of at most `m` blocks (`m = 16`: small polymers,
  `Y^□`), with constants that depend on `m`.
The case `l₀ ≥ L^(2P+9)` and the moments `E ‖ζ‖^r` are in `RgMom7`.

Differences from the text. The condition is `τ σ^(-2P-10) L⁴ ≤ c₁ l₀²`; it follows from
`τ L^(2P+14) ≤ c₁ l₀²` (`mom_cond`), and for `σ = 1` it is the condition of the text. The range of the noise and the
torus are as in `RgCov8`, `RgCov11`: the hypotheses are listed in `mom_Scale`. `N₀` of the text is `N` with
`2P + 15 ≤ 2N` (the text: `N₀ ≥ P + 12`). Constants depend on `P`, `N` and the cutoff function.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Rg

variable {N : ℕ} {h f : ℝ → ℝ}

lemma mom_cont {d M : ℕ} [NeZero M] (p : Seminorm ℝ (norm_Site d M → ℝ)) :
    Continuous fun ζ : EuclideanSpace ℝ (norm_Site d M) => p (WithLp.ofLp ζ) :=
  (p.convexOn.locallyLipschitz.continuous).comp (PiLp.continuous_ofLp 2 _)

/-- The hypotheses of the text on the scales give the condition used here. -/
lemma mom_cond {P L Nt j jm : ℕ} {σ aD a T s : ℝ} (K : mom_Scale P L Nt j jm σ aD a T s) {τ B : ℝ}
    (hτ : 0 ≤ τ) (h : τ * (L:ℝ) ^ (2 * P + 14) ≤ B) : τ * (σ ^ (2 * P + 10))⁻¹ * L ^ 4 ≤ B := by
  refine le_trans ?_ h
  have hL : (81:ℝ) ≤ L := by exact_mod_cast K.hL
  have h1 : (σ ^ (2 * P + 10))⁻¹ ≤ (L:ℝ) ^ (2 * P + 10) := by
    rw [← inv_pow]
    have : σ⁻¹ ≤ L := by
      rw [inv_le_comm₀ K.σ0 (by linarith)]; exact K.hσ.le
    exact pow_le_pow_left₀ (inv_nonneg.2 K.σ0.le) this _
  calc _ ≤ τ * (L:ℝ) ^ (2 * P + 10) * L ^ 4 := by gcongr
    _ = _ := by rw [mul_assoc, ← pow_add]

/-- The unit of the field at scale `j`. -/
noncomputable def mom_l (l₀ : ℝ≥0) (L j : ℕ) : ℝ≥0 := l₀ / (L:ℝ≥0) ^ j

lemma mom_l_ne {l₀ : ℝ≥0} {L : ℕ} (h : l₀ ≠ 0) (hL : L ≠ 0) (j : ℕ) : mom_l l₀ L j ≠ 0 :=
  div_ne_zero h (pow_ne_zero _ (by exact_mod_cast hL))

/-- The sums of Lemma 2, with their factors. -/
noncomputable def mom_K {M : ℕ} [NeZero M] (P R : ℕ) (l : ℝ) (ζ : norm_Site 4 M → ℝ) (b : norm_Site 4 M) : ℝ :=
  (l ^ 2)⁻¹ * ((R : ℝ) ^ 4)⁻¹ * mom_S R (P + 4) (mom_star P R b) ζ

lemma mom_K_nonneg {M : ℕ} [NeZero M] (P R : ℕ) (l : ℝ) (ζ : norm_Site 4 M → ℝ) (b : norm_Site 4 M) :
    0 ≤ mom_K P R l ζ b := mul_nonneg (by positivity) (mom_S_nonneg _ _ _ _)

lemma mom_exp_two {x : ℝ} (hx : x ≤ 1/2) (n : ℕ) : Real.exp (x * n) ≤ 2 ^ n := by
  rw [mul_comm, Real.exp_natCast_mul]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ n
  have h1 : Real.exp x ≤ Real.exp (1/2) := Real.exp_le_exp.2 hx
  have h2 : Real.exp (1/2) * Real.exp (1/2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos (1/2 : ℝ)]

/-- Everything that is bounded by a multiple of the sums of Lemma 2 has the exponential moments of Lemma 3. -/
theorem mom_exp_dom (H : cov_Cut N h f) (h0 : f 0 ≠ 0) (P : ℕ) (hN : 2 * P + 15 ≤ 2 * N) {C₂ : ℝ}
    (hC₂ : 0 ≤ C₂) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 ≤ C ∧ ∀ (L Nt j jm : ℕ) [NeZero L] (σ aD a T s : ℝ),
      mom_Scale P L Nt j jm σ aD a T s → ∀ (l₀ : ℝ≥0) (τ : ℝ), l₀ ≠ 0 → 0 ≤ τ →
      τ * (σ ^ (2 * P + 10))⁻¹ * L ^ 4 ≤ c₁ * l₀ ^ 2 → ∀ X : Finset (norm_Site 4 (L ^ Nt)),
      (X : Set (norm_Site 4 (L ^ Nt))) ⊆ mom_grid (L ^ j) →
      ∀ q : EuclideanSpace ℝ (norm_Site 4 (L ^ Nt)) → ℝ, Continuous q →
      (∀ ζ, q ζ ≤ C₂ * ∑ b ∈ X, mom_K P (L ^ j) (mom_l l₀ L j) (WithLp.ofLp ζ) b) →
      Integrable (fun ζ => Real.exp (τ * q ζ)) (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ∧
        ∫ ζ, Real.exp (τ * q ζ) ∂(multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ≤
          Real.exp (C * (τ * ((l₀:ℝ) ^ 2)⁻¹ * (σ ^ (2 * P + 10))⁻¹) * X.card) ∧
        Real.exp (C * (τ * ((l₀:ℝ) ^ 2)⁻¹ * (σ ^ (2 * P + 10))⁻¹) * X.card) ≤ 2 ^ X.card := by
  obtain ⟨c₁, C, hc₁, hC0, hC⟩ := mom_core H h0 P hN
  set c := c₁ / (C₂ + 1) with hc
  set D := C * C₂ with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨min c (1 / (2 * (D + 1))), D, lt_min (by positivity) (by positivity), hD0,
    fun L Nt j jm _ σ aD a T s K l₀ τ hl₀ hτ hsm X hX q hq hqle => ?_⟩
  have hL : (81:ℝ) ≤ L := by exact_mod_cast K.hL
  have hσ0 := K.σ0
  have hl₀' : (0:ℝ) < l₀ := by positivity
  have e0 : ((mom_l l₀ L j : ℝ≥0) : ℝ) = l₀ / (L:ℝ) ^ j := by simp [mom_l]
  have h1 := hC L Nt j jm σ aD a T s K l₀ (τ * C₂) hl₀' (by positivity) (by
    have h2 : τ * (σ ^ (2 * P + 10))⁻¹ * L ^ 4 ≤ c * l₀ ^ 2 :=
      hsm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have h3 : 0 ≤ τ * (σ ^ (2 * P + 10))⁻¹ * (L:ℝ) ^ 4 := by positivity
    calc _ = C₂ * (τ * (σ ^ (2 * P + 10))⁻¹ * L ^ 4) := by ring
      _ ≤ (C₂ + 1) * (c * l₀ ^ 2) := by gcongr; linarith
      _ = _ := by rw [hc]; field_simp) X hX
  have h4 : ∀ ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ Nt)), Real.exp (τ * q ζ) ≤
      Real.exp (τ * C₂ * ∑ b ∈ X, ((l₀ / (L:ℝ) ^ j) ^ 2)⁻¹ * (((L ^ j : ℕ) : ℝ) ^ 4)⁻¹ *
            mom_S (L ^ j) (P + 4) (mom_star P (L ^ j) b) (WithLp.ofLp ζ)) := fun ζ => by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hqle ζ) hτ
    rw [mul_assoc]
    simpa only [mom_K, e0] using this
  have hi : Integrable (fun ζ => Real.exp (τ * q ζ))
      (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) := by
    refine h1.1.mono' (by fun_prop) (Filter.Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]; exact h4 ζ
  refine ⟨hi, (integral_mono hi h1.1 h4).trans (h1.2.trans (le_of_eq ?_)), ?_⟩
  · congr 1; rw [hD]; ring
  · refine mom_exp_two ?_ _
    set u : ℝ := τ * ((l₀:ℝ) ^ 2)⁻¹ * (σ ^ (2 * P + 10))⁻¹ with hu
    have hu0 : 0 ≤ u := by positivity
    have h5 : u * (l₀:ℝ) ^ 2 * L ^ 4 = τ * (σ ^ (2 * P + 10))⁻¹ * L ^ 4 := by rw [hu]; field_simp
    have h6 : u * (l₀:ℝ) ^ 2 * L ^ 4 ≤ 1 / (2 * (D + 1)) * l₀ ^ 2 :=
      h5.le.trans (hsm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
    have h7 : u ≤ 1 / (2 * (D + 1)) := by
      have h8 : (1:ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith)
      have h9 : u * (l₀:ℝ) ^ 2 ≤ u * (l₀:ℝ) ^ 2 * L ^ 4 := le_mul_of_one_le_right (by positivity) h8
      exact le_of_mul_le_mul_right (h9.trans h6) (by positivity)
    calc D * u ≤ D * (1 / (2 * (D + 1))) := by gcongr
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- Lemma 2 for one block. -/
lemma mom_block_le (P : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (R : ℕ) (l : ℝ≥0), 0 < R → l ≠ 0 →
    36 * R + 2 * P ≤ M → ∀ (b : norm_Site 4 M) (Y : Set (norm_Site 4 M)),
    Y ⊆ mom_box b (-16 * R) (17 * R) → ∀ ζ : norm_Site 4 M → ℝ,
    norm_PhiY l R P Y ζ ^ 2 ≤ C * mom_K P R l ζ b := by
  classical
  obtain ⟨C, hC0, hC⟩ := mom_lemma2 P 1
  refine ⟨C, hC0, fun M _ R l hR hl hM b Y hY ζ => ?_⟩
  have := hC M R l hR hl hM {b} (by simp) Y (fun x hx => ⟨b, by simp, hY hx⟩) ζ
  simpa [mom_K] using this

/-- `‖f‖_(l₊,Φ₊(Y)) ≤ L^(1+P) ‖f‖_(l,Φ(Y))`. -/
lemma mom_plus {d M : ℕ} [NeZero M] {l₀ : ℝ≥0} {L : ℕ} (hl₀ : l₀ ≠ 0) (hL : 1 ≤ L) (j P : ℕ)
    (Y : Set (norm_Site d M)) (ζ : norm_Site d M → ℝ) :
    norm_PhiY (mom_l l₀ L (j + 1)) ((L ^ (j + 1) : ℕ) : ℝ≥0) P Y ζ ≤
      (L:ℝ) ^ (1 + P) * norm_PhiY (mom_l l₀ L j) ((L ^ j : ℕ) : ℝ≥0) P Y ζ := by
  have hL0 : L ≠ 0 := by omega
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hl' : (0:ℝ) < l₀ := by positivity
  have key : (norm_Phi (mom_l l₀ L (j + 1)) ((L ^ (j + 1) : ℕ) : ℝ≥0) P : Seminorm ℝ (norm_Site d M → ℝ)) ≤
      ((L:ℝ≥0) ^ (1 + P)) • norm_Phi (mom_l l₀ L j) ((L ^ j : ℕ) : ℝ≥0) P := by
    intro g
    rw [_root_.smul_apply, NNReal.smul_def, smul_eq_mul]
    refine (norm_Phi_le_iff (mom_l_ne hl₀ hL0 _) g (by positivity)).2 fun q hq w x => ?_
    have h1 := (norm_Phi_le_iff (R := ((L ^ j : ℕ) : ℝ≥0)) (mom_l_ne hl₀ hL0 j) g (apply_nonneg _ _)).1 le_rfl q hq w x
    have h2 : (L:ℝ) ^ q ≤ L ^ P := pow_le_pow_right₀ hL' hq
    simp only [mom_l, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, Nat.cast_pow] at h1 ⊢
    set A := norm_Phi (l₀ / (L:ℝ≥0) ^ j) ((L:ℝ≥0) ^ j) P g with hA
    have hA0 : 0 ≤ A := apply_nonneg _ _
    have h3 : 0 ≤ |norm_diffs w g x| := abs_nonneg _
    calc ((L:ℝ) ^ (j + 1)) ^ q * |norm_diffs w g x| = L ^ q * (((L:ℝ) ^ j) ^ q * |norm_diffs w g x|) := by
          rw [pow_succ, mul_pow]; ring
      _ ≤ L ^ P * (A * (l₀ / (L:ℝ) ^ j)) := by gcongr
      _ = _ := by rw [pow_succ, pow_add]; field_simp
  have := norm_inf_mono key (norm_van Y) ζ
  rw [_root_.smul_apply, NNReal.smul_def, smul_eq_mul] at this
  simpa [norm_PhiY] using this

/-- The norm that occurs in Lemma 3. -/
noncomputable abbrev mom_nrm (P : ℕ) (l₀ : ℝ≥0) (L j : ℕ) {M : ℕ} [NeZero M] (Y : Set (norm_Site 4 M)) :
    Seminorm ℝ (norm_Site 4 M → ℝ) := norm_PhiY (mom_l l₀ L j) ((L ^ j : ℕ) : ℝ≥0) P Y

/-- **Lemma 3** of the T3 note. -/
theorem mom_lemma3 (H : cov_Cut N h f) (h0 : f 0 ≠ 0) (P : ℕ) (hN : 2 * P + 15 ≤ 2 * N) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 ≤ C ∧ ∀ (L Nt j jm : ℕ) [NeZero L] (σ aD a T s : ℝ),
      mom_Scale P L Nt j jm σ aD a T s → ∀ (l₀ : ℝ≥0) (τ : ℝ), l₀ ≠ 0 → 0 ≤ τ →
      τ * (σ ^ (2 * P + 10))⁻¹ * L ^ 4 ≤ c₁ * l₀ ^ 2 → ∀ X : Finset (norm_Site 4 (L ^ Nt)),
      (X : Set (norm_Site 4 (L ^ Nt))) ⊆ mom_grid (L ^ j) →
      ∀ nb : norm_Site 4 (L ^ Nt) → Set (norm_Site 4 (L ^ Nt)),
      (∀ b ∈ X, nb b ⊆ mom_box b (-16 * (L ^ j : ℕ)) (17 * (L ^ j : ℕ))) →
      Integrable (fun ζ => Real.exp (τ * ∑ b ∈ X, mom_nrm P l₀ L j (nb b) (WithLp.ofLp ζ) ^ 2))
          (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ∧
        ∫ ζ, Real.exp (τ * ∑ b ∈ X, mom_nrm P l₀ L j (nb b) (WithLp.ofLp ζ) ^ 2)
          ∂(multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ≤
          Real.exp (C * (τ * ((l₀:ℝ) ^ 2)⁻¹ * (σ ^ (2 * P + 10))⁻¹) * X.card) ∧
        Real.exp (C * (τ * ((l₀:ℝ) ^ 2)⁻¹ * (σ ^ (2 * P + 10))⁻¹) * X.card) ≤ 2 ^ X.card := by
  obtain ⟨C₂, hC₂, hb⟩ := mom_block_le P
  obtain ⟨c₁, C, hc₁, hC0, hC⟩ := mom_exp_dom H h0 P hN hC₂
  refine ⟨c₁, C, hc₁, hC0, fun L Nt j jm _ σ aD a T s K l₀ τ hl₀ hτ hsm X hX nb hnb => ?_⟩
  have hL := K.hL
  refine hC L Nt j jm σ aD a T s K l₀ τ hl₀ hτ hsm X hX _
    (continuous_finsetSum _ fun b _ => (mom_cont _).pow 2) fun ζ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b hbX => hb _ _ _ (by positivity) (mom_l_ne hl₀ (by omega) j) K.big b (nb b)
    (hnb b hbX) _

/-- **Lemma 3** with `l₊` and `Φ₊`: the condition has the additional factor `L^(2P+2)`. -/
theorem mom_lemma3_plus (H : cov_Cut N h f) (h0 : f 0 ≠ 0) (P : ℕ) (hN : 2 * P + 15 ≤ 2 * N) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 ≤ C ∧ ∀ (L Nt j jm : ℕ) [NeZero L] (σ aD a T s : ℝ),
      mom_Scale P L Nt j jm σ aD a T s → ∀ (l₀ : ℝ≥0) (τ : ℝ), l₀ ≠ 0 → 0 ≤ τ →
      τ * L ^ (2 * P + 2) * (σ ^ (2 * P + 10))⁻¹ * L ^ 4 ≤ c₁ * l₀ ^ 2 →
      ∀ X : Finset (norm_Site 4 (L ^ Nt)), (X : Set (norm_Site 4 (L ^ Nt))) ⊆ mom_grid (L ^ j) →
      ∀ nb : norm_Site 4 (L ^ Nt) → Set (norm_Site 4 (L ^ Nt)),
      (∀ b ∈ X, nb b ⊆ mom_box b (-16 * (L ^ j : ℕ)) (17 * (L ^ j : ℕ))) →
      Integrable (fun ζ => Real.exp (τ * ∑ b ∈ X, mom_nrm P l₀ L (j + 1) (nb b) (WithLp.ofLp ζ) ^ 2))
          (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ∧
        ∫ ζ, Real.exp (τ * ∑ b ∈ X, mom_nrm P l₀ L (j + 1) (nb b) (WithLp.ofLp ζ) ^ 2)
          ∂(multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ≤
          Real.exp (C * (τ * L ^ (2 * P + 2) * ((l₀:ℝ) ^ 2)⁻¹ * (σ ^ (2 * P + 10))⁻¹) * X.card) ∧
        Real.exp (C * (τ * L ^ (2 * P + 2) * ((l₀:ℝ) ^ 2)⁻¹ * (σ ^ (2 * P + 10))⁻¹) * X.card) ≤ 2 ^ X.card := by
  obtain ⟨c₁, C, hc₁, hC0, hC⟩ := mom_lemma3 H h0 P hN
  refine ⟨c₁, C, hc₁, hC0, fun L Nt j jm _ σ aD a T s K l₀ τ hl₀ hτ hsm X hX nb hnb => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hC L Nt j jm σ aD a T s K l₀ (τ * L ^ (2 * P + 2)) hl₀ (by positivity) hsm X hX nb hnb
  have hle : ∀ ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ Nt)),
      Real.exp (τ * ∑ b ∈ X, mom_nrm P l₀ L (j + 1) (nb b) (WithLp.ofLp ζ) ^ 2) ≤
      Real.exp (τ * L ^ (2 * P + 2) * ∑ b ∈ X, mom_nrm P l₀ L j (nb b) (WithLp.ofLp ζ) ^ 2) := fun ζ => by
    refine Real.exp_le_exp.2 ?_
    rw [mul_assoc, Finset.mul_sum _ _ ((L:ℝ) ^ (2 * P + 2))]
    gcongr with b _
    have := pow_le_pow_left₀ (apply_nonneg _ _)
      (mom_plus hl₀ (by have := K.hL; omega : 1 ≤ L) j P (nb b) (WithLp.ofLp ζ)) 2
    refine this.trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul]; congr 2; ring
  have hc : Continuous fun ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ Nt)) =>
      Real.exp (τ * ∑ b ∈ X, mom_nrm P l₀ L (j + 1) (nb b) (WithLp.ofLp ζ) ^ 2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun b _ => (mom_cont _).pow 2))
  have hi : Integrable (fun ζ => Real.exp (τ * ∑ b ∈ X, mom_nrm P l₀ L (j + 1) (nb b) (WithLp.ofLp ζ) ^ 2))
      (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) := by
    refine h1.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]; exact hle ζ
  exact ⟨hi, (integral_mono hi h1 hle).trans h2, h3⟩

lemma mom_biUnion {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (t : α → Finset β) (g : β → ℝ)
    (hg : ∀ x, 0 ≤ g x) : ∑ x ∈ s.biUnion t, g x ≤ ∑ a ∈ s, ∑ x ∈ t a, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
    have h2 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, g x := Finset.sum_nonneg fun x _ => hg x
    linarith

/-- **Lemma 3** for the neighbourhood of a small polymer: `B` are its blocks, at most `m`. -/
theorem mom_lemma3_poly (H : cov_Cut N h f) (h0 : f 0 ≠ 0) (P m : ℕ) (hN : 2 * P + 15 ≤ 2 * N) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 ≤ C ∧ ∀ (L Nt j jm : ℕ) [NeZero L] (σ aD a T s : ℝ),
      mom_Scale P L Nt j jm σ aD a T s → ∀ (l₀ : ℝ≥0) (τ : ℝ), l₀ ≠ 0 → 0 ≤ τ →
      τ * (σ ^ (2 * P + 10))⁻¹ * L ^ 4 ≤ c₁ * l₀ ^ 2 → ∀ B : Finset (norm_Site 4 (L ^ Nt)), B.card ≤ m →
      (B : Set (norm_Site 4 (L ^ Nt))) ⊆ mom_grid (L ^ j) → ∀ Y : Set (norm_Site 4 (L ^ Nt)),
      (∀ x ∈ Y, ∃ b ∈ B, x ∈ mom_box b (-16 * (L ^ j : ℕ)) (17 * (L ^ j : ℕ))) →
      Integrable (fun ζ => Real.exp (τ * mom_nrm P l₀ L j Y (WithLp.ofLp ζ) ^ 2))
          (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ∧
        ∫ ζ, Real.exp (τ * mom_nrm P l₀ L j Y (WithLp.ofLp ζ) ^ 2)
          ∂(multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ≤
          Real.exp (C * (τ * ((l₀:ℝ) ^ 2)⁻¹ * (σ ^ (2 * P + 10))⁻¹) * B.card) ∧
        Real.exp (C * (τ * ((l₀:ℝ) ^ 2)⁻¹ * (σ ^ (2 * P + 10))⁻¹) * B.card) ≤ 2 ^ B.card := by
  classical
  obtain ⟨C₂, hC₂, hb⟩ := mom_lemma2 P m
  obtain ⟨c₁, C, hc₁, hC0, hC⟩ := mom_exp_dom H h0 P hN hC₂
  refine ⟨c₁, C, hc₁, hC0, fun L Nt j jm _ σ aD a T s K l₀ τ hl₀ hτ hsm B hBm hB Y hY => ?_⟩
  have hL := K.hL
  refine hC L Nt j jm σ aD a T s K l₀ τ hl₀ hτ hsm B hB _ ((mom_cont _).pow 2) fun ζ => ?_
  refine (hb _ _ _ (by positivity) (mom_l_ne hl₀ (by omega) j) K.big B hBm Y hY _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC₂
  simp only [mom_K, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- the sum over the union is at most the sum of the sums
  simp only [mom_S]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mom_biUnion _ _ _ fun x => sq_nonneg _

end Rg
