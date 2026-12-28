import FixedCoupling.RgMom13

/-!
`notes/t3_covariance.md`, Section 4, **Lemma 7** ((Dmom)) and **Lemma 7a** (later steps), on the torus `(ℤ/n)⁴`.

* `mom_lemma7a`: `ζ` is the part of the field from the noise with `r(u) < t ≤ R(u)` (covariance `mom_Zt`), `r ≥ 1` with
  Lipschitz constant at most 1, `R` any function. The blocks `b_i` are disjoint with sides `S_i`,
  `S_i ≤ K r(x)`, `r(x) ≤ K' S_i` for `x ∈ b_i*`. `D_i` is the seminorm of `ζ` on a set `Y_i` in the cube with 33 times the side,
  modulo affine functions, in units `ρ_i`: `D_i = ‖ζ‖_(l₀/ρ_i, Φ~(Y_i))`, for any `0 < ρ_i ≤ K' S_i`; so `ρ_i = S_i` and
  `ρ_i = r(x)`, `x ∈ b_i*`, are both included. Then `E exp(τ ∑ D_i²) ≤ exp(C_L τ l₀⁻² |X|)` for `τ C_L ≤ l₀²`,
  `C_L = C (K K')^(2P+14)`, `C` depending on `P`, `N` and the cutoff function only.
* `mom_lemma7a_large`: for `K K' ≤ L`, `l₀ ≥ L^(2P+9)`, `L ≥ C τ` the expectation is at most `e^|X|`.
* `mom_lemma7`: Lemma 7, the case `r = R₀`, blocks of side `2R₀` from the grid.
* `mom_three`, `mom_three_noise`: the consequence ((three) of the draft), for a fixed `q` and `L ≥ C (q + 1)`:
  `E ∏_i (1 + 1{D_i > T} 2 e^(q D_i²)) ≤ (1 + 2 e^(1 - T²))^|X|` (`T` is `T_D/2` of the text).

Differences from the text.
* Torus only (the text: `ℤ⁴` or the torus), of side at least `(40 + 4P) S_i`; `0 < a ≤ 1` (constants independent of `a`).
* `C_L ≤ C L^(2P+14)`; the text has the weaker exponent `2p + 18`. Its small Lipschitz constant may be 1 here.
* `r ≥ 1`, so in Lemma 7 `R₀ ≥ 1`. `2R₀` is an integer that divides `n`.
* `N ≥ P + 9`; the text has `N₀ ≥ 2p + 13`. The field is given by its law, as in `RgCov5`.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Rg

/-- Change of the units of the norm. -/
lemma mom_units {M : ℕ} [NeZero M] {l₀ ρ S θ : ℝ≥0} (hl : l₀ ≠ 0) (hρ : ρ ≠ 0) (hS : S ≠ 0) (hθ : 1 ≤ θ)
    (h : ρ ≤ θ * S) (P : ℕ) (Y : Set (norm_Site 4 M)) (c : norm_Site 4 M → Fin 4 → ℝ) :
    norm_PhiA (l₀ / ρ) ρ P Y c ≤ θ ^ (P + 1) • norm_PhiA (l₀ / S) S P Y c := by
  refine norm_inf_mono (fun f => ?_) _
  rw [_root_.smul_apply, NNReal.smul_def, smul_eq_mul]
  refine (norm_Phi_le_iff (div_ne_zero hl hρ) f (by positivity)).2 fun q hq w x => ?_
  have h1 := (norm_Phi_le_iff (R := S) (P := P) (div_ne_zero hl hS) f (apply_nonneg _ _)).1 le_rfl q hq w x
  set A := norm_Phi (l₀ / S) S P f with hA
  have hA0 : 0 ≤ A := apply_nonneg _ _
  have hρ0 : (0:ℝ) < ρ := by positivity
  have hS0 : (0:ℝ) < S := by positivity
  have hl0 : (0:ℝ) < l₀ := by positivity
  have hθ1 : (1:ℝ) ≤ θ := by exact_mod_cast hθ
  have h' : (ρ:ℝ) ≤ θ * S := by exact_mod_cast h
  push_cast at h1 ⊢
  calc (ρ:ℝ) ^ q * |norm_diffs w f x| ≤ (θ * S) ^ q * |norm_diffs w f x| := by gcongr
    _ = θ ^ q * ((S:ℝ) ^ q * |norm_diffs w f x|) := by rw [mul_pow]; ring
    _ ≤ θ ^ P * (A * (l₀ / S)) := by gcongr
    _ ≤ θ ^ P * (A * (θ * (l₀ / ρ))) := by
        gcongr
        rw [div_le_iff₀ hS0]
        calc (l₀:ℝ) = l₀ / ρ * ρ := by field_simp
          _ ≤ l₀ / ρ * (θ * S) := by gcongr
          _ = _ := by ring
    _ = _ := by rw [pow_succ]; ring

variable {N : ℕ} {h f : ℝ → ℝ}

/-- **Lemma 7a** of the T3 note. -/
theorem mom_lemma7a (H : cov_Cut N h f) (h0 : f 0 ≠ 0) {P : ℕ} (hP : 2 ≤ P) (hN : P + 9 ≤ N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (aD a : ℝ), |aD| ≤ 1/2 → 0 < a → a ≤ 1 →
      ∀ r R : norm_Site 4 n → ℝ, (∀ u, 1 ≤ r u) → (∀ x u, |r u - r x| ≤ cov_len (x - u)) →
      ∀ K K' : ℝ, 1 ≤ K → 1 ≤ K' →
      ∀ (ι : Type*) [Fintype ι] (b : ι → norm_Site 4 n) (S : ι → ℕ) (ρ : ι → ℝ≥0),
      (∀ i, 0 < S i) → (∀ i, (40 + 4 * P) * S i ≤ n) →
      (∀ i j, i ≠ j → Disjoint (mom_box (b i) 0 (S i)) (mom_box (b j) 0 (S j))) →
      (∀ i, ∀ x ∈ mom_star P (S i) (b i), (S i : ℝ) ≤ K * r x ∧ r x ≤ K' * S i) →
      (∀ i, ρ i ≠ 0 ∧ (ρ i : ℝ) ≤ K' * S i) →
      ∀ Y : ι → Set (norm_Site 4 n), (∀ i, Y i ⊆ mom_box (b i) (-16 * S i) (17 * S i)) →
      ∀ (l₀ : ℝ≥0) (τ : ℝ), l₀ ≠ 0 → 0 ≤ τ → τ * (C * (K * K') ^ (2 * P + 14)) ≤ l₀ ^ 2 →
      Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 n) => Real.exp (τ * ∑ i,
          norm_PhiA (l₀ / ρ i) (ρ i) P (Y i) (mom_ch (b i)) (WithLp.ofLp ζ) ^ 2))
          (multivariateGaussian 0 (mom_Zt h f n aD a r R)) ∧
        ∫ ζ : EuclideanSpace ℝ (norm_Site 4 n), Real.exp (τ * ∑ i,
          norm_PhiA (l₀ / ρ i) (ρ i) P (Y i) (mom_ch (b i)) (WithLp.ofLp ζ) ^ 2)
          ∂(multivariateGaussian 0 (mom_Zt h f n aD a r R)) ≤
        Real.exp (C * (K * K') ^ (2 * P + 14) * τ * ((l₀:ℝ) ^ 2)⁻¹ * Fintype.card ι) := by
  classical
  obtain ⟨C₁, hC₁, h1⟩ := mom_affine hP
  obtain ⟨C₂, hC₂, h2⟩ := mom_noise_form P
  obtain ⟨CE, hCE, h3⟩ := mom_noise_entry H h0 (Q := P + 4) (by omega)
  refine ⟨1 + 4 * (C₁ * C₂ * CE), by linarith [show 0 ≤ C₁ * C₂ * CE by positivity], fun n _ aD a hD ha ha1 r R hr hLip
    K K' hK hK' ι _ b S ρ hS hSn hd hrS hρ Y hY l₀ τ hl₀ hτ hsm => ?_⟩
  have hl : (0:ℝ) < l₀ := by positivity
  have hK0 : 0 < K := by linarith
  have hK'0 : 0 < K' := by linarith
  have hZ := mom_Zt_psd (n := n) H (by omega) h0 hD ha ha1 r R fun u => by linarith [hr u]
  set Z := mom_Zt h f n aD a r R with hZd
  set c : ℝ := τ * (K' ^ (2 * P + 2) * C₁ * ((l₀:ℝ) ^ 2)⁻¹) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcC : c * (C₂ * CE * (K ^ (2 * P + 10) * (K * K') ^ 4)) ≤
      (C₁ * C₂ * CE) * (K * K') ^ (2 * P + 14) * τ * ((l₀:ℝ) ^ 2)⁻¹ := by
    have a1 : K' ^ (2 * P + 2) * K ^ (2 * P + 10) ≤ (K * K') ^ (2 * P + 10) := by
      rw [mul_pow, mul_comm (K ^ _)]
      gcongr
      norm_num
    calc _ = (C₁ * C₂ * CE) * ((K' ^ (2 * P + 2) * K ^ (2 * P + 10)) * (K * K') ^ 4) * τ * ((l₀:ℝ) ^ 2)⁻¹ := by
          rw [hc]; ring
      _ ≤ (C₁ * C₂ * CE) * ((K * K') ^ (2 * P + 10) * (K * K') ^ 4) * τ * ((l₀:ℝ) ^ 2)⁻¹ := by gcongr
      _ = _ := by rw [← pow_add]
  have hKK : 0 ≤ (K * K') ^ (2 * P + 14) * τ * ((l₀:ℝ) ^ 2)⁻¹ := by positivity
  have hsm' : (1 + 4 * (C₁ * C₂ * CE)) * ((K * K') ^ (2 * P + 14) * τ * ((l₀:ℝ) ^ 2)⁻¹) ≤ 1 := by
    calc _ = τ * ((1 + 4 * (C₁ * C₂ * CE)) * (K * K') ^ (2 * P + 14)) / l₀ ^ 2 := by field_simp
      _ ≤ 1 := div_le_one_of_le₀ hsm (by positivity)
  have hCs : 0 ≤ C₁ * C₂ * CE := by positivity
  obtain ⟨i1, i2⟩ := h2 n ι b S hS (fun i => le_trans (Nat.le_mul_of_pos_left _ (by omega)) (hSn i)) hd r K K' hK hK' hr hrS
    Z hZ CE hCE (fun l l' hl hl2 hl' hl2' x x' => h3 n aD a hD ha ha1 r R hr hLip l l' (by omega) hl2 (by omega) hl2' x x')
    c hc0 (hcC.trans (by nlinarith))
  -- the pointwise bound
  have hpt : ∀ ζ : norm_Site 4 n → ℝ, τ * ∑ i, norm_PhiA (l₀ / ρ i) (ρ i) P (Y i) (mom_ch (b i)) ζ ^ 2 ≤
      c * ∑ i, ((S i : ℝ) ^ 2)⁻¹ * mom_S2 (S i) (P + 4) (mom_star P (S i) (b i)) ζ := by
    intro ζ
    rw [hc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hτ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hSi : (0:ℝ) < S i := by exact_mod_cast hS i
    have hSi' : ((S i : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast (hS i).ne'
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = K' := ⟨⟨K', hK'0.le⟩, rfl⟩
    have b1 := mom_units (θ := θ) (S := ((S i : ℕ) : ℝ≥0)) hl₀ (hρ i).1 hSi'
      (by rw [← hθ] at hK'; exact_mod_cast hK')
      (by have := (hρ i).2; rw [← hθ] at this; exact_mod_cast this) P (Y i) (mom_ch (b i)) ζ
    rw [_root_.smul_apply, NNReal.smul_def, smul_eq_mul] at b1
    have b2 := h1 n (S i) (l₀ / ((S i : ℕ) : ℝ≥0)) (hS i) (div_ne_zero hl₀ hSi') (hSn i) (b i) (Y i) (hY i) ζ
    have b3 := pow_le_pow_left₀ (apply_nonneg _ _) b1 2
    refine b3.trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left b2 (by positivity)).trans (le_of_eq ?_)
    push_cast
    rw [hθ, ← pow_mul, show (P + 1) * 2 = 2 * P + 2 by ring]
    field_simp
  have hcont : Continuous fun ζ : EuclideanSpace ℝ (norm_Site 4 n) => Real.exp (τ * ∑ i,
      norm_PhiA (l₀ / ρ i) (ρ i) P (Y i) (mom_ch (b i)) (WithLp.ofLp ζ) ^ 2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ => (mom_cont _).pow 2))
  have hi : Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 n) => Real.exp (τ * ∑ i,
      norm_PhiA (l₀ / ρ i) (ρ i) P (Y i) (mom_ch (b i)) (WithLp.ofLp ζ) ^ 2)) (multivariateGaussian 0 Z) :=
    i1.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ζ => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (hpt _))
  refine ⟨hi, (integral_mono hi i1 fun ζ => Real.exp_le_exp.2 (hpt _)).trans (i2.trans (Real.exp_le_exp.2 ?_))⟩
  refine mul_le_mul_of_nonneg_right (hcC.trans ?_) (Nat.cast_nonneg _)
  nlinarith

/-- **Lemma 7a** for `l₀ ≥ L^(2P+9)`, `K K' ≤ L`: every fixed `τ`, for `L ≥ L(τ)`. -/
theorem mom_lemma7a_large (H : cov_Cut N h f) (h0 : f 0 ≠ 0) {P : ℕ} (hP : 2 ≤ P) (hN : P + 9 ≤ N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (aD a : ℝ), |aD| ≤ 1/2 → 0 < a → a ≤ 1 →
      ∀ r R : norm_Site 4 n → ℝ, (∀ u, 1 ≤ r u) → (∀ x u, |r u - r x| ≤ cov_len (x - u)) →
      ∀ K K' L : ℝ, 1 ≤ K → 1 ≤ K' → K * K' ≤ L →
      ∀ (ι : Type*) [Fintype ι] (b : ι → norm_Site 4 n) (S : ι → ℕ) (ρ : ι → ℝ≥0),
      (∀ i, 0 < S i) → (∀ i, (40 + 4 * P) * S i ≤ n) →
      (∀ i j, i ≠ j → Disjoint (mom_box (b i) 0 (S i)) (mom_box (b j) 0 (S j))) →
      (∀ i, ∀ x ∈ mom_star P (S i) (b i), (S i : ℝ) ≤ K * r x ∧ r x ≤ K' * S i) →
      (∀ i, ρ i ≠ 0 ∧ (ρ i : ℝ) ≤ K' * S i) →
      ∀ Y : ι → Set (norm_Site 4 n), (∀ i, Y i ⊆ mom_box (b i) (-16 * S i) (17 * S i)) →
      ∀ (l₀ : ℝ≥0) (τ : ℝ), L ^ (2 * P + 9) ≤ l₀ → 0 ≤ τ → C * τ ≤ L →
      Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 n) => Real.exp (τ * ∑ i,
          norm_PhiA (l₀ / ρ i) (ρ i) P (Y i) (mom_ch (b i)) (WithLp.ofLp ζ) ^ 2))
          (multivariateGaussian 0 (mom_Zt h f n aD a r R)) ∧
        ∫ ζ : EuclideanSpace ℝ (norm_Site 4 n), Real.exp (τ * ∑ i,
          norm_PhiA (l₀ / ρ i) (ρ i) P (Y i) (mom_ch (b i)) (WithLp.ofLp ζ) ^ 2)
          ∂(multivariateGaussian 0 (mom_Zt h f n aD a r R)) ≤ Real.exp (Fintype.card ι) := by
  obtain ⟨C, hC1, hC⟩ := mom_lemma7a H h0 hP hN
  refine ⟨C, hC1, fun n _ aD a hD ha ha1 r R hr hLip K K' L hK hK' hKL ι _ b S ρ hS hSn hd hrS hρ Y hY l₀ τ hl₀ hτ hτL => ?_⟩
  have hKK : 1 ≤ K * K' := one_le_mul_of_one_le_of_one_le hK hK'
  have hL : 1 ≤ L := hKK.trans hKL
  have hl : (0:ℝ) < l₀ := lt_of_lt_of_le (by positivity) hl₀
  have hsm : τ * (C * (K * K') ^ (2 * P + 14)) ≤ (l₀:ℝ) ^ 2 := by
    calc τ * (C * (K * K') ^ (2 * P + 14)) = C * τ * (K * K') ^ (2 * P + 14) := by ring
      _ ≤ L * L ^ (2 * P + 14) := by gcongr
      _ = L ^ (2 * P + 15) := by rw [pow_succ' L (2 * P + 14)]
      _ ≤ L ^ ((2 * P + 9) * 2) := pow_le_pow_right₀ hL (by omega)
      _ = (L ^ (2 * P + 9)) ^ 2 := by rw [pow_mul]
      _ ≤ _ := by gcongr
  obtain ⟨h1, h2⟩ := hC n aD a hD ha ha1 r R hr hLip K K' hK hK' ι b S ρ hS hSn hd hrS hρ Y hY l₀ τ
    (by rintro rfl; simp at hl) hτ hsm
  refine ⟨h1, h2.trans (Real.exp_le_exp.2 ?_)⟩
  refine mul_le_of_le_one_left (Nat.cast_nonneg _) ?_
  calc _ = τ * (C * (K * K') ^ (2 * P + 14)) / l₀ ^ 2 := by field_simp
    _ ≤ 1 := div_le_one_of_le₀ hsm (by positivity)

/-! ### Lemma 7 -/

/-- Different blocks of the grid are disjoint. -/
lemma mom_grid_disj {n S : ℕ} [NeZero n] (hSn : S ∣ n) {b b' : norm_Site 4 n}
    (hb : b ∈ (mom_grid S : Set (norm_Site 4 n))) (hb' : b' ∈ (mom_grid S : Set (norm_Site 4 n))) (hne : b ≠ b') :
    Disjoint (mom_box b 0 S) (mom_box b' 0 S) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨k, hk, rfl⟩ := mom_mem_box.1 hx
  obtain ⟨k', hk', e⟩ := mom_mem_box.1 hx'
  have hkk : k = k' := by
    ext i
    obtain ⟨m, hm⟩ := hb i
    obtain ⟨m', hm'⟩ := hb' i
    have e3 := congrFun e i
    rw [Pi.add_apply, Pi.add_apply, mom_pr_apply, mom_pr_apply, hm, hm', ← Int.cast_add, ← Int.cast_add,
      ZMod.intCast_eq_intCast_iff_dvd_sub] at e3
    have h3 : (S:ℤ) ∣ (S * m' + k' i - (S * m + k i)) := (Int.natCast_dvd_natCast.2 hSn).trans e3
    have h4 : (S:ℤ) ∣ k' i - k i := by
      have : k' i - k i = (S * m' + k' i - (S * m + k i)) - S * (m' - m) := by ring
      rw [this]; exact dvd_sub h3 (dvd_mul_right _ _)
    have := Int.eq_zero_of_abs_lt_dvd h4 (by
      rw [abs_lt]; constructor <;> linarith [(hk i).1, (hk i).2, (hk' i).1, (hk' i).2])
    linarith
  rw [hkk] at e
  exact hne (add_right_cancel e)

/-- **Lemma 7** of the T3 note, ((Dmom)): the noise with `R₀ < t ≤ R(u)`, blocks of side `S = 2R₀`. -/
theorem mom_lemma7 (H : cov_Cut N h f) (h0 : f 0 ≠ 0) {P : ℕ} (hP : 2 ≤ P) (hN : P + 9 ≤ N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (aD a : ℝ), |aD| ≤ 1/2 → 0 < a → a ≤ 1 →
      ∀ (R : norm_Site 4 n → ℝ) (S : ℕ), 2 ≤ S → S ∣ n → (40 + 4 * P) * S ≤ n →
      ∀ X : Finset (norm_Site 4 n), (X : Set (norm_Site 4 n)) ⊆ mom_grid S →
      ∀ Y : norm_Site 4 n → Set (norm_Site 4 n), (∀ b ∈ X, Y b ⊆ mom_box b (-16 * S) (17 * S)) →
      ∀ (l₀ : ℝ≥0) (τ : ℝ), l₀ ≠ 0 → 0 ≤ τ → C * τ ≤ l₀ ^ 2 →
      Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 n) => Real.exp (τ * ∑ b ∈ X,
          norm_PhiA (l₀ / (S : ℝ≥0)) S P (Y b) (mom_ch b) (WithLp.ofLp ζ) ^ 2))
          (multivariateGaussian 0 (mom_Zt h f n aD a (fun _ => S / 2) R)) ∧
        ∫ ζ : EuclideanSpace ℝ (norm_Site 4 n), Real.exp (τ * ∑ b ∈ X,
          norm_PhiA (l₀ / (S : ℝ≥0)) S P (Y b) (mom_ch b) (WithLp.ofLp ζ) ^ 2)
          ∂(multivariateGaussian 0 (mom_Zt h f n aD a (fun _ => S / 2) R)) ≤
        Real.exp (C * τ * ((l₀:ℝ) ^ 2)⁻¹ * X.card) := by
  classical
  obtain ⟨C, hC1, hC⟩ := mom_lemma7a H h0 hP hN
  refine ⟨C * 2 ^ (2 * P + 14), by nlinarith [one_le_pow₀ (n := 2 * P + 14) (by norm_num : (1:ℝ) ≤ 2)],
    fun n _ aD a hD ha ha1 R S hS2 hSn hSn' X hX Y hY l₀ τ hl₀ hτ hsm => ?_⟩
  have hS2' : (2:ℝ) ≤ S := by exact_mod_cast hS2
  have h1 := hC n aD a hD ha ha1 (fun _ => S / 2) R (fun _ => by linarith) (fun x u => by simp) 2 1 (by norm_num)
    le_rfl X (fun b => b) (fun _ => S) (fun _ => (S : ℝ≥0)) (fun _ => by omega) (fun _ => hSn')
    (fun i j hij => mom_grid_disj hSn (hX i.2) (hX j.2) fun e => hij (Subtype.ext e))
    (fun i x _ => ⟨by linarith, by linarith⟩)
    (fun i => ⟨by exact_mod_cast (by omega : S ≠ 0), by simp⟩) (fun i => Y i) (fun i => hY i i.2) l₀ τ hl₀ hτ
    (by rw [mul_one]; linarith)
  have e : ∀ ζ : norm_Site 4 n → ℝ, ∑ b : X, norm_PhiA (l₀ / (S : ℝ≥0)) S P (Y b) (mom_ch (b : norm_Site 4 n)) ζ ^ 2 =
      ∑ b ∈ X, norm_PhiA (l₀ / (S : ℝ≥0)) S P (Y b) (mom_ch b) ζ ^ 2 := fun ζ =>
    Finset.sum_coe_sort X fun b => norm_PhiA (l₀ / (S : ℝ≥0)) S P (Y b) (mom_ch b) ζ ^ 2
  simp only [e, Fintype.card_coe, mul_one] at h1
  exact h1

/-! ### The consequence for ((three)) of the draft -/

/-- From exponential moments for every subset of the blocks to the product over the blocks. -/
theorem mom_three {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι]
    (D : ι → Ω → ℝ) (hD : ∀ i, Measurable (D i)) {q c T : ℝ} (hT : 0 ≤ T)
    (h1 : ∀ A : Finset ι, Integrable (fun ω => Real.exp ((q + 1) * ∑ i ∈ A, D i ω ^ 2)) μ ∧
      ∫ ω, Real.exp ((q + 1) * ∑ i ∈ A, D i ω ^ 2) ∂μ ≤ Real.exp (c * A.card)) :
    Integrable (fun ω => ∏ i, (1 + (if T < D i ω then 2 * Real.exp (q * D i ω ^ 2) else 0))) μ ∧
    ∫ ω, ∏ i, (1 + (if T < D i ω then 2 * Real.exp (q * D i ω ^ 2) else 0)) ∂μ ≤
      (1 + 2 * Real.exp (c - T ^ 2)) ^ Fintype.card ι := by
  set F : Finset ι → Ω → ℝ := fun A ω => (2 * Real.exp (-T ^ 2)) ^ A.card *
    Real.exp ((q + 1) * ∑ i ∈ A, D i ω ^ 2) with hF
  have h2 : ∀ ω, ∏ i, (1 + (if T < D i ω then 2 * Real.exp (q * D i ω ^ 2) else 0)) ≤
      ∑ A ∈ (univ : Finset ι).powerset, F A ω := by
    intro ω
    rw [Finset.prod_one_add]
    refine Finset.sum_le_sum fun A _ => ?_
    simp only [hF]
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => by split_ifs <;> positivity) fun i _ => ?_
    split_ifs with h3
    · rw [mul_assoc, ← Real.exp_add]
      gcongr
      nlinarith
    · positivity
  have h3 : Integrable (fun ω => ∑ A ∈ (univ : Finset ι).powerset, F A ω) μ :=
    integrable_finsetSum _ fun A _ => (h1 A).1.const_mul _
  have hm : Measurable fun ω => ∏ i, (1 + (if T < D i ω then 2 * Real.exp (q * D i ω ^ 2) else 0)) := by
    refine Finset.measurable_prod _ fun i _ => measurable_const.add ?_
    have := hD i
    exact Measurable.ite (measurableSet_lt measurable_const this) (by fun_prop) measurable_const
  have h0 : ∀ ω, 0 ≤ ∏ i, (1 + (if T < D i ω then 2 * Real.exp (q * D i ω ^ 2) else 0)) := fun ω =>
    Finset.prod_nonneg fun i _ => by split_ifs <;> positivity
  have hi := h3.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact h2 ω)
  refine ⟨hi, (integral_mono hi h3 h2).trans ?_⟩
  rw [integral_finsetSum _ fun A _ => (h1 A).1.const_mul _]
  have h4 : ∀ A : Finset ι, ∫ ω, F A ω ∂μ ≤ (2 * Real.exp (c - T ^ 2)) ^ A.card := fun A => by
    simp only [hF]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h1 A).2 (by positivity)).trans (le_of_eq ?_)
    rw [mul_comm c, Real.exp_natCast_mul, ← mul_pow, mul_assoc, ← Real.exp_add]
    congr 3; ring
  refine (Finset.sum_le_sum fun A _ => h4 A).trans (le_of_eq ?_)
  have h5 := Finset.prod_one_add (s := (univ : Finset ι)) (f := fun _ => 2 * Real.exp (c - T ^ 2))
  rw [Finset.prod_const, Finset.card_univ] at h5
  rw [h5]
  exact Finset.sum_congr rfl fun A _ => by rw [Finset.prod_const]

/-- **((three) of the draft)**: `mom_three` for the noise of Lemma 7a. -/
theorem mom_three_noise (H : cov_Cut N h f) (h0 : f 0 ≠ 0) {P : ℕ} (hP : 2 ≤ P) (hN : P + 9 ≤ N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (aD a : ℝ), |aD| ≤ 1/2 → 0 < a → a ≤ 1 →
      ∀ r R : norm_Site 4 n → ℝ, (∀ u, 1 ≤ r u) → (∀ x u, |r u - r x| ≤ cov_len (x - u)) →
      ∀ K K' L : ℝ, 1 ≤ K → 1 ≤ K' → K * K' ≤ L →
      ∀ (ι : Type*) [Fintype ι] (b : ι → norm_Site 4 n) (S : ι → ℕ) (ρ : ι → ℝ≥0),
      (∀ i, 0 < S i) → (∀ i, (40 + 4 * P) * S i ≤ n) →
      (∀ i j, i ≠ j → Disjoint (mom_box (b i) 0 (S i)) (mom_box (b j) 0 (S j))) →
      (∀ i, ∀ x ∈ mom_star P (S i) (b i), (S i : ℝ) ≤ K * r x ∧ r x ≤ K' * S i) →
      (∀ i, ρ i ≠ 0 ∧ (ρ i : ℝ) ≤ K' * S i) →
      ∀ Y : ι → Set (norm_Site 4 n), (∀ i, Y i ⊆ mom_box (b i) (-16 * S i) (17 * S i)) →
      ∀ (l₀ : ℝ≥0) (q T : ℝ), L ^ (2 * P + 9) ≤ l₀ → 0 ≤ q → 0 ≤ T → C * (q + 1) ≤ L →
      Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 n) => ∏ i,
          (1 + (if T < norm_PhiA (l₀ / ρ i) (ρ i) P (Y i) (mom_ch (b i)) (WithLp.ofLp ζ) then
            2 * Real.exp (q * norm_PhiA (l₀ / ρ i) (ρ i) P (Y i) (mom_ch (b i)) (WithLp.ofLp ζ) ^ 2) else 0)))
          (multivariateGaussian 0 (mom_Zt h f n aD a r R)) ∧
        ∫ ζ : EuclideanSpace ℝ (norm_Site 4 n), ∏ i,
          (1 + (if T < norm_PhiA (l₀ / ρ i) (ρ i) P (Y i) (mom_ch (b i)) (WithLp.ofLp ζ) then
            2 * Real.exp (q * norm_PhiA (l₀ / ρ i) (ρ i) P (Y i) (mom_ch (b i)) (WithLp.ofLp ζ) ^ 2) else 0))
          ∂(multivariateGaussian 0 (mom_Zt h f n aD a r R)) ≤ (1 + 2 * Real.exp (1 - T ^ 2)) ^ Fintype.card ι := by
  classical
  obtain ⟨C, hC1, hC⟩ := mom_lemma7a_large H h0 hP hN
  refine ⟨C, hC1, fun n _ aD a hD ha ha1 r R hr hLip K K' L hK hK' hKL ι _ b S ρ hS hSn hd hrS hρ Y hY l₀ q T hl₀ hq hT
    hL => ?_⟩
  refine mom_three (fun i (ζ : EuclideanSpace ℝ (norm_Site 4 n)) =>
    norm_PhiA (l₀ / ρ i) (ρ i) P (Y i) (mom_ch (b i)) (WithLp.ofLp ζ)) (fun i => (mom_cont _).measurable) hT fun A => ?_
  have h1 := hC n aD a hD ha ha1 r R hr hLip K K' L hK hK' hKL A (fun i => b i) (fun i => S i) (fun i => ρ i)
    (fun i => hS i) (fun i => hSn i) (fun i j hij => hd i j fun e => hij (Subtype.ext e)) (fun i => hrS i)
    (fun i => hρ i) (fun i => Y i) (fun i => hY i) l₀ (q + 1) hl₀ (by linarith) hL
  have e : ∀ ζ : norm_Site 4 n → ℝ, ∑ i : A, norm_PhiA (l₀ / ρ i) (ρ i) P (Y i) (mom_ch (b i)) ζ ^ 2 =
      ∑ i ∈ A, norm_PhiA (l₀ / ρ i) (ρ i) P (Y i) (mom_ch (b i)) ζ ^ 2 := fun ζ =>
    Finset.sum_coe_sort A fun i => norm_PhiA (l₀ / ρ i) (ρ i) P (Y i) (mom_ch (b i)) ζ ^ 2
  simp only [e, Fintype.card_coe] at h1
  rw [one_mul]
  exact h1

end Rg
