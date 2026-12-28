import FixedCoupling.RgMom4

/-!
`notes/t3_covariance.md`, **Lemma 3** (exponential moments), for the covariance decomposition on the torus
`(ℤ/L^N)⁴`; first the estimate for the sums on the right side of Lemma 2.

* `mom_Scale` collects the hypotheses on the scales: `L ≥ 81`, `L > 80 + 2P`, `j + 1 < N`, `1/L < σ ≤ 1`,
  `|a_Δ| ≤ 1/2`, `0 ≤ a ≤ 1` and the condition on `a` of Lemma 1 (b), an upper limit `T ≤ L^(j+1)/2` of the
  integral over `t`, and a factor `0 ≤ s ≤ 1/d_j`, `d_j = 2^(-(j - j_m)₊)`. `s = 1` is the noise `ζ` of the text,
  `s = 1/d_j` the normalised noise `d_j^(-1/2) ζ`.
* `mom_cov` is the covariance `s Γ_(j+1)`, `cov_Gam` of `RgCov8`.
* `mom_core`: there are `c₁ > 0`, `C`, depending on `P` and the cutoff function only, with
  `E exp(τ ∑_(b ∈ X) l⁻² R⁻⁴ ∑_q R^(2q) ∑_(b*) |D^q ζ|²) ≤ exp(C τ l₀⁻² σ^(-2P-10) |X|)` if
  `τ σ^(-2P-10) L⁴ ≤ c₁ l₀²`, `R = L^j`, `l = l₀ L^(-j)`.

The text assumes `τ L^(2P+14) ≤ c₁ l₀²` (for `σ = 1`: `τ L⁴ ≤ c₁ l₀²`). Both give the condition here.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Rg

variable {N : ℕ} {h f : ℝ → ℝ}

/-- The hypotheses on the scales. `Nt` is the number `N` of the text: the torus has the side `L^Nt`. -/
structure mom_Scale (P L Nt j jm : ℕ) (σ aD a T s : ℝ) : Prop where
  hL : 81 ≤ L
  hLP : 80 + 2 * P < L
  hj : j + 1 < Nt
  hσ : (L : ℝ)⁻¹ < σ
  hσ1 : σ ≤ 1
  hD : |aD| ≤ 1/2
  ha : 0 ≤ a
  ha1 : a ≤ 1
  hjm : jm < j → 1/2 * (L:ℝ) ^ (2 * (j - jm)) ≤ (L:ℝ) ^ (2 * j) * a
  hT : T ≤ (L:ℝ) ^ (j + 1) / 2
  hs0 : 0 ≤ s
  hs : s ≤ 2 ^ (j - jm)

/-- The covariance `s Γ_(j+1)(x, y)` on the torus. -/
noncomputable def mom_cov (h f : ℝ → ℝ) (L Nt j : ℕ) (σ aD a T s : ℝ) :
    Matrix (norm_Site 4 (L ^ Nt)) (norm_Site 4 (L ^ Nt)) ℝ :=
  fun x y => s * cov_Gam h f (cov_unit (L ^ Nt)) aD a (cov_Tj L σ j) T (y - x)

lemma mom_Tj_nonneg {L σ : ℝ} (hL : 0 ≤ L) (hσ : 0 ≤ σ) (j : ℕ) : 0 ≤ cov_Tj L σ j := by
  unfold cov_Tj; split_ifs
  · exact le_rfl
  · positivity

namespace mom_Scale
variable {P L Nt j jm : ℕ} {σ aD a T s : ℝ}

lemma σ0 (K : mom_Scale P L Nt j jm σ aD a T s) : 0 < σ :=
  lt_of_le_of_lt (by positivity) K.hσ

lemma psd [NeZero L] (K : mom_Scale P L Nt j jm σ aD a T s) (H : cov_Cut N h f) (hN : 2 ≤ N) (h0 : f 0 ≠ 0) :
    (mom_cov h f L Nt j σ aD a T s).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
  · ext x y
    simp only [Matrix.conjTranspose_apply, mom_cov, star_trivial]
    rw [← cov_Gam_neg, neg_sub]
  · have h1 := cov_Gam_psd H hN h0 (L ^ Nt) K.hD K.ha K.ha1
      (mom_Tj_nonneg (Nat.cast_nonneg L) K.σ0.le j) (T2 := T) w
    have e : star w ⬝ᵥ (mom_cov h f L Nt j σ aD a T s).mulVec w = s * ∑ x, ∑ y, w x * w y *
        cov_Gam h f (cov_unit (L ^ Nt)) aD a (cov_Tj L σ j) T (y - x) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, mom_cov, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [e]; exact mul_nonneg K.hs0 h1

/-- The torus is large: `36 L^j + 2P ≤ L^N`. -/
lemma big (K : mom_Scale P L Nt j jm σ aD a T s) : 36 * L ^ j + 2 * P ≤ L ^ Nt := by
  have h1 := K.hL; have h2 := K.hLP
  have h3 : L ^ (j + 1) ≤ L ^ Nt := Nat.pow_le_pow_right (by omega) K.hj.le
  have h4 : 1 ≤ L ^ j := Nat.one_le_pow _ _ (by omega)
  have h5 : L ^ (j + 1) = L * L ^ j := by ring
  nlinarith

lemma dvd (K : mom_Scale P L Nt j jm σ aD a T s) : L ^ j ∣ L ^ Nt :=
  pow_dvd_pow L (by have := K.hj; omega)

lemma room (K : mom_Scale P L Nt j jm σ aD a T s) {n : ℕ} (hn : n ≤ 2 * P + 8) :
    2 * ((n : ℝ) + T) < ((L ^ Nt : ℕ) : ℝ) := by
  have hL : (81:ℝ) ≤ L := by exact_mod_cast K.hL
  have hLP : (80 + 2 * P : ℝ) < L := by exact_mod_cast K.hLP
  have hn' : (n:ℝ) ≤ 2 * P + 8 := by exact_mod_cast hn
  have h1 : (L:ℝ) ^ (j + 2) ≤ L ^ Nt := pow_le_pow_right₀ (by linarith) K.hj
  have h2 : (1:ℝ) ≤ L ^ j := one_le_pow₀ (by linarith)
  have h3 : (L:ℝ) ^ (j + 1) = L * L ^ j := by ring
  have h4 : (L:ℝ) ^ (j + 2) = L * (L * L ^ j) := by ring
  have h5 := K.hT
  have h6 : (L:ℝ) ≤ L * L ^ j := le_mul_of_one_le_right (by linarith) h2
  push_cast
  nlinarith

end mom_Scale

/-! ### The entries of the covariance -/

/-- A value of a length above `r` for all points outside the cube. -/
lemma mom_near {n : ℕ} [NeZero n] (m : ℕ) (x x' : norm_Site 4 n)
    (h : x' ∉ mom_box x (-(m:ℤ)) (m + 1)) : m < cov_len (x' - x) := by
  by_contra hc
  refine h (mom_mem_box.2 ⟨fun i => ((x' - x) i).valMinAbs, fun i => ?_, ?_⟩)
  · have h1 : ((x' - x) i).valMinAbs.natAbs ≤ cov_len (x' - x) :=
      Finset.single_le_sum (f := fun i => ((x' - x) i).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    dsimp only
    constructor <;> omega
  · ext i
    rw [Pi.add_apply, mom_pr_apply, ZMod.coe_valMinAbs, Pi.sub_apply]; ring

/-- Differences keep the range up to their number. -/
lemma mom_diffs_range {n : ℕ} [NeZero n] {G : norm_Site 4 n → ℝ} {T : ℝ}
    (hG : ∀ z, T ≤ cov_len z → G z = 0) (as : List (Fin 4 → ℤ)) (has : ∀ b ∈ as, cov_IsStep b)
    (z : norm_Site 4 n) (hz : T + as.length ≤ cov_len z) :
    cov_diffs (as.map (mom_pr n)) G z = 0 := by
  induction as generalizing z with
  | nil => exact hG z (by simpa using hz)
  | cons b as ih =>
    have hb : cov_len (mom_pr n b) ≤ 1 := by
      have L := cov_len_ok (n := n)
      obtain ⟨i, hi⟩ := has b List.mem_cons_self
      have h1 : mom_pr n (cov_unitZ i) = cov_unit n i := by
        ext j
        by_cases h : j = i
        · subst h; simp [mom_pr_apply, cov_unitZ, cov_unit]
        · simp [mom_pr_apply, cov_unitZ, cov_unit, h]
      rcases hi with rfl | rfl
      · rw [h1]; exact L.step i
      · rw [map_neg, h1, L.neg]; exact L.step i
    have h2 : cov_len z ≤ cov_len (z + mom_pr n b) + 1 := by
      have := (cov_len_ok (n := n)).add (z + mom_pr n b) (-mom_pr n b)
      rw [add_neg_cancel_right, (cov_len_ok (n := n)).neg] at this
      omega
    have h3 : (cov_len z : ℝ) ≤ cov_len (z + mom_pr n b) + 1 := by exact_mod_cast h2
    rw [List.length_cons] at hz; push_cast at hz
    have ih' := ih fun b hb => has b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, cov_diffs, cov_diff, ih' z (by linarith), ih' _ (by linarith), sub_zero]

lemma mom_cov_DD (L Nt j : ℕ) [NeZero L] (σ aD a T s : ℝ) (l l' : List (Fin 4 × Bool))
    (x x' : norm_Site 4 (L ^ Nt)) : mom_DD (mom_cov h f L Nt j σ aD a T s) l l' x x' =
      s * cov_diffs ((mom_steps l l').map (mom_pr (L ^ Nt)))
        (cov_Gam h f (cov_unit (L ^ Nt)) aD a (cov_Tj L σ j) T) (x' - x) := by
  rw [← cov_diffs_mul]
  exact mom_DD_ker (fun z => s * cov_Gam h f (cov_unit (L ^ Nt)) aD a (cov_Tj L σ j) T z) l l' x x'

/-- `|E D^l ζ(x) D^l' ζ(x')| ≤ C σ^(-2P-10) L^(-(2+k)j)`, `k = |l| + |l'|`. -/
lemma mom_entry (H : cov_Cut N h f) (h0 : f 0 ≠ 0) (P : ℕ) (hN : 2 * P + 15 ≤ 2 * N) :
    ∃ C, 0 ≤ C ∧ ∀ (L Nt j jm : ℕ) [NeZero L] (σ aD a T s : ℝ), mom_Scale P L Nt j jm σ aD a T s →
      ∀ l l' : List (Fin 4 × Bool), l.length ≤ P + 4 → l'.length ≤ P + 4 → ∀ x x',
      |mom_DD (mom_cov h f L Nt j σ aD a T s) l l' x x'| ≤
        C * (σ ^ (2 * P + 10))⁻¹ * (((L:ℝ) ^ j) ^ (2 + (l.length + l'.length)))⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := cov_lemma1b_torus H h0 (K := 2 * P + 8) (by omega)
  refine ⟨C, hC0, fun L Nt j jm _ σ aD a T s K l l' hl hl' x x' => ?_⟩
  have hL : (81:ℝ) ≤ L := by exact_mod_cast K.hL
  have hσ0 := K.σ0
  have hlen := mom_steps_length l l'
  have h1 := hC (L ^ Nt) L σ aD a T j jm (by linarith) K.hσ K.hσ1 K.hD K.ha K.ha1 K.hjm (mom_steps l l')
    (mom_steps_ok l l') (by omega) (K.room (by omega)) (x' - x)
  rw [mom_cov_DD, abs_mul, abs_of_nonneg K.hs0]
  have h2 : (σ ^ (2 + (l.length + l'.length)))⁻¹ ≤ (σ ^ (2 * P + 10))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_of_le_one hσ0.le K.hσ1 (by omega))
  rw [hlen] at h1
  have h3 : ((L:ℝ) ^ ((2 + (l.length + l'.length)) * j)) = ((L:ℝ) ^ j) ^ (2 + (l.length + l'.length)) := by
    rw [← pow_mul, mul_comm]
  rw [h3] at h1
  have hd : (0:ℝ) < 2 ^ (j - jm) := by positivity
  calc _ ≤ 2 ^ (j - jm) * (C * (σ ^ (2 + (l.length + l'.length)))⁻¹ * (2 ^ (j - jm))⁻¹ *
        (((L:ℝ) ^ j) ^ (2 + (l.length + l'.length)))⁻¹) := mul_le_mul K.hs h1 (abs_nonneg _) hd.le
    _ = C * (σ ^ (2 + (l.length + l'.length)))⁻¹ * (((L:ℝ) ^ j) ^ (2 + (l.length + l'.length)))⁻¹ := by
        field_simp
    _ ≤ _ := by gcongr

/-- The range. -/
lemma mom_entry0 {P L Nt j jm : ℕ} [NeZero L] {σ aD a T s : ℝ} (K : mom_Scale P L Nt j jm σ aD a T s)
    (l l' : List (Fin 4 × Bool)) (hl : l.length ≤ P + 4) (hl' : l'.length ≤ P + 4)
    (x x' : norm_Site 4 (L ^ Nt))
    (hx : x' ∉ mom_box x (-((2 * L ^ (j + 1) : ℕ) : ℤ)) ((2 * L ^ (j + 1) : ℕ) + 1)) :
    mom_DD (mom_cov h f L Nt j σ aD a T s) l l' x x' = 0 := by
  have h1 := mom_near _ x x' hx
  have h2 : ((2 * L ^ (j + 1) : ℕ) : ℝ) < cov_len (x' - x) := by exact_mod_cast h1
  have hLP : (80 + 2 * P : ℝ) < L := by exact_mod_cast K.hLP
  have h3 : (1:ℝ) ≤ L ^ j := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) P; linarith)
  have h4 : (L:ℝ) ≤ L ^ (j + 1) := by rw [pow_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) P]
  have hlen := mom_steps_length l l'
  have h5 : ((mom_steps l l').length : ℝ) ≤ 2 * P + 8 := by exact_mod_cast (by omega)
  rw [mom_cov_DD, mom_diffs_range (T := T) (fun z hz => cov_Gam_range cov_len_ok aD a
    (mom_Tj_nonneg (Nat.cast_nonneg L) K.σ0.le j) z hz) _ (mom_steps_ok l l') _ ?_, mul_zero]
  push_cast at h2
  linarith [K.hT]

/-! ### The core of Lemma 3 -/

/-- Lemma 3 for the sums on the right side of Lemma 2. -/
theorem mom_core (H : cov_Cut N h f) (h0 : f 0 ≠ 0) (P : ℕ) (hN : 2 * P + 15 ≤ 2 * N) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 ≤ C ∧ ∀ (L Nt j jm : ℕ) [NeZero L] (σ aD a T s : ℝ),
      mom_Scale P L Nt j jm σ aD a T s → ∀ l₀ τ : ℝ, 0 < l₀ → 0 ≤ τ →
      τ * (σ ^ (2 * P + 10))⁻¹ * L ^ 4 ≤ c₁ * l₀ ^ 2 → ∀ X : Finset (norm_Site 4 (L ^ Nt)),
      (X : Set (norm_Site 4 (L ^ Nt))) ⊆ mom_grid (L ^ j) →
      Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ Nt)) => Real.exp (τ * ∑ b ∈ X,
          ((l₀ / (L:ℝ) ^ j) ^ 2)⁻¹ * (((L ^ j : ℕ) : ℝ) ^ 4)⁻¹ *
            mom_S (L ^ j) (P + 4) (mom_star P (L ^ j) b) (WithLp.ofLp ζ)))
          (multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ∧
        ∫ ζ : EuclideanSpace ℝ (norm_Site 4 (L ^ Nt)), Real.exp (τ * ∑ b ∈ X,
          ((l₀ / (L:ℝ) ^ j) ^ 2)⁻¹ * (((L ^ j : ℕ) : ℝ) ^ 4)⁻¹ *
            mom_S (L ^ j) (P + 4) (mom_star P (L ^ j) b) (WithLp.ofLp ζ))
          ∂(multivariateGaussian 0 (mom_cov h f L Nt j σ aD a T s)) ≤
        Real.exp (C * (τ * (l₀ ^ 2)⁻¹ * (σ ^ (2 * P + 10))⁻¹) * X.card) := by
  obtain ⟨C, hC0, hC⟩ := mom_entry H h0 P hN
  set W : ℝ := mom_nW (P + 4) * (65 + 2 * P) ^ 4 with hW
  have hW0 : 0 ≤ W := by positivity
  refine ⟨(4 * (625 * (C * W) + 1))⁻¹, 2 * (C * W), by positivity, by positivity,
    fun L Nt j jm _ σ aD a T s K l₀ τ hl₀ hτ hsm X hX => ?_⟩
  have hL : (81:ℝ) ≤ L := by exact_mod_cast K.hL
  have hσ0 := K.σ0
  set R : ℝ := (L:ℝ) ^ j with hR
  have hR0 : 0 < R := by positivity
  have hRc : ((L ^ j : ℕ) : ℝ) = R := by push_cast; rfl
  set u : ℝ := τ * (l₀ ^ 2)⁻¹ * (σ ^ (2 * P + 10))⁻¹ with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u * L ^ 4 ≤ (4 * (625 * (C * W) + 1))⁻¹ := by
    have : u * L ^ 4 = (τ * (σ ^ (2 * P + 10))⁻¹ * L ^ 4) / l₀ ^ 2 := by rw [hu]; field_simp
    rw [this, div_le_iff₀ (by positivity)]; exact hsm
  have hcard : ∀ x : norm_Site 4 (L ^ Nt), (mom_box x (-((2 * L ^ (j + 1) : ℕ) : ℤ))
      ((2 * L ^ (j + 1) : ℕ) + 1)).card ≤ (5 * L ^ (j + 1)) ^ 4 := by
    intro x
    have h1 := mom_box_card x (-((2 * L ^ (j + 1) : ℕ) : ℤ)) (4 * L ^ (j + 1) + 1)
    have h2 : 1 ≤ L ^ (j + 1) := Nat.one_le_pow _ _ (by have := K.hL; omega)
    refine le_trans (le_of_eq ?_) (h1.trans (Nat.pow_le_pow_left (by omega) 4))
    congr 2; push_cast; ring
  have hm := mom_moment (P := P) (R := L ^ j) (n₀ := (5 * L ^ (j + 1)) ^ 4) (by have := K.hL; positivity)
    K.dvd X hX (K.psd H (by omega) h0) (c := τ * (((l₀ / R) ^ 2)⁻¹ * (R ^ 4)⁻¹)) (ε := C * u * (R ^ 4)⁻¹)
    (by positivity) (by positivity) _ hcard (fun l l' hl hl' x x' => by
      have h1 := hC L Nt j jm σ aD a T s K l l' hl hl' x x'
      rw [hRc]
      calc _ ≤ τ * (((l₀ / R) ^ 2)⁻¹ * (R ^ 4)⁻¹) * R ^ (l.length + l'.length) *
            (C * (σ ^ (2 * P + 10))⁻¹ * (R ^ (2 + (l.length + l'.length)))⁻¹) := by gcongr
        _ = _ := by rw [hu, pow_add R 2]; field_simp)
    (fun l l' hl hl' x x' hx => mom_entry0 K l l' hl hl' x x' hx) (by
      have e : C * u * (R ^ 4)⁻¹ * (mom_nW (P + 4) * (65 + 2 * P) ^ 4 * ((5 * L ^ (j + 1)) ^ 4 : ℕ)) =
          625 * (C * W) * (u * L ^ 4) := by
        push_cast
        rw [pow_succ (L:ℝ) j, ← hR, hW]; field_simp; ring
      rw [e]
      calc _ ≤ 625 * (C * W) * (4 * (625 * (C * W) + 1))⁻¹ := by gcongr
        _ ≤ 1 / 4 := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have e1 : ∀ ζ : norm_Site 4 (L ^ Nt) → ℝ, τ * ∑ b ∈ X, ((l₀ / R) ^ 2)⁻¹ * (((L ^ j : ℕ) : ℝ) ^ 4)⁻¹ *
      mom_S (L ^ j) (P + 4) (mom_star P (L ^ j) b) ζ = τ * (((l₀ / R) ^ 2)⁻¹ * (R ^ 4)⁻¹) *
        ∑ b ∈ X, mom_S (L ^ j) (P + 4) (mom_star P (L ^ j) b) ζ := by
    intro ζ
    rw [← Finset.mul_sum, hRc]; ring
  have e2 : 2 * (C * u * (R ^ 4)⁻¹ * (mom_nW (P + 4) * ((65 + 2 * P) * ((L ^ j : ℕ) : ℝ)) ^ 4) * X.card) =
      2 * (C * W) * u * X.card := by
    rw [hRc, hW]; field_simp
  rw [e2] at hm
  simp only [e1]
  exact hm

end Rg
