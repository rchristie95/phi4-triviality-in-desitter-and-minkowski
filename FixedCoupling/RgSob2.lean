import FixedCoupling.RgSob

/-!
`notes/t2_t4_norms.md`, Lemma 5 (Sobolev bound on blocks), on the torus `(ℤ/M)^d`.

* `sob_cube M a s` is the image on the torus of the cube `∏ [aᵢ, aᵢ + s)` of `ℤ^d`, and `sob_ch a` the chart of the
  torus whose window begins at `a`. For a block `b` with corner `a` and side `R` the cube of the blocks at distance
  at most `k` is `sob_nb M a R k`; the note has `b^□` for `k = 15` and `b^(□,1)` for `k = 16`.
* `sob_lemma5`: the constant depends on `d`, `P` and `k` only. "Not winding around the torus" is
  `(2k+2) R ≤ M`; if `R` divides `M` this is the same as `(2k+1) R < M`.

Difference: any dimension `d`, any `k`. The average of an affine function is bounded from below with a cyclic shift
of the block instead of the reflection at its centre.
-/

open scoped NNReal ENNReal
open Finset

namespace Rg

variable {d M : ℕ}

/-- The cube `∏ [aᵢ, aᵢ + s)` on the torus. -/
def sob_cube (M : ℕ) (a : Fin d → ℤ) (s : ℕ) : Set (norm_Site d M) :=
  {x | ∃ n : Fin d → ℤ, (∀ i, a i ≤ n i ∧ n i < a i + s) ∧ sob_pi M n = x}

/-- The chart with window `∏ [aᵢ, aᵢ + M)`. -/
def sob_ch (a : Fin d → ℤ) (x : norm_Site d M) (i : Fin d) : ℝ := ((a i + ((x i - a i : ZMod M).val : ℤ) : ℤ) : ℝ)

theorem sob_ch_pi [NeZero M] {a n : Fin d → ℤ} (i : Fin d) (h1 : a i ≤ n i) (h2 : n i < a i + M) :
    sob_ch a (sob_pi M n) i = n i := by
  rw [sob_ch, sob_pi]
  congr 1
  rw [← Int.cast_sub, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]; ring

/-- The block with corner `a` and side `R`, as a finite set. -/
noncomputable def sob_bl [NeZero M] (a : Fin d → ℤ) (R : ℕ) : Finset (norm_Site d M) := by
  classical exact univ.filter fun x => x ∈ sob_cube M a R

theorem sob_mem_bl [NeZero M] {a : Fin d → ℤ} {R : ℕ} {x : norm_Site d M} :
    x ∈ sob_bl a R ↔ x ∈ sob_cube M a R := by classical simp [sob_bl]

/-- Corner of the cube of the blocks at distance at most `k`. -/
def sob_sh (a : Fin d → ℤ) (R k : ℕ) : Fin d → ℤ := fun i => a i - (k * R : ℕ)

/-- The cube of the blocks at distance at most `k`. -/
def sob_nb (M : ℕ) (a : Fin d → ℤ) (R k : ℕ) : Set (norm_Site d M) := sob_cube M (sob_sh a R k) ((2 * k + 1) * R)

/-- The normalised `L^q` average of `φ/h`. -/
noncomputable def sob_Lq (S : Finset (norm_Site d M)) (h : ℝ≥0) (q : ℝ) (φ : norm_Site d M → ℝ) : ℝ :=
  ((∑ x ∈ S, |φ x / h| ^ q) / S.card) ^ (1 / q)

/-! ### Sums over a block -/

section block
variable [NeZero M] {R : ℕ} [NeZero R]

/-- The sites of a block are indexed by `(ℤ/R)^d`. -/
def sob_site (M : ℕ) (a : Fin d → ℤ) (t : Fin d → ZMod R) : norm_Site d M := sob_pi M fun i => a i + ((t i).val : ℤ)

theorem sob_site_inj (hRM : R ≤ M) (a : Fin d → ℤ) :
    Function.Injective (sob_site M a : (Fin d → ZMod R) → norm_Site d M) := by
  intro t t' h
  obtain ⟨k, hk⟩ := sob_pi_eq_iff.1 h
  funext i
  have h1 := congrFun hk i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  have h2 := ZMod.val_lt (t i)
  have h3 := ZMod.val_lt (t' i)
  have hMz : (0 : ℤ) < M := by exact_mod_cast NeZero.pos M
  have h4 : (M : ℤ) * k i < M * 1 := by push_cast [← Nat.cast_lt (α := ℤ)] at *; omega
  have h5 : (M : ℤ) * (-1) < M * k i := by push_cast [← Nat.cast_lt (α := ℤ)] at *; omega
  have h6 := lt_of_mul_lt_mul_left h4 hMz.le
  have h7 := lt_of_mul_lt_mul_left h5 hMz.le
  have h8 : k i = 0 := by omega
  rw [h8, mul_zero, add_zero] at h1
  exact ZMod.val_injective R (by omega)

theorem sob_bl_image (a : Fin d → ℤ) : (sob_bl a R : Finset (norm_Site d M))
    = by classical exact univ.image (sob_site M a : (Fin d → ZMod R) → norm_Site d M) := by
  classical
  ext x
  rw [sob_mem_bl, Finset.mem_image]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨fun i => ((n i - a i : ℤ) : ZMod R), mem_univ _, ?_⟩
    rw [sob_site]
    congr 1
    funext i
    have := hn i
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]; ring
  · rintro ⟨t, -, rfl⟩
    refine ⟨_, fun i => ?_, rfl⟩
    have := ZMod.val_lt (t i)
    constructor <;> omega

theorem sob_bl_sum (hRM : R ≤ M) (a : Fin d → ℤ) (f : norm_Site d M → ℝ) :
    ∑ x ∈ sob_bl a R, f x = ∑ t : Fin d → ZMod R, f (sob_site M a t) := by
  classical
  rw [sob_bl_image, Finset.sum_image fun x _ y _ h => sob_site_inj hRM a h]

theorem sob_bl_card (hRM : R ≤ M) (a : Fin d → ℤ) : (sob_bl a R : Finset (norm_Site d M)).card = R ^ d := by
  classical
  rw [sob_bl_image, Finset.card_image_of_injective _ (sob_site_inj hRM a)]
  simp [ZMod.card]

/-- **The average over a block controls the slope of an affine function**, if the side is at least 2. -/
theorem sob_slope (hR : 2 ≤ R) (A : ℝ) (B : Fin d → ℝ) (i : Fin d) :
    R * |B i| ≤ 6 * ((∑ t : Fin d → ZMod R, |A + ∑ j, B j * ((t j).val : ℝ)|) / (R : ℝ) ^ d) := by
  set U : (Fin d → ZMod R) → ℝ := fun t => A + ∑ j, B j * ((t j).val : ℝ) with hU
  set r := R / 2 with hr
  have hrR : r < R := by omega
  have hR' : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have h3 : (R : ℝ) ≤ 3 * r := by exact_mod_cast (by omega : R ≤ 3 * r)
  have h4 : 2 * r ≤ R := by omega
  set σ := Equiv.addRight (Pi.single i (r : ZMod R) : Fin d → ZMod R) with hσ
  have hdiff : ∀ t, |B i| * r ≤ |U t| + |U (σ t)| := by
    intro t
    have e1 : U (σ t) - U t = B i * (((t i + (r : ZMod R)).val : ℝ) - ((t i).val : ℝ)) := by
      simp only [hU, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp only [hσ, Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same]; ring
      · intro j _ hj; simp [hσ, hj]
      · simp
    have e2 : (r : ℝ) ≤ |((t i + (r : ZMod R)).val : ℝ) - ((t i).val : ℝ)| := by
      have hv := ZMod.val_lt (t i)
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hrR]
      by_cases hc : (t i).val + r < R
      · rw [Nat.mod_eq_of_lt hc]; push_cast; rw [add_sub_cancel_left]; exact le_abs_self _
      · have : ((t i).val + r) % R = (t i).val + r - R := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [this, Nat.cast_sub (by omega)]
        push_cast
        have h5 : (2 : ℝ) * r ≤ R := by exact_mod_cast h4
        rw [show ((t i).val : ℝ) + r - R - (t i).val = -(R - r) by ring, abs_neg]
        refine le_trans ?_ (le_abs_self _); linarith
    calc |B i| * r ≤ |B i| * |((t i + (r : ZMod R)).val : ℝ) - ((t i).val : ℝ)| := by gcongr
      _ = |U (σ t) - U t| := by rw [e1, abs_mul]
      _ ≤ _ := by rw [add_comm]; exact abs_sub _ _
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin d → ZMod R))) => hdiff t
  rw [Finset.sum_add_distrib, Equiv.sum_comp σ fun t => |U t|, Finset.sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin] at hsum
  push_cast at hsum
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have h6 := abs_nonneg (B i)
  have h7 : (0 : ℝ) < (R : ℝ) ^ d := by positivity
  calc R * |B i| * (R : ℝ) ^ d ≤ 3 * r * |B i| * (R : ℝ) ^ d := by gcongr
    _ = 3 * ((R : ℝ) ^ d * (|B i| * r)) := by ring
    _ ≤ 3 * (∑ t, |U t| + ∑ t, |U t|) := by gcongr
    _ = _ := by ring

/-- The value at the corner. -/
theorem sob_corner (hR : 2 ≤ R) (A : ℝ) (B : Fin d → ℝ) :
    |A| ≤ (1 + 6 * d) * ((∑ t : Fin d → ZMod R, |A + ∑ j, B j * ((t j).val : ℝ)|) / (R : ℝ) ^ d) := by
  set av := (∑ t : Fin d → ZMod R, |A + ∑ j, B j * ((t j).val : ℝ)|) / (R : ℝ) ^ d with hav
  have hR' : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hs := fun i => sob_slope hR A B i
  have h1 : ∀ t : Fin d → ZMod R, |A| - 6 * d * av ≤ |A + ∑ j, B j * ((t j).val : ℝ)| := by
    intro t
    have h2 : |∑ j, B j * ((t j).val : ℝ)| ≤ 6 * d * av := by
      calc |∑ j, B j * ((t j).val : ℝ)| ≤ ∑ j, |B j * ((t j).val : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, 6 * av := by
            refine Finset.sum_le_sum fun j _ => le_trans ?_ (hs j)
            rw [abs_mul, mul_comm, Nat.abs_cast]
            gcongr
            exact (ZMod.val_lt (t j)).le
        _ = _ := by simp; ring
    have h3 := abs_sub (A + ∑ j, B j * ((t j).val : ℝ)) (∑ j, B j * ((t j).val : ℝ))
    rw [add_sub_cancel_right] at h3
    linarith
  have h2 := Finset.sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin d → ZMod R))) => h1 t
  rw [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h2
  push_cast at h2
  have h3 : |A| - 6 * d * av ≤ av := by
    rw [hav, le_div_iff₀ (by positivity), ← hav]; linarith
  linarith

end block

/-! ### Affine functions on `ℤ^d` -/

/-- `A + ∑ Bᵢ (n - a)ᵢ`. -/
def sob_aff (a : Fin d → ℤ) (A : ℝ) (B : Fin d → ℝ) (n : Fin d → ℤ) : ℝ := A + ∑ i, B i * ((n i : ℝ) - a i)

theorem sob_d_aff (a : Fin d → ℤ) (A : ℝ) (B : Fin d → ℝ) (e : Fin d × Bool) :
    sob_d e (sob_aff a A B) = fun _ => if e.2 then B e.1 else -B e.1 := by
  funext n
  simp only [sob_d, sob_aff, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single e.1]
  · simp only [Pi.add_apply, sob_st, Pi.single_eq_same]
    cases e.2 <;> simp <;> ring
  · intro j _ hj; simp [sob_st, hj]
  · simp

theorem sob_D_const (e : Fin d × Bool) (l : List (Fin d × Bool)) (c : ℝ) : sob_D (e :: l) (fun _ => c) = fun _ => 0 := by
  have h0 : ∀ l : List (Fin d × Bool), sob_D l (fun _ => (0 : ℝ)) = fun _ => 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      have : sob_d e (fun _ => (0 : ℝ)) = fun _ => 0 := by funext x; simp [sob_d]
      simp only [sob_D, this, ih]
  have : sob_d e (fun _ => c) = fun _ => 0 := by funext x; simp [sob_d]
  rw [sob_D, this, h0]

theorem sob_D_aff (a : Fin d → ℤ) (A : ℝ) (B : Fin d → ℝ) (e e' : Fin d × Bool) (l : List (Fin d × Bool)) :
    sob_D (e :: e' :: l) (sob_aff a A B) = fun _ => 0 := by
  rw [sob_D, sob_d_aff, sob_D_const]

/-! ### Lemma 5 -/

theorem sob_L1_le_Lq {S : Finset (norm_Site d M)} (hS : S.Nonempty) (h : ℝ≥0) {q : ℝ} (hq : 1 ≤ q)
    (φ : norm_Site d M → ℝ) : (∑ x ∈ S, |φ x / h|) / S.card ≤ sob_Lq S h q φ := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have := Real.arith_mean_le_rpow_mean S (fun _ => (S.card : ℝ)⁻¹) (fun x => |φ x / h|)
    (fun _ _ => by positivity) (by simp [hc.ne']) (fun _ _ => abs_nonneg _) hq
  rw [← Finset.mul_sum, ← Finset.mul_sum] at this
  rw [sob_Lq, div_eq_inv_mul, div_eq_inv_mul]; exact this

/-- **Lemma 5** (Sobolev bound). `b` is the block with corner `a` and side `R ≥ 2`, `Y` the cube of the blocks at
distance at most `k`, which does not wind around the torus. -/
theorem sob_lemma5 (d P k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (R : ℕ), 2 ≤ R → (2 * k + 2) * R ≤ M →
    ∀ (a : Fin d → ℤ) (h : ℝ≥0), h ≠ 0 → ∀ q : ℝ, 1 ≤ q → ∀ φ : norm_Site d M → ℝ,
      norm_PhiY h R P (sob_nb M a R k) φ
        ≤ C * (sob_Lq (sob_bl a R) h q φ + norm_PhiA h R P (sob_nb M a R k) (sob_ch (sob_sh a R k)) φ) := by
  set c : ℝ := k + 2 + 2 * P with hc
  set C₂ : ℝ := (1 + 6 * d) + c * (6 * d) with hC₂
  have hc0 : 0 < c := by positivity
  have hC0 := sob_C_pos P
  refine ⟨1 + sob_C P * C₂, by positivity, ?_⟩
  intro M _ R hR hM a h hh q hq φ
  have : NeZero R := ⟨by omega⟩
  have hR0 : 0 < R := by omega
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR0
  have hh' : (0 : ℝ) < h := by positivity
  have hRM : R ≤ M := le_trans (by nlinarith) hM
  set Y := sob_nb M a R k with hY
  set ch := (sob_ch (sob_sh a R k) : norm_Site d M → Fin d → ℝ) with hch
  set S := (sob_bl a R : Finset (norm_Site d M)) with hS
  have hcard : (S.card : ℝ) = (R : ℝ) ^ d := by rw [hS, sob_bl_card hRM]; push_cast; rfl
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]; rw [hS, sob_bl_card hRM]; positivity
  set L1 := (∑ x ∈ S, |φ x / h|) / S.card with hL1
  have hL1q : L1 ≤ sob_Lq S h q φ := sob_L1_le_Lq hSne h hq φ
  -- the main estimate for a competitor
  have key : ∀ s, norm_PhiA h R P Y ch φ < s → norm_PhiY h R P Y φ ≤ s + sob_C P * C₂ * (L1 + s) := by
    intro s hs
    have hs0 : 0 ≤ s := (apply_nonneg _ _).trans hs.le
    obtain ⟨w, ⟨α, β, hw⟩, hws⟩ := norm_inf_lt _ _ _ hs
    set A : ℝ := -α - ∑ i, β i * a i with hA
    set B : Fin d → ℝ := fun i => -β i with hB
    have hwn : ∀ n : Fin d → ℤ, (∀ i, sob_sh a R k i ≤ n i ∧ n i < sob_sh a R k i + ((2 * k + 1) * R : ℕ)) →
        w (sob_pi M n) = -sob_aff a A B n := by
      intro n hn
      rw [hw _ ⟨n, hn, rfl⟩, sob_aff]
      have e1 : ∀ i, ch (sob_pi M n) i = n i := fun i => by
        have h1 := hn i
        refine sob_ch_pi i h1.1 (h1.2.trans_le ?_)
        have : ((2 * k + 1) * R : ℕ) ≤ M := le_trans (by nlinarith) hM
        have : (((2 * k + 1) * R : ℕ) : ℤ) ≤ M := by exact_mod_cast this
        linarith
      simp only [e1, hA, hB, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
      ring
    -- the average of the affine part
    set av := (∑ t : Fin d → ZMod R, |A + ∑ j, B j * ((t j).val : ℝ)|) / (R : ℝ) ^ d with hav
    have hav1 : av ≤ h * (L1 + s) := by
      have h1 : ∀ t : Fin d → ZMod R, |A + ∑ j, B j * ((t j).val : ℝ)|
          ≤ h * |φ (sob_site M a t) / h| + h * s := by
        intro t
        have h2 := hwn (fun i => a i + ((t i).val : ℤ)) fun i => by
          have h3 := ZMod.val_lt (t i)
          have h4 : ((t i).val : ℤ) < R := by exact_mod_cast h3
          have h5 : (0 : ℤ) ≤ k * R := by positivity
          simp only [sob_sh]; push_cast; constructor <;> nlinarith
        have h3 := norm_abs_le_Phi (R := R) hh P (φ + w) (sob_site M a t)
        have h4 : A + ∑ j, B j * ((t j).val : ℝ) = φ (sob_site M a t) - (φ + w) (sob_site M a t) := by
          rw [Pi.add_apply, sob_site, h2, sob_aff]; push_cast; simp
        rw [h4, abs_div, abs_of_pos hh', mul_div_cancel₀ _ hh'.ne']
        refine (abs_sub _ _).trans ?_
        gcongr
        exact h3.trans (by gcongr)
      have h5 := Finset.sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin d → ZMod R))) => h1 t
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← sob_bl_sum hRM a (fun x => |φ x / h|), Finset.sum_const,
        nsmul_eq_mul, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h5
      push_cast at h5
      have h7 : (0 : ℝ) < (R : ℝ) ^ d := by positivity
      rw [hav, div_le_iff₀ h7, hL1, hcard]
      rw [← hS] at h5
      refine h5.trans (le_of_eq ?_)
      field_simp
    have hav0 : 0 ≤ av := by positivity
    have hslope := fun i => sob_slope hR A B i
    have hcorner := sob_corner hR A B
    rw [← hav] at hcorner
    -- the extension of the affine part
    set γ := C₂ * av with hγ
    obtain ⟨E, hE1, hE2⟩ := sob_ext (M := M) hR0 P (sob_sh a R k) ((2 * k + 1) * R) (by nlinarith)
      (sob_aff a A B) (γ := γ) (by positivity) (fun v hv x hx => by
        have hx' : ∀ i, |(x i : ℝ) - a i| ≤ c * R := fun i => by
          have h1 := hx i
          simp only [sob_sh] at h1
          have h2 : (2 * P : ℤ) ≤ 2 * P * R := by
            have : (1 : ℤ) ≤ R := by exact_mod_cast hR0
            nlinarith [Int.natCast_nonneg P]
          have h3 : |x i - a i| ≤ (k + 2 + 2 * P) * R := by
            rw [abs_le]; push_cast at h1; constructor <;> nlinarith
          rw [hc]; exact_mod_cast h3
        have hB' : ∀ i, |B i| ≤ γ * (R : ℝ)⁻¹ := fun i => by
          rw [← div_eq_mul_inv, le_div_iff₀ hR', mul_comm]
          refine (hslope i).trans ?_
          rw [hγ, hC₂]
          have hd : (1 : ℝ) ≤ d := by
            exact_mod_cast Fin.pos i
          have : (6 : ℝ) ≤ 1 + 6 * d + c * (6 * d) := by nlinarith [mul_nonneg hc0.le (by linarith : (0:ℝ) ≤ 6 * d)]
          exact mul_le_mul_of_nonneg_right this hav0
        match v with
        | [] =>
          simp only [sob_D, List.length_nil, pow_zero, inv_one, mul_one, sob_aff]
          calc |A + ∑ i, B i * ((x i : ℝ) - a i)| ≤ |A| + ∑ i, |B i * ((x i : ℝ) - a i)| :=
                (abs_add_le _ _).trans (by gcongr; exact Finset.abs_sum_le_sum_abs _ _)
            _ ≤ (1 + 6 * d) * av + ∑ _i : Fin d, c * (6 * av) := by
                refine add_le_add hcorner (Finset.sum_le_sum fun i _ => ?_)
                rw [abs_mul]
                calc |B i| * |(x i : ℝ) - a i| ≤ |B i| * (c * R) := by gcongr; exact hx' i
                  _ = c * (R * |B i|) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left (hslope i) hc0.le
            _ = γ := by simp [hγ, hC₂]; ring
        | [e] =>
          rw [sob_D, sob_d_aff]
          simp only [sob_D, List.length_singleton, pow_one]
          split_ifs
          · exact hB' _
          · rw [abs_neg]; exact hB' _
        | e :: e' :: l =>
          rw [sob_D_aff]; simp only [abs_zero]; positivity)
    have h1 : norm_PhiY h R P Y φ ≤ norm_Phi h R P (φ + (w + E)) := by
      refine norm_inf_le_add _ _ _ ?_
      rintro x ⟨n, hn, rfl⟩
      rw [Pi.add_apply, hwn n hn, hE1 n hn]; ring
    calc norm_PhiY h R P Y φ ≤ norm_Phi h R P (φ + (w + E)) := h1
      _ ≤ norm_Phi h R P (φ + w) + norm_Phi h R P E := by rw [← add_assoc]; exact map_add_le_add _ _ _
      _ ≤ s + sob_C P * γ / h := add_le_add hws.le (hE2 h hh)
      _ ≤ s + sob_C P * C₂ * (L1 + s) := by
          have : sob_C P * γ / h ≤ sob_C P * C₂ * (L1 + s) := by
            rw [div_le_iff₀ hh', hγ]
            calc sob_C P * (C₂ * av) ≤ sob_C P * (C₂ * (h * (L1 + s))) := by gcongr
              _ = _ := by ring
          linarith
  -- infimum
  set N := norm_PhiA h R P Y ch φ with hN
  have hcont : Filter.Tendsto (fun s : ℝ => s + sob_C P * C₂ * (L1 + s)) (nhdsWithin N (Set.Ioi N))
      (nhds (N + sob_C P * C₂ * (L1 + N))) := by
    have : Continuous fun s : ℝ => s + sob_C P * C₂ * (L1 + s) := by fun_prop
    exact (this.tendsto N).mono_left nhdsWithin_le_nhds
  have h2 := ge_of_tendsto hcont (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => key s hs)
  have hL0 : 0 ≤ L1 := by positivity
  have hN0 : 0 ≤ N := apply_nonneg _ _
  calc norm_PhiY h R P Y φ ≤ N + sob_C P * C₂ * (L1 + N) := h2
    _ ≤ (1 + sob_C P * C₂) * (L1 + N) := by nlinarith
    _ ≤ _ := by gcongr

end Rg
