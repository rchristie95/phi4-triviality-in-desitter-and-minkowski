import FixedCoupling.RgMom11

/-!
`notes/t3_covariance.md`, Section 4, proof of Lemma 7, the *reduction*: the seminorm of the field on a cube modulo affine
functions is bounded by differences of order `2, …, P + 4` only.

`mom_affine`: for a block of side `R` with corner `b`, `Y` in the cube `b + [-16R, 17R)⁴` (33 times the side) and `P ≥ 2`,
`‖ζ‖²_(l, Φ~(Y)) ≤ C l⁻² R⁻⁴ ∑_(2 ≤ q ≤ P+4) R^(2q) ∑_(x ∈ b*) |D^q ζ(x)|²`.
As in the text: subtract the affine function with the same value and first differences at one point of the block, sum
second differences along paths, use Lemma 2.

Differences from the text: a torus of side `M ≥ (40 + 4P) R` (the text only says "`ℤ⁴` or the torus"), and the affine
functions are those of the coordinates `mom_ch b x = x - b ∈ (-M/2, M/2]⁴`. The text writes "all quantities of order at most
`p` are bounded by those of order 2 to `p`"; since the supremum of the second differences is then estimated by the
Sobolev bound of Lemma 2, orders up to `p + 4` occur, as in its formula.
-/

open Finset
open scoped NNReal ContDiff

namespace Rg

section
variable {M : ℕ} [NeZero M]

/-- The coordinates around `b`. -/
noncomputable def mom_ch (b x : norm_Site 4 M) (i : Fin 4) : ℝ := ((x i - b i).valMinAbs : ℝ)

lemma mom_ch_eq (b : norm_Site 4 M) (k : Fin 4 → ℤ) (hk : ∀ i, 2 * |k i| < M) (i : Fin 4) :
    mom_ch b (b + mom_pr M k) i = k i := by
  have e1 : (b + mom_pr M k) i - b i = (k i : ZMod M) := by
    rw [Pi.add_apply, mom_pr_apply, add_sub_cancel_left]
  have h3 := mom_vma_le ((b + mom_pr M k) i - b i)
  have h4 := hk i
  rcases mom_vma _ e1 with h | h
  · rw [mom_ch, h]
  · omega

/-! ### Differences of affine functions -/

lemma mom_zero_D (b : norm_Site 4 M) (l : List (Fin 4 × Bool)) (u : norm_Site 4 M → ℝ) (B : ℤ)
    (h : ∀ k : Fin 4 → ℤ, (∀ i, |k i| ≤ B + l.length) → u (b + mom_pr M k) = 0) (k : Fin 4 → ℤ)
    (hk : ∀ i, |k i| ≤ B) : mom_D l u (b + mom_pr M k) = 0 := by
  induction l generalizing B k with
  | nil => exact h k (by simpa using hk)
  | cons e l ih =>
    have h' : ∀ k : Fin 4 → ℤ, (∀ i, |k i| ≤ (B + 1) + l.length) → u (b + mom_pr M k) = 0 := fun k hk =>
      h k fun i => (hk i).trans (by rw [List.length_cons]; push_cast; linarith)
    rw [mom_D_cons, mom_diff_apply, add_assoc, ← map_add, ih (B + 1) h' _ fun i => ?_,
      ih (B + 1) h' _ fun i => (hk i).trans (by linarith), sub_zero]
    rw [Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hk i) (mom_st_le e i))

lemma mom_aff_D (b : norm_Site 4 M) (l : List (Fin 4 × Bool)) (hl : 2 ≤ l.length) (u : norm_Site 4 M → ℝ)
    (α : ℝ) (β : Fin 4 → ℝ) (B : ℤ)
    (h : ∀ k : Fin 4 → ℤ, (∀ i, |k i| ≤ B + l.length) → u (b + mom_pr M k) = α + ∑ i, β i * k i)
    (k : Fin 4 → ℤ) (hk : ∀ i, |k i| ≤ B) : mom_D l u (b + mom_pr M k) = 0 := by
  obtain ⟨e, e', l', rfl⟩ : ∃ e e' l', l = e :: e' :: l' := by
    rcases l with _ | ⟨e, _ | ⟨e', l'⟩⟩
    · simp at hl
    · simp at hl
    · exact ⟨e, e', l', rfl⟩
  rw [← mom_D_diff, ← mom_D_diff]
  refine mom_zero_D b l' _ B (fun k hk => ?_) k hk
  simp only [List.length_cons] at h
  push_cast at h
  have e1 : ∀ k e'', (k + mom_st e'' : Fin 4 → ℤ) = fun i => k i + mom_st e'' i := fun k e'' => rfl
  have hs := fun (e'' : Fin 4 × Bool) i => mom_st_le e'' i
  simp only [mom_diff_apply, add_assoc, ← map_add]
  rw [h, h, h, h]
  · simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]; ring
  · intro i; linarith [hk i]
  all_goals
    intro i
    simp only [Pi.add_apply]
  · linarith [hk i, hs e i, abs_add_le (k i) (mom_st e i)]
  · linarith [hk i, hs e' i, abs_add_le (k i) (mom_st e' i)]
  · linarith [hk i, hs e i, hs e' i, abs_add_le (k i) (mom_st e' i + mom_st e i),
      abs_add_le (mom_st e' i) (mom_st e i), abs_add_le (k i) (mom_st e i + mom_st e' i),
      abs_add_le (mom_st e i) (mom_st e' i)]

/-! ### Paths -/

lemma mom_path1 (g : ℤ → ℝ) {A : ℤ} {s : ℝ} (hg : ∀ k, |k| ≤ A → |k + 1| ≤ A → |g (k + 1) - g k| ≤ s) (hs : 0 ≤ s)
    (m : ℕ) (hm : (m:ℤ) ≤ A) : |g m - g 0| ≤ m * s ∧ |g (-m) - g 0| ≤ m * s := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast at hm ⊢
    obtain ⟨h1, h2⟩ := ih (by linarith)
    have hm0 : (0:ℤ) ≤ m := Int.natCast_nonneg m
    have h3 := hg m (by rw [abs_of_nonneg hm0]; linarith) (by rw [abs_of_nonneg (by linarith)]; linarith)
    have h4 := hg (-(m + 1)) (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith) (by
      rw [show -((m:ℤ) + 1) + 1 = -m by ring, abs_neg, abs_of_nonneg hm0]; linarith)
    rw [show -((m:ℤ) + 1) + 1 = -m by ring] at h4
    constructor
    · have := abs_add_le (g (m + 1) - g m) (g m - g 0)
      rw [show g (m + 1) - g m + (g m - g 0) = g (m + 1) - g 0 by ring] at this
      linarith
    · have := abs_add_le (g (-(m + 1)) - g (-m)) (g (-m) - g 0)
      rw [show g (-(m + 1)) - g (-m) + (g (-m) - g 0) = g (-(m + 1)) - g 0 by ring] at this
      rw [abs_sub_comm] at h4
      linarith

/-- A function whose first differences are at most `s` in a cube around `b`. -/
lemma mom_path (b : norm_Site 4 M) (F : norm_Site 4 M → ℝ) {A : ℤ} {s : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A)
    (h : ∀ k : Fin 4 → ℤ, (∀ i, |k i| ≤ A) → ∀ i, |norm_diff (i, true) F (b + mom_pr M k)| ≤ s)
    (k : Fin 4 → ℤ) (hk : ∀ i, |k i| ≤ A) : |F (b + mom_pr M k) - F b| ≤ 4 * A * s := by
  -- change one coordinate
  have h1 : ∀ (k : Fin 4 → ℤ), (∀ i, |k i| ≤ A) → ∀ i,
      |F (b + mom_pr M k) - F (b + mom_pr M (Function.update k i 0))| ≤ A * s := by
    intro k hk i
    set g : ℤ → ℝ := fun m => F (b + mom_pr M (Function.update k i m)) with hg
    have hg1 : ∀ m, |m| ≤ A → |m + 1| ≤ A → |g (m + 1) - g m| ≤ s := fun m hm _ => by
      have h2 := h (Function.update k i m) (fun j => by
        by_cases hj : j = i
        · subst hj; simpa using hm
        · simpa [hj] using hk j) i
      rw [mom_diff_apply, add_assoc, ← map_add] at h2
      have : Function.update k i m + mom_st (i, true) = Function.update k i (m + 1) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [mom_st]
        · simp [mom_st, hj]
      rwa [this] at h2
    have h3 := mom_path1 g hg1 hs (k i).natAbs (by rw [Int.natCast_natAbs]; exact hk i)
    have h4 : g (k i) = F (b + mom_pr M k) := by simp [hg]
    have h5 : (((k i).natAbs : ℕ) : ℝ) * s ≤ A * s := by
      gcongr
      have h8 : (((k i).natAbs : ℕ) : ℤ) ≤ A := by rw [← Int.abs_eq_natAbs]; exact hk i
      have h9 : ((((k i).natAbs : ℕ) : ℤ) : ℝ) ≤ (A : ℝ) := Int.cast_le.2 h8
      rwa [Int.cast_natCast] at h9
    rw [← h4]
    rcases Int.natAbs_eq (k i) with h6 | h6
    · rw [h6]; exact h3.1.trans h5
    · rw [h6]; exact h3.2.trans h5
  have hu : ∀ (k : Fin 4 → ℤ) (i : Fin 4), (∀ j, |k j| ≤ A) → ∀ j, |Function.update k i 0 j| ≤ A := by
    intro k i hk j
    by_cases hj : j = i
    · subst hj; simpa using hA
    · simpa [hj] using hk j
  set k1 := Function.update k 0 0 with hk1
  set k2 := Function.update k1 1 0 with hk2
  set k3 := Function.update k2 2 0 with hk3
  have a1 := h1 k hk 0
  have a2 := h1 k1 (hu k 0 hk) 1
  have a3 := h1 k2 (hu k1 1 (hu k 0 hk)) 2
  have a4 := h1 k3 (hu k2 2 (hu k1 1 (hu k 0 hk))) 3
  have e : Function.update k3 3 0 = 0 := by
    ext j; fin_cases j <;> simp [hk1, hk2, hk3, Function.update]
  rw [e, map_zero, add_zero] at a4
  rw [← hk1] at a1; rw [← hk2] at a2; rw [← hk3] at a3
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-! ### The Sobolev bound with the orders from 2 -/

/-- The sum of the differences of order `2, …, Q`. -/
noncomputable def mom_S2 (R Q : ℕ) (T : Finset (norm_Site 4 M)) (f : norm_Site 4 M → ℝ) : ℝ :=
  ∑ w : mom_W Q, if 2 ≤ (w.1 : ℕ) then ∑ x ∈ T, ((R:ℝ) ^ (w.1 : ℕ) * norm_diffs w.2 f x) ^ 2 else 0

omit [NeZero M] in
lemma mom_S2_nonneg (R Q : ℕ) (T : Finset (norm_Site 4 M)) (f : norm_Site 4 M → ℝ) : 0 ≤ mom_S2 R Q T f :=
  Finset.sum_nonneg fun w _ => by split_ifs <;> positivity

lemma mom_S2_ge {R Q : ℕ} (T : Finset (norm_Site 4 M)) (f : norm_Site 4 M → ℝ) (l : List (Fin 4 × Bool))
    (hl : 2 ≤ l.length) (hlQ : l.length ≤ Q) :
    ∑ x ∈ T, ((R:ℝ) ^ l.length * mom_D l f x) ^ 2 ≤ mom_S2 R Q T f := by
  have h1 := Finset.single_le_sum (f := fun w : mom_W Q => if 2 ≤ (w.1 : ℕ) then
    ∑ x ∈ T, ((R:ℝ) ^ (w.1 : ℕ) * norm_diffs w.2 f x) ^ 2 else 0)
    (fun w _ => by split_ifs <;> positivity)
    (Finset.mem_univ (⟨⟨l.length, Nat.lt_succ_of_le hlQ⟩, l.get⟩ : mom_W Q))
  refine le_trans (le_of_eq ?_) h1
  simp only [hl, ite_true, mom_diffs_eq, List.ofFn_get]

/-- The pointwise bound of the differences of order at least 2. -/
lemma mom_sob' {R P : ℕ} (hRM : R ≤ M) (f : norm_Site 4 M → ℝ) (l : List (Fin 4 × Bool))
    (hl : 2 ≤ l.length) (hlP : l.length ≤ P) {z x : norm_Site 4 M} (hx : x ∈ mom_box z 0 R)
    {T : Finset (norm_Site 4 M)} (hT : mom_box z 0 R ⊆ T) :
    ((R:ℝ) ^ l.length * mom_D l f x) ^ 2 ≤ 256 * ((R:ℝ) ^ 4)⁻¹ * (mom_nW 4 * mom_S2 R (P + 4) T f) := by
  have h1 := mom_sob (Q := 4) hRM ((R:ℝ) ^ l.length • mom_D l f) [] (by simp) hx hT
  simp only [List.length_nil, mul_zero, pow_zero, one_mul, mom_D_nil, Pi.smul_apply, smul_eq_mul] at h1
  refine h1.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mom_S_eq]
  refine (Finset.sum_le_card_nsmul _ _ (mom_S2 R (P + 4) T f) fun w _ => ?_).trans (le_of_eq ?_)
  · have h2 := mom_S2_ge (R := R) (Q := P + 4) T f (List.ofFn w.2 ++ l) (by simp; omega) (by
      have := w.1.2; simp; omega)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h2
    rw [mom_diffs_eq, map_smul, mom_D_append, List.length_append, List.length_ofFn, pow_add, Pi.smul_apply,
      smul_eq_mul, mul_assoc]
  · rw [Finset.card_univ, nsmul_eq_mul, mom_nW]

end

/-! ### From pointwise bounds to the norm -/

/-- The part of the proof of Lemma 2 that does not depend on how the pointwise bounds are obtained. -/
lemma mom_phi_pt (P : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (R : ℕ) (l : ℝ≥0), 0 < R → l ≠ 0 →
    36 * R + 2 * P ≤ M → ∀ b : norm_Site 4 M, ∀ Y : Set (norm_Site 4 M), Y ⊆ mom_box b (-16 * R) (17 * R) →
    ∀ (g : norm_Site 4 M → ℝ) (K : ℝ), 0 ≤ K → (∀ w : List (Fin 4 × Bool), w.length ≤ P →
      ∀ y ∈ mom_box b (((-(17 + P) : ℤ)) * R) ((18 + P : ℤ) * R), |mom_D w g y| ≤ K * (R:ℝ)⁻¹ ^ w.length) →
    norm_PhiY l R P Y g ≤ (l:ℝ)⁻¹ * (C * K) := by
  obtain ⟨A, hA0, hA⟩ := mom_chi_cl P 1 4
  refine ⟨2 ^ P * A, by positivity, fun M _ R l hR hl hM b Y hY g K hK0 hg => ?_⟩
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hR1 : (1:ℤ) ≤ R := by exact_mod_cast hR
  have hl' : (0:ℝ) < l := by positivity
  have hcl := hA M R hR hM {b} (by simp)
  have h1 : ∀ w : List (Fin 4 × Bool), w.length ≤ P → ∀ x,
      |mom_D w (mom_chi R {b} * g) x| ≤ 2 ^ w.length * (A * K) * (R:ℝ)⁻¹ ^ w.length := by
    intro w hw
    refine mom_leib w (mom_chi R {b}) g (R:ℝ)⁻¹ (A * K) fun l₁ l₂ h12 y => ?_
    by_cases h0 : mom_D l₁ (mom_chi R {b}) y = 0
    · rw [h0, abs_zero, zero_mul]; positivity
    obtain ⟨k, hk, hu⟩ := mom_D_supp l₁ _ y h0
    obtain ⟨b', hb, hx⟩ := mom_chi_supp hR hu
    rw [Finset.mem_singleton] at hb; subst hb
    set y' := y + mom_pr M (mom_sh l₁) with hy'
    have h2 : y' ∈ mom_box b' (((-(17 + P) : ℤ)) * R) ((18 + P : ℤ) * R) := by
      obtain ⟨k', hk', e⟩ := mom_mem_box.1 hx
      refine mom_mem_box.2 ⟨k' + k, fun i => ?_, by rw [map_add, ← add_assoc, ← e, sub_add_cancel]⟩
      have a1 := hk' i
      have a2 := abs_le.1 (hk i)
      have a3 : (l₁.length : ℤ) ≤ P := by exact_mod_cast (by omega : l₁.length ≤ P)
      have a4 : (P:ℤ) ≤ P * R := le_mul_of_one_le_right (by positivity) hR1
      rw [Pi.add_apply]
      constructor <;> nlinarith
    refine (mul_le_mul (hcl l₁ (by omega) y) (hg l₂ (by omega) y' h2) (abs_nonneg _) (by positivity)).trans
      (le_of_eq ?_)
    rw [pow_add]; ring
  have h2 : norm_Phi l R P (mom_chi R {b} * g) ≤ (l:ℝ)⁻¹ * (2 ^ P * A * K) := by
    refine (norm_Phi_le_iff hl _ (by positivity)).2 fun q hq w x => ?_
    rw [mom_diffs_eq]
    have := h1 (List.ofFn w) (by simpa using hq) x
    rw [List.length_ofFn] at this
    have h3 : (2:ℝ) ^ q ≤ 2 ^ P := pow_le_pow_right₀ (by norm_num) hq
    calc ((R : ℝ≥0) : ℝ) ^ q * |mom_D (List.ofFn w) (mom_chi R {b} * g) x|
        ≤ (R:ℝ) ^ q * (2 ^ q * (A * K) * (R:ℝ)⁻¹ ^ q) := by
          rw [NNReal.coe_natCast]; gcongr
      _ = 2 ^ q * (A * K) := by rw [inv_pow]; field_simp
      _ ≤ 2 ^ P * (A * K) := by gcongr
      _ = _ := by field_simp
  refine le_trans ?_ h2
  have h4 : mom_chi R {b} * g - g ∈ norm_van Y := fun x hx => by
    rw [Pi.sub_apply, Pi.mul_apply, mom_chi_one hR (by omega) (Finset.mem_singleton_self b) (hY hx), one_mul, sub_self]
  have := norm_inf_le_add (norm_Phi l R P) (norm_van Y) g h4
  rwa [add_sub_cancel] at this

/-- **The reduction modulo affine functions.** -/
theorem mom_affine {P : ℕ} (hP : 2 ≤ P) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (R : ℕ) (l : ℝ≥0), 0 < R → l ≠ 0 →
    (40 + 4 * P) * R ≤ M → ∀ b : norm_Site 4 M, ∀ Y : Set (norm_Site 4 M), Y ⊆ mom_box b (-16 * R) (17 * R) →
    ∀ f : norm_Site 4 M → ℝ, norm_PhiA l R P Y (mom_ch b) f ^ 2 ≤
      C * (((l:ℝ) ^ 2)⁻¹ * ((R:ℝ) ^ 4)⁻¹ * mom_S2 R (P + 4) (mom_star P R b) f) := by
  obtain ⟨C, hC0, hC⟩ := mom_phi_pt P
  set c : ℝ := 16 * (19 + P) ^ 2 with hc
  have hc1 : (1:ℝ) ≤ c := by rw [hc]; nlinarith [(Nat.cast_nonneg P : (0:ℝ) ≤ P)]
  refine ⟨(C * c) ^ 2 * (256 * mom_nW 4), by positivity, fun M _ R l hR hl hM b Y hY f => ?_⟩
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hR1 : (1:ℤ) ≤ R := by exact_mod_cast hR
  have hl' : (0:ℝ) < l := by positivity
  have hP0 : (0:ℤ) ≤ P := Int.natCast_nonneg P
  have hMZ : (40 + 4 * P) * (R:ℤ) ≤ M := by exact_mod_cast hM
  have hPR : (P:ℤ) ≤ P * R := le_mul_of_one_le_right (by positivity) hR1
  set S := mom_S2 R (P + 4) (mom_star P R b) f with hS
  have hS0 : 0 ≤ S := mom_S2_nonneg _ _ _ _
  set K₀ := √(256 * ((R:ℝ) ^ 4)⁻¹ * (mom_nW 4 * S)) with hK₀
  have hK0 : 0 ≤ K₀ := Real.sqrt_nonneg _
  -- the cube of points `b + k`, `|k| ≤ A`
  set A : ℤ := (19 + P) * R with hA
  have hA0 : 0 ≤ A := by positivity
  have hAR : (A:ℝ) = (19 + P) * R := by rw [hA]; push_cast; ring
  have h2 : ∀ w : List (Fin 4 × Bool), 2 ≤ w.length → w.length ≤ P → ∀ k : Fin 4 → ℤ, (∀ i, |k i| ≤ A) →
      |mom_D w f (b + mom_pr M k)| ≤ K₀ * (R:ℝ)⁻¹ ^ w.length := by
    intro w hw hwP k hk
    have hx : b + mom_pr M k ∈ mom_box b (((-(19 + P) : ℤ)) * R) ((20 + P : ℤ) * R) := by
      refine mom_mem_box.2 ⟨k, fun i => ?_, rfl⟩
      have := abs_le.1 (hk i)
      rw [hA] at this
      constructor <;> nlinarith
    obtain ⟨z', hz1, hz2⟩ := mom_box_block hR hx
    have h3 : mom_box z' 0 R ⊆ mom_star P R b := by
      refine hz2.trans (mom_box_mono b ?_ ?_) <;> nlinarith
    have h4 := mom_sob' (P := P) (by nlinarith) f w hw hwP hz1 h3
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), hK₀]
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) h4)
    rw [mul_pow, sq_abs]; ring
  -- the affine function
  set β : Fin 4 → ℝ := fun i => norm_diff (i, true) f b with hβ
  set u : norm_Site 4 M → ℝ := fun x => f b + ∑ i, β i * mom_ch b x i with hu
  have hub : ∀ k : Fin 4 → ℤ, (∀ i, |k i| ≤ A + P) → u (b + mom_pr M k) = f b + ∑ i, β i * k i := by
    intro k hk
    simp only [hu]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mom_ch_eq b k fun i => by have := hk i; rw [hA] at this; nlinarith]
  set g := f - u with hg
  have hg2 : ∀ w : List (Fin 4 × Bool), 2 ≤ w.length → w.length ≤ P → ∀ k : Fin 4 → ℤ, (∀ i, |k i| ≤ A) →
      |mom_D w g (b + mom_pr M k)| ≤ K₀ * (R:ℝ)⁻¹ ^ w.length := by
    intro w hw hwP k hk
    rw [hg, map_sub, Pi.sub_apply, mom_aff_D b w hw u (f b) β A (fun k hk => hub k fun i => (hk i).trans (by
      have : (w.length : ℤ) ≤ P := by exact_mod_cast hwP
      linarith)) k hk, sub_zero]
    exact h2 w hw hwP k hk
  have hdu : ∀ (i : Fin 4) (k : Fin 4 → ℤ), (∀ j, |k j| ≤ A) → norm_diff (i, true) u (b + mom_pr M k) = β i := by
    intro i k hk
    rw [mom_diff_apply, add_assoc, ← map_add, hub _ fun j => ?_, hub _ fun j => by linarith [hk j]]
    · simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
      have : ∑ j, β j * ((mom_st (i, true) j : ℤ) : ℝ) = β i := by
        rw [Finset.sum_eq_single i]
        · simp [mom_st]
        · intro j _ hj; simp [mom_st, hj]
        · simp
      rw [this]; ring
    · have h3 := abs_add_le (k j) (mom_st (i, true) j)
      have h4 := mom_st_le (i, true) j
      have h5 : (2:ℤ) ≤ P := by exact_mod_cast hP
      rw [Pi.add_apply]; linarith [hk j]
  have hb0 : b = b + mom_pr M 0 := by rw [map_zero, add_zero]
  -- first differences
  have hg1 : ∀ (i : Fin 4) (k : Fin 4 → ℤ), (∀ j, |k j| ≤ A) →
      |norm_diff (i, true) g (b + mom_pr M k)| ≤ 4 * (19 + P) * K₀ * (R:ℝ)⁻¹ := by
    intro i k hk
    have h3 := mom_path b (norm_diff (i, true) g) (A := A) (s := K₀ * (R:ℝ)⁻¹ ^ 2) (by positivity) hA0
      (fun k hk j => hg2 [(j, true), (i, true)] (by simp) (by simpa using hP) k hk) k hk
    have h4 : norm_diff (i, true) g b = 0 := by
      rw [hg, map_sub, Pi.sub_apply]
      have := hdu i 0 (by simpa using hA0)
      rw [map_zero, add_zero] at this
      rw [this, sub_self]
    rw [h4, sub_zero, hAR] at h3
    refine h3.trans (le_of_eq ?_)
    field_simp
  -- values
  have hg0 : ∀ k : Fin 4 → ℤ, (∀ j, |k j| ≤ A) → |g (b + mom_pr M k)| ≤ c * K₀ := by
    intro k hk
    have h3 := mom_path b g (A := A) (s := 4 * (19 + P) * K₀ * (R:ℝ)⁻¹) (by positivity) hA0
      (fun k hk j => hg1 j k hk) k hk
    have h4 : g b = 0 := by
      have := hub 0 (fun i => by simp; linarith)
      rw [map_zero, add_zero] at this
      rw [hg, Pi.sub_apply, this]; simp
    rw [h4, sub_zero, hAR] at h3
    refine h3.trans (le_of_eq ?_)
    rw [hc]; field_simp; ring
  have hall : ∀ w : List (Fin 4 × Bool), w.length ≤ P →
      ∀ y ∈ mom_box b (((-(17 + P) : ℤ)) * R) ((18 + P : ℤ) * R), |mom_D w g y| ≤ c * K₀ * (R:ℝ)⁻¹ ^ w.length := by
    intro w hw y hy
    obtain ⟨k, hk, rfl⟩ := mom_mem_box.1 hy
    have hk' : ∀ i, |k i| ≤ A - 1 := fun i => by
      have := hk i
      rw [hA, abs_le]; constructor <;> nlinarith
    have hkA : ∀ i, |k i| ≤ A := fun i => (hk' i).trans (by linarith)
    rcases Nat.lt_or_ge w.length 2 with h3 | h3
    · rcases w with _ | ⟨⟨i, s⟩, _ | ⟨e', w⟩⟩
      · simpa using hg0 k hkA
      · have h4 : (4 * (19 + P) : ℝ) ≤ c := by rw [hc]; nlinarith [(Nat.cast_nonneg P : (0:ℝ) ≤ P)]
        have h5 : 4 * (19 + P) * K₀ * (R:ℝ)⁻¹ ≤ c * K₀ * (R:ℝ)⁻¹ := by gcongr
        simp only [List.length_cons, List.length_nil, zero_add, pow_one, mom_D_cons, mom_D_nil]
        cases s with
        | true => exact (hg1 i k hkA).trans h5
        | false =>
          have h6 := hg1 i (k + mom_st (i, false)) (fun j => by
            rw [Pi.add_apply]
            linarith [abs_add_le (k j) (mom_st (i, false) j), mom_st_le (i, false) j, hk' j])
          rw [mom_diff_apply, add_assoc, ← map_add] at h6
          have h7 : k + mom_st (i, false) + mom_st (i, true) = k := by
            ext j; by_cases hj : j = i
            · subst hj; simp [mom_st]
            · simp [mom_st, hj]
          rw [h7, abs_sub_comm] at h6
          rw [mom_diff_apply, add_assoc, ← map_add]
          exact h6.trans h5
      · simp at h3
    · refine (hg2 w h3 hw k hkA).trans ?_
      gcongr
      exact le_mul_of_one_le_left hK0 hc1
  have hfin := hC M R l hR hl (by nlinarith) b Y hY g (c * K₀) (by positivity) hall
  have h6 : norm_PhiA l R P Y (mom_ch b) f ≤ norm_PhiY l R P Y g := by
    rw [norm_PhiA_eq]
    have h7 : -u ∈ norm_aff Y (mom_ch b) := (norm_aff Y (mom_ch b)).neg_mem ⟨f b, β, fun x _ => rfl⟩
    have := norm_inf_le_add (norm_PhiY l R P Y) (norm_aff Y (mom_ch b)) f h7
    rwa [← sub_eq_add_neg] at this
  refine (pow_le_pow_left₀ (apply_nonneg _ _) (h6.trans hfin) 2).trans (le_of_eq ?_)
  have h7 : K₀ ^ 2 = 256 * ((R:ℝ) ^ 4)⁻¹ * (mom_nW 4 * S) := Real.sq_sqrt (by positivity)
  rw [show (l:ℝ)⁻¹ * (C * (c * K₀)) = (l:ℝ)⁻¹ * (C * c) * K₀ by ring, mul_pow, h7, mul_pow, inv_pow]; ring

end Rg
