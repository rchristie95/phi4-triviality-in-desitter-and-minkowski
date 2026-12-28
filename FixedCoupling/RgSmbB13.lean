import FixedCoupling.RgSmbB9
/-!
# P5, part 13: an odd number of local letters against `X^{2m+1}`: `smb_pr`

All letters are normalised (`GGk ≤ 1`). `|⟨∏ letters · X^{2m+1} Θ⟩| ≤ c (∑ K(letter, X) + √P)`.
-/
open MeasureTheory Filter Topology Finset
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- Newman's inequality at one spacing. -/
def smb_New (F : sm_Fam) (a t : ℝ) : Prop := ∀ (n : ℕ) (h : Fin n → F.Site a → ℝ), |∫ χ, ∏ i, ∑ x, h i x * χ x ∂F.law a t| ≤ sm_W fun i j => F.GGk a t (h i) (h j)

lemma smb_cs1 (B : sm_Base F) (r0 : 0 ≤ F.ra a) (hD : (F.DD a).PosSemidef) {h h' : F.Site a → ℝ} (h1 : F.GGk a t h h ≤ 1) (h2 : F.GGk a t h' h' ≤ 1) : F.GGk a t h h' ≤ 1 :=
  (smb_GGk_cs B r0 hD h h').trans (mul_le_one₀ (Real.sqrt_le_one.2 h1) (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 h2))

lemma smb_new_even (B : sm_Base F) (r0 : 0 ≤ F.ra a) (hD : (F.DD a).PosSemidef) (H : smb_New F a t) {n : ℕ} {h : Fin n → F.Site a → ℝ} (h1 : ∀ i, F.GGk a t (h i) (h i) ≤ 1) :
    ∫ χ, (∏ i, ∑ x, h i x * χ x) ^ 2 ∂F.law a t ≤ ((n + n - 1)‼ : ℝ) := by
  have e : ∀ χ : F.Fld a, (∏ i, ∑ x, h i x * χ x) ^ 2 = ∏ i, ∑ x, (Fin.append h h i) x * χ x := fun χ => by
    rw [Fin.prod_univ_add]; simp only [Fin.append_left, Fin.append_right, sq]
  simp only [e]
  refine (le_abs_self _).trans ((H _ _).trans ?_)
  have h2 : ∀ i, F.GGk a t (Fin.append h h i) (Fin.append h h i) ≤ 1 := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact h1 i
    · rw [Fin.append_right]; exact h1 i
  unfold sm_W
  refine (nw_W_le (M := 1) (fun e => ?_) fun i _ j _ _ => ?_).trans ?_
  · induction e using Sym2.ind with | _ i j => exact le_max_of_le_left (smb_GGk_nn B r0 _ _)
  · exact max_le (smb_cs1 B r0 hD (h2 i) (h2 j)) (smb_cs1 B r0 hD (h2 j) (h2 i))
  · rw [ite_eq_left (by rw [card_univ, Fintype.card_fin]; exact ⟨n, rfl⟩), one_pow, mul_one, card_univ, Fintype.card_fin]

lemma smb_new_odd (B : sm_Base F) (r0 : 0 ≤ F.ra a) (hD : (F.DD a).PosSemidef) (H : smb_New F a t) {n D : ℕ} (hn : Odd n) (hD' : Odd D) {h : Fin n → F.Site a → ℝ} {hX : F.Site a → ℝ} (h1 : ∀ i, F.GGk a t (h i) (h i) ≤ 1)
    (hX1 : F.GGk a t hX hX ≤ 1) {κ : ℝ} (κ0 : 0 ≤ κ) (hκ : ∀ i, F.GGk a t (h i) hX ≤ κ) :
    |∫ χ, (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D ∂F.law a t| ≤ ((n + D - 1)‼ : ℝ) * κ := by
  classical
  set f : Fin (n + D) → F.Site a → ℝ := Fin.append h fun _ => hX with hf
  have e : ∀ χ : F.Fld a, (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D = ∏ i, ∑ x, f i x * χ x := fun χ => by
    rw [Fin.prod_univ_add]; simp only [hf, Fin.append_left, Fin.append_right, prod_const, card_univ, Fintype.card_fin]
  simp only [e]
  refine (H _ _).trans ?_
  have fl : ∀ i : Fin (n + D), (i : ℕ) < n → ∃ j, f i = h j := fun i hi => ⟨⟨i, hi⟩, by
    have : f i = f (Fin.castAdd D ⟨i, hi⟩) := rfl
    rw [this, hf, Fin.append_left]⟩
  have fr : ∀ i : Fin (n + D), ¬ (i : ℕ) < n → f i = hX := fun i hi => by
    have : f i = f (Fin.natAdd n ⟨i - n, by omega⟩) := congrArg f (Fin.ext (by simp; omega))
    rw [this, hf, Fin.append_right]
  have h2 : ∀ i, F.GGk a t (f i) (f i) ≤ 1 := fun i => by
    by_cases hi : (i : ℕ) < n
    · obtain ⟨j, hj⟩ := fl i hi; rw [hj]; exact h1 j
    · rw [fr i hi]; exact hX1
  have h3 : ∀ i j, max (F.GGk a t (f i) (f j)) (F.GGk a t (f j) (f i)) ≤ 1 := fun i j => max_le (smb_cs1 B r0 hD (h2 i) (h2 j)) (smb_cs1 B r0 hD (h2 j) (h2 i))
  unfold sm_W
  refine (nw_W_cross (α := 1) (β := 1) (m := min 1 κ) (fun e => ?_) zero_le_one zero_le_one (le_min zero_le_one κ0) (by simp) (fun i : Fin (n + D) => (i : ℕ) < n) (fun i j _ _ => ?_) (fun i j _ _ => ?_) (fun i j hi hj => ?_) univ).trans ?_
  · induction e using Sym2.ind with | _ i j => exact le_max_of_le_left (smb_GGk_nn B r0 _ _)
  · rw [one_pow]; exact h3 i j
  · rw [one_pow]; exact h3 i j
  · refine le_min (h3 i j) ?_
    obtain ⟨i', hi'⟩ := fl i hi
    change max (F.GGk a t (f i) (f j)) (F.GGk a t (f j) (f i)) ≤ κ
    rw [hi', fr j hj, smb_GGk_symm hD hX (h i'), max_self]; exact hκ i'
  · have c1 : #{i : Fin (n + D) | (i : ℕ) < n} = n := by
      rw [card_filter, Fin.sum_univ_add]; simp
    have c2 : #{i : Fin (n + D) | ¬ (i : ℕ) < n} = D := by
      rw [card_filter, Fin.sum_univ_add]; simp
    rw [c1, c2, card_univ, Fintype.card_fin]
    unfold nw_k
    rw [if_neg (by rintro ⟨h, _⟩; exact (Nat.not_even_iff_odd.2 hn) h), ite_eq_left ⟨hn, hD'⟩]
    simp only [one_pow, mul_one]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)

/-- The constant of the pairings. -/
noncomputable def smb_c9 (D : ℕ) : ℝ := 1 + ∑ n ∈ range 6, (((n + D - 1)‼ : ℝ) + √((n + D + (n + D) - 1)‼ : ℝ))
lemma smb_c9_1 (D : ℕ) : 1 ≤ smb_c9 D := le_add_of_nonneg_right (sum_nonneg fun n _ => by positivity)
lemma smb_c9_le {n : ℕ} (hn : n < 6) (D : ℕ) : ((n + D - 1)‼ : ℝ) ≤ smb_c9 D ∧ √((n + D + (n + D) - 1)‼ : ℝ) ≤ smb_c9 D := by
  have h := single_le_sum (f := fun n => ((n + D - 1)‼ : ℝ) + √((n + D + (n + D) - 1)‼ : ℝ)) (fun n _ => by positivity) (mem_range.2 hn)
  have h1 : (0 : ℝ) ≤ ((n + D - 1)‼ : ℝ) := by positivity
  have h2 := Real.sqrt_nonneg ((n + D + (n + D) - 1)‼ : ℝ)
  unfold smb_c9; constructor <;> linarith

/-- The second moment of a product of letters, on a small set. -/
lemma smb_new_sm (B : sm_Base F) (A : smb_At F a t k) (hD : (F.DD a).PosSemidef) (H : smb_New F a t) {n D : ℕ} (hn : n < 6) {h : Fin n → F.Site a → ℝ} {hX : F.Site a → ℝ} (h1 : ∀ i, F.GGk a t (h i) (h i) ≤ 1)
    (hX1 : F.GGk a t hX hX ≤ 1) {T : Set (F.Fld a)} (hT : MeasurableSet T) :
    Integrable (fun χ => |(∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * T.indicator 1 χ|) (F.law a t) ∧
    ∫ χ, |(∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * T.indicator 1 χ| ∂F.law a t ≤ smb_c9 D * √((F.law a t).real T) := by
  have := A.pr
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have pf : smb_pg (F := F) (a := a) fun χ => (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D := (smb_pg.prod _ fun i _ => smb_pg.lin _).mul ((smb_pg.lin _).pow D)
  have mI : AEStronglyMeasurable (T.indicator (1 : F.Fld a → ℝ)) (F.law a t) := (measurable_one.indicator hT).aestronglyMeasurable
  have e2 : ∀ χ, T.indicator (1 : F.Fld a → ℝ) χ ^ 2 = T.indicator 1 χ := fun χ => by rcases smb_01 T χ with c | c <;> rw [c] <;> norm_num
  have cs := smb_cs pf.1.aestronglyMeasurable mI ((pf.pow 2).int A) (by simp only [e2]; exact (integrable_const (1 : ℝ)).indicator hT)
  simp only [e2] at cs
  rw [integral_indicator_one hT] at cs
  refine ⟨?_, cs.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
  · refine ((pf.int A).mono (pf.1.aestronglyMeasurable.mul mI) (ae_of_all _ fun χ => ?_)).abs
    change ‖(∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * T.indicator (1 : F.Fld a → ℝ) χ‖ ≤ _
    rw [norm_mul]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rcases smb_01 T χ with c | c <;> rw [c] <;> norm_num
  · refine le_trans (Real.sqrt_le_sqrt ?_) (smb_c9_le hn D).2
    set f : Fin (n + D) → F.Site a → ℝ := Fin.append h fun _ => hX with hf
    have e : ∀ χ : F.Fld a, (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D = ∏ i, ∑ x, f i x * χ x := fun χ => by
      rw [Fin.prod_univ_add]; simp only [hf, Fin.append_left, Fin.append_right, prod_const, card_univ, Fintype.card_fin]
    simp only [e]
    exact smb_new_even B r0 hD H fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [hf, Fin.append_left]; exact h1 i
      · rw [hf, Fin.append_right]; exact hX1

/-- **The pairing lemma, with the cut-off.** -/
theorem smb_pr (B : sm_Base F) (A : smb_At F a t k) (hD : (F.DD a).PosSemidef) (H : smb_New F a t) {n D : ℕ} (hn : n < 6) (on : Odd n) (oD : Odd D) {h : Fin n → F.Site a → ℝ} {hX : F.Site a → ℝ} (h1 : ∀ i, F.GGk a t (h i) (h i) ≤ 1)
    (hX1 : F.GGk a t hX hX ≤ 1) {κ : ℝ} (κ0 : 0 ≤ κ) (hκ : ∀ i, F.GGk a t (h i) hX ≤ κ) {T : Set (F.Fld a)} (hT : MeasurableSet T) {Θ : F.Fld a → ℝ} (cΘ : Continuous Θ) (Θ0 : ∀ χ, 0 ≤ Θ χ) (Θ1 : ∀ χ, Θ χ ≤ 1) (ΘT : ∀ χ ∉ T, Θ χ = 1) :
    |∫ χ, (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * Θ χ ∂F.law a t| ≤ smb_c9 D * (κ + √((F.law a t).real T)) := by
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have pf : smb_pg (F := F) (a := a) fun χ => (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D := (smb_pg.prod _ fun i _ => smb_pg.lin _).mul ((smb_pg.lin _).pow D)
  have i1 := pf.int A
  have i2 : Integrable (fun χ => (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * Θ χ) (F.law a t) := by
    refine i1.mono (pf.1.mul cΘ).aestronglyMeasurable (ae_of_all _ fun χ => ?_)
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs, abs_of_nonneg (Θ0 χ)]; exact Θ1 χ)
  obtain ⟨i3, b3⟩ := smb_new_sm (D := D) B A hD H hn h1 hX1 hT
  have b1 := smb_new_odd B r0 hD H on oD h1 hX1 κ0 hκ
  have b2 : |∫ χ, (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D ∂F.law a t - ∫ χ, (∏ i, ∑ x, h i x * χ x) * (∑ x, hX x * χ x) ^ D * Θ χ ∂F.law a t| ≤ smb_c9 D * √((F.law a t).real T) := by
    rw [← integral_sub i1 i2]
    refine (smb_absint i3 fun χ => ?_).trans b3
    by_cases hχ : χ ∈ T
    · have : T.indicator (1 : F.Fld a → ℝ) χ = 1 := Set.indicator_of_mem hχ 1
      rw [this, mul_one, ← mul_one_sub, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith [Θ1 χ], by linarith [Θ0 χ]⟩)
    · rw [ΘT χ hχ, mul_one, sub_self, abs_zero]; exact abs_nonneg _
  have b4 := mul_le_mul_of_nonneg_right (smb_c9_le hn D).1 κ0
  have := (abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).trans_le b2)
  linarith
end Rg
