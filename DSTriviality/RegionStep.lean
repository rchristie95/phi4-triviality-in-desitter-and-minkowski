module

public import DSTriviality.RegionGks

/-!
# What changes when a region is enlarged

`K = K' + B`, all three with non-negative entries.  `mf K h z = ∑ ⟨φ_z φ_x⟩ h_x`.
* `exp_grow`: `⟨exp (h, φ)⟩` grows at most by the factor `exp (½ ∑ B_zz' mf_z mf_z')` (GHS).
* `sq_grow`: a differential inequality for `⟨(h, φ)²⟩` (Lebowitz).
* `sup_g`: a function that satisfies `g ≤ r + A G₀ g` is at most a constant times `1 + ∑ m g`, if `∑ m G₀^{3/2}` is bounded.
* `S2_dec`: two sites in parts that are not coupled are not correlated.
-/

@[expose] public section

open MeasureTheory Filter Topology Real

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Src (lin)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ}

/-- `∑ ⟨φ_z φ_x⟩ h_x`. -/
noncomputable def mf (lam b : ι → ℝ) (K : Matrix ι ι ℝ) (h : ι → ℝ) (z : ι) : ℝ := ∑ x, S2 lam b K z x * h x

/-- `∑ B_zz' mf_z mf_z'`. -/
noncomputable def BB (lam b : ι → ℝ) (K B : Matrix ι ι ℝ) (h : ι → ℝ) : ℝ := ∑ z, ∑ z', B z z' * (mf lam b K h z * mf lam b K h z')

lemma tame_bil {q : (ι → ℝ) → ℝ} (tq : Tame q) (B : Matrix ι ι ℝ) (z : ι) : Tame fun φ : ι → ℝ => ∑ z', B z z' * (q φ * (φ z * φ z')) := by
  have g : ∀ s : Finset ι, Tame fun φ : ι → ℝ => ∑ z' ∈ s, B z z' * (q φ * (φ z * φ z')) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using Tame.const (ι := ι) 0
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact ((Tame.const _).mul (tq.mul ((Tame.coord z).mul (.coord a)))).add ih
  exact g _

lemma lin_sq' (h φ : ι → ℝ) : lin h φ ^ 2 = 2 * pair (Matrix.of fun x y => h x * h y) φ := by
  unfold lin pair
  rw [sq, Finset.sum_mul_sum, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Matrix.of_apply]; ring

section
variable (hl : ∀ i, 0 < lam i)
include hl

lemma mf_nn {K : Matrix ι ι ℝ} (hK : EntryNonneg K) {h : ι → ℝ} (h0 : ∀ x, 0 ≤ h x) (z : ι) : 0 ≤ mf lam b K h z :=
  Finset.sum_nonneg fun x _ => mul_nonneg (S2_nonneg hl hK z x) (h0 x)

lemma S2_mono {K K' : Matrix ι ι ℝ} (hK : EntryNonneg K') (h : ∀ x y, K' x y ≤ K x y) (x y : ι) : S2 lam b K' x y ≤ S2 lam b K x y :=
  gks_mono hl hK h ((Pos.coord x).mul (.coord y)) ((Tame.coord x).mul (.coord y))

lemma mf_mono {K K' : Matrix ι ι ℝ} (hK : EntryNonneg K') (h : ∀ x y, K' x y ≤ K x y) {g g' : ι → ℝ} (g0 : ∀ x, 0 ≤ g x) (hg : ∀ x, g x ≤ g' x) (z : ι) : mf lam b K' g z ≤ mf lam b K g' z :=
  Finset.sum_le_sum fun x _ => mul_le_mul (S2_mono hl hK h z x) (hg x) (g0 x) ((S2_nonneg hl hK z x).trans (S2_mono hl hK h z x))

lemma BB_mono {K K' B : Matrix ι ι ℝ} (hK : EntryNonneg K') (h : ∀ x y, K' x y ≤ K x y) (hB : EntryNonneg B) {g : ι → ℝ} (g0 : ∀ x, 0 ≤ g x) : BB lam b K' B g ≤ BB lam b K B g :=
  Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left (mul_le_mul (mf_mono hl hK h g0 (fun _ => le_rfl) z) (mf_mono hl hK h g0 (fun _ => le_rfl) z')
    (mf_nn hl hK g0 _) ((mf_nn hl hK g0 _).trans (mf_mono hl hK h g0 (fun _ => le_rfl) z))) (hB z z')

lemma line_nn {K B : Matrix ι ι ℝ} (hK : EntryNonneg K) (hB : EntryNonneg B) {s : ℝ} (s0 : 0 ≤ s) : EntryNonneg (K + s • B) := fun x y => by
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; exact add_nonneg (hK x y) (mul_nonneg s0 (hB x y))

lemma line_le {K B : Matrix ι ι ℝ} (hB : EntryNonneg B) {s : ℝ} (s1 : s ≤ 1) (x y : ι) : (K + s • B) x y ≤ (K + B) x y := by
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  have := mul_le_mul_of_nonneg_right s1 (hB x y); linarith

lemma avg_pair (M B : Matrix ι ι ℝ) {q : (ι → ℝ) → ℝ} (tq : Tame q) : avg lam b M (fun φ => q φ * pair B φ) = 1 / 2 * ∑ z, ∑ z', B z z' * avg lam b M fun φ => q φ * (φ z * φ z') := by
  have e : (fun φ => q φ * pair B φ) = fun φ => 1 / 2 * ∑ z, ∑ z', B z z' * (q φ * (φ z * φ z')) := by
    ext φ; unfold pair; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e, avg_smul', avg_sum hl _ _ _ (tame_bil tq B)]
  congr 1; refine Finset.sum_congr rfl fun z _ => ?_
  exact avg_lin _ hl M _ fun z' => tq.mul ((Tame.coord z).mul (.coord z'))

lemma avg_pair' (M B : Matrix ι ι ℝ) : avg lam b M (pair B) = 1 / 2 * ∑ z, ∑ z', B z z' * S2 lam b M z z' := by
  have := avg_pair (b := b) hl M B (.const 1)
  simp only [one_mul] at this
  exact this

/-- **`⟨exp (h, φ)⟩` for a larger region.** -/
theorem exp_grow {K B : Matrix ι ι ℝ} (hK : EntryNonneg K) (hB : EntryNonneg B) {h : ι → ℝ} (h0 : ∀ x, 0 ≤ h x) :
    avg lam b (K + B) (fun φ => exp (lin h φ)) ≤ exp (1 / 2 * BB lam b (K + B) B h) * avg lam b K fun φ => exp (lin h φ) := by
  have te : Tame fun φ => exp (lin h φ) := by simpa using tame_exps h 1
  have P : ∀ M, 0 < avg lam b M fun φ => exp (lin h φ) := fun M => by
    have := Zs_pos (b := b) (K := M) (h := h) hl 1
    unfold avg
    refine div_pos ?_ (part_pos hl M)
    have z := ZH_pos (b := b) (K := M) hl h
    exact z
  set F : ℝ → ℝ := fun s => log (avg lam b (K + s • B) fun φ => exp (lin h φ)) with hF
  have d : ∀ s, HasDerivAt F (cv lam b (K + s • B) (fun φ => exp (lin h φ)) (pair B) / avg lam b (K + s • B) fun φ => exp (lin h φ)) s := fun s => (avg_line hl K B te s).log (P _).ne'
  have cF : Continuous F := continuous_iff_continuousAt.2 fun t => (d t).continuousAt
  obtain ⟨s, ⟨s0, s1⟩, hs⟩ := exists_hasDerivAt_eq_slope F _ zero_lt_one cF.continuousOn fun t _ => d t
  have M0 : EntryNonneg (K + s • B) := line_nn hl hK hB s0.le
  have bd : cv lam b (K + s • B) (fun φ => exp (lin h φ)) (pair B) / (avg lam b (K + s • B) fun φ => exp (lin h φ)) ≤ 1 / 2 * BB lam b (K + B) B h := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (BB_mono hl M0 (line_le hl hB s1.le) hB h0) (by norm_num))
    generalize K + s • B = M at M0 ⊢
    rw [div_le_iff₀ (P M)]
    unfold cv
    rw [avg_pair hl M B te, avg_pair' hl M B]
    set Z := avg lam b M fun φ => exp (lin h φ) with hZ
    have one : ∀ z z', avg lam b M (fun φ => exp (lin h φ) * (φ z * φ z')) ≤ Z * (S2 lam b M z z' + mf lam b M h z * mf lam b M h z') := fun z z' => by
      have c := cov_le (b := b) hl (K := M) (h := h) (fun x y _ => M0 x y) h0 z z'
      have m1 := mH_le (b := b) hl (K := M) (h := h) (fun x y _ => M0 x y) h0
      have m0 := mH_nn (b := b) hl (K := M) (h := h) (fun x y _ => M0 x y) h0
      have r := avH_ratio (b := b) (K := M) (h := h) hl fun φ => φ z * φ z'
      have mm := mul_le_mul (m1 z) (m1 z') (m0 z') ((m0 z).trans (m1 z))
      rw [r, div_sub' (P M).ne', div_le_iff₀ (P M)] at c
      have e : (fun φ : ι → ℝ => exp (lin h φ) * (φ z * φ z')) = fun φ => φ z * φ z' * exp (lin h φ) := by ext φ; ring
      rw [e]
      change _ - Z * _ ≤ _ * Z at c
      have := mul_le_mul_of_nonneg_left mm (P M).le
      change Z * _ ≤ Z * (mf lam b M h z * mf lam b M h z') at this
      nlinarith
    have s1 : ∑ z, ∑ z', B z z' * avg lam b M (fun φ => exp (lin h φ) * (φ z * φ z')) ≤ ∑ z, ∑ z', B z z' * (Z * (S2 lam b M z z' + mf lam b M h z * mf lam b M h z')) :=
      Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left (one z z') (hB z z')
    have s2 : ∑ z, ∑ z', B z z' * (Z * (S2 lam b M z z' + mf lam b M h z * mf lam b M h z')) = Z * ∑ z, ∑ z', B z z' * S2 lam b M z z' + Z * BB lam b M B h := by
      unfold BB
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [s2] at s1
    linarith
  rw [hs, sub_zero, div_one] at bd
  simp only [hF, one_smul, zero_smul, add_zero] at bd
  have := exp_le_exp.2 (sub_le_iff_le_add.1 bd)
  rwa [exp_add, exp_log (P _), exp_log (P _)] at this

/-- The second moment as a sum. -/
lemma sq_sum (K : Matrix ι ι ℝ) (h : ι → ℝ) : avg lam b K (fun φ => lin h φ ^ 2) = ∑ x, h x * mf lam b K h x := by
  simp only [lin_sq']
  rw [avg_smul', avg_pair' hl, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold mf; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.of_apply]; ring

/-- The derivative of the second moment. -/
lemma sq_cv {K B : Matrix ι ι ℝ} (hK : EntryNonneg K) (hB : EntryNonneg B) {h : ι → ℝ} (h0 : ∀ x, 0 ≤ h x) : cv lam b K (fun φ => lin h φ ^ 2) (pair B) ≤ BB lam b K B h := by
  have ts : Tame fun φ => lin h φ ^ 2 := tame_npow hl (tame_ln h) 2
  have one : ∀ z z', avg lam b K (fun φ => lin h φ ^ 2 * (φ z * φ z')) ≤ avg lam b K (fun φ => lin h φ ^ 2) * S2 lam b K z z' + 2 * (mf lam b K h z * mf lam b K h z') := fun z z' => by
    have e : (fun φ : ι → ℝ => lin h φ ^ 2 * (φ z * φ z')) = fun φ => 2 * (φ z * φ z' * pair (Matrix.of fun x y => h x * h y) φ) := by ext φ; rw [lin_sq']; ring
    rw [e, avg_smul', avg_pair hl K _ ((Tame.coord z).mul (.coord z')), sq_sum hl, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
    have l : ∀ x y, avg lam b K (fun φ => φ z * φ z' * (φ x * φ y)) ≤ S2 lam b K z z' * S2 lam b K x y + S2 lam b K z x * S2 lam b K z' y + S2 lam b K z y * S2 lam b K z' x := fun x y => by
      have := lebowitz (b := b) hl hK z z' x y
      unfold U4 S4 at this
      have e : (fun φ : ι → ℝ => φ z * φ z' * (φ x * φ y)) = fun φ => φ z * φ z' * φ x * φ y := by ext φ; ring
      rw [e]; linarith
    calc _ ≤ ∑ x, ∑ y, h x * h y * (S2 lam b K z z' * S2 lam b K x y + S2 lam b K z x * S2 lam b K z' y + S2 lam b K z y * S2 lam b K z' x) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by rw [Matrix.of_apply]; exact mul_le_mul_of_nonneg_left (l x y) (mul_nonneg (h0 x) (h0 y))
      _ = _ := by
          have a1 : (∑ x, h x * mf lam b K h x) * S2 lam b K z z' = ∑ x, ∑ y, h x * h y * (S2 lam b K z z' * S2 lam b K x y) := by
            unfold mf; simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          have a2 : mf lam b K h z * mf lam b K h z' = ∑ x, ∑ y, h x * h y * (S2 lam b K z x * S2 lam b K z' y) := by
            unfold mf; rw [Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          have a3 : mf lam b K h z * mf lam b K h z' = ∑ x, ∑ y, h x * h y * (S2 lam b K z y * S2 lam b K z' x) := by
            unfold mf; rw [Finset.sum_mul_sum, Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          rw [two_mul]; nth_rw 2 [a3]; rw [a1, a2]
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold cv
  rw [avg_pair hl K B ts, avg_pair' hl K B]
  have s1 : ∑ z, ∑ z', B z z' * avg lam b K (fun φ => lin h φ ^ 2 * (φ z * φ z')) ≤ ∑ z, ∑ z', B z z' * (avg lam b K (fun φ => lin h φ ^ 2) * S2 lam b K z z' + 2 * (mf lam b K h z * mf lam b K h z')) :=
    Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left (one z z') (hB z z')
  have s2 : ∑ z, ∑ z', B z z' * (avg lam b K (fun φ => lin h φ ^ 2) * S2 lam b K z z' + 2 * (mf lam b K h z * mf lam b K h z')) = avg lam b K (fun φ => lin h φ ^ 2) * ∑ z, ∑ z', B z z' * S2 lam b K z z' + 2 * BB lam b K B h := by
    unfold BB
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [s2] at s1
  linarith

/-- **`⟨(h, φ)²⟩` for a larger region.** -/
theorem sq_grow {K B : Matrix ι ι ℝ} (hK : EntryNonneg K) (hB : EntryNonneg B) {h : ι → ℝ} (h0 : ∀ x, 0 ≤ h x) {δ : ℝ}
    (hδ : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → BB lam b (K + s • B) B h ≤ δ * (1 + avg lam b (K + s • B) fun φ => lin h φ ^ 2) ^ 2) :
    1 / (1 + avg lam b K fun φ => lin h φ ^ 2) - δ ≤ 1 / (1 + avg lam b (K + B) fun φ => lin h φ ^ 2) := by
  have ts : Tame fun φ => lin h φ ^ 2 := tame_npow hl (tame_ln h) 2
  have P : ∀ M, 0 < 1 + avg lam b M fun φ => lin h φ ^ 2 := fun M => by
    have := avg_nonneg' (b := b) hl M (p := fun φ => lin h φ ^ 2) fun φ => sq_nonneg _; linarith
  set F : ℝ → ℝ := fun s => (1 + avg lam b (K + s • B) fun φ => lin h φ ^ 2)⁻¹ with hF
  have d : ∀ s, HasDerivAt F (-cv lam b (K + s • B) (fun φ => lin h φ ^ 2) (pair B) / (1 + avg lam b (K + s • B) fun φ => lin h φ ^ 2) ^ 2) s := fun s => ((avg_line hl K B ts s).const_add 1).inv (P _).ne'
  have cF : Continuous F := continuous_iff_continuousAt.2 fun t => (d t).continuousAt
  obtain ⟨s, ⟨s0, s1⟩, hs⟩ := exists_hasDerivAt_eq_slope F _ zero_lt_one cF.continuousOn fun t _ => d t
  have h1 := (sq_cv (b := b) hl (line_nn hl hK hB s0.le) hB h0).trans (hδ s s0.le s1.le)
  have h2 := (div_le_iff₀ (pow_pos (P (K + s • B)) 2)).2 h1
  rw [sub_zero, div_one, neg_div] at hs
  simp only [hF, one_smul, zero_smul, add_zero] at hs
  rw [one_div, one_div]; linarith

end

/-- A bound for the solutions of `g ≤ r + A G₀ g`. -/
lemma sup_g {m : ι → ℝ} (m0 : ∀ x, 0 ≤ m x) {G0 : ι → ι → ℝ} (p0 : ∀ x y, 0 ≤ G0 x y) {S V A : ℝ} (S0 : 0 ≤ S) (hS : ∀ x, ∑ z, m z * √(G0 x z) ^ 3 ≤ S) (hV : ∑ z, m z ≤ V) (A0 : 0 ≤ A) (A3 : A ≤ 3)
    {g : ι → ℝ} (g0 : ∀ x, 0 ≤ g x) (hg : ∀ x, g x ≤ ∑ z, m z * G0 x z + A * ∑ z, m z * (G0 x z * g z)) (x : ι) : g x ≤ (2 * (S + V) + 6 * (6 * S + 1) ^ 2) * (1 + ∑ z, m z * g z) := by
  have V0 : 0 ≤ V := (Finset.sum_nonneg fun z _ => m0 z).trans hV
  have T0 : 0 ≤ ∑ z, m z * g z := Finset.sum_nonneg fun z _ => mul_nonneg (m0 z) (g0 z)
  obtain ⟨x1, -, hx1⟩ := Finset.exists_max_image Finset.univ g ⟨x, Finset.mem_univ x⟩
  set Γ := g x1 with hΓ
  have Γ0 : 0 ≤ Γ := g0 x1
  set L := 6 * S + 1 with hL
  have L0 : 0 < L := by positivity
  -- `G₀ ≤ 1 + G₀^{3/2}` and `G₀ ≤ L² + G₀^{3/2}/L`
  have sp : ∀ (c : ℝ), 0 < c → ∀ y z, G0 y z ≤ c ^ 2 + √(G0 y z) ^ 3 / c := fun c c0 y z => by
    set r := √(G0 y z) with hr
    have r0 : 0 ≤ r := sqrt_nonneg _
    have e : G0 y z = r ^ 2 := (sq_sqrt (p0 y z)).symm
    rw [e]
    rcases le_total r c with h | h
    · have := pow_le_pow_left₀ r0 h 2
      have : 0 ≤ r ^ 3 / c := by positivity
      linarith
    · have : r ^ 2 ≤ r ^ 3 / c := by rw [le_div_iff₀ c0]; nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg r)]
      have := sq_nonneg c; linarith
  have a1 : ∑ z, m z * G0 x1 z ≤ S + V := by
    calc _ ≤ ∑ z, (m z + m z * √(G0 x1 z) ^ 3) := Finset.sum_le_sum fun z _ => by
          have := mul_le_mul_of_nonneg_left (sp 1 one_pos x1 z) (m0 z); rw [div_one] at this; linarith
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith [hS x1]
  have a2 : ∑ z, m z * (G0 x1 z * g z) ≤ L ^ 2 * (∑ z, m z * g z) + S / L * Γ := by
    calc _ ≤ ∑ z, (L ^ 2 * (m z * g z) + Γ / L * (m z * √(G0 x1 z) ^ 3)) := Finset.sum_le_sum fun z _ => by
          have h1 := mul_le_mul_of_nonneg_right (sp L L0 x1 z) (g0 z)
          have h2 : √(G0 x1 z) ^ 3 / L * g z ≤ √(G0 x1 z) ^ 3 / L * Γ := mul_le_mul_of_nonneg_left (hx1 z (Finset.mem_univ z)) (by positivity)
          have h3 := mul_le_mul_of_nonneg_left (h1.trans (by rw [add_mul]; linarith)) (m0 z) (c := L ^ 2 * g z + √(G0 x1 z) ^ 3 / L * Γ)
          refine h3.trans (le_of_eq ?_); ring
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have := mul_le_mul_of_nonneg_left (hS x1) (by positivity : 0 ≤ Γ / L)
          have e : Γ / L * S = S / L * Γ := by ring
          linarith
  have a3 : S / L ≤ 1 / 6 := by rw [div_le_iff₀ L0]; linarith
  have h := hg x1
  have h4 : A * ∑ z, m z * (G0 x1 z * g z) ≤ 3 * (L ^ 2 * (∑ z, m z * g z) + 1 / 6 * Γ) :=
    mul_le_mul A3 (a2.trans (by have := mul_le_mul_of_nonneg_right a3 Γ0; linarith)) (Finset.sum_nonneg fun z _ => mul_nonneg (m0 z) (mul_nonneg (p0 _ _) (g0 z))) (by norm_num)
  have h5 : Γ ≤ 2 * (S + V) + 6 * L ^ 2 * ∑ z, m z * g z := by linarith
  refine (hx1 x (Finset.mem_univ x)).trans (h5.trans ?_)
  have := mul_nonneg (by positivity : 0 ≤ 2 * (S + V)) T0
  have := sq_nonneg L
  nlinarith

/-- **No correlations** between two parts that are not coupled. -/
lemma S2_dec {K : Matrix ι ι ℝ} (P : ι → Prop) [DecidablePred P] (hP : ∀ x y, P x → ¬ P y → K x y = 0 ∧ K y x = 0) {x y : ι} (hx : P x) (hy : ¬ P y) : S2 lam b K x y = 0 := by
  set ε : ι → Fin 2 := fun x => if P x then 1 else 0 with hε
  have e1 : ∀ z, P z → sgn (ε z) = -1 := fun z h => by simp [hε, h, sgn]
  have e0 : ∀ z, ¬ P z → sgn (ε z) = 1 := fun z h => by simp [hε, h, sgn]
  have w : ∀ φ, weight lam b K (signs ε φ) = weight lam b K φ := fun φ => by
    unfold weight
    rw [site_signs]
    congr 2
    unfold pair
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change K i j * (sgn (ε i) * φ i) * (sgn (ε j) * φ j) = _
    by_cases hi : P i <;> by_cases hj : P j
    · rw [e1 i hi, e1 j hj]; ring
    · rw [(hP i j hi hj).1]; ring
    · rw [(hP j i hj hi).2]; ring
    · rw [e0 i hi, e0 j hj]; ring
  have h : ∫ φ, φ x * φ y * weight lam b K φ = -∫ φ, φ x * φ y * weight lam b K φ := by
    have := integral_involution (volume : Measure (ι → ℝ)) (signs ε) (fun φ => by ext k; change sgn (ε k) * (sgn (ε k) * φ k) = φ k; rw [← mul_assoc, sgn_sq, one_mul]) fun φ => φ x * φ y * weight lam b K φ
    refine this.symm.trans ?_
    rw [← integral_neg]
    congr 1; ext φ
    rw [w]
    change sgn (ε x) * φ x * (sgn (ε y) * φ y) * weight lam b K φ = -(φ x * φ y * weight lam b K φ)
    rw [e1 x hx, e0 y hy]; ring
  unfold S2 avg
  rw [show ∫ φ, φ x * φ y * weight lam b K φ = 0 by linarith, zero_div]

end DSTriviality.PhiFour
