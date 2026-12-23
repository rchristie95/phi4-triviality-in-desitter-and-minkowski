import DSTriviality.WalkRep

/-!
# Two- and four-point functions as sums over walks

Consequences of `walk_rep`, in a form that uses only sums and products in `[0, ∞]`, together with the two bounds on how the
two-point function decreases when local times are switched on.
-/

open MeasureTheory Filter Topology Real Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Walk

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {lam : ι → ℝ} {J : Matrix ι ι ℝ}

/-- `Z(t)` of the note. -/
noncomputable def ZT (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (t : ι → ℝ) : ℝ :=
  loc lam b t * wI lam (shb lam b t) J (fun _ => 1) / wI lam b J (fun _ => 1)

lemma wI_one_pos (hl : ∀ i, 0 < lam i) (b : ι → ℝ) (J : Matrix ι ι ℝ) : 0 < wI lam b J (fun _ => 1) := by
  unfold wI; simpa using part_pos (b := b) hl J

lemma ZT_pos (hl : ∀ i, 0 < lam i) (b : ι → ℝ) (J : Matrix ι ι ℝ) (t : ι → ℝ) : 0 < ZT lam b J t :=
  div_pos (mul_pos (loc_pos _ _ _) (wI_one_pos hl _ _)) (wI_one_pos hl _ _)

lemma avg_eq (b : ι → ℝ) (p : (ι → ℝ) → ℝ) : avg lam b J p = wI lam b J p / wI lam b J (fun _ => 1) := by
  unfold avg wI; simp

lemma Kt_eq (hl : ∀ i, 0 < lam i) (b : ι → ℝ) (q : (ι → ℝ) → ℝ) (t : ι → ℝ) :
    Kt lam b J q t = ENNReal.ofReal (wI lam b J (fun _ => 1)) * ENNReal.ofReal (ZT lam b J t * avg lam (shb lam b t) J q) := by
  have h1 := (wI_one_pos hl b J).ne'
  have h2 := (wI_one_pos hl (shb lam b t) J).ne'
  rw [← ENNReal.ofReal_mul (wI_one_pos hl b J).le, Kt, avg_eq, ZT]
  congr 1
  field_simp

/-- `[0, ∞]`-valued versions. -/
noncomputable def zE (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (t : ι → ℝ) : ℝ≥0∞ := ENNReal.ofReal (ZT lam b J t)
noncomputable def gE (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (x y : ι) : ℝ≥0∞ := ENNReal.ofReal (S2 lam b J x y)
noncomputable def dE (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (t : ι → ℝ) (x y : ι) : ℝ≥0∞ :=
  ENNReal.ofReal (S2 lam b J x y - S2 lam (shb lam b t) J x y)
noncomputable def uE (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (x y z w : ι) : ℝ≥0∞ := ENNReal.ofReal (-U4 lam b J x y z w)

lemma ZT_meas (b : ι → ℝ) : Measurable (ZT lam b J) :=
  ((loc_meas b).mul (wI_meas b measurable_const)).div_const _

lemma zE_meas (b : ι → ℝ) : Measurable (zE lam b J) := (ZT_meas b).ennreal_ofReal

lemma S2_meas (b : ι → ℝ) (x y : ι) : Measurable (fun t => S2 lam (shb lam b t) J x y) := by
  unfold S2
  simp only [avg_eq]
  exact (wI_meas b (by fun_prop)).div (wI_meas b measurable_const)

lemma gE_meas (b : ι → ℝ) (x y : ι) : Measurable (fun t => gE lam (shb lam b t) J x y) := (S2_meas b x y).ennreal_ofReal

lemma dE_meas (b : ι → ℝ) (x y : ι) : Measurable (fun t => dE lam b J t x y) :=
  (measurable_const.sub (S2_meas b x y)).ennreal_ofReal

lemma ZT_add (hl : ∀ i, 0 < lam i) (b t t' : ι → ℝ) : ZT lam b J (t + t') = ZT lam b J t * ZT lam (shb lam b t) J t' := by
  have h2 := (wI_one_pos hl (shb lam b t) J).ne'
  unfold ZT
  rw [loc_add, shb_add]
  field_simp

lemma zE_add (hl : ∀ i, 0 < lam i) (b t t' : ι → ℝ) : zE lam b J (t + t') = zE lam b J t * zE lam (shb lam b t) J t' := by
  unfold zE; rw [ZT_add hl, ENNReal.ofReal_mul (ZT_pos hl _ _ _).le]

section
variable (hl : ∀ i, 0 < lam i) (hJ : EntryNonneg J) (hs : J.IsSymm)
include hl hJ hs

/-- The representation, normalised. -/
lemma walk_avg {κ : Type*} [Fintype κ] [DecidableEq κ] (y : κ → ι)
    {p : (ι → ℝ) → ℝ} {q : κ → (ι → ℝ) → ℝ} (tp : Tame p) (tq : ∀ j, Tame (q j))
    (hp : ∀ x φ, HasLineDerivAt ℝ p (∑ j, if x = y j then q j φ else 0) φ (Pi.single x 1))
    (nq : ∀ b j, 0 ≤ avg lam b J (q j)) (np : ∀ b z, 0 ≤ avg lam b J (fun φ => φ z * p φ)) (b : ι → ℝ) (x : ι) :
    ENNReal.ofReal (avg lam b J (fun φ => φ x * p φ))
      = ∑ j, wks (Je J) x (y j) (fun t => zE lam b J t * ENNReal.ofReal (avg lam (shb lam b t) J (q j))) := by
  have P := fun b => wI_one_pos hl b J
  have h := walk_rep hl hJ hs y tp tq hp
    (fun b j => by have := nq b j; rw [avg_eq] at this; simpa only [div_mul_cancel₀ _ (P b).ne'] using mul_nonneg this (P b).le)
    (fun b z => by have := np b z; rw [avg_eq] at this; simpa only [div_mul_cancel₀ _ (P b).ne'] using mul_nonneg this (P b).le) b x
  have m : ∀ j, Measurable (fun t => zE lam b J t * ENNReal.ofReal (avg lam (shb lam b t) J (q j))) := fun j => by
    refine (zE_meas b).mul (Measurable.ennreal_ofReal ?_)
    simp only [avg_eq]
    exact (wI_meas b (tq j).1).div (wI_meas b measurable_const)
  have e : ∀ j, wks (Je J) x (y j) (Kt lam b J (q j)) = ENNReal.ofReal (wI lam b J (fun _ => 1))
      * wks (Je J) x (y j) (fun t => zE lam b J t * ENNReal.ofReal (avg lam (shb lam b t) J (q j))) := fun j => by
    rw [← wks_mul (Je J) x (y j) (m j)]
    congr 1; ext t
    rw [Kt_eq hl, zE, ENNReal.ofReal_mul (ZT_pos hl _ _ _).le]
  simp only [e] at h
  rw [← Finset.mul_sum, show wI lam b J (fun φ => φ x * p φ) = wI lam b J (fun _ => 1) * avg lam b J (fun φ => φ x * p φ) by
    rw [avg_eq, mul_div_cancel₀ _ (P b).ne'], ENNReal.ofReal_mul (P b).le] at h
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (P b)).ne' ENNReal.ofReal_ne_top).1 h

lemma line_coord (x y : ι) (φ : ι → ℝ) :
    HasLineDerivAt ℝ (fun φ : ι → ℝ => φ y) (if x = y then 1 else 0) φ (Pi.single x 1) := by
  unfold HasLineDerivAt
  simp only [single_at]
  exact (((hasDerivAt_id (0:ℝ)).mul_const _).const_add (φ y)).congr_deriv (by simp [eq_comm])

/-- **(2).** -/
theorem rep2 (b : ι → ℝ) (x y : ι) : gE lam b J x y = wks (Je J) x y (zE lam b J) := by
  have h := walk_avg hl hJ hs (κ := Unit) (fun _ => y) (p := fun φ => φ y) (q := fun _ _ => 1) (.coord y) (fun _ => .const 1)
    (fun x φ => by simpa using line_coord hl hJ hs x y φ)
    (fun b _ => by rw [avg_one hl]; exact zero_le_one) (fun b z => S2_nonneg hl hJ z y) b x
  simp only [avg_one hl, ENNReal.ofReal_one, mul_one, Finset.univ_unique, Finset.sum_singleton] at h
  exact h

/-- **(4).** -/
lemma rep2_shift (b t : ι → ℝ) (x y : ι) :
    wks (Je J) x y (fun t' => zE lam b J (t + t')) = zE lam b J t * gE lam (shb lam b t) J x y := by
  simp only [zE_add hl]
  rw [wks_mul _ _ _ (zE_meas _), ← rep2 hl hJ hs]

/-- The four-point function. -/
lemma rep4 (b : ι → ℝ) (x j k l : ι) : ENNReal.ofReal (S4 lam b J x j k l)
    = wks (Je J) x j (fun t => zE lam b J t * gE lam (shb lam b t) J k l)
      + wks (Je J) x k (fun t => zE lam b J t * gE lam (shb lam b t) J j l)
      + wks (Je J) x l (fun t => zE lam b J t * gE lam (shb lam b t) J j k) := by
  have T : ∀ a b : ι, Tame (fun φ : ι → ℝ => φ a * φ b) := fun a b => (Tame.coord a).mul (.coord b)
  have h := walk_avg hl hJ hs (κ := Fin 3) ![j, k, l] (p := fun φ => φ j * φ k * φ l)
    (q := ![fun φ => φ k * φ l, fun φ => φ j * φ l, fun φ => φ j * φ k]) ((T j k).mul (.coord l))
    (fun i => by fin_cases i; exacts [T k l, T j l, T j k])
    (fun x φ => by
      have a := line_coord hl hJ hs x j φ
      have b := line_coord hl hJ hs x k φ
      have c := line_coord hl hJ hs x l φ
      unfold HasLineDerivAt at a b c ⊢
      refine ((a.mul b).mul c).congr_deriv ?_
      rw [Fin.sum_univ_three]
      change _ = (if x = j then φ k * φ l else 0) + (if x = k then φ j * φ l else 0) + (if x = l then φ j * φ k else 0)
      simp only [zero_smul, add_zero, Pi.mul_apply]
      split_ifs <;> ring)
    (fun b i => by fin_cases i; exacts [S2_nonneg hl hJ k l, S2_nonneg hl hJ j l, S2_nonneg hl hJ j k])
    (fun b z => by
      have := griffiths (b := b) hl hJ ((((Pos.coord z).mul (.coord j)).mul (.coord k)).mul (.coord l))
        ((((Tame.coord z).mul (.coord j)).mul (.coord k)).mul (.coord l))
      simpa only [mul_assoc] using this) b x
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  have e : S4 lam b J x j k l = avg lam b J (fun φ => φ x * (φ j * φ k * φ l)) := by
    unfold S4; simp only [mul_assoc]
  rw [e]; exact h

/-! ### Switching on local times -/

lemma weight_time (b t : ι → ℝ) (r : ℝ) :
    weight lam (shb lam b (r • t)) J = weight lam b (J + r • Matrix.diagonal (fun i => -(2 * lam i * t i))) := by
  rw [← Matrix.diagonal_smul, weight_diagonal]
  congr 1; ext i
  simp only [shb, Pi.smul_apply, smul_eq_mul]; ring

lemma avg_time (b t : ι → ℝ) (r : ℝ) (p : (ι → ℝ) → ℝ) :
    avg lam (shb lam b (r • t)) J p = avg lam b (J + r • Matrix.diagonal (fun i => -(2 * lam i * t i))) p := by
  unfold avg; rw [weight_time hl hJ hs]

/-- `⟨φ_x φ_y ; φ_u²⟩`. -/
noncomputable def tr (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (x y u : ι) : ℝ := S4 lam b J x y u u - S2 lam b J x y * S2 lam b J u u

lemma tr_eq (b : ι → ℝ) (x y u : ι) :
    tr lam b J x y u = 2 * S2 lam b J x u * S2 lam b J y u + U4 lam b J x y u u := by
  unfold tr U4; ring

lemma tr_nonneg (b : ι → ℝ) (x y u : ι) : 0 ≤ tr lam b J x y u := sub_nonneg.2 (griffiths_two hl hJ x y u u)

lemma tr_le (b : ι → ℝ) (x y u : ι) : tr lam b J x y u ≤ 2 * S2 lam b J x u * S2 lam b J y u := by
  rw [tr_eq hl hJ hs]; linarith [lebowitz (b := b) hl hJ x y u u]

lemma S2_time_deriv (b t : ι → ℝ) (r : ℝ) (x y : ι) :
    HasDerivAt (fun r => S2 lam (shb lam b (r • t)) J x y) (-∑ u, lam u * t u * tr lam (shb lam b (r • t)) J x y u) r := by
  have h := S2_deriv (b := b) hl J (Matrix.diagonal (fun i => -(2 * lam i * t i))) r x y
  have e : ∀ r, S2 lam (shb lam b (r • t)) J = S2 lam b (J + r • Matrix.diagonal (fun i => -(2 * lam i * t i))) := fun r => by
    ext x y; exact avg_time hl hJ hs b t r _
  have e4 : ∀ x y u u', S4 lam (shb lam b (r • t)) J x y u u'
      = S4 lam b (J + r • Matrix.diagonal (fun i => -(2 * lam i * t i))) x y u u' := fun x y u u' => avg_time hl hJ hs b t r _
  simp only [e, tr, e4]
  refine h.congr_deriv ?_
  unfold dG
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single u (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj, zero_mul]) (by simp),
    Matrix.diagonal_apply_eq]
  ring

lemma time_one (b t : ι → ℝ) : shb lam b ((1:ℝ) • t) = shb lam b t := by rw [one_smul]
lemma time_zero (b t : ι → ℝ) : shb lam b ((0:ℝ) • t) = b := by ext i; simp [shb]

lemma S2_time_anti (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) (x y : ι) :
    AntitoneOn (fun r : ℝ => S2 lam (shb lam b (r • t)) J x y) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun r _ => (S2_time_deriv hl hJ hs b t r x y).continuousAt.continuousWithinAt)
    (fun r _ => (S2_time_deriv hl hJ hs b t r x y).differentiableAt.differentiableWithinAt) fun r _ => ?_
  rw [(S2_time_deriv hl hJ hs b t r x y).deriv]
  exact neg_nonpos.2 (Finset.sum_nonneg fun u _ => mul_nonneg (mul_nonneg (hl u).le (ht u)) (tr_nonneg hl hJ hs _ x y u))

lemma S2_time_le (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : 0 ≤ r) (x y : ι) :
    S2 lam (shb lam b (r • t)) J x y ≤ S2 lam b J x y := by
  have := S2_time_anti hl hJ hs b ht x y (mem_Ici.2 le_rfl) (mem_Ici.2 hr) hr
  simpa only [time_zero hl hJ hs] using this

lemma S2_shb_le (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) (x y : ι) : S2 lam (shb lam b t) J x y ≤ S2 lam b J x y := by
  have := S2_time_le hl hJ hs b ht zero_le_one x y
  rwa [time_one hl hJ hs] at this

/-- **(1)**, along the whole path. -/
lemma S2_time_ge (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : 0 ≤ r) (x y : ι) :
    S2 lam b J x y - S2 lam (shb lam b (r • t)) J x y ≤ r * (2 * ∑ w, lam w * t w * (S2 lam b J x w * S2 lam b J y w)) := by
  set B := 2 * ∑ w, lam w * t w * (S2 lam b J x w * S2 lam b J y w)
  have d : ∀ r, HasDerivAt (fun r => r * B + S2 lam (shb lam b (r • t)) J x y)
      (B + -∑ u, lam u * t u * tr lam (shb lam b (r • t)) J x y u) r := fun r =>
    (((hasDerivAt_id r).mul_const B).add (S2_time_deriv hl hJ hs b t r x y)).congr_deriv (by simp)
  have m : MonotoneOn (fun r => r * B + S2 lam (shb lam b (r • t)) J x y) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun r _ => (d r).continuousAt.continuousWithinAt)
      (fun r _ => (d r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Ici] at hr
    have hr0 : 0 ≤ r := (mem_Ioi.1 hr).le
    rw [(d r).deriv, ← sub_eq_add_neg, sub_nonneg]
    simp only [B, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have h1 := tr_le hl hJ hs (shb lam b (r • t)) x y u
    have h2 := mul_le_mul (S2_time_le hl hJ hs b ht hr0 x u) (S2_time_le hl hJ hs b ht hr0 y u) (S2_nonneg hl hJ y u)
      (S2_nonneg hl hJ x u)
    have h3 : 0 ≤ lam u * t u := mul_nonneg (hl u).le (ht u)
    nlinarith [mul_le_mul_of_nonneg_left (h1.trans (by linarith : _ ≤ 2 * (S2 lam b J x u * S2 lam b J y u))) h3]
  have := m (mem_Ici.2 le_rfl) (mem_Ici.2 hr) hr
  simp only [time_zero hl hJ hs, zero_mul, zero_add] at this
  linarith

/-- **(1).** -/
lemma S2_shb_ge (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) (x y : ι) :
    S2 lam b J x y - S2 lam (shb lam b t) J x y ≤ 2 * ∑ w, lam w * t w * (S2 lam b J x w * S2 lam b J y w) := by
  have := S2_time_ge hl hJ hs b ht zero_le_one x y
  rwa [time_one hl hJ hs, one_mul] at this

lemma gE_split (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) (x y : ι) :
    gE lam b J x y = gE lam (shb lam b t) J x y + dE lam b J t x y := by
  unfold gE dE
  rw [← ENNReal.ofReal_add (S2_nonneg hl hJ x y) (sub_nonneg.2 (S2_shb_le hl hJ hs b ht x y)), add_sub_cancel]

/-- **(3).** -/
theorem repU (b : ι → ℝ) (x j k l : ι) : uE lam b J x j k l
    = wks (Je J) x j (fun t => zE lam b J t * dE lam b J t k l)
      + wks (Je J) x k (fun t => zE lam b J t * dE lam b J t j l)
      + wks (Je J) x l (fun t => zE lam b J t * dE lam b J t j k) := by
  have one : ∀ j k l : ι, gE lam b J x j * gE lam b J k l = wks (Je J) x j (fun t => zE lam b J t * gE lam (shb lam b t) J k l)
      + wks (Je J) x j (fun t => zE lam b J t * dE lam b J t k l) := fun j k l => by
    rw [rep2 hl hJ hs b x j, mul_comm, ← wks_mul _ _ _ (zE_meas b), ← wks_add _ _ _ (F := fun t => zE lam b J t * gE lam (shb lam b t) J k l)
      (F' := fun t => zE lam b J t * dE lam b J t k l) ((zE_meas b).mul (gE_meas b k l)) ((zE_meas b).mul (dE_meas b k l))]
    refine wks_congr _ _ _ fun t ht => ?_
    rw [gE_split hl hJ hs b ht k l]; ring
  have n2 := S2_nonneg (b := b) hl hJ
  have n4 : 0 ≤ S4 lam b J x j k l := (mul_nonneg (n2 x j) (n2 k l)).trans (griffiths_two hl hJ x j k l)
  have nU : 0 ≤ -U4 lam b J x j k l := neg_nonneg.2 (lebowitz hl hJ x j k l)
  have tot : ENNReal.ofReal (S4 lam b J x j k l) + uE lam b J x j k l
      = gE lam b J x j * gE lam b J k l + gE lam b J x k * gE lam b J j l + gE lam b J x l * gE lam b J j k := by
    unfold uE gE
    rw [← ENNReal.ofReal_add n4 nU, ← ENNReal.ofReal_mul (n2 _ _), ← ENNReal.ofReal_mul (n2 _ _), ← ENNReal.ofReal_mul (n2 _ _),
      ← ENNReal.ofReal_add (mul_nonneg (n2 _ _) (n2 _ _)) (mul_nonneg (n2 _ _) (n2 _ _)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (n2 _ _) (n2 _ _)) (mul_nonneg (n2 _ _) (n2 _ _)))
        (mul_nonneg (n2 _ _) (n2 _ _))]
    congr 1; unfold U4; ring
  rw [one, one, one] at tot
  refine (ENNReal.add_right_inj (a := ENNReal.ofReal (S4 lam b J x j k l)) ENNReal.ofReal_ne_top).1 ?_
  rw [tot, rep4 hl hJ hs]
  ring

end

end DSTriviality.PhiFour
