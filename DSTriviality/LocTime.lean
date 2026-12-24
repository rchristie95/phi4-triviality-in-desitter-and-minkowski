module

public import DSTriviality.WalkFacts
public import DSTriviality.WalkPerturb

/-!
# An equation in the local times, and a comparison principle

With `u(x,t) = Z(t) G_t(x,y)`, where `t` are local times, `∂u/∂t_x = -(δ_{xy} Z(t) + ∑_z J(x,z) u(z,t))` (`uu_deriv`).  This is the Schwinger-Dyson equation.  The comparison principle for
such systems (`cmp_time`) turns an explicit function with the right sign on one side into a bound on `u`, without a sum over walks.
-/

@[expose] public section

open MeasureTheory Filter Topology Real Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {lam : ι → ℝ} {J K : Matrix ι ι ℝ}

/-! ### The equation in the local times -/

/-- `Z(t) G_t(x,y)`. -/
noncomputable def uu (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (x y : ι) (t : ι → ℝ) : ℝ := ZT lam b J t * S2 lam (shb lam b t) J x y

lemma shb_zero (b : ι → ℝ) : shb lam b 0 = b := by ext i; simp [shb]

lemma ZT_zero (hl : ∀ i, 0 < lam i) (b : ι → ℝ) (J : Matrix ι ι ℝ) : ZT lam b J 0 = 1 := by
  have := (wI_one_pos hl b J).ne'
  unfold ZT; rw [shb_zero]; simp [loc, this]

lemma uu_zero (hl : ∀ i, 0 < lam i) (b : ι → ℝ) (J : Matrix ι ι ℝ) (x y : ι) : uu lam b J x y 0 = S2 lam b J x y := by
  unfold uu; rw [ZT_zero hl, shb_zero, one_mul]

lemma uu_eq (hl : ∀ i, 0 < lam i) (b : ι → ℝ) (x y : ι) (t : ι → ℝ) :
    uu lam b J x y t = loc lam b t * wI lam (shb lam b t) J (fun φ => φ x * φ y) / wI lam b J fun _ => 1 := by
  have := (wI_one_pos hl (shb lam b t) J).ne'
  unfold uu ZT S2; rw [avg_eq]; field_simp

lemma uu_add (hl : ∀ i, 0 < lam i) (b : ι → ℝ) (x y : ι) (t t' : ι → ℝ) : uu lam b J x y (t + t') = ZT lam b J t * uu lam (shb lam b t) J x y t' := by
  unfold uu; rw [ZT_add hl, shb_add, mul_assoc]

lemma uu_deriv0 (hl : ∀ i, 0 < lam i) (hs : J.IsSymm) (b : ι → ℝ) (x y : ι) (s : ℝ) :
    HasDerivAt (fun s => uu lam b J x y (Pi.single x s))
      (-((if x = y then ZT lam b J (Pi.single x s) else 0) + ∑ z, J x z * uu lam b J z y (Pi.single x s))) s := by
  have tp : Tame fun φ : ι → ℝ => φ y := .coord y
  have hp : ∀ φ, HasLineDerivAt ℝ (fun φ : ι → ℝ => φ y) (if x = y then 1 else 0) φ (Pi.single x 1) := fun φ => by
    unfold HasLineDerivAt
    simp only [single_at]
    exact (((hasDerivAt_id (0:ℝ)).mul_const _).const_add (φ y)).congr_deriv (by simp [eq_comm])
  have t1 := (Tame.coord x).mul tp
  have d1 : HasDerivAt (fun s => exp (-(lam x * s ^ 2 + b x * s))) (exp (-(lam x * s ^ 2 + b x * s)) * -(2 * lam x * s + b x)) s :=
    ((((hasDerivAt_pow 2 s).const_mul (lam x)).add ((hasDerivAt_id s).const_mul (b x))).neg.exp).congr_deriv (by
      push_cast; simp only [Pi.neg_apply, Pi.add_apply, id]; ring)
  have d2 : HasDerivAt (fun s => wI lam (shb lam b (Pi.single x s)) J (fun φ => φ x * φ y))
      (-(lam x * wI lam (shb lam b (Pi.single x s)) J (fun φ => φ x ^ 2 * (φ x * φ y)))) s := by
    have := integral_deriv (b := b) hl J (Matrix.diagonal (Pi.single x (-(2 * lam x)))) t1 s
    simp only [← weight_shift, pair_shift] at this
    refine this.congr_deriv ?_
    unfold wI
    rw [← integral_const_mul, ← integral_neg]
    congr 1; ext φ; ring
  have sd := schwinger hl hs (shb lam b (Pi.single x s)) x tp (Tame.const (if x = y then 1 else 0)) hp
  have eb : shb lam b (Pi.single x s) x = b x + 2 * lam x * s := by simp [shb]
  rw [eb] at sd
  have e0 : wI lam (shb lam b (Pi.single x s)) J (fun _ => if x = y then 1 else 0) = if x = y then wI lam (shb lam b (Pi.single x s)) J (fun _ => 1) else 0 := by
    split_ifs <;> simp [wI]
  simp only [uu_eq hl, loc_single]
  refine ((d1.mul d2).div_const _).congr_deriv ?_
  have Z := (wI_one_pos hl b J).ne'
  have e1 : ∑ z, J x z * (exp (-(lam x * s ^ 2 + b x * s)) * wI lam (shb lam b (Pi.single x s)) J (fun φ => φ z * φ y) / wI lam b J fun _ => 1)
      = exp (-(lam x * s ^ 2 + b x * s)) * (∑ z, J x z * wI lam (shb lam b (Pi.single x s)) J fun φ => φ z * φ y) / wI lam b J fun _ => 1 := by
    rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun z _ => by ring
  have e2 : (if x = y then ZT lam b J (Pi.single x s) else 0) = exp (-(lam x * s ^ 2 + b x * s)) * wI lam (shb lam b (Pi.single x s)) J (fun _ => if x = y then 1 else 0) / wI lam b J fun _ => 1 := by
    rw [e0]; unfold ZT; rw [loc_single]; split_ifs <;> simp
  rw [e1, e2, ← add_div, ← mul_add, ← sd, ← neg_div]
  congr 1; ring

/-- **The Schwinger-Dyson equation in the local times.** -/
theorem uu_deriv (hl : ∀ i, 0 < lam i) (hs : J.IsSymm) (b : ι → ℝ) (x y : ι) (t : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun s => uu lam b J x y (t + Pi.single x s))
      (-((if x = y then ZT lam b J (t + Pi.single x s) else 0) + ∑ z, J x z * uu lam b J z y (t + Pi.single x s))) s := by
  simp only [uu_add hl, ZT_add hl b t]
  refine ((uu_deriv0 hl hs (shb lam b t) x y s).const_mul (ZT lam b J t)).congr_deriv ?_
  rw [mul_neg, mul_add, Finset.mul_sum]
  congr 2
  · split_ifs <;> simp
  · exact Finset.sum_congr rfl fun z _ => by ring

/-! ### Decay in the local times, and the comparison principle -/

/-- Local times in `B`. -/
def TT (B : Finset ι) (t : ι → ℝ) : Prop := 0 ≤ t ∧ ∀ v, v ∉ B → t v = 0

/-- Decay faster than every exponential. -/
def Dcy (B : Finset ι) (f : (ι → ℝ) → ℝ) : Prop := ∀ c : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, TT B t → |f t| ≤ C * exp (-(c * ∑ i, t i))

section dcy
variable {B : Finset ι}

lemma Dcy.add {f g : (ι → ℝ) → ℝ} (hf : Dcy B f) (hg : Dcy B g) : Dcy B fun t => f t + g t := fun c => by
  obtain ⟨C, C0, h⟩ := hf c
  obtain ⟨D, D0, k⟩ := hg c
  exact ⟨C + D, add_nonneg C0 D0, fun t ht => (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h t ht) (k t ht))⟩

lemma Dcy.mulc {f : (ι → ℝ) → ℝ} (hf : Dcy B f) (a : ℝ) : Dcy B fun t => a * f t := fun c => by
  obtain ⟨C, C0, h⟩ := hf c
  exact ⟨|a| * C, by positivity, fun t ht => by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h t ht) (abs_nonneg _)⟩

lemma Dcy.sum {κ : Type*} (s : Finset κ) {f : κ → (ι → ℝ) → ℝ} (hf : ∀ k, Dcy B (f k)) : Dcy B fun t => ∑ k ∈ s, f k t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun c => ⟨0, le_rfl, fun t _ => by simp⟩
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih

lemma Dcy.time {f : (ι → ℝ) → ℝ} (hf : Dcy B f) (v : ι) : Dcy B fun t => t v * f t := fun c => by
  obtain ⟨C, C0, h⟩ := hf (c + 1)
  refine ⟨C, C0, fun t ht => ?_⟩
  have a : t v ≤ ∑ i, t i := Finset.single_le_sum (fun i _ => ht.1 i) (Finset.mem_univ v)
  have e := add_one_le_exp (∑ i, t i)
  rw [abs_mul, abs_of_nonneg (ht.1 v)]
  calc _ ≤ exp (∑ i, t i) * (C * exp (-((c + 1) * ∑ i, t i))) := mul_le_mul (by linarith) (h t ht) (abs_nonneg _) (exp_pos _).le
    _ = _ := by rw [mul_left_comm, ← exp_add]; congr 2; ring

lemma uu_dcy (hl : ∀ i, 0 < lam i) (b : ι → ℝ) (J : Matrix ι ι ℝ) (x y : ι) : Dcy B (uu lam b J x y) := fun c => by
  obtain ⟨D, D0, h⟩ := loc_le hl b c
  have Z := wI_one_pos hl b J
  have T := (Tame.coord x).mul (Tame.coord y)
  have M0 : 0 ≤ wI lam b J (fun φ => |φ x * φ y|) := integral_nonneg fun φ => mul_nonneg (abs_nonneg _) (exp_pos _).le
  refine ⟨D * wI lam b J (fun φ => |φ x * φ y|) / wI lam b J fun _ => 1, by positivity, fun t ht => ?_⟩
  rw [uu_eq hl, abs_div, abs_of_pos Z, abs_mul, abs_of_pos (loc_pos _ _ _), div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ Z.le
  calc _ ≤ D * exp (-(c * ∑ i, t i)) * wI lam b J (fun φ => |φ x * φ y|) := mul_le_mul (h t) (wI_abs_le hl b ht.1 T) (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma TT.step {t : ι → ℝ} (ht : TT B t) {x : ι} (hx : x ∈ B) {s : ℝ} (hs : 0 ≤ s) : TT B (t + Pi.single x s) := by
  refine ⟨add_nonneg ht.1 (single_nonneg' x hs), fun v hv => ?_⟩
  have h : v ≠ x := fun h => hv (by rw [h]; exact hx)
  simp [ht.2 v hv, h]

/-- **Comparison principle.** -/
theorem cmp_time (hK : EntryNonneg K) {a a' : ι → (ι → ℝ) → ℝ}
    (hd : ∀ x ∈ B, ∀ (t : ι → ℝ) (s : ℝ), HasDerivAt (fun s : ℝ => a x (t + Pi.single x s)) (-(a' x (t + Pi.single x s))) s)
    (hsup : ∀ x ∈ B, ∀ t, TT B t → ∑ z ∈ B, K x z * a z t ≤ a' x t) (dc : ∀ x, Dcy B (a x)) : ∀ x ∈ B, ∀ t, TT B t → 0 ≤ a x t := by
  set S := ∑ x, ∑ z, K x z with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => hK x z
  set c := 2 * (S + 1) with hc
  have c0 : 0 < c := by positivity
  have dc' : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, TT B t → |a x t| ≤ C * exp (-(c * ∑ i, t i)) := fun x => dc x c
  choose C C0 hC using dc'
  have key : ∀ n : ℕ, ∀ x ∈ B, ∀ t, TT B t → -((∑ x, C x) * (1 / 2) ^ n * exp (-(c * ∑ i, t i))) ≤ a x t := by
    intro n
    induction n with
    | zero =>
      intro x _ t ht
      have h1 := (abs_le.1 (hC x t ht)).1
      have h2 : C x ≤ ∑ x, C x := Finset.single_le_sum (fun x _ => C0 x) (Finset.mem_univ x)
      have := mul_le_mul_of_nonneg_right h2 (exp_pos (-(c * ∑ i, t i))).le
      rw [pow_zero, mul_one]; linarith
    | succ n ih =>
      intro x hx t ht
      set M := (∑ x, C x) * (1 / 2) ^ n with hM
      have M0 : 0 ≤ M := mul_nonneg (Finset.sum_nonneg fun x _ => C0 x) (by positivity)
      set E : ℝ → ℝ := fun s => exp (-(c * (∑ i, t i + s))) with hE
      have Es : ∀ s : ℝ, exp (-(c * ∑ i, (t + Pi.single x s : ι → ℝ) i)) = E s := fun s => by
        have : ∑ i, (Pi.single x s : ι → ℝ) i = s := by simp
        simp only [hE, Pi.add_apply, Finset.sum_add_distrib, this]
      set g : ℝ → ℝ := fun s => a x (t + Pi.single x s) + M / 2 * E s with hg
      have dE : ∀ s, HasDerivAt E (-c * E s) s := fun s => by
        have := (((hasDerivAt_id s).const_add (∑ i, t i)).const_mul c).neg.exp
        exact this.congr_deriv (by simp only [hE, Pi.neg_apply, id]; ring)
      have dg : ∀ s, HasDerivAt g (-(a' x (t + Pi.single x s)) + M / 2 * (-c * E s)) s := fun s => (hd x hx t s).add ((dE s).const_mul _)
      have anti : AntitoneOn g (Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s _ => (dg s).continuousAt.continuousWithinAt) (fun s _ => (dg s).differentiableAt.differentiableWithinAt) fun s hs => ?_
        rw [interior_Ici] at hs
        have ht' := ht.step hx (le_of_lt hs)
        rw [(dg s).deriv]
        have h1 := hsup x hx _ ht'
        have h2 : -(S * (M * E s)) ≤ ∑ z ∈ B, K x z * a z (t + Pi.single x s) := by
          have r : ∑ z ∈ B, K x z ≤ S := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun z _ _ => hK x z).trans
            (Finset.single_le_sum (f := fun x => ∑ z, K x z) (fun x _ => Finset.sum_nonneg fun z _ => hK x z) (Finset.mem_univ x))
          have ME : 0 ≤ M * E s := mul_nonneg M0 (exp_pos _).le
          calc -(S * (M * E s)) ≤ -((∑ z ∈ B, K x z) * (M * E s)) := neg_le_neg (mul_le_mul_of_nonneg_right r ME)
            _ = ∑ z ∈ B, K x z * -(M * E s) := by rw [← Finset.sum_mul]; ring
            _ ≤ _ := Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (by have := ih z hz _ ht'; rwa [Es] at this) (hK x z)
        have ME : 0 ≤ M * E s := mul_nonneg M0 (exp_pos _).le
        rw [hc]; nlinarith
      have lim : Tendsto g atTop (𝓝 0) := by
        have l1 : Tendsto E atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_left _ _ tendsto_id).const_mul_atTop c0)
        have l2 : Tendsto (fun s => a x (t + Pi.single x s)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (by simpa using l1.const_mul (C x))
          filter_upwards [eventually_ge_atTop 0] with s hs
          have := hC x _ (ht.step hx hs)
          rwa [Es] at this
        simpa using l2.add (l1.const_mul (M / 2))
      have g0 : 0 ≤ g 0 := by
        refine le_of_tendsto lim ?_
        filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
        exact anti (mem_Ici.2 (le_refl (0:ℝ))) (mem_Ici.2 hs) hs
      have e0 : g 0 = a x t + M / 2 * exp (-(c * ∑ i, t i)) := by simp [hg, hE]
      rw [e0] at g0
      rw [pow_succ]
      have : (∑ x, C x) * ((1 / 2) ^ n * (1 / 2)) = M / 2 := by rw [hM]; ring
      rw [this]; linarith
  intro x hx t ht
  have l : Tendsto (fun n : ℕ => -((∑ x, C x) * (1 / 2) ^ n * exp (-(c * ∑ i, t i)))) atTop (𝓝 0) := by
    have := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (∑ x, C x)).mul_const (exp (-(c * ∑ i, t i)))).neg
    simpa using this
  exact le_of_tendsto' l fun n => key n x hx t ht

end dcy

end DSTriviality.PhiFour
