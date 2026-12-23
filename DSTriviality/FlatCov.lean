module

public import DSTriviality.NearThm
public import DSTriviality.OSGauss

/-!
# The covariance of the scaling limits

`cov S L f g = ∑ f(x/L) g(y/L) S(x - y) / Σ_L` is the covariance of the smeared fields `T_{f,L}` for a lattice model with two-point function `S`.
`cov_lim`: for two-point functions with `Two` (the sliding-scale infrared bound, reflection positivity and the symmetries of the lattice) and `L_n → ∞` there
is a subsequence along which `cov` converges for all test functions, and the limit has all properties in `FlatTriviality.EuclidCov`.
Translations by real vectors are symmetries of the limit since lattice translations are symmetries for each `n`.
-/

@[expose] public section

open Finset Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace DSTriviality.Flat

open Current FlatTriviality OS

/-- The reflection of time on the lattice. -/
def th (x : Z4) : Z4 := Function.update x 0 (-x 0)

/-- What is used about the two-point function. -/
structure Two (S : Z4 → ℝ) : Prop where
  pos : ∀ v, 0 < S v
  slide : Slide S cSl
  cube : ∀ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤˣ) (x : Z4), S (fun i => (s i : ℤ) * x (σ i)) = S x
  psd : ∀ (V : Finset Z4) (c : Z4 → ℝ), 0 ≤ ∑ x ∈ V, ∑ y ∈ V, c x * c y * S (x - y)
  rp : ∀ (V : Finset Z4) (c : Z4 → ℝ), (∀ x ∈ V, 0 < x 0) → 0 ≤ ∑ x ∈ V, ∑ y ∈ V, c x * c y * S (x - th y)

/-- The variance of the sum over the box. -/
noncomputable def sg (S : Z4 → ℝ) (L : ℕ) : ℝ := ∑ x ∈ zb L, ∑ y ∈ zb L, S (x - y)

/-- The covariance of the smeared fields. -/
noncomputable def cov (S : Z4 → ℝ) (L : ℕ) (f g : Test) : ℝ := (∑' x : Z4, ∑' y : Z4, f (pt L x) * g (pt L y) * S (x - y)) / sg S L

section fin
variable {S : Z4 → ℝ} {L : ℕ}

lemma cov_sum {V : Finset Z4} {f g : Test} (hf : ∀ x ∉ V, f (pt L x) = 0) (hg : ∀ x ∉ V, g (pt L x) = 0) :
    cov S L f g = (∑ x ∈ V, ∑ y ∈ V, f (pt L x) * g (pt L y) * S (x - y)) / sg S L := by
  unfold cov
  rw [tsum_eq_sum (s := V) fun x hx => by simp [hf x hx]]
  congr 1
  exact sum_congr rfl fun x _ => tsum_eq_sum fun y hy => by rw [hg y hy, mul_zero, zero_mul]

lemma supp (hL : 1 ≤ L) (f : Test) : ∃ V : Finset Z4, ∀ x ∉ V, f (pt L x) = 0 := pt_fin f.hasCompactSupport hL

variable (T : Two S)
include T

lemma S_neg (x : Z4) : S (-x) = S x := by
  have := T.cube 1 (fun _ => -1) x
  rw [← this]; congr 1; ext i; simp

lemma sg_pos : 0 < sg S L := sum_pos (fun x _ => sum_pos (fun y _ => T.pos _) ⟨0, mem_zb.2 (by rw [nrm_zero]; omega)⟩) ⟨0, mem_zb.2 (by rw [nrm_zero]; omega)⟩

lemma cov_symm (f g : Test) (hL : 1 ≤ L) : cov S L f g = cov S L g f := by
  obtain ⟨V, hV⟩ := supp hL f
  obtain ⟨W, hW⟩ := supp hL g
  have a : ∀ x ∉ V ∪ W, f (pt L x) = 0 := fun x hx => hV x fun k => hx (mem_union_left _ k)
  have b : ∀ x ∉ V ∪ W, g (pt L x) = 0 := fun x hx => hW x fun k => hx (mem_union_right _ k)
  rw [cov_sum a b, cov_sum b a, sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← S_neg T (x - y), neg_sub]; ring

omit T in
lemma cov_add (f g k : Test) (hL : 1 ≤ L) : cov S L (f + g) k = cov S L f k + cov S L g k := by
  classical
  obtain ⟨V, hV⟩ := supp hL f
  obtain ⟨W, hW⟩ := supp hL g
  obtain ⟨U, hU⟩ := supp hL k
  have a : ∀ x ∉ V ∪ W ∪ U, f (pt L x) = 0 := fun x hx => hV x fun k => hx (by simp [k])
  have b : ∀ x ∉ V ∪ W ∪ U, g (pt L x) = 0 := fun x hx => hW x fun k => hx (by simp [k])
  have c : ∀ x ∉ V ∪ W ∪ U, k (pt L x) = 0 := fun x hx => hU x fun k => hx (by simp [k])
  have d : ∀ x ∉ V ∪ W ∪ U, (f + g) (pt L x) = 0 := fun x hx => by rw [CompactlySupportedContinuousMap.add_apply, a x hx, b x hx, add_zero]
  rw [cov_sum a c, cov_sum b c, cov_sum d c, ← add_div]
  congr 1
  simp only [← sum_add_distrib, CompactlySupportedContinuousMap.add_apply]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

omit T in
lemma cov_smul (r : ℝ) (f k : Test) : cov S L (r • f) k = r * cov S L f k := by
  unfold cov
  rw [mul_div_assoc', ← tsum_mul_left]
  congr 1
  refine tsum_congr fun x => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun y => by rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]; ring

lemma cov_nonneg (f : Test) (hL : 1 ≤ L) : 0 ≤ cov S L f f := by
  obtain ⟨V, hV⟩ := supp hL f
  rw [cov_sum hV hV]
  exact div_nonneg (T.psd V fun x => f (pt L x)) (sg_pos T).le

/-- A bijection of the lattice that keeps `S (x - y)` is a symmetry. -/
lemma cov_equiv (e : Z4 ≃ Z4) (he : ∀ x y, S (e x - e y) = S (x - y)) (f g f' g' : Test) (hf : ∀ x, f' (pt L x) = f (pt L (e x))) (hg : ∀ x, g' (pt L x) = g (pt L (e x))) :
    cov S L f' g' = cov S L f g := by
  unfold cov
  congr 1
  rw [← e.tsum_eq fun x => ∑' y : Z4, f (pt L x) * g (pt L y) * S (x - y)]
  refine tsum_congr fun x => ?_
  rw [← e.tsum_eq fun y => f (pt L (e x)) * g (pt L y) * S (e x - y)]
  exact tsum_congr fun y => by rw [hf, hg, he]

/-- The symmetries of the cube. -/
lemma cov_cube (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤˣ) (f g : Test) : cov S L (f.comp (cubeSym σ s)) (g.comp (cubeSym σ s)) = cov S L f g := by
  let e : Z4 ≃ Z4 := ⟨fun x i => (s i : ℤ) * x (σ i), fun x i => (s (σ.symm i) : ℤ) * x (σ.symm i),
    fun x => by ext i; rcases Int.units_eq_one_or (s (σ.symm i)) with h | h <;> simp [h], fun x => by ext i; rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]⟩
  have p : ∀ x, cubeSym σ s (pt L x) = pt L (e x) := fun x => by
    ext i
    change ((s i : ℤ) : ℝ) * ((x (σ i) : ℝ) / L) = (((s i : ℤ) * x (σ i) : ℤ) : ℝ) / L
    push_cast; ring
  refine cov_equiv T e (fun x y => ?_) f g _ _ (fun x => ?_) fun x => ?_
  · rw [← T.cube σ s (x - y)]; congr 1; ext i
    change (s i : ℤ) * x (σ i) - (s i : ℤ) * y (σ i) = (s i : ℤ) * (x (σ i) - y (σ i)); ring
  · rw [comp_apply, p]
  · rw [comp_apply, p]

/-- Translations by lattice vectors. -/
lemma cov_transl (m : Z4) (f g : Test) : cov S L (shift (pt L m) f) (shift (pt L m) g) = cov S L f g := by
  have p : ∀ x, pt L x - pt L m = pt L (x - m) := fun x => by ext i; simp [pt]; ring
  refine cov_equiv T (Equiv.subRight m) (fun x y => ?_) f g _ _ (fun x => ?_) fun x => ?_
  · congr 1; simp
  · rw [shift_apply, p]; rfl
  · rw [shift_apply, p]; rfl

/-- Reflection positivity. -/
lemma cov_rp (hL : 1 ≤ L) {f : Test} (hf : PosTime f) : 0 ≤ cov S L (timeRefl f) f := by
  classical
  obtain ⟨V, hV⟩ := supp hL f
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have tt : ∀ x : Z4, th (th x) = x := fun x => by simp [th]
  have p : ∀ x, timeRefl f (pt L x) = f (pt L (th x)) := fun x => by
    rw [refl_apply]; congr 1; ext i
    by_cases h : i = 0
    · subst h; simp [pt, th]; ring
    · simp [pt, th, Function.update_of_ne h]
  have thS : ∀ x y, S (th x - y) = S (x - th y) := fun x y => by
    rw [← T.cube 1 (Function.update 1 0 (-1)) (x - th y)]
    congr 1; ext i
    by_cases h : i = 0
    · subst h; simp [th]; ring
    · simp [th, Function.update_of_ne h]
  set V' := V.filter fun x => 0 < x 0 with hV'
  have z : ∀ x ∉ V', f (pt L x) = 0 := fun x hx => by
    by_contra k
    have := hf _ k
    refine hx (mem_filter.2 ⟨by_contra fun h => k (hV x h), ?_⟩)
    have : 0 < (x 0 : ℝ) / L := this
    exact_mod_cast (div_pos_iff_of_pos_right L0).1 this
  refine div_nonneg ?_ (sg_pos T).le
  let e : Z4 ≃ Z4 := ⟨th, th, tt, tt⟩
  rw [← e.tsum_eq fun x => ∑' y : Z4, timeRefl f (pt L x) * f (pt L y) * S (x - y)]
  change 0 ≤ ∑' x : Z4, ∑' y : Z4, timeRefl f (pt L (th x)) * f (pt L y) * S (th x - y)
  simp only [p, tt, thS]
  rw [tsum_eq_sum (s := V') fun x hx => by simp [z x hx]]
  refine (T.rp V' (fun x => f (pt L x)) fun x hx => (mem_filter.1 hx).2).trans_eq ?_
  exact sum_congr rfl fun x _ => (tsum_eq_sum fun y hy => by rw [z y hy, mul_zero, zero_mul]).symm

/-- The variance in a larger box, from the sliding-scale infrared bound. -/
lemma box_up (hL : 2 ≤ L) {R : ℕ} (hR : 1 ≤ R) : ∑ x ∈ zb (R * L), ∑ y ∈ zb (R * L), S (x - y) ≤ 2916 * R ^ 6 * cSl * sg S L := by
  have cp := cSl_pos
  set h := L / 2 with hh
  have h1 : 1 ≤ h := by omega
  have h0 : (0 : ℝ) < h := by exact_mod_cast h1
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have R1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h2 : (L : ℝ) ≤ 2 * h + 1 := by exact_mod_cast (by omega : L ≤ 2 * h + 1)
  have h3 : (L : ℝ) ≤ 3 * h := by exact_mod_cast (by omega : L ≤ 3 * h)
  have χ0 : 0 ≤ chiB S h := chiB_nonneg (fun v => (T.pos v).le) _
  -- the lower bound
  have low : (L : ℝ) ^ 4 * chiB S h ≤ sg S L := by
    have one : ∀ x ∈ zb h, chiB S h ≤ ∑ y ∈ zb L, S (x - y) := fun x hx => by
      have e : chiB S h = ∑ y ∈ (zb h).image fun v => x - v, S (x - y) := by
        rw [sum_image fun u _ v _ k => sub_right_injective k]
        exact sum_congr rfl fun v _ => by rw [sub_sub_cancel]
      rw [e]
      refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun v hv => ?_) fun _ _ _ => (T.pos _).le
      refine mem_zb.2 (nrm_le.2 fun i => ?_)
      have a := nrm_le.1 (mem_zb.1 hx) i
      have b := nrm_le.1 (mem_zb.1 hv) i
      rw [Pi.sub_apply]; omega
    have s := card_nsmul_le_sum _ _ _ one
    rw [zb_card, nsmul_eq_mul] at s
    push_cast at s
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ L0.le h2 4) χ0).trans (s.trans ?_)
    exact sum_le_sum_of_subset_of_nonneg (zb_sub (by omega)) fun _ _ _ => sum_nonneg fun _ _ => (T.pos _).le
  -- the upper bound
  have up : ∑ x ∈ zb (R * L), ∑ y ∈ zb (R * L), S (x - y) ≤ (2 * (R * L : ℕ) + 1 : ℝ) ^ 4 * chiB S (2 * (R * L)) := by
    have one : ∀ x ∈ zb (R * L), ∑ y ∈ zb (R * L), S (x - y) ≤ chiB S (2 * (R * L)) := fun x hx => by
      have e : ∑ y ∈ zb (R * L), S (x - y) = ∑ v ∈ (zb (R * L)).image fun y => x - y, S v := (sum_image fun u _ v _ k => sub_right_injective k).symm
      rw [e]
      refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun v hv => ?_) fun _ _ _ => (T.pos _).le
      refine mem_zb.2 (nrm_le.2 fun i => ?_)
      have a := nrm_le.1 (mem_zb.1 hx) i
      have b := nrm_le.1 (mem_zb.1 hv) i
      rw [Pi.sub_apply]; omega
    have s := sum_le_card_nsmul _ _ _ one
    rw [zb_card, nsmul_eq_mul] at s
    push_cast at s ⊢
    exact s
  have RL : L ≤ R * L := Nat.le_mul_of_pos_left L hR
  have sl := T.slide h (2 * (R * L)) h1 (by omega)
  have p0 : (0 : ℝ) < ((2 * (R * L) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * (R * L))
  rw [div_le_iff₀ (by positivity)] at sl
  have q : cSl * (chiB S h / (h : ℝ) ^ 2) * ((2 * (R * L) : ℕ) : ℝ) ^ 2 ≤ 36 * R ^ 2 * cSl * chiB S h := by
    have : ((2 * (R * L) : ℕ) : ℝ) ^ 2 ≤ 36 * R ^ 2 * (h : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (show ((2 * (R * L) : ℕ) : ℝ) ≤ 6 * R * h by push_cast; nlinarith) 2
      refine this.trans_eq (by ring)
    calc _ ≤ cSl * (chiB S h / (h : ℝ) ^ 2) * (36 * R ^ 2 * (h : ℝ) ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by field_simp
  have c4 : (2 * (R * L : ℕ) + 1 : ℝ) ^ 4 ≤ 81 * R ^ 4 * L ^ 4 := by
    have l1 : (1 : ℝ) ≤ R * L := by exact_mod_cast (by omega : 1 ≤ R * L)
    refine (pow_le_pow_left₀ (by positivity) (show (2 * (R * L : ℕ) + 1 : ℝ) ≤ 3 * (R * L) by push_cast; linarith) 4).trans_eq (by ring)
  calc _ ≤ (81 * R ^ 4 * L ^ 4 : ℝ) * (36 * R ^ 2 * cSl * chiB S h) := up.trans (mul_le_mul c4 (sl.trans q) (chiB_nonneg (fun v => (T.pos v).le) _) (by positivity))
    _ = 2916 * R ^ 6 * cSl * (L ^ 4 * chiB S h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)

/-- The bound on the covariance. -/
lemma cov_bound (hL : 2 ≤ L) {R : ℕ} (hR : 1 ≤ R) {f g : Test} (hf : ∀ y, f y ≠ 0 → ‖y‖ ≤ R) (hg : ∀ y, g y ≠ 0 → ‖y‖ ≤ R) {M N : ℝ} (hM : ∀ y, |f y| ≤ M) (hN : ∀ y, |g y| ≤ N) :
    |cov S L f g| ≤ 2916 * R ^ 6 * cSl * M * N := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have N0 : 0 ≤ N := (abs_nonneg _).trans (hN 0)
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have z : ∀ {f : Test}, (∀ y, f y ≠ 0 → ‖y‖ ≤ R) → ∀ x ∉ zb (R * L), f (pt L x) = 0 := fun hf x hx => by_contra fun k => hx (mem_zb.2 (nrm_le.2 fun i => by
    have := (norm_le_pi_norm (pt L x) i).trans (hf _ k)
    rw [Real.norm_eq_abs, pt, abs_div, Nat.abs_cast, div_le_iff₀ L0] at this
    have e : |(x i : ℝ)| = ((x i).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e] at this
    exact_mod_cast this))
  have s0 := sg_pos (L := L) T
  rw [cov_sum (z hf) (z hg), abs_div, abs_of_pos s0, div_le_iff₀ s0]
  have b := box_up T hL hR
  calc _ ≤ ∑ x ∈ zb (R * L), ∑ y ∈ zb (R * L), M * N * S (x - y) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_))
        rw [abs_mul, abs_mul, abs_of_pos (T.pos _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hM _) (hN _) (abs_nonneg _) M0) (T.pos _).le
    _ = M * N * ∑ x ∈ zb (R * L), ∑ y ∈ zb (R * L), S (x - y) := by simp only [mul_sum]
    _ ≤ M * N * (2916 * R ^ 6 * cSl * sg S L) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by ring

/-- The limits are not zero. -/
lemma cov_low (hL : 1 ≤ L) {f : Test} (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, (∀ i, |y i| ≤ 1) → 1 ≤ f y) : 1 ≤ cov S L f f := by
  classical
  obtain ⟨V, hV⟩ := supp hL f
  have a : ∀ x ∉ V ∪ zb L, f (pt L x) = 0 := fun x hx => hV x fun k => hx (mem_union_left _ k)
  rw [cov_sum a a, one_le_div (sg_pos T)]
  have o : ∀ x ∈ zb L, 1 ≤ f (pt L x) := fun x hx => h1 _ fun i => by
    rw [pt, abs_div, Nat.abs_cast, div_le_one (by exact_mod_cast hL)]
    have := nrm_le.1 (mem_zb.1 hx) i
    have e : |(x i : ℝ)| = ((x i).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e]; exact_mod_cast this
  have n : ∀ x y, 0 ≤ f (pt L x) * f (pt L y) * S (x - y) := fun x y => mul_nonneg (mul_nonneg (h0 _) (h0 _)) (T.pos _).le
  calc sg S L ≤ ∑ x ∈ zb L, ∑ y ∈ zb L, f (pt L x) * f (pt L y) * S (x - y) := sum_le_sum fun x hx => sum_le_sum fun y hy =>
        le_mul_of_one_le_left (T.pos _).le (one_le_mul_of_one_le_of_one_le (o x hx) (o y hy))
    _ ≤ ∑ x ∈ zb L, ∑ y ∈ V ∪ zb L, f (pt L x) * f (pt L y) * S (x - y) := sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg subset_union_right fun y _ _ => n x y
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset_union_right fun x _ _ => sum_nonneg fun y _ => n x y

end fin

end DSTriviality.Flat
