import FixedCoupling.RgMom2

/-!
`notes/t3_covariance.md`, **Lemma 2** (Sobolev bound with sums), on the torus `(ℤ/M)⁴`: `mom_lemma2`.

`B` is a set of at most `m` blocks of side `R` (given by their corners `b`), `Y` any set in the union of the cubes
`b + [-16R, 17R)⁴`, that is, of the blocks at distance at most 16 from `b`. Then
`‖f‖²_(l,Φ(Y)) ≤ C(P,m) l⁻² R⁻⁴ ∑_(q ≤ P+4) R^(2q) ∑_(x ∈ ⋃ b*) |D^q f(x)|²`, `b* = b + [-(32+P)R, (33+P)R)⁴`,
the union of the blocks at distance at most `32 + P`.

* `m = 1` is the statement for one block and `b^□` (distance 15) or `b^(□,1)` (distance 16).
* `m = 16` is the statement for a small polymer, `Y^□` or `Y^(□,1)`. Connectedness is not used, and the constant
  depends on the number of the blocks.

Differences from the text: the side `R` is any positive integer (the text: `L^j`), and of `L` and `N` only
`36 R + 2P ≤ M` is used. The derivatives are counted as in `RgNorm4`: all products of forward and backward
differences, so each multi-index occurs several times. Torus only.
-/

open Finset
open scoped NNReal ContDiff

namespace Rg

/-! ### One variable -/

section one
variable {d : ℕ}

/-- The differences with step `h` in the direction `i`, of a function of the coordinate `i`. -/
def mom_dw (i : Fin d) (h : ℝ) : List (Fin d × Bool) → (ℝ → ℝ) → ℝ → ℝ
  | [], g => g
  | e :: l, g => if e.1 = i then
      fun t => mom_dw i h l g (t + (if e.2 then 1 else -1) * h) - mom_dw i h l g t else fun _ => 0

lemma mom_dw_bound (i : Fin d) {h : ℝ} (hh : 0 ≤ h) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {P : ℕ} {B : ℝ}
    (hB : ∀ m ≤ P, ∀ t, |iteratedDeriv m g t| ≤ B) (l : List (Fin d × Bool)) :
    ContDiff ℝ ∞ (mom_dw i h l g) ∧ ∀ m, m + l.length ≤ P → ∀ t,
      |iteratedDeriv m (mom_dw i h l g) t| ≤ B * h ^ l.length := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  induction l with
  | nil => exact ⟨hg, fun m hm t => by simpa [mom_dw] using hB m (by simpa using hm) t⟩
  | cons e l ih =>
    obtain ⟨h1, h2⟩ := ih
    by_cases he : e.1 = i
    · simp only [mom_dw, he, ite_true]
      set s : ℝ := (if e.2 then 1 else -1) * h with hs
      have hs1 : |s| = h := by rw [hs, abs_mul, abs_of_nonneg hh]; split_ifs <;> simp
      have h3 : ContDiff ℝ ∞ fun t => mom_dw i h l g (t + s) := h1.comp (contDiff_id.add contDiff_const)
      refine ⟨h3.sub h1, fun m hm t => ?_⟩
      have hm' : (m : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
      have e1 : iteratedDeriv m (fun t => mom_dw i h l g (t + s) - mom_dw i h l g t) t =
          iteratedDeriv m (mom_dw i h l g) (t + s) - iteratedDeriv m (mom_dw i h l g) t := by
        have := iteratedDeriv_fun_sub (n := m) (x := t) (h3.contDiffAt.of_le hm') (h1.contDiffAt.of_le hm')
        rw [this, iteratedDeriv_comp_add_const]
      have hd : Differentiable ℝ (iteratedDeriv m (mom_dw i h l g)) :=
        h1.differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_top m)
      have h4 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.univ)
        (f := iteratedDeriv m (mom_dw i h l g)) (C := B * h ^ l.length) (x := t) (y := t + s)
        (fun x _ => hd x) (fun x _ => by
          rw [← iteratedDeriv_succ, Real.norm_eq_abs]
          exact h2 (m + 1) (by simp only [List.length_cons] at hm; omega) x) convex_univ trivial trivial
      rw [e1, ← Real.norm_eq_abs]
      refine h4.trans (le_of_eq ?_)
      rw [add_sub_cancel_left, Real.norm_eq_abs, hs1, List.length_cons, pow_succ, mul_assoc]
    · simp only [mom_dw, he, ite_false]
      refine ⟨contDiff_const, fun m _ t => ?_⟩
      have : iteratedDeriv m (fun _ : ℝ => (0:ℝ)) t = 0 := by
        simp [iteratedDeriv_const]
      rw [this, abs_zero]; positivity

/-- A smooth function, 1 on `[-16, 17]` and 0 outside `(-17, 18)`. -/
noncomputable def mom_cut (t : ℝ) : ℝ := Real.smoothTransition (t + 17) * Real.smoothTransition (18 - t)

lemma mom_cut_smooth : ContDiff ℝ ∞ mom_cut :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

lemma mom_cut_one {t : ℝ} (h1 : -16 ≤ t) (h2 : t ≤ 17) : mom_cut t = 1 := by
  rw [mom_cut, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma mom_cut_zero {t : ℝ} (h : t ≤ -17 ∨ 18 ≤ t) : mom_cut t = 0 := by
  rcases h with h | h
  · rw [mom_cut, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [mom_cut, Real.smoothTransition.zero_of_nonpos (by linarith : 18 - t ≤ 0), mul_zero]

lemma mom_cut_bound (P : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ m ≤ P, ∀ t, |iteratedDeriv m mom_cut t| ≤ B := by
  have hs : HasCompactSupport mom_cut := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-17:ℝ)) (b := 18)) fun t ht => mom_cut_zero ?_
    by_contra hc
    push Not at hc
    exact ht ⟨hc.1.le, hc.2.le⟩
  have h1 : ∀ m : ℕ, ∃ B : ℝ, ∀ t, |iteratedDeriv m mom_cut t| ≤ B := fun m => by
    have hc : Continuous (iteratedDeriv m mom_cut) :=
      mom_cut_smooth.continuous_iteratedDeriv m (by exact_mod_cast le_top)
    have hcs : HasCompactSupport (iteratedDeriv m mom_cut) := by
      induction m with
      | zero => simpa using hs
      | succ m ih =>
        rw [iteratedDeriv_succ]
        exact (ih (mom_cut_smooth.continuous_iteratedDeriv m (by exact_mod_cast le_top))).deriv
    obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hc
    exact ⟨B, hB⟩
  choose B hB using h1
  refine ⟨1 + ∑ m ∈ range (P + 1), |B m|, by
    have : 0 ≤ ∑ m ∈ range (P + 1), |B m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith, fun m hm t => ?_⟩
  have := Finset.single_le_sum (f := fun m => |B m|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  linarith [hB m t, le_abs_self (B m)]

end one

/-! ### Cutoff functions on the torus -/

section cls
variable {d M : ℕ}

/-- All differences of order at most `P` are at most `A r^q`. -/
def mom_cl (P : ℕ) (A r : ℝ) (u : norm_Site d M → ℝ) : Prop :=
  ∀ l : List (Fin d × Bool), l.length ≤ P → ∀ x, |mom_D l u x| ≤ A * r ^ l.length

variable {P : ℕ} {A A' r : ℝ} {u v : norm_Site d M → ℝ}

lemma mom_cl.mul (hA : 0 ≤ A) (hA' : 0 ≤ A') (hr : 0 ≤ r) (hu : mom_cl P A r u) (hv : mom_cl P A' r v) :
    mom_cl P (2 ^ P * (A * A')) r (u * v) := fun l hl x => by
  refine (mom_leib l u v r (A * A') (fun l₁ l₂ h12 y => ?_) x).trans ?_
  · refine (mul_le_mul (hu l₁ (by omega) _) (hv l₂ (by omega) _) (abs_nonneg _) (by positivity)).trans
      (le_of_eq ?_)
    rw [pow_add]; ring
  · have : (2:ℝ) ^ l.length ≤ 2 ^ P := pow_le_pow_right₀ (by norm_num) hl
    gcongr

lemma mom_cl_one (hr : 0 ≤ r) : mom_cl P 1 r (1 : norm_Site d M → ℝ) := fun l _ x => by
  have : ∀ l : List (Fin d × Bool), l ≠ [] → mom_D l (1 : norm_Site d M → ℝ) = 0 := by
    intro l hl
    induction l with
    | nil => exact absurd rfl hl
    | cons e l ih =>
      ext x
      rw [mom_D_cons, mom_diff_apply]
      by_cases h : l = []
      · subst h; simp
      · rw [ih h]; simp
  by_cases h : l = []
  · subst h; simp
  · rw [this l h]; simp; positivity

lemma mom_cl.sub (hu : mom_cl P A r u) (hv : mom_cl P A' r v) : mom_cl P (A + A') r (u - v) :=
  fun l hl x => by
    rw [map_sub, Pi.sub_apply, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hu l hl x) (hv l hl x))

lemma mom_cl.mono (hr : 0 ≤ r) (h : A ≤ A') (hu : mom_cl P A r u) : mom_cl P A' r u :=
  fun l hl x => (hu l hl x).trans (by gcongr)

lemma mom_cl_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → norm_Site d M → ℝ) (hA : 0 ≤ A)
    (hr : 0 ≤ r) (h : ∀ i ∈ s, mom_cl P A r (w i)) : mom_cl P ((2 ^ P * A) ^ s.card) r (∏ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simpa using mom_cl_one hr
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have := (h i (Finset.mem_insert_self _ _)).mul hA (by positivity) hr
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine this.mono hr (le_of_eq ?_)
    rw [pow_succ]; ring

variable [NeZero M]

/-- The cutoff in one coordinate, around `z`. -/
noncomputable def mom_chi1 (R : ℕ) (z : norm_Site d M) (i : Fin d) (x : norm_Site d M) : ℝ :=
  mom_cut (((x i - z i).valMinAbs : ℝ) / R)

omit [NeZero M] in
lemma mom_vma {k : ℤ} (v : ZMod M) (hv : v = (k : ZMod M)) :
    v.valMinAbs = k ∨ (M : ℤ) ≤ |v.valMinAbs| + |k| := by
  have h1 : ((v.valMinAbs : ℤ) : ZMod M) = (k : ZMod M) := by rw [ZMod.coe_valMinAbs, hv]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  obtain ⟨c, hc⟩ := h1
  by_cases h0 : c = 0
  · left; subst h0; linarith
  · right
    have h2 : (M : ℤ) ≤ |k - v.valMinAbs| := by
      rw [hc, abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs h0)
    have := abs_sub k v.valMinAbs
    linarith

lemma mom_vma_le (v : ZMod M) : 2 * |v.valMinAbs| ≤ M := by
  have := ZMod.natAbs_valMinAbs_le v
  rw [Int.abs_eq_natAbs]; omega

lemma mom_chi1_D {R : ℕ} (hR : 0 < R) (hM : 36 * R ≤ M) (z : norm_Site d M) (i : Fin d)
    (l : List (Fin d × Bool)) (k : ℤ) (hk : |k| + l.length + 18 * R ≤ M) (x : norm_Site d M)
    (hx : x i - z i = (k : ZMod M)) :
    mom_D l (mom_chi1 R z i) x = mom_dw i (R : ℝ)⁻¹ l mom_cut (k / R) := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  induction l generalizing k x with
  | nil =>
    rw [mom_D_nil, mom_chi1, mom_dw]
    rcases mom_vma _ hx with h | h
    · rw [h]
    · have h0 : ∀ m : ℤ, 18 * (R : ℤ) ≤ |m| → mom_cut ((m : ℝ) / R) = 0 := fun m hm => by
        refine mom_cut_zero ?_
        rcases le_abs'.1 hm with h | h
        · left
          have h' : (m : ℝ) ≤ -(18 * R) := by exact_mod_cast h
          rw [div_le_iff₀ hR']; linarith
        · right
          have h' : (18 * R : ℝ) ≤ m := by exact_mod_cast h
          rwa [le_div_iff₀ hR']
      have h2 := mom_vma_le (x i - z i)
      simp only [List.length_nil, Nat.cast_zero, add_zero] at hk
      rw [h0 _ (by linarith), h0 _ (by omega)]
  | cons e l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hk
    rw [mom_D_cons, mom_diff_apply, ih k (by linarith) x hx]
    by_cases he : e.1 = i
    · have h1 := ih (k + if e.2 then 1 else -1) (by
        have : |k + if e.2 then 1 else -1| ≤ |k| + 1 :=
          (abs_add_le _ _).trans (by split_ifs <;> simp)
        linarith) (x + mom_pr M (mom_st e)) (by
        have : mom_st e i = if e.2 then 1 else -1 := by rw [mom_st, ← he, Pi.single_eq_same]
        rw [Pi.add_apply, mom_pr_apply, this, add_sub_right_comm, hx]; push_cast; rfl)
      rw [h1]
      simp only [mom_dw, he, ite_true]
      congr 2
      push_cast
      rw [add_div, div_eq_mul_inv ((if e.2 then (1:ℝ) else -1))]
    · have h1 := ih k (by linarith) (x + mom_pr M (mom_st e)) (by
        have : mom_st e i = 0 := by rw [mom_st, Pi.single_eq_of_ne (Ne.symm he)]
        rw [Pi.add_apply, mom_pr_apply, this, Int.cast_zero, add_zero, hx])
      rw [h1]
      simp [mom_dw, he]

lemma mom_chi1_cl {R : ℕ} (hR : 0 < R) (hM : 36 * R + 2 * P ≤ M) {B : ℝ}
    (hB : ∀ m ≤ P, ∀ t, |iteratedDeriv m mom_cut t| ≤ B) (z : norm_Site d M) (i : Fin d) :
    mom_cl P B (R : ℝ)⁻¹ (mom_chi1 R z i) := fun l hl x => by
  rw [mom_chi1_D hR (by omega) z i l (x i - z i).valMinAbs ?_ x (ZMod.coe_valMinAbs _).symm]
  · have := (mom_dw_bound i (h := (R:ℝ)⁻¹) (by positivity) mom_cut_smooth hB l).2 0 (by omega)
      (((x i - z i).valMinAbs : ℝ) / R)
    simpa using this
  · have := mom_vma_le (x i - z i)
    have h2 : 36 * (R:ℤ) + 2 * P ≤ M := by exact_mod_cast hM
    have h3 : (l.length : ℤ) ≤ P := by exact_mod_cast hl
    linarith

/-- The cutoff function of a set of blocks. -/
noncomputable def mom_chi (R : ℕ) (B : Finset (norm_Site d M)) : norm_Site d M → ℝ :=
  1 - ∏ b ∈ B, (1 - ∏ i, mom_chi1 R b i)

lemma mom_chi_one {R : ℕ} (hR : 0 < R) (hM : 36 * R ≤ M) {B : Finset (norm_Site d M)}
    {b x : norm_Site d M} (hb : b ∈ B) (hx : x ∈ mom_box b (-16 * R) (17 * R)) : mom_chi R B x = 1 := by
  obtain ⟨k, hk, rfl⟩ := mom_mem_box.1 hx
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h1 : ∀ i, mom_chi1 R b i (b + mom_pr M k) = 1 := fun i => by
    have e1 : (b + mom_pr M k) i - b i = (k i : ZMod M) := by
      rw [Pi.add_apply, mom_pr_apply, add_sub_cancel_left]
    have hki := hk i
    have h2 : |k i| ≤ 17 * R := abs_le.2 ⟨by linarith, hki.2.le⟩
    have h3 := mom_vma_le ((b + mom_pr M k) i - b i)
    rcases mom_vma _ e1 with h | h
    · rw [mom_chi1, h]
      have a1 : (-16 * R : ℝ) ≤ k i := by exact_mod_cast hki.1
      have a2 : (k i : ℝ) ≤ 17 * R := by exact_mod_cast hki.2.le
      refine mom_cut_one ?_ ?_
      · rw [le_div_iff₀ hR']; exact a1
      · rw [div_le_iff₀ hR']; exact a2
    · omega
  rw [mom_chi, Pi.sub_apply, Finset.prod_apply, Finset.prod_eq_zero hb, sub_zero, Pi.one_apply]
  rw [Pi.sub_apply, Finset.prod_apply, Pi.one_apply, Finset.prod_eq_one fun i _ => h1 i, sub_self]

lemma mom_chi_supp {R : ℕ} (hR : 0 < R) {B : Finset (norm_Site d M)} {x : norm_Site d M}
    (hx : mom_chi R B x ≠ 0) : ∃ b ∈ B, x ∈ mom_box b (-17 * R) (18 * R) := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  by_contra hc
  push Not at hc
  apply hx
  rw [mom_chi, Pi.sub_apply, Finset.prod_apply, Finset.prod_eq_one, Pi.one_apply, sub_self]
  intro b hb
  rw [Pi.sub_apply, Finset.prod_apply, Pi.one_apply, sub_eq_self]
  by_contra h0
  refine hc b hb (mom_mem_box.2 ⟨fun i => (x i - b i).valMinAbs, fun i => ?_, ?_⟩)
  · have h1 : mom_chi1 R b i x ≠ 0 := fun h => h0 (Finset.prod_eq_zero (Finset.mem_univ i) h)
    by_contra h2
    refine h1 (mom_cut_zero ?_)
    by_cases h3 : -17 * (R:ℤ) ≤ (x i - b i).valMinAbs
    · right
      have h4 : 18 * (R:ℤ) ≤ (x i - b i).valMinAbs := by
        by_contra h5; exact h2 ⟨h3, not_le.1 h5⟩
      rw [le_div_iff₀ hR']; exact_mod_cast h4
    · left
      rw [div_le_iff₀ hR']; exact_mod_cast (not_le.1 h3).le
  · ext i
    rw [Pi.add_apply, mom_pr_apply, ZMod.coe_valMinAbs]; ring

lemma mom_chi_cl (P m d : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (M : ℕ) [NeZero M] (R : ℕ), 0 < R → 36 * R + 2 * P ≤ M →
    ∀ B : Finset (norm_Site d M), B.card ≤ m → mom_cl P A (R : ℝ)⁻¹ (mom_chi R B) := by
  classical
  obtain ⟨B₀, hB1, hB₀⟩ := mom_cut_bound P
  set A₁ := (2 ^ P * B₀) ^ d with hA₁
  have hA0 : 0 ≤ A₁ := by positivity
  have h2 : (1:ℝ) ≤ 2 ^ P := one_le_pow₀ (by norm_num)
  refine ⟨1 + (2 ^ P * (1 + A₁)) ^ m, by positivity, fun M _ R hR hM B hB => ?_⟩
  have hr : (0:ℝ) ≤ (R:ℝ)⁻¹ := by positivity
  have h3 : ∀ b ∈ B, mom_cl P (1 + A₁) (R:ℝ)⁻¹ (1 - ∏ i, mom_chi1 R b i) := fun b _ => by
    refine (mom_cl_one hr).sub ?_
    have := mom_cl_prod (P := P) univ (mom_chi1 R b) (by linarith : (0:ℝ) ≤ B₀) hr
      fun i _ => mom_chi1_cl hR hM hB₀ b i
    simpa using this
  have h4 := mom_cl_prod B (fun b => 1 - ∏ i, mom_chi1 R b i) (by positivity) hr h3
  refine ((mom_cl_one hr).sub h4).mono hr ?_
  have : 1 ≤ 2 ^ P * (1 + A₁) := by nlinarith
  gcongr

end cls

/-! ### Lemma 2 -/

section main
variable {M : ℕ} [NeZero M]

/-- `b*`: the blocks at distance at most `32 + P` from the block `b`. -/
noncomputable def mom_star (P R : ℕ) (b : norm_Site 4 M) : Finset (norm_Site 4 M) :=
  mom_box b (-(32 + P) * R) ((33 + P) * R)

end main

/-- **Lemma 2** of the T3 note. -/
theorem mom_lemma2 (P m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (R : ℕ) (l : ℝ≥0), 0 < R → l ≠ 0 →
    36 * R + 2 * P ≤ M → ∀ B : Finset (norm_Site 4 M), B.card ≤ m → ∀ Y : Set (norm_Site 4 M),
    (∀ x ∈ Y, ∃ b ∈ B, x ∈ mom_box b (-16 * R) (17 * R)) → ∀ f : norm_Site 4 M → ℝ,
    norm_PhiY l R P Y f ^ 2 ≤
      C * (((l : ℝ) ^ 2)⁻¹ * ((R : ℝ) ^ 4)⁻¹ * mom_S R (P + 4) (B.biUnion (mom_star P R)) f) := by
  obtain ⟨A, hA0, hA⟩ := mom_chi_cl P m 4
  refine ⟨256 * (2 ^ P * A) ^ 2, by positivity, fun M _ R l hR hl hM B hB Y hY f => ?_⟩
  set T := B.biUnion (mom_star P R) with hT
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hR1 : (1:ℤ) ≤ R := by exact_mod_cast hR
  have hl' : (0:ℝ) < l := by positivity
  have hE := mom_S_nonneg R (P + 4) T f
  set K := √(256 * ((R : ℝ) ^ 4)⁻¹ * mom_S R (P + 4) T f) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hcl := hA M R hR hM B hB
  have h1 : ∀ w : List (Fin 4 × Bool), w.length ≤ P → ∀ x,
      |mom_D w (mom_chi R B * f) x| ≤ 2 ^ w.length * (A * K) * (R:ℝ)⁻¹ ^ w.length := by
    intro w hw
    refine mom_leib w (mom_chi R B) f (R:ℝ)⁻¹ (A * K) fun l₁ l₂ h12 y => ?_
    by_cases h0 : mom_D l₁ (mom_chi R B) y = 0
    · rw [h0, abs_zero, zero_mul]; positivity
    obtain ⟨k, hk, hu⟩ := mom_D_supp l₁ _ y h0
    obtain ⟨b, hb, hx⟩ := mom_chi_supp hR hu
    set y' := y + mom_pr M (mom_sh l₁) with hy'
    have h2 : y' ∈ mom_box b (((-(17 + P) : ℤ)) * R) ((18 + P : ℤ) * R) := by
      obtain ⟨k', hk', e⟩ := mom_mem_box.1 hx
      refine mom_mem_box.2 ⟨k' + k, fun i => ?_, by rw [map_add, ← add_assoc, ← e, sub_add_cancel]⟩
      have a1 := hk' i
      have a2 := abs_le.1 (hk i)
      have a3 : (l₁.length : ℤ) ≤ P := by exact_mod_cast (by omega : l₁.length ≤ P)
      have a4 : (P:ℤ) ≤ P * R := le_mul_of_one_le_right (by positivity) hR1
      rw [Pi.add_apply]
      constructor <;> nlinarith
    obtain ⟨z', hz1, hz2⟩ := mom_box_block hR h2
    have h3 : mom_box z' 0 R ⊆ T := by
      refine (hz2.trans (mom_box_mono b ?_ ?_)).trans (Finset.subset_biUnion_of_mem (mom_star P R) hb)
      · nlinarith
      · nlinarith
    have h4 := mom_sob (Q := P + 4) (by omega) f l₂ (by omega) hz1 h3
    have h5 : |mom_D l₂ f y'| ≤ K * (R:ℝ)⁻¹ ^ l₂.length := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), hK]
      refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) h4)
      rw [mul_pow, sq_abs, ← pow_mul, mul_comm l₂.length 2]; ring
    refine (mul_le_mul (hcl l₁ (by omega) y) h5 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [pow_add]; ring
  have h2 : norm_Phi l R P (mom_chi R B * f) ≤ (l:ℝ)⁻¹ * (2 ^ P * (A * K)) := by
    refine (norm_Phi_le_iff hl _ (by positivity)).2 fun q hq w x => ?_
    rw [mom_diffs_eq]
    have := h1 (List.ofFn w) (by simpa using hq) x
    rw [List.length_ofFn] at this
    have h3 : (2:ℝ) ^ q ≤ 2 ^ P := pow_le_pow_right₀ (by norm_num) hq
    calc ((R : ℝ≥0) : ℝ) ^ q * |mom_D (List.ofFn w) (mom_chi R B * f) x|
        ≤ (R:ℝ) ^ q * (2 ^ q * (A * K) * (R:ℝ)⁻¹ ^ q) := by
          rw [NNReal.coe_natCast]; gcongr
      _ = 2 ^ q * (A * K) := by rw [inv_pow]; field_simp
      _ ≤ 2 ^ P * (A * K) := by gcongr
      _ = _ := by field_simp
  have h3 : norm_PhiY l R P Y f ≤ norm_Phi l R P (mom_chi R B * f) := by
    have h4 : mom_chi R B * f - f ∈ norm_van Y := fun x hx => by
      obtain ⟨b, hb, hxb⟩ := hY x hx
      rw [Pi.sub_apply, Pi.mul_apply, mom_chi_one hR (by omega) hb hxb, one_mul, sub_self]
    have := norm_inf_le_add (norm_Phi l R P) (norm_van Y) f h4
    rwa [add_sub_cancel] at this
  have h4 := pow_le_pow_left₀ (apply_nonneg _ _) (h3.trans h2) 2
  refine h4.trans (le_of_eq ?_)
  have h5 : K ^ 2 = 256 * ((R : ℝ) ^ 4)⁻¹ * mom_S R (P + 4) T f := Real.sq_sqrt (by positivity)
  rw [mul_pow, mul_pow (2 ^ P), mul_pow A, h5, inv_pow]; ring

end Rg
