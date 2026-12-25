module

public import DSTriviality.MomTor
public import DSTriviality.Susc
public import DSTriviality.Conc

/-!
# The flow in the coupling on the infinite lattice

* `tor_close`: below the critical coupling the two-point function of a large torus is close to that of a box, in the sum over all sites.
* `tor_lim`: sums of the two-point function of the torus against bounded functions converge.
* `flow_lat`: the inequality `mom_flow` on `ℤ⁴` at the momentum `(k, 0, 0, 0)`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Mom

open Flat GS
open Current (Z4 zb mem_zb nrm nrm_zero)
open Spin (Law gV)

section
variable {ρ : Measure ℝ} (hρ : Law ρ) {J : ℝ≥0} (hA : AddLaw ρ) (hL : LiebLaw ρ) (hs : ∑' x, SS ρ J x ≠ ∞)
include hρ hs

lemma box_nn (r : ℕ) (x : Z4) : 0 ≤ gV ρ (fl J) (zb r) 0 x := Spin.gV_nonneg hρ fl_nonneg _ _ _

omit hρ in
lemma box_le (r : ℕ) (x : Z4) : gV ρ (fl J) (zb r) 0 x ≤ (SS ρ J x).toReal := gV_SS (fun x => ne_top_of_le_ne_top hs (ENNReal.le_tsum x)) _ _

lemma Xi_nn : 0 ≤ Xi ρ J := ENNReal.toReal_nonneg

include hA hL

/-- A box whose two-point function carries almost the whole sum, on all large tori and on the infinite lattice. -/
lemma tor_close {ε : ℝ} (ε0 : 0 < ε) : ∃ r : ℕ, Yf ρ J r ≤ 1 / 2 ∧ (∀ (n : ℕ) [NeZero n], 2 * r + 1 < n → ∑ y, gT ρ J n 0 y ≤ ∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x + ε) ∧
    Xi ρ J ≤ ∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x + ε := by
  have X0 := Xi_nn hρ hs
  obtain ⟨r, hr⟩ := Y_zero hρ hs (ε := min (1 / 2) (ε / (2 * (Xi ρ J + 1)))) (by positivity)
  have r1 := hr.trans (min_le_left _ _)
  have r2 := hr.trans (min_le_right _ _)
  have bx : ∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x ≤ Xi ρ J := (sum_le_sum fun x _ => box_le hs r x).trans (Xi_sum hs _)
  have T : ∀ (n : ℕ) [NeZero n], 2 * r + 1 < n → ∑ y, gT ρ J n 0 y ≤ ∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x + ε := fun n _ hn => by
    have h := sum_le_sum fun y (_ : y ∈ univ) => torus_step hρ J hA hL hn y
    have c := cut_sum hρ J hL hn (F := id) rfl
    simp only [id] at c
    rw [sum_add_distrib, c, sum_comm] at h
    simp only [← mul_sum, gT_sum hρ J (pr n _), ← sum_mul] at h
    change _ ≤ _ + Yf ρ J r * _ at h
    have s2 := (sum_torus hρ J hA hL hn r1).trans (mul_le_mul_of_nonneg_left bx zero_le_two)
    have s0 : 0 ≤ ∑ y, gT ρ J n 0 y := sum_nonneg fun y _ => gT_nonneg hρ J _ _
    have e : Yf ρ J r * ∑ y, gT ρ J n 0 y ≤ ε := by
      calc _ ≤ ε / (2 * (Xi ρ J + 1)) * (2 * Xi ρ J) := mul_le_mul r2 s2 s0 (by positivity)
        _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  refine ⟨r, r1, T, (Xi_box hρ (X := ∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x + ε) (add_nonneg (sum_nonneg fun x _ => box_nn hρ hs r x) ε0.le) fun R => ?_).2⟩
  have : NeZero (2 * (r + R) + 2) := ⟨by omega⟩
  have hR : 2 * R + 1 < 2 * (r + R) + 2 := by omega
  refine le_trans ?_ (T (2 * (r + R) + 2) (by omega))
  have z : (0 : Z4) ∈ zb R := mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)
  calc _ ≤ ∑ x ∈ zb R, gT ρ J (2 * (r + R) + 2) 0 (pr _ x) := sum_le_sum fun x hx => by have := box_torus hρ J hR z hx; rwa [pr_zero] at this
    _ = ∑ y ∈ (zb R).image (pr (2 * (r + R) + 2)), gT ρ J (2 * (r + R) + 2) 0 y := (sum_image fun x hx y hy h => pr_inj hR ((mem_zb.1 hx).trans (Nat.le_succ _)) (mem_zb.1 hy) h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => gT_nonneg hρ J _ _

/-- Sums against bounded functions: the difference between the torus and a box. -/
lemma tor_diff {r n : ℕ} [NeZero n] {ε : ℝ} (hn : 2 * r + 1 < n) (h : ∑ y, gT ρ J n 0 y ≤ ∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x + ε) {c : To n → ℝ} (hc : ∀ y, |c y| ≤ 1) :
    |∑ y, gT ρ J n 0 y * c y - ∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x * c (pr n x)| ≤ ε := by
  have z : (0 : Z4) ∈ zb r := mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)
  have inj : ∀ x ∈ zb r, ∀ y ∈ zb r, pr n x = pr n y → x = y := fun x hx y hy h => pr_inj hn ((mem_zb.1 hx).trans (Nat.le_succ _)) (mem_zb.1 hy) h
  have bt : ∀ x ∈ zb r, gV ρ (fl J) (zb r) 0 x ≤ gT ρ J n 0 (pr n x) := fun x hx => by have := box_torus hρ J hn z hx; rwa [pr_zero] at this
  have sp : ∀ f : To n → ℝ, ∑ y, f y = ∑ x ∈ zb r, f (pr n x) + ∑ y ∈ univ \ (zb r).image (pr n), f y := fun f => by
    rw [← sum_image (f := f) inj, add_comm, sum_sdiff (subset_univ _)]
  rw [sp, add_sub_right_comm, ← sum_sub_distrib]
  rw [sp] at h
  have a1 : |∑ x ∈ zb r, (gT ρ J n 0 (pr n x) * c (pr n x) - gV ρ (fl J) (zb r) 0 x * c (pr n x))| ≤ ∑ x ∈ zb r, (gT ρ J n 0 (pr n x) - gV ρ (fl J) (zb r) 0 x) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => by
      rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 (bt x hx))]
      exact mul_le_of_le_one_right (sub_nonneg.2 (bt x hx)) (hc _))
  have a2 : |∑ y ∈ univ \ (zb r).image (pr n), gT ρ J n 0 y * c y| ≤ ∑ y ∈ univ \ (zb r).image (pr n), gT ρ J n 0 y :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
      rw [abs_mul, abs_of_nonneg (gT_nonneg hρ J _ _)]; exact mul_le_of_le_one_right (gT_nonneg hρ J _ _) (hc _))
  replace a1 := a1.trans_eq (sum_sub_distrib _ _)
  refine (abs_add_le _ _).trans ?_
  linarith

/-- **Sums against bounded functions converge.** -/
theorem tor_lim {c : ∀ N : ℕ, To (N + 1) → ℝ} {c' : Z4 → ℝ} (hc : ∀ N y, |c N y| ≤ 1) (lc : ∀ x, Tendsto (fun N => c N (pr _ x)) atTop (𝓝 (c' x))) :
    Tendsto (fun N => ∑ y, gT ρ J (N + 1) 0 y * c N y) atTop (𝓝 (∑' x, (SS ρ J x).toReal * c' x)) := by
  have hc' : ∀ x, |c' x| ≤ 1 := fun x => le_of_tendsto (lc x).abs (Eventually.of_forall fun N => hc N _)
  have sm := SS_summable hs
  have f0 : ∀ x, 0 ≤ (SS ρ J x).toReal := fun x => ENNReal.toReal_nonneg
  have sc : Summable fun x => (SS ρ J x).toReal * c' x := Summable.of_norm_bounded sm fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (f0 x)]; exact mul_le_of_le_one_right (f0 x) (hc' x)
  rw [Metric.tendsto_atTop]
  intro ε ε0
  obtain ⟨r, -, h1, h2⟩ := tor_close hρ hA hL hs (ε := ε / 4) (by linarith)
  have l3 : Tendsto (fun N => ∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x * c N (pr _ x)) atTop (𝓝 (∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x * c' x)) :=
    tendsto_finsetSum _ fun x _ => (lc x).const_mul _
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 l3 (ε / 4) (by linarith)
  -- the box and the infinite lattice
  have b : |∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x * c' x - ∑' x, (SS ρ J x).toReal * c' x| ≤ ε / 4 := by
    set u : Z4 → ℝ := fun x => if x ∈ zb r then gV ρ (fl J) (zb r) 0 x else 0 with hu
    have u0 : ∀ x, u x ≤ (SS ρ J x).toReal := fun x => by simp only [hu]; split_ifs; exacts [box_le hs r x, f0 x]
    have hs1 : ∀ d : Z4 → ℝ, HasSum (fun x => u x * d x) (∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x * d x) := fun d => by
      have : ∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x * d x = ∑ x ∈ zb r, u x * d x := sum_congr rfl fun x hx => by simp only [hu]; rw [ite_eq_left hx]
      rw [this]
      exact hasSum_sum_of_ne_finset_zero fun x hx => by simp only [hu]; rw [ite_eq_right hx, zero_mul]
    have e1 := sc.hasSum.sub (hs1 c')
    have e2 := sm.hasSum.sub (hs1 fun _ => 1)
    rw [abs_sub_comm, ← e1.tsum_eq, ← Real.norm_eq_abs]
    refine (tsum_of_norm_bounded e2 fun x => ?_).trans ?_
    · rw [← sub_mul, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 (u0 x))]
      exact mul_le_of_le_one_right (sub_nonneg.2 (u0 x)) (hc' x)
    · have e : Xi ρ J = ∑' x, (SS ρ J x).toReal := ENNReal.tsum_toReal_eq fun x => ne_top_of_le_ne_top hs (ENNReal.le_tsum x)
      simp only [mul_one]; rw [← e]; linarith
  refine ⟨max N0 (2 * r + 1), fun N hN => ?_⟩
  have a1 := tor_diff hρ hA hL hs (n := N + 1) (by have := le_of_max_le_right hN; omega) (h1 (N + 1) (by have := le_of_max_le_right hN; omega)) (hc N)
  have a2 := hN0 N (le_of_max_le_left hN)
  rw [Real.dist_eq] at a2 ⊢
  have t1 := abs_le.1 a1
  have t2 := abs_lt.1 a2
  have t3 := abs_le.1 b
  rw [abs_lt]; constructor <;> linarith

/-- A bound that holds at every site of the lattice holds up to a small error on large tori. -/
theorem tor_sup {c : ∀ N : ℕ, To (N + 1) → ℝ} {c' : Z4 → ℝ} (hc : ∀ N y, |c N y| ≤ 1) (lc : ∀ x, Tendsto (fun N => c N (pr _ x)) atTop (𝓝 (c' x))) {m : ℝ}
    (hm : ∀ x, (SS ρ J x).toReal * (1 - c' x) ≤ m) {δ : ℝ} (δ0 : 0 < δ) : ∀ᶠ N : ℕ in atTop, ∀ y, gT ρ J (N + 1) 0 y * (1 - c N y) ≤ m + δ := by
  have m0 : 0 ≤ m := (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 ((le_abs_self _).trans (le_of_tendsto (lc 0).abs (Eventually.of_forall fun N => hc N _))))).trans (hm 0)
  obtain ⟨r, -, h1, -⟩ := tor_close hρ hA hL hs (ε := δ / 4) (by linarith)
  have l3 : ∀ᶠ N : ℕ in atTop, ∀ x ∈ zb r, (SS ρ J x).toReal * (1 - c N (pr _ x)) < m + δ / 2 := by
    rw [eventually_all_finset]
    exact fun x _ => (((lc x).const_sub 1).const_mul _).eventually_lt_const ((hm x).trans_lt (by linarith))
  filter_upwards [l3, eventually_ge_atTop (2 * r + 1)] with N h3 hN y
  have hn : 2 * r + 1 < N + 1 := by omega
  have z : (0 : Z4) ∈ zb r := mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)
  have inj : ∀ x ∈ zb r, ∀ y ∈ zb r, pr (N + 1) x = pr (N + 1) y → x = y := fun x hx y hy h => pr_inj hn ((mem_zb.1 hx).trans (Nat.le_succ _)) (mem_zb.1 hy) h
  have bt : ∀ x ∈ zb r, gV ρ (fl J) (zb r) 0 x ≤ gT ρ J (N + 1) 0 (pr (N + 1) x) := fun x hx => by have := box_torus hρ J hn z hx; rwa [pr_zero] at this
  have h := h1 (N + 1) hn
  have c1 := abs_le.1 (hc N y)
  have T0 : ∀ y, 0 ≤ gT ρ J (N + 1) 0 y := fun y => gT_nonneg hρ J _ _
  by_cases hy : y ∈ (zb r).image (pr (N + 1))
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    have s : gT ρ J (N + 1) 0 (pr (N + 1) x) - gV ρ (fl J) (zb r) 0 x ≤ δ / 4 := by
      have a := single_le_sum (f := fun x => gT ρ J (N + 1) 0 (pr (N + 1) x) - gV ρ (fl J) (zb r) 0 x) (fun x hx => sub_nonneg.2 (bt x hx)) hx
      have b := sum_le_sum_of_subset_of_nonneg (subset_univ ((zb r).image (pr (N + 1)))) fun y _ _ => T0 y
      rw [sum_image inj] at b
      simp only [sum_sub_distrib] at a
      linarith
    have b := box_le (J := J) hs r x
    calc _ ≤ ((SS ρ J x).toReal + δ / 4) * (1 - c N (pr _ x)) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = (SS ρ J x).toReal * (1 - c N (pr _ x)) + δ / 4 * (1 - c N (pr _ x)) := by ring
      _ ≤ _ := by have := h3 x hx; nlinarith
  · have s : gT ρ J (N + 1) 0 y ≤ δ / 4 := by
      have b := sum_le_sum_of_subset_of_nonneg (subset_univ (insert y ((zb r).image (pr (N + 1))))) fun y _ _ => T0 y
      rw [sum_insert hy, sum_image inj] at b
      have := sum_le_sum bt
      linarith
    have := mul_le_mul s (show 1 - c N y ≤ 2 by linarith) (by linarith) (by linarith)
    linarith

end

/-! ### The character -/

section
variable {n : ℕ} [NeZero n]

/-- `cos(2π j y₀/n)`. -/
noncomputable def chT (n : ℕ) [NeZero n] (j : ℕ) (y : To n) : ℝ := (ZMod.stdAddChar (N := n) ((j : ZMod n) * y 0)).re

lemma chT_ch (j : ℕ) : Ch (chT n j) := by
  refine ⟨by simp [chT], fun x => ?_, fun u z => ?_⟩
  · exact (Complex.re_le_norm _).trans (by rw [ZMod.stdAddChar_apply]; simp)
  · unfold chT
    rw [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, AddChar.map_add_eq_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
    have e : ZMod.stdAddChar (N := n) (-((j : ZMod n) * z 0)) = (starRingEnd ℂ) (ZMod.stdAddChar (N := n) ((j : ZMod n) * z 0)) := by
      rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
    rw [e]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

lemma chT_abs (j : ℕ) (y : To n) : |chT n j y| ≤ 1 := (Complex.abs_re_le_norm _).trans (by rw [ZMod.stdAddChar_apply]; simp)

lemma chT_pr (j : ℕ) (x : Z4) : chT n j (pr n x) = Real.cos (2 * Real.pi * j / n * x 0) := by
  unfold chT pr
  have e : ((j : ZMod n) * ((x 0 : ℤ) : ZMod n)) = (((j : ℤ) * x 0 : ℤ) : ZMod n) := by push_cast; ring
  rw [e, ZMod.stdAddChar_coe]
  have : 2 * (Real.pi : ℂ) * Complex.I * (((j : ℤ) * x 0 : ℤ) : ℂ) / n = ((2 * Real.pi * j / n * x 0 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

/-- The couplings at a momentum on an axis. -/
lemma tA_ch (j : ℕ) : ∑ z : To n, (tA 0 z : ℝ) - Tr (chT n j) (fun z => (tA 0 z : ℝ)) ≤ 2 * (1 - Real.cos (2 * Real.pi * j / n)) := by
  classical
  have H := chT_ch (n := n) j
  let e : Z4 := Pi.single 0 1
  have c1 : chT n j (pr n e) = Real.cos (2 * Real.pi * j / n) := by rw [chT_pr]; simp [e]
  have c2 : chT n j (pr n (-e)) = Real.cos (2 * Real.pi * j / n) := by rw [chT_pr]; simp [e, Real.cos_neg]
  unfold Tr
  rw [← sum_sub_distrib]
  have z : ∀ y : To n, y ∉ ({pr n e, pr n (-e)} : Finset (To n)) → (tA 0 y : ℝ) - tA 0 y * chT n j y = 0 := fun y hy => by
    unfold tA
    split_ifs with h
    · obtain ⟨i, h1, h2⟩ := h
      by_cases hi : i = 0
      · subst hi
        exfalso; apply hy
        rw [mem_insert, mem_singleton]
        rcases h1 with h1 | h1
        · right; ext l
          by_cases hl : l = 0
          · subst hl; simp only [Pi.zero_apply, zero_sub] at h1; simp [pr, e, ← h1]
          · rw [← h2 l hl]; simp [pr, e, hl]
        · left; ext l
          by_cases hl : l = 0
          · subst hl; simp only [Pi.zero_apply, sub_zero] at h1; simp [pr, e, h1]
          · rw [← h2 l hl]; simp [pr, e, hl]
      · have : y 0 = 0 := (h2 0 (Ne.symm hi)).symm
        have : chT n j y = 1 := by unfold chT; rw [this]; simp
        rw [this]; simp
    · simp
  rw [← sum_subset (subset_univ {pr n e, pr n (-e)}) fun y _ hy => z y hy]
  have k : ∀ y ∈ ({pr n e, pr n (-e)} : Finset (To n)), (tA 0 y : ℝ) - tA 0 y * chT n j y ≤ 1 - Real.cos (2 * Real.pi * j / n) := fun y hy => by
    have : chT n j y = Real.cos (2 * Real.pi * j / n) := by
      rw [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl; exacts [c1, c2]
    have t : (tA 0 y : ℝ) ≤ 1 := by unfold tA; split_ifs <;> norm_num
    rw [this]; nlinarith [Real.cos_le_one (2 * Real.pi * j / n)]
  refine (sum_le_card_nsmul _ _ _ k).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_two) (sub_nonneg.2 (Real.cos_le_one _))

end

/-- The error of the flow. -/
noncomputable def Er (l B m P X t : ℝ) : ℝ := 216 * (4 * l) ^ 2 * B ^ 2 * P ^ 2 * X + (216 * (4 * l) ^ 2 * B ^ 2 * P + 36 * (4 * l) ^ 2 * B * m) * Real.log (1 + 8 * t * X)

/-- **The flow on the lattice.** -/
theorem flow_lat {l mu : ℝ} (hl : 0 < l) {J : ℝ≥0} (hs : ∑' x, SS (nphi l mu) J x ≠ ∞) (X0 : 0 < Xi (nphi l mu) J) (hL : LiebLaw (nphi l mu)) {k B m P : ℝ} (k0 : 0 ≤ k)
    (hB : ∀ F : Finset Z4, 4 * ∑ x ∈ F, (SS (nphi l mu) J x).toReal ^ 2 ≤ B) (hm : ∀ x : Z4, (SS (nphi l mu) J x).toReal * (1 - Real.cos (k * x 0)) ≤ m)
    (lB : 24 * l * B ≤ 1) (hP : 2 * (1 - Real.cos k) * J < P) (small : Er l B m P (Xi (nphi l mu) J) J < P) :
    1 ≤ Fh (fun x => (SS (nphi l mu) J x).toReal) ![k, 0, 0, 0] * (1 / Xi (nphi l mu) J + 2 * (1 - Real.cos k) * J + Er l B m P (Xi (nphi l mu) J) J) := by
  set ρ := nphi l mu with hρd
  have hρ : Law ρ := nphi_law hl
  have hA : AddLaw ρ := add_law_phi hl mu
  set X := Xi ρ J with hX
  have Xe : X = ∑' x, (SS ρ J x).toReal := ENNReal.tsum_toReal_eq fun x => ne_top_of_le_ne_top hs (ENNReal.le_tsum x)
  -- the momenta
  let j : ℕ → ℕ := fun N => ⌊k / (2 * Real.pi) * ((N + 1 : ℕ) : ℝ)⌋₊
  have pp := Real.pi_pos
  have lk : Tendsto (fun N : ℕ => 2 * Real.pi * j N / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 k) := by
    have h := ((tendsto_nat_floor_mul_div_atTop (R := ℝ) (show 0 ≤ k / (2 * Real.pi) by positivity)).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (2 * Real.pi)
    rw [mul_div_cancel₀ _ (by positivity)] at h
    refine h.congr fun N => ?_
    simp only [Function.comp, j]; ring
  have lc : ∀ x : Z4, Tendsto (fun N => chT (N + 1) (j N) (pr _ x)) atTop (𝓝 (Real.cos (k * x 0))) := fun x => by
    simp only [chT_pr]; exact (Real.continuous_cos.tendsto _).comp (lk.mul_const _)
  have LY := tor_lim hρ hA hL hs (fun N y => chT_abs (j N) y) lc
  have LX := tor_lim hρ hA hL hs (c := fun _ _ => 1) (c' := fun _ => 1) (fun _ _ => by norm_num) fun _ => tendsto_const_nhds
  simp only [mul_one] at LX
  rw [← Xe] at LX
  have eF : ∑' x, (SS ρ J x).toReal * Real.cos (k * x 0) = Fh (fun x => (SS ρ J x).toReal) ![k, 0, 0, 0] := by
    unfold Fh; refine tsum_congr fun x => ?_; simp [Hankel.dt, Fin.sum_univ_four]
  rw [eF] at LY
  have LC : Tendsto (fun N : ℕ => 2 * (1 - Real.cos (2 * Real.pi * j N / ((N + 1 : ℕ) : ℝ))) * J) atTop (𝓝 (2 * (1 - Real.cos k) * J)) :=
    ((((Real.continuous_cos.tendsto _).comp lk).const_sub 1).const_mul 2).mul_const _
  -- `δ` is the room in the bound at one site
  have cE : Continuous fun p : ℝ × ℝ => 216 * (4 * l) ^ 2 * B ^ 2 * P ^ 2 * p.2 + (216 * (4 * l) ^ 2 * B ^ 2 * P + 36 * (4 * l) ^ 2 * B * (m + p.1)) * Real.log (max 1 (1 + 8 * J * p.2)) := by
    have : Continuous fun p : ℝ × ℝ => Real.log (max 1 (1 + 8 * J * p.2)) := Continuous.log (by fun_prop) fun p => (lt_max_of_lt_left one_pos).ne'
    fun_prop
  have mx : ∀ {t : ℝ}, 0 ≤ t → max 1 (1 + 8 * (J : ℝ) * t) = 1 + 8 * J * t := fun {t} ht => max_eq_right (by have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) J.coe_nonneg) ht; linarith)
  have E0 : Tendsto (fun d => Er l B (m + d) P X J) (𝓝 0) (𝓝 (Er l B m P X J)) := by
    have := (cE.comp (Continuous.prodMk continuous_id (continuous_const (y := X)))).tendsto 0
    simp only [Function.comp_def, id, mx X0.le, add_zero] at this
    exact this
  have main : ∀ δ > 0, Er l B (m + δ) P X J < P → 1 ≤ Fh (fun x => (SS ρ J x).toReal) ![k, 0, 0, 0] * (1 / X + 2 * (1 - Real.cos k) * J + Er l B (m + δ) P X J) := fun δ δ0 hδ => by
    have LE : Tendsto (fun N : ℕ => 216 * (4 * l) ^ 2 * B ^ 2 * P ^ 2 * (∑ y, gT ρ J (N + 1) 0 y) + (216 * (4 * l) ^ 2 * B ^ 2 * P + 36 * (4 * l) ^ 2 * B * (m + δ)) * Real.log (max 1 (1 + 8 * J * ∑ y, gT ρ J (N + 1) 0 y)))
        atTop (𝓝 (Er l B (m + δ) P X J)) := by
      have := (cE.tendsto (δ, X)).comp ((tendsto_const_nhds (x := δ)).prodMk_nhds LX)
      simp only [mx X0.le] at this
      exact this
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (LY.mul (((tendsto_const_nhds (x := (1 : ℝ))).div LX X0.ne' |>.add LC).add LE)) ?_
    obtain ⟨r, r1, -, -⟩ := tor_close hρ hA hL hs one_pos
    filter_upwards [tor_sup hρ hA hL hs (fun N y => chT_abs (j N) y) lc hm δ0, LC.eventually_lt_const hP, LE.eventually_lt_const hδ, eventually_ge_atTop (2 * r + 1)] with N e1 e2 e3 e4
    have hn : 2 * r + 1 < N + 1 := by omega
    -- the model on the torus
    set a : To (N + 1) → ℝ := fun z => (tA 0 z : ℝ) with ha
    have a0 : ∀ z, 0 ≤ a z := fun z => NNReal.coe_nonneg _
    have tr : ∀ x y : To (N + 1), tA x y = tA 0 (y - x) := fun x y => by have := tA_add x 0 (y - x); rw [zero_add, sub_add_cancel] at this; exact this
    have ae : ∀ z, a (-z) = a z := fun z => by simp only [ha]; rw [tA_symm, tr, sub_neg_eq_add, zero_add]
    have g : ∀ y, gg l mu a J y = gT ρ J (N + 1) 0 y := fun y => by
      unfold gg gT
      rw [← Dom.G_S2 hl]
      congr 1; ext x y
      simp only [Matrix.smul_apply, Vm, Matrix.of_apply, ha, smul_eq_mul, mJ, tJ, NNReal.coe_mul, tr x y]
    have gf : gg l mu a J = gT ρ J (N + 1) 0 := funext g
    have a8 : ∑ z, a z ≤ 8 := by have := tA_row (n := N + 1) 0; simp only [ha]; exact_mod_cast this
    have ap : 0 < ∑ z, a z := by
      refine sum_pos' (fun z _ => a0 z) ⟨pr _ (Pi.single 0 1), mem_univ _, ?_⟩
      have : tnn (0 : To (N + 1)) (pr _ (Pi.single 0 1)) := by
        rw [← pr_zero]; refine pr_nn ⟨0, ?_, fun l hl => by simp [hl]⟩; simp
      simp only [ha, tA]; rw [ite_eq_left this]; norm_num
    have X1 : 0 ≤ ∑ y, gT ρ J (N + 1) 0 y := sum_nonneg fun y _ => gT_nonneg hρ J _ _
    have T1 : Tr (fun _ => 1) (gg l mu a J) = ∑ y, gT ρ J (N + 1) 0 y := by unfold Tr; simp only [gf, mul_one]
    have γ := tA_ch (n := N + 1) (j N)
    have γ' := mul_le_mul_of_nonneg_right γ J.coe_nonneg
    rw [mx X1] at e3
    have B0 : 0 ≤ B := by have := hB ∅; simpa using this
    have P0 : 0 ≤ P := le_trans (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (Real.cos_le_one _))) J.coe_nonneg) hP.le
    have m0 : 0 ≤ m := le_trans (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 (Real.cos_le_one _))) (hm 0)
    have lg : Real.log (1 + (∑ x, a x) * J * ∑ y, gT ρ J (N + 1) 0 y) ≤ Real.log (1 + 8 * J * ∑ y, gT ρ J (N + 1) 0 y) :=
      Real.log_le_log (by have := mul_nonneg (mul_nonneg ap.le J.coe_nonneg) X1; linarith) (by have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a8 J.coe_nonneg) X1; linarith)
    have ee : 216 * (4 * l) ^ 2 * B ^ 2 * P ^ 2 * (∑ y, gT ρ J (N + 1) 0 y) + (216 * (4 * l) ^ 2 * B ^ 2 * P + 36 * (4 * l) ^ 2 * B * (m + δ)) * Real.log (1 + (∑ x, a x) * J * ∑ y, gT ρ J (N + 1) 0 y)
        ≤ 216 * (4 * l) ^ 2 * B ^ 2 * P ^ 2 * (∑ y, gT ρ J (N + 1) 0 y) + (216 * (4 * l) ^ 2 * B ^ 2 * P + 36 * (4 * l) ^ 2 * B * (m + δ)) * Real.log (1 + 8 * J * ∑ y, gT ρ J (N + 1) 0 y) := by gcongr
    have h := mom_flow (mu := mu) hl a0 ae ap J.coe_nonneg (chT_ch (n := N + 1) (j N)) (B := B) (m := m + δ) (P := P) (by
        rw [gf]
        refine (sq_torus hρ J hA hL hn r1).trans (le_trans ?_ (hB (zb r)))
        gcongr with x hx
        · exact box_nn hρ hs r x
        · exact box_le hs r x) (fun y => by rw [gf]; exact e1 y) lB (γ'.trans e2.le) (by rw [T1]; exact ee.trans_lt e3)
    have p := Tr_pos (mu := mu) (a := a) hl (chT_ch (n := N + 1) (j N)) J
    rw [T1] at h
    have eY : ∑ y, gT ρ J (N + 1) 0 y * chT (N + 1) (j N) y = Tr (chT (N + 1) (j N)) (gg l mu a J) := by unfold Tr; rw [gf]
    rw [eY, ← div_le_iff₀' p, mx X1]
    simp only [Pi.div_apply]
    linarith
  -- `δ → 0`
  have LL := ((E0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_add (1 / X + 2 * (1 - Real.cos k) * J)).const_mul (Fh (fun x => (SS ρ J x).toReal) ![k, 0, 0, 0])
  refine ge_of_tendsto LL ?_
  filter_upwards [self_mem_nhdsWithin, (E0.mono_left nhdsWithin_le_nhds).eventually_lt_const small] with δ δ0 h
  exact main δ δ0 h

end DSTriviality.Mom
