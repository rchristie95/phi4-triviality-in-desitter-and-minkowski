import FixedCoupling.RgLnA1
import FixedCoupling.RgLnA2
import FixedCoupling.RgLnP5
/-!
Package S4a, Lemma 3 of `laststep.md` in the Taylor norm: for a cube `□` of side `S` and
`F_ζ(χ) = ∑_{x ∈ □} v(x) ∏_k D^{l_k}χ(x) (∏_i D^{l'_i}ζ(x) - E ∏_i D^{l'_i}ζ(x))`
the norm `‖F_ζ‖_{T(χ)}` is at most `C h^j S^{-∑|l_k|} (1+‖χ‖)^j` times a random variable which does not depend on `χ`.
-/
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
namespace Rg
section
variable {n : ℕ} [NeZero n]

lemma ln_pt_inj {S : ℕ} (hS : S ≤ n) (z : norm_Site 4 n) : Set.InjOn (ln_pt z) (ln_cube 4 S : Set (Fin 4 → ℕ)) := by
  intro x hx y hy h
  have hx := ln_mem_cube.1 hx; have hy := ln_mem_cube.1 hy
  funext i
  have h1 : ((x i : ℕ) : ZMod n) = y i := by have := congrFun h i; simpa [ln_pt] using this
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rwa [Nat.mod_eq_of_lt ((hx i).trans_le hS), Nat.mod_eq_of_lt ((hy i).trans_le hS)] at h1

/-- The cube `□` of side `S` with corner `z`. -/
def ln_box (z : norm_Site 4 n) (S : ℕ) : Finset (norm_Site 4 n) := (ln_cube 4 S).image (ln_pt z)

lemma ln_box_card (z : norm_Site 4 n) (S : ℕ) : (ln_box z S).card ≤ S ^ 4 := by
  refine card_image_le.trans (by simp [ln_cube])

lemma ln_vma_le (k : ℤ) : ((k : ZMod n)).valMinAbs.natAbs ≤ k.natAbs := by
  rcases mom_vma (M := n) (k := k) _ rfl with h | h
  · rw [h]
  · have := ZMod.natAbs_valMinAbs_le (k : ZMod n)
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h; omega

lemma ln_box_dist (z : norm_Site 4 n) (S : ℕ) : ∀ x ∈ ln_box z S, ∀ y ∈ ln_box z S, (cov_len (y - x) : ℝ) < 4 * S := by
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
  have ha := ln_mem_cube.1 ha; have hb := ln_mem_cube.1 hb
  have h : cov_len (ln_pt z b - ln_pt z a) < 4 * S := by
    have h1 : ∀ i, ((ln_pt z b - ln_pt z a) i).valMinAbs.natAbs ≤ S - 1 := fun i => by
      have : (ln_pt z b - ln_pt z a) i = (((b i : ℤ) - a i : ℤ) : ZMod n) := by simp [ln_pt]
      rw [this]
      have h2 := ln_vma_le (n := n) ((b i : ℤ) - a i)
      have := ha i; have := hb i; omega
    unfold cov_len
    have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 4))) => h1 i
    have := ha 0
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  exact_mod_cast h

variable {j m : ℕ}

/-- `F_ζ(χ)`. -/
noncomputable def ln_Fz (Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ) (z : norm_Site 4 n) (S : ℕ) (v : norm_Site 4 n → ℝ)
    (l : Fin j → List (Fin 4 × Bool)) (l' : Fin m → List (Fin 4 × Bool)) (ζ χ : norm_Site 4 n → ℝ) : ℝ :=
  ∑ x ∈ ln_box z S, v x * (∏ k, mom_D (l k) χ x) * (∏ i, mom_D (l' i) ζ x - ∫ w, ∏ i, mom_D (l' i) w x ∂(mom_ga Γ))

/-- The coefficients cut to the corner `{x ≥ y}`. -/
noncomputable def ln_cut (z : norm_Site 4 n) (S : ℕ) (v : norm_Site 4 n → ℝ) (y : Fin 4 → ℕ) (s : norm_Site 4 n) : ℝ :=
  open Classical in if s ∈ ((ln_cube 4 S).filter fun x => ∀ j, y j ≤ x j).image (ln_pt z) then v s else 0

/-- The majorant, a random variable. -/
noncomputable def ln_maj (Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ) (z : norm_Site 4 n) (S : ℕ) (v : norm_Site 4 n → ℝ)
    (l' : Fin m → List (Fin 4 × Bool)) (ζ : norm_Site 4 n → ℝ) : ℝ :=
  ∑ y ∈ ln_cube 4 S, ln_w (S : ℝ)⁻¹ y * |ln_poly Γ l' (ln_cut z S v y) ζ|

lemma ln_maj_nonneg (Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ) (z : norm_Site 4 n) (S : ℕ) (v : norm_Site 4 n → ℝ)
    (l' : Fin m → List (Fin 4 × Bool)) (ζ : norm_Site 4 n → ℝ) : 0 ≤ ln_maj Γ z S v l' ζ :=
  sum_nonneg fun y _ => mul_nonneg (ln_w_nonneg (by positivity) y) (abs_nonneg _)

/-- The multilinear form of `F_ζ`. -/
noncomputable def ln_Mz (z : norm_Site 4 n) (S : ℕ) (l : Fin j → List (Fin 4 × Bool)) (N : norm_Site 4 n → ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j => norm_Site 4 n → ℝ) ℝ :=
  ∑ x ∈ ln_box z S, N x • (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin j) ℝ).compContinuousLinearMap fun k => ln_ev (l k) x

lemma ln_Mz_apply (z : norm_Site 4 n) (S : ℕ) (l : Fin j → List (Fin 4 × Bool)) (N : norm_Site 4 n → ℝ) (u : Fin j → norm_Site 4 n → ℝ) :
    ln_Mz z S l N u = ∑ x ∈ ln_box z S, (∏ k, mom_D (l k) (u k) x) * N x := by
  simp only [ln_Mz, ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ln_ev_apply, smul_eq_mul]
  exact sum_congr rfl fun x _ => mul_comm _ _

/-- A direction of norm `≤ 1`: `D^l φ` is smooth on the scale `S`. -/
lemma ln_dir_cl {h : ℝ≥0} (hh : h ≠ 0) {S : ℕ} (hS : 1 ≤ S) {P : ℕ} {φ : norm_Site 4 n → ℝ} (hφ : norm_Phi h (S : ℝ≥0) P φ ≤ 1)
    (l : List (Fin 4 × Bool)) (hl : l.length + 4 ≤ P) : mom_cl 4 (h * (S : ℝ)⁻¹ ^ l.length) (S : ℝ)⁻¹ (mom_D l φ) := by
  intro l' hl' x
  have hS0 : (0:ℝ) < S := by exact_mod_cast hS
  have h1 := (norm_Phi_le_iff hh φ zero_le_one).1 hφ (l' ++ l).length (by rw [List.length_append]; omega) (fun i => (l' ++ l).get i) x
  rw [mom_diffs_eq, List.ofFn_get, mom_D_append, one_mul] at h1
  have h2 : (0:ℝ) < (S:ℝ) ^ (l' ++ l).length := by positivity
  have h3 : |mom_D l' (mom_D l φ) x| ≤ h * ((S:ℝ) ^ (l' ++ l).length)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h2, mul_comm]
    simpa using h1
  refine h3.trans (le_of_eq ?_)
  rw [List.length_append, pow_add, mul_inv, inv_pow, inv_pow]; ring

/-- **Lemma 3** in the Taylor norm. `P ≥ 4 + max |l_k|`. -/
theorem ln_Fz_T (Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ) (z : norm_Site 4 n) {S : ℕ} (hS : 1 ≤ S) (hSn : S ≤ n) (v : norm_Site 4 n → ℝ)
    (l : Fin j → List (Fin 4 × Bool)) (l' : Fin m → List (Fin 4 × Bool)) {h : ℝ≥0} (hh : h ≠ 0) {P : ℕ} (hP : ∀ k, (l k).length + 4 ≤ P)
    (ζ χ : norm_Site 4 n → ℝ) :
    norm_T (norm_Phi h (S : ℝ≥0) P) (ln_Fz Γ z S v l l' ζ) χ ≤
      ENNReal.ofReal (16 ^ j * (h ^ j * (S : ℝ)⁻¹ ^ (∑ k, (l k).length)) * ln_maj Γ z S v l' ζ) *
        (1 + ENNReal.ofReal (norm_Phi h (S : ℝ≥0) P χ)) ^ j := by
  classical
  have hS0 : (0:ℝ) < S := by exact_mod_cast hS
  set N : norm_Site 4 n → ℝ := fun x => v x * (∏ i, mom_D (l' i) ζ x - ∫ w, ∏ i, mom_D (l' i) w x ∂(mom_ga Γ)) with hN
  have e : ln_Fz Γ z S v l l' ζ = fun χ => ln_Mz z S l N fun _ => χ := by
    funext χ; rw [ln_Mz_apply, ln_Fz]; exact sum_congr rfl fun x _ => by rw [hN]; ring
  rw [e]
  refine ln_diag _ _ (fun u hu => ?_) χ
  rw [ln_Mz_apply, ln_box, sum_image (ln_pt_inj hSn z)]
  have hcl : mom_cl 4 (16 ^ j * (h ^ j * (S : ℝ)⁻¹ ^ (∑ k, (l k).length))) (S : ℝ)⁻¹ (∏ k, mom_D (l k) (u k)) := by
    have key : ∀ s : Finset (Fin j), mom_cl 4 (∏ k ∈ s, (16 * (h * (S : ℝ)⁻¹ ^ (l k).length))) (S : ℝ)⁻¹ (∏ k ∈ s, mom_D (l k) (u k)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using mom_cl_one (P := 4) (inv_nonneg.2 hS0.le)
      | insert i s hi ih =>
        rw [prod_insert hi, prod_insert hi]
        refine ((ln_dir_cl hh hS (hu i) (l i) (hP i)).mul (by positivity) (prod_nonneg fun k _ => by positivity) (by positivity) ih).mono (by positivity)
          (le_of_eq (by norm_num; ring))
    have := key univ
    rwa [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum] at this
  have h1 := ln_abel hcl z S fun x => N (ln_pt z x)
  simp only [Finset.prod_apply] at h1
  refine h1.trans (le_of_eq ?_)
  rw [ln_maj]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  congr 2
  rw [ln_poly]
  have h2 : ∀ x, ln_cut z S v y x * (∏ i, mom_D (l' i) ζ x - ∫ w, ∏ i, mom_D (l' i) w x ∂(mom_ga Γ)) =
      if x ∈ ((ln_cube 4 S).filter fun x => ∀ j, y j ≤ x j).image (ln_pt z) then N x else 0 := fun x => by
    unfold ln_cut; split_ifs <;> simp [hN]
  rw [sum_congr rfl fun x _ => h2 x, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_image]
  exact (ln_pt_inj hSn z).mono (fun x hx => (mem_filter.1 hx).1)

lemma ln_poly_cont {Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ} {l : Fin m → List (Fin 4 × Bool)} {c : norm_Site 4 n → ℝ} :
    Continuous (ln_poly Γ l c) := by
  have h : ∀ (l : List (Fin 4 × Bool)) x, Continuous fun z : norm_Site 4 n → ℝ => mom_D l z x := fun l x => (ln_ev l x).continuous
  unfold ln_poly
  have h2 : ∀ x, Continuous fun z : norm_Site 4 n → ℝ => ∏ i, mom_D (l i) z x := fun x => by
    simp only [← ln_ev_apply]; fun_prop
  exact continuous_finsetSum _ fun x _ => continuous_const.mul ((h2 x).sub continuous_const)

lemma ln_cut_le {z : norm_Site 4 n} {S : ℕ} {v : norm_Site 4 n → ℝ} {G : ℝ} (hG : 0 ≤ G) (hv : ∀ x, |v x| ≤ G) (y : Fin 4 → ℕ) (x : norm_Site 4 n) :
    |ln_cut z S v y x| ≤ G := by
  unfold ln_cut; split_ifs
  · exact hv x
  · simpa using hG

lemma ln_cut_zero {z : norm_Site 4 n} {S : ℕ} {v : norm_Site 4 n → ℝ} (y : Fin 4 → ℕ) {x : norm_Site 4 n} (hx : x ∉ ln_box z S) :
    ln_cut z S v y x = 0 := by
  unfold ln_cut; rw [if_neg fun h => hx (image_subset_image (filter_subset _ _) h)]

/-- The moments of the majorant: a bound for every sub-cube gives one for the majorant. -/
theorem ln_maj_Lp {Γ : Matrix (norm_Site 4 n) (norm_Site 4 n) ℝ} {z : norm_Site 4 n} {S : ℕ} (hS : 1 ≤ S) {v : norm_Site 4 n → ℝ}
    {l' : Fin m → List (Fin 4 × Bool)} {q : ℝ} (hq : 1 ≤ q) {K : ℝ≥0∞}
    (hK : ∀ y, eLpNorm (ln_poly Γ l' (ln_cut z S v y)) (ENNReal.ofReal q) (mom_ga Γ) ≤ K) :
    eLpNorm (ln_maj Γ z S v l') (ENNReal.ofReal q) (mom_ga Γ) ≤ 16 * K := by
  have hS0 : (0:ℝ) < S := by exact_mod_cast hS
  have e : ln_maj Γ z S v l' = ∑ y ∈ ln_cube 4 S, ln_w (S : ℝ)⁻¹ y • fun ζ => |ln_poly Γ l' (ln_cut z S v y) ζ| := by
    funext ζ; simp [ln_maj]
  rw [e]
  refine (eLpNorm_sum_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq)).trans ?_
  have h1 : ∀ y ∈ ln_cube 4 S, eLpNorm (ln_w (S : ℝ)⁻¹ y • fun ζ => |ln_poly Γ l' (ln_cut z S v y) ζ|) (ENNReal.ofReal q) (mom_ga Γ) ≤
      ENNReal.ofReal (ln_w (S : ℝ)⁻¹ y) * K := fun y _ => by
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (ln_w_nonneg (by positivity) y)]
    refine mul_le_mul_right ?_ _
    have := eLpNorm_norm (ln_poly Γ l' (ln_cut z S v y)) (p := ENNReal.ofReal q) (μ := mom_ga Γ) ln_poly_cont.aestronglyMeasurable
    simp only [Real.norm_eq_abs] at this
    rw [this]; exact hK y
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun y _ => ln_w_nonneg (by positivity) y]
  refine mul_le_mul_left ?_ _
  refine (ENNReal.ofReal_le_ofReal (ln_w_sum (by positivity) (by rw [mul_inv_cancel₀ hS0.ne']))).trans (le_of_eq ?_)
  norm_num
end
end Rg
