import FixedCoupling.RgCrS7
import FixedCoupling.RgCrDef
/-!
# Second-order map, part 8: the theorem `crit_second`

The covariances `w_j`, `w_(j+1) = w_j + Γ_(j+1)` are functions of `y - x`, invariant, of range below half the torus (`crS_wGood`);
`crS_coef` writes the numbers of `crit_coef` through the sums of `crS_Vp`; `crS_second` is the statement `crit_second`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
section eight
variable {L N : ℕ} [NeZero L]
lemma crS_w_tr (Nc n : ℕ) (σ a : ℝ) (x y : norm_Site 4 (L ^ N)) : st_wj Nc L N n σ 0 a x y = st_wj Nc L N n σ 0 a 0 (y - x) := by
  simp only [st_wj, Matrix.sum_apply, st_Gam, mom_cov, sub_zero]
lemma crS_w_succ (Nc j : ℕ) (σ a : ℝ) : st_wj Nc L N (j + 1) σ 0 a = st_wj Nc L N j σ 0 a + st_Gam Nc L N j σ 0 a (cov_Tj L σ (j + 1)) := by
  simp only [st_wj, sum_range_succ]
lemma crS_wGood {P Nc j : ℕ} {σ a T : ℝ} (K : mom_Scale P L N j j σ 0 a T 1) {n : ℕ} (hn : n ≤ j + 1) :
    crS_Good fun z : norm_Site 4 (L ^ N) => st_wj Nc L N n σ 0 a 0 z where
  inv T z := by
    have h : st_CovInv (st_wj Nc L N n σ 0 a) := fun S x y => by
      simp only [st_wj, Matrix.sum_apply]
      exact sum_congr rfl fun i _ => stB_Gam_inv _ _ _ _ _ _ S x y
    have h1 := h T 0 z
    have h2 : st_act T z - st_act T 0 = stB_lin (L ^ N) T z := by
      funext i; rw [stB_act_sub, sub_zero]; rfl
    rw [crS_w_tr, h2] at h1; exact h1
  rng z hz := fun i => by
    have h1 : ∃ k ∈ range n, st_Gam Nc L N k σ 0 a (cov_Tj L σ (k + 1)) 0 z ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hz (by simp only [st_wj, Matrix.sum_apply]; exact sum_eq_zero hc)
    obtain ⟨k, hk, h2⟩ := h1
    have hkj : k ≤ j := by have := mem_range.1 hk; omega
    have h3 : (cov_len (z - 0) : ℝ) < cov_Tj L σ (k + 1) := by
      by_contra hc
      exact h2 (st_cov_zero (mom_Tj_nonneg (Nat.cast_nonneg L) K.σ0.le k) 0 z (not_lt.1 hc))
    have h4 := (stB_sc K hkj).hT
    have h5 := stB_len z i
    rw [sub_zero] at h3
    have hL : (81 : ℝ) ≤ L := by exact_mod_cast K.hL
    have h6 : (L : ℝ) ^ (k + 1) ≤ L ^ (j + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h7 : (L : ℝ) ^ (j + 1 + 1) ≤ L ^ N := pow_le_pow_right₀ (by linarith) K.hj
    have h8 : (1 : ℝ) ≤ L ^ (j + 1) := one_le_pow₀ (by linarith)
    have h9 : (L : ℝ) ^ (j + 1 + 1) = L * L ^ (j + 1) := by ring
    have h10 : 2 * (|((z i).valMinAbs : ℝ)| + 2) < (L : ℝ) ^ N := by nlinarith
    have : ((2 * (|crS_co i z| + 2) : ℤ) : ℝ) < (((L ^ N : ℕ) : ℤ) : ℝ) := by push_cast; exact h10
    exact_mod_cast this
/-- The numbers of `crit_coef` through sums of powers of `f = w_j(0,·)`, `f' = w_(j+1)(0,·)`. -/
lemma crS_coef (Nc j : ℕ) (σ m2 : ℝ) (f f' : norm_Site 4 (L ^ N) → ℝ) (hf : f = fun z => st_wj Nc L N j σ 0 m2 0 z)
    (hf' : f' = fun z => st_wj Nc L N (j + 1) σ 0 m2 0 z) :
    let p : ℝ := (L : ℝ) ^ (2 * j); let q : ℝ := (L : ℝ) ^ 2; let τ := f' 0 - f 0
    crit_coef Nc L N j σ m2 =
      { lam := q, a := (∑ z, f z) / p, a' := (∑ z, f' z) / (q * p)
        b := (∑ z, f z * (crS_co 0 z : ℝ) ^ 2) / 2 / p ^ 2, b' := (∑ z, f' z * (crS_co 0 z : ℝ) ^ 2) / 2 / (q * p) ^ 2
        β := 9 * (∑ z, f' z ^ 2 - ∑ z, f z ^ 2), γ := 1 / 3
        θ := -3 * (∑ z, f' z ^ 3 * (crS_co 0 z : ℝ) ^ 2 - ∑ z, f z ^ 3 * (crS_co 0 z : ℝ) ^ 2), η := q * p * (3 * τ)
        ξ := q * p * (6 * (∑ z, f' z ^ 3 - ∑ z, f z ^ 3 - 3 * (∑ z, f z ^ 2) * τ) + 9 * (∑ z, f' z ^ 2 - ∑ z, f z ^ 2) * τ)
        π := q * p * (3 * (∑ z, f z * crS_lap f z - ∑ z, f' z * crS_lap f' z)) } := by
  intro p q τ
  have e1 : (L : ℝ) ^ (2 * (j + 1)) = q * p := by simp only [p, q]; ring
  have e2 : (L : ℝ) ^ (4 * j) = p ^ 2 := by simp only [p]; ring
  have hD : ∑ z, (∑ μ : Fin 4, (2 * (f' z - f z) - (f' (z + Pi.single μ 1) - f (z + Pi.single μ 1)) - (f' (z - Pi.single μ 1) - f (z - Pi.single μ 1)))) *
      (2 * f z + (f' z - f z)) = ∑ z, f z * crS_lap f z - ∑ z, f' z * crS_lap f' z := by
    have a1 : ∀ z, (∑ μ : Fin 4, (2 * (f' z - f z) - (f' (z + Pi.single μ 1) - f (z + Pi.single μ 1)) - (f' (z - Pi.single μ 1) - f (z - Pi.single μ 1)))) =
        crS_lap f z - crS_lap f' z := fun z => by
      rw [crS_lap, crS_lap, ← sum_sub_distrib]; exact sum_congr rfl fun μ _ => by ring
    have a2 := crS_lap_adj f f'
    have a3 : ∀ z, (crS_lap f z - crS_lap f' z) * (2 * f z + (f' z - f z)) = f z * crS_lap f z - f' z * crS_lap f' z + (crS_lap f z * f' z - f z * crS_lap f' z) := fun z => by ring
    simp only [a1, a3, sum_add_distrib, sum_sub_distrib, a2, sub_self, add_zero]
  have hco : ∀ z : norm_Site 4 (L ^ N), (((z 0).valMinAbs : ℤ) : ℝ) = (crS_co 0 z : ℝ) := fun z => rfl
  have g : ∀ z, crit_w Nc L N j σ m2 0 z = f z := fun z => by rw [hf]
  have g' : ∀ z, crit_w Nc L N (j + 1) σ m2 0 z = f' z := fun z => by rw [hf']
  simp only [crit_coef, g, g', hco, e1, e2, hD, flow_Coef.mk.injEq, true_and, and_true]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · congr 2; exact sum_congr rfl fun z _ => mul_comm _ _
  · congr 2; exact sum_congr rfl fun z _ => mul_comm _ _
  · rw [sum_sub_distrib]
  · rw [← sum_sub_distrib]; congr 1; exact sum_congr rfl fun z _ => by ring
  · congr 1; rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib]
    simp only [τ]; rw [← sum_mul, ← mul_sum]
/-- **`crit_second`: the second-order flow of the actual map at `K = 0` with its own `γ`, exactly.** -/
theorem crS_second : crit_second := by
  intro P Nc L N j _ σ m2 hP K g z μ w Γ V c
  have hNc : 2 ≤ Nc := by omega
  have hΓ : Γ.PosSemidef := K.psd (cov_cut_f0 hNc) hNc (cov_f0_zero _)
  have hM : 4 < L ^ N := by
    have h1 := K.hL
    have h2 := K.hj
    exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) _)
  obtain ⟨f, hf⟩ : ∃ f : norm_Site 4 (L ^ N) → ℝ, f = fun z => st_wj Nc L N j σ 0 m2 0 z := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f : norm_Site 4 (L ^ N) → ℝ, f = fun z => st_wj Nc L N (j + 1) σ 0 m2 0 z := ⟨_, rfl⟩
  have hG : crS_Good f := hf ▸ crS_wGood K (by omega)
  have hG' : crS_Good f' := hf' ▸ crS_wGood K le_rfl
  have hs : w + Γ = st_wj Nc L N (j + 1) σ 0 m2 := (crS_w_succ Nc j σ m2).symm
  have h1 : ∀ x y, w x y = f (y - x) := fun x y => by rw [hf]; exact crS_w_tr _ _ _ _ x y
  have h1' : ∀ x y, (w + Γ) x y = f' (y - x) := fun x y => by rw [hf', hs]; exact crS_w_tr _ _ _ _ x y
  have hτ : ∀ x, Γ x x = f' 0 - f 0 := fun x => by
    have a := h1 x x; have b := h1' x x
    rw [sub_self] at a b; rw [← a, ← b, Matrix.add_apply]; ring
  have hc : c = _ := crS_coef (L := L) (N := N) Nc j σ m2 f f' hf hf'
  have hp : (L : ℝ) ^ (2 * j) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne L)
  have hq : (L : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne L)
  have hl : (L : ℝ) ^ (2 * (j + 1)) = (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * j) := by ring
  have hV : ∀ v : ℝ × ℝ × ℝ, (crit_V v : st_Pot L N) = crS_V (v.1 / 4) (v.2.2 / 2) (-v.2.1 / 2) 0 := fun v => by
    funext x S; cases S <;> rfl
  have key := crS_Vp (j := j) hM hΓ h1 h1' hG hG' _ hτ (g / 4) (μ / (L : ℝ) ^ (2 * j) / 2) (-z / 2)
  rw [show crit_gam w Γ V (0 : st_Act L N j) = st_U w Γ V (st_K0 (0 : st_Act L N j)) 0 (gg ⟨(0, 0), le_rfl⟩) from rfl]
  simp only [V] at *
  rw [hV, hV]
  refine key.trans ?_
  rw [hc, hl]
  clear key hc
  simp only [flow_ptg, flow_ptz, flow_ptm, flow_dq, flow_M]
  generalize (L : ℝ) ^ (2 * j) = p at *
  generalize (L : ℝ) ^ 2 = q at *
  congr 1
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
end eight
end Rg
