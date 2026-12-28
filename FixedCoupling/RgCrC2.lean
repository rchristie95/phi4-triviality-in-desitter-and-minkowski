import FixedCoupling.RgCrX1
import FixedCoupling.RgCrDef
/-!
# Fourier sums on the torus of side `M`

`crC_pars`: `∑ g² ≤ 2 M⁻⁴ ∑_k (∑_y cos(2πk·y/M) g(y))²` for `g ≥ 0`. `crC_sy_sum`: the sum of the squares of a function of `k` below `1/crit_sy`.
-/
open Finset MeasureTheory Filter Topology
namespace Rg
open DSTriviality DSTriviality.Flat DSTriviality.Current
variable {M : ℕ} [NeZero M]

/-- The character. -/
noncomputable def crC_E (k : Fin 4 → ℤ) (x : norm_Site 4 M) : ℂ := ∏ μ, (ZMod.stdAddChar (N := M) ((k μ : ZMod M) * x μ) : ℂ)

lemma crC_E_ph (k : Fin 4 → ℤ) (x : norm_Site 4 M) : crC_E k x = Complex.exp ((crit_ph k x : ℝ) * Complex.I) := by
  have h : ∀ μ, (ZMod.stdAddChar (N := M) ((k μ : ZMod M) * x μ) : ℂ) = Complex.exp (((2 * Real.pi / M * ((k μ : ℝ) * ((x μ).val : ℝ)) : ℝ) : ℂ) * Complex.I) := fun μ => by
    have e : ((k μ : ZMod M) * x μ) = ((k μ * ((x μ).val : ℤ) : ℤ) : ZMod M) := by push_cast; rw [ZMod.natCast_zmod_val]
    rw [e, ZMod.stdAddChar_coe]
    congr 1; push_cast; ring
  unfold crC_E crit_ph
  simp only [h]
  rw [← Complex.exp_sum]
  congr 1; push_cast; rw [mul_sum, sum_mul]

lemma crC_E_re (k : Fin 4 → ℤ) (x : norm_Site 4 M) : (crC_E k x).re = Real.cos (crit_ph k x) := by rw [crC_E_ph, Complex.exp_ofReal_mul_I_re]
lemma crC_E_add (k : Fin 4 → ℤ) (x y : norm_Site 4 M) : crC_E k (x + y) = crC_E k x * crC_E k y := by
  unfold crC_E; rw [← prod_mul_distrib]
  exact prod_congr rfl fun μ _ => by rw [Pi.add_apply, mul_add, AddChar.map_add_eq_mul]

lemma crC_cos_add (k : Fin 4 → ℤ) (x y : norm_Site 4 M) : Real.cos (crit_ph k (x + y)) = Real.cos (crit_ph k x + crit_ph k y) := by
  have h := crC_E_add k x y
  rw [crC_E_ph, crC_E_ph, crC_E_ph, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add] at h
  have := congrArg Complex.re h
  rwa [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at this

lemma crC_cos_sub (k : Fin 4 → ℤ) (x y : norm_Site 4 M) : Real.cos (crit_ph k (x - y)) = Real.cos (crit_ph k x - crit_ph k y) := by
  have h := crC_E_add k (x - y) y
  rw [sub_add_cancel, crC_E_ph, crC_E_ph, crC_E_ph] at h
  have h2 : Complex.exp ((crit_ph k (x - y) : ℝ) * Complex.I) = Complex.exp (((crit_ph k x - crit_ph k y : ℝ) : ℂ) * Complex.I) := by
    push_cast
    rw [sub_mul, Complex.exp_sub, h, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have := congrArg Complex.re h2
  rwa [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at this

/-- The representative of a momentum. -/
def crC_rep (k : norm_Site 4 M) : Fin 4 → ℤ := fun μ => (k μ).valMinAbs

lemma crC_orth (x : norm_Site 4 M) : ∑ k : norm_Site 4 M, Real.cos (crit_ph (crC_rep k) x) = if x = 0 then (M : ℝ) ^ 4 else 0 := by
  classical
  have h : ∑ k : norm_Site 4 M, crC_E (crC_rep k) x = if x = 0 then (M : ℂ) ^ 4 else 0 := by
    unfold crC_E crC_rep
    simp only [ZMod.coe_valMinAbs]
    have h3 := Finset.prod_univ_sum (fun _ : Fin 4 => (univ : Finset (ZMod M))) (fun i k => (ZMod.stdAddChar (k * x i) : ℂ))
    rw [Fintype.piFinset_univ] at h3
    rw [← h3]
    simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), ZMod.card]
    split_ifs with hx
    · subst hx; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact prod_eq_zero (mem_univ i) (by rw [ite_eq_right (show x i ≠ 0 from hi)]; simp)
  have := congrArg Complex.re h
  rw [Complex.re_sum] at this
  simp only [crC_E_re] at this
  rw [this]; split_ifs
  · exact_mod_cast Complex.ofReal_re ((M : ℝ) ^ 4)
  · simp

/-- **An inequality of Parseval's type.** -/
theorem crC_pars {g : norm_Site 4 M → ℝ} (g0 : ∀ x, 0 ≤ g x) :
    ∑ y, g y ^ 2 ≤ 2 / (M : ℝ) ^ 4 * ∑ k : norm_Site 4 M, (∑ y, Real.cos (crit_ph (crC_rep k) y) * g y) ^ 2 := by
  have M0 : (0 : ℝ) < (M : ℝ) ^ 4 := by have := NeZero.pos M; positivity
  have e : ∑ k : norm_Site 4 M, (∑ y, Real.cos (crit_ph (crC_rep k) y) * g y) ^ 2 =
      ∑ y, ∑ z, g y * g z * (1 / 2 * ((if y + z = 0 then (M : ℝ) ^ 4 else 0) + if y - z = 0 then (M : ℝ) ^ 4 else 0)) := by
    simp only [← crC_orth, crC_cos_add, crC_cos_sub]
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_add_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Real.cos_add, Real.cos_sub]; ring
  have lo : (M : ℝ) ^ 4 / 2 * ∑ y, g y ^ 2 ≤ ∑ k : norm_Site 4 M, (∑ y, Real.cos (crit_ph (crC_rep k) y) * g y) ^ 2 := by
    rw [e, mul_sum]
    refine sum_le_sum fun y _ => ?_
    refine le_trans ?_ (single_le_sum (f := fun z => g y * g z * (1 / 2 * ((if y + z = 0 then (M : ℝ) ^ 4 else 0) + if y - z = 0 then (M : ℝ) ^ 4 else 0)))
      (fun z _ => mul_nonneg (mul_nonneg (g0 _) (g0 _)) (by split_ifs <;> positivity)) (mem_univ y))
    · simp only [sub_self, ite_true]
      have : 0 ≤ g y * g y * (1 / 2 * (if y + y = 0 then (M : ℝ) ^ 4 else 0)) := mul_nonneg (mul_nonneg (g0 _) (g0 _)) (by split_ifs <;> positivity)
      nlinarith
  calc _ = 2 / (M : ℝ) ^ 4 * ((M : ℝ) ^ 4 / 2 * ∑ y, g y ^ 2) := by
        rw [← mul_assoc, show 2 / (M : ℝ) ^ 4 * ((M : ℝ) ^ 4 / 2) = 1 by rw [div_mul_div_comm, mul_comm, div_self (by positivity)], one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left lo (by positivity)

/-- `crit_sy ≥ 16 |k|²/M²` in the first zone. -/
lemma crC_sy_low (k : norm_Site 4 M) : 16 * (nrm (crC_rep k) : ℝ) ^ 2 / (M : ℝ) ^ 2 ≤ crit_sy M (crC_rep k) := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have one : ∀ μ, 16 * ((crC_rep k μ).natAbs : ℝ) ^ 2 / (M : ℝ) ^ 2 ≤ 2 - 2 * Real.cos (2 * Real.pi * crC_rep k μ / M) := fun μ => by
    have h : ((crC_rep k μ).natAbs : ℝ) = |((crC_rep k μ : ℤ) : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    have b : 2 * |((crC_rep k μ : ℤ) : ℝ)| ≤ M := by
      have := ZMod.natAbs_valMinAbs_le (k μ)
      have : 2 * (crC_rep k μ).natAbs ≤ M := by unfold crC_rep; omega
      rw [← h]; exact_mod_cast this
    have c := Real.cos_le_one_sub_mul_cos_sq (x := 2 * Real.pi * crC_rep k μ / M) (by
      rw [abs_div, abs_mul, abs_of_pos M0, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_le_iff₀ M0]
      nlinarith [Real.pi_pos])
    have e : 2 / Real.pi ^ 2 * (2 * Real.pi * crC_rep k μ / M) ^ 2 = 8 * ((crC_rep k μ : ℤ) : ℝ) ^ 2 / (M : ℝ) ^ 2 := by
      have := Real.pi_pos.ne'; field_simp; ring
    rw [h, sq_abs]
    have e2 : 16 * ((crC_rep k μ : ℤ) : ℝ) ^ 2 / (M : ℝ) ^ 2 = 2 * (8 * ((crC_rep k μ : ℤ) : ℝ) ^ 2 / (M : ℝ) ^ 2) := by ring
    linarith
  obtain ⟨μ, -, hμ⟩ := exists_mem_eq_sup univ ⟨0, mem_univ _⟩ fun i => (crC_rep k i).natAbs
  have : nrm (crC_rep k) = (crC_rep k μ).natAbs := hμ
  rw [this]
  exact (one μ).trans (single_le_sum (f := fun μ => 2 - 2 * Real.cos (2 * Real.pi * crC_rep k μ / M)) (fun i _ => by linarith [Real.cos_le_one (2 * Real.pi * crC_rep k i / M)]) (mem_univ μ))

/-- The sum over the momenta `≠ 0`, with one logarithm. -/
theorem crC_sy_sum {F : norm_Site 4 M → ℝ} (F0 : ∀ k, 0 ≤ F k) (h : ∀ k, crit_sy M (crC_rep k) * F k ≤ 1) :
    ∑ k, F k ^ 2 ≤ F 0 ^ 2 + (M : ℝ) ^ 4 * (1 + Real.log M) := by
  classical
  have M0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.pos M
  rw [← add_sum_erase _ _ (mem_univ (0 : norm_Site 4 M))]
  refine add_le_add le_rfl ?_
  let g : Z4 → ℝ := fun v => if v = 0 then 0 else 1 / (nrm v : ℝ) ^ 2
  have g0 : ∀ v, 0 ≤ g v := fun v => by simp only [g]; split_ifs <;> positivity
  have pt : ∀ k ∈ univ.erase (0 : norm_Site 4 M), F k ^ 2 ≤ (M : ℝ) ^ 4 / 256 * g (crC_rep k) ^ 2 := fun k hk => by
    have k0 : crC_rep k ≠ 0 := fun h => (mem_erase.1 hk).1 (funext fun μ => (ZMod.valMinAbs_eq_zero _).1 (congrFun h μ))
    have n0 : (0 : ℝ) < nrm (crC_rep k) := by
      have : nrm (crC_rep k) ≠ 0 := fun h => k0 (funext fun i => by have := nrm_le.1 h.le i; simp only [Pi.zero_apply]; omega)
      exact_mod_cast Nat.pos_of_ne_zero this
    have b : F k ≤ (M : ℝ) ^ 2 / 16 * g (crC_rep k) := by
      simp only [g, k0, ite_false]
      have := (mul_le_mul_of_nonneg_right (crC_sy_low k) (F0 k)).trans (h k)
      rw [div_mul_eq_mul_div, div_le_one (by positivity)] at this
      rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
    calc _ ≤ ((M : ℝ) ^ 2 / 16 * g (crC_rep k)) ^ 2 := pow_le_pow_left₀ (F0 k) b 2
      _ = _ := by ring
  refine (sum_le_sum pt).trans ?_
  rw [← mul_sum]
  have inj : Function.Injective (crC_rep (M := M)) := fun a b h => funext fun μ => ZMod.injective_valMinAbs (congrFun h μ)
  have s : ∑ k ∈ univ.erase (0 : norm_Site 4 M), g (crC_rep k) ^ 2 ≤ ∑ v ∈ zb M, g v ^ 2 := by
    rw [← sum_image (f := fun v => g v ^ 2) fun a _ b _ h => inj h]
    refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨k, -, rfl⟩ := mem_image.1 hv
    exact mem_zb.2 (nrm_le.2 fun i => (ZMod.natAbs_valMinAbs_le (k i)).trans (Nat.div_le_self _ _))
  have b := (crX_bub_box (G := g) g0 (K := 1) (by simp [g]) (fun v hv => by simp [g, hv]) M)
  have c := crX_harm M
  have L := Real.log_nonneg M1
  have t : ∑ k ∈ univ.erase (0 : norm_Site 4 M), g (crC_rep k) ^ 2 ≤ 256 * (1 + Real.log M) := by nlinarith
  calc _ ≤ (M : ℝ) ^ 4 / 256 * (256 * (1 + Real.log M)) := mul_le_mul_of_nonneg_left t (by positivity)
    _ = _ := by ring

end Rg
