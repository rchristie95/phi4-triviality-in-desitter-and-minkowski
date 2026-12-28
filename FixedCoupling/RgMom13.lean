import FixedCoupling.RgMom12

/-!
`notes/t3_covariance.md`, Section 4, tools for Lemmas 7 and 7a: the row sums and the trace for blocks of variable side.

* `mom_sum5`: `∑_z (1 + κ|z|)^(-5) ≤ (2 + 8/κ)⁴` on the torus. The exponent 5 is the one of the text for the later steps
  (`|α| ≥ 2` in `m^(-3-|α|)`).
* `mom_count`: disjoint blocks with sides between `r(x)/K'` and `K r(x)`: at most `((134+4P) K K')⁴` of the sets `b*`
  contain a given site `x`.
* `mom_noise_form`: exponential moments of the quadratic form of `mom_affine`.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Rg

section sums
variable {n : ℕ} [NeZero n]

/-- `∑_(j ≤ m) (1 + κj)^(-5/4) ≤ 1 + 4/κ`. -/
lemma mom_sum_quart {κ : ℝ} (hκ : 0 < κ) (m : ℕ) :
    ∑ j ∈ range (m + 1), (√(√(1 + κ * j)) ^ 5)⁻¹ ≤ 1 + 4 / κ * (1 - (√(√(1 + κ * m)))⁻¹) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    set u := √(√(1 + κ * m)) with hu
    set w := √(√(1 + κ * ((m + 1 : ℕ) : ℝ))) with hw
    have hu0 : 0 < u := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity))
    have hw0 : 0 < w := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity))
    have hu2 : u ^ 4 = 1 + κ * m := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    have hw2 : w ^ 4 = 1 + κ * ((m + 1 : ℕ) : ℝ) := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    have huw : u ≤ w := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by push_cast; nlinarith))
    have h1 : κ = (w - u) * ((w + u) * (w ^ 2 + u ^ 2)) := by push_cast at hw2; linear_combination hu2 - hw2
    have h2 : 4 / κ * (u⁻¹ - w⁻¹) = 4 / (u * w * ((w + u) * (w ^ 2 + u ^ 2))) := by
      have : w - u ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact hκ.ne' h1
      rw [h1]; field_simp
    have h3 : (w ^ 5)⁻¹ ≤ 4 / (u * w * ((w + u) * (w ^ 2 + u ^ 2))) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : u * w * ((w + u) * (w ^ 2 + u ^ 2)) ≤ w * w * ((w + w) * (w ^ 2 + w ^ 2)) := by gcongr
      nlinarith
    have h4 : 1 + 4 / κ * (1 - w⁻¹) = 1 + 4 / κ * (1 - u⁻¹) + 4 / κ * (u⁻¹ - w⁻¹) := by ring
    rw [h4, h2]
    linarith

lemma mom_sum5 {κ : ℝ} (hκ : 0 < κ) (ρ : norm_Site 4 n → ℝ)
    (hρ : ∀ z i, (((z i).valMinAbs.natAbs : ℕ) : ℝ) ≤ ρ z) :
    ∑ z, ((1 + κ * ρ z) ^ 5)⁻¹ ≤ (2 + 8 / κ) ^ 4 := by
  classical
  set g : ℕ → ℝ := fun j => (√(√(1 + κ * j)) ^ 5)⁻¹ with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by positivity
  have h1 : ∑ k : ZMod n, g k.valMinAbs.natAbs ≤ 2 + 8 / κ := by
    refine (mom_vma_sum g hg0).trans ?_
    have h2 := mom_sum_quart hκ n
    have h3 : 4 / κ * (1 - (√(√(1 + κ * n)))⁻¹) ≤ 4 / κ * 1 := by
      gcongr
      have : 0 ≤ (√(√(1 + κ * n)))⁻¹ := by positivity
      linarith
    calc _ ≤ 2 * (1 + 4 / κ * 1) := by gcongr; linarith
      _ = _ := by ring
  have h2 : ∀ z : norm_Site 4 n, ((1 + κ * ρ z) ^ 5)⁻¹ ≤ ∏ i, g (z i).valMinAbs.natAbs := fun z => by
    have h0 : 0 ≤ ρ z := (Nat.cast_nonneg _).trans (hρ z 0)
    have h3 : ∀ i, (√(√(1 + κ * ρ z)) ^ 5)⁻¹ ≤ g (z i).valMinAbs.natAbs := fun i => by
      have := hρ z i
      have h5 : 0 < √(√(1 + κ * (((z i).valMinAbs.natAbs : ℕ) : ℝ))) :=
        Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity))
      simp only [hg]
      gcongr
    calc ((1 + κ * ρ z) ^ 5)⁻¹ = ∏ _i : Fin 4, (√(√(1 + κ * ρ z)) ^ 5)⁻¹ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul,
            show 5 * 4 = 2 * (2 * 5) by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), pow_mul,
            Real.sq_sqrt (by positivity)]
      _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => h3 i
  refine (Finset.sum_le_sum fun z _ => h2 z).trans ?_
  have h3 := Finset.prod_univ_sum (fun _ : Fin 4 => (univ : Finset (ZMod n)))
    (fun _ k => g k.valMinAbs.natAbs)
  rw [Fintype.piFinset_univ] at h3
  rw [← h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => hg0 _) h1 4

/-- The row sum: `∑_x' r m(x,x')⁻⁵ ≤ C`, if `m(x,x') ≥ r ≥ 1` and `m(x,x') ≥ |x - x'|`. -/
lemma mom_row {r : ℝ} (hr : 1 ≤ r) (x : norm_Site 4 n) (m : norm_Site 4 n → ℝ) (h1 : ∀ y, r ≤ m y)
    (h2 : ∀ y, (cov_len (x - y) : ℝ) ≤ m y) : ∑ y, r * (m y ^ 5)⁻¹ ≤ 320000 := by
  have hr0 : 0 < r := by linarith
  have h3 : ∀ y, r * (m y ^ 5)⁻¹ ≤ 32 * (r ^ 4)⁻¹ * ((1 + r⁻¹ * cov_len (x - y)) ^ 5)⁻¹ := fun y => by
    have a1 : r * (1 + r⁻¹ * cov_len (x - y)) / 2 ≤ m y := by
      rw [mul_add, mul_one, mul_inv_cancel_left₀ hr0.ne']; linarith [h1 y, h2 y]
    have a2 : (0:ℝ) < 1 + r⁻¹ * cov_len (x - y) := by positivity
    calc r * (m y ^ 5)⁻¹ ≤ r * ((r * (1 + r⁻¹ * cov_len (x - y)) / 2) ^ 5)⁻¹ := by gcongr
      _ = _ := by rw [div_pow, mul_pow]; field_simp; norm_num
  refine (Finset.sum_le_sum fun y _ => h3 y).trans ?_
  rw [← Finset.mul_sum]
  have h4 : ∑ y : norm_Site 4 n, ((1 + r⁻¹ * (cov_len (x - y) : ℝ)) ^ 5)⁻¹ =
      ∑ z : norm_Site 4 n, ((1 + r⁻¹ * (cov_len z : ℝ)) ^ 5)⁻¹ :=
    Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => rfl
  have h5 := mom_sum5 (n := n) (inv_pos.2 hr0) (fun z => (cov_len z : ℝ)) fun z i => by
    exact_mod_cast Finset.single_le_sum (f := fun i => ((z i).valMinAbs.natAbs)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  rw [h4]
  calc _ ≤ 32 * (r ^ 4)⁻¹ * (2 + 8 / r⁻¹) ^ 4 := by gcongr
    _ ≤ 32 * (r ^ 4)⁻¹ * (10 * r) ^ 4 := by
        gcongr; rw [div_inv_eq_mul]; linarith
    _ = 320000 := by rw [mul_pow]; field_simp; norm_num

end sums

/-! ### Blocks of variable side -/

section blocks
variable {M : ℕ} [NeZero M]

lemma mom_box_card_ge (b : norm_Site 4 M) {S : ℕ} (hS : S ≤ M) : S ^ 4 ≤ (mom_box b 0 S).card := by
  classical
  have h := Finset.card_le_card_of_injOn (s := Fintype.piFinset fun _ : Fin 4 => Finset.Ico (0:ℤ) S)
    (t := mom_box b 0 S) (fun k => b + mom_pr M k) (fun k hk => mom_mem_box.2 ⟨k, fun i =>
      Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hk i), rfl⟩) (fun k hk k' hk' h => by
    have h1 : mom_pr M k = mom_pr M k' := add_left_cancel h
    ext i
    have h2 := congrFun h1 i
    rw [mom_pr_apply, mom_pr_apply, ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
    have a1 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hk i)
    have a2 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hk' i)
    have hSM : (S:ℤ) ≤ M := by exact_mod_cast hS
    have := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> linarith)
    linarith)
  simpa [Fintype.card_piFinset] using h

/-- The number of the sets `b*` that contain a site. -/
lemma mom_count {P : ℕ} {ι : Type*} [Fintype ι] (b : ι → norm_Site 4 M) (S : ι → ℕ)
    (hSM : ∀ i, S i ≤ M) (hd : ∀ i j, i ≠ j → Disjoint (mom_box (b i) 0 (S i)) (mom_box (b j) 0 (S j)))
    {K K' ρ : ℝ} (hK : 1 ≤ K) (hK' : 1 ≤ K') (hρ : 1 ≤ ρ) (x : norm_Site 4 M)
    (h1 : ∀ i, x ∈ mom_star P (S i) (b i) → (S i : ℝ) ≤ K * ρ ∧ ρ ≤ K' * S i) :
    ((univ.filter fun i => x ∈ mom_star P (S i) (b i)).card : ℝ) ≤ ((134 + 4 * P) * (K * K')) ^ 4 := by
  classical
  set s := ⌈K * ρ⌉₊ with hs
  have hKρ : 1 ≤ K * ρ := one_le_mul_of_one_le_of_one_le hK hρ
  have hs2 : (s:ℝ) ≤ 2 * (K * ρ) := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ K * ρ)
    linarith
  set I := univ.filter fun i => x ∈ mom_star P (S i) (b i) with hI
  have h2 : ∀ i ∈ I, mom_box (b i) 0 (S i) ⊆ mom_box x (-(33 + P) * s) ((-(33 + P) * s) + ((67 + 2 * P) * s : ℕ)) := by
    intro i hi y hy
    have hx := (Finset.mem_filter.1 hi).2
    have hSs : (S i : ℤ) ≤ s := by
      have : (S i : ℝ) ≤ s := (h1 i hx).1.trans (Nat.le_ceil _)
      exact_mod_cast this
    obtain ⟨k, hk, e⟩ := mom_mem_box.1 hx
    obtain ⟨k', hk', rfl⟩ := mom_mem_box.1 hy
    refine mom_mem_box.2 ⟨k' - k, fun j => ?_, by rw [e, map_sub]; abel⟩
    have a1 := hk j; have a2 := hk' j
    have hP0 : (0:ℤ) ≤ P := Int.natCast_nonneg P
    have a3 : (P:ℤ) * S i ≤ P * s := mul_le_mul_of_nonneg_left hSs hP0
    rw [Pi.sub_apply]; push_cast
    constructor <;> nlinarith
  have h3 : ∑ i ∈ I, (S i) ^ 4 ≤ ((67 + 2 * P) * s) ^ 4 := by
    calc _ ≤ ∑ i ∈ I, (mom_box (b i) 0 (S i)).card := Finset.sum_le_sum fun i _ => mom_box_card_ge _ (hSM i)
      _ = (I.biUnion fun i => mom_box (b i) 0 (S i)).card :=
          (Finset.card_biUnion fun i _ j _ hij => hd i j hij).symm
      _ ≤ _ := (Finset.card_le_card (Finset.biUnion_subset.2 h2)).trans (mom_box_card x _ _)
  have h4 : (I.card : ℝ) * (ρ / K') ^ 4 ≤ ((67 + 2 * P) * s) ^ 4 := by
    calc (I.card : ℝ) * (ρ / K') ^ 4 = ∑ i ∈ I, (ρ / K') ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I, (S i : ℝ) ^ 4 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have := (h1 i (Finset.mem_filter.1 hi).2).2
          gcongr
          rw [div_le_iff₀ (by linarith)]; linarith
      _ ≤ _ := by exact_mod_cast h3
  have hρ0 : 0 < ρ := by linarith
  have hK0 : 0 < K' := by linarith
  have h5 : ((67 + 2 * P : ℝ) * s) ^ 4 ≤ ((67 + 2 * P) * (2 * (K * ρ))) ^ 4 := by gcongr
  have h6 := h4.trans h5
  rw [← le_div_iff₀ (by positivity)] at h6
  refine h6.trans (le_of_eq ?_)
  rw [← div_pow]; congr 1; field_simp; ring

/-- Exponential moments of the quadratic form of `mom_affine`, blocks of variable side. -/
theorem mom_noise_form (P : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (b : ι → norm_Site 4 M) (S : ι → ℕ), (∀ i, 0 < S i) → (∀ i, S i ≤ M) →
    (∀ i j, i ≠ j → Disjoint (mom_box (b i) 0 (S i)) (mom_box (b j) 0 (S j))) →
    ∀ (r : norm_Site 4 M → ℝ) (K K' : ℝ), 1 ≤ K → 1 ≤ K' → (∀ x, 1 ≤ r x) →
    (∀ i, ∀ x ∈ mom_star P (S i) (b i), (S i : ℝ) ≤ K * r x ∧ r x ≤ K' * S i) →
    ∀ (Z : Matrix (norm_Site 4 M) (norm_Site 4 M) ℝ), Z.PosSemidef → ∀ CE : ℝ, 0 ≤ CE →
    (∀ l l' : List (Fin 4 × Bool), 2 ≤ l.length → l.length ≤ P + 4 → 2 ≤ l'.length → l'.length ≤ P + 4 → ∀ x x',
      |mom_DD Z l l' x x'| ≤ CE * ((max (max (r x) (r x')) (cov_len (x - x'))) ^ (l.length + l'.length + 2))⁻¹) →
    ∀ c : ℝ, 0 ≤ c → c * (C * CE * (K ^ (2 * P + 10) * (K * K') ^ 4)) ≤ 1/4 →
    Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 M) =>
        Real.exp (c * ∑ i, ((S i : ℝ) ^ 2)⁻¹ * mom_S2 (S i) (P + 4) (mom_star P (S i) (b i)) (WithLp.ofLp ζ)))
        (multivariateGaussian 0 Z) ∧
      ∫ ζ : EuclideanSpace ℝ (norm_Site 4 M),
        Real.exp (c * ∑ i, ((S i : ℝ) ^ 2)⁻¹ * mom_S2 (S i) (P + 4) (mom_star P (S i) (b i)) (WithLp.ofLp ζ))
          ∂(multivariateGaussian 0 Z) ≤
        Real.exp (c * (C * CE * (K ^ (2 * P + 10) * (K * K') ^ 4)) * Fintype.card ι) := by
  classical
  set W : ℝ := ((mom_nW (P + 4) : ℕ) : ℝ) with hW
  have hW0 : 0 ≤ W := by positivity
  set C : ℝ := 1 + W * (134 + 4 * P) ^ 4 * 320000 with hC
  refine ⟨C, by rw [hC]; linarith [show 0 ≤ W * (134 + 4 * (P:ℝ)) ^ 4 * 320000 by positivity],
    fun M _ ι _ _ b S hS hSM hd r K K' hK hK' hr hrS Z hZ CE hCE hent c hc hsm => ?_⟩
  have hK0 : 0 < K := by linarith
  have hK'0 : 0 < K' := by linarith
  set m : norm_Site 4 M → norm_Site 4 M → ℝ := fun x x' => max (max (r x) (r x')) (cov_len (x - x')) with hm
  have hm1 : ∀ x x', r x ≤ m x x' := fun x x' => (le_max_left _ _).trans (le_max_left _ _)
  have hm2 : ∀ x x', r x' ≤ m x x' := fun x x' => (le_max_right _ _).trans (le_max_left _ _)
  have hm3 : ∀ x x', (cov_len (x - x') : ℝ) ≤ m x x' := fun x x' => le_max_right _ _
  have hr0 : ∀ x, 0 < r x := fun x => by linarith [hr x]
  have hm0 : ∀ x x', 0 < m x x' := fun x x' => (hr0 x).trans_le (hm1 x x')
  let a : ι → mom_W (P + 4) → norm_Site 4 M → ℝ := fun i w x =>
    if 2 ≤ (w.1 : ℕ) ∧ x ∈ mom_star P (S i) (b i) then √c * (S i : ℝ) ^ ((w.1 : ℕ) - 1) else 0
  have hwP : ∀ w : mom_W (P + 4), (w.1 : ℕ) ≤ P + 4 := fun w => Nat.lt_succ_iff.1 w.1.2
  have hent' : ∀ w w' : mom_W (P + 4), 2 ≤ (w.1 : ℕ) → 2 ≤ (w'.1 : ℕ) → ∀ x x',
      |mom_DD Z (List.ofFn w.2) (List.ofFn w'.2) x x'| ≤ CE * ((m x x') ^ ((w.1 : ℕ) + w'.1 + 2))⁻¹ := by
    intro w w' hw hw' x x'
    have := hent (List.ofFn w.2) (List.ofFn w'.2) (by simpa using hw) (by simpa using hwP w) (by simpa using hw')
      (by simpa using hwP w') x x'
    simpa only [List.length_ofFn] using this
  -- the entries
  have he : ∀ i w x i' w' x', |a i w x * a i' w' x' * mom_DD Z (List.ofFn w.2) (List.ofFn w'.2) x x'| ≤
      if x' ∈ mom_star P (S i') (b i') then c * CE * K ^ (2 * P + 6) * (r x * ((m x x') ^ 5)⁻¹) else 0 := by
    intro i w x i' w' x'
    have hpos : 0 ≤ c * CE * K ^ (2 * P + 6) * (r x * ((m x x') ^ 5)⁻¹) := by
      have := hr0 x; have := hm0 x x'; positivity
    by_cases h1 : 2 ≤ (w.1 : ℕ) ∧ x ∈ mom_star P (S i) (b i)
    swap
    · simp only [a, h1, ite_false, zero_mul, abs_zero]; split_ifs <;> first | exact hpos | exact le_rfl
    by_cases h2 : 2 ≤ (w'.1 : ℕ) ∧ x' ∈ mom_star P (S i') (b i')
    swap
    · simp only [a, h2, ite_false, zero_mul, mul_zero, abs_zero]; split_ifs <;> first | exact hpos | exact le_rfl
    simp only [a, h1, h2, and_self, ite_true]
    obtain ⟨q, hq⟩ : ∃ q, (w.1 : ℕ) = q + 2 := ⟨_, (Nat.sub_add_cancel h1.1).symm⟩
    obtain ⟨q', hq'⟩ : ∃ q, (w'.1 : ℕ) = q + 2 := ⟨_, (Nat.sub_add_cancel h2.1).symm⟩
    have e1 := hent' w w' h1.1 h2.1 x x'
    generalize mom_DD Z (List.ofFn w.2) (List.ofFn w'.2) x x' = dd at e1 ⊢
    have a1 := (hrS i x h1.2).1
    have a2 := (hrS i' x' h2.2).1
    have b1 := hwP w; have b2 := hwP w'
    rw [hq] at b1; rw [hq'] at b2
    rw [hq, hq'] at e1 ⊢
    rw [show q + 2 - 1 = q + 1 by omega, show q' + 2 - 1 = q' + 1 by omega, abs_mul,
      abs_of_nonneg (by positivity)]
    have hrx := hr0 x; have hmx := hm0 x x'
    have c1 : (S i' : ℝ) ≤ K * m x x' := a2.trans (by gcongr; exact hm2 x x')
    calc _ ≤ √c * (S i : ℝ) ^ (q + 1) * (√c * (S i' : ℝ) ^ (q' + 1)) *
          (CE * ((m x x') ^ (q + 2 + (q' + 2) + 2))⁻¹) := by gcongr
      _ ≤ √c * (K * r x) ^ (q + 1) * (√c * (K * m x x') ^ (q' + 1)) *
          (CE * ((m x x') ^ (q + 2 + (q' + 2) + 2))⁻¹) := by gcongr
      _ = c * CE * K ^ (q + q' + 2) * (r x * ((m x x') ^ 5)⁻¹) * ((r x) ^ q * ((m x x') ^ q)⁻¹) := by
          rw [mul_pow, mul_pow, show c * CE = √c * √c * CE by rw [Real.mul_self_sqrt hc]]
          have : (m x x') ^ (q + 2 + (q' + 2) + 2) = (m x x') ^ (q' + 1) * ((m x x') ^ 5 * (m x x') ^ q) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
          rw [this, mul_inv, mul_inv]; field_simp; ring
      _ ≤ c * CE * K ^ (q + q' + 2) * (r x * ((m x x') ^ 5)⁻¹) * 1 := by
          gcongr
          rw [← div_eq_mul_inv, ← div_pow]
          exact pow_le_one₀ (by positivity) ((div_le_one hmx).2 (hm1 x x'))
      _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by omega))
                (by positivity)) (by positivity)
  -- the row sums
  have hrow : ∀ i w x, ∑ i', ∑ w' : mom_W (P + 4), ∑ x', |a i w x * a i' w' x' *
      mom_DD Z (List.ofFn w.2) (List.ofFn w'.2) x x'| ≤ 1/4 := by
    intro i w x
    have hrx := hr0 x
    refine le_trans ?_ hsm
    calc _ ≤ ∑ i', ∑ _w' : mom_W (P + 4), ∑ x', if x' ∈ mom_star P (S i') (b i') then
          c * CE * K ^ (2 * P + 6) * (r x * ((m x x') ^ 5)⁻¹) else 0 :=
          Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun w' _ => Finset.sum_le_sum fun x' _ => he i w x i' w' x'
      _ = W * ∑ x', ∑ i', if x' ∈ mom_star P (S i') (b i') then
          c * CE * K ^ (2 * P + 6) * (r x * ((m x x') ^ 5)⁻¹) else 0 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          rw [Finset.sum_comm, hW, mom_nW]
      _ ≤ W * ∑ x', ((134 + 4 * P) * (K * K')) ^ 4 * (c * CE * K ^ (2 * P + 6) * (r x * ((m x x') ^ 5)⁻¹)) := by
          gcongr with x' _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have := hm0 x x'
          gcongr
          exact mom_count b S hSM hd hK hK' (hr x') x' fun i hi => hrS i x' hi
      _ = W * (((134 + 4 * P) * (K * K')) ^ 4 * (c * CE * K ^ (2 * P + 6))) * ∑ x', r x * ((m x x') ^ 5)⁻¹ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x' _ => by ring
      _ ≤ W * (((134 + 4 * P) * (K * K')) ^ 4 * (c * CE * K ^ (2 * P + 6))) * 320000 := by
          gcongr; exact mom_row (hr x) x (m x) (hm1 x) (hm3 x)
      _ = c * (W * (134 + 4 * P) ^ 4 * 320000 * CE * (K ^ (2 * P + 6) * (K * K') ^ 4)) := by ring
      _ ≤ _ := by
          gcongr
          · rw [hC]; linarith
          · norm_num
  -- the trace
  have hT : ∑ i, ∑ w : mom_W (P + 4), ∑ x, a i w x ^ 2 * mom_DD Z (List.ofFn w.2) (List.ofFn w.2) x x ≤
      c * (W * (65 + 2 * P) ^ 4 * CE * K ^ (2 * P + 10)) * Fintype.card ι := by
    have h1 : ∀ i (w : mom_W (P + 4)), ∑ x, a i w x ^ 2 * mom_DD Z (List.ofFn w.2) (List.ofFn w.2) x x ≤
        c * ((65 + 2 * P) ^ 4 * CE * K ^ (2 * P + 10)) := by
      intro i w
      have hSi : (0:ℝ) < S i := by exact_mod_cast hS i
      have h2 : ∀ x, a i w x ^ 2 * mom_DD Z (List.ofFn w.2) (List.ofFn w.2) x x ≤
          if x ∈ mom_star P (S i) (b i) then c * CE * K ^ (2 * P + 10) * ((S i : ℝ) ^ 4)⁻¹ else 0 := by
        intro x
        by_cases h1 : 2 ≤ (w.1 : ℕ) ∧ x ∈ mom_star P (S i) (b i)
        swap
        · simp only [a, h1, ite_false, zero_pow two_ne_zero, zero_mul]; split_ifs <;> positivity
        simp only [a, h1, and_self, ite_true]
        obtain ⟨q, hq⟩ : ∃ q, (w.1 : ℕ) = q + 2 := ⟨_, (Nat.sub_add_cancel h1.1).symm⟩
        have e1 := (le_abs_self _).trans (hent' w w h1.1 h1.1 x x)
        generalize mom_DD Z (List.ofFn w.2) (List.ofFn w.2) x x = dd at e1 ⊢
        have a1 := (hrS i x h1.2).1
        have b1 := hwP w
        rw [hq] at b1 e1 ⊢
        rw [show q + 2 - 1 = q + 1 by omega]
        have hrx := hr0 x
        have a3 : (S i : ℝ) / K ≤ r x := by rw [div_le_iff₀ hK0]; linarith
        have a4 : (S i : ℝ) / K ≤ m x x := a3.trans (hm1 x x)
        have hmx := hm0 x x
        calc _ ≤ (√c * (S i : ℝ) ^ (q + 1)) ^ 2 * (CE * ((m x x) ^ (q + 2 + (q + 2) + 2))⁻¹) := by gcongr
          _ ≤ (√c * (S i : ℝ) ^ (q + 1)) ^ 2 * (CE * (((S i : ℝ) / K) ^ (q + 2 + (q + 2) + 2))⁻¹) := by gcongr
          _ = c * CE * K ^ (2 * q + 6) * ((S i : ℝ) ^ 4)⁻¹ := by
              have e2 : (S i : ℝ) ^ (q + 2 + (q + 2) + 2) = ((S i : ℝ) ^ (q + 1)) ^ 2 * (S i : ℝ) ^ 4 := by
                rw [← pow_mul, ← pow_add]; congr 1; ring
              rw [mul_pow, Real.sq_sqrt hc, div_pow, inv_div, e2, show q + 2 + (q + 2) + 2 = 2 * q + 6 by ring]
              field_simp
          _ ≤ _ := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by omega))
                (by positivity)) (by positivity)
      calc _ ≤ _ := Finset.sum_le_sum fun x _ => h2 x
        _ = (mom_star P (S i) (b i)).card * (c * CE * K ^ (2 * P + 10) * ((S i : ℝ) ^ 4)⁻¹) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((65 + 2 * P) * S i) ^ 4 * (c * CE * K ^ (2 * P + 10) * ((S i : ℝ) ^ 4)⁻¹) := by
            gcongr; exact_mod_cast mom_star_card P (S i) (b i)
        _ = _ := by rw [mul_pow]; field_simp
    calc _ ≤ ∑ _i : ι, ∑ _w : mom_W (P + 4), c * ((65 + 2 * P) ^ 4 * CE * K ^ (2 * P + 10)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun w _ => h1 i w
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [hW, mom_nW]; ring
  have h3 := mom_form hZ a hrow hT
  have h4 : ∀ ζ : norm_Site 4 M → ℝ, ∑ i, ∑ w : mom_W (P + 4), ∑ x, (a i w x * norm_diffs w.2 ζ x) ^ 2 =
      c * ∑ i, ((S i : ℝ) ^ 2)⁻¹ * mom_S2 (S i) (P + 4) (mom_star P (S i) (b i)) ζ := by
    intro ζ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hSi : (0:ℝ) < S i := by exact_mod_cast hS i
    rw [mom_S2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : 2 ≤ (w.1 : ℕ)
    · rw [ite_eq_left hw, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_subset (Finset.subset_univ (mom_star P (S i) (b i)))]
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp only [a, hx, hw, and_self, ite_true]
        generalize norm_diffs w.2 ζ x = dd
        obtain ⟨q, hq⟩ : ∃ q, (w.1 : ℕ) = q + 1 := ⟨_, (Nat.sub_add_cancel (by omega : 1 ≤ (w.1 : ℕ))).symm⟩
        rw [mul_assoc, mul_pow (√c), Real.sq_sqrt hc, hq, Nat.add_sub_cancel, pow_succ]
        field_simp
        ring
      · intro x _ hx
        simp [a, hx]
    · simp [a, hw]
  simp only [h4] at h3
  refine ⟨h3.1, h3.2.trans (Real.exp_le_exp.2 ?_)⟩
  have h5 : 2 * (W * (65 + 2 * (P:ℝ)) ^ 4) ≤ C := by
    rw [hC]
    have : (65 + 2 * (P:ℝ)) ^ 4 ≤ (134 + 4 * P) ^ 4 := by gcongr <;> linarith [(Nat.cast_nonneg P : (0:ℝ) ≤ P)]
    nlinarith [show 0 ≤ W * (134 + 4 * (P:ℝ)) ^ 4 by positivity, mul_le_mul_of_nonneg_left this hW0]
  have h6 : (1:ℝ) ≤ (K * K') ^ 4 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hK hK')
  calc _ = c * (2 * (W * (65 + 2 * (P:ℝ)) ^ 4) * CE * (K ^ (2 * P + 10) * 1)) * Fintype.card ι := by ring
    _ ≤ _ := by gcongr

end blocks
end Rg
