import DSTriviality.Hankel

/-!
# Fourier transforms of reflection positive functions

`T(n, y)` is a summable function of a "time" `n ∈ ℤ` and a "position" `y ∈ ℤ^k` that is reflection positive in time (`Dir`).  Its Fourier transform at a
fixed momentum `q` in the space directions is the cosine series of a sequence with positive Hankel forms (`Dir.hk`, `Dir.eq_four`).  Hence it is
nonnegative and decreasing in the momentum `p ∈ [0, π]` of the time direction, and `(1 - cos p) · T̂(p, q)` is increasing.
-/

open Finset Filter Topology

namespace DSTriviality.Hankel

variable {k : ℕ}

/-- The cube `[0, ℓ)^k`. -/
def cube (k ℓ : ℕ) : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Ico (0 : ℤ) ℓ

lemma card_cube (ℓ : ℕ) : #(cube k ℓ) = ℓ ^ k := by simp [cube]

/-- The number of `z` in the cube with `z + u` in the cube. -/
lemma card_shift (ℓ : ℕ) (u : Fin k → ℤ) : (#{z ∈ cube k ℓ | z + u ∈ cube k ℓ} : ℝ) = ∏ j, ((ℓ - (u j).natAbs : ℕ) : ℝ) := by
  have e : ({z ∈ cube k ℓ | z + u ∈ cube k ℓ} : Finset (Fin k → ℤ)) = Fintype.piFinset fun j => Ico (max 0 (-u j)) (min (ℓ : ℤ) (ℓ - u j)) := by
    ext z
    simp only [cube, mem_filter, Fintype.mem_piFinset, mem_Ico, Pi.add_apply, max_le_iff, lt_min_iff, ← forall_and]
    exact forall_congr' fun j => by constructor <;> intro h <;> (refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega)
  rw [e, Fintype.card_piFinset, Nat.cast_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [Int.card_Ico]
  congr 1
  omega

/-- Sums over pairs of points of the cube. -/
lemma avg_eq {h : (Fin k → ℤ) → ℝ} (s : Summable h) (ℓ : ℕ) :
    ∑ y ∈ cube k ℓ, ∑ z ∈ cube k ℓ, h (y - z) = ∑' u, (∏ j, ((ℓ - (u j).natAbs : ℕ) : ℝ)) * h u := by
  classical
  have one : ∀ z, ∑ y ∈ cube k ℓ, h (y - z) = ∑' u, if z + u ∈ cube k ℓ then h u else 0 := fun z => by
    rw [← (Equiv.subRight z).tsum_eq fun u => if z + u ∈ cube k ℓ then h u else 0, tsum_eq_sum (s := cube k ℓ) fun y hy => ?_]
    · exact sum_congr rfl fun y hy => by simp [hy]
    · simp [hy]
  have sm : ∀ z, Summable fun u => if z + u ∈ cube k ℓ then h u else 0 := fun z =>
    Summable.of_norm_bounded s.norm fun u => by split_ifs <;> simp
  rw [sum_comm, sum_congr rfl fun z _ => one z, ← Summable.tsum_finsetSum fun z _ => sm z]
  refine tsum_congr fun u => ?_
  rw [← card_shift, ← sum_filter, sum_const, nsmul_eq_mul]

/-- Averages over the cube converge to the sum. -/
lemma avg_lim {h : (Fin k → ℤ) → ℝ} (s : Summable h) :
    Tendsto (fun ℓ : ℕ => ((ℓ : ℝ) ^ k)⁻¹ * ∑ y ∈ cube k ℓ, ∑ z ∈ cube k ℓ, h (y - z)) atTop (𝓝 (∑' u, h u)) := by
  have e : ∀ ℓ : ℕ, ((ℓ : ℝ) ^ k)⁻¹ * ∑ y ∈ cube k ℓ, ∑ z ∈ cube k ℓ, h (y - z) = ∑' u, (((ℓ : ℝ) ^ k)⁻¹ * ∏ j, ((ℓ - (u j).natAbs : ℕ) : ℝ)) * h u := fun ℓ => by
    rw [avg_eq s, ← tsum_mul_left]; exact tsum_congr fun u => by ring
  simp only [e]
  have fac : ∀ (ℓ : ℕ) (u : Fin k → ℤ), ((ℓ : ℝ) ^ k)⁻¹ * ∏ j, ((ℓ - (u j).natAbs : ℕ) : ℝ) = ∏ j, (((ℓ - (u j).natAbs : ℕ) : ℝ) / ℓ) := fun ℓ u => by
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, inv_mul_eq_div]
  have b : ∀ (ℓ m : ℕ), 0 ≤ ((ℓ - m : ℕ) : ℝ) / ℓ ∧ ((ℓ - m : ℕ) : ℝ) / ℓ ≤ 1 := fun ℓ m =>
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le _ _) (Nat.cast_nonneg _)⟩
  refine tendsto_tsum_of_dominated_convergence s.norm (fun u => ?_) (Eventually.of_forall fun ℓ u => ?_)
  · have : Tendsto (fun ℓ : ℕ => ∏ j, (((ℓ - (u j).natAbs : ℕ) : ℝ) / ℓ)) atTop (𝓝 (∏ j : Fin k, (1 : ℝ))) := by
      refine tendsto_finsetProd _ fun j _ => ?_
      have t : Tendsto (fun ℓ : ℕ => 1 - ((u j).natAbs : ℝ) / ℓ) atTop (𝓝 1) := by
        have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
        have := h1.sub (tendsto_const_div_atTop_nhds_zero_nat ((u j).natAbs : ℝ))
        rwa [sub_zero] at this
      refine t.congr' ?_
      filter_upwards [eventually_ge_atTop (max 1 (u j).natAbs)] with ℓ hℓ
      have h1 : 1 ≤ ℓ := (le_max_left _ _).trans hℓ
      have : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
      rw [Nat.cast_sub ((le_max_right _ _).trans hℓ), sub_div, div_self this]
    simp only [fac]
    simpa using this.mul_const (h u)
  · rw [fac, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun j _ => (b _ _).1)]
    exact prod_le_one₀ (fun j _ => (b _ _).1) fun j _ => (b _ _).2

/-- The scalar product. -/
def dt (q : Fin k → ℝ) (y : Fin k → ℤ) : ℝ := ∑ j, q j * y j

lemma dt_sub (q : Fin k → ℝ) (y z : Fin k → ℤ) : dt q (y - z) = dt q y - dt q z := by
  unfold dt; rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by rw [Pi.sub_apply]; push_cast; ring

/-- Reflection positivity in the first variable. -/
structure Dir (T : ℤ → (Fin k → ℤ) → ℝ) : Prop where
  nonneg : ∀ n y, 0 ≤ T n y
  sum : Summable fun x : ℤ × (Fin k → ℤ) => T x.1 x.2
  even : ∀ n y, T (-n) y = T n y
  rp : ∀ (ι : Type) [Fintype ι] (e : ι → ℕ) (y : ι → Fin k → ℤ) (c : ι → ℝ) (ε : ℕ), ε ≤ 1 → 0 ≤ ∑ a, ∑ b, c a * c b * T ((e a + e b + ε : ℕ) : ℤ) (y a - y b)

variable {T : ℤ → (Fin k → ℤ) → ℝ}

/-- The Fourier transform in the space directions. -/
noncomputable def wv (T : ℤ → (Fin k → ℤ) → ℝ) (q : Fin k → ℝ) (n : ℕ) : ℝ := ∑' y, T n y * Real.cos (dt q y)

lemma Dir.sum1 (h : Dir T) (n : ℤ) : Summable (T n) := h.sum.comp_injective (i := fun y => (n, y)) fun _ _ e => (Prod.ext_iff.1 e).2

lemma Dir.sumc (h : Dir T) (q : Fin k → ℝ) (n : ℤ) : Summable fun y => T n y * Real.cos (dt q y) :=
  Summable.of_norm_bounded (h.sum1 n) fun y => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h.nonneg n y)]
    exact mul_le_of_le_one_right (h.nonneg n y) (Real.abs_cos_le_one _)

/-- **The Hankel forms at a fixed momentum are positive.** -/
theorem Dir.hk (h : Dir T) (q : Fin k → ℝ) : Hk (wv T q) := fun ι _ e c n => by
  classical
  obtain ⟨m, ε, hε, rfl⟩ : ∃ m ε, ε ≤ 1 ∧ n = 2 * m + ε := ⟨n / 2, n % 2, by omega, by omega⟩
  have L : Tendsto (fun ℓ : ℕ => ∑ a, ∑ b, c a * c b * (((ℓ : ℝ) ^ k)⁻¹ * ∑ y ∈ cube k ℓ, ∑ z ∈ cube k ℓ, T ((e a + e b + (2 * m + ε) : ℕ) : ℤ) (y - z) * Real.cos (dt q (y - z)))) atTop
      (𝓝 (∑ a, ∑ b, c a * c b * wv T q (e a + e b + (2 * m + ε)))) :=
    tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => (avg_lim (h.sumc q _)).const_mul _
  refine ge_of_tendsto' L fun ℓ => ?_
  have p : ∀ g : (Fin k → ℤ) → ℝ, 0 ≤ ∑ a, ∑ b, ∑ y ∈ cube k ℓ, ∑ z ∈ cube k ℓ, c a * g y * (c b * g z) * T ((e a + e b + (2 * m + ε) : ℕ) : ℤ) (y - z) := fun g => by
    have := h.rp (ι × cube k ℓ) (fun a => e a.1 + m) (fun a => a.2) (fun a => c a.1 * g a.2) ε hε
    refine this.trans_eq ?_
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_coe_sort (cube k ℓ)]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_coe_sort (cube k ℓ)]
    refine sum_congr rfl fun z _ => ?_
    rw [show e a + m + (e b + m) + ε = e a + e b + (2 * m + ε) by ring]
  have two := add_nonneg (p fun y => Real.cos (dt q y)) (p fun y => Real.sin (dt q y))
  refine (mul_nonneg (by positivity : 0 ≤ ((ℓ : ℝ) ^ k)⁻¹) two).trans_eq ?_
  simp only [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [dt_sub, Real.cos_sub]; ring

lemma Dir.wv_sum (h : Dir T) (q : Fin k → ℝ) : Summable (wv T q) := by
  have s : Summable fun n : ℤ => ∑' y, T n y := h.sum.prod
  refine Summable.of_norm_bounded (s.comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective) fun n => ?_
  refine (norm_tsum_le_tsum_norm (h.sumc q n).norm).trans ((h.sumc q n).norm.tsum_le_tsum (fun y => ?_) (h.sum1 n))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h.nonneg n y)]
  exact mul_le_of_le_one_right (h.nonneg n y) (Real.abs_cos_le_one _)

/-- The Fourier transform. -/
noncomputable def TF (T : ℤ → (Fin k → ℤ) → ℝ) (p : ℝ) (q : Fin k → ℝ) : ℝ := ∑' x : ℤ × (Fin k → ℤ), T x.1 x.2 * Real.cos (p * x.1 + dt q x.2)

/-- **The Fourier transform is a cosine series.** -/
theorem Dir.eq_four (h : Dir T) (p : ℝ) (q : Fin k → ℝ) : TF T p q = four (wv T q) p := by
  have bd : ∀ g : ℤ × (Fin k → ℤ) → ℝ, (∀ x, |g x| ≤ 1) → Summable fun x => T x.1 x.2 * g x := fun g hg =>
    Summable.of_norm_bounded h.sum fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h.nonneg _ _)]
      exact mul_le_of_le_one_right (h.nonneg _ _) (hg x)
  have s1 := bd (fun x => Real.cos (p * x.1 + dt q x.2)) fun x => Real.abs_cos_le_one _
  have s2 := bd (fun x => Real.cos (p * x.1) * Real.cos (dt q x.2)) fun x => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _)
  have e1 : TF T p q = ∑' x : ℤ × (Fin k → ℤ), T x.1 x.2 * Real.cos (-(p * x.1) + dt q x.2) := by
    unfold TF
    rw [← ((Equiv.neg ℤ).prodCongr (Equiv.refl _)).tsum_eq]
    refine tsum_congr fun x => ?_
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.neg_apply, Equiv.refl_apply, h.even]
    push_cast; ring_nf
  have s3 := bd (fun x => Real.cos (-(p * x.1) + dt q x.2)) fun x => Real.abs_cos_le_one _
  have e2 : TF T p q = ∑' x : ℤ × (Fin k → ℤ), T x.1 x.2 * (Real.cos (p * x.1) * Real.cos (dt q x.2)) := by
    have : TF T p q + TF T p q = 2 * ∑' x : ℤ × (Fin k → ℤ), T x.1 x.2 * (Real.cos (p * x.1) * Real.cos (dt q x.2)) := by
      conv_lhs => rw [e1]; arg 2; rw [← e1]
      unfold TF
      rw [← s3.tsum_add s1, ← tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg]; ring
    linarith
  set f : ℤ → ℝ := fun n => Real.cos (p * n) * ∑' y, T n y * Real.cos (dt q y) with hf
  have e3 : TF T p q = ∑' n : ℤ, f n := by
    rw [e2, s2.tsum_prod]
    refine tsum_congr fun n => ?_
    simp only [hf, ← tsum_mul_left]
    exact tsum_congr fun y => by ring
  have ef : ∀ n, f (-n) = f n := fun n => by simp only [hf, h.even]; push_cast; rw [mul_neg, Real.cos_neg]
  have fn : ∀ n : ℕ, f n = Real.cos (n * p) * wv T q n := fun n => by simp only [hf, wv]; rw [mul_comm p]; rfl
  have sf : Summable fun n : ℕ => f n := by
    simp only [fn]
    refine Summable.of_norm_bounded (h.wv_sum q) fun n => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((h.hk q).nonneg n)]
    exact mul_le_of_le_one_left ((h.hk q).nonneg n) (Real.abs_cos_le_one _)
  have sf1 : Summable fun n : ℕ => f (n + 1 : ℕ) := (summable_nat_add_iff 1).2 sf
  have g : ∀ n : ℕ, f (-(n + 1 : ℤ)) = f (n + 1 : ℕ) := fun n => by rw [ef]; norm_cast
  rw [e3, tsum_of_nat_of_neg_add_one sf (by simp only [g]; exact sf1)]
  simp only [g]
  have z := sf.tsum_eq_zero_add
  have r := (four_summable (h.hk q) (h.wv_sum q) p).tsum_eq_zero_add
  unfold four
  rw [r, z]
  have c : ∀ n : ℕ, co p (n + 1) * wv T q (n + 1) = 2 * f (n + 1 : ℕ) := fun n => by rw [fn]; simp only [co, Nat.add_one_ne_zero, ite_false]; ring
  simp only [c, tsum_mul_left]
  have c0 : f (0 : ℕ) = co p 0 * wv T q 0 := by rw [fn]; simp [co]
  rw [c0]; ring

lemma Dir.nn (h : Dir T) (p : ℝ) (q : Fin k → ℝ) : 0 ≤ TF T p q := by rw [h.eq_four]; exact four_nonneg (h.hk q) (h.wv_sum q) p

theorem Dir.anti (h : Dir T) (q : Fin k → ℝ) {p p' : ℝ} (hc : Real.cos p' ≤ Real.cos p) : TF T p' q ≤ TF T p q := by
  rw [h.eq_four, h.eq_four]; exact four_anti (h.hk q) (h.wv_sum q) hc

theorem Dir.mono (h : Dir T) (q : Fin k → ℝ) {p p' : ℝ} (hc : Real.cos p' ≤ Real.cos p) : (1 - Real.cos p) * TF T p q ≤ (1 - Real.cos p') * TF T p' q := by
  rw [h.eq_four, h.eq_four]; exact four_mono (h.hk q) (h.wv_sum q) hc

end DSTriviality.Hankel
