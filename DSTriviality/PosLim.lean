module

public import DSTriviality.Cells

/-!
# From block averages to test functions

If the block averages of `S_n` at scale `L_n/m` converge to those of `1/(4π²|x - y|²)` for every `m`, then the covariances of the smeared fields at scale
`L_n` converge to `∬ f(x) g(y)/|x - y|² / ∬_{[-1,1]⁸} 1/|x - y|²` (`cov_free`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal CompactlySupported

namespace DSTriviality.Flat

open Current Hankel FlatTriviality

/-- `∑ f(x/L) g(y/L) S(x - y)`. -/
noncomputable def nu (S : Z4 → ℝ) (L : ℕ) (f g : Test) : ℝ := ∑' x : Z4, ∑' y : Z4, f (pt L x) * g (pt L y) * S (x - y)

/-- The mass of the cells. -/
lemma mass_le {m : ℕ} (hm : 1 ≤ m) (R : ℕ) :
    ∑ k ∈ zb (2 * m * R + 1), ∑ l ∈ zb (2 * m * R + 1), (((m : ℝ) ^ 6)⁻¹ * IK fun j => ((k - l) j : ℤ)) ≤ (kmu (bx (2 * R + 2))).toReal := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set A := 2 * m * R + 1 with hA
  have dj : Set.Pairwise (↑(zb A ×ˢ zb A)) (Function.onFun Disjoint fun q : Z4 × Z4 => cell m q.1 ×ˢ cell m q.2) := fun p _ q _ hpq => by
    refine Set.disjoint_prod.2 ?_
    by_cases h1 : p.1 = q.1
    · exact Or.inr (cell_disj hm fun h2 => hpq (Prod.ext h1 h2))
    · exact Or.inl (cell_disj hm h1)
  have sub : (⋃ q ∈ zb A ×ˢ zb A, cell m q.1 ×ˢ cell m q.2) ⊆ bx (2 * R + 2) := fun z hz => by
    obtain ⟨q, hq, a, b⟩ := Set.mem_iUnion₂.1 hz
    have k : ((A : ℝ) + 1) / m ≤ 2 * R + 2 := by
      rw [div_le_iff₀ m0, hA]; push_cast; nlinarith
    exact fun i => ⟨(cell_in hm (mem_product.1 hq).1 a i).trans k, (cell_in hm (mem_product.1 hq).2 b i).trans k⟩
  have fin : ∀ q : Z4 × Z4, kmu (cell m q.1 ×ˢ cell m q.2) ≠ ∞ := fun q => by rw [cell_mass hm]; exact ENNReal.ofReal_ne_top
  refine le_trans (le_of_eq ?_) (ENNReal.toReal_mono (kmu_bx _).ne (measure_mono sub))
  rw [measure_biUnion_finset dj fun q _ => (cell_meas m _).prod (cell_meas m _), ENNReal.toReal_sum fun q _ => fin q, ← sum_product' (f := fun k l : Z4 => ((m : ℝ) ^ 6)⁻¹ * IK fun j => ((k - l) j : ℤ))]
  refine sum_congr rfl fun q _ => ?_
  rw [cell_mass hm, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (IK_nonneg _))]

lemma block_of {L m R : ℕ} (hm : 1 ≤ m) (hL : 2 * m ≤ L) {f : Test} (hf : ∀ y, f y ≠ 0 → ∀ i, |y i| ≤ R) {x : Z4} (hx : f (pt L x) ≠ 0) :
    (fun i => x i / ((L / m : ℕ) : ℤ)) ∈ zb (2 * m * R + 1) := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have M1 : 1 ≤ L / m := by rw [Nat.one_le_div_iff hm]; omega
  have L2 : L ≤ 2 * m * (L / m) := by
    have := Nat.lt_div_mul_add (a := L) (b := m) hm
    nlinarith
  refine mem_zb.2 (nrm_le.2 fun i => ?_)
  have h := hf _ hx i
  unfold pt at h
  rw [abs_div, abs_of_pos L0, div_le_iff₀ L0] at h
  have h1 : |x i| ≤ (R * L : ℤ) := by exact_mod_cast h
  set M := L / m
  have M0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M1
  have h2 : |x i| ≤ (2 * m * R : ℕ) * (M : ℤ) := by
    refine h1.trans ?_
    have : (L : ℤ) ≤ 2 * m * M := by exact_mod_cast L2
    push_cast; nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℤ) R)]
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  have h5 : x i / (M : ℤ) ≤ (2 * m * R : ℕ) := Int.ediv_le_of_le_mul M0 h4
  have h6 : -((2 * m * R : ℕ) : ℤ) ≤ x i / (M : ℤ) := (Int.le_ediv_iff_mul_le M0).2 (by linarith)
  omega

/-- The covariance and its approximation by blocks. -/
lemma lat_sum {S : Z4 → ℝ} (S0 : ∀ x, 0 ≤ S x) {L m R : ℕ} (hm : 1 ≤ m) (hL : 2 * m ≤ L) {f g : Test} (hf : ∀ y, f y ≠ 0 → ∀ i, |y i| ≤ R) (hg : ∀ y, g y ≠ 0 → ∀ i, |y i| ≤ R)
    {ε : ℝ} (hε : ∀ k ∈ zb (2 * m * R + 1), ∀ l ∈ zb (2 * m * R + 1), ∀ r ∈ cube 4 (L / m), ∀ s ∈ cube 4 (L / m),
      |f (pt L (((L / m : ℕ) : ℤ) • k + r)) * g (pt L (((L / m : ℕ) : ℤ) • l + s)) - f (pt m k) * g (pt m l)| ≤ ε) :
    |nu S L f g - ∑ k ∈ zb (2 * m * R + 1), ∑ l ∈ zb (2 * m * R + 1), f (pt m k) * g (pt m l) * BB S (L / m) (k - l)|
      ≤ ε * ∑ k ∈ zb (2 * m * R + 1), ∑ l ∈ zb (2 * m * R + 1), BB S (L / m) (k - l) := by
  have M1 : 1 ≤ L / m := by rw [Nat.one_le_div_iff hm]; omega
  set A := 2 * m * R + 1 with hA
  set M := L / m with hM
  have e : nu S L f g = ∑ k ∈ zb A, ∑ l ∈ zb A, ∑ r ∈ cube 4 M, ∑ s ∈ cube 4 M, f (pt L ((M : ℤ) • k + r)) * g (pt L ((M : ℤ) • l + s)) * S (r - s + (M : ℤ) • (k - l)) := by
    unfold nu
    rw [block_sum _ M1 (A := A) fun x hx => block_of hm hL hf fun k => hx (by simp [k])]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [block_sum _ M1 (A := A) fun x hx => block_of hm hL hg fun k => hx (by simp [k])]
    refine sum_congr rfl fun l _ => sum_congr rfl fun s _ => ?_
    congr 2; rw [smul_sub]; abel
  have b : ∀ k l : Z4, BB S M (k - l) = ∑ r ∈ cube 4 M, ∑ s ∈ cube 4 M, S (r - s + (M : ℤ) • (k - l)) := fun _ _ => rfl
  rw [e, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
  rw [b, mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (S0 _)]
  exact mul_le_mul_of_nonneg_right (hε k hk l hl r hr s hs) (S0 _)

lemma test_box (f : Test) : ∃ R : ℕ, ∀ y, f y ≠ 0 → ∀ i, |y i| ≤ R := by
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isBounded.exists_norm_le
  obtain ⟨R', h'⟩ := exists_nat_ge R
  exact ⟨R', fun y hy i => (norm_le_pi_norm y i).trans ((hR y (subset_tsupport _ hy)).trans h')⟩

/-- `f(x) g(y)` is uniformly continuous. -/
lemma tens_uc (f g : Test) : UniformContinuous fun z : PP => f z.1 * g z.2 := by
  have k : HasCompactSupport fun z : PP => f z.1 * g z.2 := by
    refine HasCompactSupport.intro (f.hasCompactSupport.isCompact.prod g.hasCompactSupport.isCompact) fun z hz => ?_
    by_contra h
    exact hz ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩
  exact k.uniformContinuous_of_continuous (by have := f.continuous; have := g.continuous; fun_prop)

/-- **Block averages determine the covariances.** -/
theorem pos_lim {S : ℕ → Z4 → ℝ} (S0 : ∀ n x, 0 ≤ S n x) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {N : ℕ → ℝ} (N0 : ∀ n, 0 < N n)
    (hb : ∀ m : ℕ, 1 ≤ m → ∀ k : Z4, Tendsto (fun n => BB (S n) (L n / m) k / N n) atTop (𝓝 (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j))) (f g : Test) :
    Tendsto (fun n => nu (S n) (L n) f g / N n) atTop (𝓝 (∫ z, f z.1 * g z.2 ∂kmu)) := by
  obtain ⟨R1, h1⟩ := test_box f
  obtain ⟨R2, h2⟩ := test_box g
  set R := max R1 R2 with hR
  have hf : ∀ y, f y ≠ 0 → ∀ i, |y i| ≤ (R : ℕ) := fun y hy i => (h1 y hy i).trans (by exact_mod_cast le_max_left _ _)
  have hg : ∀ y, g y ≠ 0 → ∀ i, |y i| ≤ (R : ℕ) := fun y hy i => (h2 y hy i).trans (by exact_mod_cast le_max_right _ _)
  set W := (kmu (bx (2 * R + 2))).toReal with hW
  have W0 : 0 ≤ W := ENNReal.toReal_nonneg
  refine Metric.tendsto_atTop'.2 fun η η0 => ?_
  set ε := η / (2 * W + 3) with hε
  have ε0 : 0 < ε := by positivity
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuous_iff.1 (tens_uc f g) ε ε0
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have m0 : (0 : ℝ) < m := (by positivity : 0 < 2 / δ).trans hm
  have m1 : 1 ≤ m := by exact_mod_cast m0
  have md : 1 / (m : ℝ) < δ / 2 := by rw [div_lt_iff₀ δ0] at hm; rw [div_lt_iff₀ m0]; linarith
  set A := 2 * m * R + 1 with hA
  have c1 := cell_sum (h := fun z => f z.1 * g z.2) (tens_uc f g).continuous (R := R) (fun z hz i => ⟨hf _ (left_ne_zero_of_mul hz) i, hg _ (right_ne_zero_of_mul hz) i⟩) m1 (ε := ε) fun k l z hz => by
    have near : ∀ (k : Z4) (x : Fin 4 → ℝ), x ∈ cell m k → dist x (pt m k) < δ := fun k x hx => (dist_pi_lt_iff δ0).2 fun i => by
      have h := hx i (Set.mem_univ i)
      have a : (k i + 1 : ℝ) / m = k i / m + 1 / m := by ring
      simp only [a, Set.mem_Ioc] at h
      rw [Real.dist_eq, abs_lt]; unfold pt; constructor <;> linarith [h.1, h.2]
    exact (hδ (a := z) (b := (pt m k, pt m l)) (max_lt (near k _ hz.1) (near l _ hz.2))).le
  have c2 := mass_le m1 R
  have T1 : Tendsto (fun n => ∑ k ∈ zb A, ∑ l ∈ zb A, f (pt m k) * g (pt m l) * (BB (S n) (L n / m) (k - l) / N n)) atTop
      (𝓝 (∑ k ∈ zb A, ∑ l ∈ zb A, f (pt m k) * g (pt m l) * (((m : ℝ) ^ 6)⁻¹ * IK fun j => ((k - l) j : ℤ)))) :=
    tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => (hb m m1 (k - l)).const_mul _
  have T2 : Tendsto (fun n => ∑ k ∈ zb A, ∑ l ∈ zb A, BB (S n) (L n / m) (k - l) / N n) atTop (𝓝 (∑ k ∈ zb A, ∑ l ∈ zb A, ((m : ℝ) ^ 6)⁻¹ * IK fun j => ((k - l) j : ℤ))) :=
    tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => hb m m1 (k - l)
  have E1 := Metric.tendsto_nhds.1 T1 ε ε0
  have E2 := T2.eventually_lt_const (c2.trans_lt (lt_add_one W))
  have E3 : ∀ᶠ n in atTop, (A : ℝ) / L n < δ / 2 := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hL
    exact (this.const_div_atTop (A : ℝ)).eventually_lt_const (by positivity)
  have ev : ∀ᶠ n in atTop, dist (nu (S n) (L n) f g / N n) (∫ z, f z.1 * g z.2 ∂kmu) < η := by
    filter_upwards [E1, E2, E3, hL.eventually_ge_atTop (2 * m)] with n e1 e2 e3 e4
    have L0 : (0 : ℝ) < L n := by exact_mod_cast (by omega : 0 < L n)
    have c3 := lat_sum (S0 n) m1 e4 hf hg (ε := ε) fun k hk l hl r hr s hs => by
      have near : ∀ k ∈ zb A, ∀ r ∈ cube 4 (L n / m), dist (pt (L n) (((L n / m : ℕ) : ℤ) • k + r)) (pt m k) < δ := fun k hk r hr => (dist_pi_lt_iff δ0).2 fun i => by
        have h := mem_Ico.1 (Fintype.mem_piFinset.1 hr i)
        have a := (le_nrm k i).trans (mem_zb.1 hk)
        have ka : |(k i : ℝ)| ≤ A := by rw [← Int.cast_abs]; exact_mod_cast (by rw [Int.abs_eq_natAbs]; exact_mod_cast a : |k i| ≤ (A : ℤ))
        set M := L n / m
        have r0 : (0 : ℝ) ≤ r i := by exact_mod_cast h.1
        have r1 : (r i : ℝ) ≤ M := by exact_mod_cast h.2.le
        have M1 : (M : ℝ) * m ≤ L n := by exact_mod_cast Nat.div_mul_le_self (L n) m
        have M2 : (L n : ℝ) ≤ M * m + m := by exact_mod_cast (Nat.lt_div_mul_add (a := L n) (b := m) m1).le
        rw [Real.dist_eq]
        have e : pt (L n) ((M : ℤ) • k + r) i - pt m k i = k i * ((M * m - L n) / (L n * m)) + r i / L n := by
          change (((M : ℤ) * k i + r i : ℤ) : ℝ) / L n - k i / m = _
          push_cast; field_simp; ring
        have b1 : |((M : ℝ) * m - L n) / (L n * m)| ≤ 1 / L n := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < L n * m), div_le_div_iff₀ (by positivity) L0]
          have : |(M : ℝ) * m - L n| ≤ m := abs_le.2 ⟨by linarith, by linarith⟩
          nlinarith
        have b2 : |(r i : ℝ) / L n| ≤ 1 / m := by
          rw [abs_of_nonneg (by positivity), div_le_div_iff₀ L0 m0]; nlinarith
        rw [e]
        calc _ ≤ |(k i : ℝ)| * |((M : ℝ) * m - L n) / (L n * m)| + |(r i : ℝ) / L n| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
          _ ≤ A * (1 / L n) + 1 / m := add_le_add (mul_le_mul ka b1 (abs_nonneg _) (Nat.cast_nonneg _)) b2
          _ < δ := by rw [mul_one_div]; linarith
      exact (hδ (a := (_, _)) (b := (pt m k, pt m l)) (max_lt (near k hk r hr) (near l hl s hs))).le
    have N1 := N0 n
    have c4 : |nu (S n) (L n) f g / N n - ∑ k ∈ zb A, ∑ l ∈ zb A, f (pt m k) * g (pt m l) * (BB (S n) (L n / m) (k - l) / N n)| ≤ ε * ∑ k ∈ zb A, ∑ l ∈ zb A, BB (S n) (L n / m) (k - l) / N n := by
      have := div_le_div_of_nonneg_right c3 N1.le
      rw [← abs_of_pos N1, ← abs_div, abs_of_pos N1, sub_div, sum_div, mul_div_assoc, sum_div] at this
      simpa only [sum_div, mul_div_assoc] using this
    rw [Real.dist_eq] at e1 ⊢
    have c5 : ε * ∑ k ∈ zb A, ∑ l ∈ zb A, BB (S n) (L n / m) (k - l) / N n ≤ ε * (W + 1) := mul_le_mul_of_nonneg_left e2.le ε0.le
    have tot : ε * (2 * W + 3) = η := by rw [hε]; field_simp
    rw [abs_lt]
    have a1 := abs_le.1 c1
    have a2 := abs_lt.1 e1
    have a3 := abs_le.1 (c4.trans c5)
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  obtain ⟨n0, h0⟩ := eventually_atTop.1 ev
  exact ⟨n0, fun n hn => h0 n hn.le⟩

end DSTriviality.Flat
