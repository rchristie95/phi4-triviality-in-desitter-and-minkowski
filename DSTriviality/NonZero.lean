module

public import DSTriviality.NearThm

/-!
# The scaling limits are not zero

`gaussianReal 0 v` allows `v = 0`.  Here: if `g = ∑ c_i f_i` is nonnegative, and at least `1` on `[-1,1]⁴`, then `v ≥ 1`.
By Griffiths' first inequality `⟨(∑_x g(x/L) σ_x)²⟩ ≥ ⟨(∑_{x ∈ Λ_L} σ_x)²⟩`, so the variance of `T_g` is at least `1` for each `L`, and this passes to the limit.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current Phi4 GS
open Spin (ising)

/-- For `L ≥ 1` the points `x/L` in the support of a function with compact support are in a box. -/
lemma supp_box {g : (Fin 4 → ℝ) → ℝ} (hs : HasCompactSupport g) {L : ℕ} (hL : 1 ≤ L) : ∃ N, L ≤ N ∧ ∀ x ∉ zb N, g (pt L x) = 0 := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨max L ⌈R * L⌉₊, le_max_left _ _, fun x hx => ?_⟩
  by_contra h
  have m := hR (subset_tsupport g h)
  rw [mem_closedBall_zero_iff] at m
  refine hx (mem_zb.2 (nrm_le.2 fun i => ?_))
  have k := (norm_le_pi_norm (pt L x) i).trans m
  unfold pt at k
  rw [Real.norm_eq_abs, abs_div, abs_of_pos L0, div_le_iff₀ L0] at k
  have e : |(x i : ℝ)| = ((x i).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e] at k
  exact le_max_of_le_right (by exact_mod_cast k.trans (Nat.le_ceil _))

lemma pt_box {L : ℕ} (hL : 1 ≤ L) {x : Z4} (hx : x ∈ zb L) (i : Fin 4) : |pt L x i| ≤ 1 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  unfold pt
  rw [abs_div, abs_of_pos L0, div_le_one L0]
  have e : |(x i : ℝ)| = ((x i).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e]; exact_mod_cast nrm_le.1 (mem_zb.1 hx) i

/-- The comparison of the two double sums. -/
lemma sum_low {G : Z4 → Z4 → ℝ} (G0 : ∀ x y, 0 ≤ G x y) {A B : Finset Z4} (h : A ⊆ B) {w : Z4 → ℝ} (w0 : ∀ x, 0 ≤ w x) (w1 : ∀ x ∈ A, 1 ≤ w x) :
    ∑ x ∈ A, ∑ y ∈ A, 1 * 1 * G x y ≤ ∑ x ∈ B, ∑ y ∈ B, w x * w y * G x y := by
  have p := fun x y => mul_nonneg (mul_nonneg (w0 x) (w0 y)) (G0 x y)
  refine le_trans (sum_le_sum fun x hx => sum_le_sum fun y hy => ?_)
    ((sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg h fun y _ _ => p x y).trans (sum_le_sum_of_subset_of_nonneg h fun x _ _ => sum_nonneg fun y _ => p x y))
  exact mul_le_mul_of_nonneg_right (mul_le_mul (w1 x hx) (w1 y hy) zero_le_one (w0 x)) (G0 x y)

variable {k : ℕ} {f : Fin k → (Fin 4 → ℝ) → ℝ} {c : Fin k → ℝ}

/-- One box for all test functions. -/
lemma supp_all (hs : ∀ i, HasCompactSupport (f i)) {L : ℕ} (hL : 1 ≤ L) : ∃ N, L ≤ N ∧ ∀ i, ∀ x ∉ zb N, f i (pt L x) = 0 := by
  choose N h1 h2 using fun i => supp_box (hs i) hL
  refine ⟨L + ∑ i, N i, Nat.le_add_right _ _, fun i x hx => h2 i x fun h => hx (zb_mono ?_ h)⟩
  exact (single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ _)

/-- `∑ c_i T_{f_i} = T_g`, as a finite sum. -/
lemma comb_eq {L N : ℕ} (hN : ∀ i, ∀ x ∉ zb N, f i (pt L x) = 0) (r : ℝ) (φ : Z4 → ℝ) :
    ∑ i, c i * (r * ∑' x : Z4, f i (pt L x) * φ x) = r * ∑ x ∈ zb N, (∑ i, c i * f i (pt L x)) * φ x := by
  have e : ∀ i, ∑' x : Z4, f i (pt L x) * φ x = ∑ x ∈ zb N, f i (pt L x) * φ x := fun i => tsum_eq_sum fun x hx => by rw [hN i x hx, zero_mul]
  simp only [e, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring

/-- **The variance of `T_g` is at least `1`**, for Ising spins. -/
theorem isT_var {J : ℝ≥0} {μ : ProbabilityMeasure Conf} (hμ : IsState J 0 1 μ) {L : ℕ} (hL : 1 ≤ L) (S0 : 0 < isSig μ L) (hs : ∀ i, HasCompactSupport (f i))
    (h0 : ∀ y, 0 ≤ ∑ i, c i * f i y) (h1 : ∀ y, (∀ i, |y i| ≤ 1) → 1 ≤ ∑ i, c i * f i y) : 1 ≤ ∫ σ, (∑ i, c i * isT μ L (f i) σ) ^ 2 ∂(μ : Measure Conf) := by
  obtain ⟨N, LN, hN⟩ := supp_all hs hL
  unfold isT
  simp only [fun σ : Conf => comb_eq (c := c) hN (1 / √(isSig μ L)) fun x => (σ x : ℝ), mul_pow]
  rw [integral_const_mul, div_pow, one_pow, Real.sq_sqrt S0.le, one_div, inv_mul_eq_div, one_le_div S0]
  have l := two_fin le_rfl hμ (zb L) (fun _ => 1) (fun _ => 1)
  have u := two_fin le_rfl hμ (zb N) (fun x => ∑ i, c i * f i (pt L x)) (fun x => ∑ i, c i * f i (pt L x))
  simp only [one_mul] at l
  simp only [← sq] at l u
  unfold isSig
  rw [l, u]
  simpa only [one_mul] using sum_low (G := fun x y => (isG J 0 1 x y).toReal) (fun _ _ => ENNReal.toReal_nonneg) (zb_mono LN) (fun x => h0 _) fun x hx => h1 _ (pt_box hL hx)

/-- **The variance of `T_g` is at least `1`**, for `φ⁴`. -/
theorem phT_var {l mu : ℝ} {J : ℝ≥0} {μ : ProbabilityMeasure Phi4.Cfg} (hμ : Phi4.IsState l mu J 0 1 μ) {L : ℕ} (hL : 1 ≤ L) (S0 : 0 < phSig μ L) (hs : ∀ i, HasCompactSupport (f i))
    (h0 : ∀ y, 0 ≤ ∑ i, c i * f i y) (h1 : ∀ y, (∀ i, |y i| ≤ 1) → 1 ≤ ∑ i, c i * f i y) : 1 ≤ ∫ σ, (∑ i, c i * phT μ L (f i) σ) ^ 2 ∂(μ : Measure Phi4.Cfg) := by
  obtain ⟨N, LN, hN⟩ := supp_all hs hL
  unfold phT
  simp only [fun σ : Phi4.Cfg => comb_eq (c := c) hN (1 / √(phSig μ L)) σ, mul_pow]
  rw [integral_const_mul, div_pow, one_pow, Real.sq_sqrt S0.le, one_div, inv_mul_eq_div, one_le_div S0]
  have q := Phi4.two_fin le_rfl hμ (zb L) (fun _ => 1) (fun _ => 1)
  have u := Phi4.two_fin le_rfl hμ (zb N) (fun x => ∑ i, c i * f i (pt L x)) (fun x => ∑ i, c i * f i (pt L x))
  simp only [one_mul] at q
  simp only [← sq] at q u
  unfold phSig
  rw [q, u]
  simpa only [one_mul] using sum_low (G := fun x y => (phG l mu J 0 1 x y).toReal) (fun _ _ => ENNReal.toReal_nonneg) (zb_mono LN) (fun x => h0 _) fun x hx => h1 _ (pt_box hL hx)

variable {L : ℕ → ℕ} {J : ℕ → ℝ≥0}

/-- **The scaling limits of Ising models with `0 < J_n ≤ J_c` are Gaussian and not zero**: in the direction of `g = ∑ c_i f_i ≥ 0` with `g ≥ 1` on `[-1,1]⁴` the variance is at least `1`. -/
theorem ising_near_nonzero (hL : Tendsto L atTop atTop) (J0 : ∀ n, 0 < J n) (hJ : ∀ n, J n ≤ Jc (ising 1)) {μ : ℕ → ProbabilityMeasure Conf}
    (hμ : ∀ n, IsState (J n) 0 1 (μ n)) (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun m => ∫ σ, F (fun i => isT (μ (ns m)) (L (ns m)) (f i) σ) ∂(μ (ns m) : Measure Conf)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (h0 : ∀ y, 0 ≤ ∑ i, c i * f i y) (h1 : ∀ y, (∀ i, |y i| ≤ 1) → 1 ≤ ∑ i, c i * f i y) :
    ∃ v : ℝ≥0, 1 ≤ v ∧ (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  have cp := cSl_pos
  have low := fun n (hn : 8 ≤ L n) => ising_low (J0 n) (hJ n) (hμ n) hn
  obtain ⟨v, b, e⟩ := gauss_of' hL (ising_near_triv hL J0 hJ) J0 (by positivity) low hμ hc hs hn lim c
  refine ⟨v, NNReal.coe_le_coe.1 (b 1 ?_), e⟩
  filter_upwards [(hL.comp hn).eventually_ge_atTop 8] with m hm
  have l : (8 : ℝ) ≤ L (ns m) := by exact_mod_cast hm
  have S := S_pos (J := J (ns m)) (t := 0) (by positivity : 0 < 1 / (L (ns m) : ℝ)) (div_le_one_of_le₀ (by linarith) (by positivity)) le_rfl (J0 _)
  exact isT_var (hμ _) (le_trans (by norm_num) hm) (pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (low _ hm)) (sq_nonneg _)) hs h0 h1

/-- **The scaling limits of `φ⁴` models with `0 < J_n ≤ J_c` are Gaussian and not zero**; the parameters `l_n > 0`, `μ_n` may change with `n`. -/
theorem phi_near_nonzero_seq {l mu : ℕ → ℝ} (hl : ∀ n, 0 < l n) (hL : Tendsto L atTop atTop) (J0 : ∀ n, 0 < J n) (hJ : ∀ n, J n ≤ Jc (nphi (l n) (mu n))) {μ : ℕ → ProbabilityMeasure Phi4.Cfg}
    (hμ : ∀ n, Phi4.IsState (l n) (mu n) (J n) 0 1 (μ n)) (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun m => ∫ σ, F (fun i => phT (μ (ns m)) (L (ns m)) (f i) σ) ∂(μ (ns m) : Measure Phi4.Cfg)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (h0 : ∀ y, 0 ≤ ∑ i, c i * f i y) (h1 : ∀ y, (∀ i, |y i| ≤ 1) → 1 ≤ ∑ i, c i * f i y) :
    ∃ v : ℝ≥0, 1 ≤ v ∧ (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  have cp := cSl_pos
  have low := fun n (hn : 8 ≤ L n) => phi_low (hl n) (J0 n) (hJ n) (hμ n) hn
  obtain ⟨v, b, e⟩ := phi_gauss_of' hL hl (phi_near_triv_seq hl hL J0 hJ) J0 (by positivity) low hμ hc hs hn lim c
  refine ⟨v, NNReal.coe_le_coe.1 (b 1 ?_), e⟩
  filter_upwards [(hL.comp hn).eventually_ge_atTop 8] with m hm
  have l8 : (8 : ℝ) ≤ L (ns m) := by exact_mod_cast hm
  have S := Phi4.S_pos (mu := mu (ns m)) (J := J (ns m)) (t := 0) (hl (ns m)) (by positivity : 0 < 1 / (L (ns m) : ℝ)) (div_le_one_of_le₀ (by linarith) (by positivity)) le_rfl (J0 _)
  exact phT_var (hμ _) (le_trans (by norm_num) hm) (pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (low _ hm)) (sq_nonneg _)) hs h0 h1

/-- The case of fixed parameters. -/
theorem phi_near_nonzero {l : ℝ} (hl : 0 < l) (mu : ℝ) (hL : Tendsto L atTop atTop) (J0 : ∀ n, 0 < J n) (hJ : ∀ n, J n ≤ Jc (nphi l mu)) {μ : ℕ → ProbabilityMeasure Phi4.Cfg}
    (hμ : ∀ n, Phi4.IsState l mu (J n) 0 1 (μ n)) (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) {ρ : ProbabilityMeasure (Fin k → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      Tendsto (fun m => ∫ σ, F (fun i => phT (μ (ns m)) (L (ns m)) (f i) σ) ∂(μ (ns m) : Measure Phi4.Cfg)) atTop (𝓝 (∫ x, F x ∂(ρ : Measure (Fin k → ℝ)))))
    (h0 : ∀ y, 0 ≤ ∑ i, c i * f i y) (h1 : ∀ y, (∀ i, |y i| ≤ 1) → 1 ≤ ∑ i, c i * f i y) :
    ∃ v : ℝ≥0, 1 ≤ v ∧ (ρ : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v :=
  phi_near_nonzero_seq (l := fun _ => l) (mu := fun _ => mu) (fun _ => hl) hL J0 hJ hμ hc hs hn lim h0 h1

end DSTriviality.Flat
