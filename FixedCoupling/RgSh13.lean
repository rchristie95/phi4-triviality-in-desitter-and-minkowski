import FixedCoupling.RgSh12
import FixedCoupling.RgNw9
import FixedCoupling.RgLat12
import DSTriviality.GaussLimit

/-!
# Package S1, part 3: sequences of laws with Newman's inequality

`sh1_newm` : `∫ y^(2m) ≤ (6 s)^m m!` from Newman's inequality `lat_subG`.
`sh1_quart` : if the moment equations hold in the limit and `⟨y²⟩ → c > 0`, all moments converge along a subsequence to those of `quartP κ`.
`sh1_gauss` : if `⟨y²⟩ → 0`, the moments of `y/√⟨y²⟩` converge to those of the normal law.
-/
open MeasureTheory Filter Topology ProbabilityTheory FlatTriviality
namespace Rg

lemma sh1_fac (m : ℕ) : ((2 * m).factorial : ℝ) ≤ (2 * m) ^ m * m.factorial := by
  have h := Nat.ascFactorial_le_pow_add m m
  have h' := Nat.factorial_mul_ascFactorial m m
  have : (2 * m).factorial ≤ (2 * m) ^ m * m.factorial := by
    rw [two_mul, ← h', mul_comm]; exact Nat.mul_le_mul_right _ h
  exact_mod_cast this

/-- Gaussian growth of the moments from Newman's inequality. -/
theorem sh1_newm {P : Measure ℝ} [IsProbabilityMeasure P] {s : ℝ} (h : lat_subG P s) (s0 : 0 < s) (m : ℕ) : ∫ y, y ^ (2 * m) ∂P ≤ (6 * s) ^ m * m.factorial := by
  rcases Nat.eq_zero_or_pos m with rfl | m0
  · simp
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  set l := √(2 * m / s) with hl
  have l2 : l ^ 2 = 2 * m / s := Real.sq_sqrt (by positivity)
  have im : Integrable (fun y : ℝ => y ^ (2 * m)) P := by
    refine (lat_mom h (2 * m)).1.congr (ae_of_all _ fun y => ?_)
    dsimp only; rw [pow_mul, sq_abs, ← pow_mul]
  have b : ∀ y : ℝ, (l ^ 2) ^ m / (2 * m).factorial * y ^ (2 * m) ≤ Real.exp (l * y) + Real.exp (-l * y) := fun y => by
    have p := Real.pow_div_factorial_le_exp |l * y| (abs_nonneg _) (2 * m)
    have e : |l * y| ^ (2 * m) = (l ^ 2) ^ m * y ^ (2 * m) := by rw [pow_mul, sq_abs, mul_pow, mul_pow, ← pow_mul y]
    rw [e] at p
    have q : Real.exp |l * y| ≤ Real.exp (l * y) + Real.exp (-l * y) := by
      rw [neg_mul]; exact Real.exp_abs_le _
    calc _ = (l ^ 2) ^ m * y ^ (2 * m) / (2 * m).factorial := by ring
      _ ≤ _ := p.trans q
  have i := integral_mono (im.const_mul _) ((h l).1.add (h (-l)).1) b
  rw [integral_const_mul] at i
  have i2 : ∫ y, (Real.exp (l * y) + Real.exp (-l * y)) ∂P ≤ 2 * Real.exp m := by
    rw [integral_add (h l).1 (h (-l)).1]
    have a := (h l).2; have b := (h (-l)).2
    have e : l ^ 2 * s / 2 = m := by rw [l2]; field_simp
    rw [neg_sq, e] at b; rw [e] at a; linarith
  have j := i.trans i2
  rw [l2, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at j
  have e3 : Real.exp m ≤ 3 ^ m := by
    have := pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)) m
    rwa [← Real.exp_natCast_mul, mul_one] at this
  have f := sh1_fac m
  have two : (2 : ℝ) ≤ 2 ^ m := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) m0
  have M0 : 0 < (2 * m / s : ℝ) ^ m := by positivity
  refine le_of_mul_le_mul_left (j.trans ?_) M0
  calc _ ≤ (2 : ℝ) ^ m * 3 ^ m * ((2 * m) ^ m * m.factorial) := by gcongr
    _ = (2 * m / s) ^ m * ((6 * s) ^ m * m.factorial) := by rw [show (6 * s : ℝ) = 2 * 3 * s by ring, div_pow, mul_pow (2 * 3 : ℝ) s, mul_pow (2 : ℝ) 3]; field_simp

section
variable {P : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (P n)] {s : ℕ → ℝ}

/-- Prokhorov: a limit law along a subsequence, with convergence of all moments. -/
theorem sh1_prok {S : ℝ} (h : ∀ n, lat_subG (P n) (s n)) (hs : ∀ n, s n ≤ S) :
    ∃ (Q : Measure ℝ) (j : ℕ → ℕ), IsProbabilityMeasure Q ∧ StrictMono j ∧ ∀ m : ℕ, Integrable (fun y : ℝ => y ^ m) Q ∧ Tendsto (fun n => ∫ y, y ^ m ∂P (j n)) atTop (𝓝 (∫ y, y ^ m ∂Q)) := by
  let ν : ℕ → ProbabilityMeasure ℝ := fun n => ⟨P n, inferInstance⟩
  have im : ∀ n (m : ℕ), Integrable (fun y : ℝ => y ^ m) (P n) := fun n m =>
    (lat_mom (h n) m).1.mono' (by fun_prop) (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_pow])
  have ev : ∀ k : ℕ, ∃ K : ℝ, ∀ n, ∫ y, y ^ (2 * k) ∂P n ≤ K := fun k => ⟨(2 * k).factorial * (2 * Real.exp (S / 2)), fun n => by
    have a := (lat_mom (h n) (2 * k)).2
    simp only [pow_mul, sq_abs] at a ⊢
    refine a.trans ?_
    have := hs n
    gcongr⟩
  have T : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ Set.range ν} := by
    obtain ⟨K, hK⟩ := ev 1
    refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
    have up : Tendsto (fun r : ℝ => ENNReal.ofReal (K / r ^ 2)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := K)).div_atTop (tendsto_pow_atTop (α := ℝ) two_ne_zero))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with r r0
    refine iSup₂_le fun μ' hμ' => ?_
    obtain ⟨_, ⟨n, rfl⟩, rfl⟩ := hμ'
    have M := mul_meas_ge_le_integral_of_nonneg (μ := P n) (f := fun y : ℝ => y ^ (2 * 1)) (ae_of_all _ fun x => by simp only [mul_one]; exact sq_nonneg x) (im n _) (r ^ 2)
    have sub : {x : ℝ | r < ‖x‖} ⊆ {x | r ^ 2 ≤ x ^ (2 * 1)} := fun x hx => by
      have hx : r < |x| := hx
      change r ^ 2 ≤ x ^ (2 * 1)
      rw [mul_one, ← sq_abs x]; exact pow_le_pow_left₀ r0.le hx.le 2
    refine (measure_mono sub).trans ?_
    change P n _ ≤ _
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact M.trans (hK n)
  obtain ⟨ρ, -, j, hj, L⟩ := (isCompact_closure_of_isTightMeasureSet T).tendsto_subseq (x := ν) fun k => subset_closure ⟨_, rfl⟩
  have key : ∀ (f : ℝ → ℝ) (k : ℕ), Continuous f → (∀ x, 0 ≤ f x) → (∀ x, f x ^ 2 ≤ 3 * (1 + x ^ (2 * k) + x ^ (2 * (2 * k)))) →
      Integrable f (ρ : Measure ℝ) ∧ Tendsto (fun n => ∫ x, f x ∂P (j n)) atTop (𝓝 (∫ x, f x ∂(ρ : Measure ℝ))) := fun f k fc f0 f2 => by
    obtain ⟨K1, h1⟩ := ev k
    obtain ⟨K2, h2⟩ := ev (2 * k)
    have ib : ∀ n, Integrable (fun x : ℝ => 3 * (1 + x ^ (2 * k) + x ^ (2 * (2 * k)))) (P n) := fun n => (((integrable_const _).add (im n _)).add (im n _)).const_mul _
    have i2 : ∀ n, Integrable (fun x => f x ^ 2) (P n) := fun n => (ib n).mono' (fc.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact f2 x)
    refine DSTriviality.GaussLimit.tendsto_int (ν := ν ∘ j) L fc f0 (K := 3 * (1 + K1 + K2)) (fun n => i2 _) fun n => ?_
    refine (integral_mono (i2 _) (ib _) f2).trans ?_
    have i3 : Integrable (fun x : ℝ => 1 + x ^ (2 * k)) (P (j n)) := (integrable_const _).add (im _ _)
    rw [integral_const_mul, integral_add i3 (im _ _), integral_add (integrable_const _) (im _ _), integral_const, probReal_univ, one_smul]
    linarith [h1 (j n), h2 (j n)]
  refine ⟨ρ, j, inferInstance, hj, fun m => ?_⟩
  have e0 : ∀ (x : ℝ) (k : ℕ), 0 ≤ x ^ (2 * k) := fun x k => by rw [pow_mul]; positivity
  have a := key (fun x => 1 + x ^ (2 * m)) m (by fun_prop) (fun x => by have := e0 x m; linarith) fun x => by
    have e : x ^ (2 * (2 * m)) = (x ^ (2 * m)) ^ 2 := by rw [← pow_mul]; congr 1; ring
    rw [e]; nlinarith [e0 x m, sq_nonneg (x ^ (2 * m)), sq_nonneg (x ^ (2 * m) - 1)]
  have b := key (fun x => 1 + x ^ (2 * m) + x ^ m) m (by fun_prop) (fun x => by rw [mul_comm 2 m, pow_mul]; nlinarith [sq_nonneg (x ^ m + 1), sq_nonneg (x ^ m)]) fun x => by
    have e : x ^ (2 * (2 * m)) = (x ^ m) ^ 4 := by rw [← pow_mul]; congr 1; ring
    have e' : x ^ (2 * m) = (x ^ m) ^ 2 := by rw [← pow_mul]; congr 1; ring
    rw [e, e']; nlinarith [sq_nonneg ((x ^ m) ^ 2 - 1), sq_nonneg ((x ^ m) ^ 2 - x ^ m), sq_nonneg (x ^ m - 1)]
  have ex : ∀ x : ℝ, (1 + x ^ (2 * m) + x ^ m) - (1 + x ^ (2 * m)) = x ^ m := fun x => by ring
  have i := b.1.sub a.1
  have l := b.2.sub a.2
  rw [← integral_sub b.1 a.1] at l
  simp only [ex] at l
  refine ⟨i.congr (ae_of_all _ fun x => ex x), l.congr fun n => ?_⟩
  have i1 : Integrable (fun x : ℝ => 1 + x ^ (2 * m)) (P (j n)) := (integrable_const _).add (im _ _)
  have i2 : Integrable (fun x : ℝ => 1 + x ^ (2 * m) + x ^ m) (P (j n)) := i1.add (im _ _)
  rw [← integral_sub i2 i1]
  simp only [ex]

/-- The light window: the limit law is `quartP κ`, `κ` a limit of the `κ_n`. `s_n = ⟨y²⟩`. -/
theorem sh1_quart {c : ℝ} (c0 : 0 < c) (h : ∀ n, lat_subG (P n) (s n)) (hs : ∀ n, s n = ∫ y, y ^ 2 ∂P n) (sc : Tendsto s atTop (𝓝 c)) (od : ∀ n (m : ℕ), ∫ y, y ^ (2 * m + 1) ∂P n = 0) {κ : ℕ → ℝ}
    (eq : ∀ m : ℕ, Tendsto (fun n => ∫ y, y ^ (2 * m + 4) ∂P n + κ n * ∫ y, y ^ (2 * m + 2) ∂P n - (2 * m + 1) / bx_vv * ∫ y, y ^ (2 * m) ∂P n) atTop (𝓝 0)) :
    ∃ (κ' : ℝ) (j : ℕ → ℕ), StrictMono j ∧ c = ∫ y, y ^ 2 ∂quartP κ' ∧ ∀ m : ℕ, Tendsto (fun n => ∫ y, y ^ m ∂P (j n)) atTop (𝓝 (∫ y, y ^ m ∂quartP κ')) := by
  obtain ⟨S, hS⟩ := sc.bddAbove_range
  have hS' : ∀ n, s n ≤ S := fun n => hS ⟨n, rfl⟩
  obtain ⟨Q, j, PQ, hj, mj⟩ := sh1_prok h hS'
  have sj := sc.comp hj.tendsto_atTop
  have cQ : ∫ y, y ^ 2 ∂Q = c := tendsto_nhds_unique (mj 2).2 (sj.congr fun n => hs (j n))
  -- `κ_n` converges
  have e0 := (eq 0).comp hj.tendsto_atTop
  simp only [mul_zero, zero_add, Nat.cast_zero, pow_zero, integral_const, probReal_univ, one_smul, mul_one, Function.comp_def] at e0
  have k1 : Tendsto (fun n => κ (j n) * ∫ y, y ^ 2 ∂P (j n)) atTop (𝓝 (1 / bx_vv - ∫ y, y ^ 4 ∂Q)) := by
    have := (e0.sub (mj 4).2).add_const (1 / bx_vv)
    refine (this.congr fun n => ?_).trans (le_of_eq (by congr 1; ring))
    ring
  have m2 : Tendsto (fun n => ∫ y, y ^ 2 ∂P (j n)) atTop (𝓝 c) := cQ ▸ (mj 2).2
  set κ' := (1 / bx_vv - ∫ y, y ^ 4 ∂Q) / c with hκ'
  have kl : Tendsto (fun n => κ (j n)) atTop (𝓝 κ') := by
    refine (k1.div m2 c0.ne').congr' ?_
    filter_upwards [m2.eventually_ne c0.ne'] with n hn
    exact mul_div_cancel_right₀ _ hn
  have QE : Q = quartP κ' := by
    refine sh1_stein_quartic Q κ' (6 * (S + 1)) (fun m => ⟨(mj m).1, le_of_tendsto' (mj (2 * m)).2 fun n => ?_⟩) (fun m => ?_) fun m => ?_
    · have h' : lat_subG (P (j n)) (max (s (j n)) 1) := fun t => ⟨(h _ t).1, (h _ t).2.trans (Real.exp_le_exp.2 (by have := le_max_left (s (j n)) 1; gcongr))⟩
      have p : (0:ℝ) < max (s (j n)) 1 := lt_max_of_lt_right one_pos
      refine (sh1_newm h' p m).trans ?_
      have s0 : 0 ≤ s (j n) := by rw [hs]; exact integral_nonneg fun y => sq_nonneg y
      have : max (s (j n)) 1 ≤ S + 1 := max_le (by linarith [hS' (j n)]) (by linarith [hS' (j n)])
      gcongr
    · exact tendsto_nhds_unique (mj (2 * m + 1)).2 (tendsto_const_nhds.congr fun n => (od (j n) m).symm)
    · have a := (((mj (2 * m + 4)).2.add (kl.mul (mj (2 * m + 2)).2)).sub ((mj (2 * m)).2.const_mul ((2 * m + 1) / bx_vv)))
      have := tendsto_nhds_unique a ((eq m).comp hj.tendsto_atTop)
      linarith
  refine ⟨κ', j, hj, by rw [← QE, cQ], fun m => ?_⟩
  rw [← QE]; exact (mj m).2

/-- The intermediate regime, `stein_gauss` of `short_draft.lean`, with hypotheses that hold for large `n` only. -/
theorem sh1_gauss {M : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (M0 : ∀ n, M 0 n = 1) (s0 : ∀ᶠ n in atTop, 0 < M 1 n) (s1 : Tendsto (M 1) atTop (𝓝 0))
    (C : ℕ → ℝ) (b : ∀ m, ∀ᶠ n in atTop, 0 ≤ M m n ∧ M m n ≤ C m * M 1 n ^ m)
    (h : ∀ m, ∀ᶠ n in atTop, |M (m + 2) n + κ n * M (m + 1) n - (2 * m + 1) / bx_vv * M m n| ≤ C m * ε n * M 1 n ^ m) :
    ∀ m, Tendsto (fun n => M m n / M 1 n ^ m) atTop (𝓝 (∏ i ∈ Finset.range m, (2 * i + 1 : ℝ))) := by
  have k1 : Tendsto (fun n => κ n * M 1 n) atTop (𝓝 (1 / bx_vv)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have u : Tendsto (fun n => C 0 * ε n + C 2 * M 1 n ^ 2) atTop (𝓝 0) := by
      have := (hε.const_mul (C 0)).add ((s1.pow 2).const_mul (C 2)); simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ u
    filter_upwards [h 0, b 2] with n h0 b2
    rw [M0] at h0; simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, mul_one] at h0
    rw [Real.norm_eq_abs]
    have e : κ n * M 1 n - 1 / bx_vv = (M 2 n + κ n * M 1 n - 1 / bx_vv) - M 2 n := by ring
    rw [e]; refine (abs_sub _ _).trans (add_le_add h0 ?_)
    rw [abs_of_nonneg b2.1]; exact b2.2
  have v0 : bx_vv ≠ 0 := bx_vv_pos.ne'
  intro m
  induction m with
  | zero => simp only [M0, pow_zero, div_one, Finset.range_zero, Finset.prod_empty]; exact tendsto_const_nhds
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have w : Tendsto (fun n => (κ n * M 1 n) * (M (m + 1) n / M 1 n ^ (m + 1))) atTop (𝓝 ((2 * m + 1) / bx_vv * ∏ i ∈ Finset.range m, (2 * i + 1 : ℝ))) := by
      have w1 := ih.const_mul ((2 * m + 1 : ℝ) / bx_vv)
      have w2 : Tendsto (fun n => (κ n * M 1 n) * (M (m + 1) n / M 1 n ^ (m + 1)) - (2 * m + 1) / bx_vv * (M m n / M 1 n ^ m)) atTop (𝓝 0) := by
        have u : Tendsto (fun n => C m * ε n + C (m + 2) * M 1 n ^ 2) atTop (𝓝 0) := by
          have := (hε.const_mul (C m)).add ((s1.pow 2).const_mul (C (m + 2))); simpa using this
        refine squeeze_zero_norm' ?_ u
        filter_upwards [s0, h m, b (m + 2)] with n p h0 b2
        have pm := pow_pos p m
        have e : (κ n * M 1 n) * (M (m + 1) n / M 1 n ^ (m + 1)) - (2 * m + 1) / bx_vv * (M m n / M 1 n ^ m)
            = ((M (m + 2) n + κ n * M (m + 1) n - (2 * m + 1) / bx_vv * M m n) - M (m + 2) n) / M 1 n ^ m := by
          field_simp; ring
        rw [e, Real.norm_eq_abs, abs_div, abs_of_pos pm, div_le_iff₀ pm]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg b2.1]
        calc _ ≤ C m * ε n * M 1 n ^ m + C (m + 2) * M 1 n ^ (m + 2) := add_le_add h0 b2.2
          _ = _ := by ring
      have := w2.add w1; simpa using this
    have w3 := w.div k1 (by have := bx_vv_pos; positivity)
    refine (w3.congr' ?_).trans (le_of_eq ?_)
    · filter_upwards [k1.eventually_ne (by have := bx_vv_pos; positivity : (1 / bx_vv) ≠ 0)] with n hn
      simp only [Pi.div_apply]; exact mul_div_cancel_left₀ _ hn
    · congr 1; field_simp

/-- The even moments of the normal law. -/
lemma sh1_gm (m : ℕ) : ∫ y, y ^ (2 * m) ∂gaussianReal 0 1 = ∏ i ∈ Finset.range m, (2 * i + 1 : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := nw_g_step (2 * m)
    unfold nw_g at this
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, this, ih, Finset.prod_range_succ]; push_cast; ring

/-- The odd moments vanish. -/
lemma sh1_gm_odd (m : ℕ) : ∫ y, y ^ (2 * m + 1) ∂gaussianReal 0 1 = 0 := by
  induction m with
  | zero => exact nw_g_one
  | succ m ih =>
    have := nw_g_step (2 * m + 1)
    unfold nw_g at this
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, this, ih, mul_zero]
end
end Rg
