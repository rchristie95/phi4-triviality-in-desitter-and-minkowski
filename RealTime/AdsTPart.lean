import RealTime.AdsTPos
import DSTriviality.BridgeAdS

/-!
# A covariance with the short-distance behaviour of four dimensions has particles

`particle`: if `C f f > 0` for `f ≥ 0`, `f ≠ 0`, and `C f f` is at most a constant times the covariance `∬ f(x) f(y) / (x₃³ y₃³ |x - y|²)` of a massless free field, then `C (θ f) f > 0` for some `f ≥ 0` at
positive times.  Otherwise `C` would vanish for functions at different times, and the field would be white noise in time; cutting `f` in slices of time of length `δ` then shows `C f f → 0`.
-/

open Filter Topology MeasureTheory
open FlatTriviality DSTriviality.OS

namespace RealTime.AdsT

/-- Multiplication by a continuous function. -/
def mulH (q : (Fin 4 → ℝ) → ℝ) (qc : Continuous q) (f : HTest) : HTest := ⟨⟨⟨fun y => q y * f.1 y, qc.mul f.1.continuous⟩, f.1.hasCompactSupport.mul_left⟩, by
  change tsupport (fun y => q y * f.1 y) ⊆ _
  exact (tsupport_mul_subset_right (f := q) (g := f.1)).trans f.2⟩

lemma mulH_val (q qc) (f : HTest) (y) : (mulH q qc f).1 y = q y * f.1 y := rfl

/-! ### Slices -/

/-- A step at `i`. -/
noncomputable def stp (i u : ℝ) : ℝ := max 0 (min 1 (u - i))

/-- A bump on `(i, i + 2)`. -/
noncomputable def bmp (i : ℕ) (u : ℝ) : ℝ := stp i u - stp (i + 1 : ℕ) u

lemma stp_zero {i u : ℝ} (h : u ≤ i) : stp i u = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
lemma stp_one {i u : ℝ} (h : i + 1 ≤ u) : stp i u = 1 := by unfold stp; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
lemma stp_anti {i j : ℝ} (h : i ≤ j) (u : ℝ) : stp j u ≤ stp i u := max_le_max le_rfl (min_le_min le_rfl (by linarith))
lemma stp_mem (i u : ℝ) : 0 ≤ stp i u ∧ stp i u ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma bmp_nn (i : ℕ) (u : ℝ) : 0 ≤ bmp i u := sub_nonneg.2 (stp_anti (by push_cast; linarith) u)

lemma bmp_supp {i : ℕ} {u : ℝ} (h : bmp i u ≠ 0) : (i : ℝ) < u ∧ u < i + 2 := by
  by_contra k
  refine h ?_
  unfold bmp
  rcases not_and_or.1 k with k | k
  · rw [stp_zero (not_lt.1 k), stp_zero (by push_cast; linarith [not_lt.1 k]), sub_self]
  · rw [stp_one (by linarith [not_lt.1 k]), stp_one (by push_cast; linarith [not_lt.1 k]), sub_self]

lemma bmp_cont (i : ℕ) : Continuous (bmp i) := by unfold bmp stp; fun_prop

lemma bmp_sum (m : ℕ) (u : ℝ) : ∑ i ∈ Finset.range m, bmp i u = stp 0 u - stp m u := by
  have := Finset.sum_range_sub' (fun i : ℕ => stp i u) m
  simpa [bmp] using this

lemma bmp_prod (m : ℕ) (u v : ℝ) : ∑ i ∈ Finset.range m, bmp i u * bmp i v ≤ if |u - v| ≤ 2 then 1 else 0 := by
  split_ifs with h
  · have one : ∀ i ∈ Finset.range m, bmp i u * bmp i v ≤ bmp i u := fun i _ => by
      refine mul_le_of_le_one_right (bmp_nn i u) ?_
      unfold bmp; linarith [(stp_mem i v).2, (stp_mem ((i + 1 : ℕ) : ℝ) v).1]
    refine (Finset.sum_le_sum one).trans ?_
    rw [bmp_sum]; linarith [(stp_mem 0 u).2, (stp_mem m u).1]
  · refine (Finset.sum_eq_zero fun i _ => ?_).le
    by_contra k
    have a := bmp_supp (left_ne_zero_of_mul k)
    have b := bmp_supp (right_ne_zero_of_mul k)
    exact h (abs_le.2 ⟨by linarith, by linarith⟩)

/-! ### The form without particles -/

section cov
variable {C : HTest → HTest → ℝ} (h : HalfCov C)
include h

/-- If `C (θ f) f = 0` for all `f ≥ 0`, then functions at different times are not correlated. -/
lemma sep_zero (z : ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → PosT f → C (trefl f) f ≤ 0) {a b : HTest} (ha : ∀ y, 0 ≤ a.1 y) (hb : ∀ y, 0 ≤ b.1 y) {τ : ℝ} (la : ∀ y, a.1 y ≠ 0 → y 0 < τ) (lb : ∀ y, b.1 y ≠ 0 → τ < y 0) :
    C a b = 0 := by
  have z : ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → PosT f → C (trefl f) f = 0 := fun f f0 fp => le_antisymm (z f f0 fp) (h.refl_pos f fp)
  set b' := slide (tvec (-τ)) b with hb'
  set a' := trefl (slide (tvec (-τ)) a) with ha'
  have b0 : ∀ y, 0 ≤ b'.1 y := fun y => by rw [hb', slide_val]; exact hb _
  have a0 : ∀ y, 0 ≤ a'.1 y := fun y => by rw [ha', trefl_val, slide_val]; exact ha _
  have bp : PosT b' := fun y hy => by
    have := lb _ hy
    change τ < y 0 - hvec (tvec (-τ)) 0 at this
    rw [hvec_time, tvec_self] at this; linarith
  have ap : PosT a' := fun y hy => by
    have hy : (trefl (slide (tvec (-τ)) a)).1 y ≠ 0 := hy
    rw [trefl_val] at hy
    have := la _ hy
    change Function.update y 0 (-y 0) 0 - hvec (tvec (-τ)) 0 < τ at this
    rw [hvec_time, tvec_self, Function.update_self] at this; linarith
  have e : C a b = C (trefl a') b' := by rw [ha', trefl_trefl, hb', h.transl]
  have s := z (a' + b') (fun y => by rw [add_val]; exact add_nonneg (a0 y) (b0 y)) (posT_add ap bp)
  rw [trefl_add, h.add, add_r h, add_r h, z a' a0 ap, z b' b0 bp, refl_symm h b' a'] at s
  rw [e]; linarith

omit h in
/-- Integrability of the density of the free covariance. -/
lemma int_ww (II : ∀ r, IntegrableOn invSq (boxes r)) (f : HTest) : Integrable fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => ww f.1 z.1 * ww f.1 z.2 * invSq z := by
  have hf : Inside f.1 := ⟨f.1.continuous, f.1.hasCompactSupport, f.2⟩
  let F : Test := ⟨⟨ww f.1, ww_cont hf⟩, ww_supp hf⟩
  obtain ⟨M, M0, hM⟩ := bdd_abs F
  obtain ⟨r, r0, hr⟩ := supp_ball F
  have c : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => ww f.1 z.1 * ww f.1 z.2 := ((ww_cont hf).comp continuous_fst).mul ((ww_cont hf).comp continuous_snd)
  have i : IntegrableOn (fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => ww f.1 z.1 * ww f.1 z.2 * invSq z) (boxes r) :=
    (II r).bdd_mul c.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [norm_mul]; exact mul_le_mul (hM z.1) (hM z.2) (norm_nonneg _) M0)
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 i
  have k := left_ne_zero_of_mul hz
  exact fun j => ⟨(norm_le_pi_norm z.1 j).trans (hr _ (left_ne_zero_of_mul k)), (norm_le_pi_norm z.2 j).trans (hr _ (right_ne_zero_of_mul k))⟩

/-- **Particles.** -/
theorem particle (lo : ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → (∃ y, f.1 y ≠ 0) → 0 < C f f) (II : ∀ r, IntegrableOn invSq (boxes r)) {c : ℝ} (c0 : 0 ≤ c)
    (up : ∀ f : HTest, (∀ y, 0 ≤ f.1 y) → C f f ≤ c * ∫ z : (Fin 4 → ℝ) × (Fin 4 → ℝ), ww f.1 z.1 * ww f.1 z.2 * invSq z) :
    ∃ f : HTest, (∀ y, 0 ≤ f.1 y) ∧ PosT f ∧ 0 < C (trefl f) f := by
  by_contra k
  push Not at k
  obtain ⟨f, f01, f1⟩ := exists_chi one_pos
  have f0 : ∀ y, 0 ≤ f.1 y := fun y => (f01 y).1
  have fp : 0 < C f f := lo f f0 ⟨Pi.single 3 1, by rw [f1 _ (by rw [Pi.norm_single]; simp) (by simp)]; exact one_ne_zero⟩
  obtain ⟨r, r0, fr⟩ := exists_sup f
  set F := ww f.1 with hF
  set G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ := fun z => F z.1 * F z.2 * invSq z with hG
  have iG : Integrable G := int_ww II f
  have wn : ∀ (g : HTest), (∀ y, 0 ≤ g.1 y) → ∀ y, 0 ≤ ww g.1 y := fun g hg y => by
    by_cases q : g.1 y = 0
    · simp [ww, q]
    · have : 0 < y 3 := g.2 (subset_tsupport _ q)
      have := hg y
      unfold ww; positivity
  have inv0 : ∀ z, 0 ≤ invSq z := fun z => div_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have G0 : ∀ z, 0 ≤ G z := fun z => mul_nonneg (mul_nonneg (wn f f0 _) (wn f f0 _)) (inv0 z)
  -- slices of thickness `1 / (n + 1)`
  set S : ℕ → Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) := fun n => {z | |z.1 0 * (n + 1) - z.2 0 * (n + 1)| ≤ 2} with hS
  have Sm : ∀ n, MeasurableSet (S n) := fun n => (isClosed_le (by fun_prop) continuous_const).measurableSet
  have null : ∀ᵐ z ∂(volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ))), z.1 0 ≠ z.2 0 := by
    let P : Submodule ℝ ((Fin 4 → ℝ) × (Fin 4 → ℝ)) := LinearMap.ker (((LinearMap.proj 0 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).comp (LinearMap.fst ℝ _ _)) - (LinearMap.proj 0 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).comp (LinearMap.snd ℝ _ _))
    have Pt : P ≠ ⊤ := fun e => by
      have : ((Pi.single 0 1, 0) : (Fin 4 → ℝ) × (Fin 4 → ℝ)) ∈ P := e ▸ Submodule.mem_top
      simp [P] at this
    have := Measure.addHaar_submodule (volume : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ))) P Pt
    refine measure_mono_null (fun z hz => ?_) this
    have hz : z.1 0 = z.2 0 := not_not.1 hz
    change z ∈ P
    simp [P, hz]
  have T : Tendsto (fun n => ∫ z, (S n).indicator G z) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (F := fun n => (S n).indicator G) (f := fun _ => (0 : ℝ)) G (fun n => iG.aestronglyMeasurable.indicator (Sm n)) iG
      (fun n => ae_of_all _ fun z => by
        by_cases q : z ∈ S n
        · rw [Set.indicator_of_mem q, Real.norm_eq_abs, abs_of_nonneg (G0 z)]
        · rw [Set.indicator_of_notMem q, norm_zero]; exact G0 z) ?_
    · simpa using this
    · filter_upwards [null] with z hz
      have d : 0 < |z.1 0 - z.2 0| := abs_pos.2 (sub_ne_zero.2 hz)
      obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 / |z.1 0 - z.2 0|)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      refine (Set.indicator_of_notMem (fun q => ?_) _).symm
      have q : |z.1 0 * (n + 1) - z.2 0 * (n + 1)| ≤ 2 := q
      rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1)] at q
      rw [div_lt_iff₀ d] at hn₀
      have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  have T3 := T.const_mul (3 * c)
  rw [mul_zero] at T3
  obtain ⟨n, hn⟩ := (T3.eventually_lt_const fp).exists
  -- the partition
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (r * (n + 1) + 1)
  set u : (Fin 4 → ℝ) → ℝ := fun y => y 0 * (n + 1) + n₀ with hu
  have uc : Continuous u := by fun_prop
  set m := 2 * n₀ with hm
  let p : ℕ → HTest := fun i => mulH (fun y => bmp i (u y)) ((bmp_cont i).comp uc) f
  have pv : ∀ i y, (p i).1 y = bmp i (u y) * f.1 y := fun _ _ => rfl
  have p0 : ∀ i y, 0 ≤ (p i).1 y := fun i y => mul_nonneg (bmp_nn i _) (f0 y)
  have valsum : ∀ (s : Finset ℕ) y, (∑ i ∈ s, p i).1 y = ∑ i ∈ s, (p i).1 y := fun s y => by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_val, ih]
  have part : f = ∑ i ∈ Finset.range m, p i := ext_val fun y => by
    rw [valsum]
    simp only [pv]
    rw [← Finset.sum_mul, bmp_sum]
    by_cases q : f.1 y = 0
    · rw [q, mul_zero]
    · have a := (norm_le_pi_norm y 0).trans (fr y q).1
      rw [Real.norm_eq_abs, abs_le] at a
      have n1 : (0 : ℝ) < n + 1 := by positivity
      have b1 : -(r * (n + 1)) ≤ y 0 * (n + 1) := by nlinarith [a.1]
      have b2 : y 0 * (n + 1) ≤ r * (n + 1) := by nlinarith [a.2]
      rw [stp_one (by simp only [hu]; linarith), stp_zero (by simp only [hu, hm]; push_cast; linarith), sub_zero, one_mul]
  have far : ∀ i j : ℕ, i + 2 ≤ j → C (p i) (p j) = 0 := fun i j hij => by
    have n1 : (0 : ℝ) < n + 1 := by positivity
    have ij : (i : ℝ) + 2 ≤ j := by exact_mod_cast hij
    refine sep_zero h k (p0 i) (p0 j) (τ := (i + 2 - n₀) / (n + 1)) (fun y hy => ?_) fun y hy => ?_
    · have := (bmp_supp (left_ne_zero_of_mul (show bmp i (u y) * f.1 y ≠ 0 from hy))).2
      simp only [hu] at this
      rw [lt_div_iff₀ n1]; linarith
    · have := (bmp_supp (left_ne_zero_of_mul (show bmp j (u y) * f.1 y ≠ 0 from hy))).1
      simp only [hu] at this
      rw [div_lt_iff₀ n1]; linarith
  have three : C f f ≤ 3 * ∑ i ∈ Finset.range m, C (p i) (p i) := by
    have e : C f f = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, C (p i) (p j) := by
      conv_lhs => rw [part]
      rw [sum_l h]; exact Finset.sum_congr rfl fun i _ => sum_r h _ _ _
    have pr : ∀ i j : ℕ, C (p i) (p j) ≤ if (i : ℤ) - j ∈ Finset.Icc (-1 : ℤ) 1 then (C (p i) (p i) + C (p j) (p j)) / 2 else 0 := fun i j => by
      split_ifs with q
      · exact cov_le h _ _
      · rw [Finset.mem_Icc] at q
        rcases le_total i j with ij | ij
        · exact (far i j (by omega)).le
        · rw [h.symm]; exact (far j i (by omega)).le
    have cnt : ∀ i : ℕ, ∑ j ∈ Finset.range m, (if (i : ℤ) - j ∈ Finset.Icc (-1 : ℤ) 1 then C (p i) (p i) / 2 else 0) ≤ 3 * (C (p i) (p i) / 2) := fun i => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (half_pos' (h.nonneg _))
      have : ((Finset.range m).filter fun j : ℕ => (i : ℤ) - j ∈ Finset.Icc (-1 : ℤ) 1).card ≤ (Finset.Icc (-1 : ℤ) 1).card :=
        Finset.card_le_card_of_injOn (fun j : ℕ => (i : ℤ) - j) (fun j hj => (Finset.mem_filter.1 hj).2) fun a _ b _ hab => by simpa using hab
      exact_mod_cast this
    have cnt' : ∀ j : ℕ, ∑ i ∈ Finset.range m, (if (i : ℤ) - j ∈ Finset.Icc (-1 : ℤ) 1 then C (p j) (p j) / 2 else 0) ≤ 3 * (C (p j) (p j) / 2) := fun j => by
      refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (cnt j)
      congr 1
      simp only [Finset.mem_Icc, eq_iff_iff]; omega
    rw [e]
    calc _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ((if (i : ℤ) - j ∈ Finset.Icc (-1 : ℤ) 1 then C (p i) (p i) / 2 else 0) + if (i : ℤ) - j ∈ Finset.Icc (-1 : ℤ) 1 then C (p j) (p j) / 2 else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (pr i j).trans (by split_ifs <;> linarith)
      _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (if (i : ℤ) - j ∈ Finset.Icc (-1 : ℤ) 1 then C (p i) (p i) / 2 else 0)
          + ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m, (if (i : ℤ) - j ∈ Finset.Icc (-1 : ℤ) 1 then C (p j) (p j) / 2 else 0) := by
          simp only [Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
      _ ≤ ∑ i ∈ Finset.range m, 3 * (C (p i) (p i) / 2) + ∑ j ∈ Finset.range m, 3 * (C (p j) (p j) / 2) := add_le_add (Finset.sum_le_sum fun i _ => cnt i) (Finset.sum_le_sum fun j _ => cnt' j)
      _ = _ := by rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have slices : ∑ i ∈ Finset.range m, C (p i) (p i) ≤ c * ∫ z, (S n).indicator G z := by
    refine (Finset.sum_le_sum fun i _ => up (p i) (p0 i)).trans ?_
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => int_ww II (p i)]
    refine mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum _ fun i _ => int_ww II (p i)) (iG.indicator (Sm n)) fun z => ?_) c0
    have w : ∀ i y, ww (p i).1 y = bmp i (u y) * F y := fun i y => by simp only [hF, ww, pv]; ring
    have e : ∑ i ∈ Finset.range m, ww (p i).1 z.1 * ww (p i).1 z.2 * invSq z = (∑ i ∈ Finset.range m, bmp i (u z.1) * bmp i (u z.2)) * G z := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [w, w, hG]; ring
    dsimp only
    rw [e]
    refine (mul_le_mul_of_nonneg_right (bmp_prod m _ _) (G0 z)).trans ?_
    have uu : u z.1 - u z.2 = z.1 0 * (n + 1) - z.2 0 * (n + 1) := by simp only [hu]; ring
    rw [uu]
    by_cases q : |z.1 0 * ((n : ℝ) + 1) - z.2 0 * (n + 1)| ≤ 2
    · rw [ite_eq_left q, one_mul, Set.indicator_of_mem q]
    · rw [ite_eq_right q, zero_mul, Set.indicator_of_notMem q]
  linarith
where
  half_pos' {x : ℝ} (h : 0 ≤ x) : 0 ≤ x / 2 := by linarith

end cov

end RealTime.AdsT
