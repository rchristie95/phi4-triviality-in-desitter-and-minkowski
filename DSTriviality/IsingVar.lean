import DSTriviality.IsingGauss

/-!
# Consequence (b) for the Ising bond model

`var_low`: if `h ≥ 0` and `h ≥ δ` on a cube of side `2ρ` in the chart, then `⟨Phi(h)²⟩ ≥ c S`, with `c` independent of the spacing; this uses (R), (C3), (C4)
and `G ≥ G₀`.  `ising_b`: then `Phi(h)/⟨Phi(h)²⟩^{1/2}` converges in law to a standard Gaussian.
`flat_conv` and `ising_triv'`: the convergence to the flat model follows from `t a² → 0` and the continuity from the right of the two-point
function of the flat model at the coupling `J`.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.Current

open Spin (Om Om_pos ising ising_law)

variable {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ} {Sig : ℝ≥0}

section one
variable {J : ℝ≥0} {t a : ℝ} {μ : ProbabilityMeasure Conf}

/-- `S ≤ 80000 Σ S₀`, from (R). -/
lemma S_le_S0 (hn : IsingInp C₁ c₂ c₄ P c₀ c₅ c₆ Sig a J t) (h1 : a ≤ 1) :
    SP J (isG J t a) a ≤ ENNReal.ofReal 80000 * (Sig * SP J (isG J 0 1) a) := by
  have ha := hn.pos
  have J0 : (0 : ℝ) ≤ J := J.2
  set T := (Sig : ℝ≥0∞) * SP J (isG J 0 1) a with hT
  have e : SP J (isG J t a) a = ∑' x, ENNReal.ofReal (a ^ 4) * omw a x * (ENNReal.ofReal (a ^ 2 * J) * HI (isG J t a) a x) := by
    unfold SP SI
    rw [_root_.tsum_prod (f := fun x y : Z4 => (omw a x : ℝ≥0∞) * omw a y * isG J t a x y), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    unfold HI
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [show a ^ 6 * (J : ℝ) = a ^ 4 * (a ^ 2 * J) by ring, ENNReal.ofReal_mul (by positivity)]; ring
  have s : ∑' x, ENNReal.ofReal (a ^ 4) * omw a x * ENNReal.ofReal (Om a x) ≤ ENNReal.ofReal 80000 := by
    rw [_root_.tsum_eq_iSup_sum]
    refine iSup_le fun V => ?_
    have q : ∀ x ∈ V, ENNReal.ofReal (a ^ 4) * omw a x * ENNReal.ofReal (Om a x) = ENNReal.ofReal (a ^ 4 * Om a x ^ 3 * Om a x) := fun x _ => by
      have := Om_pos a x
      rw [omw_enn, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    rw [sum_congr rfl q, ← ENNReal.ofReal_sum_of_nonneg fun x _ => by have := Om_pos a x; positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    have k := sum_Om ha h1 V
    calc _ ≤ ∑ x ∈ V, a ^ 4 * Om a x ^ 3 * 2 := sum_le_sum fun x _ => by
            have := Om_pos a x
            exact mul_le_mul_of_nonneg_left (Om_two a x) (by positivity)
      _ = 2 * (a ^ 4 * ∑ x ∈ V, Om a x ^ 3) := by rw [mul_sum, mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ ≤ _ := by linarith
  rw [e]
  calc _ ≤ ∑' x, ENNReal.ofReal (a ^ 4) * omw a x * ENNReal.ofReal (Om a x) * T := _root_.tsum_le_tsum fun x => by
          have := mul_le_mul_right (hn.R x) (ENNReal.ofReal (a ^ 4) * (omw a x : ℝ≥0∞))
          refine this.trans (le_of_eq ?_)
          rw [hT]; ring
    _ = (∑' x, ENNReal.ofReal (a ^ 4) * omw a x * ENNReal.ofReal (Om a x)) * T := ENNReal.tsum_mul_right
    _ ≤ _ := by gcongr

/-- Finite sums are at most the variance, for `h ≥ 0`. -/
lemma var_ge (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hμ : IsState J t a μ) {h : Z4 → ℝ} {H : ℝ} (h0 : ∀ x, 0 ≤ h x) (hh : ∀ x, h x ≤ H) (s : Finset (Z4 × Z4)) :
    ∑ q ∈ s, ww J a h q.1 * ww J a h q.2 * (isG J t a q.1 q.2).toReal ≤ ∫ σ, Phi J a h σ ^ 2 ∂(μ : Measure Conf) := by
  have hw : Summable (ww J a h) := ww_summable (H := H) ha h1 fun x => by rw [abs_of_nonneg (h0 x)]; exact hh x
  have w0 : ∀ x, 0 ≤ ww J a h x := fun x => by have := Om_pos a x; have := h0 x; unfold ww; positivity
  have p : Tendsto (fun N => zb N ×ˢ zb N) atTop atTop := tendsto_atTop_finset_of_monotone (fun _ _ h => product_subset_product (zb_mono h) (zb_mono h)) fun q =>
    ⟨max (nrm q.1) (nrm q.2), mem_product.2 ⟨mem_zb.2 (le_max_left _ _), mem_zb.2 (le_max_right _ _)⟩⟩
  refine ge_of_tendsto (mom_lim hw 2 μ) ?_
  filter_upwards [p.eventually (eventually_ge_atTop s)] with N hN
  have e : ∫ σ, (∑ x ∈ zb N, ww J a h x * (σ x : ℝ)) ^ 2 ∂(μ : Measure Conf) = ∑ q ∈ zb N ×ˢ zb N, ww J a h q.1 * ww J a h q.2 * (isG J t a q.1 q.2).toReal := by
    rw [sum_product, ← two_fin ht hμ]; simp only [sq]
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg hN fun q _ _ => mul_nonneg (mul_nonneg (w0 _) (w0 _)) ENNReal.toReal_nonneg

/-- **The variance is of the order of `S`.** -/
theorem var_low (c0 : 0 < c₂) (h4 : 0 < c₄) {δ ρ K : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (ρ1 : ρ ≤ 1) (K0 : 0 ≤ K) : ∃ c : ℝ, 0 < c ∧
    ∀ {J : ℝ≥0} {t a : ℝ} {μ : ProbabilityMeasure Conf} {h : Z4 → ℝ} {H : ℝ} {z : Fin 4 → ℝ}, IsingInp C₁ c₂ c₄ P c₀ c₅ c₆ Sig a J t → a ≤ ρ / 8 →
      IsState J t a μ → (∀ x, 0 ≤ h x) → (∀ x, h x ≤ H) → (∀ i, |z i| ≤ K) → (∀ x : Z4, (∀ i, |a * x i - z i| ≤ ρ) → δ ≤ h x) →
      c * Sr J t a ≤ ∫ σ, Phi J a h σ ^ 2 ∂(μ : Measure Conf) := by
  set ω := 2 / (1 + 4 * (K + 1) ^ 2) with hω
  have ω0 : 0 < ω := by positivity
  set A : ℝ := 80000 * (Sig * (500000000000 * c₄)) + 1 with hA
  have S0' : (0 : ℝ) ≤ Sig := Sig.2
  have A0 : 0 < A := by positivity
  refine ⟨δ ^ 2 * ω ^ 6 * (ρ / 8) ^ 6 / A, by positivity, ?_⟩
  intro J t a μ h H z hn aρ hμ h0 hh hz low
  have ha := hn.pos
  have h1 : a ≤ 1 := by linarith
  have J0 : (0 : ℝ) ≤ J := J.2
  have G0 := (hn.inp c0).G0
  -- the scale
  set ℓ := ⌊ρ / (4 * a)⌋₊ with hℓ
  have l1 : a * ℓ ≤ ρ / 4 := by
    have := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ ρ / (4 * a))) ha.le
    calc a * (ℓ : ℝ) ≤ a * (ρ / (4 * a)) := this
      _ = _ := by field_simp
  have l2 : ρ / 8 ≤ a * ℓ := by
    have := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (ρ / (4 * a))).le ha.le
    have e : a * (ρ / (4 * a)) = ρ / 4 := by field_simp
    rw [e, mul_add, mul_one] at this
    linarith
  have l3 : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with k | k
    · rw [k] at l2; simp at l2; linarith
    · exact k
  set χ := chiB (isG0 J) ℓ with hχ
  have χ0 : 0 ≤ χ := sum_nonneg fun v _ => (G0 v).le
  have ℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast l3
  -- the upper bound for `S`
  have up : Sr J t a ≤ A * (J * (χ / (ℓ : ℝ) ^ 2)) := by
    have k1 := S0_le_chi (J := J) ha h1 G0 h4.le hn.C3 hn.C4 l3 (by linarith)
    rw [flat_fun] at k1
    have q0 : 0 ≤ J * (χ / (ℓ : ℝ) ^ 2) := by positivity
    have k2 := (S_le_S0 hn h1).trans (mul_le_mul_right (mul_le_mul_right k1 (Sig : ℝ≥0∞)) (ENNReal.ofReal 80000))
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul S0', ← ENNReal.ofReal_mul (by norm_num)] at k2
    have k3 := ENNReal.toReal_le_of_le_ofReal (by positivity) k2
    refine k3.trans ?_
    rw [hA]
    calc _ = 80000 * (Sig * (500000000000 * c₄)) * (J * (χ / (ℓ : ℝ) ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) q0
  -- the cube
  set p : Z4 := fun i => ⌊z i / a⌋ with hp
  have pz : ∀ i, |a * p i - z i| ≤ a := fun i => by
    have b1 := mul_le_mul_of_nonneg_left (Int.floor_le (z i / a)) ha.le
    have b2 := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one (z i / a)).le ha.le
    have e : a * (z i / a) = z i := by field_simp
    rw [e] at b1 b2
    change |a * ((⌊z i / a⌋ : ℤ) : ℝ) - z i| ≤ a
    rw [abs_le]; constructor <;> linarith
  have crd : ∀ v : Z4, ∀ m : ℕ, v ∈ zb m → ∀ i, |(v i : ℝ)| ≤ m := fun v m hv i => by
    have := nrm_le.1 (mem_zb.1 hv) i
    have e : |(v i : ℝ)| = ((v i).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e]; exact_mod_cast this
  have near : ∀ u ∈ zb ℓ, ∀ v ∈ zb ℓ, (∀ i, |a * ((p + u) i : ℤ) - z i| ≤ ρ) ∧ ∀ i, |a * ((p + u - v) i : ℤ) - z i| ≤ ρ := fun u hu v hv => by
    have b := fun i => abs_le.1 (pz i)
    have bu := fun i => abs_le.1 (crd u ℓ hu i)
    have bv := fun i => abs_le.1 (crd v ℓ hv i)
    constructor <;> intro i <;> rw [abs_le]
    · have h1 := mul_le_mul_of_nonneg_left (bu i).1 ha.le
      have h2 := mul_le_mul_of_nonneg_left (bu i).2 ha.le
      have := b i
      rw [Pi.add_apply]; push_cast
      constructor <;> linarith
    · have h1 := mul_le_mul_of_nonneg_left (bu i).1 ha.le
      have h2 := mul_le_mul_of_nonneg_left (bu i).2 ha.le
      have h3 := mul_le_mul_of_nonneg_left (bv i).1 ha.le
      have h4 := mul_le_mul_of_nonneg_left (bv i).2 ha.le
      have := b i
      rw [Pi.sub_apply, Pi.add_apply]; push_cast
      constructor <;> linarith
  have big : ∀ x : Z4, (∀ i, |a * x i - z i| ≤ ρ) → a ^ 3 * √(J : ℝ) * ω ^ 3 * δ ≤ ww J a h x := fun x hx => by
    have o : ω ≤ Om a x := by
      unfold Om
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have : a ^ 2 * ∑ l, (x l : ℝ) ^ 2 ≤ 4 * (K + 1) ^ 2 := by
        rw [mul_sum]
        refine (sum_le_card_nsmul _ _ ((K + 1) ^ 2) fun l _ => ?_).trans_eq (by simp)
        rw [← mul_pow]
        refine sq_le_sq' ?_ ?_ <;> linarith [(abs_le.1 (hx l)).1, (abs_le.1 (hx l)).2, (abs_le.1 (hz l)).1, (abs_le.1 (hz l)).2]
      linarith
    unfold ww
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ω0.le o 3) (by positivity)) (low x hx) hδ.le (by have := Om_pos a x; positivity)
  -- the lower bound
  set f : Z4 × Z4 → Z4 × Z4 := fun q => (p + q.1, p + q.1 - q.2) with hf
  have inj : Function.Injective f := fun q r e => by
    have e1 : p + q.1 = p + r.1 := congrArg Prod.fst e
    have e2 : p + q.1 - q.2 = p + r.1 - r.2 := congrArg Prod.snd e
    rw [e1] at e2
    exact Prod.ext (add_left_cancel e1) (sub_right_injective e2)
  have V := var_ge ha h1 hn.t0 hμ h0 hh ((zb ℓ ×ˢ zb ℓ).image f)
  rw [sum_image fun _ _ _ _ e => inj e, sum_product] at V
  have T := fun x y => ne_top_of_le_ne_top ENNReal.one_ne_top (isG_le_one (J := J) (a := a) hn.t0 x y)
  have m0 : 0 ≤ a ^ 3 * √(J : ℝ) * ω ^ 3 * δ := by positivity
  have term : ∀ u ∈ zb ℓ, ∀ v ∈ zb ℓ, (a ^ 3 * √(J : ℝ) * ω ^ 3 * δ) ^ 2 * isG0 J v ≤ ww J a h (f (u, v)).1 * ww J a h (f (u, v)).2 * (isG J t a (f (u, v)).1 (f (u, v)).2).toReal := fun u hu v hv => by
    obtain ⟨n1, n2⟩ := near u hu v hv
    have g : isG0 J v ≤ (isG J t a (p + u) (p + u - v)).toReal := by
      have k := ENNReal.toReal_mono (T _ _) (bond_griff hn.t0 (p + u) (p + u - v))
      unfold flat at k
      rwa [sub_sub_cancel, ENNReal.toReal_ofReal (G0 v).le] at k
    rw [sq]
    exact mul_le_mul (mul_le_mul (big _ n1) (big _ n2) m0 (m0.trans (big _ n1))) g (G0 v).le (mul_nonneg (m0.trans (big _ n1)) (m0.trans (big _ n2)))
  have W : ((2 * ℓ + 1) ^ 4 : ℕ) * ((a ^ 3 * √(J : ℝ) * ω ^ 3 * δ) ^ 2 * χ) ≤ ∫ σ, Phi J a h σ ^ 2 ∂(μ : Measure Conf) := by
    refine le_trans ?_ V
    rw [← zb_card, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun u hu => ?_
    rw [hχ, chiB, mul_sum]
    exact sum_le_sum fun v hv => term u hu v hv
  refine le_trans ?_ W
  have cd : (ℓ : ℝ) ^ 4 ≤ ((2 * ℓ + 1) ^ 4 : ℕ) := by exact_mod_cast Nat.pow_le_pow_left (by omega : ℓ ≤ 2 * ℓ + 1) 4
  have q0 : 0 ≤ (J : ℝ) * (χ / (ℓ : ℝ) ^ 2) := by positivity
  have r6 : (ρ / 8) ^ 6 ≤ (a * ℓ) ^ 6 := pow_le_pow_left₀ (by positivity) l2 6
  calc _ ≤ δ ^ 2 * ω ^ 6 * (ρ / 8) ^ 6 / A * (A * (J * (χ / (ℓ : ℝ) ^ 2))) := mul_le_mul_of_nonneg_left up (by positivity)
    _ = δ ^ 2 * ω ^ 6 * (ρ / 8) ^ 6 * (J * (χ / (ℓ : ℝ) ^ 2)) := by field_simp
    _ ≤ δ ^ 2 * ω ^ 6 * (a * ℓ) ^ 6 * (J * (χ / (ℓ : ℝ) ^ 2)) := by gcongr
    _ = (ℓ : ℝ) ^ 4 * ((a ^ 3 * ω ^ 3 * δ) ^ 2 * J * χ) := by field_simp
    _ = (ℓ : ℝ) ^ 4 * ((a ^ 3 * √(J : ℝ) * ω ^ 3 * δ) ^ 2 * χ) := by
        rw [show (a ^ 3 * √(J : ℝ) * ω ^ 3 * δ) ^ 2 = (a ^ 3 * ω ^ 3 * δ) ^ 2 * √(J : ℝ) ^ 2 by ring, Real.sq_sqrt J0]
    _ ≤ _ := mul_le_mul_of_nonneg_right cd (by positivity)

end one

variable {a t : ℕ → ℝ} {J : ℕ → ℝ≥0} {μ : ℕ → ProbabilityMeasure Conf}

/-- From characteristic functions to convergence in law. -/
lemma conv_law {X : ℕ → Conf → ℝ} (hX : ∀ᶠ n in atTop, Continuous (X n))
    (h : ∀ u : ℝ, Tendsto (fun n => ∫ σ, Complex.exp ((u * X n σ : ℝ) * Complex.I) ∂(μ n : Measure Conf)) atTop (𝓝 (charFun (gaussianReal 0 1) u)))
    (F : BoundedContinuousFunction ℝ ℝ) : Tendsto (fun n => ∫ σ, F (X n σ) ∂(μ n : Measure Conf)) atTop (𝓝 (∫ x, F x ∂gaussianReal 0 1)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hX
  have c := fun n => hN (n + N) (Nat.le_add_left _ _)
  rw [← tendsto_add_atTop_iff_nat N]
  let ν : ℕ → ProbabilityMeasure ℝ := fun n => ⟨(μ (n + N) : Measure Conf).map (X (n + N)), (Measure.isProbabilityMeasure_map_iff (c n).measurable.aemeasurable).2 inferInstance⟩
  let γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have L : Tendsto ν atTop (𝓝 γ) := ProbabilityMeasure.tendsto_of_tendsto_charFun fun u => by
    refine ((h u).comp (tendsto_add_atTop_nat N)).congr fun n => ?_
    change _ = charFun ((μ (n + N) : Measure Conf).map (X (n + N))) u
    rw [charFun_apply_real, integral_map (c n).measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [Function.comp_apply]
    push_cast; rfl
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 L F).congr fun n => ?_
  exact integral_map (c n).measurable.aemeasurable F.continuous.aestronglyMeasurable

/-- The normalised total average converges in law to a standard Gaussian. -/
theorem ising_total_law (T : Triv a t J) (hμ : ∀ᶠ n in atTop, IsState (J n) (t n) (a n) (μ n)) (F : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ σ, F (Phi (J n) (a n) 1 σ / √(Sr (J n) (t n) (a n))) ∂(μ n : Measure Conf)) atTop (𝓝 (∫ x, F x ∂gaussianReal 0 1)) :=
  conv_law (T.ev.mono fun n h => (Phi_cont (H := 1) h.1 h.2.1 fun x => by simp).div_const _) (ising_total T hμ) F

/-- **Consequence (b)**: let `0 ≤ h_n ≤ H`, and `h_n ≥ δ` on a fixed cube in the chart.  Then `Phi(h_n)` divided by its standard deviation converges in
law to a standard Gaussian. -/
theorem ising_b (c0 : 0 < c₂) (h4 : 0 < c₄) (ha : Tendsto a atTop (𝓝 0)) (T : Triv a t J)
    (hi : ∀ᶠ n in atTop, IsingInp C₁ c₂ c₄ P c₀ c₅ c₆ Sig (a n) (J n) (t n)) (hμ : ∀ᶠ n in atTop, IsState (J n) (t n) (a n) (μ n))
    {h : ℕ → Z4 → ℝ} {H δ ρ : ℝ} {z : Fin 4 → ℝ} (h0 : ∀ n x, 0 ≤ h n x) (hh : ∀ n x, h n x ≤ H) (hδ : 0 < δ) (hρ : 0 < ρ)
    (low : ∀ n (x : Z4), (∀ i, |a n * x i - z i| ≤ ρ) → δ ≤ h n x) (F : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ σ, F (Phi (J n) (a n) (h n) σ / √(∫ τ, Phi (J n) (a n) (h n) τ ^ 2 ∂(μ n : Measure Conf))) ∂(μ n : Measure Conf)) atTop
      (𝓝 (∫ x, F x ∂gaussianReal 0 1)) := by
  have H0 : 0 ≤ H := (h0 0 0).trans (hh 0 0)
  have ab : ∀ n x, |h n x| ≤ H := fun n x => by rw [abs_of_nonneg (h0 n x)]; exact hh n x
  obtain ⟨c, hc, vl⟩ := var_low (C₁ := C₁) (P := P) (c₀ := c₀) (c₅ := c₅) (c₆ := c₆) (Sig := Sig) c0 h4 (δ := δ) (ρ := min ρ 1) (K := ∑ i, |z i|) hδ
    (lt_min hρ one_pos) (min_le_right _ _) (sum_nonneg fun _ _ => abs_nonneg _)
  set V : ℕ → ℝ := fun n => ∫ τ, Phi (J n) (a n) (h n) τ ^ 2 ∂(μ n : Measure Conf) with hV
  set S : ℕ → ℝ := fun n => Sr (J n) (t n) (a n) with hS
  have VS : ∀ᶠ n in atTop, c * S n ≤ V n := by
    filter_upwards [hi, hμ, ha.eventually (ge_mem_nhds (by positivity : 0 < min ρ 1 / 8))] with n k1 k2 k3
    exact vl k1 k3 k2 (h0 n) (hh n) (fun i => single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _) (mem_univ i)) fun x hx =>
      low n x fun i => (hx i).trans (min_le_left _ _)
  refine conv_law (T.ev.mono fun n k => (Phi_cont k.1 k.2.1 (ab n)).div_const _) (fun u => ?_) F
  -- the normalised test function
  set r : ℕ → ℝ := fun n => if c ≤ V n / S n then 1 / √(V n / S n) else 0 with hr
  have r0 : ∀ n, 0 ≤ r n := fun n => by simp only [hr]; split_ifs <;> positivity
  have rb : ∀ n, r n ≤ 1 / √c := fun n => by
    simp only [hr]
    split_ifs with k
    · exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hc) (Real.sqrt_le_sqrt k)
    · positivity
  have gb : ∀ n x, |r n * h n x| ≤ 1 / √c * H := fun n x => by
    rw [abs_mul, abs_of_nonneg (r0 n)]; exact mul_le_mul (rb n) (ab n x) (abs_nonneg _) (by positivity)
  have g := ising_gauss T hμ (h := fun n x => r n * h n x) gb u
  have e : charFun (gaussianReal 0 1) u = (Real.exp (-1 * u ^ 2 / 2) : ℂ) := by
    rw [charFun_gaussianReal]; push_cast; congr 1; ring
  rw [e]
  have g2 := g.add_const (Real.exp (-1 * u ^ 2 / 2) : ℂ)
  rw [zero_add] at g2
  refine g2.congr' ?_
  filter_upwards [T.ev, VS] with n ⟨h1, h2, h3, h4', _⟩ k
  have S0 : 0 < S n := S_pos h1 h2 h3 h4'
  have V0 : 0 < V n := lt_of_lt_of_le (mul_pos hc S0) k
  have rn : r n = 1 / √(V n / S n) := ite_eq_left ((le_div_iff₀ S0).2 k)
  have q0 : 0 < V n / S n := div_pos V0 S0
  have lin : ∀ σ, Phi (J n) (a n) (fun x => r n * h n x) σ = r n * Phi (J n) (a n) (h n) σ := fun σ => by
    have := Phi_add (J := J n) h1 h2 (ab n) (ab n) (r n) 0 σ
    simpa only [zero_mul, add_zero] using this
  have x1 : (∫ σ, Phi (J n) (a n) (fun x => r n * h n x) σ ^ 2 ∂(μ n : Measure Conf)) / S n = 1 := by
    simp only [lin, mul_pow]
    rw [integral_const_mul]
    change r n ^ 2 * V n / S n = 1
    rw [rn, div_pow, one_pow, Real.sq_sqrt q0.le]
    field_simp
  have x2 : ∀ σ, Phi (J n) (a n) (fun x => r n * h n x) σ / √(S n) = Phi (J n) (a n) (h n) σ / √(V n) := fun σ => by
    have : √(V n / S n) * √(S n) = √(V n) := by rw [← Real.sqrt_mul q0.le, div_mul_cancel₀ _ S0.ne']
    rw [lin, rn, ← this]
    have := (Real.sqrt_pos.2 q0).ne'
    have := (Real.sqrt_pos.2 S0).ne'
    field_simp
  change ∫ σ, Complex.exp ((u * (Phi (J n) (a n) (fun x => r n * h n x) σ / √(S n)) : ℝ) * Complex.I) ∂(μ n : Measure Conf)
    - (Real.exp (-((∫ σ, Phi (J n) (a n) (fun x => r n * h n x) σ ^ 2 ∂(μ n : Measure Conf)) / S n) * u ^ 2 / 2) : ℂ) + _ = _
  rw [x1, sub_add_cancel]
  simp only [x2]
  rfl

/-! ### Convergence to the flat model -/

/-- The two-point function of the flat model is continuous from the right in the coupling, at `J`. -/
def RightCont (J : ℝ≥0) : Prop := ∀ v, Tendsto (fun J' => isG0 J' v) (𝓝[≥] J) (𝓝 (isG0 J v))

/-- `G` is at most the flat two-point function with a larger coupling. -/
lemma bond_upper {J J' : ℝ≥0} {t a : ℝ} (ht : 0 ≤ t) (hJ : (J : ℝ) * (1 + t * a ^ 2 / 2) ≤ J') (x y : Z4) : isG J t a x y ≤ isG J' 0 1 x y := by
  refine Spin.gInf_le (ising_law 1) (bond_nonneg ht) (fun u v => ?_) x y
  have J0 : (0 : ℝ) ≤ J := J.2
  have q := Om_pos a v
  have r : Om a u * Om a v ≤ 4 := (mul_le_mul (Om_two a u) (Om_two a v) q.le (by norm_num)).trans_eq (by norm_num)
  have s0 : 0 ≤ t * a ^ 2 / 8 := by positivity
  have k : t * a ^ 2 / 8 * (Om a u * Om a v) ≤ t * a ^ 2 / 2 := (mul_le_mul_of_nonneg_left r s0).trans_eq (by ring)
  unfold bond Spin.cpl
  gcongr ?_ + _
  split_ifs
  · refine (mul_le_mul_of_nonneg_left (by linarith) J0).trans (hJ.trans_eq (by ring))
  · exact le_rfl

/-- **The first half of `prop:flat`** for the Ising bond model at a fixed coupling `J`, from `t a² → 0` and `RightCont J`. -/
theorem flat_conv {J : ℝ≥0} (G0 : ∀ v, 0 < isG0 J v) (rc : RightCont J) (t0 : ∀ᶠ n in atTop, 0 ≤ t n) (ta : Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0))
    (ℓ : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ x y, nrm (x - y) ≤ ℓ → |(isG J (t n) (a n) x y).toReal / isG0 J (x - y) - 1| ≤ δ := by
  set J' : ℕ → ℝ≥0 := fun n => J * (1 + Real.toNNReal (t n * a n ^ 2 / 2)) with hJ'
  have lJ : Tendsto J' atTop (𝓝[≥] J) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
      show J ≤ J' n from le_mul_of_one_le_right zero_le (le_add_of_nonneg_right zero_le)⟩
    have := ((continuous_real_toNNReal.tendsto _).comp (ta.div_const 2)).const_add 1 |>.const_mul J
    simpa [hJ'] using this
  have ev : ∀ᶠ n in atTop, ∀ v ∈ zb ℓ, isG0 (J' n) v ≤ (1 + δ) * isG0 J v := (Finset.eventually_all _).2 fun v _ =>
    ((rc v).comp lJ).eventually (ge_mem_nhds (by have := G0 v; nlinarith))
  filter_upwards [ev, t0] with n hn hnt x y hxy
  have T := fun x y => ne_top_of_le_ne_top ENNReal.one_ne_top (isG_le_one (J := J) (a := a n) hnt x y)
  have g := G0 (x - y)
  have lo : isG0 J (x - y) ≤ (isG J (t n) (a n) x y).toReal := by
    have k := ENNReal.toReal_mono (T _ _) (bond_griff hnt x y)
    unfold flat at k
    rwa [ENNReal.toReal_ofReal g.le] at k
  have up : (isG J (t n) (a n) x y).toReal ≤ isG0 (J' n) (x - y) := by
    have b := bond_upper (J := J) (J' := J' n) (a := a n) hnt (le_of_eq (by
      simp only [hJ']; push_cast; rw [Real.coe_toNNReal _ (by positivity)])) x y
    have k := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (isG_le_one le_rfl _ _)) b
    rwa [← isG_shift] at k
  have h1 : 1 ≤ (isG J (t n) (a n) x y).toReal / isG0 J (x - y) := (one_le_div g).2 lo
  have h2 : (isG J (t n) (a n) x y).toReal / isG0 J (x - y) ≤ 1 + δ := (div_le_iff₀ g).2 (up.trans (hn _ (mem_zb.2 hxy)))
  rw [abs_of_nonneg (by linarith)]; linarith

/-- **`W/S² → 0` at a fixed coupling `J`**, from (R), (C1) to (C6), `RightCont J` and `t a² → 0`.  With `ising_vec`, `ising_tight`, `ising_total_law` and
`ising_b` this gives the consequences (a) and (b). -/
theorem ising_triv' (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) {J : ℝ≥0} (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, IsingInp C₁ c₂ c₄ P c₀ c₅ c₆ Sig (a n) J (t n)) (rc : RightCont J) (ta : Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0)) :
    Triv a t fun _ => J := by
  obtain ⟨n, hn⟩ := h.exists
  exact ising_triv C0 c0 h4 h6 ha h fun ℓ δ hδ => flat_conv (hn.inp c0).G0 rc (h.mono fun _ k => k.t0) ta ℓ hδ

end DSTriviality.Current
