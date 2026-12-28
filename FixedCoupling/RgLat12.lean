import FixedCoupling.RgLat11

/-!
# Newman's inequality, the tail, the gap (Section `sec:tail` of
`small_coupling_revised.tex`)

`Rg.lat_subG P s` is the HYPOTHESIS `⟨e^(ty)⟩ ≤ e^(t² s/2)` for all `t` (in the text Newman's inequality,
from the Lee-Yang property).
* `Rg.lat_tail` : (tail), first half, `P(|y| > R) ≤ 2 e^(-R²/(2s))`.
* `Rg.lat_four` : (tail), second half, `⟨y⁴⟩ ≤ 3 s²` when `s = ⟨y²⟩`.
* `Rg.lat_tail_mom` : with `s_n` bounded and `R_n → ∞` the tail hypotheses of `Rg.lat_final` hold.
* `Rg.lat_gap` : `⟨y² 1_(|y| ≤ R)⟩ ≤ C` implies `⟨y²⟩ ≤ 2C` or `⟨y²⟩ > R²/(2 log 24)`. (The text has the
  second alternative with a further factor `1/log(1/g)`, which is weaker and suffices.)
* `Rg.lat_gap_path` : (sy): along a path on which `⟨y²⟩` is continuous and which starts below `2C`,
  `⟨y²⟩ ≤ 2C` everywhere.
* `Rg.lat_final_newman` : `Rg.lat_final` with the tail hypotheses replaced by Newman's inequality.
The claims about `c(κ)` after (ckappa) are in `RgLat13`.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open DSTriviality DSTriviality.PhiFour

namespace Rg

/-- Newman's inequality with the constant `s`. -/
def lat_subG (P : Measure ℝ) (s : ℝ) : Prop :=
  ∀ t : ℝ, Integrable (fun y : ℝ => Real.exp (t * y)) P ∧ ∫ y, Real.exp (t * y) ∂P ≤ Real.exp (t ^ 2 * s / 2)

theorem lat_tail {P : Measure ℝ} [IsProbabilityMeasure P] {s : ℝ} (h : lat_subG P s) (s0 : 0 < s) {R : ℝ}
    (hR : 0 ≤ R) : P.real {y | R < |y|} ≤ 2 * Real.exp (-(R ^ 2 / (2 * s))) := by
  have t0 : 0 ≤ R / s := by positivity
  have e : Real.exp (-(R / s) * R) * Real.exp ((R / s) ^ 2 * s / 2) = Real.exp (-(R ^ 2 / (2 * s))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have h1 : P.real {y : ℝ | R ≤ id y} ≤ Real.exp (-(R ^ 2 / (2 * s))) := by
    refine (measure_ge_le_exp_mul_mgf (X := id) (μ := P) R t0 (h _).1).trans ?_
    rw [← e]
    exact mul_le_mul_of_nonneg_left (h _).2 (Real.exp_pos _).le
  have h2 : P.real {y : ℝ | id y ≤ -R} ≤ Real.exp (-(R ^ 2 / (2 * s))) := by
    refine (measure_le_le_exp_mul_mgf (X := id) (μ := P) (-R) (t := -(R / s)) (by linarith) (h _).1).trans ?_
    rw [← e]
    have := (h (-(R / s))).2
    rw [neg_sq] at this
    have e2 : -(-(R / s)) * -R = -(R / s) * R := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  have sub : {y : ℝ | R < |y|} ⊆ {y : ℝ | R ≤ id y} ∪ {y : ℝ | id y ≤ -R} := fun y hy => by
    have hy : R < |y| := hy
    rcases lt_abs.1 hy with k | k
    · exact Or.inl k.le
    · exact Or.inr (show y ≤ -R by linarith)
  calc _ ≤ P.real ({y : ℝ | R ≤ id y} ∪ {y : ℝ | id y ≤ -R}) := measureReal_mono sub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

theorem lat_abs_pow_le (j : ℕ) (y : ℝ) :
    |y| ^ j ≤ j.factorial * (Real.exp (1 * y) + Real.exp (-1 * y)) := by
  have h := (gr_pow j).2.2 y
  rw [abs_pow] at h
  exact h

/-- All moments, with a bound. -/
theorem lat_mom {P : Measure ℝ} {s : ℝ} (h : lat_subG P s) (j : ℕ) :
    Integrable (fun y : ℝ => |y| ^ j) P ∧ ∫ y, |y| ^ j ∂P ≤ j.factorial * (2 * Real.exp (s / 2)) := by
  have i := ((h 1).1.add (h (-1)).1).const_mul (j.factorial : ℝ)
  have ij : Integrable (fun y : ℝ => |y| ^ j) P :=
    i.mono' (by fun_prop) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact lat_abs_pow_le j y)
  refine ⟨ij, (integral_mono ij i fun y => lat_abs_pow_le j y).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (h 1).1 (h (-1)).1]
  have a := (h 1).2
  have b := (h (-1)).2
  norm_num at a b ⊢
  gcongr
  linarith

theorem lat_cosh_ge (x : ℝ) : 2 + x ^ 2 + x ^ 4 / 12 ≤ Real.exp x + Real.exp (-x) := by
  have h := Real.hasSum_cosh x
  have := sum_le_hasSum (Finset.range 3) (fun n _ => by
    have : 0 ≤ x ^ (2 * n) := by rw [pow_mul]; positivity
    positivity) h
  rw [Real.cosh_eq] at this
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith

/-- `⟨y⁴⟩ ≤ 3 ⟨y²⟩²`. -/
theorem lat_four {P : Measure ℝ} [IsProbabilityMeasure P] (h : lat_subG P (∫ y, y ^ 2 ∂P)) :
    ∫ y, y ^ 4 ∂P ≤ 3 * (∫ y, y ^ 2 ∂P) ^ 2 := by
  set s := ∫ y, y ^ 2 ∂P with hs
  have s0 : 0 ≤ s := integral_nonneg fun y => sq_nonneg y
  have i2 : Integrable (fun y : ℝ => y ^ 2) P := by simpa using (lat_mom h 2).1
  have i4 : Integrable (fun y : ℝ => y ^ 4) P := by
    refine (lat_mom h 4).1.congr (ae_of_all _ fun y => ?_)
    dsimp only; rw [← abs_pow, abs_of_nonneg (by positivity)]
  have key : ∀ t : ℝ, 0 < t → t ^ 2 * s ≤ 2 → ∫ y, y ^ 4 ∂P ≤ 3 * s ^ 2 + 3 * s ^ 3 * t ^ 2 := by
    intro t t0 ht
    have a1 : 2 + t ^ 2 * s + t ^ 4 / 12 * ∫ y, y ^ 4 ∂P ≤ 2 * Real.exp (t ^ 2 * s / 2) := by
      have l : ∫ y, ((2 + t ^ 2 * y ^ 2) + t ^ 4 / 12 * y ^ 4) ∂P = 2 + t ^ 2 * s + t ^ 4 / 12 * ∫ y, y ^ 4 ∂P := by
        have j1 : Integrable (fun y : ℝ => 2 + t ^ 2 * y ^ 2) P := (integrable_const _).add (i2.const_mul _)
        rw [integral_add j1 (i4.const_mul _), integral_add (integrable_const _) (i2.const_mul _),
          integral_const_mul, integral_const_mul]
        simp [hs]
      rw [← l]
      refine (integral_mono (((integrable_const _).add (i2.const_mul _)).add (i4.const_mul _))
        ((h t).1.add (h (-t)).1) fun y => ?_).trans ?_
      · simp only [Pi.add_apply]
        have := lat_cosh_ge (t * y)
        rw [neg_mul]
        nlinarith
      · simp only [Pi.add_apply]
        rw [integral_add (h t).1 (h (-t)).1]
        have a := (h t).2
        have b := (h (-t)).2
        rw [neg_sq] at b
        linarith
    set x := t ^ 2 * s / 2 with hx
    have x0 : 0 ≤ x := by positivity
    have x1 : x ≤ 1 := by rw [hx]; linarith
    have a2 : Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 := by
      have := Real.exp_bound' x0 x1 (n := 3) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      have : 0 ≤ x ^ 3 := by positivity
      linarith
    have a3 : t ^ 4 * (∫ y, y ^ 4 ∂P) ≤ t ^ 4 * (3 * s ^ 2 + 3 * s ^ 3 * t ^ 2) := by
      have e1 : x ^ 2 = t ^ 4 * s ^ 2 / 4 := by rw [hx]; ring
      have e2 : x ^ 3 = t ^ 6 * s ^ 3 / 8 := by rw [hx]; ring
      have e3 : t ^ 2 * s = 2 * x := by rw [hx]; ring
      rw [e3] at a1
      rw [e1, e2] at a2
      have e4 : t ^ 4 * (3 * s ^ 2 + 3 * s ^ 3 * t ^ 2) = 12 * (t ^ 4 * s ^ 2 / 4 + 2 * (t ^ 6 * s ^ 3 / 8)) := by ring
      rw [e4]; linarith
    exact le_of_mul_le_mul_left a3 (by positivity)
  have lim : Tendsto (fun t : ℝ => 3 * s ^ 2 + 3 * s ^ 3 * t ^ 2) (𝓝[>] 0) (𝓝 (3 * s ^ 2)) := by
    have : ContinuousAt (fun t : ℝ => 3 * s ^ 2 + 3 * s ^ 3 * t ^ 2) 0 := by fun_prop
    have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine ge_of_tendsto lim ?_
  have small : ∀ᶠ t : ℝ in 𝓝 0, t ^ 2 * s < 2 := by
    have : ContinuousAt (fun t : ℝ => t ^ 2 * s) 0 := by fun_prop
    exact this.eventually_lt_const (by norm_num)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds small] with t t0 ht
  exact key t t0 ht.le

/-- The tail hypotheses of `Rg.lat_final`. -/
theorem lat_tail_mom {P : ℕ → Measure ℝ} {R s : ℕ → ℝ} {S : ℝ} (hR : Tendsto R atTop atTop)
    (h : ∀ n, lat_subG (P n) (s n)) (hs : ∀ n, s n ≤ S) :
    (∀ n, ∀ k : ℕ, Integrable (fun y : ℝ => y ^ (2 * k)) (P n)) ∧
      ∀ k : ℕ, Tendsto (fun n => ∫ y in (lat_I (R n))ᶜ, y ^ (2 * k) ∂(P n)) atTop (𝓝 0) := by
  have im : ∀ n, ∀ k : ℕ, Integrable (fun y : ℝ => y ^ (2 * k)) (P n) := fun n k => by
    refine (lat_mom (h n) (2 * k)).1.congr (ae_of_all _ fun y => ?_)
    dsimp only; rw [← abs_pow, lat_pow_abs]
  refine ⟨im, fun k => ?_⟩
  set K : ℝ := (2 * (k + 1)).factorial * (2 * Real.exp (S / 2)) with hK
  have u : Tendsto (fun n => K / R n ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hR)
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun y => by
    change 0 ≤ y ^ (2 * k); rw [pow_mul]; positivity) ?_ u
  filter_upwards [hR.eventually_gt_atTop 0] with n hn
  have b : ∫ y, y ^ (2 * (k + 1)) ∂(P n) ≤ K := by
    have := (lat_mom (h n) (2 * (k + 1))).2
    simp only [← abs_pow, lat_pow_abs] at this
    refine this.trans ?_
    have := hs n
    rw [hK]; gcongr
  rw [le_div_iff₀ (by positivity), ← integral_mul_const]
  have mI : MeasurableSet (lat_I (R n))ᶜ := measurableSet_Icc.compl
  refine (setIntegral_mono_on (g := fun y => y ^ (2 * (k + 1))) ((im n k).mul_const _).integrableOn
    (im n (k + 1)).integrableOn mI fun y hy => ?_).trans ?_
  · have hy : R n < |y| := by
      by_contra hc
      exact hy (abs_le.1 (not_lt.1 hc))
    have : R n ^ 2 ≤ y ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ hn.le hy.le 2
    have e : y ^ (2 * (k + 1)) = y ^ (2 * k) * y ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left this (by rw [pow_mul]; positivity)
  · exact (setIntegral_le_integral (im n (k + 1)) (ae_of_all _ fun y => by
      change 0 ≤ y ^ (2 * (k + 1)); rw [pow_mul]; positivity)).trans b

/-- **The gap.** -/
theorem lat_gap {P : Measure ℝ} [IsProbabilityMeasure P] (h : lat_subG P (∫ y, y ^ 2 ∂P)) {R C : ℝ} (hR : 0 < R)
    (hC : ∫ y in lat_I R, y ^ 2 ∂P ≤ C) :
    ∫ y, y ^ 2 ∂P ≤ 2 * C ∨ R ^ 2 / (2 * Real.log 24) < ∫ y, y ^ 2 ∂P := by
  set s := ∫ y, y ^ 2 ∂P with hs
  have l24 : 0 < Real.log 24 := Real.log_pos (by norm_num)
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have i2 : Integrable (fun y : ℝ => y ^ 2) P := by simpa using (lat_mom h 2).1
  have i4 : Integrable (fun y : ℝ => y ^ 4) P := by
    refine (lat_mom h 4).1.congr (ae_of_all _ fun y => ?_)
    dsimp only; rw [← abs_pow, abs_of_nonneg (by positivity)]
  have C0 : 0 ≤ C := (integral_nonneg fun y => sq_nonneg y).trans hC
  have s0 : 0 < s := by linarith
  have mI : MeasurableSet (lat_I R) := measurableSet_Icc
  have spl := integral_add_compl mI i2
  -- the tail part
  set p := P.real {y | R < |y|} with hp
  have ec : (lat_I R)ᶜ = {y | R < |y|} := by
    ext y; simp only [mem_compl_iff, mem_Icc, mem_ofPred_eq, ← abs_le, not_le]
  have ps : p ≤ 1 / 12 := by
    refine (lat_tail h s0 hR.le).trans ?_
    have a : Real.log 24 ≤ R ^ 2 / (2 * s) := by
      rw [le_div_iff₀ (by positivity)] at h2
      rw [le_div_iff₀ (by positivity)]; linarith
    have := Real.exp_le_exp.2 (neg_le_neg a)
    rw [Real.exp_neg (Real.log 24), Real.exp_log (by norm_num)] at this
    norm_num at this ⊢; linarith
  -- Schwarz by completing the square: `y² ≤ (y⁴/(6 s) + 6 s)/2`
  have tl : ∫ y in (lat_I R)ᶜ, y ^ 2 ∂P ≤ s / 2 := by
    have b1 : ∫ y in (lat_I R)ᶜ, y ^ 2 ∂P ≤ ∫ y in (lat_I R)ᶜ, (1 / (12 * s) * y ^ 4 + 3 * s) ∂P := by
      refine setIntegral_mono i2.integrableOn
        ((i4.const_mul _).add (integrable_const _)).integrableOn fun y => ?_
      dsimp only
      have e : 1 / (12 * s) * y ^ 4 + 3 * s - y ^ 2 = (y ^ 2 - 6 * s) ^ 2 / (12 * s) := by field_simp; ring
      have : 0 ≤ (y ^ 2 - 6 * s) ^ 2 / (12 * s) := by positivity
      linarith
    have b2 : ∫ y in (lat_I R)ᶜ, (1 / (12 * s) * y ^ 4 + 3 * s) ∂P ≤ 1 / (12 * s) * (3 * s ^ 2) + 3 * s * p := by
      rw [integral_add (i4.const_mul _).integrableOn (integrable_const _), integral_const_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (le_of_eq ?_)
      · exact (setIntegral_le_integral i4 (ae_of_all _ fun y => by change 0 ≤ y ^ 4; positivity)).trans (lat_four h)
      · rw [integral_const, ec, smul_eq_mul, measureReal_restrict_apply_univ]; ring
    have b3 : 1 / (12 * s) * (3 * s ^ 2) = s / 4 := by field_simp; norm_num
    have b4 : 3 * s * p ≤ 3 * s * (1 / 12) := by gcongr
    linarith
  linarith

/-- **(sy).** `s(z) = ⟨y²⟩` along the path. -/
theorem lat_gap_path {P : ℝ → Measure ℝ} [∀ z, IsProbabilityMeasure (P z)] {T R C : ℝ} (hR : 0 < R)
    (h : ∀ z ∈ Icc 0 T, lat_subG (P z) (∫ y, y ^ 2 ∂(P z)))
    (hc : ContinuousOn (fun z => ∫ y, y ^ 2 ∂(P z)) (Icc 0 T))
    (hC : ∀ z ∈ Icc 0 T, ∫ y in lat_I R, y ^ 2 ∂(P z) ≤ C) (hgap : 2 * C < R ^ 2 / (2 * Real.log 24))
    (h0 : ∫ y, y ^ 2 ∂(P 0) ≤ 2 * C) : ∀ z ∈ Icc 0 T, ∫ y, y ^ 2 ∂(P z) ≤ 2 * C := by
  intro z hz
  by_contra hcon
  push Not at hcon
  have hz' := (lat_gap (h z hz) hR (hC z hz)).resolve_left (not_le.2 hcon)
  set m := (2 * C + R ^ 2 / (2 * Real.log 24)) / 2 with hm
  have cz : ContinuousOn (fun z => ∫ y, y ^ 2 ∂(P z)) (Icc 0 z) := hc.mono (Icc_subset_Icc le_rfl hz.2)
  obtain ⟨x, hx, ex⟩ := intermediate_value_Icc hz.1 cz (show m ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  have hx' : x ∈ Icc 0 T := ⟨hx.1, hx.2.trans hz.2⟩
  dsimp only at ex
  rcases lat_gap (h x hx') hR (hC x hx') with k | k
  · linarith
  · linarith

/-- `Rg.lat_final` with Newman's inequality in place of the tail hypotheses. -/
theorem lat_final_newman {P : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (P n)] {R Z v b ε s : ℕ → ℝ}
    {J e : ℕ → ℝ → ℝ} {V c S : ℝ} (hV : 0 < V)
    (hR : Tendsto R atTop atTop) (hv : Tendsto v atTop (𝓝 V)) (hb : Tendsto b atTop (𝓝 c))
    (hε : Tendsto ε atTop (𝓝 0)) (Z0 : ∀ n, 0 ≤ Z n)
    (mJ : ∀ n, Measurable (J n)) (me : ∀ n, Measurable (e n)) (J0 : ∀ n y, 0 < J n y)
    (hJ : ∀ n, ∀ y ∈ lat_I (R n), |Real.log (J n y) - Real.log (J n 0)| ≤ ε n * (1 + y ^ 4))
    (he : ∀ n, ∀ y ∈ lat_I (R n), |e n y| ≤ ε n) (he1 : ∀ n, ε n ≤ 1)
    (hP : ∀ n, (P n).restrict (lat_I (R n)) = (volume.restrict (lat_I (R n))).withDensity fun y =>
      ENNReal.ofReal (Z n * (Real.exp (-(v n * (y ^ 4 / 4)) - b n * (y ^ 2 / 2)) * J n y * (1 + e n y))))
    (hN : ∀ n, lat_subG (P n) (s n)) (hs : ∀ n, s n ≤ S)
    {f : ℝ → ℝ} (mf : Measurable f) {C : ℝ} {k : ℕ} (hf : ∀ y, |f y| ≤ C * (1 + y ^ (2 * k))) :
    Tendsto (fun n => ∫ y, f y ∂(P n)) atTop (𝓝 (qav V c f)) :=
  lat_final hV hR hv hb hε Z0 mJ me J0 hJ he he1 hP (lat_tail_mom hR hN hs).1 (lat_tail_mom hR hN hs).2 mf hf

end Rg
