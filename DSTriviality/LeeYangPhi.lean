import DSTriviality.LeeYang
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Newman's inequalities for lattice `φ⁴`

For `S = ∑ c_i φ_i`, `c_i > 0`, in a ferromagnetic lattice `φ⁴` model with even weight, with `s = ⟨S²⟩`, `u = 3s² - ⟨S⁴⟩` and
`k = ⟨S⁶⟩ - 15 s ⟨S⁴⟩ + 30 s³`:

  `s z²/2 - u z⁴/24 ≤ log ⟨exp(zS)⟩ ≤ s z²/2 - u z⁴/24 + k z⁶/720`  for all real `z`   (`newman`).

The weight `exp(-λt⁴/4 - bt²/2)` is the limit of `(1 + t²/x)^N exp(-(N/x + b/2) t²)`, `x² = 2N/λ`, for which `Good.line` gives a finite product.
-/

open MeasureTheory Filter Topology Finset Asymptotics

set_option linter.unusedSectionVars false

namespace DSTriviality.LeeYang

open PhiFour

/-! ### Bounds for the logarithm -/

lemma nonneg_of_deriv {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hf : ∀ y, 0 ≤ y → HasDerivAt f (f' y) y) (h' : ∀ y, 0 ≤ y → 0 ≤ f' y) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ f y := by
  have m : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => by
      rw [(hf x (interior_subset hx)).deriv]; exact h' x (interior_subset hx)
  have := m (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
  rwa [h0] at this

lemma log_d (y : ℝ) (hy : 0 ≤ y) : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + y)) y := by
  simpa using ((hasDerivAt_id y).const_add 1).log (by simp only [id]; positivity)

lemma log_lo {y : ℝ} (hy : 0 ≤ y) : y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  have := nonneg_of_deriv (f := fun y => Real.log (1 + y) - (y - y ^ 2 / 2)) (f' := fun y => y ^ 2 / (1 + y)) (by simp) (fun y hy => by
    refine ((log_d y hy).sub ((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 2).div_const 2))).congr_deriv ?_
    have : 1 + y ≠ 0 := by positivity
    simp; field_simp; ring) (fun y hy => by positivity) hy
  linarith

lemma log_up {y : ℝ} (hy : 0 ≤ y) : Real.log (1 + y) ≤ y - y ^ 2 / 2 + y ^ 3 / 3 := by
  have := nonneg_of_deriv (f := fun y => (y - y ^ 2 / 2 + y ^ 3 / 3) - Real.log (1 + y)) (f' := fun y => y ^ 3 / (1 + y)) (by simp) (fun y hy => by
    refine ((((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 2).div_const 2)).add (((hasDerivAt_id y).pow 3).div_const 3)).sub (log_d y hy)).congr_deriv ?_
    have : 1 + y ≠ 0 := by positivity
    simp; field_simp; ring) (fun y hy => by positivity) hy
  linarith

lemma log_lo4 {y : ℝ} (hy : 0 ≤ y) : y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 ≤ Real.log (1 + y) := by
  have := nonneg_of_deriv (f := fun y => Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4)) (f' := fun y => y ^ 4 / (1 + y)) (by simp) (fun y hy => by
    refine ((log_d y hy).sub ((((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 2).div_const 2)).add (((hasDerivAt_id y).pow 3).div_const 3)).sub
      (((hasDerivAt_id y).pow 4).div_const 4))).congr_deriv ?_
    have : 1 + y ≠ 0 := by positivity
    simp; field_simp; ring) (fun y hy => by positivity) hy
  linarith

lemma log_dom {y : ℝ} (hy : 0 ≤ y) : Real.log (1 + y) - y ≤ -(y ^ 2 / (2 * (1 + y))) := by
  have := nonneg_of_deriv (f := fun y => (y - y ^ 2 / (2 * (1 + y))) - Real.log (1 + y)) (f' := fun y => y ^ 2 / (2 * (1 + y) ^ 2)) (by simp) (fun y hy => by
    have n : 1 + y ≠ 0 := by positivity
    have d2 : HasDerivAt (fun y : ℝ => 2 * (1 + y)) 2 y := by simpa using ((hasDerivAt_id y).const_add 1).const_mul 2
    refine (((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 2).div d2 (by positivity))).sub (log_d y hy)).congr_deriv ?_
    simp; field_simp; ring) (fun y hy => by positivity) hy
  linarith

/-! ### Finite products -/

/-- Bounds for `log M` of the form of a finite product. -/
structure Newm (M : ℝ → ℝ) (a b c d : ℝ) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  d0 : 0 ≤ d
  one : ∀ z, 1 ≤ M z
  lo : ∀ z, a * z ^ 2 - b * z ^ 4 ≤ Real.log (M z)
  lo4 : ∀ z, a * z ^ 2 - b * z ^ 4 + c * z ^ 6 - d * z ^ 8 ≤ Real.log (M z)
  up : ∀ z, Real.log (M z) ≤ a * z ^ 2 - b * z ^ 4 + c * z ^ 6
  up1 : ∀ z, Real.log (M z) ≤ a * z ^ 2

lemma Prod.newm {M : ℝ → ℝ} (hM : Prod M) : ∃ a b c d, Newm M a b c d ∧ a ≤ M 1 ^ 2 ∧ b ≤ a ^ 2 ∧ c ≤ 2 * a ^ 3 ∧ d ≤ 2 * a ^ 4 := by
  obtain ⟨γ, s, γ0, hs, h⟩ := hM
  -- sums over the zeros
  have key : ∀ s : Multiset ℝ, (∀ x ∈ s, 0 ≤ x) → ∃ X1 X2 X3 X4 : ℝ, 0 ≤ X1 ∧ 0 ≤ X2 ∧ 0 ≤ X3 ∧ 0 ≤ X4 ∧ X2 ≤ X1 ^ 2 ∧ X3 ≤ X1 ^ 3 ∧ X4 ≤ X1 ^ 4
      ∧ ∀ t, 0 ≤ t → 1 + X1 * t ≤ (s.map fun x => 1 + x * t).prod
        ∧ X1 * t - X2 * t ^ 2 / 2 ≤ Real.log (s.map fun x => 1 + x * t).prod
        ∧ X1 * t - X2 * t ^ 2 / 2 + X3 * t ^ 3 / 3 - X4 * t ^ 4 / 4 ≤ Real.log (s.map fun x => 1 + x * t).prod
        ∧ Real.log (s.map fun x => 1 + x * t).prod ≤ X1 * t - X2 * t ^ 2 / 2 + X3 * t ^ 3 / 3
        ∧ Real.log (s.map fun x => 1 + x * t).prod ≤ X1 * t := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; exact ⟨0, 0, 0, 0, by simp⟩
    | cons x s ih =>
      intro hs
      obtain ⟨X1, X2, X3, X4, p1, p2, p3, p4, q2, q3, q4, hX⟩ := ih fun y hy => hs y (Multiset.mem_cons_of_mem hy)
      have x0 := hs x (Multiset.mem_cons_self x s)
      refine ⟨X1 + x, X2 + x ^ 2, X3 + x ^ 3, X4 + x ^ 4, by positivity, by positivity, by positivity, by positivity, ?_, ?_, ?_, fun t ht => ?_⟩
      · have : 0 ≤ 2 * X1 * x := by positivity
        linarith [show (X1 + x) ^ 2 = X1 ^ 2 + 2 * X1 * x + x ^ 2 by ring]
      · have : 0 ≤ 3 * X1 ^ 2 * x + 3 * X1 * x ^ 2 := by positivity
        linarith [show (X1 + x) ^ 3 = X1 ^ 3 + (3 * X1 ^ 2 * x + 3 * X1 * x ^ 2) + x ^ 3 by ring]
      · have : 0 ≤ 4 * X1 ^ 3 * x + 6 * X1 ^ 2 * x ^ 2 + 4 * X1 * x ^ 3 := by positivity
        linarith [show (X1 + x) ^ 4 = X1 ^ 4 + (4 * X1 ^ 3 * x + 6 * X1 ^ 2 * x ^ 2 + 4 * X1 * x ^ 3) + x ^ 4 by ring]
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hX t ht
        have xt : 0 ≤ x * t := mul_nonneg x0 ht
        have P0 : 0 < (s.map fun x => 1 + x * t).prod := by have : 0 ≤ X1 * t := by positivity
                                                            linarith
        rw [Multiset.map_cons, Multiset.prod_cons, Real.log_mul (by positivity) P0.ne']
        have l1 := log_lo xt
        have l2 := log_lo4 xt
        have l3 := log_up xt
        have l4 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x * t)
        simp only [mul_pow] at l1 l2 l3
        refine ⟨?_, by linarith, by linarith, by linarith, by linarith⟩
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + x * t)
        have : 0 ≤ x * t * (X1 * t) := by positivity
        linarith
  obtain ⟨X1, X2, X3, X4, p1, p2, p3, p4, q2, q3, q4, hX⟩ := key s hs
  have L : ∀ z, Real.log (M z) = γ * z ^ 2 + 1 / 2 * Real.log (s.map fun x => 1 + x * z ^ 2).prod := fun z => by
    obtain ⟨m0, e⟩ := h z
    have P0 : 0 < (s.map fun x => 1 + x * z ^ 2).prod := by
      have := (hX (z ^ 2) (sq_nonneg z)).1
      have : 0 ≤ X1 * z ^ 2 := by positivity
      linarith
    have := congrArg Real.log e
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' P0.ne', Real.log_exp] at this
    push_cast at this; linarith
  have sq1 : ∀ z, 1 + 2 * (γ + X1 / 2) * z ^ 2 ≤ M z ^ 2 := fun z => by
    rw [(h z).2]
    have h1 := (hX (z ^ 2) (sq_nonneg z)).1
    have h2 := Real.add_one_le_exp (2 * γ * z ^ 2)
    have h3 : 0 ≤ X1 * z ^ 2 := by positivity
    have h4 : 0 ≤ 2 * γ * z ^ 2 := by positivity
    have := mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le
    have : 0 ≤ 2 * γ * z ^ 2 * (X1 * z ^ 2) := by positivity
    linarith
  refine ⟨γ + X1 / 2, X2 / 4, X3 / 6, X4 / 8, ⟨by positivity, by positivity, by positivity, by positivity, fun z => ?_, fun z => ?_, fun z => ?_,
    fun z => ?_, fun z => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have := sq1 z
    have : 0 ≤ 2 * (γ + X1 / 2) * z ^ 2 := by positivity
    nlinarith [(h z).1]
  · have := (hX (z ^ 2) (sq_nonneg z)).2.1
    rw [L]; linarith [show (z ^ 2) ^ 2 = z ^ 4 by ring, show X2 * (z ^ 2) ^ 2 = X2 * z ^ 4 by ring]
  · have := (hX (z ^ 2) (sq_nonneg z)).2.2.1
    rw [L]; linarith [show X2 * (z ^ 2) ^ 2 = X2 * z ^ 4 by ring, show X3 * (z ^ 2) ^ 3 = X3 * z ^ 6 by ring, show X4 * (z ^ 2) ^ 4 = X4 * z ^ 8 by ring]
  · have := (hX (z ^ 2) (sq_nonneg z)).2.2.2.1
    rw [L]; linarith [show X2 * (z ^ 2) ^ 2 = X2 * z ^ 4 by ring, show X3 * (z ^ 2) ^ 3 = X3 * z ^ 6 by ring]
  · have := (hX (z ^ 2) (sq_nonneg z)).2.2.2.2
    rw [L]; linarith
  · have := sq1 1; norm_num at this; linarith
  · have : X1 ^ 2 ≤ (2 * (γ + X1 / 2)) ^ 2 := by gcongr; linarith
    linarith [show (2 * (γ + X1 / 2)) ^ 2 = 4 * (γ + X1 / 2) ^ 2 by ring]
  · have : X1 ^ 3 ≤ (2 * (γ + X1 / 2)) ^ 3 := by gcongr; linarith
    have : 0 ≤ (γ + X1 / 2) ^ 3 := by positivity
    linarith [show (2 * (γ + X1 / 2)) ^ 3 = 8 * (γ + X1 / 2) ^ 3 by ring]
  · have : X1 ^ 4 ≤ (2 * (γ + X1 / 2)) ^ 4 := by gcongr; linarith
    linarith [show (2 * (γ + X1 / 2)) ^ 4 = 16 * (γ + X1 / 2) ^ 4 by ring]

/-- The bounds pass to pointwise limits. -/
lemma newm_lim {M : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hM : ∀ᶠ N in atTop, Prod (M N)) (hF : ∀ z, Tendsto (fun N => M N z) atTop (𝓝 (F z))) :
    ∃ a b c d, Newm F a b c d := by
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hM.and ((hF 1).eventually_le_const (lt_add_one (F 1))))
  have ex : ∀ n, ∃ v : ℝ × ℝ × ℝ × ℝ, Newm (M (N0 + n)) v.1 v.2.1 v.2.2.1 v.2.2.2 ∧ v.1 ≤ M (N0 + n) 1 ^ 2 ∧ v.2.1 ≤ v.1 ^ 2
      ∧ v.2.2.1 ≤ 2 * v.1 ^ 3 ∧ v.2.2.2 ≤ 2 * v.1 ^ 4 := fun n => by
    obtain ⟨a, b, c, d, h⟩ := (hN0 _ (Nat.le_add_right N0 n)).1.newm
    exact ⟨(a, b, c, d), h⟩
  choose v hv using ex
  set R := (F 1 + 1) ^ 2 with hR
  have R0 : 0 ≤ R := sq_nonneg _
  have aR : ∀ n, (v n).1 ≤ R := fun n => by
    refine (hv n).2.1.trans ?_
    have h1 := (hN0 _ (Nat.le_add_right N0 n)).2
    have h2 := (hv n).1.one 1
    exact pow_le_pow_left₀ (by linarith) h1 2
  have mem : ∀ n, v n ∈ Set.Icc (0:ℝ) R ×ˢ (Set.Icc (0:ℝ) (R ^ 2) ×ˢ (Set.Icc (0:ℝ) (2 * R ^ 3) ×ˢ Set.Icc (0:ℝ) (2 * R ^ 4))) := fun n => by
    obtain ⟨h, -, h2, h3, h4⟩ := hv n
    have a0 := h.a0
    have a1 := aR n
    exact ⟨⟨a0, a1⟩, ⟨h.b0, h2.trans (by gcongr)⟩, ⟨h.c0, h3.trans (by gcongr)⟩, ⟨h.d0, h4.trans (by gcongr)⟩⟩
  obtain ⟨w, ⟨w1, w2, w3, w4⟩, φ, hφ, hw⟩ := (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).tendsto_subseq mem
  have t1 : Tendsto (fun n => (v (φ n)).1) atTop (𝓝 w.1) := (continuous_fst.tendsto _).comp hw
  have t2 : Tendsto (fun n => (v (φ n)).2.1) atTop (𝓝 w.2.1) := ((continuous_fst.comp continuous_snd).tendsto _).comp hw
  have t3 : Tendsto (fun n => (v (φ n)).2.2.1) atTop (𝓝 w.2.2.1) := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hw
  have t4 : Tendsto (fun n => (v (φ n)).2.2.2) atTop (𝓝 w.2.2.2) := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hw
  have hF' : ∀ z, Tendsto (fun n => M (N0 + φ n) z) atTop (𝓝 (F z)) := fun z =>
    (hF z).comp (tendsto_atTop_mono (fun n => Nat.le_add_left _ _) hφ.tendsto_atTop)
  have F1 : ∀ z, 1 ≤ F z := fun z => ge_of_tendsto' (hF' z) fun n => (hv (φ n)).1.one z
  have lF : ∀ z, Tendsto (fun n => Real.log (M (N0 + φ n) z)) atTop (𝓝 (Real.log (F z))) := fun z =>
    (Real.continuousAt_log (by linarith [F1 z])).tendsto.comp (hF' z)
  refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2, w1.1, w2.1, w3.1, w4.1, F1, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · exact le_of_tendsto_of_tendsto' ((t1.mul_const _).sub (t2.mul_const _)) (lF z) fun n => (hv (φ n)).1.lo z
  · exact le_of_tendsto_of_tendsto' ((((t1.mul_const _).sub (t2.mul_const _)).add (t3.mul_const _)).sub (t4.mul_const _)) (lF z)
      fun n => (hv (φ n)).1.lo4 z
  · exact le_of_tendsto_of_tendsto' (lF z) (((t1.mul_const _).sub (t2.mul_const _)).add (t3.mul_const _)) fun n => (hv (φ n)).1.up z
  · exact le_of_tendsto_of_tendsto' (lF z) (t1.mul_const _) fun n => (hv (φ n)).1.up1 z

/-! ### Identification of the coefficients -/

lemma poly_zero {p q r K ε : ℝ} (hε : 0 < ε) (h : ∀ t, 0 < t → t < ε → |p * t + q * t ^ 2 + r * t ^ 3| ≤ K * t ^ 4) : p = 0 ∧ q = 0 ∧ r = 0 := by
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < ε := (eventually_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε))
  have lim : ∀ (f g : ℝ → ℝ), Continuous f → Continuous g → g 0 = 0 → (∀ t, 0 < t → t < ε → |f t| ≤ g t) → f 0 = 0 := fun f g cf cg g0 hfg => by
    have a1 : Tendsto (fun t => |f t|) (𝓝[>] 0) (𝓝 |f 0|) := (cf.abs.tendsto 0).mono_left nhdsWithin_le_nhds
    have a2 : Tendsto g (𝓝[>] 0) (𝓝 0) := by have := (cg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)); rwa [g0] at this
    have := le_of_tendsto_of_tendsto a1 a2 (ev.mono fun t ht => hfg t ht.1 ht.2)
    exact abs_nonpos_iff.1 this
  have h1 : p = 0 := by
    have := lim (fun t => p + q * t + r * t ^ 2) (fun t => K * t ^ 3) (by fun_prop) (by fun_prop) (by simp) fun t t0 tε => by
      have := h t t0 tε
      rw [show p * t + q * t ^ 2 + r * t ^ 3 = (p + q * t + r * t ^ 2) * t by ring, abs_mul, abs_of_pos t0] at this
      exact le_of_mul_le_mul_right (this.trans_eq (by ring)) t0
    simpa using this
  subst h1
  have h2 : q = 0 := by
    have := lim (fun t => q + r * t) (fun t => K * t ^ 2) (by fun_prop) (by fun_prop) (by simp) fun t t0 tε => by
      have := h t t0 tε
      rw [show 0 * t + q * t ^ 2 + r * t ^ 3 = (q + r * t) * t ^ 2 by ring, abs_mul, abs_of_pos (pow_pos t0 2)] at this
      exact le_of_mul_le_mul_right (this.trans_eq (by ring)) (pow_pos t0 2)
    simpa using this
  subst h2
  refine ⟨rfl, rfl, ?_⟩
  have := lim (fun _ => r) (fun t => K * t) (by fun_prop) (by fun_prop) (by simp) fun t t0 tε => by
    have := h t t0 tε
    rw [show 0 * t + 0 * t ^ 2 + r * t ^ 3 = r * t ^ 3 by ring, abs_mul, abs_of_pos (pow_pos t0 3)] at this
    exact le_of_mul_le_mul_right (this.trans_eq (by ring)) (pow_pos t0 3)
  simpa using this

/-- Comparison of `log M = a z² - b z⁴ + c z⁶ + O(z⁸)` with `M = 1 + A z² + B z⁴ + C z⁶ + O(z⁸)`. -/
lemma Newm.match {M : ℝ → ℝ} {a b c d A B C K : ℝ} (h : Newm M a b c d) (hK : ∀ z, |z| ≤ 1 → |M z - (1 + A * z ^ 2 + B * z ^ 4 + C * z ^ 6)| ≤ K * z ^ 8) :
    a = A ∧ -b = B - A ^ 2 / 2 ∧ c = C - A * B + A ^ 3 / 3 := by
  set p : ℝ → ℝ := fun z => a * z ^ 2 - b * z ^ 4 + c * z ^ 6 with hp
  set L : ℝ → ℝ := fun z => Real.log (M z) with hL
  have e8 : (fun z => L z - p z) =O[𝓝 0] fun z : ℝ => z ^ 8 := IsBigO.of_bound d (.of_forall fun z => by
    have h1 := h.lo4 z
    have h2 := h.up z
    have h3 : 0 ≤ z ^ 8 := by positivity
    have := mul_nonneg h.d0 h3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h3, abs_le]
    simp only [hp, hL]; constructor <;> linarith)
  have pw : ∀ (f : ℝ → ℝ), Continuous f → f =O[𝓝 0] fun _ => (1:ℝ) := fun f hf => (hf.tendsto 0).isBigO_one ℝ
  have z1 : ∀ n, (fun z : ℝ => z ^ n) =O[𝓝 0] fun _ => (1:ℝ) := fun n => pw _ (by fun_prop)
  have p2 : p =O[𝓝 0] fun z => z ^ 2 := by
    have := (isBigO_refl (fun z : ℝ => z ^ 2) (𝓝 0)).mul (pw (fun z => a - b * z ^ 2 + c * z ^ 4) (by fun_prop))
    refine this.congr (fun z => ?_) fun z => ?_
    · simp only [hp]; ring
    · ring
  have L2 : L =O[𝓝 0] fun z => z ^ 2 := by
    have a1 : (fun z => L z - p z) =O[𝓝 0] fun z : ℝ => z ^ 2 := e8.trans (by
      have := (isBigO_refl (fun z : ℝ => z ^ 2) (𝓝 0)).mul (z1 6)
      exact this.congr (fun z => by ring) fun z => by ring)
    exact (a1.add p2).congr_left fun z => by ring
  have L0 : Tendsto L (𝓝 0) (𝓝 0) := L2.trans_tendsto (by simpa using ((continuous_pow 2).tendsto (0:ℝ)))
  have E : (fun z => M z - (1 + L z + L z ^ 2 / 2 + L z ^ 3 / 6)) =O[𝓝 0] fun z => z ^ 8 := by
    have a1 : (fun z => M z - (1 + L z + L z ^ 2 / 2 + L z ^ 3 / 6)) =O[𝓝 0] fun z => L z ^ 4 := by
      refine IsBigO.of_bound 1 ?_
      have := L0.eventually (Metric.ball_mem_nhds (0:ℝ) one_pos)
      filter_upwards [this] with z hz
      have hz' : |L z| ≤ 1 := by rw [Real.dist_eq, sub_zero] at hz; exact hz.le
      have b := Real.exp_bound hz' (n := 4) (by norm_num)
      rw [show Real.exp (L z) = M z from Real.exp_log (by linarith [h.one z])] at b
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b
      norm_num at b
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow]
      have : 0 ≤ |L z| ^ 4 := by positivity
      linarith
    refine a1.trans ((L2.pow 4).congr_right fun z => by ring)
  have m : (fun z => M z - (1 + A * z ^ 2 + B * z ^ 4 + C * z ^ 6)) =O[𝓝 0] fun z => z ^ 8 := by
    refine IsBigO.of_bound K ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with z hz
    have hz' : |z| ≤ 1 := by simpa using (Metric.mem_ball.1 hz).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ z ^ 8)]
    exact hK z hz'
  have L1 : L =O[𝓝 0] fun _ => (1:ℝ) := L2.trans (z1 2)
  have p1 : p =O[𝓝 0] fun _ => (1:ℝ) := pw p (by fun_prop)
  have s2 : (fun z => L z ^ 2 - p z ^ 2) =O[𝓝 0] fun z => z ^ 8 :=
    (e8.mul (L1.add p1)).congr (fun z => by ring) fun z => by ring
  have s3 : (fun z => L z ^ 3 - p z ^ 3) =O[𝓝 0] fun z => z ^ 8 := by
    have q : (fun z => L z * L z + L z * p z + p z * p z) =O[𝓝 0] fun _ => (1:ℝ) := by
      simpa using ((L1.mul L1).add (L1.mul p1)).add (p1.mul p1)
    exact (e8.mul q).congr (fun z => by ring) fun z => by ring
  have pp : (fun z => p z ^ 2 / 2 + p z ^ 3 / 6 - ((a ^ 2 / 2) * z ^ 4 + (-a * b + a ^ 3 / 6) * z ^ 6)) =O[𝓝 0] fun z => z ^ 8 := by
    have := (isBigO_refl (fun z : ℝ => z ^ 8) (𝓝 0)).mul (pw (fun z => (b ^ 2 / 2 + a * c - b * c * z ^ 2 + c ^ 2 / 2 * z ^ 4)
      + (-3 * a ^ 2 * b + (3 * a ^ 2 * c + 3 * a * b ^ 2) * z ^ 2 + (-6 * a * b * c - b ^ 3) * z ^ 4 + (3 * a * c ^ 2 + 3 * b ^ 2 * c) * z ^ 6
        - 3 * b * c ^ 2 * z ^ 8 + c ^ 3 * z ^ 10) / 6) (by fun_prop))
    refine (this.congr (fun z => ?_) fun z => ?_)
    · simp only [hp]; ring
    · ring
  have tot : (fun z => (A - a) * z ^ 2 + (B - (a ^ 2 / 2 - b)) * z ^ 4 + (C - (c - a * b + a ^ 3 / 6)) * z ^ 6) =O[𝓝 0] fun z => z ^ 8 := by
    refine (((((E.add e8).add (s2.const_mul_left (1 / 2))).add (s3.const_mul_left (1 / 6))).add pp).sub m).congr_left fun z => ?_
    simp only [hp]; ring
  obtain ⟨K', hK'⟩ := tot.bound
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 hK'
  obtain ⟨r1, r2, r3⟩ := poly_zero (p := A - a) (q := B - (a ^ 2 / 2 - b)) (r := C - (c - a * b + a ^ 3 / 6)) (K := K') (ε := ε ^ 2) (by positivity) fun t t0 tε => by
    have q0 := Real.sqrt_pos.2 t0
    have q2 := Real.sq_sqrt t0.le
    have : √t < ε := (Real.sqrt_lt' ε0).2 tε
    have := hε (y := √t) (by rw [Real.dist_eq, sub_zero, abs_of_pos q0]; exact this)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ √t ^ 8), show √t ^ 8 = (√t ^ 2) ^ 4 by ring,
      show √t ^ 6 = (√t ^ 2) ^ 3 by ring, show √t ^ 4 = (√t ^ 2) ^ 2 by ring, q2] at this
    exact this
  have h1 : a = A := by linarith
  subst h1
  refine ⟨rfl, by linarith, ?_⟩
  have : b = a ^ 2 / 2 - B := by linarith
  subst this
  linarith

/-! ### The approximation -/

section approx
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma cosh_bound (x : ℝ) : |Real.cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720)| ≤ x ^ 8 * Real.cosh x := by
  have h := Real.hasSum_cosh x
  have h' := (hasSum_nat_add_iff' 4).2 h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h'
  norm_num [Nat.factorial] at h'
  have e : Real.cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720) = ∑' n : ℕ, x ^ (2 * (n + 4)) / ((2 * (n + 4)).factorial : ℝ) := by
    rw [h'.tsum_eq]
  have x8 : 0 ≤ x ^ 8 := by positivity
  have t0 : ∀ n : ℕ, 0 ≤ x ^ (2 * (n + 4)) / ((2 * (n + 4)).factorial : ℝ) := fun n => by rw [pow_mul]; positivity
  rw [e, abs_of_nonneg (tsum_nonneg t0), ← h.tsum_eq, ← tsum_mul_left]
  refine h'.summable.tsum_le_tsum (fun n => ?_) (h.summable.mul_left _)
  rw [show 2 * (n + 4) = 8 + 2 * n by ring, pow_add, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ x8
  refine div_le_div_of_nonneg_left (by rw [pow_mul]; positivity) (by positivity) ?_
  exact_mod_cast Nat.factorial_le (Nat.le_add_left _ _)

variable {lam b : ι → ℝ} (hl : ∀ i, 0 < lam i) {J : Matrix ι ι ℝ} (hJ : EntryNonneg J) (sJ : J.IsSymm)
include hl hJ sJ

/-- `N`-th approximation of `1/x_i`. -/
noncomputable def ep (lam : ι → ℝ) (N : ℕ) (i : ι) : ℝ := √(lam i / (2 * N))
/-- `N/x_i + b_i/2`. -/
noncomputable def co (lam b : ι → ℝ) (N : ℕ) (i : ι) : ℝ := N * ep lam N i + b i / 2
/-- Matrix of the Gaussian part. -/
noncomputable def AN (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (N : ℕ) : Matrix ι ι ℝ := Matrix.diagonal (fun i => 2 * co lam b N i) - J

lemma quad_AN (N : ℕ) (φ : ι → ℝ) : quad (AN lam b J N) φ = ∑ i, co lam b N i * φ i ^ 2 - pair J φ := by
  unfold quad AN pair
  simp only [Matrix.sub_apply, sub_mul, sum_sub_distrib, mul_sub]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj]; ring) (by simp), Matrix.diagonal_apply_eq]; ring

lemma ep_sq {N : ℕ} (hN : 0 < N) (i : ι) : (N:ℝ) * ep lam N i ^ 2 = lam i / 2 := by
  have : (0:ℝ) < N := by exact_mod_cast hN
  unfold ep; rw [Real.sq_sqrt (by have := hl i; positivity)]; field_simp

lemma ep_lim (i : ι) : Tendsto (fun N : ℕ => ep lam N i) atTop (𝓝 0) := by
  unfold ep
  have h : Tendsto (fun N : ℕ => lam i / (2 * (N:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h

lemma co_lim (i : ι) : Tendsto (fun N : ℕ => co lam b N i) atTop atTop := by
  unfold co
  refine tendsto_atTop_add_const_right _ _ ?_
  have h : Tendsto (fun N : ℕ => √(lam i / 2 * N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by have := hl i; positivity))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have n0 : (0:ℝ) < N := by exact_mod_cast hN
  unfold ep
  have := hl i
  rw [show lam i / 2 * (N:ℝ) = N ^ 2 * (lam i / (2 * N)) by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq n0.le]

/-- The total of the couplings. -/
noncomputable def tJ (J : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, |J i j|

lemma row_le (i : ι) : ∑ j, J i j ≤ tJ J := by
  calc _ ≤ ∑ j, |J i j| := sum_le_sum fun _ _ => le_abs_self _
    _ ≤ _ := single_le_sum (f := fun i => ∑ j, |J i j|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)

/-- Facts on the Gaussian part for large `N`. -/
lemma AN_facts {N : ℕ} (hc : ∀ i, tJ J + 1 ≤ co lam b N i) :
    Coer (AN lam b J N) 1 ∧ ∃ B : Matrix ι ι ℝ, AN lam b J N * B = 1 ∧ (AN lam b J N).IsSymm ∧ B.IsSymm ∧ (∀ i j, 0 ≤ B i j) ∧ ∀ i, 0 < B i i := by
  set A := AN lam b J N with hA
  have T0 : 0 ≤ tJ J := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have sA : A.IsSymm := (Matrix.isSymm_diagonal _).sub sJ
  have rowA : ∀ i (k : ι → ℝ), ∑ j, A i j * k j = 2 * co lam b N i * k i - ∑ j, J i j * k j := fun i k => by
    simp only [hA, AN, Matrix.sub_apply, sub_mul, sum_sub_distrib]
    congr 1
    rw [sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj]; ring) (by simp), Matrix.diagonal_apply_eq]
  -- minimum principle
  have min : ∀ k : ι → ℝ, (∀ i, 0 ≤ ∑ j, A i j * k j) → ∀ i, 0 ≤ k i := fun k hk i => by
    obtain ⟨i0, -, h0⟩ := Finset.exists_min_image univ k ⟨i, mem_univ i⟩
    refine le_trans ?_ (h0 i (mem_univ i))
    by_contra hn
    rw [not_le] at hn
    have h1 := hk i0
    rw [rowA] at h1
    have h2 : (∑ j, J i0 j) * k i0 ≤ ∑ j, J i0 j * k j := by
      rw [sum_mul]; exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h0 j (mem_univ j)) (hJ i0 j)
    have h3 := row_le hl hJ sJ i0
    have h4 := hc i0
    nlinarith
  have det : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    refine fun h => ?_
    obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have e : ∀ i, ∑ j, A i j * v j = 0 := fun i => by simpa [Matrix.mulVec, dotProduct] using congrFun hv i
    refine v0 (funext fun i => le_antisymm ?_ (min v (fun i => (e i).ge) i))
    have := min (fun i => -v i) (fun i => by simp only [mul_neg, sum_neg_distrib, e i]; simp) i
    simpa using this
  have AB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A det
  have ent : ∀ i l, ∑ j, A i j * A⁻¹ j l = if i = l then 1 else 0 := fun i l => by
    rw [← Matrix.mul_apply, AB, Matrix.one_apply]
  have B0 : ∀ i l, 0 ≤ A⁻¹ i l := fun i l => min (fun j => A⁻¹ j l) (fun i => by rw [ent]; split_ifs <;> norm_num) i
  refine ⟨fun φ => ?_, A⁻¹, AB, sA, ?_, B0, fun i => ?_⟩
  · rw [quad_AN hl hJ sJ, one_mul]
    have h1 := (abs_le.1 (pair_bound J φ)).2
    have h2 : (tJ J + 1) * ∑ i, φ i ^ 2 ≤ ∑ i, co lam b N i * φ i ^ 2 := by
      rw [mul_sum]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
    unfold nsq at h1
    change _ ≤ tJ J * _ at h1
    linarith
  · unfold Matrix.IsSymm; rw [Matrix.transpose_nonsing_inv, sA]
  · have h1 := ent i i
    rw [rowA i fun j => A⁻¹ j i] at h1
    simp only [ite_true] at h1
    have h2 : 0 ≤ ∑ j, J i j * A⁻¹ j i := sum_nonneg fun j _ => mul_nonneg (hJ i j) (B0 j i)
    have h3 := hc i
    by_contra hn
    have : A⁻¹ i i = 0 := le_antisymm (not_lt.1 hn) (B0 i i)
    rw [this] at h1; linarith

/-- The approximating weight. -/
noncomputable def fN (lam : ι → ℝ) (N : ℕ) (φ : ι → ℝ) : ℝ := ∏ i, (1 + ep lam N i * φ i ^ 2) ^ N

lemma fN_pos (N : ℕ) (φ : ι → ℝ) : 0 < fN lam N φ :=
  prod_pos fun i _ => pow_pos (by have : 0 ≤ ep lam N i := Real.sqrt_nonneg _
                                  positivity) _

/-- The logarithm of the approximating weight. -/
lemma wN_eq (N : ℕ) (φ : ι → ℝ) : fN lam N φ * Real.exp (-quad (AN lam b J N) φ)
    = Real.exp (∑ i, (N * (Real.log (1 + ep lam N i * φ i ^ 2) - ep lam N i * φ i ^ 2) - b i / 2 * φ i ^ 2) + pair J φ) := by
  rw [quad_AN hl hJ sJ]
  have : fN lam N φ = Real.exp (∑ i, N * Real.log (1 + ep lam N i * φ i ^ 2)) := by
    rw [Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    have : 0 < 1 + ep lam N i * φ i ^ 2 := by have : 0 ≤ ep lam N i := Real.sqrt_nonneg _
                                              positivity
    rw [Real.exp_natCast_mul, Real.exp_log this]
  rw [this, ← Real.exp_add]
  congr 1
  rw [neg_sub, sub_eq_add_neg, add_comm (pair J φ), ← add_assoc, ← sum_neg_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold co; ring

lemma wN_lim (φ : ι → ℝ) : Tendsto (fun N => fN lam N φ * Real.exp (-quad (AN lam b J N) φ)) atTop (𝓝 (weight lam b J φ)) := by
  simp only [wN_eq hl hJ sJ]
  refine (Real.continuous_exp.tendsto _).comp ?_
  refine Tendsto.add_const _ ?_
  unfold site
  rw [← sum_neg_distrib]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [neg_add, ← sub_eq_add_neg]
  refine Tendsto.sub_const ?_ _
  have lo : ∀ᶠ N : ℕ in atTop, -(lam i / 4 * φ i ^ 4) ≤ N * (Real.log (1 + ep lam N i * φ i ^ 2) - ep lam N i * φ i ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have e0 : 0 ≤ ep lam N i := Real.sqrt_nonneg _
    have h := log_lo (y := ep lam N i * φ i ^ 2) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N : (0:ℝ) ≤ N)
    have h3 := ep_sq hl hJ sJ hN i
    calc _ = -((N:ℝ) * ep lam N i ^ 2 / 2 * φ i ^ 4) := by rw [h3]; ring
      _ ≤ _ := by linarith
  have up : ∀ᶠ N : ℕ in atTop, N * (Real.log (1 + ep lam N i * φ i ^ 2) - ep lam N i * φ i ^ 2)
      ≤ -(lam i / 4 * φ i ^ 4) + ep lam N i * (lam i / 6 * φ i ^ 6) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have e0 : 0 ≤ ep lam N i := Real.sqrt_nonneg _
    have h := log_up (y := ep lam N i * φ i ^ 2) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N : (0:ℝ) ≤ N)
    have h3 := ep_sq hl hJ sJ hN i
    calc _ ≤ -((N:ℝ) * ep lam N i ^ 2 / 2 * φ i ^ 4) + ep lam N i * ((N:ℝ) * ep lam N i ^ 2 / 3 * φ i ^ 6) := by linarith
      _ = _ := by rw [h3]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ lo up
  simpa using ((ep_lim hl hJ sJ i).mul_const (lam i / 6 * φ i ^ 6)).const_add (-(lam i / 4 * φ i ^ 4))

/-- A Gaussian bound that is uniform in `N`. -/
lemma wN_dom : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop, ∀ φ : ι → ℝ, fN lam N φ * Real.exp (-quad (AN lam b J N) φ) ≤ D * Real.exp (-nsq φ) := by
  set K := 1 + ∑ i, |b i| + tJ J with hK
  have T0 : 0 ≤ tJ J := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have b0 : 0 ≤ ∑ i, |b i| := sum_nonneg fun _ _ => abs_nonneg _
  have K0 : 0 < K := by positivity
  refine ⟨Real.exp (∑ i, 2 * K ^ 2 / lam i), (Real.exp_pos _).le, ?_⟩
  have small : ∀ᶠ N : ℕ in atTop, ∀ i, ep lam N i ≤ lam i / (8 * K) :=
    eventually_all.2 fun i => (ep_lim hl hJ sJ i).eventually_le_const (by have := hl i; positivity)
  filter_upwards [small, eventually_gt_atTop 0] with N h hN φ
  rw [wN_eq hl hJ sJ, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have one : ∀ i, N * (Real.log (1 + ep lam N i * φ i ^ 2) - ep lam N i * φ i ^ 2) - b i / 2 * φ i ^ 2
      ≤ 2 * K ^ 2 / lam i - (1 + tJ J) * φ i ^ 2 := fun i => by
    set t := φ i ^ 2 with ht
    set e := ep lam N i with he
    have t0 : 0 ≤ t := sq_nonneg _
    have e0 : 0 ≤ e := Real.sqrt_nonneg _
    have l0 := hl i
    have h1 := mul_le_mul_of_nonneg_left (log_dom (y := e * t) (by positivity)) (Nat.cast_nonneg N : (0:ℝ) ≤ N)
    have h3 := ep_sq hl hJ sJ hN i
    have hh : 8 * K * e ≤ lam i := by have := h i; rw [le_div_iff₀ (by positivity)] at this; linarith
    have h4 : (N:ℝ) * -((e * t) ^ 2 / (2 * (1 + e * t))) = -(lam i / 4 * t ^ 2 / (1 + e * t)) := by
      have : (N:ℝ) * e ^ 2 = lam i / 2 := h3
      rw [show (N:ℝ) * -((e * t) ^ 2 / (2 * (1 + e * t))) = -(N * e ^ 2 * t ^ 2 / (2 * (1 + e * t))) by ring, this]
      field_simp; ring
    have h5 : K * t - 2 * K ^ 2 / lam i ≤ lam i / 4 * t ^ 2 / (1 + e * t) := by
      rw [le_div_iff₀ (by positivity)]
      have c0 : 0 ≤ 2 * K ^ 2 / lam i := by positivity
      have q : 0 ≤ (lam i * t - 4 * K) ^ 2 / (8 * lam i) := by positivity
      have q' : (lam i * t - 4 * K) ^ 2 / (8 * lam i) = lam i / 8 * t ^ 2 - K * t + 2 * K ^ 2 / lam i := by field_simp; ring
      have q2 : K * e * t ^ 2 ≤ lam i / 8 * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have q3 : 0 ≤ 2 * K ^ 2 / lam i * (e * t) := by positivity
      linarith
    have h6 : -(b i / 2 * t) ≤ (∑ i, |b i|) * t := by
      have a1 := neg_abs_le (b i)
      have a2 : |b i| ≤ ∑ i, |b i| := single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) (mem_univ i)
      have := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (b i)] : -(b i / 2) ≤ ∑ i, |b i|) t0
      linarith
    rw [h4] at h1
    rw [hK] at h5
    linarith
  have h7 := (abs_le.1 (pair_bound J φ)).2
  change _ ≤ tJ J * _ at h7
  have h8 := sum_le_sum fun i (_ : i ∈ univ) => one i
  have h9 : ∑ i, (2 * K ^ 2 / lam i - (1 + tJ J) * φ i ^ 2) = ∑ i, 2 * K ^ 2 / lam i - (1 + tJ J) * ∑ i, φ i ^ 2 := by
    rw [sum_sub_distrib, mul_sum]
  rw [h9] at h8
  unfold nsq at h7 ⊢
  linarith

/-- **Newman's inequalities**, with unidentified coefficients. -/
lemma newm_avg {c : ι → ℝ} (hc : ∀ i, 0 < c i) : ∃ a b' c' d, Newm (fun z => avg lam b J fun φ => Real.exp (z * ∑ i, c i * φ i)) a b' c' d := by
  obtain ⟨D, D0, hD⟩ := wN_dom (b := b) hl hJ sJ
  have hex : ∀ z φ, ex (fun i => z * c i) φ = Real.exp (z * ∑ i, c i * φ i) := fun z φ => by
    unfold ex; rw [mul_sum]; congr 1; exact sum_congr rfl fun _ _ => by ring
  have big : ∀ᶠ N : ℕ in atTop, ∀ i, tJ J + 1 ≤ co lam b N i := eventually_all.2 fun i => (co_lim hl hJ sJ i).eventually_ge_atTop _
  have mf : ∀ N, Measurable (fN lam N) := fun N => by unfold fN; fun_prop
  -- the majorant
  have two : Coer (Matrix.diagonal fun _ : ι => (2:ℝ)) 1 := fun φ => by
    unfold quad
    have : ∀ i, ∑ j, Matrix.diagonal (fun _ : ι => (2:ℝ)) i j * φ i * φ j = 2 * φ i ^ 2 := fun i => by
      rw [sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj]; ring) (by simp), Matrix.diagonal_apply_eq]; ring
    simp only [this, ← mul_sum]; linarith
  have maj : ∀ z, Integrable fun φ : ι → ℝ => D * (Real.exp (one (fun i => z * c i) * one φ) * Real.exp (-nsq φ)) := fun z => by
    refine Integrable.const_mul ?_ D
    refine (dom_int one_pos two (one fun i => z * c i)).congr (ae_of_all _ fun φ => ?_)
    have : quad (Matrix.diagonal fun _ : ι => (2:ℝ)) φ = nsq φ := by
      unfold quad nsq
      have : ∀ i, ∑ j, Matrix.diagonal (fun _ : ι => (2:ℝ)) i j * φ i * φ j = 2 * φ i ^ 2 := fun i => by
        rw [sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj]; ring) (by simp), Matrix.diagonal_apply_eq]; ring
      simp only [this, ← mul_sum]; ring
    simp only [this]
  have bd : ∀ᶠ N : ℕ in atTop, ∀ z, ∀ φ : ι → ℝ, ‖fN lam N φ * ex (fun i => z * c i) φ * Real.exp (-quad (AN lam b J N) φ)‖
      ≤ D * (Real.exp (one (fun i => z * c i) * one φ) * Real.exp (-nsq φ)) := by
    filter_upwards [hD] with N h z φ
    have p1 := fN_pos (N := N) hl hJ sJ φ
    have p2 := ex_pos (fun i => z * c i) φ
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc _ = fN lam N φ * Real.exp (-quad (AN lam b J N) φ) * ex (fun i => z * c i) φ := by ring
      _ ≤ D * Real.exp (-nsq φ) * Real.exp (one (fun i => z * c i) * one φ) := mul_le_mul (h φ) (ex_le _ φ) p2.le (by positivity)
      _ = _ := by ring
  have lim : ∀ z, Tendsto (fun N => ∫ φ, fN lam N φ * ex (fun i => z * c i) φ * Real.exp (-quad (AN lam b J N) φ)) atTop
      (𝓝 (∫ φ, Real.exp (z * ∑ i, c i * φ i) * weight lam b J φ)) := fun z => by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun N => Measurable.aestronglyMeasurable ?_)
      (bd.mono fun N h => ae_of_all _ (h z)) (maj z) (ae_of_all _ fun φ => ?_)
    · exact ((mf N).mul (ex_meas _)).mul (by fun_prop)
    · refine ((wN_lim (b := b) hl hJ sJ φ).const_mul (Real.exp (z * ∑ i, c i * φ i))).congr fun N => ?_
      rw [← hex]; ring
  have lim0 : Tendsto (fun N => ∫ φ, fN lam N φ * Real.exp (-quad (AN lam b J N) φ)) atTop (𝓝 (∫ φ, weight lam b J φ)) := by
    have := lim 0
    simpa [ex] using this
  refine newm_lim (M := fun N z => (∫ φ, fN lam N φ * ex (fun i => z * c i) φ * Real.exp (-quad (AN lam b J N) φ))
    / ∫ φ, fN lam N φ * Real.exp (-quad (AN lam b J N) φ)) ?_ fun z => (lim z).div lim0 (part_pos hl J).ne'
  filter_upwards [big] with N hN
  obtain ⟨cA, B, AB, sA, sB, hB, dB⟩ := AN_facts hl hJ sJ hN
  have g := ((Good.base one_pos cA sB hB dB AB sA).prod one_pos cA sB hB dB (fun i => √(ep lam N i)) N univ)
  have e : (fun φ : ι → ℝ => (∏ i, ((1 + √(ep lam N i) ^ 2 * φ i ^ 2 : ℝ) : ℂ) ^ N) * 1) = fun φ => ((fN lam N φ : ℝ) : ℂ) := by
    ext φ
    unfold fN
    push_cast
    rw [mul_one]
    refine prod_congr rfl fun i _ => ?_
    have : √(ep lam N i) ^ 2 = ep lam N i := Real.sq_sqrt (Real.sqrt_nonneg _)
    rw [← Complex.ofReal_pow, this]
  rw [e] at g
  refine g.line hB (fun φ => ?_) (fun h => ?_) hc
  · unfold fN; simp
  · have i1 := GT.int one_pos cA (g.1.mul (.ex h))
    have i2 : Integrable fun φ => fN lam N φ * ex h φ * Real.exp (-quad (AN lam b J N) φ) := by
      refine i1.re.congr (ae_of_all _ fun φ => ?_)
      simp only
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; exact Complex.ofReal_re _
    have pos : ∀ φ, 0 < fN lam N φ * ex h φ * Real.exp (-quad (AN lam b J N) φ) := fun φ =>
      mul_pos (mul_pos (fN_pos hl hJ sJ N φ) (ex_pos h φ)) (Real.exp_pos _)
    have e : (fun φ => fN lam N φ * ex h φ * Real.exp (-quad (AN lam b J N) φ))
        = fun φ => Real.exp (Real.log (fN lam N φ * ex h φ * Real.exp (-quad (AN lam b J N) φ))) := funext fun φ => (Real.exp_log (pos φ)).symm
    rw [e] at i2 ⊢
    exact integral_exp_pos i2

/-- **Newman's inequalities.** -/
theorem newman {c : ι → ℝ} (hc : ∀ i, 0 < c i) {s f g : ℝ} (hs : avg lam b J (fun φ => (∑ i, c i * φ i) ^ 2) = s)
    (hf : avg lam b J (fun φ => (∑ i, c i * φ i) ^ 4) = f) (hg : avg lam b J (fun φ => (∑ i, c i * φ i) ^ 6) = g) :
    0 ≤ g - 15 * s * f + 30 * s ^ 3 ∧ ∀ z : ℝ,
      s / 2 * z ^ 2 - (3 * s ^ 2 - f) / 24 * z ^ 4 ≤ Real.log (avg lam b J fun φ => Real.exp (z * ∑ i, c i * φ i))
      ∧ Real.log (avg lam b J fun φ => Real.exp (z * ∑ i, c i * φ i))
        ≤ s / 2 * z ^ 2 - (3 * s ^ 2 - f) / 24 * z ^ 4 + (g - 15 * s * f + 30 * s ^ 3) / 720 * z ^ 6
      ∧ Real.log (avg lam b J fun φ => Real.exp (z * ∑ i, c i * φ i)) ≤ s / 2 * z ^ 2 := by
  obtain ⟨a, b', c', d, h⟩ := newm_avg (b := b) hl hJ sJ hc
  set S : (ι → ℝ) → ℝ := fun φ => ∑ i, c i * φ i with hS
  have tS : Tame S := tame_lin hl c
  have tE : ∀ z, Tame fun φ => Real.exp (z * S φ) := fun z => by
    obtain ⟨m, -⟩ := tS
    refine ⟨by fun_prop, Real.exp (∑ i, (z * c i) ^ 2), 1, (Real.exp_pos _).le, fun φ => ?_⟩
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    simp only [hS, nsq, one_mul]
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (z * c i - φ i), sq_nonneg (z * c i), sq_nonneg (φ i)]
  -- symmetrisation
  have sym : ∀ z, avg lam b J (fun φ => Real.exp (z * S φ)) = avg lam b J fun φ => Real.cosh (z * S φ) := fun z => by
    have n : avg lam b J (fun φ => Real.exp (z * S φ)) = avg lam b J fun φ => Real.exp (-z * S φ) := by
      unfold avg; congr 1
      rw [← integral_neg_eq_self (μ := (volume : Measure (ι → ℝ)))]
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      have h1 : S (-φ) = -S φ := by simp [hS]
      have h2 : weight lam b J (-φ) = weight lam b J φ := by unfold weight site pair; simp [Even.neg_pow, show Even 4 by decide]
      simp only [h1, h2]; congr 2; ring
    have e : (fun φ => Real.cosh (z * S φ)) = fun φ => 1 / 2 * (Real.exp (z * S φ) + Real.exp (-z * S φ)) := by
      ext φ; rw [Real.cosh_eq, neg_mul]; ring
    rw [e, avg_smul', avg_add' hl J (tE z) (tE (-z)), ← n]; ring
  have t2 := fun n => tame_npow hl tS n
  have tc : ∀ z, Tame fun φ => Real.cosh (z * S φ) := fun z => by
    have e : (fun φ => Real.cosh (z * S φ)) = fun φ => 1 / 2 * (Real.exp (z * S φ) + Real.exp (-z * S φ)) := by
      ext φ; rw [Real.cosh_eq, neg_mul]; ring
    rw [e]; exact (Tame.const _).mul ((tE z).add (tE (-z)))
  set K := avg lam b J fun φ => S φ ^ 8 * Real.cosh (1 * S φ)
  have bound : ∀ z, |z| ≤ 1 → |avg lam b J (fun φ => Real.exp (z * S φ)) - (1 + s / 2 * z ^ 2 + f / 24 * z ^ 4 + g / 720 * z ^ 6)| ≤ K * z ^ 8 := fun z hz => by
    set P : (ι → ℝ) → ℝ := fun φ => 1 + z ^ 2 / 2 * S φ ^ 2 + z ^ 4 / 24 * S φ ^ 4 + z ^ 6 / 720 * S φ ^ 6 with hP
    have r1 := (Tame.const (ι := ι) 1).add ((Tame.const (z ^ 2 / 2)).mul (t2 2))
    have r2 := r1.add ((Tame.const (z ^ 4 / 24)).mul (t2 4))
    have tP : Tame P := r2.add ((Tame.const (z ^ 6 / 720)).mul (t2 6))
    have eP : avg lam b J P = 1 + s / 2 * z ^ 2 + f / 24 * z ^ 4 + g / 720 * z ^ 6 := by
      simp only [hP]
      rw [avg_add' hl J r2 ((Tame.const (z ^ 6 / 720)).mul (t2 6)), avg_add' hl J r1 ((Tame.const (z ^ 4 / 24)).mul (t2 4)),
        avg_add' hl J (Tame.const 1) ((Tame.const (z ^ 2 / 2)).mul (t2 2)), avg_smul', avg_smul', avg_smul', avg_one hl, hs, hf, hg]
      ring
    have tR := (t2 8).mul (tc 1)
    have pt : ∀ φ, |Real.cosh (z * S φ) - P φ| ≤ z ^ 8 * (S φ ^ 8 * Real.cosh (1 * S φ)) := fun φ => by
      have h1 := cosh_bound (z * S φ)
      have h2 : Real.cosh (z * S φ) ≤ Real.cosh (1 * S φ) := by
        rw [Real.cosh_le_cosh, abs_mul, one_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hz
      have h3 : 0 ≤ (z * S φ) ^ 8 := by positivity
      have h4 := mul_le_mul_of_nonneg_left h2 h3
      have e : Real.cosh (z * S φ) - P φ = Real.cosh (z * S φ) - (1 + (z * S φ) ^ 2 / 2 + (z * S φ) ^ 4 / 24 + (z * S φ) ^ 6 / 720) := by
        simp only [hP]; ring
      rw [e]
      exact (h1.trans h4).trans_eq (by ring)
    rw [sym, ← eP, abs_le]
    have tz := (Tame.const (z ^ 8)).mul tR
    have u1 := avg_mono' (b := b) hl J (tc z) (tP.add tz) fun φ => by have := (abs_le.1 (pt φ)).2; linarith
    have u2 := avg_mono' (b := b) hl J tP ((tc z).add tz) fun φ => by have := (abs_le.1 (pt φ)).1; linarith
    rw [avg_add' hl J tP tz, avg_smul'] at u1
    rw [avg_add' hl J (tc z) tz, avg_smul'] at u2
    change _ ≤ _ + z ^ 8 * K at u1
    change _ ≤ _ + z ^ 8 * K at u2
    constructor <;> linarith
  obtain ⟨m1, m2, m3⟩ := h.match (A := s / 2) (B := f / 24) (C := g / 720) (K := K) bound
  have eb : b' = (3 * s ^ 2 - f) / 24 := by linarith
  have ec : c' = (g - 15 * s * f + 30 * s ^ 3) / 720 := by rw [m3]; ring
  have c0 := h.c0
  refine ⟨by rw [ec] at c0; linarith, fun z => ⟨?_, ?_, ?_⟩⟩
  · have := h.lo z; rwa [m1, eb] at this
  · have := h.up z; rwa [m1, eb, ec] at this
  · have := h.up1 z; rwa [m1] at this

end approx

end DSTriviality.LeeYang
