module

public import DSTriviality.UrsSkel

/-!
# The first zero, and the Laplace transform for signed sources

Let `u > 0` and `w ≥ 0` with `∑ G w ≤ A u` and `∑ G (λ u³) ≤ B u`.  If `16 B A² Θ² ≤ 1` then `⟨cos(θ (w,φ))⟩ > 0` for `0 ≤ θ ≤ Θ` (`zero_free`), and for every source with `|h| ≤ Θ w`

`|log ⟨exp (h,φ)⟩ - (h, G h) / 2| ≤ 8 A³ B Θ⁴ ∑ w u`  (`laplace`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

namespace DSTriviality.Urs

open Src (lin)
open PhiFour

variable {V : Type} [Fintype V] [DecidableEq V] {lam b : V → ℝ} {K : Matrix V V ℝ}

section
variable (hl : ∀ i, 0 < lam i)
include hl

lemma cos_d (u : V → ℝ) (s : ℝ) : HasDerivAt (fun s : ℝ => wI lam b K fun φ => Real.cos (s * lin u φ)) (-wI lam b K fun φ => lin u φ * Real.sin (s * lin u φ)) s := by
  have ms : ∀ s : ℝ, Tame fun φ : V → ℝ => Real.cos (s * lin u φ) := fun s => by simpa only [lin_smul] using tame_cos (s • u)
  have mt : Tame fun φ : V → ℝ => lin u φ * Real.sin (s * lin u φ) := (tame_ln u).mul (by simpa only [lin_smul] using tame_sin (s • u))
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t φ => Real.cos (t * lin u φ) * weight lam b K φ) (F' := fun t φ => -(lin u φ * Real.sin (t * lin u φ)) * weight lam b K φ)
    (bound := fun φ => |lin u φ| * weight lam b K φ) (Metric.ball_mem_nhds s one_pos) (Eventually.of_forall fun t => (tame_int hl K (ms t)).aestronglyMeasurable) (tame_int hl K (ms s))
    ((tame_int (b := b) hl K ((Tame.const (-1)).mul mt)).aestronglyMeasurable.congr (ae_of_all _ fun φ => by ring)) (ae_of_all _ fun φ t _ => ?_) (tame_int hl K (tame_ln u).abs) (ae_of_all _ fun φ t _ => ?_)).2
  · refine this.congr_deriv ?_
    unfold wI; rw [← integral_neg]; congr 1; ext φ; ring
  · have w : 0 < weight lam b K φ := Real.exp_pos _
    rw [norm_mul, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos w]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) w.le
  · exact ((((hasDerivAt_id t).mul_const (lin u φ)).cos).mul_const _).congr_deriv (by simp only [id]; ring)

lemma sin_c (u : V → ℝ) (x : V) : Continuous fun s : ℝ => wI lam b K fun φ => φ x * Real.sin (s * lin u φ) := by
  refine continuous_of_dominated (F := fun s φ => φ x * Real.sin (s * lin u φ) * weight lam b K φ) (bound := fun φ => |φ x| * weight lam b K φ) (fun s => ?_) (fun s => ae_of_all _ fun φ => ?_) (tame_int hl K (Tame.coord x).abs) (ae_of_all _ fun φ => by fun_prop)
  · exact (tame_int hl K ((Tame.coord x).mul (by simpa only [lin_smul] using tame_sin (s • u)))).aestronglyMeasurable
  · have w : 0 < weight lam b K φ := Real.exp_pos _
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos w]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) w.le

lemma pos_iff (u : V → ℝ) {θ : ℝ} (h : ∀ s, 0 ≤ s → s ≤ θ → 0 < wI lam b K fun φ => Real.cos (s * lin u φ)) (θ0 : 0 ≤ θ) : Pos (avg lam b K) (θ • u) := fun t t0 t1 => by
  simp only [lin_smul, ← mul_assoc, avg_eq]
  exact div_pos (h _ (mul_nonneg t0 θ0) (mul_le_of_le_one_left θ0 t1)) (wI_one_pos hl b K)

end

variable (hl : ∀ i, 0 < lam i) (hK : EntryNonneg K) (sK : K.IsSymm) {u w : V → ℝ} (u0 : ∀ x, 0 < u x) (w0 : ∀ x, 0 ≤ w x) {A B Θ : ℝ} (A0 : 0 < A) (B0 : 0 ≤ B) (Θ0 : 0 < Θ)
  (hA : ∀ x, ∑ z, PhiFour.S2 lam b K x z * w z ≤ A * u x) (hB : ∀ x, ∑ z, PhiFour.S2 lam b K x z * (lam z * u z ^ 3) ≤ B * u x) (hs : 16 * B * A ^ 2 * Θ ^ 2 ≤ 1)
include hl hK sK u0 w0 A0 B0 Θ0 hA hB hs

/-- The mean, as long as there is no zero. -/
lemma mt_small {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ Θ) (h : ∀ s, 0 ≤ s → s ≤ θ → 0 < wI lam b K fun φ => Real.cos (s * lin w φ)) (x : V) : mt lam b K (θ • w) x ≤ 2 * A * Θ * u x := by
  set N := fun (s : ℝ) x => wI lam b K fun φ => φ x * Real.sin (s * lin w φ) with hN
  set c := fun s : ℝ => wI lam b K fun φ => Real.cos (s * lin w φ) with hc
  have cc : Continuous c := continuous_iff_continuousAt.2 fun s => (cos_d hl w s).continuousAt
  have cN : ∀ x, Continuous fun s => N s x := sin_c hl w
  have em : ∀ s x, mt lam b K (s • w) x = N s x / c s := fun s x => by unfold mt; simp only [lin_smul, hN, hc]
  set L := 2 * A * Θ with hL
  have L0 : 0 < L := by positivity
  by_contra hx
  push Not at hx
  set bad := {s : ℝ | s ∈ Set.Icc 0 θ ∧ ∃ x, L * u x * c s ≤ N s x} with hb
  have cl : IsCompact bad := by
    have : bad = Set.Icc 0 θ ∩ ⋃ x, {s | L * u x * c s ≤ N s x} := by ext s; simp [hb]
    rw [this]
    exact isCompact_Icc.inter_right (isClosed_iUnion_of_finite fun x => isClosed_le (continuous_const.mul cc) (cN x))
  have ne : bad.Nonempty := ⟨θ, ⟨θ0, le_rfl⟩, x, by rw [em, lt_div_iff₀ (h θ θ0 le_rfl)] at hx; exact hx.le⟩
  obtain ⟨s, ⟨⟨s0, s1⟩, x1, h1⟩, least⟩ := cl.exists_isLeast ne
  have cs := h s s0 s1
  have sp : 0 < s := by
    rcases s0.eq_or_lt with e | e
    · exfalso
      have : N s x1 = 0 := by rw [← e]; simp [hN, wI]
      rw [this] at h1
      exact absurd h1 (not_le.2 (mul_pos (mul_pos L0 (u0 x1)) cs))
    · exact e
  have up : ∀ x, N s x ≤ L * u x * c s := fun x => by
    have : Tendsto (fun r => L * u x * c r - N r x) (𝓝[<] s) (𝓝 (L * u x * c s - N s x)) := (((continuous_const.mul cc).sub (cN x)).tendsto s).mono_left nhdsWithin_le_nhds
    refine sub_nonneg.1 (ge_of_tendsto this ?_)
    filter_upwards [Ioo_mem_nhdsLT sp] with r hr
    by_contra hh
    push Not at hh
    have := least ⟨⟨hr.1.le, hr.2.le.trans s1⟩, x, by linarith⟩
    linarith [hr.2]
  have P := pos_iff hl w (fun r r0 r1 => h r r0 (r1.trans s1)) s0
  have y0 : ∀ x, 0 ≤ (s • w) x := fun x => mul_nonneg s0 (w0 x)
  have m := mt_le hl hK sK y0 P x1
  have m1 : ∀ x, mt lam b K (s • w) x ≤ L * u x := fun x => by rw [em, div_le_iff₀ cs]; exact up x
  have m2 : L * u x1 ≤ mt lam b K (s • w) x1 := by rw [em, le_div_iff₀ cs]; exact h1
  have b1 : ∑ z, PhiFour.S2 lam b K x1 z * ((s • w) z + lam z * mt lam b K (s • w) z ^ 3) ≤ s * (A * u x1) + L ^ 3 * (B * u x1) := by
    calc _ ≤ ∑ z, (s * (PhiFour.S2 lam b K x1 z * w z) + L ^ 3 * (PhiFour.S2 lam b K x1 z * (lam z * u z ^ 3))) := sum_le_sum fun z _ => by
          have S := S2_nonneg (b := b) hl hK x1 z
          have p := pow_le_pow_left₀ (mt_nonneg hl hK sK y0 P z) (m1 z) 3
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p (hl z).le) S
          rw [Pi.smul_apply, smul_eq_mul]; nlinarith
      _ = s * ∑ z, PhiFour.S2 lam b K x1 z * w z + L ^ 3 * ∑ z, PhiFour.S2 lam b K x1 z * (lam z * u z ^ 3) := by rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hA x1) s0) (mul_le_mul_of_nonneg_left (hB x1) (by positivity))
  have b2 : L * u x1 ≤ (Θ * A + L ^ 3 * B) * u x1 := by
    have := mul_le_mul_of_nonneg_right (s1.trans θ1) (mul_pos A0 (u0 x1)).le
    linarith
  have b3 := le_of_mul_le_mul_right b2 (u0 x1)
  have b4 : L ^ 3 * B ≤ A * Θ / 2 := by
    have : L ^ 3 * B = (16 * B * A ^ 2 * Θ ^ 2) * (A * Θ / 2) := by rw [hL]; ring
    rw [this]; exact mul_le_of_le_one_left (by positivity) hs
  have := mul_pos A0 Θ0
  linarith

/-- **No zero up to `Θ`.** -/
theorem zero_free {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ Θ) : 0 < wI lam b K fun φ => Real.cos (θ * lin w φ) := by
  set c := fun s : ℝ => wI lam b K fun φ => Real.cos (s * lin w φ) with hc
  have cc : Continuous c := continuous_iff_continuousAt.2 fun s => (cos_d hl w s).continuousAt
  by_contra hn
  have cl : IsCompact {s : ℝ | s ∈ Set.Icc 0 Θ ∧ c s ≤ 0} := isCompact_Icc.inter_right (isClosed_le cc continuous_const)
  obtain ⟨s, ⟨⟨s0, s1⟩, hs0⟩, least⟩ := cl.exists_isLeast ⟨θ, ⟨θ0, θ1⟩, not_lt.1 hn⟩
  have before : ∀ r, 0 ≤ r → r < s → 0 < c r := fun r r0 r1 => by
    by_contra h
    exact absurd (least ⟨⟨r0, r1.le.trans s1⟩, not_lt.1 h⟩) (not_le.2 r1)
  set κ := 2 * A * Θ * ∑ x, w x * u x with hκ
  have mono : MonotoneOn (fun r => c r * Real.exp (κ * r)) (Set.Icc 0 s) := by
    have d : ∀ r, HasDerivAt (fun r => c r * Real.exp (κ * r)) ((-wI lam b K fun φ => lin w φ * Real.sin (r * lin w φ)) * Real.exp (κ * r) + c r * (Real.exp (κ * r) * κ)) r := fun r =>
      (cos_d hl w r).mul (((hasDerivAt_id r).const_mul κ).exp.congr_deriv (by simp))
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) (fun r _ => (d r).continuousAt.continuousWithinAt) (fun r _ => (d r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(d r).deriv]
    have cr := before r hr.1.le hr.2
    have m := mt_small hl hK sK u0 w0 A0 B0 Θ0 hA hB hs hr.1.le (hr.2.le.trans s1) fun q q0 q1 => before q q0 (q1.trans_lt hr.2)
    have e : wI lam b K (fun φ => lin w φ * Real.sin (r * lin w φ)) = ∑ x, w x * (mt lam b K (r • w) x * c r) := by
      have : ∀ x, mt lam b K (r • w) x * c r = wI lam b K fun φ => φ x * Real.sin (r * lin w φ) := fun x => by
        unfold mt; simp only [lin_smul]; exact div_mul_cancel₀ _ cr.ne'
      simp only [this]
      unfold wI
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun x _ => (tame_int hl K ((Tame.coord x).mul (by simpa only [lin_smul] using tame_sin (r • w)))).const_mul _]
      congr 1; ext φ
      have : ∀ q : ℝ, lin w φ * q * weight lam b K φ = ∑ x, w x * (φ x * q * weight lam b K φ) := fun q => by unfold Src.lin; rw [sum_mul, sum_mul]; exact sum_congr rfl fun _ _ => by ring
      exact this _
    have le : wI lam b K (fun φ => lin w φ * Real.sin (r * lin w φ)) ≤ κ * c r := by
      rw [e, hκ, mul_sum, sum_mul]
      refine sum_le_sum fun x _ => ?_
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (m x) cr.le) (w0 x)
      linarith
    have := mul_le_mul_of_nonneg_right le (Real.exp_pos (κ * r)).le
    linarith
  have := mono (Set.left_mem_Icc.2 s0) (Set.right_mem_Icc.2 s0) s0
  have c0 : c 0 = wI lam b K fun _ => 1 := by simp [hc]
  dsimp only at this
  rw [c0, mul_zero, Real.exp_zero, mul_one] at this
  exact absurd ((wI_one_pos hl b K).trans_le this) (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hs0 (Real.exp_pos _).le))

/-- **The Laplace transform for signed sources.** -/
theorem laplace {h : V → ℝ} (hh : ∀ x, |h x| ≤ Θ * w x) : |Real.log (avg lam b K fun φ => Real.exp (lin h φ)) - (∑ x, h x * ∑ z, PhiFour.S2 lam b K x z * h z) / 2| ≤ 8 * A ^ 3 * B * Θ ^ 4 * ∑ x, w x * u x := by
  have P := pos_iff hl w (fun r r0 r1 => zero_free hl hK sK u0 w0 A0 B0 Θ0 hA hB hs r0 r1) Θ0.le
  have m := mt_small hl hK sK u0 w0 A0 B0 Θ0 hA hB hs Θ0.le le_rfl fun q q0 q1 => zero_free hl hK sK u0 w0 A0 B0 Θ0 hA hB hs q0 q1
  have y0 : ∀ x, 0 ≤ (Θ • w) x := fun x => mul_nonneg Θ0.le (w0 x)
  set Q := ∑ x, h x * ∑ z, PhiFour.S2 lam b K x z * h z with hQ
  have Zp : ∀ s : ℝ, 0 < wI lam b K fun φ => Real.exp (lin (s • h) φ) := fun s => exp_p hl b _
  have dZ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => wI lam b K fun φ => Real.exp (lin (s • h) φ)) (wI lam b K fun φ => lin h φ * Real.exp (lin (s • h) φ)) s := fun s => by
    have := Zs_deriv (b := b) (K := K) (h := h) hl (Tame.const 1) s
    have e : (fun s : ℝ => wI lam b K fun φ => Real.exp (lin (s • h) φ)) = Zs lam b K h fun _ => 1 := by ext s; simp only [Zs, one_mul, lin_smul, wI]
    rw [e]; simpa only [Zs, one_mul, lin_smul, wI] using this
  have d : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.log (wI lam b K fun φ => Real.exp (lin (s • h) φ)) - s ^ 2 * Q / 2) (∑ x, h x * (Mh lam b K (s • h) x - ∑ z, PhiFour.S2 lam b K x z * (s • h) z)) s := fun s => by
    refine (((dZ s).log (Zp s).ne').sub (((hasDerivAt_pow 2 s).mul_const Q).div_const 2)).congr_deriv ?_
    have e1 : (wI lam b K fun φ => lin h φ * Real.exp (lin (s • h) φ)) = ∑ x, h x * wI lam b K fun φ => φ x * Real.exp (lin (s • h) φ) := by
      unfold wI
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun x _ => (tame_int hl K ((Tame.coord x).mul (tame_ex (s • h)))).const_mul _]
      congr 1; ext φ
      have : ∀ q : ℝ, lin h φ * q * weight lam b K φ = ∑ x, h x * (φ x * q * weight lam b K φ) := fun q => by unfold Src.lin; rw [sum_mul, sum_mul]; exact sum_congr rfl fun _ _ => by ring
      exact this _
    have e2 : ∀ x, ∑ z, PhiFour.S2 lam b K x z * (s • h) z = s * ∑ z, PhiFour.S2 lam b K x z * h z := fun x => by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    simp only [e1, e2, mul_sub, sum_sub_distrib]
    unfold Mh
    rw [sum_div, hQ, mul_sum, sum_div]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun _ _ => by push_cast; ring
  have bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖∑ x, h x * (Mh lam b K (s • h) x - ∑ z, PhiFour.S2 lam b K x z * (s • h) z)‖ ≤ 8 * A ^ 3 * B * Θ ^ 4 * ∑ x, w x * u x := fun s hs' => by
    have hh' : ∀ x, |(s • h) x| ≤ (Θ • w) x := fun x => by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_of_nonneg hs'.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs'.2).trans (hh x)
    rw [Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [abs_mul]
    have a := mean_lin hl hK sK y0 hh' P x
    have a2 : ∑ z, PhiFour.S2 lam b K x z * (lam z * mt lam b K (Θ • w) z ^ 3) ≤ (2 * A * Θ) ^ 3 * (B * u x) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB x) (by positivity))
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      have p := pow_le_pow_left₀ (mt_nonneg hl hK sK y0 P z) (m z) 3
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p (hl z).le) (S2_nonneg (b := b) hl hK x z)
      linarith [this]
    refine (mul_le_mul (hh x) (a.trans a2) (abs_nonneg _) (mul_nonneg Θ0.le (w0 x))).trans (le_of_eq ?_)
    ring
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun s _ => (d s).hasDerivWithinAt) bd (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have l0 : ∀ φ : V → ℝ, lin (0 : V → ℝ) φ = 0 := fun φ => by unfold Src.lin; simp
  simp only [one_smul, zero_smul, l0, Real.exp_zero, sub_zero, norm_one, mul_one, one_pow, one_mul] at this
  rw [avg_eq, Real.log_div (exp_p hl b h).ne' (wI_one_pos hl b K).ne', ← Real.norm_eq_abs]
  refine (le_of_eq ?_).trans this
  congr 1; ring

end DSTriviality.Urs
