import RealTime.GapLow
import DSTriviality.SphCov
import DSTriviality.BridgeSphere

/-!
# The constant `ζ_a` and the averages on the sphere

`crit_cov_free`: under the criterion the normalised covariances at the scale `⌊1/a⌋` tend to those of the free field.
`qa_zeta`: under the criterion the variance of an average on the sphere, divided by `ζ(a)`, converges to `∬ h h/(4π²|p - q|²)`.
`cmp_s`, `cmp_S0`: for all `a ≤ 1` the constant `ζ(a)` is comparable to the sum of the two-point function over the box of size `1/a` and to the variance of the average over the sphere.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel FlatTriviality
open DSTriviality.Spin (Law gInf gV Om Om_pos)
open DSTriviality.GS (LiebLaw)
open DSTriviality.S4 (qa KK ph pa)

section crit
variable {ρ : Measure ℝ} (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ))
  {g : (Fin 4 → ℝ) → ℝ} (gl : ∀ p ∈ D0, Tendsto (fun J => Fh (GJ ρ J) p) (𝓝[<] (Jc ρ)) (𝓝 (g p)))
  (hg : ∀ x : Z4, ∫ p, g p * Real.cos (dt p x) ∂tor4 = (2 * Real.pi) ^ 4 * GJ ρ (Jc ρ) x)
include hρ hL fin bd gl hg

section lim
variable {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) (cr : ∀ k : ℝ, 0 < k → Tendsto (fun n => zc g (a n * k) / zc g (a n)) atTop (𝓝 1))
include ap a0 cr

theorem crit_cov_free (f f' : Test) : Tendsto (fun n => Flat.cov (GJ ρ (Jc ρ)) ⌊1 / a n⌋₊ f f') atTop (𝓝 (Flat.free f f')) ∧
    Tendsto (fun n => a n ^ 6 * Flat.sg (GJ ρ (Jc ρ)) ⌊1 / a n⌋₊ / zc g (a n)) atTop (𝓝 (Flat.kmu (Flat.bx 1)).toReal) := by
  obtain ⟨L, L1, hLt, aL, R1, cr', eL⟩ := to_int hρ hL fin bd gl hg ap a0 cr
  have S0 : ∀ (n : ℕ) x, 0 ≤ GJ ρ (Jc ρ) x := fun _ _ => ENNReal.toReal_nonneg
  have L0 : ∀ n, (0 : ℝ) < L n := fun n => by exact_mod_cast L1 n
  have zp : ∀ n, 0 < zc g (L n : ℝ)⁻¹ := fun n => zc_pos hρ hL fin bd gl hg (inv_pos.2 (L0 n)) ((inv_le_one_of_one_le₀ (by exact_mod_cast L1 n)).trans_lt (by linarith [Real.pi_gt_three]))
  have Np : ∀ n, 0 < zc g (L n : ℝ)⁻¹ * L n ^ 6 := fun n => mul_pos (zp n) (by have := L0 n; positivity)
  have B := fun (m : ℕ) (hm : 1 ≤ m) k => blocks_a hρ hL fin bd gl hg L1 hLt cr' hm k
  refine ⟨(cov_free (S := fun _ => GJ ρ (Jc ρ)) S0 hLt Np B f f').congr' (eL.mono fun n hn => by rw [hn]), ?_⟩
  have s := ((sg_lim (S := fun _ => GJ ρ (Jc ρ)) S0 hLt Np B).mul R1).mul (aL.pow 6)
  rw [one_pow, mul_one, mul_one] at s
  refine s.congr' (eL.mono fun n hn => ?_)
  dsimp only
  rw [← hn]
  have gen : ∀ A z l y a : ℝ, z ≠ 0 → l ≠ 0 → A / (z * l ^ 6) * (z / y) * (a * l) ^ 6 = a ^ 6 * A / y := fun A z l y a h1 h2 => by field_simp
  exact gen _ _ _ _ _ (zp n).ne' (L0 n).ne'

/-- **Averages on the sphere in units of `ζ(a)`.** -/
theorem qa_zeta (T : Two (GJ ρ (Jc ρ))) (h : C(FlatTriviality.S4, ℝ)) : Tendsto (fun n => a n ^ 6 * qa (GJ ρ (Jc ρ)) (a n) (fun x => h (S4.sp (pa (a n) x))) / zc g (a n)) atTop
    (𝓝 (∫ z : FlatTriviality.S4 × FlatTriviality.S4, h z.1 * h z.2 * green z.1 z.2 ∂area.prod area)) := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F'⟩ := facts_crit hρ hL fin bd
  have C3 : Mono4 (GJ ρ (Jc ρ)) := F'.C3
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
  have A := S4.qa_lim T C3 (S4.mono_top C3) a0 ap (fun f f' => (crit_cov_free hρ hL fin bd gl hg ap a0 cr f f').1) (h := fun y => h (S4.sp y)) (h.continuous.comp S4.sp_cont) (M := M) fun y => hM _ (Set.mem_univ _)
  have s := (crit_cov_free hρ hL fin bd gl hg ap a0 cr 0 0).2
  have e : KK (fun y => h (S4.sp y)) * (Flat.kmu (Flat.bx 1)).toReal = ∫ z : FlatTriviality.S4 × FlatTriviality.S4, h z.1 * h z.2 * green z.1 z.2 ∂area.prod area := by
    unfold KK
    rw [div_mul_cancel₀ _ bx_pos.ne', S4.chart_cov]
  have := A.mul s
  rw [e] at this
  refine this.congr fun n => ?_
  have p := (Flat.sg_pos (L := ⌊1 / a n⌋₊) T).ne'
  field_simp

end lim

/-- The scale `⌊1/a⌋` and the constants there. -/
lemma scale_z {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) : ∃ L : ℕ, L = ⌊1 / a⌋₊ ∧ 1 ≤ L ∧ a * L ≤ 1 ∧ 1 ≤ 2 * (a * L) ∧ zc g a ≤ ((L : ℝ)⁻¹) ^ 2 * g (ax1 (L : ℝ)⁻¹) ∧ ((L : ℝ)⁻¹) ^ 2 * g (ax1 (L : ℝ)⁻¹) ≤ Real.pi ^ 2 * zc g a := by
  have pi3 := Real.pi_gt_three
  have h1 : 1 ≤ 1 / a := (one_le_div a0).2 a1
  set L := ⌊1 / a⌋₊ with hLd
  have L1 : 1 ≤ L := Nat.le_floor (by exact_mod_cast h1)
  have L0 : (1 : ℝ) ≤ L := by exact_mod_cast L1
  have Lp : (0 : ℝ) < L := by linarith
  have u1 : a * L ≤ 1 := by
    have := Nat.floor_le (show 0 ≤ 1 / a by positivity)
    have := mul_le_mul_of_nonneg_left this a0.le
    rwa [mul_one_div_cancel a0.ne'] at this
  have u2 : 1 ≤ 2 * (a * L) := by
    have := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (1 / a)).le a0.le
    rw [mul_one_div_cancel a0.ne'] at this
    have : a * 1 ≤ a * L := mul_le_mul_of_nonneg_left L0 a0.le
    linarith
  have i0 := inv_pos.2 Lp
  have i1 := inv_le_one_of_one_le₀ L0
  have la : a ≤ (L : ℝ)⁻¹ := by rwa [← one_div, le_div_iff₀ Lp]
  have l2 : (L : ℝ)⁻¹ ≤ 2 * a := by rw [← one_div, div_le_iff₀ Lp]; linarith
  have g0 := (g_pos hρ hL fin bd gl hg i0 (by linarith)).le
  have m1 := zc_mono hρ hL fin bd gl a0 la (by linarith)
  have m2 := (zc_mono hρ hL fin bd gl i0 l2 (by linarith)).trans (zc_two hρ hL fin bd gl a0 (by linarith))
  refine ⟨L, rfl, L1, u1, u2, m1.trans ?_, ?_⟩
  · have c := Real.one_sub_sq_div_two_le_cos (x := (L : ℝ)⁻¹)
    exact mul_le_mul_of_nonneg_right (by linarith) g0
  · have c := mul_le_mul_of_nonneg_right (two_cos_low i0.le (by linarith)) g0
    have d := c.trans m2
    have pi0 : 0 < Real.pi ^ 2 := by positivity
    have e : 4 / Real.pi ^ 2 * ((L : ℝ)⁻¹) ^ 2 * g (ax1 (L : ℝ)⁻¹) = 4 * (((L : ℝ)⁻¹) ^ 2 * g (ax1 (L : ℝ)⁻¹)) / Real.pi ^ 2 := by ring
    rw [e, div_le_iff₀ pi0] at d
    linarith

omit hg in
/-- The bounds of Section `GapLow` at the critical coupling. -/
lemma crit_bounds {L : ℕ} (L1 : 1 ≤ L) : cLo * g (ax1 (L : ℝ)⁻¹) ≤ chiB (GJ ρ (Jc ρ)) L ∧ chiB (GJ ρ (Jc ρ)) L ≤ 4 * cUp * g (ax1 (L : ℝ)⁻¹) ∧
    cLo * ((L : ℝ) ^ 4 * g (ax1 (L : ℝ)⁻¹)) ≤ Flat.sg (GJ ρ (Jc ρ)) L := by
  have nbt := nb hρ hL fin bd gl
  have L0 : (1 : ℝ) ≤ L := by exact_mod_cast L1
  have Lp : (0 : ℝ) < L := by linarith
  have G := gl _ (D0_ax (inv_pos.2 Lp) ((inv_le_one_of_one_le₀ L0).trans_lt (by linarith [Real.pi_gt_three])))
  have ev := ev_fld hρ hL fin bd gl
  have X : Tendsto (fun J => chiB (GJ ρ J) L) (𝓝[<] (Jc ρ)) (𝓝 (chiB (GJ ρ (Jc ρ)) L)) := tendsto_finsetSum _ fun x _ => SS_left hρ hL fin bd x
  have Y : Tendsto (fun J => Flat.sg (GJ ρ J) L) (𝓝[<] (Jc ρ)) (𝓝 (Flat.sg (GJ ρ (Jc ρ)) L)) := tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => SS_left hρ hL fin bd _
  refine ⟨le_of_tendsto_of_tendsto (G.const_mul _) X (ev.mono fun J h => chi_ge h.1 L1), le_of_tendsto_of_tendsto X (G.const_mul _) (ev.mono fun J h => ?_),
    le_of_tendsto_of_tendsto ((G.const_mul _).const_mul _) Y (ev.mono fun J h => sg_ge h.1 L1)⟩
  have := chi_grow h.1 h.2 L1 le_rfl
  rwa [div_self Lp.ne', one_pow, mul_one] at this

/-- **`s` and `ζ(a)` are comparable**, with universal constants. -/
theorem cmp_s {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) : cLo / 4 * zc g a ≤ a ^ 2 * chiB (GJ ρ (Jc ρ)) ⌊1 / a⌋₊ ∧ a ^ 2 * chiB (GJ ρ (Jc ρ)) ⌊1 / a⌋₊ ≤ 4 * cUp * Real.pi ^ 2 * zc g a := by
  obtain ⟨L, e, L1, u1, u2, h1, h2⟩ := scale_z hρ hL fin bd gl hg a0 a1
  obtain ⟨b1, b2, -⟩ := crit_bounds hρ hL fin bd gl L1
  rw [← e]
  have Lp : (0 : ℝ) < L := by exact_mod_cast L1
  set N := g (ax1 (L : ℝ)⁻¹)
  have N0 : 0 ≤ N := (g_pos hρ hL fin bd gl hg (inv_pos.2 Lp) ((inv_le_one_of_one_le₀ (by exact_mod_cast L1)).trans_lt (by linarith [Real.pi_gt_three]))).le
  have c0 := cLo_pos
  have C0 := cUp_nonneg
  have t1 : a ^ 2 ≤ ((L : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ a0.le (by rwa [← one_div, le_div_iff₀ Lp]) 2
  have t2 : ((L : ℝ)⁻¹) ^ 2 ≤ 4 * a ^ 2 := by
    have : (L : ℝ)⁻¹ ≤ 2 * a := by rw [← one_div, div_le_iff₀ Lp]; linarith
    exact (pow_le_pow_left₀ (by positivity) this 2).trans_eq (by ring)
  constructor
  · calc cLo / 4 * zc g a ≤ cLo / 4 * (((L : ℝ)⁻¹) ^ 2 * N) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ cLo / 4 * (4 * a ^ 2 * N) := by gcongr
      _ = a ^ 2 * (cLo * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b1 (by positivity)
  · calc _ ≤ ((L : ℝ)⁻¹) ^ 2 * (4 * cUp * N) := mul_le_mul t1 b2 (sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)
      _ = 4 * cUp * (((L : ℝ)⁻¹) ^ 2 * N) := by ring
      _ ≤ 4 * cUp * (Real.pi ^ 2 * zc g a) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring

/-- **The variance of the average over the sphere and `ζ(a)` are comparable**, with universal constants. -/
theorem cmp_S0 (T : Two (GJ ρ (Jc ρ))) {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) : cLo / 64 * (2 / 5) ^ 6 * zc g a ≤ a ^ 6 * qa (GJ ρ (Jc ρ)) a 1 ∧
    a ^ 6 * qa (GJ ρ (Jc ρ)) a 1 ≤ 500000000000 * cSl * (4 * cUp * Real.pi ^ 2) * zc g a := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F'⟩ := facts_crit hρ hL fin bd
  have C3 : Mono4 (GJ ρ (Jc ρ)) := F'.C3
  obtain ⟨L, e, L1, u1, u2, h1, h2⟩ := scale_z hρ hL fin bd gl hg a0 a1
  obtain ⟨b1, b2, b3⟩ := crit_bounds hρ hL fin bd gl L1
  have Lp : (0 : ℝ) < L := by exact_mod_cast L1
  set N := g (ax1 (L : ℝ)⁻¹)
  have N0 : 0 ≤ N := (g_pos hρ hL fin bd gl hg (inv_pos.2 Lp) ((inv_le_one_of_one_le₀ (by exact_mod_cast L1)).trans_lt (by linarith [Real.pi_gt_three]))).le
  have c0 := cLo_pos
  have C0 := cUp_nonneg
  have cs := cSl_pos
  have G0 : ∀ v, 0 ≤ GJ ρ (Jc ρ) v := fun v => (T.pos v).le
  have sm := S4.ph_sum a0 a1 G0 (S4.mono_top C3)
  have q1 : qa (GJ ρ (Jc ρ)) a 1 = ∑' q, ph (GJ ρ (Jc ρ)) a q := tsum_congr fun q => by simp
  have t2 : (L : ℝ)⁻¹ ≤ 2 * a := by rw [← one_div, div_le_iff₀ Lp]; linarith
  constructor
  · have O : ∀ x ∈ zb L, 2 / 5 ≤ Om a x := fun x hx => by
      unfold Om
      have s : a ^ 2 * ∑ l, (x l : ℝ) ^ 2 ≤ 4 := by
        have : ∀ l, a ^ 2 * (x l : ℝ) ^ 2 ≤ 1 := fun l => by
          have k := nrm_le.1 (mem_zb.1 hx) l
          have k2 : |(x l : ℝ)| ≤ L := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast k
          rw [← mul_pow, ← sq_abs, abs_mul, abs_of_pos a0]
          exact pow_le_one₀ (by positivity) ((mul_le_mul_of_nonneg_left k2 a0.le).trans u1)
        rw [mul_sum]
        exact (sum_le_card_nsmul _ _ 1 fun l _ => this l).trans_eq (by simp)
      gcongr
      linarith
    have low : (2 / 5) ^ 6 * Flat.sg (GJ ρ (Jc ρ)) L ≤ qa (GJ ρ (Jc ρ)) a 1 := by
      rw [q1]
      refine le_trans ?_ (sm.sum_le_tsum (zb L ×ˢ zb L) fun q _ => S4.ph_nonneg G0 q)
      rw [sum_product]
      unfold Flat.sg
      rw [mul_sum]
      refine sum_le_sum fun x hx => ?_
      rw [mul_sum]
      refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_right ?_ (G0 _)
      calc ((2 : ℝ) / 5) ^ 6 = (2 / 5) ^ 3 * (2 / 5) ^ 3 := by ring
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) (O x hx) 3) (pow_le_pow_left₀ (by norm_num) (O y hy) 3) (by positivity) (pow_nonneg (Om_pos _ _).le 3)
    have t3 : ((L : ℝ)⁻¹) ^ 6 ≤ 64 * a ^ 6 := (pow_le_pow_left₀ (by positivity) t2 6).trans_eq (by ring)
    calc cLo / 64 * (2 / 5) ^ 6 * zc g a ≤ cLo / 64 * (2 / 5) ^ 6 * (((L : ℝ)⁻¹) ^ 2 * N) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((L : ℝ)⁻¹) ^ 6 * (1 / 64 * (2 / 5) ^ 6 * (cLo * ((L : ℝ) ^ 4 * N))) := by field_simp
      _ ≤ 64 * a ^ 6 * (1 / 64 * (2 / 5) ^ 6 * (cLo * ((L : ℝ) ^ 4 * N))) := mul_le_mul_of_nonneg_right t3 (by positivity)
      _ = a ^ 6 * ((2 / 5) ^ 6 * (cLo * ((L : ℝ) ^ 4 * N))) := by ring
      _ ≤ a ^ 6 * ((2 / 5) ^ 6 * Flat.sg (GJ ρ (Jc ρ)) L) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)
  · have k := S0_le_chi (J := 1) a0 a1 T.pos cs.le C3 T.slide L1 (by rw [mul_comm]; exact u1)
    have X0 : 0 ≤ chiB (GJ ρ (Jc ρ)) L := sum_nonneg fun v _ => G0 v
    unfold SP at k
    rw [S4.SI_ph G0, ← ENNReal.ofReal_tsum_of_nonneg (S4.ph_nonneg G0) sm, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), ← q1] at k
    simp only [NNReal.coe_one, mul_one, one_mul] at k
    refine k.trans ?_
    have : chiB (GJ ρ (Jc ρ)) L / (L : ℝ) ^ 2 ≤ 4 * cUp * Real.pi ^ 2 * zc g a :=
      calc _ = ((L : ℝ)⁻¹) ^ 2 * chiB (GJ ρ (Jc ρ)) L := by rw [inv_pow, div_eq_inv_mul]
        _ ≤ ((L : ℝ)⁻¹) ^ 2 * (4 * cUp * N) := mul_le_mul_of_nonneg_left b2 (by positivity)
        _ = 4 * cUp * (((L : ℝ)⁻¹) ^ 2 * N) := by ring
        _ ≤ 4 * cUp * (Real.pi ^ 2 * zc g a) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    calc _ ≤ 500000000000 * cSl * (4 * cUp * Real.pi ^ 2 * zc g a) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

end crit
end RealTime.Gap
