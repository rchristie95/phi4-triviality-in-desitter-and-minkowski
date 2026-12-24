module

public import DSTriviality.BridgeSphere2
public import DSTriviality.Weak
public import DSTriviality.StatementSphere3

/-!
# The sphere with an offset `t` such that `t S₀ → 0`

`SP_close`: the second moment `S` of the total average at offset `s` is at most `S₀ (1 + C M² s S₀)`.  From Griffiths' inequality `S ≥ S₀`.  So `S/S₀ → 1` if `s S₀ → 0`, and the variances of all averages have the same limits as at `t = 0`
(`var_diff`, `ratio_lim`).  With `ising_small'`, `phi_small'` the averages have the same limits in law: `ising_off`, `phi_off`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (Om Om_pos)

variable {G₀ : Z4 → ℝ} {J : ℝ≥0} {a s : ℝ} {G : Z4 → Z4 → ℝ≥0∞}

lemma SI_iter (G : Z4 → Z4 → ℝ≥0∞) (a : ℝ) : SI G a = ∑' x, ∑' y, (omw a x : ℝ≥0∞) * omw a y * G x y := by
  unfold SI; exact tsum_prod (f := fun x y => (omw a x : ℝ≥0∞) * omw a y * G x y)

/-- **The second moment moves little**, if `s S₀` is small. -/
theorem SP_close (ha : 0 < a) (h1 : a ≤ 1) (s0 : 0 ≤ s) (even : ∀ v, G₀ (-v) = G₀ v) (add : Added G₀ J s a G) {M : ℝ≥0}
    (R0 : ∀ x, ENNReal.ofReal (a ^ 2 * J) * HI (flat G₀) a x ≤ M * SP J (flat G₀) a * ENNReal.ofReal (Om a x))
    (R : ∀ x, ENNReal.ofReal (a ^ 2 * J) * HI G a x ≤ (2 * M : ℝ≥0) * SP J (flat G₀) a * ENNReal.ofReal (Om a x)) :
    SP J G a ≤ SP J (flat G₀) a + ENNReal.ofReal 3317760000 * M ^ 2 * (ENNReal.ofReal s * SP J (flat G₀) a) * SP J (flat G₀) a := by
  have J0 : (0 : ℝ) ≤ J := J.2
  set S := SP J (flat G₀) a with hS
  set A := ENNReal.ofReal (a ^ 2 * J) with hA
  have a6 : ENNReal.ofReal (a ^ 6 * J) = ENNReal.ofReal (a ^ 4) * A := by rw [hA, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  -- the sum over the two legs
  have legs : SI G a ≤ SI (flat G₀) a + ∑' u, ∑' w, HI (flat G₀) a u * vv J s a u w * HI G a w := by
    rw [SI_iter, SI_iter]
    calc _ ≤ ∑' x, ∑' y, ((omw a x : ℝ≥0∞) * omw a y * flat G₀ x y + ∑' u, ∑' w, (flat G₀ u x * omw a x) * vv J s a u w * (G w y * omw a y)) := by
          refine _root_.tsum_le_tsum fun x => _root_.tsum_le_tsum fun y => (mul_le_mul_right (add x y) _).trans_eq ?_
          rw [mul_add, ← ENNReal.tsum_mul_left]
          congr 1
          refine tsum_congr fun u => ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun w => by rw [flat_symm even x u]; ring
      _ = _ := by
          simp only [_root_.tsum_add]
          congr 1
          have : ∀ x, ∑' y, ∑' u, ∑' w, flat G₀ u x * omw a x * vv J s a u w * (G w y * omw a y) = ∑' u, ∑' w, flat G₀ u x * omw a x * vv J s a u w * HI G a w := fun x => by
            rw [_root_.tsum_comm]
            refine tsum_congr fun u => ?_
            rw [_root_.tsum_comm]
            exact tsum_congr fun w => ENNReal.tsum_mul_left
          simp only [this]
          rw [_root_.tsum_comm]
          refine tsum_congr fun u => ?_
          rw [_root_.tsum_comm]
          refine tsum_congr fun w => ?_
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]; rfl
  -- one term
  have term : ∀ u w, ENNReal.ofReal (a ^ 4) * A * (HI (flat G₀) a u * vv J s a u w * HI G a w) ≤ if nrm (u - w) ≤ 1 then ENNReal.ofReal 512 * M ^ 2 * (ENNReal.ofReal s * S) * S * ENNReal.ofReal (a ^ 4 * Om a w ^ 4) else 0 := fun u w => by
    unfold vv
    split_ifs with k
    · have o := Om_near ha h1 k
      have pu := Om_pos a u
      have pw := Om_pos a w
      have c : Om a u * (Om a u * Om a w) * Om a w ≤ 256 * Om a w ^ 4 := by
        calc _ ≤ (16 * Om a w) * ((16 * Om a w) * Om a w) * Om a w := by gcongr
          _ = _ := by ring
      calc _ = ENNReal.ofReal (a ^ 4) * ENNReal.ofReal s * ENNReal.ofReal (Om a u * Om a w) * (A * HI (flat G₀) a u) * (A * HI G a w) := by
            rw [ENNReal.ofReal_mul (by positivity) (q := Om a u * Om a w), ENNReal.ofReal_mul s0]; ring
        _ ≤ ENNReal.ofReal (a ^ 4) * ENNReal.ofReal s * ENNReal.ofReal (Om a u * Om a w) * (M * S * ENNReal.ofReal (Om a u)) * ((2 * M : ℝ≥0) * S * ENNReal.ofReal (Om a w)) :=
            mul_le_mul' (mul_le_mul_right (R0 u) _) (R w)
        _ = 2 * M ^ 2 * (ENNReal.ofReal s * S) * S * (ENNReal.ofReal (a ^ 4) * ENNReal.ofReal (Om a u * (Om a u * Om a w) * Om a w)) := by
            rw [show Om a u * (Om a u * Om a w) * Om a w = Om a u * Om a w * (Om a u * Om a w) by ring, ENNReal.ofReal_mul (by positivity) (q := Om a u * Om a w), ENNReal.ofReal_mul pu.le (q := Om a w)]; push_cast; ring
        _ ≤ 2 * M ^ 2 * (ENNReal.ofReal s * S) * S * (ENNReal.ofReal (a ^ 4) * ENNReal.ofReal (256 * Om a w ^ 4)) := by gcongr
        _ = _ := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity) (q := Om a w ^ 4), show ENNReal.ofReal 512 = 2 * ENNReal.ofReal 256 by
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]; norm_num]
            ring
    · simp
  calc SP J G a ≤ ENNReal.ofReal (a ^ 6 * J) * (SI (flat G₀) a + ∑' u, ∑' w, HI (flat G₀) a u * vv J s a u w * HI G a w) := mul_le_mul_right legs _
    _ = S + ∑' w, ∑' u, ENNReal.ofReal (a ^ 4) * A * (HI (flat G₀) a u * vv J s a u w * HI G a w) := by
        rw [mul_add, a6, _root_.tsum_comm]
        simp only [ENNReal.tsum_mul_left]; rw [hS, SP, a6]
    _ ≤ S + ∑' w, 81 * (ENNReal.ofReal 512 * M ^ 2 * (ENNReal.ofReal s * S) * S * ENNReal.ofReal (a ^ 4 * Om a w ^ 4)) := by
        gcongr with w
        exact near_sum w _ fun u => term u w
    _ ≤ S + 81 * (ENNReal.ofReal 512 * M ^ 2 * (ENNReal.ofReal s * S) * S * ENNReal.ofReal 80000) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        gcongr
        exact Phi4.sum_Om4 ha h1
    _ = _ := by
        rw [show ENNReal.ofReal 3317760000 = 81 * (ENNReal.ofReal 512 * ENNReal.ofReal 80000) by
          rw [show (81 : ℝ≥0∞) = ENNReal.ofReal 81 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]; norm_num]
        ring

/-- Real form: `S₀ ≤ S ≤ S₀ (1 + C s S₀)`. -/
lemma SP_real {K : ℝ≥0} (s0 : 0 ≤ s) (f0 : SP J (flat G₀) a ≠ ∞) (lo : ∀ x y, flat G₀ x y ≤ G x y)
    (up : SP J G a ≤ SP J (flat G₀) a + K * (ENNReal.ofReal s * SP J (flat G₀) a) * SP J (flat G₀) a) :
    (SP J (flat G₀) a).toReal ≤ (SP J G a).toReal ∧ (SP J G a).toReal ≤ (SP J (flat G₀) a).toReal * (1 + K * (s * (SP J (flat G₀) a).toReal)) := by
  have fr : SP J (flat G₀) a + K * (ENNReal.ofReal s * SP J (flat G₀) a) * SP J (flat G₀) a ≠ ∞ := by finiteness
  constructor
  · refine ENNReal.toReal_mono (ne_top_of_le_ne_top fr up) ?_
    unfold SP SI
    exact mul_le_mul_right (_root_.tsum_le_tsum fun q => mul_le_mul_right (lo _ _) _) _
  · refine (ENNReal.toReal_mono fr up).trans (le_of_eq ?_)
    rw [ENNReal.toReal_add f0 (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal s0, ENNReal.coe_toReal]; ring

/-- Variances of averages with `|h| ≤ M` differ by at most `M²` times the difference of the second moments of the total average. -/
lemma var_diff {g g' : Z4 → Z4 → ℝ} (le : ∀ x y, g x y ≤ g' x y) {h : Z4 → ℝ} {M : ℝ} (hh : ∀ x, |h x| ≤ M) {V V' S S' : ℝ}
    (lV : Tendsto (fun N => ∑ x ∈ zb N, ∑ y ∈ zb N, ww J a h x * ww J a h y * g x y) atTop (𝓝 V)) (lV' : Tendsto (fun N => ∑ x ∈ zb N, ∑ y ∈ zb N, ww J a h x * ww J a h y * g' x y) atTop (𝓝 V'))
    (lS : Tendsto (fun N => ∑ x ∈ zb N, ∑ y ∈ zb N, ww J a 1 x * ww J a 1 y * g x y) atTop (𝓝 S)) (lS' : Tendsto (fun N => ∑ x ∈ zb N, ∑ y ∈ zb N, ww J a 1 x * ww J a 1 y * g' x y) atTop (𝓝 S'))
    (a0 : 0 < a) : |V' - V| ≤ M ^ 2 * (S' - S) := by
  refine le_of_tendsto_of_tendsto (lV'.sub lV).abs ((lS'.sub lS).const_mul (M ^ 2)) (Eventually.of_forall fun N => ?_)
  dsimp only
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  have e : ∀ x, ww J a h x = ww J a 1 x * h x := fun x => by unfold ww; rw [Pi.one_apply, mul_one]
  have p : ∀ x, 0 ≤ ww J a 1 x := fun x => by unfold ww; have := Om_pos a x; rw [Pi.one_apply]; positivity
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hh 0)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 (le x y)), e x, e y, abs_mul, abs_mul, abs_mul, abs_of_nonneg (p x), abs_of_nonneg (p y)]
  have := sub_nonneg.2 (le x y)
  have := p x
  have := p y
  calc _ ≤ ww J a 1 x * M * (ww J a 1 y * M) * (g' x y - g x y) := by gcongr <;> exact hh _
    _ = _ := by ring

lemma ratio_lim {V V₀ S S₀ e : ℕ → ℝ} {M v : ℝ} (p : ∀ᶠ n in atTop, 0 < S₀ n) (d : ∀ᶠ n in atTop, |V n - V₀ n| ≤ M ^ 2 * (S n - S₀ n)) (lo : ∀ᶠ n in atTop, S₀ n ≤ S n ∧ S n ≤ S₀ n * (1 + e n)) (he : Tendsto e atTop (𝓝 0))
    (l : Tendsto (fun n => V₀ n / S₀ n) atTop (𝓝 v)) : Tendsto (fun n => S n / S₀ n) atTop (𝓝 1) ∧ Tendsto (fun n => V n / S n) atTop (𝓝 v) := by
  have one : Tendsto (fun n => S n / S₀ n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using he.const_add 1) ?_ ?_
    · filter_upwards [p, lo] with n p lo; rw [one_le_div p]; exact lo.1
    · filter_upwards [p, lo] with n p lo; rw [div_le_iff₀ p, mul_comm]; exact lo.2
  refine ⟨one, ?_⟩
  have z : Tendsto (fun n => (V n - V₀ n) / S₀ n) atTop (𝓝 0) := by
    have k : Tendsto (fun n => M ^ 2 * (S n / S₀ n - 1)) atTop (𝓝 0) := by simpa using (one.sub_const 1).const_mul (M ^ 2)
    refine squeeze_zero_norm' ?_ k
    filter_upwards [p, d] with n p d
    rw [Real.norm_eq_abs, abs_div, abs_of_pos p, div_le_iff₀ p]
    refine d.trans (le_of_eq ?_)
    field_simp
  have t := (z.add l).div one one_ne_zero
  rw [zero_add, div_one] at t
  refine t.congr' ?_
  filter_upwards [p, lo] with n p lo
  have := p.trans_le lo.1
  simp only [Pi.div_apply]
  field_simp; ring

end DSTriviality.Flat

set_option linter.unusedSectionVars false

namespace DSTriviality.S4

open FlatTriviality Flat Current
open Spin (Om Om_pos ising ising_law)
open GS (nphi nphi_law lieb_ising lieb_phi cp)

/-! ### Ising -/

lemma ising_box {J : ℝ≥0} {t a : ℝ} {σ : ProbabilityMeasure Conf} (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hσ : IsState J t a σ) {h : Z4 → ℝ} {M : ℝ} (hh : ∀ x, |h x| ≤ M) :
    Tendsto (fun N => ∑ x ∈ zb N, ∑ y ∈ zb N, ww J a h x * ww J a h y * (isG J t a x y).toReal) atTop (𝓝 (∫ s, Current.Phi J a h s ^ 2 ∂(σ : Measure Conf))) := by
  refine (mom_lim (ww_summable (J := J) ha h1 hh) 2 σ).congr fun N => ?_
  rw [← two_fin ht hσ]; simp only [sq]

lemma ising_S {J : ℝ≥0} {t a : ℝ} {σ : ProbabilityMeasure Conf} (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hσ : IsState J t a σ) : Sr J t a = (a ^ 3 * √J) ^ 2 * ∫ τ, sphField a 1 (inc τ) ^ 2 ∂(σ : Measure Conf) := by
  rw [← S_eq ha h1 ht hσ, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have := ising_field (J := J) (a := a) 1 σ
  rw [lat_one] at this
  simp only [this]; ring

lemma sq_unit (J : ℝ≥0) (a : ℝ) : (a ^ 3 * √J) ^ 2 = J * a ^ 6 := by rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg J)]; ring

set_option maxHeartbeats 1000000 in
/-- **The averages of the Ising field on the sphere with an offset `t_n`, `t_n S₀ → 0`.** -/
theorem ising_off {a t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) (t0 : ∀ n, 0 ≤ t n)
    (H : ∀ f g : Test, Tendsto (fun n => cov (GJ (ising 1) (Jc (ising 1))) ⌊1 / a n⌋₊ f g) atTop (𝓝 (free f g))) {μ σ : ℕ → ProbabilityMeasure Conf}
    (hμ : ∀ n, IsState (Jc (ising 1)) 0 1 (μ n)) (hσ : ∀ n, IsState (Jc (ising 1)) (t n) (a n) (σ n))
    (ts : Tendsto (fun n => t n * (Jc (ising 1) * a n ^ 6 * ∫ τ, sphField (a n) 1 (inc τ) ^ 2 ∂(μ n : Measure Conf))) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ τ, sphField (a n) 1 (inc τ) ^ 2 ∂(σ n : Measure Conf)) / ∫ τ, sphField (a n) 1 (inc τ) ^ 2 ∂(μ n : Measure Conf)) atTop (𝓝 1) ∧ ∀ f : C(S4, ℝ),
    Tendsto (fun n => ∫ s, Complex.exp (Complex.I * ((sphField (a n) f (inc s) / √(∫ τ, sphField (a n) 1 (inc τ) ^ 2 ∂(σ n : Measure Conf)) : ℝ) : ℂ)) ∂(σ n : Measure Conf)) atTop
      (𝓝 (Real.exp (-(sphCov f f) / 2))) := by
  set J := Jc (ising 1) with hJ
  have J0 : 0 < J := Jc_pos (ising_law 1) lieb_ising fin_ising bdd_ising
  have Tw := ising_two J0 le_rfl (hμ 0)
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F'⟩ := facts_crit (ising_law 1) lieb_ising fin_ising bdd_ising
  have C3 : Mono4 (GJ (ising 1) J) := F'.C3
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_ising
  obtain ⟨τ, τ0, Sig, Tr⟩ := ising_small'
  have a1 := ha.eventually_le_const one_pos
  have fl : ∀ b, flat (isG0 J) = isG J 0 b := fun b => by rw [flat_fun, isG_zero b]
  have fin : ∀ᶠ n in atTop, SP J (flat (isG0 J)) (a n) ≠ ∞ := a1.mono fun n h => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (S0_le (J := J) (a0 n) h (F.pos h2) h1.le F.C1 F.C1')
  have e0 : ∀ n, (SP J (flat (isG0 J)) (a n)).toReal = Sr J 0 (a n) := fun n => by rw [fl (a n)]; rfl
  have u0 : ∀ᶠ n in atTop, Sr J 0 (a n) = J * a n ^ 6 * ∫ τ, sphField (a n) 1 (inc τ) ^ 2 ∂(μ n : Measure Conf) := a1.mono fun n h => by rw [ising_S (a0 n) h le_rfl (is_state (a n) (hμ n)), sq_unit]
  have ts' : Tendsto (fun n => t n * Sr J 0 (a n)) atTop (𝓝 0) := ts.congr' (u0.mono fun n h => by dsimp only; rw [h])
  obtain ⟨R, T⟩ := Tr ha (t := t) (by
    filter_upwards [ts'.eventually_le_const τ0, fin] with n h f
    refine ⟨a0 n, t0 n, ?_⟩
    rw [← flat_fun, ← ENNReal.ofReal_toReal f, ← ENNReal.ofReal_mul (t0 n), e0]
    exact ENNReal.ofReal_le_ofReal h)
  set M := cR c₄ + Sig
  have lo : ∀ᶠ n in atTop, Sr J 0 (a n) ≤ Sr J (t n) (a n) ∧ Sr J (t n) (a n) ≤ Sr J 0 (a n) * (1 + ((3317760000 : ℝ).toNNReal * M ^ 2 : ℝ≥0) * (t n * Sr J 0 (a n))) := by
    filter_upwards [a1, fin, R] with n h f r
    have k := SP_close (a0 n) h (t0 n) (isG0_even J) (isG_added J (t0 n) (a n)) (M := M)
      (fun x => (resp_flat (a0 n) h (F.pos h2) h4.le F.C3 F.C4 x).trans (by gcongr; exact le_self_add))
      (fun x => (r.2.2 x).trans (by
        rw [← flat_fun]; gcongr
        exact le_trans le_add_self (le_mul_of_one_le_left (zero_le (a := M)) one_le_two)))
    have k' := SP_real (K := (3317760000 : ℝ).toNNReal * M ^ 2) (t0 n) f (bond_griff (t0 n)) (by push_cast; exact k)
    rw [e0] at k'; exact k'
  have pos : ∀ᶠ n in atTop, 0 < Sr J 0 (a n) := a1.mono fun n h => S_pos (a0 n) h le_rfl J0
  have key : ∀ f : C(S4, ℝ), Tendsto (fun n => Sr J (t n) (a n) / Sr J 0 (a n)) atTop (𝓝 1) ∧ Tendsto (fun n => (∫ s, Current.Phi J (a n) (lat (a n) f) s ^ 2 ∂(σ n : Measure Conf)) / Sr J (t n) (a n)) atTop (𝓝 (sphCov f f)) := fun f => by
    obtain ⟨M', hM⟩ := lat_bd f
    refine ratio_lim (V₀ := fun n => ∫ s, Current.Phi J (a n) (lat (a n) f) s ^ 2 ∂(μ n : Measure Conf)) (M := M') pos ?_ lo (by have := ts'.const_mul (((3317760000 : ℝ).toNNReal * M ^ 2 : ℝ≥0) : ℝ); rwa [mul_zero] at this) ?_
    · filter_upwards [a1] with n h
      have s0 := is_state (a n) (hμ n)
      have b1 := ising_box (a0 n) h le_rfl s0 (hM (a n))
      have b2 := ising_box (a0 n) h (t0 n) (hσ n) (hM (a n))
      have b3 := ising_box (a0 n) h le_rfl s0 (h := 1) (M := 1) fun x => by simp
      have b4 := ising_box (a0 n) h (t0 n) (hσ n) (h := 1) (M := 1) fun x => by simp
      rw [S_eq (a0 n) h le_rfl s0] at b3
      rw [S_eq (a0 n) h (t0 n) (hσ n)] at b4
      exact var_diff (fun x y => ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (isG_le_one (t0 n) x y)) (by rw [← fl (a n)]; exact bond_griff (t0 n) x y)) (hM (a n)) b1 b2 b3 b4 (a0 n)
    · refine (sph_lim Tw C3 (mono_top C3) ha a0 H f).congr' ?_
      filter_upwards [a1] with n h
      have v1 := ising_var C3 (a0 n) h (hμ n) (h := 1) (M := 1) fun x => by simp
      have c : 0 < a n ^ 6 * (J : ℝ) := by have := a0 n; have : (0 : ℝ) < J := J0; positivity
      rw [ising_var C3 (a0 n) h (hμ n) (hM (a n)), ← S_eq (a0 n) h le_rfl (is_state (a n) (hμ n)), v1, mul_div_mul_left _ _ c.ne']; rfl
  constructor
  · refine (key 1).1.congr' ?_
    filter_upwards [a1] with n h
    have : 0 < (a n ^ 3 * √J) ^ 2 := by have := a0 n; have : 0 < √(J : ℝ) := Real.sqrt_pos.2 J0; positivity
    rw [ising_S (a0 n) h le_rfl (is_state (a n) (hμ n)), ising_S (a0 n) h (t0 n) (hσ n), mul_div_mul_left _ _ this.ne']
  · intro f
    obtain ⟨M', hM⟩ := lat_bd f
    refine finish (key f).2 ((ising_gauss T (Eventually.of_forall hσ) (h := fun n => lat (a n) f) (fun n => hM (a n)) 1).congr' ?_)
    filter_upwards [a1] with n h
    congr 1
    · refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [← hJ, ising_field, ising_S (a0 n) h (t0 n) (hσ n), cancel J0 (a0 n), one_mul, mul_comm Complex.I]
    · rw [one_pow, mul_one]

/-! ### `φ⁴` -/

section phi
variable {l : ℝ} (hl : 0 < l) (mu : ℝ)

lemma phi_field' {l mu : ℝ} {J : ℝ≥0} {t : ℝ × ℝ} {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) {σ : ProbabilityMeasure Phi4.Cfg} (hσ : Phi4.IsState l mu J t a σ) (f : C(S4, ℝ)) :
    ∀ᵐ s ∂(σ : Measure Phi4.Cfg), Phi4.Phi J a (lat a f) s = a ^ 3 * √J * sphField a f s :=
  (Phi4.good_ae ha h1 ht hσ).mono fun s g => by
    unfold Phi4.Phi
    rw [ite_eq_left g]; exact field_eq J a f s

include hl

lemma phi_box {J : ℝ≥0} {t : ℝ × ℝ} {a : ℝ} {σ : ProbabilityMeasure Phi4.Cfg} (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hσ : Phi4.IsState l mu J t a σ) {h : Z4 → ℝ} {M : ℝ} (hh : ∀ x, |h x| ≤ M) :
    Tendsto (fun N => ∑ x ∈ zb N, ∑ y ∈ zb N, ww J a h x * ww J a h y * (Phi4.phG l mu J t a x y).toReal) atTop (𝓝 (∫ s, Phi4.Phi J a h s ^ 2 ∂(σ : Measure Phi4.Cfg))) := by
  refine (Phi4.mom_lim ha h1 ht hσ hh 2).congr fun N => ?_
  rw [← Phi4.two_fin ht hσ]; simp only [sq, Phi4.PN]

lemma phi_S {J : ℝ≥0} {t : ℝ × ℝ} {a : ℝ} {σ : ProbabilityMeasure Phi4.Cfg} (ha : 0 < a) (h1 : a ≤ 1) (ht : 0 ≤ t) (hσ : Phi4.IsState l mu J t a σ) : Phi4.Sr l mu J t a = (a ^ 3 * √J) ^ 2 * ∫ τ, sphField a 1 τ ^ 2 ∂(σ : Measure Phi4.Cfg) := by
  rw [← Phi4.S_eq ha h1 ht hσ, ← integral_const_mul]
  refine integral_congr_ae ((phi_field' ha h1 ht hσ 1).mono fun σ h => ?_)
  rw [lat_one] at h
  simp only [h]; ring

set_option maxHeartbeats 1000000 in
/-- **The averages of the `φ⁴` field on the sphere with an offset `t_n`, `t_n S₀ → 0`.** -/
theorem phi_off {a : ℕ → ℝ} {t : ℕ → ℝ × ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) (t0 : ∀ n, 0 ≤ t n)
    (H : ∀ f g : Test, Tendsto (fun n => cov (GJ (nphi l mu) (Jc (nphi l mu))) ⌊1 / a n⌋₊ f g) atTop (𝓝 (free f g))) {μ σ : ℕ → ProbabilityMeasure Phi4.Cfg}
    (hμ : ∀ n, Phi4.IsState l mu (Jc (nphi l mu)) 0 1 (μ n)) (hσ : ∀ n, Phi4.IsState l mu (Jc (nphi l mu)) (t n) (a n) (σ n))
    (ts : Tendsto (fun n => ((t n).1 + (t n).2) * (Jc (nphi l mu) * a n ^ 6 * ∫ τ, sphField (a n) 1 τ ^ 2 ∂(μ n : Measure Phi4.Cfg))) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ τ, sphField (a n) 1 τ ^ 2 ∂(σ n : Measure Phi4.Cfg)) / ∫ τ, sphField (a n) 1 τ ^ 2 ∂(μ n : Measure Phi4.Cfg)) atTop (𝓝 1) ∧ ∀ f : C(S4, ℝ),
    Tendsto (fun n => ∫ s, Complex.exp (Complex.I * ((sphField (a n) f s / √(∫ τ, sphField (a n) 1 τ ^ 2 ∂(σ n : Measure Phi4.Cfg)) : ℝ) : ℂ)) ∂(σ n : Measure Phi4.Cfg)) atTop
      (𝓝 (Real.exp (-(sphCov f f) / 2))) := by
  set J := Jc (nphi l mu) with hJ
  have J0 : 0 < J := Jc_pos (nphi_law hl) (lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have Tw := phi_two hl J0 le_rfl (hμ 0)
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F'⟩ := facts_crit (nphi_law hl) (lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have C3 : Mono4 (GJ (nphi l mu) J) := F'.C3
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi hl mu
  obtain ⟨τ, τ0, Sig, Tr⟩ := phi_small' hl mu
  have a1 := ha.eventually_le_const one_pos
  have fl : ∀ b, flat (Phi4.phG0 l mu J) = Phi4.phG l mu J 0 b := fun b => by rw [Phi4.flat_fun hl, Phi4.phG_zero b]
  have fin : ∀ᶠ n in atTop, SP J (flat (Phi4.phG0 l mu J)) (a n) ≠ ∞ := a1.mono fun n h => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (S0_le (J := J) (a0 n) h (F.pos h2) h1.le F.C1 F.C1')
  have e0 : ∀ n, (SP J (flat (Phi4.phG0 l mu J)) (a n)).toReal = Phi4.Sr l mu J 0 (a n) := fun n => by rw [fl (a n)]; rfl
  have u0 : ∀ᶠ n in atTop, Phi4.Sr l mu J 0 (a n) = J * a n ^ 6 * ∫ τ, sphField (a n) 1 τ ^ 2 ∂(μ n : Measure Phi4.Cfg) := a1.mono fun n h => by rw [phi_S hl mu (a0 n) h le_rfl (ph_state (a n) (hμ n)), sq_unit]
  have ts' : Tendsto (fun n => ((t n).1 + (t n).2) * Phi4.Sr l mu J 0 (a n)) atTop (𝓝 0) := ts.congr' (u0.mono fun n h => by dsimp only; rw [h])
  obtain ⟨R, T⟩ := Tr ha (t := t) (by
    filter_upwards [ts'.eventually_le_const τ0, fin] with n h f
    refine ⟨a0 n, t0 n, ?_⟩
    rw [← Phi4.flat_fun hl, ← ENNReal.ofReal_toReal f, ← ENNReal.ofReal_mul (add_nonneg (t0 n).1 (t0 n).2), e0]
    exact ENNReal.ofReal_le_ofReal h)
  set M := cR c₄ + Sig
  have lo : ∀ᶠ n in atTop, Phi4.Sr l mu J 0 (a n) ≤ Phi4.Sr l mu J (t n) (a n) ∧ Phi4.Sr l mu J (t n) (a n) ≤ Phi4.Sr l mu J 0 (a n) * (1 + ((3317760000 : ℝ).toNNReal * M ^ 2 : ℝ≥0) * (((t n).1 + (t n).2) * Phi4.Sr l mu J 0 (a n))) := by
    filter_upwards [a1, fin, R] with n h f r
    have k := SP_close (a0 n) h (add_nonneg (t0 n).1 (t0 n).2) (phG0_even hl mu J) (phG_added hl mu J (t0 n) (a n)) (M := M)
      (fun x => (resp_flat (a0 n) h (F.pos h2) h4.le F.C3 F.C4 x).trans (by gcongr; exact le_self_add))
      (fun x => (r.2.2 x).trans (by
        rw [← Phi4.flat_fun hl]; gcongr
        exact le_trans le_add_self (le_mul_of_one_le_left (zero_le (a := M)) one_le_two)))
    have k' := SP_real (K := (3317760000 : ℝ).toNNReal * M ^ 2) (add_nonneg (t0 n).1 (t0 n).2) f (Phi4.bond_griff hl (t0 n)) (by push_cast; exact k)
    rw [e0] at k'; exact k'
  have pos : ∀ᶠ n in atTop, 0 < Phi4.Sr l mu J 0 (a n) := a1.mono fun n h => Phi4.S_pos hl (a0 n) h le_rfl J0
  have key : ∀ f : C(S4, ℝ), Tendsto (fun n => Phi4.Sr l mu J (t n) (a n) / Phi4.Sr l mu J 0 (a n)) atTop (𝓝 1) ∧ Tendsto (fun n => (∫ s, Phi4.Phi J (a n) (lat (a n) f) s ^ 2 ∂(σ n : Measure Phi4.Cfg)) / Phi4.Sr l mu J (t n) (a n)) atTop (𝓝 (sphCov f f)) := fun f => by
    obtain ⟨M', hM⟩ := lat_bd f
    refine ratio_lim (V₀ := fun n => ∫ s, Phi4.Phi J (a n) (lat (a n) f) s ^ 2 ∂(μ n : Measure Phi4.Cfg)) (M := M') pos ?_ lo (by have := ts'.const_mul (((3317760000 : ℝ).toNNReal * M ^ 2 : ℝ≥0) : ℝ); rwa [mul_zero] at this) ?_
    · filter_upwards [a1] with n h
      have s0 := ph_state (a n) (hμ n)
      have b1 := phi_box hl mu (a0 n) h le_rfl s0 (hM (a n))
      have b2 := phi_box hl mu (a0 n) h (t0 n) (hσ n) (hM (a n))
      have b3 := phi_box hl mu (a0 n) h le_rfl s0 (h := 1) (M := 1) fun x => by simp
      have b4 := phi_box hl mu (a0 n) h (t0 n) (hσ n) (h := 1) (M := 1) fun x => by simp
      rw [Phi4.S_eq (a0 n) h le_rfl s0] at b3
      rw [Phi4.S_eq (a0 n) h (t0 n) (hσ n)] at b4
      exact var_diff (fun x y => ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Phi4.phG_le hl (t0 n) x y)) (by rw [← fl (a n)]; exact Phi4.bond_griff hl (t0 n) x y)) (hM (a n)) b1 b2 b3 b4 (a0 n)
    · refine (sph_lim Tw C3 (mono_top C3) ha a0 H f).congr' ?_
      filter_upwards [a1] with n h
      have v1 := phi_var hl mu C3 (a0 n) h (hμ n) (h := 1) (M := 1) fun x => by simp
      have c : 0 < a n ^ 6 * (J : ℝ) := by have := a0 n; have : (0 : ℝ) < J := J0; positivity
      rw [phi_var hl mu C3 (a0 n) h (hμ n) (hM (a n)), ← Phi4.S_eq (a0 n) h le_rfl (ph_state (a n) (hμ n)), v1, mul_div_mul_left _ _ c.ne']; rfl
  constructor
  · refine (key 1).1.congr' ?_
    filter_upwards [a1] with n h
    have : 0 < (a n ^ 3 * √J) ^ 2 := by have := a0 n; have : 0 < √(J : ℝ) := Real.sqrt_pos.2 J0; positivity
    rw [phi_S hl mu (a0 n) h le_rfl (ph_state (a n) (hμ n)), phi_S hl mu (a0 n) h (t0 n) (hσ n), mul_div_mul_left _ _ this.ne']
  · intro f
    obtain ⟨M', hM⟩ := lat_bd f
    refine finish (key f).2 ((Phi4.phi_gauss T (Eventually.of_forall hσ) (h := fun n => lat (a n) f) (fun n => hM (a n)) 1).congr' ?_)
    filter_upwards [a1] with n h
    congr 1
    · refine integral_congr_ae ((phi_field' (a0 n) h (t0 n) (hσ n) f).mono fun s k => ?_)
      simp only [← hJ, k, phi_S hl mu (a0 n) h (t0 n) (hσ n), cancel J0 (a0 n), one_mul, mul_comm Complex.I]
    · rw [one_pow, mul_one]

end phi

end DSTriviality.S4

namespace FlatTriviality

open DSTriviality DSTriviality.Current DSTriviality.Flat DSTriviality.GS
open Spin (Om Om_pos cpl)

/-! ### The couplings of the statement -/

lemma siteK_cp (J : ℝ≥0) (t a : ℝ) (x y : Z4) : siteK J a (2 - t) x y = cp J (0, t) a x y := by
  unfold siteK cp cpl
  simp only [cf_Om]
  have q := nbr_iff x y
  by_cases n : Spin.nn x y
  · have ne : x ≠ y := fun h => Spin.nn_ne (h ▸ n)
    simp [q.2 n, n, ne]
  · by_cases e : x = y
    · subst e; simp [mt q.1 n, n]; ring
    · simp [mt q.1 n, n, e]

lemma bondK_cp (J : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) (x y : Z4) : bondK J a (2 - t) x y = cp J (t, 0) a x y := by
  unfold bondK cp cpl
  simp only [cf_Om]
  have q := nbr_iff x y
  by_cases n : Spin.nn x y
  · have := Om_pos a x
    have := Om_pos a y
    have e : 1 - a ^ 2 * (2 - t - 2) * (Om a x * Om a y) / 8 = 1 + t * a ^ 2 / 8 * (Om a x * Om a y) := by ring
    have p : 0 ≤ 1 + t * a ^ 2 / 8 * (Om a x * Om a y) := by positivity
    simp only [q.2 n, n, ite_true, e, max_eq_right p]; simp
  · simp [mt q.1 n, n]

lemma phi_stateK {l b : ℝ} (hl : 0 < l) {J : ℝ≥0} {t : ℝ × ℝ} {a : ℝ} {k : Site → Site → ℝ} (hk : ∀ x y, k x y = cp J t a x y) {σ : ProbabilityMeasure (Site → ℝ)} :
    StateK (phiSpin l b) k σ ↔ Phi4.IsState l (2 * b) J t a σ := by
  obtain rfl : k = cp J t a := by ext x y; exact hk x y
  have e : ∀ n (F : BoundedContinuousFunction (Site → ℝ) ℝ), ∫ s, F s ∂(Phi4.law (2 * b) J t a hl (zb n) : Measure Phi4.Cfg) = gibbsK (phiSpin l b) (cp J t a) (cube n) F := fun n F => by
    rw [Phi4.law_ev hl (zb n) (F := F) (f := fun φ => F (Phi4.ext (zb n) φ)) F.continuous.measurable fun φ => rfl, ← (good_phi hl b).same.1]
    rfl
  constructor
  · rintro ⟨m, hm, st⟩
    exact ⟨hl, m, hm, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => (st F).congr fun j => (e _ F).symm⟩
  · rintro ⟨_, m, hm, st⟩
    exact ⟨m, hm, fun F => (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 st F).congr fun j => e _ F⟩

lemma law_incK (J : ℝ≥0) (t a : ℝ) (n : ℕ) (F : BoundedContinuousFunction (Site → ℝ) ℝ) : ∫ σ, F (inc σ) ∂(Current.law J t a (zb n) : Measure Conf) = gibbsK isingSpin (bond J t a) (cube n) F := by
  rw [Current.law_ev J t a _ (F := fun σ => F (inc σ)) (f := fun φ' => F (Phi4.ext (zb n) φ')) ?_ fun s => ?_]
  · rfl
  · refine F.continuous.measurable.comp (measurable_pi_iff.2 fun x => ?_)
    unfold Phi4.ext
    by_cases h : x ∈ zb n
    · simp only [h, dite_true]; fun_prop
    · simp only [h, dite_false]; fun_prop
  · congr 1; ext x
    unfold inc Current.ext Phi4.ext
    split_ifs <;> rfl

lemma ising_existsK (J : ℝ≥0) (t a : ℝ) : ∃ σ, StateK isingSpin (bond J t a) σ := by
  obtain ⟨σ, m, hm, st⟩ := Current.exists_state J t a
  refine ⟨⟨(σ : Measure Conf).map inc, (Measure.isProbabilityMeasure_map_iff inc_emb.continuous.measurable.aemeasurable).2 inferInstance⟩, m, hm, fun F => ?_⟩
  change Tendsto _ _ (𝓝 (∫ φ, F φ ∂(σ : Measure Conf).map inc))
  rw [inc_emb.measurableEmbedding.integral_map]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 st (F.compContinuous ⟨inc, inc_emb.continuous⟩)).congr fun n => law_incK J t a _ F

lemma ising_stateK {J : ℝ≥0} {t : ℝ} {a : ℝ} {k : Site → Site → ℝ} (hk : ∀ x y, k x y = bond J t a x y) {σ : ProbabilityMeasure (Site → ℝ)} (h : StateK isingSpin k σ) :
    ∃ σ' : ProbabilityMeasure Conf, IsState J t a σ' ∧ (σ : Measure (Site → ℝ)) = (σ' : Measure Conf).map inc := by
  obtain ⟨m, hm, st⟩ := h
  obtain rfl : k = bond J t a := by ext x y; exact hk x y
  obtain ⟨σ', φ, hφ, k⟩ := CompactSpace.tendsto_subseq fun n => Current.law J t a (zb (m n))
  refine ⟨σ', ⟨m ∘ φ, hm.comp hφ.tendsto_atTop, k⟩, ?_⟩
  have : IsProbabilityMeasure ((σ' : Measure Conf).map inc) := (Measure.isProbabilityMeasure_map_iff inc_emb.continuous.measurable.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [inc_emb.measurableEmbedding.integral_map]
  refine tendsto_nhds_unique ((st F).comp hφ.tendsto_atTop) ?_
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 k (F.compContinuous ⟨inc, inc_emb.continuous⟩)).congr fun n => ?_
  exact law_incK J t a _ F

/-! ### The theorems -/

/-- **Ising spins with the mass in the bonds**, `M² = 2 - t_n`, `t_n S₀ → 0`. -/
theorem near_ising : SphereNear isingSpin bondK := by
  have ci := crit_iff (Spin.ising_law 1) lieb_ising fin_ising bdd_ising
  have J0 : 0 < Jc (Spin.ising 1) := Jc_pos (Spin.ising_law 1) lieb_ising fin_ising bdd_ising
  obtain ⟨E, thin, H⟩ := crit_free (Spin.ising_law 1) lieb_ising fin_ising bdd_ising dcp_ising
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_ising
  refine ⟨fun J a t hJ ht => ?_, ⟨2400000000 * C₁, fun J a μ hJ a0 a1 hμ => ?_⟩, E, thin, fun J hJ a a0 ha hE t t0 μ σ hμ hσ ts => ?_⟩
  · obtain rfl := (ci J).1 hJ
    have : bondK (Jc (Spin.ising 1)) a (2 - t) = bond (Jc (Spin.ising 1)) t a := by ext x y; rw [bondK_cp _ ht, cp_bond]
    rw [this]; exact ising_existsK _ _ _
  · obtain rfl := (ci J).1 hJ
    obtain ⟨μ', s, e⟩ := ising_state (J := Jc (Spin.ising 1)) hμ
    have u : unitS (Jc (Spin.ising 1)) a μ = Sr (Jc (Spin.ising 1)) 0 a := by
      unfold unitS
      rw [e, inc_emb.measurableEmbedding.integral_map, S4.ising_S a0 a1 le_rfl (is_state a s), S4.sq_unit]
    rw [u]
    refine ⟨S_pos a0 a1 le_rfl J0, ?_⟩
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (S0_le (J := Jc (Spin.ising 1)) a0 a1 (F.pos h2) h1.le F.C1 F.C1')
    rw [ENNReal.toReal_ofReal (by positivity), flat_fun, ← isG_zero a] at this
    exact this
  · obtain rfl := (ci J).1 hJ
    choose μ' s e using fun n => ising_state (J := Jc (Spin.ising 1)) (μ := μ n) (hμ n)
    choose σ' s' e' using fun n => ising_stateK (J := Jc (Spin.ising 1)) (t := t n) (a := a n) (fun x y => by rw [bondK_cp _ (t0 n), cp_bond]) (hσ n)
    obtain ⟨A, B⟩ := S4.ising_off ha a0 t0 (fun f g => H _ (S4.fl_top ha a0) hE f g) s s' (by
      refine ts.congr fun n => ?_
      unfold unitS; rw [e n, inc_emb.measurableEmbedding.integral_map])
    refine ⟨A.congr fun n => ?_, fun h => (B h).congr fun n => ?_⟩
    · rw [e n, e' n, inc_emb.measurableEmbedding.integral_map, inc_emb.measurableEmbedding.integral_map]
    · rw [e' n, inc_emb.measurableEmbedding.integral_map]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      unfold sphT
      simp only [e' n, inc_emb.measurableEmbedding.integral_map]

lemma near_phi {l : ℝ} (hl : 0 < l) (b : ℝ) {K : ℝ → ℝ → ℝ → Site → Site → ℝ} {i : ℝ → ℝ × ℝ} (hi : ∀ t, 0 ≤ t → 0 ≤ i t ∧ (i t).1 + (i t).2 = t)
    (hK : ∀ (J : ℝ≥0) t a x y, 0 ≤ t → K J a (2 - t) x y = cp J (i t) a x y) : SphereNear (phiSpin l b) K := by
  have g : ∀ J V F, gibbs (GS.nphi l (2 * b)) J V F = gibbs (phiSpin l b) J V F := gibbs_phi hl b
  have cc : ∀ J, Critical (phiSpin l b) J ↔ J = Jc (GS.nphi l (2 * b)) := fun J => by
    rw [← crit_iff (GS.nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)]
    unfold Critical AtMostCritical Subcrit
    simp only [g]
  have st : ∀ {μ}, State (phiSpin l b) (Jc (GS.nphi l (2 * b))) μ → Phi4.IsState l (2 * b) (Jc (GS.nphi l (2 * b))) 0 1 μ := fun {μ} hμ => by
    obtain ⟨m, hm, st⟩ := hμ
    refine ⟨hl, m, hm, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => (st F).congr fun k => ?_⟩
    rw [Phi4.law_ev hl (zb (m k)) (F := F) (f := fun φ => F (fun x => if h : x ∈ zb (m k) then φ ⟨x, h⟩ else 0)) F.continuous.measurable fun φ => rfl,
      gibbs_ev _ _ _ _ (cp_flat _), g]
    rfl
  set J' := Jc (GS.nphi l (2 * b)) with hJ'
  have J0 : 0 < J' := Jc_pos (GS.nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)
  obtain ⟨E, thin, H⟩ := crit_free (GS.nphi_law hl) (lieb_phi hl (2 * b)) (fin_phi hl _) (bdd_phi hl _) (dcp_phi hl _)
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi hl (2 * b)
  refine ⟨fun J a t hJ ht => ?_, ⟨2400000000 * C₁, fun J a μ hJ a0 a1 hμ => ?_⟩, E, thin, fun J hJ a a0 ha hE t t0 μ σ hμ hσ ts => ?_⟩
  · obtain rfl := (cc J).1 hJ
    obtain ⟨σ, h⟩ := Phi4.exists_state (mu := 2 * b) (J := J') (t := i t) (a := a) hl (hi t ht).1
    exact ⟨σ, (phi_stateK hl fun x y => hK J' t a x y ht).2 h⟩
  · obtain rfl := (cc J).1 hJ
    have u : unitS J' a μ = Phi4.Sr l (2 * b) J' 0 a := by
      unfold unitS
      rw [S4.phi_S hl (2 * b) a0 a1 le_rfl (ph_state a (st hμ)), S4.sq_unit]
    rw [u]
    refine ⟨Phi4.S_pos hl a0 a1 le_rfl J0, ?_⟩
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (S0_le (J := J') a0 a1 (F.pos h2) h1.le F.C1 F.C1')
    rw [ENNReal.toReal_ofReal (by positivity), Phi4.flat_fun hl, ← Phi4.phG_zero a] at this
    exact this
  · obtain rfl := (cc J).1 hJ
    obtain ⟨A, B⟩ := S4.phi_off hl (2 * b) (t := fun n => i (t n)) ha a0 (fun n => (hi _ (t0 n)).1) (fun f g => H _ (S4.fl_top ha a0) hE f g) (fun n => st (hμ n))
      (fun n => (phi_stateK hl fun x y => hK J' (t n) (a n) x y (t0 n)).1 (hσ n)) (ts.congr fun n => by rw [(hi _ (t0 n)).2]; rfl)
    exact ⟨A, B⟩

/-- **`φ⁴` with the mass in a site term**, `M² = 2 - t_n`, `t_n S₀ → 0`. -/
theorem near_phi_site {l : ℝ} (hl : 0 < l) (b : ℝ) : SphereNear (phiSpin l b) siteK :=
  near_phi hl b (i := fun t => (0, t)) (fun t ht => ⟨⟨le_rfl, ht⟩, zero_add t⟩) fun J t a x y _ => siteK_cp J t a x y

/-- **`φ⁴` with the mass in the bonds**, `M² = 2 - t_n`, `t_n S₀ → 0`. -/
theorem near_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : SphereNear (phiSpin l b) bondK :=
  near_phi hl b (i := fun t => (t, 0)) (fun _ ht => ⟨⟨ht, le_rfl⟩, add_zero _⟩) fun J _ a x y ht => bondK_cp J ht a x y

end FlatTriviality
