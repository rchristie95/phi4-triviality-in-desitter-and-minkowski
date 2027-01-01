import RealTime.AdsTNoise
import RealTime.AdsTRun

/-!
# The limit on the half-space below the critical coupling

`half_low`: the covariance on the half-space is at least the flat one minus the image term and a term with the masses.  `white_lower`: both are small below the critical coupling, for bounded masses, so the limit covariance
is exactly `(1/16) ∫ z⁻⁶ f h`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
open FlatTriviality DSTriviality DSTriviality.Flat DSTriviality.OS DSTriviality.Dom
open DSTriviality.Current (Z4 zb nrm nrm_le mem_zb zb_card le_nrm nrm_sub_le nrm_zero chiB)
open DSTriviality.Phi4 (Cfg loc_lin)

namespace RealTime.AdsT

section two
variable {ρ : Measure ℝ} (N : Nice ρ) (A : Nadd ρ) (R : ReflLaw ρ) {J : ℝ≥0} (fin : ∀ x, SS ρ J x ≠ ∞) {M : ℝ} (hM : Bdd ρ J M) {k : Z4 → Z4 → ℝ} (H : Below J k HS)
include N A R fin hM H

lemma half_low {ν : ProbabilityMeasure Cfg} (h : IsLim N.law k HS ν) {s : Finset Z4} (hs : ∀ x ∈ s, HS x) {w v : Z4 → ℝ} (w0 : ∀ x, 0 ≤ w x) (v0 : ∀ x, 0 ≤ v x) {E : ℝ}
    (hE : ∀ W : Finset Z4, (∀ x ∈ W, HS x) → ∑ x ∈ s, ∑ y ∈ s, w x * v y * ∑ a ∈ W, ∑ b ∈ W, GJ ρ J (x - a) * (fl J a b - k a b) * GJ ρ J (b - y) ≤ E) :
    ∑ x ∈ s, ∑ y ∈ s, w x * v y * GJ ρ J (x - y) - ∑ x ∈ s, ∑ y ∈ s, w x * v y * GJ ρ J (x - flp y) - E ≤ ∫ σ, lin s w σ * lin s v σ ∂(ν : Measure Cfg) := by
  classical
  have fe : ∀ z : Z4, rth 0 (3, false) z = flp z := fun z => by unfold rth sgq Spin.refl flp; simp
  have hp : ∀ z : Z4, 0 < ht 0 (3, false) z ↔ HS z := fun z => by simp [ht, sgq, HS]
  have step : ∀ m, s ⊆ zb m → ∑ x ∈ s, ∑ y ∈ s, w x * v y * Spin.gV ρ (fl J) (sbox 0 (3, false) m) x y - ∑ x ∈ s, ∑ y ∈ s, w x * v y * GJ ρ J (x - flp y) - E ≤ ∫ σ, lin s w σ * lin s v σ ∂(ν : Measure Cfg) := fun m hm => by
    set W := side 0 (3, false) (sbox 0 (3, false) m) with hW
    have WD : ∀ x ∈ W, HS x := fun x hx => (hp x).1 (mem_filter.1 hx).2
    have sW : ∀ z ∈ s, z ∈ W := fun z hz => mem_filter.2 ⟨mem_union_left _ (hm hz), (hp z).2 (hs z hz)⟩
    have h0 : ∀ x y : W, x ≠ y → 0 ≤ res k W x y := fun x y h => H.off _ _ (WD x x.2) (WD y y.2) fun e => h (Subtype.ext e)
    have hl : ∀ x y : W, res k W x y ≤ res (fl J) W x y := fun x y => H.le _ _ (WD x x.2) (WD y y.2)
    have F := two_fin' A h0 hl (fun x y => H.symm _ _ (WD x x.2) (WD y y.2)) (fun x y => fl_symm _ _)
    have up : ∀ x y : W, Spin.G ρ (res (fl J) W) x y ≤ GJ ρ J ((x : Z4) - y) := fun x y => by
      rw [← gV_in x.2 y.2]; exact gV_le_lim N.law fin W x y
    have S0 : ∀ v, 0 ≤ GJ ρ J v := fun _ => ENNReal.toReal_nonneg
    have pt : ∀ x ∈ s, ∀ y ∈ s, Spin.gV ρ (fl J) (sbox 0 (3, false) m) x y ≤ Spin.gV ρ k W x y + GJ ρ J (x - flp y) + ∑ a ∈ W, ∑ b ∈ W, GJ ρ J (x - a) * (fl J a b - k a b) * GJ ρ J (b - y) := fun x hx y hy => by
      have a := R 0 (3, false) J (sbox 0 (3, false) m) (fun x hx => sbox_sym hx) x (sW x hx) y (sW y hy)
      have b := gV_le_lim N.law fin (sbox 0 (3, false) m) x (rth 0 (3, false) y)
      rw [fe] at a b
      change _ ≤ GJ ρ J (x - flp y) at b
      have d := (F ⟨x, sW x hx⟩ ⟨y, sW y hy⟩).2.2
      rw [← gV_in (k := fl J) (sW x hx) (sW y hy), ← gV_in (k := k) (sW x hx) (sW y hy)] at d
      have e : ∑ u : W, ∑ v : W, Spin.G ρ (res k W) ⟨x, sW x hx⟩ u * (res (fl J) W u v - res k W u v) * Spin.G ρ (res (fl J) W) v ⟨y, sW y hy⟩
          ≤ ∑ a ∈ W, ∑ b ∈ W, GJ ρ J (x - a) * (fl J a b - k a b) * GJ ρ J (b - y) := by
        rw [← sum_coe_sort W]
        refine sum_le_sum fun u _ => ?_
        rw [← sum_coe_sort W]
        refine sum_le_sum fun v _ => ?_
        have dl0 : 0 ≤ res (fl J) W u v - res k W u v := sub_nonneg.2 (hl u v)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (((F _ u).2.1).trans (up _ u)) dl0) (up v _) (((F v _).1).trans (F v _).2.1) (mul_nonneg (S0 _) dl0)
      change _ ≤ _ + Spin.gV ρ (fl J) (sbox 0 (3, false) m) x (flp y) at a
      linarith
    have sm := sum_le_sum fun x hx => sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (pt x hx y hy) (mul_nonneg (w0 x) (v0 y))
    simp only [mul_add, sum_add_distrib] at sm
    have hE' := hE W WD
    obtain ⟨V, hV, l⟩ := h
    refine ge_of_tendsto (lim_loc N H hM hV l ((lin_loc s w).mul (lin_loc s v))).2 ?_
    filter_upwards [hV.sub WD, hV.sub hs] with i h1 h2
    rw [law_two2 N.law _ _ h2]
    have mon : ∑ x ∈ s, ∑ y ∈ s, w x * v y * Spin.gV ρ k W x y ≤ ∑ x ∈ s, ∑ y ∈ s, w x * v y * Spin.gV ρ k (V i) x y :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (vol_mono A H h1 (hV.1 i) (sW x hx) (sW y hy)) (mul_nonneg (w0 x) (v0 y))
    linarith
  have T : Tendsto (fun m => ∑ x ∈ s, ∑ y ∈ s, w x * v y * Spin.gV ρ (fl J) (sbox 0 (3, false) m) x y - ∑ x ∈ s, ∑ y ∈ s, w x * v y * GJ ρ J (x - flp y) - E) atTop
      (𝓝 (∑ x ∈ s, ∑ y ∈ s, w x * v y * GJ ρ J (x - y) - ∑ x ∈ s, ∑ y ∈ s, w x * v y * GJ ρ J (x - flp y) - E)) :=
    ((tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => (gV_lim N.law fin (fun m => subset_union_left) x y).const_mul _).sub_const _).sub_const _
  refine le_of_tendsto T ?_
  filter_upwards [eventually_ge_atTop (s.sup nrm)] with m hm
  exact step m fun x hx => mem_zb.2 ((le_sup (f := nrm) hx).trans hm)

end two

/-! ### The term with the masses -/

section mass
variable {S : Z4 → ℝ} (S0 : ∀ v, 0 ≤ S v) {X' : ℝ} (hX : ∀ s : Finset Z4, ∑ v ∈ s, S v ≤ X')
include S0 hX

/-- A row with the mass term, at a point `x` at height at least `2 h`. -/
lemma mass_row {D : Z4 → Z4 → ℝ} {B : ℝ} (B0 : 0 ≤ B) (hD : ∀ a b, HS a → HS b → D a b ≤ if nrm (a - b) ≤ 1 then B / ((a 3 : ℝ) * b 3) else 0) {h : ℝ} (h0 : 0 < h) {T : ℝ}
    (hT : ∀ s : Finset Z4, (∀ v ∈ s, h < nrm v) → ∑ v ∈ s, S v ≤ T) {x : Z4} (hx : 2 * h ≤ x 3) (s W : Finset Z4) (hW : ∀ a ∈ W, HS a) :
    ∑ y ∈ s, ∑ a ∈ W, ∑ b ∈ W, S (x - a) * D a b * S (b - y) ≤ 162 * B * X' * (X' / h ^ 2 + T) := by
  classical
  have X0 : 0 ≤ X' := by simpa using hX ∅
  have T0 : 0 ≤ T := by simpa using hT ∅ (by simp)
  have row : ∀ b, ∑ y ∈ s, S (b - y) ≤ X' := fun b => by
    rw [← sum_image (f := S) (g := fun y => b - y) fun u _ v _ k => sub_right_injective k]; exact hX _
  have e : ∑ y ∈ s, ∑ a ∈ W, ∑ b ∈ W, S (x - a) * D a b * S (b - y) = ∑ a ∈ W, S (x - a) * ∑ b ∈ W, D a b * ∑ y ∈ s, S (b - y) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun y _ => by ring
  rw [e]
  -- the sum over `b`
  have bs : ∀ a ∈ W, ∑ b ∈ W, D a b * ∑ y ∈ s, S (b - y) ≤ 162 * B * X' * (1 / (a 3 : ℝ) ^ 2) := fun a ha => by
    have a1 : (1 : ℝ) ≤ a 3 := by exact_mod_cast (show 1 ≤ a 3 from hW a ha)
    have one : ∀ b ∈ W, D a b * ∑ y ∈ s, S (b - y) ≤ if nrm (a - b) ≤ 1 then 2 * B * X' * (1 / (a 3 : ℝ) ^ 2) else 0 := fun b hb => by
      have d := hD a b (hW a ha) (hW b hb)
      have b1 : (1 : ℝ) ≤ b 3 := by exact_mod_cast (show 1 ≤ b 3 from hW b hb)
      have y0 : 0 ≤ ∑ y ∈ s, S (b - y) := sum_nonneg fun _ _ => S0 _
      by_cases k : nrm (a - b) ≤ 1
      · rw [ite_eq_left k] at d ⊢
        have n := (le_nrm (a - b) 3).trans k
        rw [Pi.sub_apply] at n
        have n : (a 3 : ℝ) ≤ b 3 + 1 := by exact_mod_cast (by omega : a 3 ≤ b 3 + 1)
        have q : B / ((a 3 : ℝ) * b 3) ≤ 2 * B * (1 / (a 3 : ℝ) ^ 2) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (a 3 : ℝ) ≤ 2 * b 3 := by linarith
          calc B * (a 3 : ℝ) ^ 2 = B * a 3 * a 3 := by ring
            _ ≤ B * a 3 * (2 * b 3) := by gcongr
            _ = _ := by ring
        calc _ ≤ 2 * B * (1 / (a 3 : ℝ) ^ 2) * X' := mul_le_mul (d.trans q) (row b) y0 (by positivity)
          _ = _ := by ring
      · rw [ite_eq_right k] at d ⊢
        exact mul_nonpos_of_nonpos_of_nonneg d y0
    refine (sum_le_sum one).trans ?_
    rw [← sum_filter]
    have c : (W.filter fun b => nrm (a - b) ≤ 1).card ≤ 81 := by
      have := card_le_card_of_injOn (s := W.filter fun b => nrm (a - b) ≤ 1) (t := zb 1) (fun b => a - b) (fun b hb => mem_zb.2 (mem_filter.1 hb).2) fun u _ v _ k => sub_right_injective k
      rwa [zb_card] at this
    rw [sum_const, nsmul_eq_mul]
    have c : ((W.filter fun b => nrm (a - b) ≤ 1).card : ℝ) ≤ 81 := by exact_mod_cast c
    exact (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq (by ring)
  refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (bs a ha) (S0 _)).trans ?_
  -- near and far from `x`
  have pt : ∀ a ∈ W, S (x - a) * (162 * B * X' * (1 / (a 3 : ℝ) ^ 2)) ≤ 162 * B * X' * (S (x - a) / h ^ 2 + if h < nrm (x - a) then S (x - a) else 0) := fun a ha => by
    have a1 : (1 : ℝ) ≤ a 3 := by exact_mod_cast (show 1 ≤ a 3 from hW a ha)
    have s0 := S0 (x - a)
    have : S (x - a) * (1 / (a 3 : ℝ) ^ 2) ≤ S (x - a) / h ^ 2 + if h < nrm (x - a) then S (x - a) else 0 := by
      by_cases k : h < nrm (x - a)
      · rw [ite_eq_left k]
        have : 1 / (a 3 : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ a1)
        have := mul_le_mul_of_nonneg_left this s0
        have : 0 ≤ S (x - a) / h ^ 2 := by positivity
        linarith
      · rw [ite_eq_right k, add_zero, mul_one_div]
        have b : (((x - a) 3).natAbs : ℝ) ≤ nrm (x - a) := by exact_mod_cast le_nrm (x - a) 3
        rw [Nat.cast_natAbs, Pi.sub_apply, Int.cast_abs, Int.cast_sub] at b
        have : h ≤ a 3 := by linarith [le_abs_self ((x 3 : ℝ) - a 3), not_lt.1 k]
        gcongr
    calc _ = 162 * B * X' * (S (x - a) * (1 / (a 3 : ℝ) ^ 2)) := by ring
      _ ≤ _ := by gcongr
  refine (sum_le_sum pt).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_div]
  have im : ∀ P : Finset Z4, ∑ a ∈ P, S (x - a) = ∑ v ∈ P.image fun a => x - a, S v := fun P => (sum_image (f := S) fun u _ v _ k => sub_right_injective k).symm
  have c1 : ∑ a ∈ W, S (x - a) ≤ X' := by rw [im]; exact hX _
  have c2 : ∑ a ∈ W, (if h < nrm (x - a) then S (x - a) else 0) ≤ T := by
    rw [← sum_filter, im]
    refine hT _ fun v hv => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
    exact (mem_filter.1 ha).2
  gcongr

end mass

/-! ### The limit -/

lemma exists_height (f : HTest) : ∃ δ : ℝ, 0 < δ ∧ ∀ y, ww f.1 y ≠ 0 → δ ≤ y 3 := by
  obtain ⟨r, r0, hr⟩ := exists_sup f
  exact ⟨1 / r, by positivity, fun y hy => (hr y (right_ne_zero_of_mul hy)).2⟩

variable {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : Le K) (hMa : MassLe K)
include g g2 hK hMa

/-- **The limit below the critical coupling**, for nonnegative functions. -/
theorem white_exact (sq : 0 < ∫ x, x ^ 2 ∂ρ') {J' : ℝ} (hs : J'.toNNReal ∈ Sub ρ') {J M2 L μ σ} (s : Seq ρ K J M2 L μ σ) (hJ : ∀ n, J n ≤ J') {B : ℝ} (hB : ∀ n, M2 n ≤ B) {C : HTest → HTest → ℝ}
    (two : ∀ f g : HTest, Tendsto (fun n => ∫ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ * TA (Sig (μ n) (L n)) (L n) g.1 φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (C f g))) {f h : HTest} (f0 : ∀ y, 0 ≤ f.1 y) (h0 : ∀ y, 0 ≤ h.1 y) :
    C f h = 1 / 16 * ∫ y, WW (inside f) y * WW (inside h) y := by
  classical
  have hρ := g.nice.law
  have sm : Summable (GJ ρ' J'.toNNReal) := ENNReal.summable_toReal hs
  have S'0 : ∀ v, 0 ≤ GJ ρ' J'.toNNReal v := fun v => ENNReal.toReal_nonneg
  have S0 : ∀ n v, 0 ≤ GJ ρ' (J n).toNNReal v := fun n v => ENNReal.toReal_nonneg
  have le : ∀ n v, GJ ρ' (J n).toNNReal v ≤ GJ ρ' J'.toNNReal v := fun n v => ENNReal.toReal_mono (g2.fin _ _) (SS_le hρ (Real.toNNReal_le_toNNReal (hJ n)) v)
  obtain ⟨s0, sl⟩ := GJ_low hρ g2.fin sq
  set s₀ := GJ ρ' 0 0 with hs₀
  have lim := cov_noise (S := fun n => GJ ρ' (J n).toNNReal) S0 le sm s0 (fun n => sl _) s.scale (WW (inside f)) (WW (inside h))
  refine le_antisymm (le_of_tendsto_of_tendsto (two f h) lim ?_) ?_
  · filter_upwards [s.scale.eventually_gt_atTop 0] with n l0
    exact cov_up g g2 hK (s.crit n).1.le (s.mass n) (s.flat n) (s.ads n) l0 f0 h0
  obtain ⟨R₁, hR₁⟩ := Dom.supp_cube (ww_supp (inside f))
  obtain ⟨R₂, hR₂⟩ := Dom.supp_cube (ww_supp (inside h))
  set R := max (max R₁ R₂) 1
  have R1 : 1 ≤ R := le_max_right _ _
  have r1 : ∀ y, ww f.1 y ≠ 0 → ∀ i, |y i| ≤ R := fun y hy i => (hR₁ y hy i).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _))
  have r2 : ∀ y, ww h.1 y ≠ 0 → ∀ i, |y i| ≤ R := fun y hy i => (hR₂ y hy i).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨M, M0, hM⟩ := bdd_abs (WW (inside f))
  obtain ⟨N, N0, hN⟩ := bdd_abs (WW (inside h))
  obtain ⟨δ₁, d1, hδ₁⟩ := exists_height f
  obtain ⟨δ₂, d2, hδ₂⟩ := exists_height h
  set X' := ∑' v, GJ ρ' J'.toNNReal v with hX'
  have X0 : 0 ≤ X' := tsum_nonneg S'0
  have J'0 : 0 ≤ J' := (s.crit 0).1.le.trans (hJ 0)
  have B2 : 0 ≤ B + 2 := by linarith [s.mass 0, hB 0]
  set B' := J' * (B + 2) with hB'
  have B'0 : 0 ≤ B' := mul_nonneg J'0 B2
  set Q := (3 * R : ℝ) ^ 4 * (M * N) / s₀ * (1 + 324 * B' * X') with hQ
  have Q0 : 0 ≤ Q := by positivity
  have small : ∀ η : ℝ, 0 < η → 1 / 16 * ∫ y, WW (inside f) y * WW (inside h) y ≤ C f h + Q * η := fun η η0 => by
    obtain ⟨r, hr⟩ := tail_small sm η0
    have LR := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp s.scale
    have big : ∀ᶠ n in atTop, (r : ℝ) ≤ δ₁ / 2 * L n := (LR.const_mul_atTop (half_pos d1)).eventually_ge_atTop _
    have big2 : ∀ᶠ n in atTop, X' / (δ₁ / 2 * L n) ^ 2 < η := (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (LR.const_mul_atTop (half_pos d1)))).eventually_lt_const η0
    refine le_of_tendsto_of_tendsto lim ((two f h).add_const (Q * η)) ?_
    filter_upwards [big, big2, s.scale.eventually_gt_atTop 0] with n hn hn2 l0
    have lp : (0 : ℝ) < L n := by exact_mod_cast l0
    have RL : (1 : ℝ) ≤ R * L n := by exact_mod_cast Nat.mul_pos R1 l0
    set S := GJ ρ' (J n).toNNReal with hS
    have hX : ∀ t : Finset Z4, ∑ v ∈ t, S v ≤ X' := fun t => (sum_le_sum fun v _ => le n v).trans (sm.sum_le_tsum _ fun v _ => S'0 v)
    set t := δ₁ / 2 * L n with ht
    have t0 : 0 < t := by positivity
    have hT : ∀ u : Finset Z4, (∀ v ∈ u, t < nrm v) → ∑ v ∈ u, S v ≤ η := fun u hu => (sum_le_sum fun v _ => le n v).trans (hr u fun v hv => by have := hu v hv; exact_mod_cast hn.trans_lt this)
    have nm := sig_sg g g2 (s.crit n).1.le (s.flat n) (L n)
    rw [← hS] at nm
    have sgl : (L n : ℝ) ^ 4 * s₀ ≤ sg S (L n) := (mul_le_mul_of_nonneg_left ((sl _).trans (single_le_sum (f := S) (fun v _ => S0 n v) (mem_zb.2 (by rw [nrm_zero]; omega)))) (by positivity)).trans (sg_low (S0 n) (L n))
    have sgp : 0 < sg S (L n) := lt_of_lt_of_le (by positivity) sgl
    -- the sums
    obtain ⟨Mb, hMb⟩ := g.bdd (J n).toNNReal
    have lσ : Dom.IsLim g.nice.law (K (J n) (M2 n)) HS (σ n) := by
      obtain ⟨m, hm, st⟩ := s.ads n
      exact ⟨_, exh_half hm, (lim_iff g.nice g.same).2 st⟩
    set V : Finset Z4 := {x ∈ zb (R * L n) | HS x} with hV
    set w : HTest → Z4 → ℝ := fun f x => 1 / √(sg S (L n)) * ww f.1 fun i => x i / L n with hw
    have w0 : ∀ {f : HTest}, (∀ y, 0 ≤ f.1 y) → ∀ x, 0 ≤ w f x := fun f0 x => mul_nonneg (by positivity) (ww_nn f0 _)
    have l1 : TT (sg S (L n)) (L n) (ww f.1) = lin V (w f) := Dom.TT_lin r1 l0 (ww_dom (inside f) l0) _
    have l2 : TT (sg S (L n)) (L n) (ww h.1) = lin V (w h) := Dom.TT_lin r2 l0 (ww_dom (inside h) l0) _
    have prod : ∀ x y, w f x * w h y ≤ M * N / sg S (L n) := fun x y => by
      have e : w f x * w h y = (ww f.1 fun i => x i / L n) * (ww h.1 fun i => y i / L n) / sg S (L n) := by
        have : w f x * w h y = (ww f.1 fun i => x i / L n) * (ww h.1 fun i => y i / L n) / (√(sg S (L n)) * √(sg S (L n))) := by simp only [hw]; ring
        rw [this, Real.mul_self_sqrt sgp.le]
      rw [e]
      exact div_le_div_of_nonneg_right (mul_le_mul ((le_abs_self _).trans (hM _)) ((le_abs_self _).trans (hN _)) (ww_nn h0 _) M0) sgp.le
    have hx3 : ∀ x, w f x ≠ 0 → 2 * t ≤ x 3 := fun x hx => by
      have := hδ₁ _ (right_ne_zero_of_mul hx)
      rw [le_div_iff₀ lp] at this
      rw [ht]; linarith
    have cardV : ((V.card : ℕ) : ℝ) ≤ (3 * R) ^ 4 * L n ^ 4 := by
      have c : V.card ≤ (2 * (R * L n) + 1) ^ 4 := by rw [← zb_card]; exact card_filter_le _ _
      refine (Nat.cast_le.2 c).trans ?_
      push_cast
      exact (pow_le_pow_left₀ (by positivity) (show (2 * (R * L n) + 1 : ℝ) ≤ 3 * (R * L n) by linarith) 4).trans_eq (by ring)
    have hVs : ∀ x ∈ V, HS x := fun x hx => (mem_filter.1 hx).2
    -- the image
    have image : ∑ x ∈ V, ∑ y ∈ V, w f x * w h y * S (x - flp y) ≤ V.card * (M * N / sg S (L n) * η) := by
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun x hx => ?_
      have pt : ∀ y ∈ V, w f x * w h y * S (x - flp y) ≤ M * N / sg S (L n) * if t < nrm (x - flp y) then S (x - flp y) else 0 := fun y hy => by
        have q0 : 0 ≤ M * N / sg S (L n) := by positivity
        by_cases k : w f x = 0
        · rw [k, zero_mul, zero_mul]; split_ifs <;> [exact mul_nonneg q0 (S0 n _); simp]
        · rw [ite_eq_left]
          · exact mul_le_mul_of_nonneg_right (prod x y) (S0 n _)
          · have a := hx3 x k
            have b : (1 : ℝ) ≤ y 3 := by exact_mod_cast (show 1 ≤ y 3 from hVs y hy)
            have c : (((x - flp y) 3).natAbs : ℝ) ≤ nrm (x - flp y) := by exact_mod_cast le_nrm (x - flp y) 3
            have d : (x - flp y) 3 = x 3 + y 3 := by rw [Pi.sub_apply]; unfold flp; rw [Function.update_self, sub_neg_eq_add]
            rw [d, Nat.cast_natAbs, Int.cast_abs] at c
            push_cast at c
            linarith [le_abs_self ((x 3 : ℝ) + y 3)]
      refine (sum_le_sum pt).trans ?_
      rw [← mul_sum, ← sum_filter]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← sum_image (f := S) (g := fun y => x - flp y) fun u _ v _ k => by
        have := sub_right_injective k
        rw [← flp_flp u, ← flp_flp v]; exact congrArg flp this]
      refine hT _ fun v hv => ?_
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
      exact (mem_filter.1 ha).2
    -- the masses
    have D0 : ∀ a b, HS a → HS b → 0 ≤ fl (J n).toNNReal a b - K (J n) (M2 n) a b := fun a b ha hb => sub_nonneg.2 ((hK _ _ (s.crit n).1.le (s.mass n)).le a b ha hb)
    have hD : ∀ a b, HS a → HS b → fl (J n).toNNReal a b - K (J n) (M2 n) a b ≤ if nrm (a - b) ≤ 1 then B' / ((a 3 : ℝ) * b 3) else 0 := fun a b ha hb => by
      refine (hMa _ _ _ (s.crit n).1.le (s.mass n) (hB n) a b ha hb).trans ?_
      have a1 : (0 : ℝ) < a 3 := by exact_mod_cast (show 0 < a 3 from ha)
      have b1 : (0 : ℝ) < b 3 := by exact_mod_cast (show 0 < b 3 from hb)
      split_ifs
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hJ n) B2) (by positivity)
      · exact le_rfl
    have mass : ∀ W : Finset Z4, (∀ x ∈ W, HS x) → ∑ x ∈ V, ∑ y ∈ V, w f x * w h y * ∑ a ∈ W, ∑ b ∈ W, S (x - a) * (fl (J n).toNNReal a b - K (J n) (M2 n) a b) * S (b - y) ≤ V.card * (M * N / sg S (L n) * (324 * B' * X' * η)) := fun W hW => by
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun x hx => ?_
      have q0 : 0 ≤ M * N / sg S (L n) := by positivity
      by_cases k : w f x = 0
      · rw [sum_eq_zero fun y _ => by rw [k, zero_mul, zero_mul]]; positivity
      · have i0 : ∀ y, 0 ≤ ∑ a ∈ W, ∑ b ∈ W, S (x - a) * (fl (J n).toNNReal a b - K (J n) (M2 n) a b) * S (b - y) := fun y =>
          sum_nonneg fun a ha => sum_nonneg fun b hb => mul_nonneg (mul_nonneg (S0 n _) (D0 a b (hW a ha) (hW b hb))) (S0 n _)
        refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (prod x y) (i0 y)).trans ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ((mass_row (S0 n) hX B'0 hD t0 hT (hx3 x k) V W hW).trans ?_) q0
        calc 162 * B' * X' * (X' / t ^ 2 + η) ≤ 162 * B' * X' * (η + η) := by gcongr
          _ = _ := by ring
    have key := half_low g.nice g2.add g2.refl (g2.fin _) hMb (hK _ _ (s.crit n).1.le (s.mass n)) lσ hVs (w0 f0) (w0 h0) mass
    rw [← hS, sum_cov l0 sgp.le r1 r2] at key
    simp only [TA_TT (inside f), TA_TT (inside h)]
    rw [nm, l1, l2]
    have c1 : ∀ u : ℝ, 0 ≤ u → V.card * (M * N / sg S (L n) * u) ≤ (3 * R : ℝ) ^ 4 * (M * N) / s₀ * u := fun u u0 => by
      rw [show (V.card : ℝ) * (M * N / sg S (L n) * u) = V.card * (M * N * u) / sg S (L n) by ring, div_le_iff₀ sgp]
      calc _ ≤ (3 * R : ℝ) ^ 4 * L n ^ 4 * (M * N * u) := by gcongr
        _ = (3 * R : ℝ) ^ 4 * (M * N) / s₀ * u * (L n ^ 4 * s₀) := by field_simp
        _ ≤ _ := by gcongr
    have c2 := c1 η η0.le
    have c3 := c1 (324 * B' * X' * η) (by positivity)
    have e : Q * η = (3 * R : ℝ) ^ 4 * (M * N) / s₀ * η + (3 * R : ℝ) ^ 4 * (M * N) / s₀ * (324 * B' * X' * η) := by rw [hQ]; ring
    rw [e]
    linarith
  refine le_of_forall_pos_le_add fun ε ε0 => (small (ε / (Q + 1)) (by positivity)).trans ?_
  have : Q * (ε / (Q + 1)) ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith

end RealTime.AdsT
