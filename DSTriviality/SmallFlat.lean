module

public import DSTriviality.SmallTor
public import DSTriviality.BridgePoint

/-!
# A mass shift of order `a²` does not change the critical two-point function at scale `1/a`

`crit_all`: from the published theorems (`RGFlat`) the critical two-point function converges to the massless propagator along all scales, with the normalisation `Z`.
`low_Th`: a lower bound for `θ` from the susceptibility and the second moment.  `Th_Z`: `θ → Z` at momenta of order `a`, for the models with mass shift `K a²`.
`shift_blocks`: hence the block averages of these models have the same limits as those of the critical model.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open GS Hankel
open Current (Z4 zb mem_zb nrm nrm_zero zb_card chiB)
open Spin (Law gV)
open _root_.FlatTriviality (sq2)

lemma sq2_ax (n : ℕ) : sq2 (_root_.FlatTriviality.onAxis n) = (n : ℝ) ^ 2 := by
  unfold sq2 _root_.FlatTriviality.onAxis
  rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]; simp

lemma nrm_ax (n : ℕ) : nrm (_root_.FlatTriviality.onAxis n) = n := by
  refine le_antisymm (mem_zb.1 (Current.mem_zb.2 (Current.nrm_le.2 fun i => ?_))) ?_
  · unfold _root_.FlatTriviality.onAxis; split_ifs <;> simp
  · have := Current.le_nrm (_root_.FlatTriviality.onAxis n) 0
    simpa [_root_.FlatTriviality.onAxis] using this

/-- Points on the axis go to infinity. -/
lemma ax_cof {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) : Tendsto (fun n => _root_.FlatTriviality.onAxis (L n)) atTop cofinite := by
  have h1 : Function.Injective fun n : ℕ => _root_.FlatTriviality.onAxis n := fun a b h => by
    have := congrArg nrm h
    simpa only [nrm_ax] using this
  have := h1.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at this
  exact this.comp hL

variable {l mc Z : ℝ} (R : RGFlat l mc Z)
include R

/-- The two-point function at the critical point. -/
lemma GJ_Jc : GJ (nphi l mc) (Jc (nphi l mc)) = GJ (nphi l mc) 1 := by rw [R.crit]

/-- The susceptibility in a box grows like the square of the side. -/
lemma chi_grow : ∃ (c : ℝ) (R0 : ℕ), 0 < c ∧ ∀ r : ℕ, R0 ≤ r → c * (r : ℝ) ^ 2 ≤ chiB (GJ (nphi l mc) 1) r := by
  have Z0 := R.Z_pos
  have ev := R.decay.eventually_const_lt (half_lt_self Z0)
  obtain ⟨R0, hR0⟩ : ∃ R0 : ℕ, ∀ x : Z4, R0 < nrm x → Z / 2 < GJ (nphi l mc) 1 x * (4 * Real.pi ^ 2 * sq2 x) := by
    refine ⟨(Filter.eventually_cofinite.1 ev).toFinset.sup nrm, fun x hx => ?_⟩
    by_contra h
    exact absurd (Finset.le_sup (f := nrm) ((Filter.eventually_cofinite.1 ev).mem_toFinset.2 h)) (not_le.2 hx)
  have pi0 := Real.pi_pos
  refine ⟨Z / (32 * Real.pi ^ 2), 2 * R0 + 1, by positivity, fun r hr => ?_⟩
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have sub : zb R0 ⊆ zb r := Current.zb_mono (by omega)
  have c1 : (r : ℝ) ^ 4 ≤ ((zb r \ zb R0).card : ℝ) := by
    have h := Finset.card_sdiff_add_card_eq_card sub
    rw [zb_card, zb_card] at h
    have h' : (((zb r \ zb R0).card : ℝ)) + (2 * R0 + 1) ^ 4 = (2 * r + 1) ^ 4 := by exact_mod_cast h
    have a : ((2 * R0 + 1 : ℝ)) ^ 4 ≤ (r : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) 4
    have b : (2 * r : ℝ) ^ 4 ≤ (2 * r + 1 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    have : (2 * r : ℝ) ^ 4 = 16 * (r : ℝ) ^ 4 := by ring
    have : 0 ≤ (r : ℝ) ^ 4 := by positivity
    linarith
  have low : ∀ x ∈ zb r \ zb R0, Z / (32 * Real.pi ^ 2 * (r : ℝ) ^ 2) ≤ GJ (nphi l mc) 1 x := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
    have h1 := mem_zb.1 h1
    have h2 : R0 < nrm x := not_le.1 fun h => h2 (mem_zb.2 h)
    have a := hR0 x h2
    have b := _root_.FlatTriviality.sq2_up x
    have c : (nrm x : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1) 2
    have g0 : 0 ≤ GJ (nphi l mc) 1 x := ENNReal.toReal_nonneg
    rw [div_le_iff₀ (by positivity)]
    have : GJ (nphi l mc) 1 x * (4 * Real.pi ^ 2 * sq2 x) ≤ GJ (nphi l mc) 1 x * (4 * Real.pi ^ 2 * (4 * (r : ℝ) ^ 2)) := by gcongr; linarith
    nlinarith
  calc Z / (32 * Real.pi ^ 2) * (r : ℝ) ^ 2 = (r : ℝ) ^ 4 * (Z / (32 * Real.pi ^ 2 * (r : ℝ) ^ 2)) := by field_simp
    _ ≤ ((zb r \ zb R0).card : ℝ) * (Z / (32 * Real.pi ^ 2 * (r : ℝ) ^ 2)) := by gcongr
    _ = ∑ x ∈ zb r \ zb R0, Z / (32 * Real.pi ^ 2 * (r : ℝ) ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ zb r \ zb R0, GJ (nphi l mc) 1 x := sum_le_sum low
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => ENNReal.toReal_nonneg

/-- **The critical two-point function at all scales**, with its normalisation. -/
theorem crit_all {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {m : ℕ} (hm : 1 ≤ m) (k : Z4) :
    Tendsto (fun n => BB (GJ (nphi l mc) 1) (L n / m) k / (L n : ℝ) ^ 6) atTop (𝓝 (Z * (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j))) := by
  have l0 := R.l_pos
  have Z0 := R.Z_pos
  have hρ : Law (nphi l mc) := nphi_law l0
  obtain ⟨U, Tc, c, hU, hT, anti, c0, lo⟩ := crit_theta hρ (lieb_phi l0 mc) (fin_phi l0 mc) (bdd_phi l0 mc) (dcp_phi l0 mc)
  have Tp : ∀ j, 0 < Tc j := fun j => (by positivity : 0 < c / (1 + (j : ℝ))).trans_le (lo j)
  obtain ⟨T, hTl⟩ : ∃ T, Tendsto Tc atTop (𝓝 T) := ⟨_, tendsto_atTop_ciInf anti ⟨0, by rintro _ ⟨j, rfl⟩; exact (Tp j).le⟩⟩
  have T0 : 0 < T := by
    obtain ⟨c', R0, c'0, hc'⟩ := chi_grow R
    set K := 16 * 9 ^ 4 * (Real.pi ^ 2 / 4 * ∫ q, pb q) / (2 * Real.pi) ^ 4 with hK
    have key : ∀ i : ℕ, R0 ≤ i → c' / 4 ≤ K * Tc (i + 3) := fun i hi => by
      have a := chi_Tc hρ (lieb_phi l0 mc) (fin_phi l0 mc) (bdd_phi l0 mc) hU hT i
      rw [GJ_Jc R, ← hK] at a
      have b := hc' (4 * 2 ^ i) (hi.trans (Nat.lt_two_pow_self.le.trans (by omega)))
      push_cast at b
      have p : (0 : ℝ) < (2 ^ i) ^ 2 := by positivity
      have e : ((2 : ℝ) ^ (i + 3)) ^ 2 = 64 * (2 ^ i) ^ 2 := by rw [pow_add]; ring
      rw [e] at a
      have : 16 * c' * (2 ^ i : ℝ) ^ 2 ≤ 64 * (K * Tc (i + 3)) * (2 ^ i) ^ 2 := by nlinarith
      have := le_of_mul_le_mul_right this p
      linarith
    have lim : c' / 4 ≤ K * T := ge_of_tendsto ((hTl.comp (tendsto_add_atTop_nat 3)).const_mul K) (eventually_atTop.2 ⟨R0, key⟩)
    have Tn : 0 ≤ T := ge_of_tendsto' hTl fun j => (Tp j).le
    rcases Tn.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at lim; linarith
  have lg : Tendsto (fun n => Nat.log 2 (L n)) atTop atTop := tendsto_atTop_atTop.2 fun b => by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 hL (2 ^ b)
    exact ⟨N, fun n hn => Nat.le_log_of_pow_le one_lt_two (hN n hn)⟩
  have sl : ∀ r, Tendsto (fun n => -Real.log (Tc (Nat.log 2 (L n) + r)) - -Real.log (Tc (Nat.log 2 (L n) - r))) atTop (𝓝 0) := fun r => by
    have w := ((Real.continuousAt_log T0.ne').tendsto.comp hTl).neg
    have := (w.comp ((tendsto_add_atTop_nat r).comp lg)).sub (w.comp ((tendsto_sub_atTop_nat r).comp lg))
    rw [sub_self] at this
    exact this
  obtain ⟨N, N0, hN⟩ := blocks_of hρ (lieb_phi l0 mc) (fin_phi l0 mc) (bdd_phi l0 mc) hU hT c0 lo hL sl
  rw [GJ_Jc R] at hN
  have pi0 := Real.pi_pos
  -- the normalisation
  have M : Mon (GJ (nphi l mc) 1) := mon_of hρ (fin_phi l0 mc 1)
  have b := point_lim M hL N0 hN (x := fun n => _root_.FlatTriviality.onAxis (L n)) (u := fun j => if j = 0 then 1 else 0) (fun h => by simpa using congrFun h 0) fun j => by
    by_cases h : j = 0
    · subst h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hL.eventually_gt_atTop 0] with n hn
      have : (L n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [_root_.FlatTriviality.onAxis, this]
    · simp [_root_.FlatTriviality.onAxis, h]
  have s1 : ∑ j : Fin 4, (if j = 0 then (1 : ℝ) else 0) ^ 2 = 1 := by simp
  rw [s1, mul_one] at b
  have d := R.decay.comp (ax_cof hL)
  have q := d.div (b.const_mul (4 * Real.pi ^ 2)) (by positivity)
  have v : Z / (4 * Real.pi ^ 2 * (1 / (4 * Real.pi ^ 2))) = Z := by field_simp
  rw [v] at q
  have := q.mul (hN m hm k)
  refine this.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0, d.eventually_const_lt Z0] with n hn hp
  have L0 : (0 : ℝ) < L n := by exact_mod_cast hn
  have := N0 n
  simp only [Function.comp, sq2_ax, Pi.div_apply] at hp ⊢
  have g0 : 0 < GJ (nphi l mc) 1 (_root_.FlatTriviality.onAxis (L n)) := pos_of_mul_pos_left hp (by positivity)
  field_simp

omit R in
/-- A site off the diagonal at which the limit is positive. -/
lemma IK_three : 0 < IK fun j => ((if j = 0 then 3 else 0 : ℤ) : ℝ) := by
  have := (IK_between (k := fun j => ((if j = 0 then 3 else 0 : ℤ) : ℝ)) (a := 4) (b := 19) (by norm_num) fun w hw => by
    simp only [Fin.sum_univ_four]
    have h0 := abs_le.1 (hw 0); have h1 := abs_le.1 (hw 1); have h2 := abs_le.1 (hw 2); have h3 := abs_le.1 (hw 3)
    norm_num [Fin.ext_iff]
    constructor <;> nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]).1
  exact lt_of_lt_of_le (by have := Real.pi_pos; positivity) this

omit R in
/-- `θ` from below. -/
lemma low_Th {S : Z4 → ℝ} (F : Fld S) (s0 : 0 < S 0) (s2 : Summable fun x => sq2 x * S x) {k : ℝ} (k0 : 0 < k) (k1 : k ≤ Real.pi) :
    2 ≤ Th S k * (1 / ((1 - Real.cos k) * ∑' x, S x) + (∑' x, sq2 x * S x) / 4 / (∑' x, S x) ^ 2) := by
  set f : ℝ → ℝ := fun r => Fh S ![r, 0, 0, 0] with hf
  set X := ∑' x, S x with hX
  set M := (∑' x, sq2 x * S x) / 4 with hM
  have f0 : f 0 = X := by
    simp only [hf, hX, Fh]
    refine tsum_congr fun x => ?_
    have : dt ![0, 0, 0, 0] x = 0 := by unfold dt; simp [Fin.sum_univ_four]
    rw [this, Real.cos_zero, mul_one]
  have X0 : 0 < X := s0.trans_le (F.sum.le_tsum 0 fun x _ => F.nonneg x)
  have ck : 0 < 1 - Real.cos k := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl k1 k0
    rw [Real.cos_zero] at this; linarith
  have fk : 0 < f k := by
    have := Th_pos F s0 k0 k1
    unfold Th at this
    exact pos_of_mul_pos_right this (by linarith)
  -- the second moment on the axis
  have dt0 : ∀ (r : ℝ) (x : Z4), dt ![r, 0, 0, 0] x = r * x 0 := fun r x => by unfold dt; simp [Fin.sum_univ_four]
  have s1 : ∀ i, Summable fun x : Z4 => (x i : ℝ) ^ 2 * S x := fun i => Summable.of_nonneg_of_le (fun x => mul_nonneg (sq_nonneg _) (F.nonneg x))
    (fun x => mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => (x i : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)) (F.nonneg x)) s2
  have m0 : ∑' x : Z4, (x 0 : ℝ) ^ 2 * S x = M := by
    have e : ∀ i, ∑' x : Z4, (x i : ℝ) ^ 2 * S x = ∑' x : Z4, (x 0 : ℝ) ^ 2 * S x := fun i => by
      rw [← (Equiv.arrowCongr (Equiv.swap 0 i) (Equiv.refl ℤ)).tsum_eq]
      refine tsum_congr fun x => ?_
      have a := F.perm (Equiv.swap 0 i) x
      have b : (Equiv.arrowCongr (Equiv.swap 0 i) (Equiv.refl ℤ)) x = fun j => x (Equiv.swap 0 i j) := by ext j; simp [Equiv.arrowCongr]
      rw [b, a]; simp
    have : ∑' x, sq2 x * S x = ∑ i : Fin 4, ∑' x : Z4, (x i : ℝ) ^ 2 * S x := by
      rw [← Summable.tsum_finsetSum fun i _ => s1 i]
      exact tsum_congr fun x => by unfold sq2; rw [sum_mul]
    rw [hM, this, sum_congr rfl fun i _ => e i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have M0 : 0 ≤ M := by rw [← m0]; exact tsum_nonneg fun x => mul_nonneg (sq_nonneg _) (F.nonneg x)
  have low : ∀ r, X - r ^ 2 / 2 * M ≤ f r := fun r => by
    rw [← m0, ← tsum_mul_left, hX, ← F.sum.tsum_sub ((s1 0).mul_left _)]
    refine (F.sum.sub ((s1 0).mul_left _)).tsum_le_tsum (fun x => ?_) (F.bd fun x => Real.abs_cos_le_one _)
    rw [dt0]
    have := Real.one_sub_sq_div_two_le_cos (x := r * x 0)
    have := mul_le_mul_of_nonneg_left this (F.nonneg x)
    nlinarith
  have up : ∀ r, f r ≤ X := fun r => (F.bd fun x => Real.abs_cos_le_one _).tsum_le_tsum (fun x => mul_le_of_le_one_right (F.nonneg x) (Real.cos_le_one _)) F.sum
  -- concavity
  have conc : ∀ r, 0 < r → r ≤ k → 0 < f r → 1 / f k ≤ 1 / X + (1 - Real.cos k) * (X - f r) / (X * f r * (1 - Real.cos r)) := fun r r0 rk fr => by
    have cr : 0 < 1 - Real.cos r := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (rk.trans k1) r0
      rw [Real.cos_zero] at this; linarith
    have cl : 1 - Real.cos r ≤ 1 - Real.cos k := by have := Real.cos_le_cos_of_nonneg_of_le_pi r0.le k1 rk; linarith
    set t := (1 - Real.cos r) / (1 - Real.cos k) with ht
    have t0 : 0 < t := by positivity
    have t1 : t ≤ 1 := (div_le_one ck).2 cl
    set D := t / f k + (1 - t) / X with hD
    have D0 : 0 < D := add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (by linarith) X0.le)
    have c := Fh_conc F (p := k) (q := 0) (r := r) (l := t) (m := 1 - t) (α := 1 / f k / D) (β := 1 / X / D) 0 0 0 t0.le (by linarith) (by ring)
      (by have : t * (1 / f k / D) + (1 - t) * (1 / X / D) = D / D := by rw [hD]; ring
          rw [this, div_self D0.ne']) (by rw [Real.cos_zero, ht]; field_simp; ring)
    change f r ≤ t * _ ^ 2 * f k + (1 - t) * _ ^ 2 * f 0 at c
    rw [f0] at c
    have e : t * (1 / f k / D) ^ 2 * f k + (1 - t) * (1 / X / D) ^ 2 * X = 1 / D := by
      have : t * (1 / f k / D) ^ 2 * f k + (1 - t) * (1 / X / D) ^ 2 * X = D / D ^ 2 := by rw [hD]; field_simp
      rw [this]; field_simp
    rw [e, le_div_iff₀ D0] at c
    have d : t / f k ≤ 1 / f r - (1 - t) / X := by
      have : D ≤ 1 / f r := by rw [le_div_iff₀ fr]; linarith
      linarith [this, hD]
    have : 1 / f k ≤ (1 / f r - (1 - t) / X) / t := by rw [le_div_iff₀ t0]; calc _ = t / f k := by ring
      _ ≤ _ := d
    refine this.trans_eq ?_
    rw [ht]; field_simp; ring
  -- the limit `r → 0`
  have lim : 1 / f k ≤ 1 / X + (1 - Real.cos k) * M / X ^ 2 := by
    have fc : Tendsto f (𝓝[>] 0) (𝓝 X) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun r => X - r ^ 2 / 2 * M) ?_ tendsto_const_nhds low up
      have : Continuous fun r : ℝ => X - r ^ 2 / 2 * M := by fun_prop
      have := this.tendsto 0
      norm_num at this
      exact this.mono_left nhdsWithin_le_nhds
    have q : Tendsto (fun r : ℝ => (1 - Real.cos r) / r ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun r : ℝ => 1 / 2 - r ^ 2 / 24 * 2) (h := fun _ => 1 / 2) ?_ tendsto_const_nhds ?_ ?_
      · have : Continuous fun r : ℝ => 1 / 2 - r ^ 2 / 24 * 2 := by fun_prop
        have := this.tendsto 0
        norm_num at this
        have e : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_le_nhds one_pos)] with r (r0 : 0 < r) r1
        have := Real.cos_bound (x := r) (by rw [abs_of_pos r0]; exact r1)
        rw [abs_of_pos r0] at this
        have := (abs_le.1 this).2
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      · filter_upwards [self_mem_nhdsWithin] with r (r0 : 0 < r)
        rw [div_le_iff₀ (by positivity)]
        have := Real.one_sub_sq_div_two_le_cos (x := r); linarith
    have rhs : Tendsto (fun r => 1 / X + (1 - Real.cos k) * (M / 2) / (X * f r * ((1 - Real.cos r) / r ^ 2))) (𝓝[>] 0) (𝓝 (1 / X + (1 - Real.cos k) * (M / 2) / (X * X * (1 / 2)))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div ((fc.const_mul X).mul q) (by positivity))
    have e : 1 / X + (1 - Real.cos k) * (M / 2) / (X * X * (1 / 2)) = 1 / X + (1 - Real.cos k) * M / X ^ 2 := by field_simp
    rw [e] at rhs
    refine ge_of_tendsto rhs ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_le_nhds k0), fc.eventually_const_lt X0] with r (r0 : 0 < r) rk fr
    refine (conc r r0 rk fr).trans ?_
    have cr : 0 < 1 - Real.cos r := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (rk.trans k1) r0
      rw [Real.cos_zero] at this; linarith
    have : (1 - Real.cos k) * (M / 2) / (X * f r * ((1 - Real.cos r) / r ^ 2)) = (1 - Real.cos k) * (r ^ 2 / 2 * M) / (X * f r * (1 - Real.cos r)) := by field_simp
    rw [this]
    gcongr
    linarith [low r]
  have T : Th S k = 2 * (1 - Real.cos k) * f k := rfl
  rw [T]
  have : 1 ≤ f k * (1 / X + (1 - Real.cos k) * M / X ^ 2) := by
    have := mul_le_mul_of_nonneg_left lim fk.le
    rwa [mul_one_div_cancel fk.ne'] at this
  have e : 2 * (1 - Real.cos k) * f k * (1 / ((1 - Real.cos k) * X) + M / X ^ 2) = 2 * (f k * (1 / X + (1 - Real.cos k) * M / X ^ 2)) := by field_simp
  rw [e]; linarith

/-- The models with a shifted mass. -/
noncomputable def Sm (l mc K a : ℝ) : Z4 → ℝ := GJ (nphi l (mc + K * a ^ 2)) 1

omit R in
lemma cos_low {x : ℝ} (h : |x| ≤ Real.pi) : 2 / Real.pi ^ 2 * x ^ 2 ≤ 1 - Real.cos x := by
  have pi0 := Real.pi_pos
  have a := Real.mul_abs_le_abs_sin (x := x / 2) (by rw [abs_div, abs_two]; linarith)
  have b := pow_le_pow_left₀ (by positivity) a 2
  rw [sq_abs, mul_pow, sq_abs] at b
  have c := Real.cos_sq' (x / 2)
  have d := Real.cos_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at d
  have e : (2 / Real.pi) ^ 2 * (x / 2) ^ 2 = 2 / Real.pi ^ 2 * x ^ 2 / 2 := by ring
  linarith

variable {K : ℝ} (K0 : 0 < K)
include K0

lemma Sm_fld {a : ℝ} (a0 : 0 < a) : Fld (Sm l mc K a) := fld_of (nphi_law R.l_pos) (R.sub _ (by have : 0 < K * a ^ 2 := by positivity
                                                                                                linarith))

omit K0 in
lemma Sm_le (K0 : 0 ≤ K) (a : ℝ) (x : Z4) : Sm l mc K a x ≤ GJ (nphi l mc) 1 x :=
  ENNReal.toReal_mono (fin_phi R.l_pos _ _ _) (SS_mass R.l_pos (by have : 0 ≤ K * a ^ 2 := by positivity
                                                                   linarith) 1 x)

omit R in
lemma eps_lim {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) : Tendsto (fun n => K * a n ^ 2) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (ha.pow 2).const_mul K, Eventually.of_forall fun n => ?_⟩
  have := a0 n
  exact (by positivity : 0 < K * a n ^ 2)

lemma Sm_pos {a : ℝ} (a0 : 0 < a) : 0 < Sm l mc K a 0 := by
  unfold Sm GJ
  rw [← phG_SS]; exact Phi4.G_pos R.l_pos le_rfl 0

/-- `θ` from below at momenta of order `a`. -/
lemma Th_low {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) {k : ℝ} (k0 : 0 < k) {δ : ℝ} (δ0 : 0 < δ) : ∀ᶠ n in atTop, Z - δ < Th (Sm l mc K (a n)) (k * a n) := by
  have Z0 := R.Z_pos
  have pi0 := Real.pi_pos
  have E := eps_lim K0 a0 ha
  have sec := R.sec.comp E
  have chi := R.chi.comp E
  have t1 : Tendsto (fun n => (1 - Real.cos (k * a n)) * ∑' x, Sm l mc K (a n) x) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (chi.const_mul_atTop (by positivity : 0 < 2 / Real.pi ^ 2 * k ^ 2 / K))
    have : ∀ᶠ n in atTop, k * a n < Real.pi := (by simpa using ha.const_mul k : Tendsto (fun n => k * a n) atTop (𝓝 0)).eventually_lt_const pi0
    filter_upwards [this] with n hn
    have an := a0 n
    have c := cos_low (x := k * a n) (by rw [abs_of_pos (by positivity)]; exact hn.le)
    have e : Xi (nphi l (mc + K * a n ^ 2)) 1 = ∑' x, Sm l mc K (a n) x := by
      unfold Sm GJ Xi
      exact ENNReal.tsum_toReal_eq fun x => fin_phi R.l_pos _ _ _
    have x0 : 0 ≤ ∑' x, Sm l mc K (a n) x := tsum_nonneg fun x => ENNReal.toReal_nonneg
    simp only [Function.comp, e]
    calc _ = 2 / Real.pi ^ 2 * (k * a n) ^ 2 * ∑' x, Sm l mc K (a n) x := by field_simp
      _ ≤ _ := by gcongr
  have q : Tendsto (fun n => 1 / ((1 - Real.cos (k * a n)) * ∑' x, Sm l mc K (a n) x) + (∑' x, sq2 x * Sm l mc K (a n) x) / 4 / (∑' x, Sm l mc K (a n) x) ^ 2) atTop (𝓝 (2 / Z)) := by
    have u := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop t1
    have v := sec.div_const 4
    have := u.add v
    rw [zero_add, show 8 / Z / 4 = 2 / Z by ring] at this
    refine this.congr fun n => ?_
    have e : Xi (nphi l (mc + K * a n ^ 2)) 1 = ∑' x, Sm l mc K (a n) x := by
      unfold Sm GJ Xi
      exact ENNReal.tsum_toReal_eq fun x => fin_phi R.l_pos _ _ _
    simp only [Function.comp, e, Sm]; ring
  have w := (tendsto_const_nhds (x := (2 : ℝ))).div q (by positivity)
  rw [show 2 / (2 / Z) = Z by field_simp] at w
  have sm : ∀ᶠ n in atTop, Summable fun x => sq2 x * Sm l mc K (a n) x := by
    filter_upwards [sec.eventually_const_lt (by positivity : 0 < 8 / Z)] with n hn
    by_contra h
    have : ∑' x, sq2 x * GJ (nphi l (mc + K * a n ^ 2)) 1 x = 0 := tsum_eq_zero_of_not_summable h
    simp only [Function.comp, this, zero_div, lt_irrefl] at hn
  have sma : ∀ᶠ n in atTop, k * a n < Real.pi := (by simpa using ha.const_mul k : Tendsto (fun n => k * a n) atTop (𝓝 0)).eventually_lt_const pi0
  filter_upwards [w.eventually_const_lt (sub_lt_self Z δ0), q.eventually_const_lt (by positivity : 0 < 2 / Z), sm, sma] with n h1 h2 h3 h4
  have := low_Th (Sm_fld R K0 (a0 n)) (Sm_pos R K0 (a0 n)) h3 (mul_pos k0 (a0 n)) h4.le
  exact h1.trans_le ((div_le_iff₀ h2).2 this)

omit R K0 in
/-- The error at `π/2`. -/
lemma Fh_pi2 {S : Z4 → ℝ} (F : Fld S) {B : ℝ} (hB : 131072 * S 0 ≤ B) : 0 ≤ Fh S ![Real.pi / 2, 0, 0, 0] ∧ Fh S ![Real.pi / 2, 0, 0, 0] ≤ B := by
  have pi0 := Real.pi_pos
  have h := Th_bd F (k := Real.pi / 2) (by positivity) (by linarith)
  have n := Fh_nonneg F ![Real.pi / 2, 0, 0, 0]
  unfold Th at h
  rw [Real.cos_pi_div_two] at h
  exact ⟨n, by linarith⟩

omit R K0 in
/-- If `θ → Z` at momenta of order `1/L`, then the block averages converge. -/
lemma blocks_Z (Z0 : 0 < Z) {S : ℕ → Z4 → ℝ} (F : ∀ n, Fld (S n)) (s0 : ∀ n, 0 < S n 0) {B : ℝ} (hB : ∀ n, 131072 * S n 0 ≤ B) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (h : ∀ k : ℝ, 0 < k → Tendsto (fun n => Th (S n) ((L n : ℝ)⁻¹ * k)) atTop (𝓝 Z)) {m : ℕ} (hm : 1 ≤ m) (k : Z4) :
    Tendsto (fun n => BB (S n) (L n / m) k / (L n : ℝ) ^ 6) atTop (𝓝 (Z * (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j))) := by
  set L' : ℕ → ℕ := fun n => max 1 (L n) with hLd
  have LL : ∀ᶠ n in atTop, L' n = L n := (hL.eventually_ge_atTop 1).mono fun n h => max_eq_right h
  have L1 : ∀ n, 1 ≤ L' n := fun n => le_max_left _ _
  have hLt : Tendsto L' atTop atTop := hL.congr' (LL.mono fun n h => h.symm)
  have h' : ∀ k : ℝ, 0 < k → Tendsto (fun n => Th (S n) ((L' n : ℝ)⁻¹ * k)) atTop (𝓝 Z) := fun k k0 => (h k k0).congr' (LL.mono fun n h => by simp only [h])
  have h1 : Tendsto (fun n => Th (S n) (L' n : ℝ)⁻¹) atTop (𝓝 Z) := by simpa only [mul_one] using h' 1 one_pos
  have li : Tendsto (fun n => (L' n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hLt)
  have te : Tendsto (fun n => (L' n : ℝ)⁻¹ ^ 2 / Th (S n) (L' n : ℝ)⁻¹ * Fh (S n) ![Real.pi / 2, 0, 0, 0]) atTop (𝓝 0) := by
    have u := (li.pow 2).div h1 Z0.ne'
    rw [zero_pow two_ne_zero, zero_div] at u
    exact u.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨B, fun n => by
      obtain ⟨a, b⟩ := Fh_pi2 (F n) (hB n)
      simp only [Function.comp, Real.norm_eq_abs, abs_of_nonneg a]; exact b⟩)
  have := scale_lim F s0 L1 hLt (fun k k0 => by have := (h' k k0).div h1 Z0.ne'; rw [div_self Z0.ne'] at this; exact this) te hm k
  refine (h1.mul this).congr' ?_
  filter_upwards [LL, h1.eventually_const_lt Z0] with n e p
  have : (0 : ℝ) < L' n := by exact_mod_cast L1 n
  rw [← e]
  unfold nrmL
  have p' := p.ne'
  rw [mul_div_assoc', mul_div_mul_left _ _ p']

/-- `θ` from above at momenta of order `a`. -/
lemma Th_up {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) {k : ℝ} (k0 : 0 < k) {δ : ℝ} (δ0 : 0 < δ) : ∀ᶠ n in atTop, Th (Sm l mc K (a n)) (k * a n) < Z + δ := by
  have Z0 := R.Z_pos
  by_contra hc
  have fr : ∃ᶠ n in atTop, Z + δ ≤ Th (Sm l mc K (a n)) (k * a n) := by
    rw [Filter.not_eventually] at hc; exact hc.mono fun n h => not_lt.1 h
  set B := 131072 * GJ (nphi l mc) 1 0 with hB
  have bS : ∀ n, 131072 * Sm l mc K (a n) 0 ≤ B := fun n => mul_le_mul_of_nonneg_left (Sm_le R K0.le _ _) (by norm_num)
  have F : ∀ n, Fld (Sm l mc K (a n)) := fun n => Sm_fld R K0 (a0 n)
  have key : ∀ i : ℕ, ∃ n j : ℕ, 2 * i + 1 ≤ j ∧ Z + δ ≤ Th (Sm l mc K (a n)) ((2 : ℝ) ^ (j + i))⁻¹ ∧
      Th (Sm l mc K (a n)) ((2 : ℝ) ^ (j - i))⁻¹ - Th (Sm l mc K (a n)) ((2 : ℝ) ^ (j + i))⁻¹ ≤ 1 / ((i : ℝ) + 1) := fun i => by
    set M := ⌈B * (i + 1)⌉₊ + 1 with hM
    have sm : ∀ᶠ n in atTop, k * a n < ((2 : ℝ) ^ (i + 1 + 2 * i * M))⁻¹ :=
      (by simpa using ha.const_mul k : Tendsto (fun n => k * a n) atTop (𝓝 0)).eventually_lt_const (by positivity)
    obtain ⟨n, h1, h2⟩ := (fr.and_eventually sm).exists
    set g : ℕ → ℝ := fun t => Th (Sm l mc K (a n)) ((2 : ℝ) ^ (i + 1 + 2 * i * t))⁻¹ with hg
    have gl : ∀ t ≤ M, Z + δ ≤ g t := fun t ht => h1.trans (Th_mono (F n) (mul_pos k0 (a0 n)).le (h2.le.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by gcongr)))) (two_inv _).2)
    have tel := sum_range_sub' g M
    obtain ⟨t, ht, hs⟩ : ∃ t ∈ range M, g t - g (t + 1) ≤ 1 / ((i : ℝ) + 1) := by
      by_contra h
      push_neg at h
      have h := sum_le_sum fun t ht => (h t ht).le
      rw [tel, sum_const, card_range, nsmul_eq_mul] at h
      have b := (Th_bd (F n) (two_inv (i + 1 + 2 * i * 0)).1.le (two_inv _).2).trans (bS n)
      have c := gl M le_rfl
      have d : B * (i + 1) ≤ M := (Nat.le_ceil _).trans (by rw [hM]; push_cast; linarith)
      have e : B ≤ M * (1 / ((i : ℝ) + 1)) := by rw [mul_one_div, le_div_iff₀ (by positivity)]; exact d
      change g 0 ≤ B at b
      linarith
    refine ⟨n, 2 * i + 1 + 2 * i * t, by omega, ?_, ?_⟩
    · have := gl (t + 1) (mem_range.1 ht)
      simp only [hg] at this
      rwa [show i + 1 + 2 * i * (t + 1) = 2 * i + 1 + 2 * i * t + i by ring] at this
    · rw [show 2 * i + 1 + 2 * i * t - i = i + 1 + 2 * i * t by omega, show 2 * i + 1 + 2 * i * t + i = i + 1 + 2 * i * (t + 1) by ring]
      exact hs
  choose n j j1 lo df using key
  set S : ℕ → Z4 → ℝ := fun i => Sm l mc K (a (n i)) with hS
  set L : ℕ → ℕ := fun i => 2 ^ j i with hLd
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun i => (by have := j1 i; omega : i ≤ j i).trans Nat.lt_two_pow_self.le) tendsto_id
  have L1 : ∀ i, 1 ≤ L i := fun i => Nat.one_le_two_pow
  have FS : ∀ i, Fld (S i) := fun i => F _
  have cL : ∀ i, ((L i : ℕ) : ℝ) = 2 ^ j i := fun i => by simp [hLd]
  -- `θ` is almost constant
  have cl : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop, Z + δ ≤ Th (S i) ((L i : ℝ)⁻¹ * q) ∧ |Th (S i) ((L i : ℝ)⁻¹ * q) - Th (S i) (L i : ℝ)⁻¹| ≤ 1 / ((i : ℝ) + 1) := fun q q0 => by
    have p2 : Tendsto (fun i : ℕ => (2 : ℝ) ^ i) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    filter_upwards [p2.eventually_ge_atTop q, p2.eventually_ge_atTop q⁻¹] with i h1 h2
    have a1 : ((2 : ℝ) ^ (j i + i))⁻¹ = (L i : ℝ)⁻¹ * (2 ^ i)⁻¹ := by rw [cL, pow_add, mul_inv]
    have a2 : ((2 : ℝ) ^ (j i - i))⁻¹ = (L i : ℝ)⁻¹ * 2 ^ i := by
      have := j1 i
      rw [cL]
      have e : (2 : ℝ) ^ j i = 2 ^ (j i - i) * 2 ^ i := by rw [← pow_add]; congr 1; omega
      rw [e]; field_simp
    have Li : 0 < (L i : ℝ)⁻¹ := by rw [cL]; positivity
    have rng : ∀ q' : ℝ, q' ≤ 2 ^ i → (2 ^ i)⁻¹ ≤ q' → Th (S i) ((2 : ℝ) ^ (j i + i))⁻¹ ≤ Th (S i) ((L i : ℝ)⁻¹ * q') ∧ Th (S i) ((L i : ℝ)⁻¹ * q') ≤ Th (S i) ((2 : ℝ) ^ (j i - i))⁻¹ := fun q' b1 b2 => by
      have c1 : ((2 : ℝ) ^ (j i + i))⁻¹ ≤ (L i : ℝ)⁻¹ * q' := by rw [a1]; gcongr
      have c2 : (L i : ℝ)⁻¹ * q' ≤ ((2 : ℝ) ^ (j i - i))⁻¹ := by rw [a2]; gcongr
      exact ⟨Th_mono (FS i) (two_inv _).1.le c1 (c2.trans (two_inv _).2), Th_mono (FS i) ((two_inv _).1.le.trans c1) c2 (two_inv _).2⟩
    have u := rng q h1 (inv_le_of_inv_le₀ q0 h2)
    have v := rng 1 (one_le_pow₀ one_le_two) (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
    rw [mul_one] at v
    have d := df i
    have o := lo i
    exact ⟨o.trans u.1, abs_le.2 ⟨by linarith [u.1, v.2], by linarith [u.2, v.1]⟩⟩
  have tk : ∀ q : ℝ, 0 < q → Tendsto (fun i => Th (S i) ((L i : ℝ)⁻¹ * q) / Th (S i) (L i : ℝ)⁻¹) atTop (𝓝 1) := fun q q0 => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (by have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const Z; rw [zero_div] at this; exact this))
    filter_upwards [cl q q0, cl 1 one_pos] with i h1 h2
    rw [mul_one] at h2
    have p : 0 < Th (S i) (L i : ℝ)⁻¹ := by linarith [h2.1]
    rw [Real.norm_eq_abs, div_sub_one p.ne', abs_div, abs_of_pos p]
    exact div_le_div₀ (by positivity) h1.2 Z0 (by linarith [h2.1])
  have li : Tendsto (fun i => (L i : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hL)
  have te : Tendsto (fun i => (L i : ℝ)⁻¹ ^ 2 / Th (S i) (L i : ℝ)⁻¹ * Fh (S i) ![Real.pi / 2, 0, 0, 0]) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (g := fun i => (L i : ℝ)⁻¹ ^ 2 / Z * B) (by simpa using ((li.pow 2).div_const Z).mul_const B)
    · filter_upwards [cl 1 one_pos] with i h
      rw [mul_one] at h
      have := (Fh_pi2 (FS i) (bS _)).1
      have : 0 ≤ Th (S i) (L i : ℝ)⁻¹ := by linarith [h.1]
      positivity
    · filter_upwards [cl 1 one_pos] with i h
      rw [mul_one] at h
      obtain ⟨u, v⟩ := Fh_pi2 (FS i) (bS _)
      have : Z ≤ Th (S i) (L i : ℝ)⁻¹ := by linarith [h.1]
      exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) Z0 this) v u (by positivity)
  set k3 : Z4 := fun j => if j = 0 then 3 else 0 with hk3
  have s := scale_lim FS (fun i => Sm_pos R K0 (a0 _)) L1 hL tk te le_rfl k3
  have c := (crit_all R hL le_rfl k3).div_const (Z + δ)
  have I0 : 0 < IK fun j => (k3 j : ℝ) := IK_three
  have := le_of_tendsto_of_tendsto s c (by
    filter_upwards [cl 1 one_pos] with i h
    rw [mul_one] at h
    have p : 0 < Th (S i) (L i : ℝ)⁻¹ := by linarith [h.1]
    have Lp : (0 : ℝ) < L i := by exact_mod_cast L1 i
    have b : BB (S i) (L i / 1) k3 ≤ BB (GJ (nphi l mc) 1) (L i / 1) k3 := sum_le_sum fun y _ => sum_le_sum fun z _ => Sm_le R K0.le _ _
    have b0 : 0 ≤ BB (GJ (nphi l mc) 1) (L i / 1) k3 := sum_nonneg fun y _ => sum_nonneg fun z _ => ENNReal.toReal_nonneg
    unfold nrmL
    rw [div_div, mul_comm ((L i : ℝ) ^ 6)]
    exact div_le_div₀ b0 b (by positivity) (by gcongr; exact h.1))
  simp only [Nat.cast_one, one_pow, inv_one, one_mul] at this
  rw [le_div_iff₀ (by positivity)] at this
  nlinarith

/-- **The shifted models have the block averages of the critical model.** -/
theorem shift_blocks {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (La : Tendsto (fun n => (L n : ℝ) * a n) atTop (𝓝 1)) {m : ℕ} (hm : 1 ≤ m) (k : Z4) :
    Tendsto (fun n => BB (Sm l mc K (a n)) (L n / m) k / (L n : ℝ) ^ 6) atTop (𝓝 (Z * (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j))) := by
  refine blocks_Z R.Z_pos (fun n => Sm_fld R K0 (a0 n)) (fun n => Sm_pos R K0 (a0 n)) (B := 131072 * GJ (nphi l mc) 1 0)
    (fun n => mul_le_mul_of_nonneg_left (Sm_le R K0.le _ _) (by norm_num)) hL (fun q q0 => ?_) hm k
  have pi0 := Real.pi_pos
  have rg : ∀ᶠ n in atTop, q / 2 * a n ≤ (L n : ℝ)⁻¹ * q ∧ (L n : ℝ)⁻¹ * q ≤ 2 * q * a n ∧ 2 * q * a n < Real.pi := by
    have s : ∀ᶠ n in atTop, 2 * q * a n < Real.pi := (by simpa using ha.const_mul (2 * q) : Tendsto (fun n => 2 * q * a n) atTop (𝓝 0)).eventually_lt_const pi0
    filter_upwards [s, La.eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1), La.eventually_lt_const (by norm_num : (1 : ℝ) < 2), hL.eventually_gt_atTop 0] with n h1 h2 h3 h4
    have : (0 : ℝ) < L n := by exact_mod_cast h4
    refine ⟨?_, ?_, h1⟩
    · rw [inv_mul_eq_div, le_div_iff₀ this]; nlinarith
    · rw [inv_mul_eq_div, div_le_iff₀ this]; nlinarith
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [rg, Th_low R K0 a0 ha (half_pos q0) (sub_pos.2 hx)] with n h1 h2
    have := Th_mono (Sm_fld R K0 (a0 n)) (by have := a0 n; positivity) h1.1 (h1.2.1.trans h1.2.2.le)
    linarith
  · filter_upwards [rg, Th_up R K0 a0 ha (by positivity : 0 < 2 * q) (sub_pos.2 hx)] with n h1 h2
    have := Th_mono (Sm_fld R K0 (a0 n)) ((by have := a0 n; positivity : 0 ≤ q / 2 * a n).trans h1.1) h1.2.1 h1.2.2.le
    linarith

end DSTriviality.Flat
