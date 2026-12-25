module

public import DSTriviality.StatementSmallCoupling
public import DSTriviality.MomLat
public import DSTriviality.BridgeMass
public import DSTriviality.BridgeRight
public import DSTriviality.FreeBd

/-!
# The torus of the published theorems

`torG_gT`: the two-point function on the torus of `StatementSmallCoupling.lean` is that of `TorBox.lean`, for the single-site law `nphi (g/4) (ν + 8)` and coupling one.
`tor_pt`, `tor_sus`, `tor_sub`: below the critical point the two-point function and the susceptibility of the torus converge to those of the infinite lattice with free boundary, and bounded
susceptibilities on large tori imply that the model is subcritical.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open GS
open Current (Z4 zb mem_zb nrm nrm_zero)
open Spin (Law gV)

section
variable {n : ℕ} [NeZero n]

/-- The sum over the neighbours on the torus. -/
lemma tA_sum (hn : 2 < n) (x : To n) (f : To n → ℝ) : ∑ y, (tA x y : ℝ) * f y = ∑ i, (f (x + Pi.single i 1) + f (x - Pi.single i 1)) := by
  classical
  have F : Fact (1 < n) := ⟨by omega⟩
  have one0 : (1 : ZMod n) ≠ 0 := one_ne_zero
  have two0 : (1 : ZMod n) ≠ -1 := fun h => by
    have : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd two_pos this) (by omega)
  have inj : ∀ {i j : Fin 4} {a b : ZMod n}, a ≠ 0 → (Pi.single i a : To n) = Pi.single j b → i = j ∧ a = b := fun {i j a b} a0 h => by
    have e := congrFun h i
    rw [Pi.single_eq_same] at e
    by_cases k : i = j
    · subst k; rw [Pi.single_eq_same] at e; exact ⟨rfl, e⟩
    · rw [Pi.single_eq_of_ne k] at e; exact absurd e a0
  have key : ∀ y, (tA x y : ℝ) = ∑ i, ((if y = x + Pi.single i 1 then (1 : ℝ) else 0) + if y = x - Pi.single i 1 then 1 else 0) := fun y => by
    have nb : tnn x y ↔ ∃ i, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1 := by
      constructor
      · rintro ⟨j, h, k⟩
        refine ⟨j, h.symm.imp (fun h => ?_) fun h => ?_⟩
        · ext l; by_cases e : l = j
          · subst e; simp [← h]
          · simp [e, k l e]
        · ext l; by_cases e : l = j
          · subst e; simp [← h]
          · simp [e, k l e]
      · rintro ⟨j, h | h⟩
        · exact ⟨j, Or.inr (by rw [h]; simp), fun l hl => by rw [h]; simp [hl]⟩
        · exact ⟨j, Or.inl (by rw [h]; simp), fun l hl => by rw [h]; simp [hl]⟩
    unfold tA
    by_cases h : tnn x y
    · rw [ite_eq_left h]
      obtain ⟨j, hj⟩ := nb.1 h
      rw [Finset.sum_eq_single j]
      · rcases hj with rfl | rfl
        · rw [ite_eq_left rfl, ite_eq_right, add_zero, NNReal.coe_one]
          intro h
          rw [sub_eq_add_neg, add_right_inj, ← Pi.single_neg] at h
          exact two0 (inj one0 h).2
        · rw [ite_eq_left rfl, ite_eq_right, zero_add, NNReal.coe_one]
          intro h
          rw [sub_eq_add_neg, add_right_inj, ← Pi.single_neg] at h
          exact two0 (inj one0 h.symm).2
      · intro i _ hi
        have a : ∀ e e' : ZMod n, e ≠ 0 → x + Pi.single j e ≠ x + Pi.single i e' := fun e e' e0 h => hi (inj e0 (add_left_cancel h)).1.symm
        have b : ∀ z : To n, ∀ i, z - Pi.single i 1 = z + Pi.single i (-1) := fun z i => by rw [Pi.single_neg, sub_eq_add_neg]
        rcases hj with rfl | rfl
        · rw [ite_eq_right (a _ _ one0), ite_eq_right (by rw [b]; exact a _ _ one0), add_zero]
        · rw [b x j, ite_eq_right (a _ _ (neg_ne_zero.2 one0)), ite_eq_right (by rw [b]; exact a _ _ (neg_ne_zero.2 one0)), add_zero]
      · simp
    · rw [ite_eq_right h, NNReal.coe_zero]
      symm
      refine sum_eq_zero fun i _ => ?_
      rw [ite_eq_right fun e => h (nb.2 ⟨i, Or.inl e⟩), ite_eq_right fun e => h (nb.2 ⟨i, Or.inr e⟩), add_zero]
  simp only [key, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

/-- **The two definitions of the torus agree.** -/
lemma torG_gT (hn : 2 < n) {g : ℝ} (g0 : 0 < g) (ν : ℝ) (x : To n) : _root_.FlatTriviality.torG n g ν x = gT (nphi (g / 4) (ν + 8)) 1 n 0 x := by
  have e : ∀ φ : To n → ℝ, Real.exp (-_root_.FlatTriviality.torU n g ν φ) = PhiFour.weight (fun _ => 4 * (g / 4)) (fun _ => ν + 8) (mJ (tJ 1)) φ := fun φ => by
    unfold PhiFour.weight PhiFour.site PhiFour.pair _root_.FlatTriviality.torU
    congr 1
    have h : ∀ x, ∑ j, mJ (tJ 1) x j * φ x * φ j = φ x * ∑ i, (φ (x + Pi.single i 1) + φ (x - Pi.single i 1)) := fun x => by
      rw [← tA_sum hn x φ, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [mJ, tJ, one_mul]; ring
    simp only [h]
    rw [mul_sum, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [Fin.sum_univ_four]
    ring
  unfold gT
  rw [Dom.G_S2 (by positivity)]
  unfold _root_.FlatTriviality.torG PhiFour.S2 PhiFour.avg
  simp only [e]

end

section
variable {ρ : Measure ℝ} (hρ : Law ρ) {J : ℝ≥0}
include hρ

/-- Bounded susceptibilities on large tori. -/
lemma tor_sub {X : ℝ} (h : ∀ r : ℕ, ∃ (n : ℕ) (_ : NeZero n), 2 * r + 1 < n ∧ ∑ y, gT ρ J n 0 y ≤ X) : ∑' x, SS ρ J x ≠ ∞ := by
  have X0 : 0 ≤ X := by obtain ⟨n, _, -, h⟩ := h 0; exact (sum_nonneg fun y _ => gT_nonneg hρ J _ _).trans h
  refine (Xi_box hρ X0 fun r => ?_).1
  obtain ⟨n, _, hn, h⟩ := h r
  refine le_trans ?_ h
  have z : (0 : Z4) ∈ zb r := mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)
  calc _ ≤ ∑ x ∈ zb r, gT ρ J n 0 (pr _ x) := sum_le_sum fun x hx => by have := box_torus hρ J hn z hx; rwa [pr_zero] at this
    _ = ∑ y ∈ (zb r).image (pr n), gT ρ J n 0 y := (sum_image fun x hx y hy h => pr_inj hn ((mem_zb.1 hx).trans (Nat.le_succ _)) (mem_zb.1 hy) h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => gT_nonneg hρ J _ _

variable (hA : AddLaw ρ) (hL : LiebLaw ρ) (hs : ∑' x, SS ρ J x ≠ ∞)
include hA hL hs

/-- The susceptibility. -/
lemma tor_sus {m : ℕ → ℕ} [∀ N, NeZero (m N)] (hm : Tendsto m atTop atTop) : Tendsto (fun N => ∑ y, gT ρ J (m N) 0 y) atTop (𝓝 (Xi ρ J)) := by
  have h := (Mom.tor_lim hρ hA hL hs (c := fun _ _ => 1) (c' := fun _ => 1) (fun _ _ => by simp) fun _ => tendsto_const_nhds).comp ((tendsto_sub_atTop_nat 1).comp hm)
  simp only [mul_one] at h
  rw [show ∑' x, (SS ρ J x).toReal = Xi ρ J from (ENNReal.tsum_toReal_eq fun x => ne_top_of_le_ne_top hs (ENNReal.le_tsum x)).symm] at h
  refine h.congr fun N => ?_
  have e : m N - 1 + 1 = m N := Nat.succ_pred (NeZero.ne _)
  have k : ∀ (a b : ℕ) [NeZero a] [NeZero b], a = b → ∑ y, gT ρ J a 0 y = ∑ y, gT ρ J b 0 y := fun a b _ _ h => by subst h; congr!
  exact k _ _ e

/-- The two-point function. -/
lemma tor_pt {m : ℕ → ℕ} [∀ N, NeZero (m N)] (hm : Tendsto m atTop atTop) (x : Z4) : Tendsto (fun N => gT ρ J (m N) 0 (pr (m N) x)) atTop (𝓝 (GJ ρ J x)) := by
  classical
  have fx : ∀ x, SS ρ J x ≠ ∞ := fun x => ne_top_of_le_ne_top hs (ENNReal.le_tsum x)
  refine Metric.tendsto_nhds.2 fun ε e0 => ?_
  obtain ⟨r, -, h, h'⟩ := Mom.tor_close hρ hA hL hs (by positivity : 0 < ε / 3)
  filter_upwards [hm.eventually_gt_atTop (2 * max r (nrm x) + 1)] with N hN
  have hr : 2 * r + 1 < m N := by omega
  have d := Mom.tor_diff hρ hA hL hs hr (h _ hr) (c := fun y => if y = pr (m N) x then 1 else 0) fun y => by split_ifs <;> simp
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at d
  have s : ∑ v ∈ zb r, (if pr (m N) v = pr (m N) x then gV ρ (fl J) (zb r) 0 v else 0) = if x ∈ zb r then gV ρ (fl J) (zb r) 0 x else 0 := by
    have : ∀ v ∈ zb r, (if pr (m N) v = pr (m N) x then gV ρ (fl J) (zb r) 0 v else 0) = if v = x then gV ρ (fl J) (zb r) 0 v else 0 := fun v hv => by
      have k : pr (m N) v = pr (m N) x ↔ v = x := ⟨fun h => pr_inj hN (((mem_zb.1 hv).trans (le_max_left _ _)).trans (Nat.le_succ _)) (le_max_right _ _) h, fun h => by rw [h]⟩
      simp only [k]
    rw [sum_congr rfl this, sum_ite_eq']
  rw [s] at d
  have b0 := Mom.box_nn hρ hs r
  have b1 := Mom.box_le hs r
  have c : 0 ≤ GJ ρ J x - (if x ∈ zb r then gV ρ (fl J) (zb r) 0 x else 0) ∧ GJ ρ J x - (if x ∈ zb r then gV ρ (fl J) (zb r) 0 x else 0) ≤ ε / 3 := by
    constructor
    · split_ifs
      · exact sub_nonneg.2 (b1 x)
      · rw [sub_zero]; exact ENNReal.toReal_nonneg
    · have t := (Xi_sum hs (insert x (zb r))).trans h'
      split_ifs with hx
      · rw [insert_eq_of_mem hx, ← sum_erase_add _ _ hx, ← sum_erase_add (zb r) (fun x => gV ρ (fl J) (zb r) 0 x) hx] at t
        have := sum_le_sum fun v (_ : v ∈ (zb r).erase x) => b1 v
        change GJ ρ J x - _ ≤ _
        unfold GJ; linarith
      · rw [sum_insert hx] at t
        have := sum_le_sum fun v (_ : v ∈ zb r) => b1 v
        unfold GJ; linarith
  rw [Real.dist_eq]
  have := abs_le.1 d
  rw [abs_lt]
  set q := if x ∈ zb r then gV ρ (fl J) (zb r) 0 x else 0
  constructor <;> linarith [c.1, c.2, this.1, this.2]

end

/-! ### The logarithmic law -/

open _root_.FlatTriviality (logLaw)

lemma logLaw_pos {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) : 0 < logLaw ε := mul_pos (inv_pos.2 e0) (Real.rpow_pos_of_pos (Real.log_pos ((one_lt_inv₀ e0).2 e1)) _)

lemma logLaw_top : Tendsto (fun ε => ε * logLaw ε) (𝓝[>] 0) atTop := by
  have : Tendsto (fun ε : ℝ => Real.log ε⁻¹ ^ (1 / 3 : ℝ)) (𝓝[>] 0) atTop := (tendsto_rpow_atTop (by norm_num)).comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (e0 : 0 < ε)
  unfold logLaw; rw [← mul_assoc, mul_inv_cancel₀ e0.ne', one_mul]

/-- What the proof uses from the published theorems. -/
structure RGFlat (l mc Z : ℝ) : Prop where
  l_pos : 0 < l
  Z_pos : 0 < Z
  crit : Jc (nphi l mc) = 1
  sub : ∀ m, mc < m → ∑' x, SS (nphi l m) 1 x ≠ ∞
  decay : Tendsto (fun x => GJ (nphi l mc) 1 x * (4 * Real.pi ^ 2 * _root_.FlatTriviality.sq2 x)) cofinite (𝓝 Z)
  chi : Tendsto (fun ε => ε * Xi (nphi l (mc + ε)) 1) (𝓝[>] 0) atTop
  sec : Tendsto (fun ε => (∑' x, _root_.FlatTriviality.sq2 x * GJ (nphi l (mc + ε)) 1 x) / Xi (nphi l (mc + ε)) 1 ^ 2) (𝓝[>] 0) (𝓝 (8 / Z))

/-- **The published theorems for the infinite lattice with free boundary.** -/
theorem rg_flat {L : ℕ} (hL : 2 ≤ L) {g : ℝ} (g0 : 0 < g) (H : _root_.FlatTriviality.RGInput L g) : ∃ mc Z, RGFlat (g / 4) mc Z := by
  obtain ⟨_, νc, z, A, G, χ, Gc, R⟩ := H
  set l := g / 4 with hl
  have l0 : 0 < l := by positivity
  have I : ∀ m, Law (nphi l m) := fun m => nphi_law l0
  have LL : ∀ m, LiebLaw (nphi l m) := fun m => lieb_phi l0 m
  have AA : ∀ m, AddLaw (nphi l m) := fun m => add_law_phi l0 m
  have fin := fun m => fin_phi l0 m
  have bd := fun m => bdd_phi l0 m
  set mc := νc + 8 with hmc
  have mt : Tendsto (fun N : ℕ => L ^ N) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < L)
  have e1 : ∀ᶠ N : ℕ in atTop, 2 < L ^ N := mt.eventually_gt_atTop 2
  have ez : ∀ ε, νc + ε + 8 = mc + ε := fun ε => by rw [hmc]; ring
  -- subcritical, and the two limits
  have sb : ∀ᶠ ε in 𝓝[>] 0, ∑' x, SS (nphi l (mc + ε)) 1 x ≠ ∞ := by
    filter_upwards [R.susc] with ε h
    refine tor_sub (I _) (X := χ ε + 1) fun r => ?_
    obtain ⟨N, h1, h2, h3⟩ := ((h.eventually_le_const (lt_add_one _)).and (e1.and (mt.eventually_gt_atTop (2 * r + 1)))).exists
    refine ⟨L ^ N, inferInstance, h3, ?_⟩
    simpa only [torG_gT h2 g0, ez] using h1
  have cx : ∀ᶠ ε in 𝓝[>] 0, χ ε = Xi (nphi l (mc + ε)) 1 := by
    filter_upwards [R.susc, sb] with ε h s
    refine tendsto_nhds_unique h ((tor_sus (I _) (AA _) (LL _) s mt).congr' ?_)
    filter_upwards [e1] with N hN
    simp only [torG_gT hN g0, ez]; rfl
  have cG : ∀ᶠ ε in 𝓝[>] 0, ∀ x, G ε x = GJ (nphi l (mc + ε)) 1 x := by
    filter_upwards [R.twoPt, sb] with ε h s x
    refine tendsto_nhds_unique (h x) ((tor_pt (I _) (AA _) (LL _) s mt x).congr' ?_)
    filter_upwards [e1] with N hN
    rw [torG_gT hN g0, ez]; rfl
  have sub : ∀ m, mc < m → ∑' x, SS (nphi l m) 1 x ≠ ∞ := fun m hm => by
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ m - mc := nhdsWithin_le_nhds (eventually_le_nhds (sub_pos.2 hm))
    obtain ⟨ε, h1, h2⟩ := (sb.and this).exists
    exact ne_top_of_le_ne_top h1 (ENNReal.tsum_le_tsum fun x => SS_mass l0 (by linarith) 1 x)
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 := by filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds one_pos)] with ε a b using ⟨a, b⟩
  have chi : Tendsto (fun ε => ε * Xi (nphi l (mc + ε)) 1) (𝓝[>] 0) atTop := by
    have := (logLaw_top.const_mul_atTop R.A_pos).atTop_mul_pos one_pos R.div
    refine this.congr' ?_
    filter_upwards [cx, small] with ε h ⟨a, b⟩
    have := logLaw_pos a b
    have := R.A_pos
    rw [← h]; field_simp
  -- criticality
  have crit : Jc (nphi l mc) = 1 := by
    have up : ∀ ε, 0 < ε → 1 ≤ Jc (nphi l (mc + ε)) := fun ε h => le_csSup (bd _) (sub _ (by linarith))
    have le : 1 ≤ Jc (nphi l mc) := by
      have c := ((Jc_cont_mass l0).tendsto mc).mono_left (nhdsWithin_le_nhds (s := Set.Ioi mc))
      have : (1 : ℝ) ≤ Jc (nphi l mc) := ge_of_tendsto c (by
        filter_upwards [self_mem_nhdsWithin] with m (hm : mc < m)
        have := up (m - mc) (sub_pos.2 hm)
        rw [add_sub_cancel] at this
        exact_mod_cast this)
      exact_mod_cast this
    refine le_antisymm ?_ le
    by_contra h
    have s := lt_Jc (I mc) (LL mc) (fin mc) (bd mc) (not_le.1 h)
    obtain ⟨ε, h1, a, b⟩ := ((chi.eventually_gt_atTop (Xi (nphi l mc) 1)).and small).exists
    have : Xi (nphi l (mc + ε)) 1 ≤ Xi (nphi l mc) 1 := ENNReal.toReal_mono s (ENNReal.tsum_le_tsum fun x => SS_mass l0 (by linarith) 1 x)
    have x0 : 0 ≤ Xi (nphi l (mc + ε)) 1 := ENNReal.toReal_nonneg
    nlinarith
  -- the critical two-point function
  have cGc : ∀ x, Gc x = GJ (nphi l mc) 1 x := fun x => by
    have lw : Tendsto (fun ε => GJ (nphi l (mc + ε)) 1 x) (𝓝[>] 0) (𝓝 (GJ (nphi l mc) 1 x)) := by
      have p := phi_mass l0 mc x
      rw [crit] at p
      have e : ∀ m, Phi4.phG0 l m 1 x = (SS (nphi l m) 1 x).toReal := fun m => by unfold Phi4.phG0; rw [phG_SS]
      simp only [e] at p
      have q := both_mass l0 mc 1 p
      have r : Tendsto (fun ε : ℝ => mc + ε) (𝓝[>] 0) (𝓝 mc) := by
        have c : Continuous fun ε : ℝ => mc + ε := by fun_prop
        have := c.tendsto 0
        rw [add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact q.tendsto.comp r
    refine tendsto_nhds_unique (R.crit x) (lw.congr' ?_)
    filter_upwards [cG] with ε h using (h x).symm
  have Zp := R.z_pos
  obtain ⟨h, hf, hp, has⟩ := FlatTriviality.free_ex
  refine ⟨mc, 1 + z, l0, Zp, crit, sub, ?_, chi, ?_⟩
  · have := ((R.decay h hf).mul has).const_mul (1 + z)
    rw [mul_one, mul_one] at this
    refine this.congr fun x => ?_
    have := (hp x).ne'
    rw [cGc]; field_simp
  · have t := R.length.div R.div one_ne_zero
    have := t.const_mul (8 / (1 + z))
    rw [div_one, mul_one] at this
    refine this.congr' ?_
    filter_upwards [cx, cG, small, chi.eventually_gt_atTop 0] with ε h1 h2 ⟨a, b⟩ h3
    have l1 := logLaw_pos a b
    have x0 : 0 < Xi (nphi l (mc + ε)) 1 := (pos_iff_pos_of_mul_pos h3).1 a
    have := R.A_pos
    simp only [Pi.div_apply, h1, h2]
    unfold _root_.FlatTriviality.sq2
    field_simp

end DSTriviality.Flat
