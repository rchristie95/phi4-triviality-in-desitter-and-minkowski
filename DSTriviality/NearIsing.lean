module

public import DSTriviality.CritScale
public import DSTriviality.TileB
public import DSTriviality.RightCrit
public import DSTriviality.BoxSuper
public import DSTriviality.IsingNewman

/-!
# `φ⁴` with deep wells near its critical point

The law `W B` with density `exp(-B (s² - 1)²)` tends to that of an Ising spin as `B → ∞`.  `Jc_deep`: its critical coupling tends to that of the Ising model.  `near_ising`: the two-point function in infinite
volume, at any coupling between the critical one and `1 + ε` times this, is close to that of the critical Ising model if `B` is large and `ε` is small.  The bound from above uses free energies of boxes and the
continuity from the right of the Ising model.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current Src GS Tile
open Spin (G gV ising ising_law Law gInf)

/-! ### Another direction for the couplings -/

section torus
variable {n : ℕ}

/-- Pairs on the torus at displacement `± w`. -/
noncomputable def tQ (w x y : To n) : ℝ := (if y = x + w then 1 else 0) + if x = y + w then 1 else 0

variable [NeZero n]

lemma tQ_row (w x : To n) : ∑ y, tQ w x y ≤ 2 := by
  unfold tQ
  rw [sum_add_distrib]
  have : ∀ y, x = y + w ↔ y = x - w := fun y => by rw [eq_sub_iff_add_eq, eq_comm]
  simp only [this, sum_ite_eq', mem_univ, ite_true]; norm_num

lemma hom_dir (J : ℝ≥0) (w : To n) : Hom (mJ (tJ (n := n) J)) (mJ tA + Matrix.of (tQ w)) 0 10 0 where
  tr x := ⟨Equiv.addRight x, (shift_pres J x).1, (shift_pres J x).2.1, fun a b => by
    rw [Matrix.add_apply, Matrix.add_apply, (shift_pres J x).2.2]
    congr 1
    have k : ∀ c d : To n, d + x = c + x + w ↔ d = c + w := fun c d => by rw [add_right_comm c x w, add_left_inj]
    change tQ w (a + x) (b + x) = tQ w a b
    unfold tQ; simp only [k]⟩
  Q0 x y := add_nonneg (NNReal.coe_nonneg _) (by change 0 ≤ tQ w x y; unfold tQ; split_ifs <;> norm_num)
  sy x y := by
    rw [Matrix.add_apply, Matrix.add_apply]
    congr 1
    · exact congrArg _ (tA_symm x y)
    · change tQ w x y = tQ w y x; unfold tQ; rw [add_comm]
  row x := by
    simp only [Matrix.add_apply, sum_add_distrib, Matrix.of_apply]
    have a := (hom_adj (n := n) J J.2).row x
    have b := tQ_row w x
    linarith
  off s hs x y _ := by
    simp only [Ks, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    have a : 0 ≤ mJ (tJ (n := n) J) x y := NNReal.coe_nonneg _
    have b : 0 ≤ mJ (tA (n := n)) x y + tQ w x y := add_nonneg (NNReal.coe_nonneg _) (by unfold tQ; split_ifs <;> norm_num)
    have := mul_nonneg (neg_nonneg.2 hs) b
    linarith
end torus

lemma pr_add {n : ℕ} (x v : Z4) : pr n (x + v) = pr n x + pr n v := by ext i; simp [pr]

lemma tQ_box {n r : ℕ} {v x y : Z4} (hn : 2 * r + nrm v < n) (hx : nrm x ≤ r) (hy : nrm y ≤ r) : tQ (pr n v) (pr n x) (pr n y) = Qv v x y := by
  have key : ∀ {a b : Z4}, nrm a ≤ r → nrm b ≤ r → (pr n b = pr n a + pr n v ↔ b = a + v) := fun {a b} ha hb => by
    rw [← pr_add]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    ext i
    have e := congrFun h i
    unfold pr at e
    have d := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
    have h1 := nrm_le.1 ha i
    have h2 := nrm_le.1 hb i
    have h3 := le_nrm v i
    rw [Pi.add_apply] at d ⊢
    have := Int.eq_zero_of_abs_lt_dvd d (by rw [abs_lt]; constructor <;> omega)
    omega
  unfold tQ Qv
  have k1 := key hx hy
  have k2 := key hy hx
  congr 1
  · by_cases h : y = x + v
    · rw [ite_eq_left h, ite_eq_left (k1.2 h)]
    · rw [ite_eq_right h, ite_eq_right (mt k1.1 h)]
  · by_cases h : x = y + v
    · rw [ite_eq_left h, ite_eq_left (k2.2 h)]
    · rw [ite_eq_right h, ite_eq_right (mt k2.1 h)]

/-- Continuity from the right for the critical Ising model, if the couplings between neighbours and at displacement `v` are raised together. -/
theorem ising_dir (v : Z4) : Tendsto (fun t : ℝ => (gInf (ising 1) (fun x y => fl (Jc (ising 1)) x y + t * (zA x y + Qv v x y)) v 0).toReal) (𝓝[≥] 0) (𝓝 (SS (ising 1) (Jc (ising 1)) v).toReal) := by
  refine right_cont (ising_law 1) four_ising (fin_ising _) (q := 10) (by norm_num) (fun x y => add_nonneg (by unfold zA; split_ifs <;> norm_num) (Qv_nonneg v x y))
    (fun x y => by rw [Qv_symm]; unfold zA; rw [Spin.nn_symm]) (T := fun n => mJ tA + Matrix.of (tQ (pr (n + 3) v))) (fun n => hom_dir _ _) (w := nrm v) (fun n r hn hw x y => ?_) (fun m m0 => ?_) v
  · rw [Matrix.add_apply, zA_box n r hn x y]
    congr 1
    exact tQ_box hw (mem_zb.1 x.2) (mem_zb.1 y.2)
  · obtain ⟨h, h0, fr⟩ := ising_mag m0
    refine ⟨h, h0, fr.mono fun n hn => ?_⟩
    unfold mg us at hn ⊢
    rw [Ks0] at hn ⊢
    exact hn

/-! ### Finite volume -/

/-- The law with wells at `± 1`. -/
noncomputable abbrev W (B : ℝ) : Measure ℝ := nphi B (-4 * B)

lemma gV_deep (K : Z4 → Z4 → ℝ) (V : Finset Z4) (x y : Z4) : Tendsto (fun B => gV (W B) K V x y) atTop (𝓝 (gV (ising 1) K V x y)) := by
  unfold gV
  split_ifs with h
  · refine (LeeYang.avg_lim (fun a b : V => K a b) (f := fun φ => φ ⟨x, h.1⟩ * φ ⟨y, h.2⟩) (by fun_prop) ((PhiFour.Tame.coord _).mul (.coord _))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with B hB
    exact (ev_avg hB _ _).symm
  · exact tendsto_const_nhds

lemma gV_ising_one {K : Z4 → Z4 → ℝ} (V : Finset Z4) (x y : Z4) : gV (ising 1) K V x y ≤ 1 := by
  unfold gV
  split_ifs with h
  · unfold G
    rw [LeeYang.ev_sum _ (by fun_prop), div_le_one (LeeYang.part_ising_pos _)]
    refine sum_le_sum fun s _ => mul_le_of_le_one_left (Real.exp_pos _).le ?_
    have : ∀ z : ZMod 2, Current.sg z = 1 ∨ Current.sg z = -1 := by intro z; unfold Current.sg; split_ifs <;> simp
    rcases this (s ⟨x, h.1⟩) with a | a <;> rcases this (s ⟨y, h.2⟩) with b | b <;> (beta_reduce; rw [a, b]; norm_num)
  · exact zero_le_one

lemma gInf_ising_top {K : Z4 → Z4 → ℝ} (x y : Z4) : gInf (ising 1) K x y ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun V => by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (gV_ising_one V x y))

/-- Pairs at displacement `v` have the same two-point function. -/
lemma pair_v {K : Z4 → Z4 → ℝ} (h : ∀ a x y, K (a + x) (a + y) = K x y) (V : Finset Z4) (v x : Z4) : gV (ising 1) K V x (x + v) ≤ (gInf (ising 1) K v 0).toReal := by
  have e := gV_add (ising_law 1) h (-x) V x (x + v)
  rw [neg_add_cancel, neg_add_cancel_left, gV_symm] at e
  rw [← e, ← ENNReal.ofReal_le_iff_le_toReal (gInf_ising_top _ _)]
  exact le_iSup (fun V => ENNReal.ofReal (gV (ising 1) K V v 0)) _

/-- **The bound from above.** -/
theorem deep_up (v : Z4) {δ : ℝ} (δ0 : 0 < δ) : ∃ u : ℝ≥0, 0 < u ∧ ∀ᶠ B in atTop, (SS (W B) (Jc (ising 1) + u) v).toReal ≤ (SS (ising 1) (Jc (ising 1)) v).toReal + δ := by
  set J := Jc (ising 1) with hJ
  set S := (SS (ising 1) J v).toReal with hS
  obtain ⟨t, ht, t0⟩ := (((ising_dir v).eventually (gt_mem_nhds (show S < S + δ / 3 by linarith))).filter_mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self) |>.and self_mem_nhdsWithin).exists
  have t0 : 0 < t := t0
  lift t to ℝ≥0 using t0.le with u
  have u0 : 0 < u := by exact_mod_cast t0
  refine ⟨u, u0, ?_⟩
  set K := kq (J + u) u v with hK
  have eK : (fun x y => fl J x y + (u : ℝ) * (zA x y + Qv v x y)) = K := by
    ext x y; rw [hK]; unfold kq fl zA; push_cast; split_ifs <;> ring
  rw [eK] at ht
  set S' := (gInf (ising 1) K v 0).toReal with hS'
  set b := 81 * ((J + u : ℝ≥0) : ℝ) + 2 * u with hb
  have b0 : 0 ≤ b := by positivity
  set M := (5 + b) * (16 / 15) + 1 with hM
  have M0 : 0 ≤ M := by positivity
  set R := max 1 (nrm v) with hR
  have R1 : 1 ≤ R := le_max_left _ _
  -- the size of the boxes
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_nat_gt (M * b * (8 * R) / (u * (δ / 3)))
  set ℓ := max ℓ₀ (2 * R + 1) with hℓ
  have l1 : 2 * R < ℓ := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have l0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have l2 : M * b * (8 * R) ≤ u * (δ / 3) * ℓ := by
    have : (ℓ₀ : ℝ) ≤ ℓ := by exact_mod_cast le_max_left _ _
    have := (hℓ₀.le.trans this)
    rwa [div_le_iff₀ (by positivity), mul_comm (ℓ : ℝ)] at this
  have c1 : (ℓ : ℝ) ^ 4 - ((ℓ : ℝ) - 2 * R) ^ 4 ≤ 8 * R * (ℓ : ℝ) ^ 3 := by
    have a1 : (2 * R : ℝ) < ℓ := by exact_mod_cast l1
    have a2 : (0 : ℝ) ≤ R := by positivity
    set d : ℝ := ℓ - 2 * R with hd
    have d0 : 0 ≤ d := by linarith
    have dl : d ≤ ℓ := by linarith
    have e : (ℓ : ℝ) ^ 4 - d ^ 4 = 2 * R * ((ℓ : ℝ) ^ 3 + ℓ ^ 2 * d + ℓ * d ^ 2 + d ^ 3) := by rw [show (2 * R : ℝ) = ℓ - d by rw [hd]; ring]; ring
    rw [e]
    have b1 : (ℓ : ℝ) ^ 2 * d ≤ ℓ ^ 3 := (mul_le_mul_of_nonneg_left dl (by positivity)).trans_eq (by ring)
    have b2 : (ℓ : ℝ) * d ^ 2 ≤ ℓ ^ 3 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d0 dl 2) l0.le).trans_eq (by ring)
    have b3 : d ^ 3 ≤ (ℓ : ℝ) ^ 3 := pow_le_pow_left₀ d0 dl 3
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add b1 b2) b3) a2]
  -- the limit of the box
  have E : Tendsto (fun B => ∑ x ∈ Lm ℓ, ∑ y ∈ Lm ℓ, Qv v x y * gV (W B) K (Lm ℓ) x y) atTop (𝓝 (∑ x ∈ Lm ℓ, ∑ y ∈ Lm ℓ, Qv v x y * gV (ising 1) K (Lm ℓ) x y)) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => (gV_deep K _ x y).const_mul _
  have Eb : ∑ x ∈ Lm ℓ, ∑ y ∈ Lm ℓ, Qv v x y * gV (ising 1) K (Lm ℓ) x y ≤ (ℓ : ℝ) ^ 4 * (2 * S') := by
    refine (sum_le_card_nsmul _ _ (2 * S') fun x _ => ?_).trans_eq (by rw [Lm_card, nsmul_eq_mul]; push_cast; ring)
    rw [Qv_sum v x _ _ fun y hy => (gV_out hy).2]
    have a1 := pair_v (K := K) kq_add (Lm ℓ) v x
    have a2 := pair_v (K := K) kq_add (Lm ℓ) v (x - v)
    rw [sub_add_cancel, gV_symm] at a2
    linarith
  have l4 : 0 < (ℓ : ℝ) ^ 4 := by positivity
  filter_upwards [E.eventually (gt_mem_nhds (show _ < (ℓ : ℝ) ^ 4 * (2 * S' + δ / 3) by nlinarith)), eventually_ge_atTop 1] with B hB B1
  have B0 : 0 < B := by linarith
  have L := nphi_law (mu := -4 * B) B0
  have mb : ∀ V x y, gV (W B) K V x y ≤ M := fun V x y => by
    unfold gV
    split_ifs with h
    · refine (off_row (mu := -4 * B) B0 (K := fun a b : V => K a b) (fun a b => kq_nonneg u.2 _ _) (fun a b => kq_symm _ _) b0 (fun a => ?_) _ _).trans ?_
      · rw [sum_coe_sort V fun y => K a y]; exact kq_row u.2 _ _
      · rw [hM, abs_of_neg (by linarith)]
        refine add_le_add ?_ le_rfl
        have : (1 + -(-4 * B) + b) ≤ (5 + b) * B := by nlinarith
        calc _ ≤ (5 + b) * B * (16 / (15 * B)) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := by field_simp
    · exact M0
  have fin : ∀ r, gV (W B) (fl (J + u)) (zb r) 0 v ≤ S + δ := fun r => by
    have h := tile_bound (ρ := W B) L (J := J + u) (u := u) (v := v) u.2 M0 mb R1 (le_max_right _ _) l1 r
    have h2 : M * (81 * ((J + u : ℝ≥0) : ℝ) + 2 * u) * ((ℓ : ℝ) ^ 4 - ((ℓ : ℝ) - 2 * R) ^ 4) ≤ u * (δ / 3) * (ℓ : ℝ) ^ 4 := by
      calc _ ≤ M * b * (8 * R * (ℓ : ℝ) ^ 3) := mul_le_mul_of_nonneg_left c1 (by positivity)
        _ = M * b * (8 * R) * (ℓ : ℝ) ^ 3 := by ring
        _ ≤ u * (δ / 3) * ℓ * (ℓ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right l2 (by positivity)
        _ = _ := by ring
    have h3 := mul_le_mul_of_nonneg_left hB.le t0.le
    have h4 : (u : ℝ) * (ℓ : ℝ) ^ 4 * (2 * gV (W B) (fl (J + u)) (zb r) 0 v) ≤ u * (ℓ : ℝ) ^ 4 * (2 * (S + δ)) := by
      have : (u : ℝ) * (ℓ : ℝ) ^ 4 * (2 * S' + δ / 3 + δ / 3) ≤ u * (ℓ : ℝ) ^ 4 * (2 * (S + δ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have := le_of_mul_le_mul_left h4 (by positivity)
    linarith
  refine ENNReal.toReal_le_of_le_ofReal (by have : 0 ≤ S := ENNReal.toReal_nonneg; linarith) (iSup_le fun V => ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ (fin (V.sup nrm))
  rw [gV_symm]
  exact Spin.gV_mono L fl_nonneg (fun x hx => mem_zb.2 (le_sup hx)) _ _

/-! ### The critical coupling -/

/-- The box at most critical, with one constant for all laws. -/
theorem SM_up : ∃ C : ℝ, 0 < C ∧ ∀ {ρ : Measure ℝ}, Law ρ → LiebLaw ρ → (∀ J x, SS ρ J x ≠ ∞) → BddAbove (Sub ρ) → ∀ J : ℝ≥0, J ≤ Jc ρ → ∀ r : ℕ, 1 ≤ r → J * SM ρ J (zb r) ≤ C * (r : ℝ) ^ 6 := by
  obtain ⟨C₁, _, _, _, _, _, _, hC, -, -, -, F⟩ := facts_unif
  have c1 := FlatTriviality.one_cSl
  refine ⟨81 * (cSl * (81 * C₁) * 4), by positivity, fun {ρ} hρ hL fin bd J hJ r hr => ?_⟩
  have low := FlatTriviality.low_from hρ hL fin bd (F hρ hL fin bd).C1' hJ
  have J0 : (0 : ℝ) ≤ J := J.2
  have chi := low.chi (2 * r) (by omega)
  have row : ∀ x ∈ zb r, ∑ y ∈ zb r, gV ρ (fl J) (zb r) x y ≤ chiB (GJ ρ J) (2 * r) := fun x hx => by
    calc _ ≤ ∑ y ∈ zb r, GJ ρ J (x - y) := sum_le_sum fun y _ => gV_le_lim hρ (fin _) _ x y
      _ = ∑ z ∈ (zb r).image fun y => x - y, GJ ρ J z := (sum_image fun a _ b _ h => by simpa using h).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun z hz => by
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
          have a := Current.nrm_sub_le x y
          have b := mem_zb.1 hx
          have c := mem_zb.1 hy
          exact mem_zb.2 (by omega)) fun _ _ _ => ENNReal.toReal_nonneg
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h := mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ row) J0
  rw [zb_card, nsmul_eq_mul] at h
  refine h.trans ?_
  push_cast at chi ⊢
  have p : (2 * (r : ℝ) + 1) ^ 4 ≤ 81 * (r : ℝ) ^ 4 := by
    calc _ ≤ (3 * (r : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = _ := by ring
  calc _ = (2 * (r : ℝ) + 1) ^ 4 * (J * chiB (GJ ρ J) (2 * r)) := by ring
    _ ≤ 81 * (r : ℝ) ^ 4 * (cSl * (81 * C₁) * (2 * r) ^ 2) := mul_le_mul p chi (mul_nonneg J0 (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)) (by positivity)
    _ = _ := by ring

/-- **The critical coupling tends to that of the Ising model.** -/
theorem Jc_deep : Tendsto (fun B => Jc (W B)) atTop (𝓝 (Jc (ising 1))) := by
  refine tendsto_order.2 ⟨fun J hJ => ?_, fun J hJ => ?_⟩
  · obtain ⟨r, hr⟩ := Y_zero (ising_law 1) (lt_Jc (ising_law 1) lieb_ising fin_ising bdd_ising hJ) (ε := 1 / 2) (by norm_num)
    have t : Tendsto (fun B => Yf (W B) J r) atTop (𝓝 (Yf (ising 1) J r)) := (tendsto_finsetSum _ fun q _ => gV_deep _ _ _ _).const_mul _
    filter_upwards [t.eventually (gt_mem_nhds (show _ < (1 : ℝ) by linarith)), eventually_gt_atTop 0] with B hB B0
    by_contra k
    have k := not_lt.1 k
    have L := nphi_law (mu := -4 * B) B0
    refine absurd (one_le_Y L (lieb_phi B0 _) (fin_phi B0 _) (bdd_phi B0 _) r) (not_le.2 (lt_of_le_of_lt ?_ hB))
    unfold Yf
    exact mul_le_mul (NNReal.coe_le_coe.2 k) (sum_le_sum fun q _ => gV_monoJ L k _ _ _) (sum_nonneg fun q _ => Spin.gV_nonneg L fl_nonneg _ _ _) J.2
  · obtain ⟨C, C0, up⟩ := SM_up
    have J0 : (0 : ℝ) < J := by exact_mod_cast zero_le.trans_lt hJ
    obtain ⟨r, h, r1⟩ := ((free_super (ising_law 1) lieb_ising dcp_ising refl_ising wick_ising fin_ising bdd_ising hJ ((C + 1) / J)).and (eventually_ge_atTop 1)).exists
    have r0 : (0 : ℝ) < (r : ℝ) ^ 6 := by have : (0 : ℝ) < r := by exact_mod_cast r1
                                          positivity
    have t : Tendsto (fun B => J * SM (W B) J (zb r)) atTop (𝓝 (J * SM (ising 1) J (zb r))) := (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => gV_deep _ _ _ _).const_mul _
    have lt : C * (r : ℝ) ^ 6 < J * SM (ising 1) J (zb r) := by
      have := mul_le_mul_of_nonneg_left h J0.le
      have e : (J : ℝ) * ((C + 1) / J * (r : ℝ) ^ 6) = (C + 1) * (r : ℝ) ^ 6 := by field_simp
      linarith
    filter_upwards [t.eventually (lt_mem_nhds lt), eventually_gt_atTop 0] with B hB B0
    by_contra k
    exact absurd (up (nphi_law B0) (lieb_phi B0 _) (fin_phi B0 _) (bdd_phi B0 _) J (not_lt.1 k) r r1) (not_le.2 hB)

/-- The bound from below. -/
lemma deep_low (v : Z4) {δ : ℝ} (δ0 : 0 < δ) : ∀ᶠ B in atTop, (SS (ising 1) (Jc (ising 1)) v).toReal - δ ≤ (SS (W B) (Jc (W B)) v).toReal := by
  have l : Tendsto (fun J => (SS (ising 1) J v).toReal) (𝓝[<] (Jc (ising 1))) (𝓝 (SS (ising 1) (Jc (ising 1)) v).toReal) := SS_left (ising_law 1) lieb_ising fin_ising bdd_ising v
  have : (𝓝[<] (Jc (ising 1))).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, Jc_pos (ising_law 1) lieb_ising fin_ising bdd_ising⟩
  obtain ⟨J, h1, h2⟩ := ((l.eventually (lt_mem_nhds (sub_lt_self _ δ0))).and self_mem_nhdsWithin).exists
  have h2 : J < Jc (ising 1) := h2
  by_cases s0 : (SS (ising 1) (Jc (ising 1)) v).toReal - δ < 0
  · exact Eventually.of_forall fun B => s0.le.trans ENNReal.toReal_nonneg
  have h1' : ENNReal.ofReal ((SS (ising 1) (Jc (ising 1)) v).toReal - δ) < SS (ising 1) J v := (ENNReal.ofReal_lt_iff_lt_toReal (not_lt.1 s0) (fin_ising _ _)).2 h1
  obtain ⟨V, hV⟩ := lt_iSup_iff.1 h1'
  have hV := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (not_lt.1 s0)).1 hV
  filter_upwards [(gV_deep (fl J) V v 0).eventually (lt_mem_nhds hV), Jc_deep.eventually (lt_mem_nhds h2), eventually_gt_atTop 0] with B a1 a2 B0
  have L := nphi_law (mu := -4 * B) B0
  refine (a1.le.trans (gV_monoJ L a2.le V v 0)).trans ?_
  rw [← ENNReal.ofReal_le_iff_le_toReal (fin_phi B0 _ _ _)]
  exact le_iSup (fun V => ENNReal.ofReal (gV (W B) (fl (Jc (W B))) V v 0)) V

/-- **Close to the Ising model, up to and slightly above the critical coupling.** -/
theorem near_ising (v : Z4) {δ : ℝ} (δ0 : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ B in atTop, ∀ J : ℝ≥0, Jc (W B) ≤ J → (J : ℝ) ≤ (1 + ε) * Jc (W B) → |(SS (W B) J v).toReal - (SS (ising 1) (Jc (ising 1)) v).toReal| ≤ δ := by
  obtain ⟨u, u0, hu⟩ := deep_up v δ0
  have J0 : (0 : ℝ) < Jc (ising 1) := by exact_mod_cast Jc_pos (ising_law 1) lieb_ising fin_ising bdd_ising
  have u0' : (0 : ℝ) < u := by exact_mod_cast u0
  set ε := (u : ℝ) / (2 * (Jc (ising 1) + u)) with hε
  have ε0 : 0 < ε := by positivity
  have t : Tendsto (fun B => (1 + ε) * (Jc (W B) : ℝ)) atTop (𝓝 ((1 + ε) * Jc (ising 1))) := ((NNReal.continuous_coe.tendsto _).comp Jc_deep).const_mul _
  have lt : (1 + ε) * (Jc (ising 1) : ℝ) < Jc (ising 1) + u := by
    have : ε * Jc (ising 1) < u := by
      rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  refine ⟨ε, ε0, ?_⟩
  filter_upwards [hu, deep_low v δ0, t.eventually (gt_mem_nhds lt), eventually_gt_atTop 0] with B a1 a2 a3 B0 J h1 h2
  have L := nphi_law (mu := -4 * B) B0
  have m1 : (SS (W B) (Jc (W B)) v).toReal ≤ (SS (W B) J v).toReal := ENNReal.toReal_mono (fin_phi B0 _ _ _) (SS_le L h1 v)
  have m2 : (SS (W B) J v).toReal ≤ (SS (W B) (Jc (ising 1) + u) v).toReal :=
    ENNReal.toReal_mono (fin_phi B0 _ _ _) (SS_le L (by rw [← NNReal.coe_le_coe]; push_cast; exact h2.trans a3.le) v)
  rw [abs_le]; constructor <;> linarith

end DSTriviality.Flat
