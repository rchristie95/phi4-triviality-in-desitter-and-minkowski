module

public import DSTriviality.CubeExit
public import DSTriviality.Strict
public import DSTriviality.NearThm
public import DSTriviality.HalfStep

/-!
# The mass of the exit kernel is at most one plus an error

`mass_le`: at the critical coupling, for a finite set `S` that contains the origin, the mass of the exit kernel of `S` is at most `1 + (l/J²) ∑_v g_S(0,v) d(v) (4 m(v) + 8)`.  The reversed Simon-Lieb inequality is summed over the end
point below the critical coupling, divided by the susceptibility, and then the coupling goes to the critical one.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Exit

open Current Flat
open Spin (Law gV gInf)
open GS (nphi nphi_law)

variable {l mu : ℝ} {J : ℝ≥0}

/-- `J` times the flat two-point function. -/
noncomputable def g0 (l mu : ℝ) (J : ℝ≥0) (v : Z4) : ℝ := J * GJ (nphi l mu) J v

/-- The mass of the exit kernel on `W`. -/
noncomputable def mB (l mu : ℝ) (J : ℝ≥0) (S W : Finset Z4) (x : Z4) : ℝ := ∑ z ∈ W, ex l mu J S x z

/-- `d(v) = ∑ E_S(v,z) g₀(z - v)`. -/
noncomputable def dB (l mu : ℝ) (J : ℝ≥0) (S W : Finset Z4) (v : Z4) : ℝ := ∑ z ∈ W, ex l mu J S v z * g0 l mu J (z - v)

lemma zb_exh : Tendsto zb atTop atTop :=
  tendsto_atTop_finset_of_monotone (fun a b h v hv => mem_zb.2 ((mem_zb.1 hv).trans h)) fun v => ⟨nrm v, mem_zb.2 le_rfl⟩

section
variable (hl : 0 < l)
include hl

lemma g0_nn (v : Z4) : 0 ≤ g0 l mu J v := mul_nonneg J.2 ENNReal.toReal_nonneg

lemma gg_le (V : Finset Z4) (x y : Z4) : gg l mu J V x y ≤ g0 l mu J (x - y) :=
  mul_le_mul_of_nonneg_left (gV_le_lim (nphi_law hl) (fin_phi hl mu J) V x y) J.2

lemma gg_lim (x y : Z4) : Tendsto (fun m => gg l mu J (zb m) x y) atTop (𝓝 (g0 l mu J (x - y))) :=
  (gV_lim (nphi_law hl) (fin_phi hl mu J) (V := zb) (fun _ => Subset.rfl) x y).const_mul _

lemma g0_neg (v : Z4) : g0 l mu J (-v) = g0 l mu J v := by
  have h1 := gg_lim (mu := mu) (J := J) hl 0 v
  have h2 := gg_lim (mu := mu) (J := J) hl v 0
  simp only [gg_symm _ v 0, sub_zero, zero_sub] at h1 h2
  exact tendsto_nhds_unique h1 h2

lemma g0_mono {J' : ℝ≥0} (h : J ≤ J') (v : Z4) : g0 l mu J v ≤ g0 l mu J' v :=
  mul_le_mul (by exact_mod_cast h) (ENNReal.toReal_mono (fin_phi hl mu _ _) (SS_le (nphi_law hl) h v)) ENNReal.toReal_nonneg J'.2

lemma gg_monoJ {J' : ℝ≥0} (h : J ≤ J') (V : Finset Z4) (x y : Z4) : gg l mu J V x y ≤ gg l mu J' V x y :=
  mul_le_mul (by exact_mod_cast h) (DSTriviality.Flat.gV_monoJ (nphi_law hl) h V x y) (Spin.gV_nonneg (nphi_law hl) fl_nonneg _ _ _) J'.2

lemma ex_monoJ {J' : ℝ≥0} (h : J ≤ J') (S : Finset Z4) (x z : Z4) : ex l mu J S x z ≤ ex l mu J' S x z := by
  unfold ex; split_ifs
  · exact le_rfl
  · exact sum_le_sum fun u _ => by split_ifs; exacts [gg_monoJ hl h _ _ _, le_rfl]

lemma mB_nn (S W : Finset Z4) (x : Z4) : 0 ≤ mB l mu J S W x := sum_nonneg fun _ _ => ex_nn hl _ _ _
lemma dB_nn (S W : Finset Z4) (x : Z4) : 0 ≤ dB l mu J S W x := sum_nonneg fun _ _ => mul_nonneg (ex_nn hl _ _ _) (g0_nn hl _)

lemma mB_monoJ {J' : ℝ≥0} (h : J ≤ J') (S W : Finset Z4) (x : Z4) : mB l mu J S W x ≤ mB l mu J' S W x := sum_le_sum fun _ _ => ex_monoJ hl h _ _ _
lemma dB_monoJ {J' : ℝ≥0} (h : J ≤ J') (S W : Finset Z4) (x : Z4) : dB l mu J S W x ≤ dB l mu J' S W x :=
  sum_le_sum fun _ _ => mul_le_mul (ex_monoJ hl h _ _ _) (g0_mono hl h _) (g0_nn hl _) (ex_nn hl _ _ _)

/-- The total. -/
lemma g0_sum (hs : ∑' x, SS (nphi l mu) J x ≠ ∞) : HasSum (g0 l mu J) (J * Xi (nphi l mu) J) := by
  have h : Summable fun x => (SS (nphi l mu) J x).toReal := ENNReal.summable_toReal hs
  have := h.hasSum.mul_left (J : ℝ)
  rwa [← ENNReal.tsum_toReal_eq (fin_phi hl mu J)] at this

lemma g0_shift (hs : ∑' x, SS (nphi l mu) J x ≠ ∞) (z : Z4) : HasSum (fun y => g0 l mu J (z - y)) (J * Xi (nphi l mu) J) :=
  (Equiv.subLeft z).hasSum_iff.2 (g0_sum hl hs)

/-- The reversed inequality, summed over the end point, below the critical coupling. -/
theorem mass_sub (J0 : 0 < J) (hs : ∑' x, SS (nphi l mu) J x ≠ ∞) {S W : Finset Z4} (S0 : (0 : Z4) ∈ S) (SW : S ⊆ W) (nW : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W) :
    mB l mu J S W 0 * (J * Xi (nphi l mu) J) ≤ J * Xi (nphi l mu) J + l / (J : ℝ) ^ 2 * ∑ v ∈ S, gg l mu J S 0 v * dB l mu J S W v
      * (4 * (#S * g0 l mu J 0 + mB l mu J S W v * (J * Xi (nphi l mu) J)) + 8 * (J * Xi (nphi l mu) J)) := by
  classical
  set T := (J : ℝ) * Xi (nphi l mu) J with hT
  have T0 : 0 ≤ T := mul_nonneg J.2 ENNReal.toReal_nonneg
  have eps0 : 0 ≤ l / (J : ℝ) ^ 2 := by positivity
  have exW : ∀ x z, z ∉ W → ex l mu J S x z = 0 := fun x z hz => by
    by_contra h; obtain ⟨-, u, hu, n⟩ := ex_near h; exact hz (nW u hu z n)
  have exS : ∀ x z, z ∈ S → ex l mu J S x z = 0 := fun x z hz => by unfold ex; rw [ite_eq_left hz]
  have rowT : ∀ (V F : Finset Z4) z, ∑ y ∈ F, gg l mu J V z y ≤ T := fun V F z =>
    (sum_le_sum fun y _ => gg_le hl V z y).trans (sum_le_hasSum F (fun y _ => g0_nn hl _) (g0_shift hl hs z))
  have exch : ∀ {V : Finset Z4}, W ⊆ V → ∀ x (F : Z4 → ℝ), ∑ z ∈ V \ S, ex l mu J S x z * F z = ∑ z ∈ W, ex l mu J S x z * F z := fun {V} WV x F => by
    have a : ∑ z ∈ V, ex l mu J S x z * F z = ∑ z ∈ V \ S, ex l mu J S x z * F z := by
      rw [← sum_sdiff (SW.trans WV), sum_eq_zero (s := S) fun z hz => by rw [exS _ _ hz, zero_mul], add_zero]
    rw [← a]
    exact (sum_subset WV fun z _ hz => by rw [exW _ _ hz, zero_mul]).symm
  set RHS := T + l / (J : ℝ) ^ 2 * ∑ v ∈ S, gg l mu J S 0 v * dB l mu J S W v * (4 * (#S * g0 l mu J 0 + mB l mu J S W v * T) + 8 * T) with hR
  have fin : ∀ V : Finset Z4, W ⊆ V → ∑ z ∈ W, ex l mu J S 0 z * ∑ y ∈ V, gg l mu J V z y ≤ RHS := fun V WV => by
    have SV := SW.trans WV
    have h := sum_le_sum fun y (hy : y ∈ V) => sl_low (mu := mu) hl J0 SV S0 hy
    have c1 : ∀ x, ∑ y ∈ V, xx l mu J V S x y = ∑ z ∈ W, ex l mu J S x z * ∑ y ∈ V, gg l mu J V z y := fun x => by
      unfold xx; rw [sum_comm]
      simp only [← mul_sum]
      exact exch WV x _
    have c2 : ∀ v, ∑ y ∈ V, gg l mu J S v y ≤ #S * g0 l mu J 0 := fun v => by
      rw [← sum_sdiff SV, sum_eq_zero (s := V \ S) fun y hy => gg_out (Or.inr (mem_sdiff.1 hy).2), zero_add, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun y _ => mul_le_mul_of_nonneg_left (gV_le_S0 (nphi_law hl) (fin_phi hl mu J) S v y) J.2
    have c3 : ∀ v, ∑ y ∈ V, xx l mu J V S v y ≤ mB l mu J S W v * T := fun v => by
      rw [c1]; unfold mB; rw [sum_mul]
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (rowT V V z) (ex_nn hl _ _ _)
    have c4 : ∀ v, xx l mu J V S v v ≤ dB l mu J S W v := fun v => by
      unfold xx; rw [exch WV]
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (gg_le hl V z v) (ex_nn hl _ _ _)
    rw [sum_sub_distrib, sum_add_distrib, c1, ← mul_sum, sum_comm] at h
    have e : ∑ v ∈ S, ∑ y ∈ V, gg l mu J S 0 v * xx l mu J V S v v * (4 * (gg l mu J S v y + xx l mu J V S v y) + 8 * gg l mu J V v y)
        ≤ ∑ v ∈ S, gg l mu J S 0 v * dB l mu J S W v * (4 * (#S * g0 l mu J 0 + mB l mu J S W v * T) + 8 * T) := sum_le_sum fun v _ => by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
      have := c2 v; have := c3 v; have := rowT V V v
      have n1 : 0 ≤ ∑ y ∈ V, gg l mu J S v y := sum_nonneg fun y _ => gg_nn hl _ _ _
      have n2 : 0 ≤ ∑ y ∈ V, xx l mu J V S v y := sum_nonneg fun y _ => xx_nn hl _ _ _ _
      have n3 : 0 ≤ ∑ y ∈ V, gg l mu J V v y := sum_nonneg fun y _ => gg_nn hl _ _ _
      exact mul_le_mul (mul_le_mul_of_nonneg_left (c4 v) (gg_nn hl _ _ _)) (by linarith) (by positivity) (mul_nonneg (gg_nn hl _ _ _) (dB_nn hl _ _ _))
    have p : 0 ≤ ∑ y ∈ V, gg l mu J S 0 y := sum_nonneg fun y _ => gg_nn hl _ _ _
    have := mul_le_mul_of_nonneg_left e eps0
    have := rowT V V 0
    linarith
  -- the volume grows
  have grow : ∀ k, ∑ z ∈ W, ex l mu J S 0 z * ∑ y ∈ zb k, g0 l mu J (z - y) ≤ RHS := fun k => by
    have lim : Tendsto (fun m => ∑ z ∈ W, ex l mu J S 0 z * ∑ y ∈ zb k, gg l mu J (zb m) z y) atTop (𝓝 (∑ z ∈ W, ex l mu J S 0 z * ∑ y ∈ zb k, g0 l mu J (z - y))) :=
      tendsto_finsetSum _ fun z _ => (tendsto_finsetSum _ fun y _ => gg_lim hl z y).const_mul _
    refine le_of_tendsto lim ?_
    filter_upwards [zb_exh.eventually (eventually_ge_atTop W), eventually_ge_atTop k] with m h1 h2
    refine le_trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (ex_nn hl _ _ _)) (fin (zb m) h1)
    exact sum_le_sum_of_subset_of_nonneg (fun v hv => mem_zb.2 ((mem_zb.1 hv).trans h2)) fun y _ _ => gg_nn hl _ _ _
  have lim : Tendsto (fun k => ∑ z ∈ W, ex l mu J S 0 z * ∑ y ∈ zb k, g0 l mu J (z - y)) atTop (𝓝 (∑ z ∈ W, ex l mu J S 0 z * T)) :=
    tendsto_finsetSum _ fun z _ => ((g0_shift hl hs z).comp zb_exh).const_mul _
  unfold mB
  rw [sum_mul]
  exact le_of_tendsto' lim grow

lemma ex_cont (S : Finset Z4) (x z : Z4) : Continuous fun J : ℝ≥0 => ex l mu J S x z := by
  unfold ex; split_ifs
  · exact continuous_const
  · refine continuous_finsetSum _ fun u _ => ?_
    split_ifs
    · exact NNReal.continuous_coe.mul (gV_cont (nphi_law hl) _ _ _)
    · exact continuous_const

/-- The susceptibility tends to infinity at the critical coupling. -/
lemma Xi_top : Tendsto (fun J : ℝ≥0 => (J : ℝ) * Xi (nphi l mu) J) (𝓝[<] (Jc (nphi l mu))) atTop := by
  have L := nphi_law (mu := mu) hl
  have inf := Jc_inf L (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have Jp := Jc_pos L (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have Jr : (0 : ℝ) < Jc (nphi l mu) := by exact_mod_cast Jp
  refine tendsto_atTop.2 fun M => ?_
  -- a finite sum in a finite volume that is large
  set M' := |M| / Jc (nphi l mu) + 1 with hM'
  have M0 : 0 < M' := by positivity
  obtain ⟨F, hF⟩ : ∃ F : Finset Z4, ENNReal.ofReal M' < ∑ x ∈ F, SS (nphi l mu) (Jc (nphi l mu)) x := by
    rw [_root_.tsum_eq_iSup_sum] at inf
    exact lt_iSup_iff.1 (by rw [inf]; exact ENNReal.ofReal_lt_top)
  have hF' : M' < ∑ x ∈ F, GJ (nphi l mu) (Jc (nphi l mu)) (x - 0) := by
    have : ∑ x ∈ F, SS (nphi l mu) (Jc (nphi l mu)) x = ENNReal.ofReal (∑ x ∈ F, GJ (nphi l mu) (Jc (nphi l mu)) (x - 0)) := by
      refine Eq.trans ?_ (ENNReal.ofReal_sum_of_nonneg fun x _ => ENNReal.toReal_nonneg).symm
      exact sum_congr rfl fun x _ => by rw [sub_zero]; exact (ENNReal.ofReal_toReal (fin_phi hl mu _ x)).symm
    rw [this] at hF
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg M0.le).1 hF
  have lim : Tendsto (fun m => ∑ x ∈ F, gV (nphi l mu) (fl (Jc (nphi l mu))) (zb m) x 0) atTop (𝓝 (∑ x ∈ F, GJ (nphi l mu) (Jc (nphi l mu)) (x - 0))) :=
    tendsto_finsetSum _ fun x _ => gV_lim L (fin_phi hl mu _) (V := zb) (fun _ => Subset.rfl) x 0
  obtain ⟨m, hm⟩ := (lim.eventually_const_lt hF').exists
  have c : Continuous fun J : ℝ≥0 => (J : ℝ) * ∑ x ∈ F, gV (nphi l mu) (fl J) (zb m) x 0 := NNReal.continuous_coe.mul (continuous_finsetSum _ fun x _ => gV_cont L _ _ _)
  have big : M < Jc (nphi l mu) * ∑ x ∈ F, gV (nphi l mu) (fl (Jc (nphi l mu))) (zb m) x 0 := by
    have : (Jc (nphi l mu) : ℝ) * M' = |M| + Jc (nphi l mu) := by rw [hM']; field_simp
    have := mul_lt_mul_of_pos_left hm Jr
    linarith [le_abs_self M]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (c.continuousAt.eventually_const_lt big)] with J h1 h2
  refine h2.le.trans (mul_le_mul_of_nonneg_left ?_ J.2)
  have hs := lt_Jc L (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu) h1
  exact (sum_le_sum fun x _ => by have := gV_le_lim L (fin_phi hl mu J) (zb m) x 0; rwa [sub_zero] at this).trans (Xi_sum hs F)

lemma term_le {a a' b b' c c' n n' T : ℝ} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') (h4 : n ≤ n') (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (n0 : 0 ≤ n) (T0 : 0 ≤ T) :
    a * b * (4 * (n + c * T) + 8 * T) ≤ a' * b' * (4 * c' + 8) * T + a' * b' * (4 * n') := by
  have a1 := a0.trans h1
  have b1 := b0.trans h2
  calc _ ≤ a' * b' * (4 * (n' + c' * T) + 8 * T) := by gcongr
    _ = _ := by ring

lemma mass_term {J' : ℝ≥0} (h : J ≤ J') {S W : Finset Z4} {T : ℝ} (T0 : 0 ≤ T) :
    ∑ v ∈ S, gg l mu J S 0 v * dB l mu J S W v * (4 * (#S * g0 l mu J 0 + mB l mu J S W v * T) + 8 * T)
      ≤ (∑ v ∈ S, gg l mu J' S 0 v * dB l mu J' S W v * (4 * mB l mu J' S W v + 8)) * T + ∑ v ∈ S, gg l mu J' S 0 v * dB l mu J' S W v * (4 * (#S * g0 l mu J' 0)) := by
  rw [sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun v _ => term_le hl (gg_monoJ hl h S 0 v) (dB_monoJ hl h S W v) (mB_monoJ hl h S W v) (mul_le_mul_of_nonneg_left (g0_mono hl h 0) (Nat.cast_nonneg _))
    (gg_nn hl S 0 v) (dB_nn hl S W v) (mB_nn hl S W v) (mul_nonneg (Nat.cast_nonneg _) (g0_nn hl _)) T0

/-- **The mass of the exit kernel at the critical coupling.** -/
theorem mass_le {S W : Finset Z4} (S0 : (0 : Z4) ∈ S) (SW : S ⊆ W) (nW : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W) (hJ : J = Jc (nphi l mu)) :
    mB l mu J S W 0 ≤ 1 + l / (J : ℝ) ^ 2 * ∑ v ∈ S, gg l mu J S 0 v * dB l mu J S W v * (4 * mB l mu J S W v + 8) := by
  subst hJ
  have L := nphi_law (mu := mu) hl
  set Jm := Jc (nphi l mu) with hJm
  have Jp : 0 < Jm := Jc_pos L (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have Jr : (0 : ℝ) < Jm := by exact_mod_cast Jp
  have : (𝓝[<] Jm).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, Jp⟩
  set N := #S * g0 l mu Jm 0
  have N0 : 0 ≤ N := mul_nonneg (Nat.cast_nonneg _) (g0_nn hl _)
  set A := ∑ v ∈ S, gg l mu Jm S 0 v * dB l mu Jm S W v * (4 * mB l mu Jm S W v + 8)
  set B := ∑ v ∈ S, gg l mu Jm S 0 v * dB l mu Jm S W v * (4 * N)
  have id : Tendsto (fun J : ℝ≥0 => (J : ℝ)) (𝓝[<] Jm) (𝓝 Jm) := (NNReal.continuous_coe.tendsto Jm).mono_left nhdsWithin_le_nhds
  have eps : Tendsto (fun J : ℝ≥0 => l / (J : ℝ) ^ 2) (𝓝[<] Jm) (𝓝 (l / (Jm : ℝ) ^ 2)) := tendsto_const_nhds.div (id.pow 2) (by positivity)
  have right : Tendsto (fun J : ℝ≥0 => 1 + l / (J : ℝ) ^ 2 * (A + B * ((J : ℝ) * Xi (nphi l mu) J)⁻¹)) (𝓝[<] Jm) (𝓝 (1 + l / (Jm : ℝ) ^ 2 * A)) := by
    have := (eps.mul ((((Xi_top (mu := mu) hl).inv_tendsto_atTop).const_mul B).const_add A)).const_add 1
    simpa using this
  have left : Tendsto (fun J : ℝ≥0 => mB l mu J S W 0) (𝓝[<] Jm) (𝓝 (mB l mu Jm S W 0)) := by
    have c : Continuous fun J : ℝ≥0 => mB l mu J S W 0 := continuous_finsetSum _ fun z _ => ex_cont hl S 0 z
    exact (c.tendsto Jm).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto left right ?_
  have pos : ∀ᶠ J : ℝ≥0 in 𝓝[<] Jm, 0 < J := nhdsWithin_le_nhds (lt_mem_nhds Jp)
  filter_upwards [self_mem_nhdsWithin, pos, (Xi_top (mu := mu) hl).eventually_gt_atTop 0] with J h1 J0 T0
  have hs := lt_Jc L (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu) h1
  have le : J ≤ Jm := le_of_lt h1
  have h := mass_sub hl J0 hs S0 SW nW
  set T := (J : ℝ) * Xi (nphi l mu) J
  have e0 : 0 ≤ l / (J : ℝ) ^ 2 := by positivity
  have k : ∑ v ∈ S, gg l mu J S 0 v * dB l mu J S W v * (4 * (#S * g0 l mu J 0 + mB l mu J S W v * T) + 8 * T) ≤ A * T + B := mass_term hl le T0.le
  have h' := h.trans (add_le_add_right (mul_le_mul_of_nonneg_left k e0) T)
  rw [← mul_le_mul_iff_of_pos_right T0]
  refine h'.trans (le_of_eq ?_)
  field_simp

end

end DSTriviality.Exit
