module

public import DSTriviality.MomLat
public import DSTriviality.LayerSum
public import DSTriviality.MassCont
public import DSTriviality.RatioTwo
public import DSTriviality.SphSum

/-!
# A coupling below the critical one with a given susceptibility

* `Xi_step`: `χ(J') ≤ χ(J) (1 + 8 (J' - J) χ(J'))`, hence `χ` is continuous below the critical coupling.
* `Xi_half`: at half the critical coupling `J χ ≤ 4 C`, at weak coupling.
* `choose_J`: every value `A ≥ 4 C + 1` of `J χ(J)` is taken between `J_c/2` and `J_c`.
* `bub_J`: there, the sum of the squares of the two-point function is at most a constant times `(1 + log A)/J_c²`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Mom

open Src _root_.FlatTriviality
open Flat hiding ph
open GS hiding bl
open Exit hiding gg
open Current (Z4 zb mem_zb nrm nrm_zero nrm_pos edges edges_card mx)
open Spin (Law gV)

variable {l mu : ℝ} (hl : 0 < l)
include hl

/-- The derivative of `1/χ` is at least `-8`. -/
theorem Xi_step {J J' : ℝ≥0} (h : J ≤ J') (hs : ∑' x, SS (nphi l mu) J' x ≠ ∞) :
    Xi (nphi l mu) J' ≤ Xi (nphi l mu) J * (1 + 8 * (J' - J) * Xi (nphi l mu) J') := by
  have hρ := nphi_law (mu := mu) hl
  have hA : AddLaw (nphi l mu) := add_law_phi hl mu
  have hL : LiebLaw (nphi l mu) := lieb_phi hl mu
  have hs0 : ∑' x, SS (nphi l mu) J x ≠ ∞ := Flat.sub_down hρ h hs
  have L : ∀ {J : ℝ≥0}, ∑' x, SS (nphi l mu) J x ≠ ∞ → Tendsto (fun N => ∑ y, gT (nphi l mu) J (N + 1) 0 y) atTop (𝓝 (Xi (nphi l mu) J)) := fun {J} hs => by
    have := tor_lim hρ hA hL hs (c := fun _ _ => 1) (c' := fun _ => 1) (fun _ _ => by norm_num) fun _ => tendsto_const_nhds
    simp only [mul_one] at this
    rwa [← ENNReal.tsum_toReal_eq fun x : Z4 => ne_top_of_le_ne_top hs (ENNReal.le_tsum x)] at this
  refine le_of_tendsto_of_tendsto (L hs) ((L hs0).mul (((L hs).const_mul (8 * ((J' : ℝ) - J))).const_add 1)) (Eventually.of_forall fun N => ?_)
  set a : To (N + 1) → ℝ := fun z => (tA 0 z : ℝ) with ha
  have a0 : ∀ z, 0 ≤ a z := fun z => NNReal.coe_nonneg _
  have tr : ∀ x y : To (N + 1), tA x y = tA 0 (y - x) := fun x y => by have := tA_add x 0 (y - x); rw [zero_add, sub_add_cancel] at this; exact this
  have ae : ∀ z, a (-z) = a z := fun z => by simp only [ha]; rw [tA_symm, tr, sub_neg_eq_add, zero_add]
  have g : ∀ (J : ℝ≥0) y, gg l mu a J y = gT (nphi l mu) J (N + 1) 0 y := fun J y => by
    unfold gg gT
    rw [← Dom.G_S2 hl]
    congr 1; ext x y
    simp only [Matrix.smul_apply, Vm, Matrix.of_apply, ha, smul_eq_mul, mJ, tJ, NNReal.coe_mul, tr x y]
  have a8 : ∑ z, a z ≤ 8 := by have := tA_row (n := N + 1) 0; simp only [ha]; exact_mod_cast this
  set X : ℝ → ℝ := fun s => Tr (fun _ => 1) (gg l mu a s) with hX
  have T : ∀ J : ℝ≥0, ∑ y, gT (nphi l mu) J (N + 1) 0 y = X J := fun J => by simp only [hX, Tr, mul_one, g]
  have T1 : Tr (fun _ => 1) a = ∑ x, a x := by unfold Tr; simp
  have d := fun s => Tr_deriv (mu := mu) (a := a) hl ae ch_one s
  rw [T1] at d
  have X0 : ∀ s, 0 < X s := fun s => Tr_pos hl ch_one s
  have an : MonotoneOn (fun s => 1 / X s + (∑ x, a x) * s) (Set.Icc 0 (J' : ℝ)) := by
    have d' : ∀ s, HasDerivAt (fun s => 1 / X s + (∑ x, a x) * s) (-((∑ x, a x) * X s ^ 2 - 1 / 2 * Tr (fun _ => 1) (Wm l mu a s)) / X s ^ 2 + (∑ x, a x) * 1) s := fun s =>
      (inv_deriv (d s) (X0 s).ne').add ((hasDerivAt_id s).const_mul _)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun s hs => (d' s).continuousAt.continuousWithinAt) (fun s hs => (d' s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs := interior_subset hs
    rw [(d' s).deriv]
    have p := X0 s
    have w1 : 0 ≤ Tr (fun _ => 1) (Wm l mu a s) := sum_nonneg fun y _ => by rw [mul_one]; exact (dat hl a0 ae hs.1).W0 y
    have : -((∑ x, a x) * X s ^ 2 - 1 / 2 * Tr (fun _ => 1) (Wm l mu a s)) / X s ^ 2 + (∑ x, a x) * 1 = Tr (fun _ => 1) (Wm l mu a s) / (2 * X s ^ 2) := by field_simp; ring
    rw [this]; exact div_nonneg w1 (by positivity)
  have hJ : (J : ℝ) ≤ J' := by exact_mod_cast h
  have k := an ⟨J.coe_nonneg, hJ⟩ ⟨J'.coe_nonneg, le_rfl⟩ hJ
  simp only at k
  simp only [T]
  have p := X0 J
  have q := X0 J'
  have k1 : 1 / X J ≤ 1 / X J' + 8 * (J' - J) := by
    have := mul_le_mul_of_nonneg_right a8 (sub_nonneg.2 hJ); linarith
  have k2 := mul_le_mul_of_nonneg_left k1 (mul_nonneg p.le q.le)
  have e1 : X J * X J' * (1 / X J) = X J' := by field_simp
  have e2 : X J * X J' * (1 / X J' + 8 * (J' - J)) = X J * (1 + 8 * (J' - J) * X J') := by field_simp
  rwa [e1, e2] at k2

lemma Xi_mono {J J' : ℝ≥0} (h : J ≤ J') (hs : ∑' x, SS (nphi l mu) J' x ≠ ∞) : Xi (nphi l mu) J ≤ Xi (nphi l mu) J' :=
  ENNReal.toReal_mono hs (ENNReal.tsum_le_tsum fun x => SS_le (nphi_law hl) h x)

/-- **Continuity.** -/
theorem Xi_cont {J₁ : ℝ≥0} (hs : ∑' x, SS (nphi l mu) J₁ x ≠ ∞) : ContinuousOn (fun s : ℝ => s * Xi (nphi l mu) s.toNNReal) (Set.Icc 0 J₁) := by
  refine continuousOn_id.mul ?_
  set X := Xi (nphi l mu) J₁ with hX
  have X0 : 0 ≤ X := ENNReal.toReal_nonneg
  have key : ∀ s ∈ Set.Icc (0 : ℝ) J₁, ∀ t ∈ Set.Icc (0 : ℝ) J₁, s ≤ t → |Xi (nphi l mu) t.toNNReal - Xi (nphi l mu) s.toNNReal| ≤ 8 * X ^ 2 * |t - s| := fun s hs' t ht st => by
    have t1 : t.toNNReal ≤ J₁ := Real.toNNReal_le_iff_le_coe.2 ht.2
    have hst := Flat.sub_down (nphi_law hl) t1 hs
    have m := Xi_mono (mu := mu) hl (Real.toNNReal_le_toNNReal st) hst
    have m1 := Xi_mono (mu := mu) hl t1 hs
    have h := Xi_step (mu := mu) hl (Real.toNNReal_le_toNNReal st) hst
    rw [Real.coe_toNNReal _ hs'.1, Real.coe_toNNReal _ ht.1] at h
    have p : 0 ≤ Xi (nphi l mu) s.toNNReal := ENNReal.toReal_nonneg
    rw [abs_of_nonneg (sub_nonneg.2 m), abs_of_nonneg (sub_nonneg.2 st)]
    have := mul_le_mul (m.trans m1) m1 (p.trans m) X0
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 8 * (t - s))
    nlinarith
  refine (LipschitzOnWith.of_dist_le_mul (K := (8 * X ^ 2).toNNReal) fun s hs' t ht => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  rcases le_total s t with h | h
  · rw [abs_sub_comm, abs_sub_comm s t]; exact key s hs' t ht h
  · exact key t ht s hs' h

/-- The two-point function of one site. -/
lemma one_site : ∃ G : ℝ, 0 ≤ G ∧ (∀ J : ℝ≥0, Yf (nphi l mu) J 0 ≤ 8 * (J * G)) ∧ ∀ J : ℝ≥0, ph l mu J 1 = 8 * (J * G) := by
  have z : zb 0 = ({0} : Finset Z4) := by
    ext v; rw [mem_zb, mem_singleton]
    constructor
    · intro h; by_contra n; have := nrm_pos n; omega
    · rintro rfl; simp [nrm]
  have b1 : bl 1 = ({0} : Finset Z4) := by
    ext v; rw [mem_bl, mem_singleton]
    exact ⟨fun h => by by_contra n; have := nrm_pos n; omega, fun h => by rw [h, nrm_zero]; exact one_pos⟩
  set g := Spin.G (ι := ({0} : Finset Z4)) (nphi l mu) 0 ⟨0, mem_singleton_self _⟩ ⟨0, mem_singleton_self _⟩ with hg
  have g0 : 0 ≤ g := Spin.G_nonneg (nphi_law hl) (fun _ _ => le_rfl) _ _
  refine ⟨g, g0, fun J => ?_, fun J => ?_⟩
  · have up : ∑ q ∈ edges 0, gV (nphi l mu) (fl J) (zb 0) 0 q.1 ≤ #(edges 0) • g := sum_le_card_nsmul _ _ _ fun q hq => by
      have : q.1 = 0 := by
        obtain ⟨i, _, hi⟩ := mem_biUnion.1 hq
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hi
        ext j
        have := Fintype.mem_piFinset.1 hu j
        split_ifs at this <;> simpa using this
      rw [this, z, G_one]
    have c : (#(edges 0) : ℝ) ≤ 8 := by exact_mod_cast (edges_card 0).trans (by norm_num)
    rw [nsmul_eq_mul] at up
    unfold Yf
    calc _ ≤ (J : ℝ) * (8 * g) := mul_le_mul_of_nonneg_left (up.trans (mul_le_mul_of_nonneg_right c g0)) J.coe_nonneg
      _ = _ := by ring
  · have m := ratio_first (l := l) (mu := mu) (J := J)
    have e : Exit.NN l mu J 1 = J * g := by unfold Exit.NN; rw [b1, sum_singleton]; unfold Exit.gg; rw [G_one]
    rw [← e, ← m]
    unfold ph mo
    refine sum_congr rfl fun z hz => ?_
    by_cases h : E l mu J 1 z = 0
    · rw [h, zero_mul]
    · obtain ⟨-, u, hu, n⟩ := ex_near h
      rw [b1, mem_singleton] at hu; subst hu
      obtain ⟨i, h1, h2⟩ := n
      have : ∑ j, (z j : ℝ) ^ 2 = 1 := by
        rw [Finset.sum_eq_single i (fun j _ hj => by rw [← h2 j hj]; simp) (by simp)]
        rcases h1 with h1 | h1
        · have : z i = -1 := by simp only [Pi.zero_apply] at h1; omega
          rw [this]; norm_num
        · have : z i = 1 := by simp only [Pi.zero_apply] at h1; omega
          rw [this]; norm_num
      rw [this, mul_one]

/-- The susceptibility at half the critical coupling. -/
theorem Xi_half {C : ℝ} (I : IR l mu (Jc (nphi l mu)) C) (small : 2 ^ 49 * C ^ 4 * (l / (Jc (nphi l mu) : ℝ) ^ 2) * (1 + Real.log 2) ≤ 1) {J : ℝ≥0} (hJ : 2 * J ≤ Jc (nphi l mu)) :
    J * Xi (nphi l mu) J ≤ 4 * C := by
  have hρ := nphi_law (mu := mu) hl
  obtain ⟨G, G0, Y, P⟩ := one_site (mu := mu) hl
  have b := (ph_bound1 hl I rfl (L := 1) (by norm_num; norm_num at small; exact small) 1 one_pos le_rfl).2.2
  rw [P] at b
  have hJ' : 2 * (J : ℝ) ≤ Jc (nphi l mu) := by exact_mod_cast hJ
  have y : Yf (nphi l mu) J 0 ≤ 3 / 4 := (Y J).trans (by have := mul_le_mul_of_nonneg_right hJ' G0; linarith)
  have s := sum_Y_le hρ (lieb_phi hl mu) (fin_phi hl mu J) (r := 0) (by linarith)
  have S0 : 0 ≤ (SS (nphi l mu) J 0).toReal := ENNReal.toReal_nonneg
  have k : Xi (nphi l mu) J ≤ 4 * (SS (nphi l mu) J 0).toReal := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (s.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [div_le_iff₀ (by linarith)]
    push_cast; nlinarith
  have lJ : J ≤ Jc (nphi l mu) := by
    have : (J : ℝ) ≤ Jc (nphi l mu) := by linarith [J.coe_nonneg]
    exact_mod_cast this
  have m := (g0_mono (mu := mu) hl lJ 0).trans I.zero
  have := mul_le_mul_of_nonneg_left k J.coe_nonneg
  unfold g0 at m
  change (J : ℝ) * (SS (nphi l mu) J 0).toReal ≤ C at m
  linarith

/-- **The choice of the coupling.** -/
theorem choose_J {C : ℝ} (I : IR l mu (Jc (nphi l mu)) C) (small : 2 ^ 49 * C ^ 4 * (l / (Jc (nphi l mu) : ℝ) ^ 2) * (1 + Real.log 2) ≤ 1) {A : ℝ} (hA : 4 * C < A) :
    ∃ J : ℝ≥0, J < Jc (nphi l mu) ∧ Jc (nphi l mu) < 2 * J ∧ J * Xi (nphi l mu) J = A := by
  have hρ := nphi_law (mu := mu) hl
  have hL : LiebLaw (nphi l mu) := lieb_phi hl mu
  have Jp := Jc_pos hρ hL (fin_phi hl mu) (bdd_phi hl mu)
  have : (𝓝[<] (Jc (nphi l mu))).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, Jp⟩
  obtain ⟨J₁, h1, h2⟩ := ((Xi_top (mu := mu) hl).eventually_ge_atTop A |>.and self_mem_nhdsWithin).exists
  have hs := lt_Jc hρ hL (fin_phi hl mu) (bdd_phi hl mu) h2
  obtain ⟨s, hs1, hs2⟩ := intermediate_value_Icc J₁.coe_nonneg (Xi_cont (mu := mu) hl hs) (show A ∈ Set.Icc _ _ from ⟨by simp only [zero_mul]; linarith [I.one], by simp only [Real.toNNReal_coe]; exact h1⟩)
  have lt : s.toNNReal ≤ J₁ := Real.toNNReal_le_iff_le_coe.2 hs1.2
  simp only at hs2
  have e : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ hs1.1
  refine ⟨s.toNNReal, lt.trans_lt h2, ?_, by rw [e]; exact hs2⟩
  by_contra h
  have := Xi_half hl I small (not_lt.1 h)
  rw [e, hs2] at this; linarith

/-- **The sum of squares.** -/
theorem bub_J {C : ℝ} (I : IR l mu (Jc (nphi l mu)) C) {J : ℝ≥0} (h1 : J < Jc (nphi l mu)) (h2 : Jc (nphi l mu) < 2 * J) {A : ℝ} (A1 : 1 ≤ A) (hA : J * Xi (nphi l mu) J = A) (F : Finset Z4) :
    ∑ x ∈ F, (SS (nphi l mu) J x).toReal ^ 2 ≤ 20002 * C ^ 2 * (1 + Real.log (1 + A)) / (Jc (nphi l mu) : ℝ) ^ 2 := by
  have hρ := nphi_law (mu := mu) hl
  have hL : LiebLaw (nphi l mu) := lieb_phi hl mu
  have hs := lt_Jc hρ hL (fin_phi hl mu) (bdd_phi hl mu) h1
  set j : ℝ := ((Jc (nphi l mu) : ℝ≥0) : ℝ) with hj
  have j0 : 0 < j := by have := Jc_pos hρ hL (fin_phi hl mu) (bdd_phi hl mu); exact_mod_cast this
  have h2' : j < 2 * J := by rw [hj]; exact_mod_cast h2
  have C1 := I.one
  have S0 : ∀ x, 0 ≤ (SS (nphi l mu) J x).toReal := fun x => ENNReal.toReal_nonneg
  have S1 : ∀ x, j * (SS (nphi l mu) J x).toReal ≤ C / (mx x : ℝ) ^ 2 := fun x => by
    have m : j * (SS (nphi l mu) J x).toReal ≤ g0 l mu (Jc (nphi l mu)) x := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (fin_phi hl mu _ _) (SS_le hρ h1.le x)) j0.le
    refine m.trans ?_
    by_cases hx : x = 0
    · subst hx; have := I.zero; simpa [mx, nrm_zero] using this
    · have := I.far x hx
      have e : mx x = nrm x := max_eq_right (nrm_pos hx)
      rwa [e]
  set R := ⌈A⌉₊ with hR
  have RA : A ≤ R := Nat.le_ceil A
  have RA' : (R : ℝ) ≤ 1 + A := by have := Nat.ceil_lt_add_one (by linarith : 0 ≤ A); linarith
  have R1 : 1 ≤ R := by have : (1 : ℝ) ≤ R := A1.trans RA; exact_mod_cast this
  have R0 : (0 : ℝ) < R := by exact_mod_cast R1
  have lR : Real.log R ≤ Real.log (1 + A) := Real.log_le_log R0 RA'
  have lA : 0 ≤ Real.log (1 + A) := Real.log_nonneg (by linarith)
  have term : ∀ x, j ^ 2 * (SS (nphi l mu) J x).toReal ^ 2 ≤ (if x ∈ zb R then C ^ 2 * (1 / (mx x : ℝ) ^ 4) else 0) + C / (R : ℝ) ^ 2 * j * (SS (nphi l mu) J x).toReal := fun x => by
    have a := S1 x
    have a0 := mul_nonneg j0.le (S0 x)
    split_ifs with hx
    · have := pow_le_pow_left₀ a0 a 2
      have p : 0 ≤ C / (R : ℝ) ^ 2 * j * (SS (nphi l mu) J x).toReal := by have := S0 x; positivity
      calc _ = (j * (SS (nphi l mu) J x).toReal) ^ 2 := by ring
        _ ≤ (C / (mx x : ℝ) ^ 2) ^ 2 := this
        _ = C ^ 2 * (1 / (mx x : ℝ) ^ 4) := by rw [div_pow, ← pow_mul]; ring
        _ ≤ _ := le_add_of_nonneg_right p
    · rw [mem_zb, not_le] at hx
      have hm : (R : ℝ) ≤ mx x := by exact_mod_cast hx.le.trans (le_max_right _ _)
      have : j * (SS (nphi l mu) J x).toReal ≤ C / (R : ℝ) ^ 2 := a.trans (div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_left₀ R0.le hm 2))
      have := mul_le_mul_of_nonneg_right this a0
      calc _ = j * (SS (nphi l mu) J x).toReal * (j * (SS (nphi l mu) J x).toReal) := by ring
        _ ≤ _ := this
        _ = _ := by ring
  have near : ∑ x ∈ F, (if x ∈ zb R then C ^ 2 * (1 / (mx x : ℝ) ^ 4) else 0) ≤ C ^ 2 * (10000 * (1 + Real.log (1 + A))) := by
    rw [← sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg (t := zb R) (fun x hx => (mem_filter.1 hx).2) fun x _ _ => by positivity).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum4 R1).trans (by linarith)) (sq_nonneg C)
  have far : ∑ x ∈ F, C / (R : ℝ) ^ 2 * j * (SS (nphi l mu) J x).toReal ≤ 2 * C := by
    rw [← mul_sum]
    have X := Xi_sum hs F
    have X0 : 0 ≤ Xi (nphi l mu) J := ENNReal.toReal_nonneg
    have k : j * ∑ x ∈ F, (SS (nphi l mu) J x).toReal ≤ 2 * A := by
      calc _ ≤ 2 * J * Xi (nphi l mu) J := mul_le_mul h2'.le X (sum_nonneg fun x _ => S0 x) (by have := J.coe_nonneg; linarith)
        _ = 2 * A := by rw [← hA]; ring
    calc C / (R : ℝ) ^ 2 * j * ∑ x ∈ F, (SS (nphi l mu) J x).toReal = C / (R : ℝ) ^ 2 * (j * ∑ x ∈ F, (SS (nphi l mu) J x).toReal) := by ring
      _ ≤ C / (R : ℝ) ^ 2 * (2 * A) := mul_le_mul_of_nonneg_left k (by positivity)
      _ ≤ 2 * C := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have : A ≤ (R : ℝ) ^ 2 := RA.trans (by have : (1 : ℝ) ≤ R := by exact_mod_cast R1
                                                 nlinarith)
          nlinarith
  rw [le_div_iff₀ (by positivity), mul_comm, mul_sum]
  refine (sum_le_sum fun x _ => term x).trans ?_
  rw [sum_add_distrib]
  have c2 : C ≤ C ^ 2 * (1 + Real.log (1 + A)) := by nlinarith [mul_nonneg (sq_nonneg C) lA]
  nlinarith

end DSTriviality.Mom
