module

public import DSTriviality.DCPSet

/-!
# The criterion at the critical coupling for every finite set

`one_le_set`: at the critical coupling `J ∑_{x ∈ S, y ∉ S} ⟨φ_0 φ_x⟩_S ≥ 1` for every finite set `S` that contains the origin.  This is the argument of `one_le_Y`
with a general set in place of a box.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current Hankel
open Spin (Law gInf gV)
open GS (LiebLaw Jin)

variable {ρ : Measure ℝ} {J : ℝ≥0}

open scoped Classical in
/-- `J ∑_{x ∈ S, y ∈ W \ S} ⟨φ_0 φ_x⟩_S`. -/
noncomputable def Ys (ρ : Measure ℝ) (J : ℝ≥0) (S W : Finset Z4) : ℝ := J * ∑ x ∈ S, ∑ y ∈ W \ S, if Spin.nn x y then gV ρ (fl J) S 0 x else 0

lemma Ys_cont (hρ : Law ρ) (S W : Finset Z4) : Continuous fun J => Ys ρ J S W := by
  unfold Ys
  refine NNReal.continuous_coe.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_)
  split_ifs
  · exact gV_cont hρ _ _ _
  · exact continuous_const

/-- One step of the inequality of Simon and Lieb in the volume `V`, with a general set `S`. -/
lemma lieb_set (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ x, SS ρ J x ≠ ∞) {S W : Finset Z4} (S0 : (0 : Z4) ∈ S) (SW : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W)
    (V : Finset Z4) {M : ℝ} (M0 : 0 ≤ M) (hM : ∀ x ∈ V, ∑ y ∈ V, gV ρ (fl J) V x y ≤ M) {x : Z4} (hx : x ∈ V) :
    ∑ y ∈ V, gV ρ (fl J) V x y ≤ #S * (SS ρ J 0).toReal + Ys ρ J S W * M := by
  classical
  set A : Finset V := univ.filter fun a => a.1 - x ∈ S with hA
  have mA : ∀ a : V, a ∈ A ↔ a.1 - x ∈ S := fun a => by simp [hA]
  set J' : V → V → ℝ≥0 := fun a b => if Spin.nn a.1 b.1 then J else 0 with hJ'
  have eJ : (fun a b : V => (J' a b : ℝ)) = fun a b : V => fl J a b := by ext a b; simp only [hJ', fl]; split_ifs <;> simp
  have g0 := fun a b => Spin.gV_nonneg hρ (K := fl J) fl_nonneg V a b
  have e1 : ∀ a b : V, gV ρ (fl J) V a b = Spin.G ρ (fun a b : V => (J' a b : ℝ)) a b := fun a b => by
    unfold gV; rw [dite_eq_left ⟨a.2, b.2⟩, eJ]
  have xA : (⟨x, hx⟩ : V) ∈ A := (mA _).2 (by rw [sub_self]; exact S0)
  -- inside the set
  have ins : ∀ u ∈ A, Spin.G ρ (fun u v => (Jin J' A u v : ℝ)) ⟨x, hx⟩ u ≤ gV ρ (fl J) S 0 (u.1 - x) := fun u hu => by
    set U := V.filter fun a => a - x ∈ S with hU
    have UV : ∀ a : U, a.1 ∈ V := fun a => (mem_filter.1 a.2).1
    set e : U ↪ V := ⟨fun a => ⟨a.1, UV a⟩, fun a b h => Subtype.ext (by simpa using h)⟩ with he
    have im : ∀ a : V, a ∈ univ.map e ↔ a ∈ A := fun a => by
      rw [mA, Finset.mem_map]
      constructor
      · rintro ⟨b, _, rfl⟩; exact (mem_filter.1 b.2).2
      · intro h; exact ⟨⟨a.1, mem_filter.2 ⟨a.2, h⟩⟩, mem_univ _, rfl⟩
    have ex : (fun u v => (Jin J' A u v : ℝ)) = Spin.ext0 e fun a b : V => fl J a b := by
      ext a b
      unfold Jin Spin.ext0
      simp only [im]
      split_ifs
      · exact congrFun (congrFun eJ a) b
      · rfl
    have xU : x ∈ U := mem_filter.2 ⟨hx, (mA _).1 xA⟩
    have uU : u.1 ∈ U := mem_filter.2 ⟨u.2, (mA _).1 hu⟩
    have g := Spin.G_ext0 hρ e (fun a b : V => fl J a b) ⟨x, xU⟩ ⟨u.1, uU⟩
    rw [ex]
    refine (le_of_eq g).trans ?_
    have g' : Spin.G ρ (fun a b : U => fl J a b) ⟨x, xU⟩ ⟨u.1, uU⟩ = gV ρ (fl J) U x u := by unfold gV; rw [dite_eq_left ⟨xU, uU⟩]
    refine (le_of_eq g').trans ?_
    have t := gV_equiv (K := fl J) hρ (Equiv.addRight x) (fun a b => by
      change fl J (a + x) (b + x) = fl J a b
      unfold fl
      by_cases k : Spin.nn a b
      · rw [ite_eq_left k, ite_eq_left ((nn_add x a b).2 k)]
      · rw [ite_eq_right k, ite_eq_right (mt (nn_add x a b).1 k)]) S 0 (u.1 - x)
    simp only [Equiv.coe_addRight, zero_add, sub_add_cancel] at t
    rw [← t]
    refine Spin.gV_mono hρ fl_nonneg (fun a ha => ?_) _ _
    exact Finset.mem_map.2 ⟨a - x, (mem_filter.1 ha).2, by simp⟩
  have split : ∑ y ∈ V, gV ρ (fl J) V x y = ∑ y ∈ A, gV ρ (fl J) V x y.1 + ∑ y ∈ Aᶜ, gV ρ (fl J) V x y.1 := by
    rw [← sum_coe_sort V, sum_add_sum_compl]
  rw [split]
  refine add_le_add ?_ ?_
  · refine (sum_le_card_nsmul A (fun y => gV ρ (fl J) V x y.1) _ fun y _ => gV_le_S0 hρ fin V x y).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    exact_mod_cast card_le_card_of_injOn (fun a : V => a.1 - x) (fun a ha => (mA a).1 ha) fun a _ b _ h => Subtype.ext (sub_left_injective h)
  · -- the far sites
    set F : V → V → ℝ := fun u v => gV ρ (fl J) S 0 (u.1 - x) * J' u v with hF
    have F0 : ∀ u v, 0 ≤ F u v := fun u v => mul_nonneg (Spin.gV_nonneg hρ fl_nonneg _ _ _) (NNReal.coe_nonneg _)
    have far : ∑ y ∈ Aᶜ, gV ρ (fl J) V x y.1 ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, F u v * M := by
      calc _ ≤ ∑ y ∈ Aᶜ, ∑ u ∈ A, ∑ v ∈ Aᶜ, F u v * gV ρ (fl J) V v.1 y.1 := sum_le_sum fun y hy => by
            have := hL J' (fun a b => by simp only [hJ']; rw [Spin.nn_symm (x := a.1)]) (fun a => ite_eq_right Spin.nn_ne) A xA (mem_compl.1 hy)
            rw [e1 ⟨x, hx⟩ y]
            refine this.trans (sum_le_sum fun u hu => sum_le_sum fun v _ => ?_)
            rw [← e1]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ins u hu) (NNReal.coe_nonneg _)) (g0 _ _)
        _ = ∑ u ∈ A, ∑ v ∈ Aᶜ, F u v * ∑ y ∈ Aᶜ, gV ρ (fl J) V v.1 y.1 := by
            rw [sum_comm]; refine sum_congr rfl fun u _ => ?_
            rw [sum_comm]; exact sum_congr rfl fun v _ => (mul_sum _ _ _).symm
        _ ≤ _ := sum_le_sum fun u _ => sum_le_sum fun v _ => by
            refine mul_le_mul_of_nonneg_left (le_trans ?_ (hM v.1 v.2)) (F0 _ _)
            rw [← sum_coe_sort V]
            exact sum_le_univ_sum_of_nonneg fun y => g0 _ _
    refine far.trans ?_
    simp only [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ M0
    unfold Ys
    rw [← sum_product', ← sum_product', mul_sum]
    set H : Z4 × Z4 → ℝ := fun p => J * if Spin.nn p.1 p.2 then gV ρ (fl J) S 0 p.1 else 0 with hH
    have H0 : ∀ p, 0 ≤ H p := fun p => mul_nonneg J.2 (by split_ifs; exacts [Spin.gV_nonneg hρ fl_nonneg _ _ _, le_rfl])
    set i : V × V → Z4 × Z4 := fun q => (q.1.1 - x, q.2.1 - x) with hi
    have inj : Function.Injective i := fun a b h => by
      have h1 := (Prod.ext_iff.1 h).1; have h2 := (Prod.ext_iff.1 h).2
      exact Prod.ext (Subtype.ext (sub_left_injective h1)) (Subtype.ext (sub_left_injective h2))
    have nni : ∀ q : V × V, Spin.nn (i q).1 (i q).2 ↔ Spin.nn q.1.1 q.2.1 := fun q => by
      have := nn_add (-x) q.1.1 q.2.1
      simp only [hi, sub_eq_add_neg]; exact this
    calc _ = ∑ q ∈ A ×ˢ Aᶜ, H (i q) := sum_congr rfl fun q _ => by
            simp only [hF, hJ', hH, nni]
            split_ifs
            · simp only [hi]; ring
            · simp
      _ = ∑ q ∈ (A ×ˢ Aᶜ).filter fun q => H (i q) ≠ 0, H (i q) := (sum_filter_ne_zero _).symm
      _ = ∑ q ∈ ((A ×ˢ Aᶜ).filter fun q => H (i q) ≠ 0).image i, H q := (sum_image fun a _ b _ h => inj h).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun q hq => by
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
          obtain ⟨h1, h2⟩ := mem_filter.1 hp
          obtain ⟨h3, h4⟩ := mem_product.1 h1
          have a1 : (i p).1 ∈ S := (mA _).1 h3
          have a2 : (i p).2 ∉ S := mt (mA _).2 (mem_compl.1 h4)
          have a3 : Spin.nn (i p).1 (i p).2 := by
            by_contra k; exact h2 (by simp only [hH, k, ite_false, mul_zero])
          exact mem_product.2 ⟨a1, mem_sdiff.2 ⟨SW _ a1 _ a3, a2⟩⟩) fun q _ _ => H0 q

/-- **If `Ys < 1` for some finite set then the two-point function is summable.** -/
theorem sum_of_Ys (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ x, SS ρ J x ≠ ∞) {S W : Finset Z4} (S0 : (0 : Z4) ∈ S) (SW : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W)
    (hY : Ys ρ J S W < 1) : ∑' x, SS ρ J x ≠ ∞ := by
  classical
  set C := #S * (SS ρ J 0).toReal with hC
  have g0 := fun V a b => Spin.gV_nonneg hρ (K := fl J) fl_nonneg V a b
  have B : ∀ V : Finset Z4, 0 ∈ V → ∑ y ∈ V, gV ρ (fl J) V 0 y ≤ C / (1 - Ys ρ J S W) := fun V hV => by
    obtain ⟨x, hx, mx⟩ := exists_max_image V (fun x => ∑ y ∈ V, gV ρ (fl J) V x y) ⟨0, hV⟩
    have := lieb_set hρ hL fin S0 SW V (sum_nonneg fun y _ => g0 V x y) mx hx
    refine (mx 0 hV).trans ?_
    rw [le_div_iff₀ (by linarith)]; linarith
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C / (1 - Ys ρ J S W))) ?_
  rw [_root_.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  unfold SS gInf
  rw [ENNReal.finsetSum_iSup_of_monotone fun y V W h => ENNReal.ofReal_le_ofReal (Spin.gV_mono hρ fl_nonneg h y 0)]
  refine iSup_le fun V => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => g0 V y 0]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (B (insert 0 (V ∪ s)) (mem_insert_self _ _)))
  refine le_trans (sum_le_sum fun y _ => (Spin.gV_mono hρ fl_nonneg (subset_union_left.trans (subset_insert _ _)) y 0).trans_eq (gV_symm (insert 0 (V ∪ s)) _ y 0)) ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_union_right.trans (subset_insert _ _)) fun _ _ _ => g0 _ _ _

/-- **`Ys ≥ 1` at the critical coupling, for every finite set that contains the origin.** -/
theorem one_le_set (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) {S W : Finset Z4} (S0 : (0 : Z4) ∈ S)
    (SW : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W) : 1 ≤ Ys ρ (Jc ρ) S W := by
  by_contra h
  have e : ∀ᶠ J in 𝓝 (Jc ρ), Ys ρ J S W < 1 := (Ys_cont hρ S W).continuousAt.eventually_lt continuousAt_const (not_le.1 h)
  obtain ⟨J, h1, h2⟩ := e.exists_gt
  exact absurd (le_csSup bd (sum_of_Ys hρ hL (fin J) S0 SW h2 : J ∈ Sub ρ)) (not_le.2 h1)

/-! ### The inequality in infinite volume -/

lemma mem_box {n : ℤ} {x : Z4} : x ∈ zb n.toNat ↔ (n < 0 ∧ x = 0) ∨ 0 ≤ n ∧ ∀ q, 0 ≤ ht n q x := by
  rw [mem_zb, nrm_le]
  constructor
  · intro h
    by_cases hn : n < 0
    · refine Or.inl ⟨hn, funext fun i => ?_⟩
      have := h i; rw [Pi.zero_apply]; omega
    · refine Or.inr ⟨by omega, fun q => ?_⟩
      have := h q.1
      unfold ht
      rcases sgq_sq q with k | k <;> rw [k] <;> omega
  · rintro (⟨h, rfl⟩ | ⟨h, k⟩) i
    · simp
    · have k1 := k (i, true)
      have k2 := k (i, false)
      simp only [ht, sgq, ite_true, Bool.false_eq_true, ite_false] at k1 k2
      omega

lemma mem_bx {n : ℤ} (hn : 0 ≤ n) (x : Z4) : x ∈ zb n.toNat ↔ ∀ q, 0 ≤ ht n q x := by
  rw [mem_box]; constructor
  · rintro (h | h); exacts [absurd h.1 (by omega), h.2]
  · exact fun h => Or.inr ⟨hn, h⟩

/-- The two-point function in a sequence of growing volumes. -/
lemma gV_lim (hρ : Law ρ) (fin : ∀ x, SS ρ J x ≠ ∞) {V : ℕ → Finset Z4} (hV : ∀ m, zb m ⊆ V m) (x y : Z4) :
    Tendsto (fun m => gV ρ (fl J) (V m) x y) atTop (𝓝 (SS ρ J (x - y)).toReal) := by
  have f := fin_two hρ fin x y
  have mono : Monotone fun V => ENNReal.ofReal (gV ρ (fl J) V x y) := fun V W h => ENNReal.ofReal_le_ofReal (Spin.gV_mono hρ fl_nonneg h x y)
  have l := (ENNReal.tendsto_toReal f).comp (lim_boxes mono)
  rw [← gInf_trans hρ]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds (fun m => ?_) fun m => ?_
  · simp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (Spin.gV_nonneg hρ fl_nonneg _ _ _)]
    exact Spin.gV_mono hρ fl_nonneg (hV m) x y
  · exact (ENNReal.ofReal_le_iff_le_toReal f).1 (le_iSup (fun V => ENNReal.ofReal (gV ρ (fl J) V x y)) (V m))

lemma gV_le_lim (hρ : Law ρ) (fin : ∀ x, SS ρ J x ≠ ∞) (V : Finset Z4) (x y : Z4) : gV ρ (fl J) V x y ≤ (SS ρ J (x - y)).toReal := by
  rw [← gInf_trans hρ]
  exact (ENNReal.ofReal_le_iff_le_toReal (fin_two hρ fin x y)).1 (le_iSup (fun V => ENNReal.ofReal (gV ρ (fl J) V x y)) V)

/-- The neighbours of a site. -/
def nbs (y : Z4) : Finset Z4 := univ.image fun q : Fin 4 × Bool => Function.update y q.1 (y q.1 + if q.2 then 1 else -1)

lemma mem_nbs {y u : Z4} (h : Spin.nn y u) : u ∈ nbs y := by
  obtain ⟨i, e, rfl⟩ := (nn_iff _ _).1 h
  exact mem_image.2 ⟨(i, e), mem_univ _, rfl⟩

lemma nbs_card (y : Z4) : #(nbs y) ≤ 8 := card_image_le.trans (by simp)

variable {n : ℤ} {q : Fin 4 × Bool}

/-- With the infrared bound the factor for `y` is at most `A / h²`, `h` the distance to the plane plus one. -/
lemma Fq_le (hρ : Law ρ) (fin : ∀ x, SS ρ J x ≠ ∞) {C : ℝ} (C0 : 0 ≤ C) (C1 : ∀ v, v ≠ 0 → J * (SS ρ J v).toReal ≤ C / (nrm v : ℝ) ^ 2) (V : Finset Z4) (y : Z4)
    {h : ℕ} (h1 : 1 ≤ h) (hy : (h : ℤ) ≤ ht n q y + 1) (y0 : 0 ≤ ht n q y) : Fq (gV ρ (fl J) V) J n q V y ≤ (4 + 64 * C) / (h : ℝ) ^ 2 := by
  classical
  have h0 : (0 : ℝ) < (h : ℝ) := by exact_mod_cast h1
  unfold Fq
  split_ifs with k
  · have : (h : ℝ) ≤ 2 := by exact_mod_cast (by omega : (h : ℤ) ≤ 2)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · have b : ∀ u ∈ V.filter fun u => Spin.nn y u, J * gV ρ (fl J) V y (rth n q u) ≤ 4 * C / (h : ℝ) ^ 2 := fun u hu => by
      have nn := (mem_filter.1 hu).2
      have hu' := ht_nn (n := n) (q := q) nn
      set v := y - rth n q u with hv
      have vi : ht n q y ≤ (nrm v : ℤ) := by
        have := le_nrm v q.1
        have e : v q.1 = y q.1 - (2 * (sgq q * n) - u q.1) := by rw [hv, Pi.sub_apply]; unfold rth; rw [Spin.refl_same]
        unfold ht at hu' k ⊢
        rcases sgq_sq q with r | r <;> rw [r] at hu' k e ⊢ <;> omega
      have v0 : v ≠ 0 := fun z => by rw [z, nrm_zero] at vi; push_cast at vi; omega
      refine (mul_le_mul_of_nonneg_left (gV_le_lim hρ fin V _ _) J.2).trans ((C1 v v0).trans ?_)
      have w : (h : ℝ) ≤ 2 * nrm v := by exact_mod_cast (by omega : (h : ℤ) ≤ 2 * (nrm v : ℤ))
      have v1 : (0 : ℝ) < nrm v := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (h : ℝ) ^ 2 ≤ (2 * nrm v) ^ 2 := pow_le_pow_left₀ h0.le w 2
      nlinarith [mul_le_mul_of_nonneg_left this C0]
    rw [mul_sum]
    have := sum_le_card_nsmul _ _ _ b
    rw [nsmul_eq_mul] at this
    have c8 : (#(V.filter fun u => Spin.nn y u) : ℝ) ≤ 8 := by
      exact_mod_cast (card_le_card fun u hu => mem_nbs (mem_filter.1 hu).2).trans (nbs_card y)
    have p : 0 ≤ 4 * C / (h : ℝ) ^ 2 := by positivity
    calc _ ≤ 2 * (8 * (4 * C / (h : ℝ) ^ 2)) := by linarith [mul_le_mul_of_nonneg_right c8 p]
      _ ≤ _ := by rw [show 2 * (8 * (4 * C / (h : ℝ) ^ 2)) = (64 * C) / (h : ℝ) ^ 2 by ring]; gcongr; linarith

/-- **The inequality of Duminil-Copin and Panis in infinite volume at the critical coupling**, with the infrared bound inserted. -/
theorem dcp_inf (hρ : Law ρ) (hL : LiebLaw ρ) (hD : DCPLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) {C : ℝ} (C0 : 0 ≤ C)
    (C1 : ∀ v, v ≠ 0 → Jc ρ * (SS ρ (Jc ρ) v).toReal ≤ C / (nrm v : ℝ) ^ 2) {n : ℤ} (hn : 2 ≤ n) (big : 32 * (4 + 64 * C) ≤ (n : ℝ) ^ 2) :
    1 / 4 ≤ 8 * (4 + 64 * C) * ∑ q, Jc ρ * ∑ x ∈ zb n.toNat with 0 < ht n q x, ((SS ρ (Jc ρ) x).toReal - (SS ρ (Jc ρ) (rth n q x)).toReal) / (ht n q x : ℝ) ^ 2 := by
  classical
  set J := Jc ρ with hJ
  set A := 4 + 64 * C with hA
  have A0 : 0 < A := by positivity
  set W := zb n.toNat with hW
  let V : ℕ → Fin 4 × Bool → Finset Z4 := fun m q => zb (m + n.toNat) ∪ (zb (m + n.toNat)).image (rth n q)
  have V1 : ∀ q m, zb m ⊆ V m q := fun q m => (zb_mono (Nat.le_add_right _ _)).trans subset_union_left
  have WV : ∀ m q, W ⊆ V m q := fun m q => (zb_mono (Nat.le_add_left _ _)).trans subset_union_left
  have Vs : ∀ m q, ∀ x ∈ V m q, rth n q x ∈ V m q := fun m q x hx => by
    rcases mem_union.1 hx with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      rw [th_th]; exact mem_union_left _ hy
  have mW := mem_bx (n := n) (by omega)
  have fv : ∀ m, _ := fun m => hD n hn J W mW (V m) (Vs m) (WV m) (1 / 2) (by norm_num) fun S h1 h2 h3 => by
    refine lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1) (one_le_set hρ hL fin bd h1 fun x hx y hxy => (mW y).2 fun q => ?_)
    have := h3 x hx q
    have := ht_nn (n := n) (q := q) hxy
    omega
  have g0 := fun V a b => Spin.gV_nonneg hρ (K := fl J) fl_nonneg V a b
  set G : Z4 → ℝ := fun x => (SS ρ J x).toReal with hG
  -- the left side
  have lo : ∀ m, (1 / 4 : ℝ) ≤ 1 / 2 * (1 - ∑ q, Fq (gV ρ (fl J) (V m q)) J n q (V m q) 0) := fun m => by
    have : ∀ q ∈ (univ : Finset (Fin 4 × Bool)), Fq (gV ρ (fl J) (V m q)) J n q (V m q) 0 ≤ 1 / 16 := fun q _ => by
      have h0 : ht n q 0 = n := by simp [ht]
      have n2 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have k := Fq_le (n := n) (q := q) hρ (fin J) C0 C1 (V m q) 0 (h := n.toNat) (by omega) (by rw [h0]; omega) (by rw [h0]; omega)
      refine k.trans ?_
      have : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ n)
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have := sum_le_card_nsmul _ _ _ this
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul] at this
    norm_num at this
    linarith
  -- the limit of the right side
  have T : Tendsto (fun m => ∑ q, J * ∑ x ∈ W with 0 < ht n q x, ∑ y ∈ nbs x, |gV ρ (fl J) (V m q) 0 x - gV ρ (fl J) (V m q) 0 (rth n q x)| * (A / (ht n q x : ℝ) ^ 2)) atTop
      (𝓝 (∑ q, J * ∑ x ∈ W with 0 < ht n q x, ∑ y ∈ nbs x, |G x - G (rth n q x)| * (A / (ht n q x : ℝ) ^ 2))) := by
    refine tendsto_finsetSum _ fun q _ => (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => ?_).const_mul _
    have l : ∀ z, Tendsto (fun m => gV ρ (fl J) (V m q) 0 z) atTop (𝓝 (G z)) := fun z => by
      have := gV_lim hρ (fin J) (V1 q) z 0
      rw [sub_zero] at this
      exact this.congr fun m => gV_symm _ _ _ _
    exact (((l _).sub (l _)).abs).mul_const _
  have up : (1 / 4 : ℝ) ≤ ∑ q, J * ∑ x ∈ W with 0 < ht n q x, ∑ y ∈ nbs x, |G x - G (rth n q x)| * (A / (ht n q x : ℝ) ^ 2) := by
    refine ge_of_tendsto' T fun m => (lo m).trans ((fv m).trans ?_)
    refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => ?_) J.2
    have hx' := (mem_filter.1 hx).2
    rw [← sum_filter]
    have p : 0 ≤ |gV ρ (fl J) (V m q) 0 x - gV ρ (fl J) (V m q) 0 (rth n q x)| * (A / (ht n q x : ℝ) ^ 2) := mul_nonneg (abs_nonneg _) (by positivity)
    refine le_trans (b := ∑ y ∈ W with Spin.nn x y, |gV ρ (fl J) (V m q) 0 x - gV ρ (fl J) (V m q) 0 (rth n q x)| * (A / (ht n q x : ℝ) ^ 2)) (sum_le_sum fun y hy => ?_)
      (sum_le_sum_of_subset_of_nonneg (fun y hy => mem_nbs (mem_filter.1 hy).2) fun y _ _ => p)
    obtain ⟨y1, y2⟩ := mem_filter.1 hy
    have k := Fq_le (n := n) (q := q) hρ (fin J) C0 C1 (V m q) y (h := (ht n q x).toNat) (by omega) (by have := ht_nn (n := n) (q := q) y2; omega) ((mW y).1 y1 q)
    have e : (((ht n q x).toNat : ℕ) : ℝ) = ht n q x := by exact_mod_cast Int.toNat_of_nonneg hx'.le
    rw [e] at k
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Fq_nonneg (g0 _) _ _)).trans (mul_le_mul_of_nonneg_left k (abs_nonneg _))
  refine up.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ J.2
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨xW, x1⟩ := mem_filter.1 hx
  have d : 0 ≤ G x - G (rth n q x) := by
    refine sub_nonneg.2 (ENNReal.toReal_mono (fin J _) (S_mono hρ _ _ fun i => ?_))
    by_cases h : i = q.1
    · subst h
      have x2 := (mW x).1 xW q
      have x3 := (mW x).1 xW (q.1, !q.2)
      unfold rth
      rw [Spin.refl_same]
      obtain ⟨i, b⟩ := q
      cases b <;> simp only [ht, sgq, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false] at * <;> rw [← sq_le_sq] <;> nlinarith [mul_nonneg (by omega : 0 ≤ n) x2]
    · unfold rth; rw [Spin.refl_other h]
  rw [sum_const, nsmul_eq_mul, abs_of_nonneg d]
  have p : 0 ≤ (G x - G (rth n q x)) * (A / (ht n q x : ℝ) ^ 2) := mul_nonneg d (by positivity)
  have c8 : (#(nbs x) : ℝ) ≤ 8 := by exact_mod_cast nbs_card x
  calc _ ≤ 8 * ((G x - G (rth n q x)) * (A / (ht n q x : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right c8 p
    _ = _ := by ring

end DSTriviality.Flat
