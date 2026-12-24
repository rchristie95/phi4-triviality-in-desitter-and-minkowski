module

public import DSTriviality.FldGibbs
public import DSTriviality.BubGrow
public import DSTriviality.Lieb

/-!
# The critical coupling

`Jc ρ` is the supremum of the couplings `J` with `∑_x ⟨φ_0 φ_x⟩ < ∞`.  If it is finite then the two-point function at `Jc ρ` satisfies (C1) to (C6)
(`facts_crit`).  The lower bound (C2) follows from the inequality of Simon and Lieb (Aizenman and Duminil-Copin, Corollary 5.8).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current Hankel
open PhiFour (nsq pair nsq_nonneg)
open Spin (Law gInf gV ev Tm)
open GS (LiebLaw Jin)

variable {ρ : Measure ℝ} {J : ℝ≥0}

/-! ### Monotonicity and convexity at every coupling -/

lemma fin_two (hρ : Law ρ) (fin : ∀ x, SS ρ J x ≠ ∞) (x y : Z4) : gInf ρ (fl J) x y ≠ ∞ := by rw [gInf_trans hρ]; exact fin _

theorem mon_of (hρ : Law ρ) (fin : ∀ x, SS ρ J x ≠ ∞) : Mon fun x => (SS ρ J x).toReal where
  nonneg _ := ENNReal.toReal_nonneg
  mono x y h := ENNReal.toReal_mono (fin _) (S_mono hρ x y h)
  perm σ x := by rw [SS_perm hρ]
  diag i j L z hij hL hz := ENNReal.toReal_mono (fin _) (S_dg hij L hρ hL hz)
  conv y n := by
    -- `n = 2m + ε`
    have ev : ∀ (z : Fin 3 → ℤ) (n : ℕ), SS ρ J (Fin.cons (n : ℤ) (-z) : Z4) = SS ρ J (Fin.cons (n : ℤ) z) := fun z n =>
      le_antisymm (S_mono hρ _ _ fun i => Fin.cases (by simp) (fun l => by simp) i) (S_mono hρ _ _ fun i => Fin.cases (by simp) (fun l => by simp) i)
    have k := rp_ax hρ (fin_two hρ fin) (ι := Fin 2 × Fin 2) (fun a => n / 2 + a.1) (fun a => if a.2 = 0 then 0 else y) (fun a => if a.1 = 0 then 1 else -1) (ε := n % 2) (by omega)
    have e0 : n / 2 + 0 + (n / 2 + 0) + n % 2 = n := by omega
    have e1 : n / 2 + 0 + (n / 2 + 1) + n % 2 = n + 1 := by omega
    have e2 : n / 2 + 1 + (n / 2 + 0) + n % 2 = n + 1 := by omega
    have e3 : n / 2 + 1 + (n / 2 + 1) + n % 2 = n + 2 := by omega
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false, e0, e1, e2, e3, sub_self, zero_sub, sub_zero, ev] at k
    push_cast at k
    linarith

/-! ### Continuity in the coupling -/

lemma ev_contJ {ι : Type*} [Fintype ι] [DecidableEq ι] (hρ : Law ρ) (A : Matrix ι ι ℝ) {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) :
    Continuous fun t : ℝ => ev ρ (fun x y => t * A x y) f := by
  have := hρ.fin
  have p : ∀ (t : ℝ) φ, pair (fun x y => t * A x y) φ = t * pair A φ := fun t φ => by
    unfold pair; simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  set K := ∑ i, ∑ j, |A i j| with hK
  have K0 : 0 ≤ K := by positivity
  have c : ∀ {g : (ι → ℝ) → ℝ}, Tm nsq g → Continuous fun t : ℝ => ∫ φ, g φ * Real.exp (t * pair A φ) ∂Spin.free ι ρ := fun {g} hg => by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have T : Tm (nsq (ι := ι)) fun φ => |g φ| * Real.exp ((|t| + 1) * K * nsq φ) :=
      hg.abs.mul (.exp (by unfold nsq; fun_prop) (by positivity : 0 ≤ (|t| + 1) * K) fun φ => le_rfl)
    refine continuousAt_of_dominated (bound := fun φ => |g φ| * Real.exp ((|t| + 1) * K * nsq φ)) (Eventually.of_forall fun s => ?_) ?_ (Tm.int (Spin.nsq_int hρ) T) (ae_of_all _ fun φ => by fun_prop)
    · exact (hg.1.mul (((PhiFour.measurable_pair A).const_mul s).exp)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds t one_pos] with s hs
      refine ae_of_all _ fun φ => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
      have s1 : |s| ≤ |t| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have := abs_sub_abs_le_abs_sub s t; linarith
      calc s * pair A φ ≤ |s| * |pair A φ| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ (|t| + 1) * (K * nsq φ) := mul_le_mul s1 (PhiFour.pair_bound A φ) (abs_nonneg _) (by positivity)
        _ = _ := by ring
  unfold Spin.ev
  simp only [p]
  refine (c hf).div ?_ fun t => ?_
  · simpa using c (Tm.const 1)
  · have := Spin.Z_pos hρ fun x y => t * A x y
    simp only [p] at this
    exact this.ne'

lemma fl_mul (J : ℝ≥0) (x y : Z4) : fl J x y = J * fl 1 x y := by unfold fl; split_ifs <;> simp

lemma gV_cont (hρ : Law ρ) (V : Finset Z4) (x y : Z4) : Continuous fun J : ℝ≥0 => gV ρ (fl J) V x y := by
  unfold gV
  by_cases h : x ∈ V ∧ y ∈ V
  · simp only [h, and_self, dite_true]
    have := (ev_contJ (ι := V) hρ (fun a b => fl 1 a b) (f := fun φ => φ ⟨x, h.1⟩ * φ ⟨y, h.2⟩) ((Spin.tm_coord _).mul (Spin.tm_coord _))).comp NNReal.continuous_coe
    refine this.congr fun J => ?_
    simp only [Function.comp_apply, Spin.G]
    congr 1; ext a b; exact (fl_mul J _ _).symm
  · simp only [h, dite_false]; exact continuous_const

/-! ### The criterion of Simon and Lieb -/

lemma gV_equiv (hρ : Law ρ) {K : Z4 → Z4 → ℝ} (σ : Z4 ≃ Z4) (h : ∀ x y, K (σ x) (σ y) = K x y) (V : Finset Z4) (x y : Z4) :
    gV ρ K (V.map σ.toEmbedding) (σ x) (σ y) = gV ρ K V x y := by
  have m : ∀ x, σ x ∈ V.map σ.toEmbedding ↔ x ∈ V := fun x => by simp
  unfold gV
  by_cases hx : x ∈ V ∧ y ∈ V
  · have hw : σ x ∈ V.map σ.toEmbedding ∧ σ y ∈ V.map σ.toEmbedding := ⟨(m x).2 hx.1, (m y).2 hx.2⟩
    rw [dite_eq_left hx, dite_eq_left hw]
    let e : V ≃ (V.map σ.toEmbedding : Finset Z4) :=
      ⟨fun a => ⟨σ a, (m a).2 a.2⟩, fun b => ⟨σ.symm b, (m _).1 (by rw [σ.apply_symm_apply]; exact b.2)⟩,
        fun a => Subtype.ext (σ.symm_apply_apply _), fun b => Subtype.ext (σ.apply_symm_apply _)⟩
    have := Spin.ev_equiv hρ e (fun a b => K a b) fun φ => φ ⟨x, hx.1⟩ * φ ⟨y, hx.2⟩
    refine this.trans ?_
    unfold Spin.G
    congr 1
    ext a b
    exact h a b
  · rw [dite_eq_right hx, dite_eq_right fun k => hx ⟨(m x).1 k.1, (m y).1 k.2⟩]

/-- `Y_r = ∑_{u ∈ Λ_r, v ∉ Λ_r} ⟨φ_0 φ_u⟩_{Λ_r} J_{uv}`. -/
noncomputable def Yf (ρ : Measure ℝ) (J : ℝ≥0) (r : ℕ) : ℝ := J * ∑ q ∈ edges r, gV ρ (fl J) (zb r) 0 q.1

lemma Yf_cont (hρ : Law ρ) (r : ℕ) : Continuous fun J => Yf ρ J r := by
  unfold Yf
  exact NNReal.continuous_coe.mul (continuous_finsetSum _ fun q _ => gV_cont hρ _ _ _)

lemma gV_symm (V : Finset Z4) (K : Z4 → Z4 → ℝ) (x y : Z4) : gV ρ K V x y = gV ρ K V y x := by
  unfold gV
  by_cases h : x ∈ V ∧ y ∈ V
  · rw [dite_eq_left h, dite_eq_left h.symm]; exact Spin.G_symm _ _ _ _
  · rw [dite_eq_right h, dite_eq_right (mt And.symm h)]

lemma gV_le_S0 (hρ : Law ρ) (fin : ∀ x, SS ρ J x ≠ ∞) (V : Finset Z4) (x y : Z4) : gV ρ (fl J) V x y ≤ (SS ρ J 0).toReal := by
  have h1 : ENNReal.ofReal (gV ρ (fl J) V x y) ≤ SS ρ J 0 := by
    refine (le_iSup (fun V => ENNReal.ofReal (gV ρ (fl J) V x y)) V).trans ?_
    change gInf ρ (fl J) x y ≤ _
    rw [gInf_trans hρ]; exact S_mono hρ _ _ fun i => by simp
  exact (ENNReal.ofReal_le_iff_le_toReal (fin 0)).1 h1

/-- One step of the inequality of Simon and Lieb in the volume `V`. -/
lemma lieb_step (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ x, SS ρ J x ≠ ∞) (r : ℕ) (V : Finset Z4) {M : ℝ} (M0 : 0 ≤ M)
    (hM : ∀ x ∈ V, ∑ y ∈ V, gV ρ (fl J) V x y ≤ M) {x : Z4} (hx : x ∈ V) :
    ∑ y ∈ V, gV ρ (fl J) V x y ≤ (2 * r + 1 : ℝ) ^ 4 * (SS ρ J 0).toReal + Yf ρ J r * M := by
  classical
  set A : Finset V := univ.filter fun a => nrm (a.1 - x) ≤ r with hA
  have mA : ∀ a : V, a ∈ A ↔ nrm (a.1 - x) ≤ r := fun a => by simp [hA]
  set J' : V → V → ℝ≥0 := fun a b => if Spin.nn a.1 b.1 then J else 0 with hJ'
  have eJ : (fun a b : V => (J' a b : ℝ)) = fun a b : V => fl J a b := by ext a b; simp only [hJ', fl]; split_ifs <;> simp
  have g0 := fun a b => Spin.gV_nonneg hρ (K := fl J) fl_nonneg V a b
  have e1 : ∀ a b : V, gV ρ (fl J) V a b = Spin.G ρ (fun a b : V => (J' a b : ℝ)) a b := fun a b => by
    unfold gV; rw [dite_eq_left ⟨a.2, b.2⟩, eJ]
  have xA : (⟨x, hx⟩ : V) ∈ A := (mA _).2 (by rw [sub_self, nrm_zero]; exact Nat.zero_le _)
  -- inside the box
  have ins : ∀ u ∈ A, Spin.G ρ (fun u v => (Jin J' A u v : ℝ)) ⟨x, hx⟩ u ≤ gV ρ (fl J) (zb r) 0 (u.1 - x) := fun u hu => by
    set W := V.filter fun a => nrm (a - x) ≤ r with hW
    have WV : ∀ a : W, a.1 ∈ V := fun a => (mem_filter.1 a.2).1
    set e : W ↪ V := ⟨fun a => ⟨a.1, WV a⟩, fun a b h => Subtype.ext (by simpa using h)⟩ with he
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
    have xW : x ∈ W := mem_filter.2 ⟨hx, (mA _).1 xA⟩
    have uW : u.1 ∈ W := mem_filter.2 ⟨u.2, (mA _).1 hu⟩
    have g := Spin.G_ext0 hρ e (fun a b : V => fl J a b) ⟨x, xW⟩ ⟨u.1, uW⟩
    rw [ex]
    refine (le_of_eq g).trans ?_
    have g' : Spin.G ρ (fun a b : W => fl J a b) ⟨x, xW⟩ ⟨u.1, uW⟩ = gV ρ (fl J) W x u := by unfold gV; rw [dite_eq_left ⟨xW, uW⟩]
    refine (le_of_eq g').trans ?_
    have t := gV_equiv (K := fl J) hρ (Equiv.addRight x) (fun a b => by
      change fl J (a + x) (b + x) = fl J a b
      unfold fl
      by_cases k : Spin.nn a b
      · rw [ite_eq_left k, ite_eq_left ((nn_add x a b).2 k)]
      · rw [ite_eq_right k, ite_eq_right (mt (nn_add x a b).1 k)]) (zb r) 0 (u.1 - x)
    simp only [Equiv.coe_addRight, zero_add, sub_add_cancel] at t
    rw [← t]
    refine Spin.gV_mono hρ fl_nonneg (fun a ha => ?_) _ _
    exact Finset.mem_map.2 ⟨a - x, mem_zb.2 (mem_filter.1 ha).2, by simp⟩
  have split : ∑ y ∈ V, gV ρ (fl J) V x y = ∑ y ∈ A, gV ρ (fl J) V x y.1 + ∑ y ∈ Aᶜ, gV ρ (fl J) V x y.1 := by
    rw [← sum_coe_sort V, sum_add_sum_compl]
  rw [split]
  refine add_le_add ?_ ?_
  · refine (sum_le_card_nsmul A (fun y => gV ρ (fl J) V x y.1) _ fun y _ => gV_le_S0 hρ fin V x y).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    have : #A ≤ #(zb r) := card_le_card_of_injOn (fun a => a.1 - x) (fun a ha => mem_zb.2 ((mA a).1 ha)) fun a _ b _ h => Subtype.ext (sub_left_injective h)
    rw [zb_card] at this; exact_mod_cast this
  · -- the far sites
    set F : V → V → ℝ := fun u v => gV ρ (fl J) (zb r) 0 (u.1 - x) * J' u v with hF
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
    unfold Yf
    have g1 : ∀ v : Z4, 0 ≤ (J : ℝ) * gV ρ (fl J) (zb r) 0 v := fun v => mul_nonneg (NNReal.coe_nonneg _) (Spin.gV_nonneg hρ fl_nonneg _ _ _)
    rw [← sum_product', mul_sum]
    -- the pairs of neighbours are boundary edges
    have re : ∑ q ∈ A ×ˢ Aᶜ, F q.1 q.2 = ∑ q ∈ (A ×ˢ Aᶜ).filter fun q => Spin.nn q.1.1 q.2.1, F q.1 q.2 := by
      rw [sum_filter]; refine sum_congr rfl fun q _ => ?_
      split_ifs with k
      · rfl
      · simp only [hF, hJ', k, ite_false, NNReal.coe_zero, mul_zero]
    rw [re]
    set i : V × V → Z4 × Z4 := fun q => (q.1.1 - x, q.2.1 - x) with hi
    have inj : Function.Injective i := fun a b h => by
      have h1 := (Prod.ext_iff.1 h).1; have h2 := (Prod.ext_iff.1 h).2
      exact Prod.ext (Subtype.ext (sub_left_injective h1)) (Subtype.ext (sub_left_injective h2))
    calc _ = ∑ q ∈ (A ×ˢ Aᶜ).filter fun q => Spin.nn q.1.1 q.2.1, (J : ℝ) * gV ρ (fl J) (zb r) 0 (i q).1 := sum_congr rfl fun q hq => by
            simp only [hF, hJ', (mem_filter.1 hq).2, ite_true, hi]; ring
      _ = ∑ q ∈ ((A ×ˢ Aᶜ).filter fun q => Spin.nn q.1.1 q.2.1).image i, (J : ℝ) * gV ρ (fl J) (zb r) 0 q.1 := (sum_image (f := fun q : Z4 × Z4 => (J : ℝ) * gV ρ (fl J) (zb r) 0 q.1) fun a _ b _ h => inj h).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun q hq => by
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
          obtain ⟨h1, h2⟩ := mem_filter.1 hp
          obtain ⟨h3, h4⟩ := mem_product.1 h1
          refine mem_edges ((nn_iff _ _).1 ?_) ((mA _).1 h3) (not_le.1 (mt (mA _).2 (mem_compl.1 h4)))
          have := (nn_add (-x) p.1.1 p.2.1).2 h2
          simpa only [sub_eq_add_neg] using this) fun q _ _ => g1 q.1

/-- A bound for the sum of the two-point function if `Y_r < 1`. -/
theorem sum_Y_le (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ x, SS ρ J x ≠ ∞) {r : ℕ} (hY : Yf ρ J r < 1) :
    ∑' x, SS ρ J x ≤ ENNReal.ofReal ((2 * r + 1 : ℝ) ^ 4 * (SS ρ J 0).toReal / (1 - Yf ρ J r)) := by
  classical
  set C := (2 * r + 1 : ℝ) ^ 4 * (SS ρ J 0).toReal with hC
  have C0 : 0 ≤ C := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have g0 := fun V a b => Spin.gV_nonneg hρ (K := fl J) fl_nonneg V a b
  -- a bound that does not depend on the volume
  have B : ∀ V : Finset Z4, 0 ∈ V → ∑ y ∈ V, gV ρ (fl J) V 0 y ≤ C / (1 - Yf ρ J r) := fun V hV => by
    obtain ⟨x, hx, mx⟩ := exists_max_image V (fun x => ∑ y ∈ V, gV ρ (fl J) V x y) ⟨0, hV⟩
    have := lieb_step hρ hL fin r V (sum_nonneg fun y _ => g0 V x y) mx hx
    refine (mx 0 hV).trans ?_
    rw [le_div_iff₀ (by linarith)]; linarith
  rw [_root_.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  unfold SS gInf
  rw [ENNReal.finsetSum_iSup_of_monotone fun y V W h => ENNReal.ofReal_le_ofReal (Spin.gV_mono hρ fl_nonneg h y 0)]
  refine iSup_le fun V => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => g0 V y 0]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (B (insert 0 (V ∪ s)) (mem_insert_self _ _)))
  refine le_trans (sum_le_sum fun y _ => (Spin.gV_mono hρ fl_nonneg (subset_union_left.trans (subset_insert _ _)) y 0).trans_eq (gV_symm (insert 0 (V ∪ s)) _ y 0)) ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_union_right.trans (subset_insert _ _)) fun _ _ _ => g0 _ _ _

/-- **If `Y_r < 1` for some `r` then the two-point function is summable.** -/
theorem sum_of_Y (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ x, SS ρ J x ≠ ∞) {r : ℕ} (hY : Yf ρ J r < 1) : ∑' x, SS ρ J x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sum_Y_le hρ hL fin hY)

/-! ### The critical coupling -/

/-- The couplings with a summable two-point function. -/
def Sub (ρ : Measure ℝ) : Set ℝ≥0 := {J | ∑' x, SS ρ J x ≠ ∞}

/-- **The critical coupling.** -/
noncomputable def Jc (ρ : Measure ℝ) : ℝ≥0 := sSup (Sub ρ)

lemma SS_le (hρ : Law ρ) {J J' : ℝ≥0} (h : J ≤ J') (x : Z4) : SS ρ J x ≤ SS ρ J' x :=
  Spin.gInf_le hρ fl_nonneg (fun a b => by unfold fl; split_ifs; exacts [by exact_mod_cast h, le_rfl]) x 0

lemma sub_down (hρ : Law ρ) {J J' : ℝ≥0} (h : J ≤ J') (k : J' ∈ Sub ρ) : J ∈ Sub ρ :=
  ne_top_of_le_ne_top k (ENNReal.tsum_le_tsum fun x => SS_le hρ h x)

/-- `Y_r ≤ 8 (2r+1)³ J S(v)` for `‖v‖ ≤ r/4`. -/
lemma Y_le (hρ : Law ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (J : ℝ≥0) {r : ℕ} {v : Z4} (h : 4 * nrm v ≤ r) : Yf ρ J r ≤ 8 * (2 * r + 1 : ℝ) ^ 3 * (J * (SS ρ J v).toReal) := by
  unfold Yf
  have : ∑ q ∈ edges r, gV ρ (fl J) (zb r) 0 q.1 ≤ #(edges r) • (SS ρ J v).toReal := sum_le_card_nsmul _ _ _ fun q hq => by
    obtain ⟨i, _, hi⟩ := mem_biUnion.1 hq
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hi
    have ur : r ≤ nrm u := by
      have := Fintype.mem_piFinset.1 hu i.1
      simp only [ite_true, mem_singleton] at this
      refine le_trans ?_ (le_nrm u i.1)
      rw [this]; split_ifs <;> simp
    refine (ENNReal.ofReal_le_iff_le_toReal (fin _ _)).1 ?_
    refine le_trans ?_ (S_four hρ (h.trans ur))
    rw [gV_symm]
    exact le_iSup (fun V => ENNReal.ofReal (gV ρ (fl J) V u 0)) _
  refine (mul_le_mul_of_nonneg_left this (NNReal.coe_nonneg _)).trans ?_
  rw [nsmul_eq_mul]
  have c : (#(edges r) : ℝ) ≤ 8 * (2 * r + 1) ^ 3 := by exact_mod_cast edges_card r
  have s0 : 0 ≤ (J : ℝ) * (SS ρ J v).toReal := mul_nonneg (NNReal.coe_nonneg _) ENNReal.toReal_nonneg
  calc _ = #(edges r) * ((J : ℝ) * (SS ρ J v).toReal) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c s0

section crit
variable (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ))
include hρ hL fin bd

lemma lt_Jc {J : ℝ≥0} (h : J < Jc ρ) : J ∈ Sub ρ := by
  have ne : (Sub ρ).Nonempty := ⟨0, sum_of_Y hρ hL (fin 0) (r := 0) (by simp [Yf])⟩
  obtain ⟨J', h1, h2⟩ := exists_lt_of_lt_csSup ne h
  exact sub_down hρ h2.le h1

/-- `Y_r ≥ 1` at the critical coupling, for every `r`. -/
lemma one_le_Y (r : ℕ) : 1 ≤ Yf ρ (Jc ρ) r := by
  by_contra h
  have e : ∀ᶠ J in 𝓝 (Jc ρ), Yf ρ J r < 1 := (Yf_cont hρ r).continuousAt.eventually_lt continuousAt_const (not_le.1 h)
  obtain ⟨J, h1, h2⟩ := e.exists_gt
  exact absurd (le_csSup bd (sum_of_Y hρ hL (fin J) h2 : J ∈ Sub ρ)) (not_le.2 h1)

lemma Jc_pos : 0 < Jc ρ := by
  by_contra h
  have := one_le_Y hρ hL fin bd 0
  rw [le_antisymm (not_lt.1 h) zero_le] at this
  simp [Yf] at this
  linarith

/-- `1 ≤ 8 (2r+1)³ J S(v)` for `‖v‖ ≤ r/4`. -/
lemma low_crit {r : ℕ} {v : Z4} (h : 4 * nrm v ≤ r) : 1 ≤ 8 * (2 * r + 1 : ℝ) ^ 3 * (Jc ρ * (SS ρ (Jc ρ) v).toReal) :=
  (one_le_Y hρ hL fin bd r).trans (Y_le hρ fin _ h)

/-- **(C4) at the critical coupling.** -/
theorem slide_crit : Slide (fun x => (SS ρ (Jc ρ) x).toReal) cSl := fun ℓ ℓ' h1 h2 => by
  have ℓ0' : (0 : ℝ) < ℓ' := by exact_mod_cast h1.trans h2
  set R := cSl * (chiB (fun x => (SS ρ (Jc ρ) x).toReal) ℓ / (ℓ : ℝ) ^ 2) * (ℓ' : ℝ) ^ 2 with hR
  rw [div_le_iff₀ (by positivity)]
  have g0 := fun J V a b => Spin.gV_nonneg hρ (K := fl J) fl_nonneg V a b
  have R0 : 0 ≤ R := by
    have := cSl_pos
    have : 0 ≤ chiB (fun x => (SS ρ (Jc ρ) x).toReal) ℓ := chiB_nonneg (fun _ => ENNReal.toReal_nonneg) _
    positivity
  have fv : ∀ V : Finset Z4, ∑ v ∈ zb ℓ', gV ρ (fl (Jc ρ)) V v 0 ≤ R := fun V => by
    have c : Continuous fun J : ℝ≥0 => ∑ v ∈ zb ℓ', gV ρ (fl J) V v 0 := continuous_finsetSum _ fun v _ => gV_cont hρ V v 0
    have : (𝓝[<] (Jc ρ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, Jc_pos hρ hL fin bd⟩
    refine le_of_tendsto (c.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (Jc ρ)))) ?_
    filter_upwards [self_mem_nhdsWithin] with J hJ
    have s := slide_of hρ (lt_Jc hρ hL fin bd hJ) ℓ ℓ' h1 h2
    rw [div_le_iff₀ (by positivity)] at s
    refine le_trans (sum_le_sum fun v _ => ?_) (s.trans ?_)
    · exact (ENNReal.ofReal_le_iff_le_toReal (fin _ _)).1 (le_iSup (fun V => ENNReal.ofReal (gV ρ (fl J) V v 0)) V)
    · have m : chiB (fun x => (SS ρ J x).toReal) ℓ ≤ chiB (fun x => (SS ρ (Jc ρ) x).toReal) ℓ := sum_le_sum fun v _ => ENNReal.toReal_mono (fin _ _) (SS_le hρ hJ.le v)
      have := cSl_pos
      rw [hR]; gcongr
  have tot : ∑ v ∈ zb ℓ', SS ρ (Jc ρ) v ≤ ENNReal.ofReal R := by
    unfold SS gInf
    rw [ENNReal.finsetSum_iSup_of_monotone fun y V W h => ENNReal.ofReal_le_ofReal (Spin.gV_mono hρ fl_nonneg h y 0)]
    refine iSup_le fun V => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => g0 _ V y 0]
    exact ENNReal.ofReal_le_ofReal (fv V)
  unfold chiB
  rw [← ENNReal.toReal_sum fun v _ => fin _ v]
  exact ENNReal.toReal_le_of_le_ofReal R0 tot

end crit

/-- **(C1) to (C6) at the critical coupling**, with constants that depend only on a bound for `J_c ⟨φ_0²⟩`. -/
theorem facts_K {K : ℝ} (K0 : 0 < K) : ∃ C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ 0 < c₄ ∧ 0 ≤ c₆ ∧
    ∀ {ρ : Measure ℝ}, Law ρ → LiebLaw ρ → (∀ (J : ℝ≥0) x, SS ρ J x ≠ ∞) → BddAbove (Sub ρ) → Jc ρ * (SS ρ (Jc ρ) 0).toReal ≤ K →
      Facts C₁ c₂ c₄ P c₀ c₅ c₆ (Jc ρ) fun x => (SS ρ (Jc ρ) x).toReal := by
  have c1 : 1 ≤ cSl := by unfold cSl; nlinarith [Real.pi_gt_three]
  have cp := cSl_pos
  set C₁ : ℝ := 256 * cSl * 81 * K with hC
  obtain ⟨P, c₀, c₅, P0, c00, c50, C5⟩ := many_unif (c₄ := cSl) (C₁ := C₁) (c₂ := 1 / (8 * 9 ^ 3)) c1 (by positivity) (by norm_num)
  obtain ⟨c₆, c60, C6⟩ := grow_unif (P := P) c1 c00 c50
  refine ⟨C₁, 1 / (8 * 9 ^ 3), cSl, P, c₀, c₅, c₆, by positivity, by norm_num, cp, c60, fun {ρ} hρ hL fin bd hK => ?_⟩
  set G : Z4 → ℝ := fun x => (SS ρ (Jc ρ) x).toReal with hG
  have J0 : (0 : ℝ) < Jc ρ := by exact_mod_cast Jc_pos hρ hL fin bd
  have M := mon_of hρ (fin (Jc ρ))
  have m4 : Mono4 G := fun v w h => ENNReal.toReal_mono (fin _ _) (S_four hρ h)
  have h0 : ∀ v, G v ≤ G 0 := fun v => M.mono _ _ fun i => by simp
  have sl : Slide G cSl := slide_crit hρ hL fin bd
  have ten : 1 / 8 ≤ (Jc ρ : ℝ) * G 0 := by
    have := low_crit hρ hL fin bd (r := 0) (v := 0) (by rw [nrm_zero])
    norm_num at this; linarith
  have s0 : 0 < (Jc ρ : ℝ) * G 0 := by linarith
  have B : Bds G (Jc ρ) C₁ (1 / (8 * 9 ^ 3)) := by
    refine ⟨J0, by norm_num, fun v hv => ?_, ?_, fun v hv => ?_⟩
    · have r1 := nrm_pos hv
      set r := nrm v
      have r0 : (0 : ℝ) < r := by exact_mod_cast r1
      have a := chi_ge m4 (v := v) (r := r / 4) (Nat.mul_div_le _ _)
      have b := chiB_mono M.nonneg (Nat.div_le_self r 4)
      have c := sl 1 r le_rfl r1
      rw [div_le_iff₀ (by positivity), Nat.cast_one, one_pow, div_one] at c
      have one : chiB G 1 ≤ 81 * G 0 := by
        refine (sum_le_card_nsmul _ _ (G 0) fun v _ => h0 v).trans_eq ?_
        rw [zb_card, nsmul_eq_mul]; norm_num
      have d : (r : ℝ) / 4 ≤ 2 * (r / 4 : ℕ) + 1 := by
        have : r ≤ 4 * (2 * (r / 4) + 1) := by omega
        have : (r : ℝ) ≤ ((4 * (2 * (r / 4) + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this ⊢; linarith
      have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) d 4) (M.nonneg v)
      have cp := cSl_pos
      rw [le_div_iff₀ (by positivity)]
      have f : (r : ℝ) ^ 2 * (G v * r ^ 2) ≤ r ^ 2 * (256 * cSl * 81 * G 0) := by
        calc _ = 256 * ((r : ℝ) / 4) ^ 4 * G v := by ring
          _ ≤ 256 * (cSl * chiB G 1 * r ^ 2) := by linarith
          _ ≤ 256 * (cSl * (81 * G 0) * r ^ 2) := by gcongr
          _ = _ := by ring
      have g := le_of_mul_le_mul_left f (by positivity)
      calc _ = (Jc ρ : ℝ) * (G v * r ^ 2) := by ring
        _ ≤ (Jc ρ : ℝ) * (256 * cSl * 81 * G 0) := by gcongr
        _ = 256 * cSl * 81 * (Jc ρ * G 0) := by ring
        _ ≤ _ := by rw [hC]; gcongr
    · rw [hC]; exact hK.trans (le_mul_of_one_le_left K0.le (by linarith))
    · have r1 := nrm_pos hv
      have r0 : (1 : ℝ) ≤ nrm v := by exact_mod_cast r1
      have a := low_crit hρ hL fin bd (r := 4 * nrm v) (v := v) le_rfl
      have p : 0 ≤ (Jc ρ : ℝ) * G v := mul_nonneg J0.le (M.nonneg v)
      have q : (2 * ((4 * nrm v : ℕ) : ℝ) + 1) ^ 3 ≤ (9 * nrm v) ^ 3 := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 3
      have t : 1 ≤ 8 * (9 * (nrm v : ℝ)) ^ 3 * (Jc ρ * G v) := a.trans (by gcongr)
      rw [div_le_iff₀ (by positivity), div_le_iff₀ (by norm_num)]
      linarith
  have C5 := C5 M m4 sl B
  have C6 := C6 M.nonneg h0 m4 sl C5
  exact ⟨B.up, B.up0, B.lo, m4, sl, P0, c00, c50, c60, C5, C6, ten⟩

/-- **(C1) to (C6) at the critical coupling.** -/
theorem facts_crit {ρ : Measure ℝ} (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ (J : ℝ≥0) x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) :
    ∃ C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ 0 < c₄ ∧ 0 ≤ c₆ ∧ Facts C₁ c₂ c₄ P c₀ c₅ c₆ (Jc ρ) fun x => (SS ρ (Jc ρ) x).toReal := by
  have p : (0 : ℝ) ≤ Jc ρ * (SS ρ (Jc ρ) 0).toReal := mul_nonneg (Jc ρ).2 ENNReal.toReal_nonneg
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_K (K := Jc ρ * (SS ρ (Jc ρ) 0).toReal + 1) (by linarith)
  exact ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F hρ hL fin bd (by linarith)⟩

end DSTriviality.Flat
