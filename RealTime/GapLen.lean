import RealTime.GapBridge1

/-!
# Exponential decay below the critical coupling

`lieb_pt`: the inequality of Simon and Lieb for one pair of sites.  `exp_pt`: `S(x) ≤ Y_r^n S(0)` if `|x| ≥ n (r + 1)`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current
open DSTriviality.Spin (Law gV gInf)
open DSTriviality.GS (LiebLaw Jin)

variable {ρ : Measure ℝ} {J : ℝ≥0}

/-- **The inequality of Simon and Lieb at one pair of sites.** -/
lemma lieb_pt (hρ : Law ρ) (hL : LiebLaw ρ) (r : ℕ) (V : Finset Z4) {M : ℝ} (M0 : 0 ≤ M) {x y : Z4} (hx : x ∈ V) (hy : y ∈ V) (far : r < nrm (y - x))
    (hM : ∀ v ∈ V, nrm (v - x) ≤ r + 1 → gV ρ (fl J) V v y ≤ M) : gV ρ (fl J) V x y ≤ Yf ρ J r * M := by
  classical
  set A : Finset V := univ.filter fun a => nrm (a.1 - x) ≤ r with hA
  have mA : ∀ a : V, a ∈ A ↔ nrm (a.1 - x) ≤ r := fun a => by simp [hA]
  set J' : V → V → ℝ≥0 := fun a b => if Spin.nn a.1 b.1 then J else 0 with hJ'
  have eJ : (fun a b : V => (J' a b : ℝ)) = fun a b : V => fl J a b := by ext a b; simp only [hJ', fl]; split_ifs <;> simp
  have g0 := fun a b => Spin.gV_nonneg hρ (K := fl J) fl_nonneg V a b
  have e1 : ∀ a b : V, gV ρ (fl J) V a b = Spin.G ρ (fun a b : V => (J' a b : ℝ)) a b := fun a b => by
    unfold gV; rw [dite_eq_left ⟨a.2, b.2⟩, eJ]
  have xA : (⟨x, hx⟩ : V) ∈ A := (mA _).2 (by rw [sub_self, nrm_zero]; exact Nat.zero_le _)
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
  set F : V → V → ℝ := fun u v => gV ρ (fl J) (zb r) 0 (u.1 - x) * J' u v with hF
  have F0 : ∀ u v, 0 ≤ F u v := fun u v => mul_nonneg (Spin.gV_nonneg hρ fl_nonneg _ _ _) (NNReal.coe_nonneg _)
  have yA : (⟨y, hy⟩ : V) ∉ A := fun h => absurd ((mA _).1 h) (not_le.2 far)
  have far' : gV ρ (fl J) V x y ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, F u v * M := by
    have := hL J' (fun a b => by simp only [hJ']; rw [Spin.nn_symm (x := a.1)]) (fun a => ite_eq_right Spin.nn_ne) A xA yA
    rw [e1 ⟨x, hx⟩ ⟨y, hy⟩]
    refine this.trans (sum_le_sum fun u hu => sum_le_sum fun v _ => ?_)
    rw [← e1]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ins u hu) (NNReal.coe_nonneg _)) (g0 _ _)).trans ?_
    by_cases k : Spin.nn u.1 v.1
    · refine mul_le_mul_of_nonneg_left (hM v.1 v.2 ?_) (F0 u v)
      have n1 := (nn_nrm ((nn_iff _ _).1 ((nn_add (-x) u.1 v.1).2 k))).1
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at n1
      exact n1.trans (Nat.add_le_add_right ((mA u).1 hu) 1)
    · have z : F u v = 0 := by simp only [hF, hJ', k, ite_false, NNReal.coe_zero, mul_zero]
      change F u v * _ ≤ F u v * M
      rw [z, zero_mul, zero_mul]
  refine far'.trans ?_
  simp only [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ M0
  unfold Yf
  have g1 : ∀ v : Z4, 0 ≤ (J : ℝ) * gV ρ (fl J) (zb r) 0 v := fun v => mul_nonneg (NNReal.coe_nonneg _) (Spin.gV_nonneg hρ fl_nonneg _ _ _)
  rw [← sum_product', mul_sum]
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
        simpa only [sub_eq_add_neg] using this) fun q _ _ => g1 (q.1)

lemma Yf_nonneg (hρ : Law ρ) (r : ℕ) : 0 ≤ Yf ρ J r := mul_nonneg (NNReal.coe_nonneg _) (sum_nonneg fun _ _ => Spin.gV_nonneg hρ fl_nonneg _ _ _)

/-- **Exponential decay from `Y_r`.** -/
theorem exp_pt (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ x, SS ρ J x ≠ ∞) (r n : ℕ) {x : Z4} (hx : n * (r + 1) ≤ nrm x) : GJ ρ J x ≤ Yf ρ J r ^ n * GJ ρ J 0 := by
  classical
  have key : ∀ (V : Finset Z4) (n : ℕ), ∀ u ∈ V, ∀ y ∈ V, n * (r + 1) ≤ nrm (y - u) → gV ρ (fl J) V u y ≤ Yf ρ J r ^ n * GJ ρ J 0 := fun V n => by
    induction n with
    | zero => intro u _ y _ _; rw [pow_zero, one_mul]; exact gV_le_S0 hρ fin V u y
    | succ n ih =>
      intro u hu y hy h
      rw [pow_succ', mul_assoc]
      refine lieb_pt hρ hL r V (mul_nonneg (pow_nonneg (Yf_nonneg hρ r) n) ENNReal.toReal_nonneg) hu hy (by rw [add_mul] at h; omega) fun v hv d => ih v hv y hy ?_
      have t := le_nrm_sub (y - u) (v - u)
      rw [sub_sub_sub_cancel_right] at t
      rw [add_mul] at h; omega
  have Y0 : 0 ≤ Yf ρ J r ^ n * GJ ρ J 0 := mul_nonneg (pow_nonneg (Yf_nonneg hρ r) n) ENNReal.toReal_nonneg
  refine ENNReal.toReal_le_of_le_ofReal Y0 (iSup_le fun V => ENNReal.ofReal_le_ofReal ?_)
  refine (Spin.gV_mono hρ fl_nonneg (subset_insert _ _ |>.trans (subset_insert _ _)) x 0 : gV ρ (fl J) V x 0 ≤ gV ρ (fl J) (insert x (insert 0 V)) x 0).trans ?_
  refine key _ n x (by simp) 0 (by simp) ?_
  rwa [nrm_sub_comm, sub_zero]

end RealTime.Gap
