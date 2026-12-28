import FixedCoupling.RgCrX5
/-!
# Decay from a set with small flux, and a cube with small flux

`crX_lieb`: the step of Simon and Lieb for sums over a part of the volume.  `crX_decay`: `∑_{y ∈ V, |y| ≥ N} ⟨φ_0 φ_y⟩_V ≤ θ^m χ` if `m (r + 1) ≤ N` and a set in the box of radius `r` has flux `θ`.
`crX_len_cube`: a cube with flux at most `½` and radius `n`, `n² ≤ C δ⁻¹ (1 + |log δ|)⁴`.
-/
open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.GS
open DSTriviality.Spin (Law gV)
variable {ρ : Measure ℝ} {J : ℝ≥0}

open Classical in
/-- **The step of Simon and Lieb** in the volume `V`, for the sum over the sites with the property `P`, which has to exclude the translate of `S`. -/
lemma crX_lieb (hρ : Law ρ) (hL : LiebLaw ρ) {S W : Finset Z4} (S0 : (0 : Z4) ∈ S) (SW : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W)
    (V : Finset Z4) (P : Z4 → Prop) [DecidablePred P] {x : Z4} (hx : x ∈ V) (hP : ∀ y ∈ V, P y → y - x ∉ S) {M : ℝ} (M0 : 0 ≤ M)
    (hM : ∀ v ∈ V, (∃ u ∈ S, Spin.nn u (v - x)) → ∑ y ∈ V with P y, gV ρ (fl J) V v y ≤ M) :
    ∑ y ∈ V with P y, gV ρ (fl J) V x y ≤ Ys ρ J S W * M := by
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
  set F : V → V → ℝ := fun u v => gV ρ (fl J) S 0 (u.1 - x) * J' u v with hF
  have F0 : ∀ u v, 0 ≤ F u v := fun u v => mul_nonneg (Spin.gV_nonneg hρ fl_nonneg _ _ _) (NNReal.coe_nonneg _)
  have co : ∀ v : Z4, ∑ y ∈ V with P y, gV ρ (fl J) V v y = ∑ y : V with P y.1, gV ρ (fl J) V v y.1 := fun v => by
    rw [sum_filter, sum_filter, ← sum_coe_sort V]
  have far : ∑ y : V with P y.1, gV ρ (fl J) V x y.1 ≤ ∑ u ∈ A, ∑ v ∈ Aᶜ, F u v * M := by
    calc _ ≤ ∑ y : V with P y.1, ∑ u ∈ A, ∑ v ∈ Aᶜ, F u v * gV ρ (fl J) V v.1 y.1 := sum_le_sum fun y hy => by
          have := hL J' (fun a b => by simp only [hJ']; rw [Spin.nn_symm (x := a.1)]) (fun a => ite_eq_right Spin.nn_ne) A xA
            (fun h => hP y.1 y.2 (mem_filter.1 hy).2 ((mA y).1 h))
          rw [e1 ⟨x, hx⟩ y]
          refine this.trans (sum_le_sum fun u hu => sum_le_sum fun v _ => ?_)
          rw [← e1]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ins u hu) (NNReal.coe_nonneg _)) (g0 _ _)
      _ = ∑ u ∈ A, ∑ v ∈ Aᶜ, F u v * ∑ y : V with P y.1, gV ρ (fl J) V v.1 y.1 := by
          rw [sum_comm]; refine sum_congr rfl fun u _ => ?_
          rw [sum_comm]; exact sum_congr rfl fun v _ => (mul_sum _ _ _).symm
      _ ≤ _ := sum_le_sum fun u hu => sum_le_sum fun v _ => by
          by_cases k : Spin.nn u.1 v.1
          · refine mul_le_mul_of_nonneg_left ?_ (F0 _ _)
            rw [← co]
            refine hM v.1 v.2 ⟨u.1 - x, (mA u).1 hu, ?_⟩
            have := nn_add (-x) u.1 v.1
            simp only [← sub_eq_add_neg] at this; exact this.2 k
          · have : F u v = 0 := by simp only [hF, hJ']; rw [ite_eq_right k, NNReal.coe_zero, mul_zero]
            rw [this, zero_mul, zero_mul]
  rw [co]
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
        exact mem_product.2 ⟨a1, Finset.mem_sdiff.2 ⟨SW _ a1 _ a3, a2⟩⟩) fun q _ _ => H0 q

lemma crX_row (hρ : Law ρ) (su : ∑' x, SS ρ J x ≠ ∞) (V : Finset Z4) (x : Z4) : ∑ y ∈ V, gV ρ (fl J) V x y ≤ Xi ρ J := by
  classical
  have fin : ∀ x, SS ρ J x ≠ ∞ := fun x => ne_top_of_le_ne_top su (_root_.le_tsum _ x)
  refine (sum_le_sum fun y _ => gV_le_lim hρ fin V x y).trans ?_
  rw [← sum_image (f := fun z => (SS ρ J z).toReal) (g := fun y => x - y) fun a _ b _ h => sub_right_injective h]
  exact Xi_sum su _

open Classical in
/-- **Decay at the scale of a set with flux `θ`.** -/
theorem crX_decay (hρ : Law ρ) (hL : LiebLaw ρ) (su : ∑' x, SS ρ J x ≠ ∞) {S W : Finset Z4} (S0 : (0 : Z4) ∈ S) (SW : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W)
    {r : ℕ} (hS : S ⊆ zb r) (V : Finset Z4) (N m : ℕ) : ∀ x ∈ V, nrm x + m * (r + 1) ≤ N →
      ∑ y ∈ V with N ≤ nrm y, gV ρ (fl J) V x y ≤ Ys ρ J S W ^ m * Xi ρ J := by
  have g0 := fun a b => Spin.gV_nonneg hρ (K := fl J) fl_nonneg V a b
  have Y0 : 0 ≤ Ys ρ J S W := mul_nonneg J.2 (sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs; exacts [Spin.gV_nonneg hρ fl_nonneg _ _ _, le_rfl])
  have X0 : 0 ≤ Xi ρ J := ENNReal.toReal_nonneg
  induction m with
  | zero =>
    intro x _ _
    rw [pow_zero, one_mul]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => g0 _ _).trans (crX_row hρ su V x)
  | succ m ih =>
    intro x hx h
    have e : (m + 1) * (r + 1) = m * (r + 1) + (r + 1) := by ring
    have tri : ∀ y : Z4, nrm y ≤ nrm (y - x) + nrm x := fun y => nrm_le.2 fun i => by
      have a := le_nrm (y - x) i
      have b := le_nrm x i
      rw [Pi.sub_apply] at a
      omega
    have e2 : Ys ρ J S W ^ (m + 1) * Xi ρ J = Ys ρ J S W * (Ys ρ J S W ^ m * Xi ρ J) := by ring
    rw [e2]
    refine crX_lieb (J := J) hρ hL S0 SW V (fun y => N ≤ nrm y) hx (fun y _ hy k => ?_) (mul_nonneg (pow_nonneg Y0 m) X0) fun v hv ⟨u, hu, k⟩ => ih v hv ?_
    · have := mem_zb.1 (hS k)
      have := tri y
      omega
    · have a := mem_zb.1 (hS hu)
      have b := nn_step k
      have := tri v
      omega

end Rg
