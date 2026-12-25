module

public import DSTriviality.UrsCluster
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The truncated two-point function in an imaginary source

`Ph J W` is the generating function of the Ising model on `W` with couplings `J` in the source `i z X_x`, as a power series in `z` whose coefficients are polynomials in the variables `X_x`.
`star`: the truncated two-point function times `Ph²` is a sum of `Ph J Uᶜ ^ 2` with nonnegative weights (Lemma 1 of the erratum of Camia, Jiang and Newman, arXiv:2611.09151).
-/

@[expose] public section

open Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.Urs

open Current (sg)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Constants. -/
noncomputable def kk : ℂ →+* PowerSeries (MvPolynomial V ℂ) := (PowerSeries.C (R := MvPolynomial V ℂ)).comp MvPolynomial.C

lemma kk2 : (kk 2 : PowerSeries (MvPolynomial V ℂ)) = 2 := map_ofNat kk 2

/-- `exp(z p)`. -/
noncomputable def Ex (p : MvPolynomial V ℂ) : PowerSeries (MvPolynomial V ℂ) := PowerSeries.rescale p (PowerSeries.exp (MvPolynomial V ℂ))

lemma Ex_add (p q : MvPolynomial V ℂ) : Ex (p + q) = Ex p * Ex q := (PowerSeries.exp_mul_exp_eq_exp_add p q).symm

/-- The source `i ∑ X σ`. -/
noncomputable def src (W : Finset V) (s : V → ZMod 2) : MvPolynomial V ℂ := ∑ x ∈ W, MvPolynomial.C (Complex.I * (sg (s x) : ℂ)) * MvPolynomial.X x

/-- Sums over the configurations, with the source. -/
noncomputable def br (J : V → V → ℝ) (W : Finset V) (f : (V → ZMod 2) → ℝ) : PowerSeries (MvPolynomial V ℂ) := ∑ s, kk ((f s * wt J W s : ℝ) : ℂ) * Ex (src W s)

/-- The generating function. -/
noncomputable def Ph (J : V → V → ℝ) (W : Finset V) : PowerSeries (MvPolynomial V ℂ) := br J W fun _ => 1

/-! ### Two copies -/

/-- Flip the spins in `T`. -/
def flp (T : Finset V) (s : V → ZMod 2) : V → ZMod 2 := fun x => s x + if x ∈ T then 1 else 0

lemma sg_flp (T : Finset V) (s : V → ZMod 2) (x : V) : sg (flp T s x) = (if x ∈ T then -1 else 1) * sg (s x) := by
  unfold flp
  rw [Current.sg_add, mul_comm]
  congr 1
  split_ifs <;> simp [Current.sg]

lemma flp_bij (s : V → ZMod 2) : Function.Bijective fun T : Finset V => flp T s := by
  have z : ∀ a b : ZMod 2, a ≠ b → a + 1 = b := by decide
  constructor
  · intro T T' h
    ext x
    have := congrFun h x
    simp only [flp, add_right_inj] at this
    by_cases h1 : x ∈ T <;> by_cases h2 : x ∈ T' <;> simp [h1, h2] at this ⊢
  · intro t
    refine ⟨univ.filter fun x => s x ≠ t x, funext fun x => ?_⟩
    simp only [flp, mem_filter, mem_univ, true_and]
    by_cases h : s x = t x
    · simp [h]
    · simp [h, z _ _ h]

lemma pair_sum {R : Type*} [CommRing R] (F : (V → ZMod 2) → (V → ZMod 2) → R) : ∑ s, ∑ t, F s t = ∑ T : Finset V, ∑ s, F s (flp T s) := by
  rw [sum_comm (s := (univ : Finset (Finset V)))]
  exact sum_congr rfl fun s _ => ((flp_bij s).sum_comp fun t => F s t).symm

/-- Twice the couplings. -/
def J2 (J : V → V → ℝ) (x y : V) : ℝ := 2 * J x y

lemma wt_pair (J : V → V → ℝ) (W T : Finset V) (s : V → ZMod 2) : wt J W s * wt J W (flp T s) = wt (J2 J) (W ∩ T) s * wt (J2 J) (W \ T) s := by
  unfold wt
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have a : W ∩ T = W.filter (· ∈ T) := (filter_mem_eq_inter).symm
  have b : W \ T = W.filter (· ∉ T) := by ext; simp
  rw [a, b, ← sum_add_distrib, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [sum_filter]
  by_cases h : x ∈ T
  · simp only [h, not_true, ite_true, ite_false, add_zero, ← sum_add_distrib, sg_flp]
    refine sum_congr rfl fun y _ => ?_
    unfold J2; split_ifs <;> ring
  · simp only [h, not_false_eq_true, ite_true, ite_false, zero_add, ← sum_add_distrib, sg_flp]
    refine sum_congr rfl fun y _ => ?_
    unfold J2; split_ifs <;> ring

lemma src_pair (W T : Finset V) (s : V → ZMod 2) : src W s + src W (flp T s) = src (W \ T) s + src (W \ T) s := by
  have b : W \ T = W.filter (· ∉ T) := by ext; simp
  unfold src
  rw [b, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [sg_flp]
  split_ifs <;> simp

/-- The sum over the spins that are equal in the two copies. -/
noncomputable def Rs (J : V → V → ℝ) (S : Finset V) : PowerSeries (MvPolynomial V ℂ) := ∑ s, kk ((wt (J2 J) S s : ℝ) : ℂ) * Ex (src S s + src S s)

/-- The number of configurations. -/
noncomputable def Nn (V : Type) [Fintype V] [DecidableEq V] : ℝ := ((Fintype.card (V → ZMod 2) : ℕ) : ℝ)

lemma Nn_pos : 0 < Nn V := by unfold Nn; exact_mod_cast Fintype.card_pos

lemma src_dep (S : Finset V) : Dep S (src S) := fun s t e => sum_congr rfl fun x hx => by rw [e x hx]

/-- Two copies with a given set of different spins. -/
lemma two (J : V → V → ℝ) (W T : Finset V) {f : (V → ZMod 2) → ℝ} (hf : Dep T f) :
    kk ((Nn V : ℝ) : ℂ) * ∑ s, kk ((f s * wt J W s * wt J W (flp T s) : ℝ) : ℂ) * (Ex (src W s) * Ex (src W (flp T s))) = kk ((Kk (J2 J) (W ∩ T) f : ℝ) : ℂ) * Rs J (W \ T) := by
  have h := factor (B := T) (f := fun s => (kk ((f s * wt (J2 J) (W ∩ T) s : ℝ) : ℂ) : PowerSeries (MvPolynomial V ℂ))) (g := fun s => kk ((wt (J2 J) (W \ T) s : ℝ) : ℂ) * Ex (src (W \ T) s + src (W \ T) s))
    (fun s t e => by dsimp only; rw [hf s t e, (wt_dep (J2 J) (W ∩ T)).mono inter_subset_right s t e])
    (fun s t e => by
      have k : W \ T ⊆ Tᶜ := fun x hx => mem_compl.2 (mem_sdiff.1 hx).2
      dsimp only; rw [(wt_dep (J2 J) (W \ T)).mono k s t e, (src_dep (W \ T)).mono k s t e])
  have n : (kk ((Nn V : ℝ) : ℂ) : PowerSeries (MvPolynomial V ℂ)) = (Fintype.card (V → ZMod 2) : PowerSeries (MvPolynomial V ℂ)) := by unfold Nn; rw [Complex.ofReal_natCast, map_natCast]
  rw [n]
  refine Eq.trans (congrArg _ (sum_congr rfl fun s _ => ?_)) (h.trans ?_)
  · rw [← Ex_add, src_pair, mul_assoc (f s), wt_pair, ← mul_assoc (f s), Complex.ofReal_mul, map_mul]; ring
  · congr 1
    unfold Kk
    rw [Complex.ofReal_sum, map_sum]

/-- **The square of the generating function.** -/
lemma Ph_sq (J : V → V → ℝ) (W : Finset V) : kk ((Nn V : ℝ) : ℂ) * Ph J W ^ 2 = ∑ T : Finset V, kk ((Kk (J2 J) (W ∩ T) fun _ => 1 : ℝ) : ℂ) * Rs J (W \ T) := by
  simp only [← two J W _ (f := fun _ => 1) (fun _ _ _ => rfl)]
  rw [← mul_sum, sq]
  congr 1
  unfold Ph br
  rw [sum_mul_sum, pair_sum]
  refine sum_congr rfl fun T _ => sum_congr rfl fun s _ => ?_
  simp only [one_mul, Complex.ofReal_mul, map_mul]; ring

/-- **The truncated two-point function**, as a sum over the set of spins that differ. -/
lemma trunc (J : V → V → ℝ) (W : Finset V) (u w : V) : kk ((Nn V : ℝ) : ℂ) * (br J W (fun s => sg (s u) * sg (s w)) * Ph J W - br J W (fun s => sg (s u)) * br J W fun s => sg (s w))
    = ∑ T : Finset V, if u ∈ T ∧ w ∈ T then kk (2 : ℂ) * (kk ((Kk (J2 J) (W ∩ T) fun s => sg (s u) * sg (s w) : ℝ) : ℂ) * Rs J (W \ T)) else 0 := by
  set E : (V → ZMod 2) → PowerSeries (MvPolynomial V ℂ) := fun s => kk ((wt J W s : ℝ) : ℂ) * Ex (src W s) with hE
  have b : ∀ f, br J W f = ∑ s, kk ((f s : ℝ) : ℂ) * E s := fun f => sum_congr rfl fun s _ => by simp only [hE, Complex.ofReal_mul, map_mul]; ring
  have key : kk 2 * (br J W (fun s => sg (s u) * sg (s w)) * Ph J W - br J W (fun s => sg (s u)) * br J W fun s => sg (s w))
      = ∑ s, ∑ t, kk (((sg (s u) - sg (t u)) * (sg (s w) - sg (t w)) : ℝ) : ℂ) * (E s * E t) := by
    have e : ∀ s t, kk (((sg (s u) - sg (t u)) * (sg (s w) - sg (t w)) : ℝ) : ℂ) * (E s * E t) = kk ((sg (s u) * sg (s w) : ℝ) : ℂ) * E s * (kk ((1 : ℝ) : ℂ) * E t) + kk ((1 : ℝ) : ℂ) * E s * (kk ((sg (t u) * sg (t w) : ℝ) : ℂ) * E t)
        - kk ((sg (s u) : ℝ) : ℂ) * E s * (kk ((sg (t w) : ℝ) : ℂ) * E t) - kk ((sg (s w) : ℝ) : ℂ) * E s * (kk ((sg (t u) : ℝ) : ℂ) * E t) := fun s t => by
      push_cast; simp only [map_mul, map_sub, map_one]; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_mul_sum]
    unfold Ph
    rw [b, b, b, b, kk2]; ring
  have two0 : (kk 2 : PowerSeries (MvPolynomial V ℂ)) * kk (1 / 2) = 1 := by rw [← map_mul]; norm_num
  have h2 : kk 2 * (kk ((Nn V : ℝ) : ℂ) * (br J W (fun s => sg (s u) * sg (s w)) * Ph J W - br J W (fun s => sg (s u)) * br J W fun s => sg (s w)))
      = kk 2 * ∑ T : Finset V, if u ∈ T ∧ w ∈ T then kk (2 : ℂ) * (kk ((Kk (J2 J) (W ∩ T) fun s => sg (s u) * sg (s w) : ℝ) : ℂ) * Rs J (W \ T)) else 0 := by
    rw [mul_left_comm, key, pair_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    split_ifs with h
    · have k := two J W T (f := fun s => sg (s u) * sg (s w)) fun s t e => by dsimp only; rw [e u h.1, e w h.2]
      rw [← k]
      suffices q : ∑ s, kk (((sg (s u) - sg (flp T s u)) * (sg (s w) - sg (flp T s w)) : ℝ) : ℂ) * (E s * E (flp T s))
          = kk 2 * (kk 2 * ∑ s, kk ((sg (s u) * sg (s w) * wt J W s * wt J W (flp T s) : ℝ) : ℂ) * (Ex (src W s) * Ex (src W (flp T s)))) by rw [q]; ring
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [sg_flp, sg_flp, ite_eq_left h.1, ite_eq_left h.2]
      simp only [hE]
      have : (((sg (s u) - -1 * sg (s u)) * (sg (s w) - -1 * sg (s w)) : ℝ) : ℂ) = 2 * (2 * ((sg (s u) * sg (s w) : ℝ) : ℂ)) := by push_cast; ring
      rw [this]; simp only [Complex.ofReal_mul, map_mul]; ring
    · rw [mul_zero]
      refine mul_eq_zero_of_right _ (sum_eq_zero fun s _ => ?_)
      rw [sg_flp, sg_flp]
      have : (sg (s u) - (if u ∈ T then -1 else 1) * sg (s u)) * (sg (s w) - (if w ∈ T then -1 else 1) * sg (s w)) = 0 := by
        rcases not_and_or.1 h with h | h
        · rw [ite_eq_right h]; ring
        · rw [ite_eq_right (c := w ∈ T) h]; ring
      rw [this]; simp
  have := congrArg (fun z => kk (1 / 2) * z) h2
  simp only [← mul_assoc, mul_comm (kk (1 / 2)) (kk 2), two0, one_mul] at this
  simpa only [mul_assoc] using this

/-- Sums over all sets, when only the part outside `U` matters. -/
lemma sum_off {R : Type*} [CommRing R] (U : Finset V) {g : Finset V → R} (hg : ∀ T, g (T ∪ U) = g T) : ∑ T : Finset V, g T = 2 ^ U.card * ∑ T ∈ univ.filter (U ⊆ ·), g T := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.filter (U ⊆ ·)) (g := fun T => T ∪ U) fun T _ => by simp, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have hT : U ⊆ T := (mem_filter.1 hT).2
  have e : ∀ S ∈ univ.filter (fun S => S ∪ U = T), g S = g T := fun S hS => by rw [← (mem_filter.1 hS).2, hg]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
  congr 1
  have : (univ.filter fun S => S ∪ U = T).card = U.powerset.card := by
    refine card_nbij' (fun S => S ∩ U) (fun A => (T \ U) ∪ A) (fun S _ => ?_) (fun A hA => ?_) (fun S hS => ?_) fun A hA => ?_
    · simp
    · have hA : A ⊆ U := by simpa using hA
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      rw [union_assoc, union_eq_right.2 hA, sdiff_union_of_subset hT]
    · have hS : S ∪ U = T := by simpa using hS
      dsimp only; rw [← hS]; ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    · have hA : A ⊆ U := by simpa using hA
      ext x; simp only [mem_inter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨h | h, h'⟩ <;> tauto
      · exact fun h => ⟨Or.inr h, hA h⟩
  rw [this, card_powerset]; push_cast; rfl

lemma kk_inj {x : ℝ} (h : x ≠ 0) {a b : PowerSeries (MvPolynomial V ℂ)} (e : kk ((x : ℝ) : ℂ) * a = kk ((x : ℝ) : ℂ) * b) : a = b := by
  have i : (kk ((x⁻¹ : ℝ) : ℂ) : PowerSeries (MvPolynomial V ℂ)) * kk ((x : ℝ) : ℂ) = 1 := by rw [← map_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ h, Complex.ofReal_one, map_one]
  rw [← one_mul a, ← i, mul_assoc, e, ← mul_assoc, i, one_mul]

/-- The sum over the sets that contain `U`. -/
lemma Ph_off (J : V → V → ℝ) (W U : Finset V) : kk ((Nn V : ℝ) : ℂ) * Ph J (W \ U) ^ 2 = kk (((2 : ℝ) ^ U.card : ℝ) : ℂ) * ∑ T ∈ univ.filter (U ⊆ ·), kk ((Kk (J2 J) ((W ∩ T) \ U) fun _ => 1 : ℝ) : ℂ) * Rs J (W \ T) := by
  rw [Ph_sq]
  have e2 : ∀ T : Finset V, (W \ U) ∩ T = (W ∩ T) \ U ∧ (W \ U) \ T = W \ (T ∪ U) := fun T => ⟨by ext; simp only [mem_inter, mem_sdiff]; tauto, by ext; simp only [mem_union, mem_sdiff]; tauto⟩
  simp only [(e2 _).1, (e2 _).2]
  rw [sum_off U (g := fun T => kk ((Kk (J2 J) ((W ∩ T) \ U) fun _ => 1 : ℝ) : ℂ) * Rs J (W \ (T ∪ U))) fun T => by
    have : (W ∩ (T ∪ U)) \ U = (W ∩ T) \ U := by ext; simp only [mem_inter, mem_union, mem_sdiff]; tauto
    rw [this, union_assoc, union_self]]
  have p : (2 : PowerSeries (MvPolynomial V ℂ)) ^ U.card = kk (((2 : ℝ) ^ U.card : ℝ) : ℂ) := by rw [Complex.ofReal_pow, map_pow, Complex.ofReal_ofNat, kk2]
  rw [p]
  refine congrArg _ (sum_congr rfl fun T hT => ?_)
  rw [union_eq_left.2 (mem_filter.1 hT).2]

/-- **Lemma 1 of the erratum.** -/
theorem star {J : V → V → ℝ} (J0 : ∀ x y, 0 ≤ J x y) {W : Finset V} {u w : V} (hu : u ∈ W) (hw : w ∈ W) : ∃ c : Finset V → ℝ, (∀ U, 0 ≤ c U) ∧
    br J W (fun s => sg (s u) * sg (s w)) * Ph J W - br J W (fun s => sg (s u)) * br J W (fun s => sg (s w)) = ∑ U : Finset V, kk ((c U : ℝ) : ℂ) * Ph J (W \ U) ^ 2 := by
  have J0' : ∀ x y, 0 ≤ J2 J x y := fun x y => mul_nonneg zero_le_two (J0 x y)
  obtain ⟨κ, k0, k1, k2⟩ := cluster _ {u, w} rfl (J2 J) J0' (fun s => sg (s u) * sg (s w)) ((Cn.coord (by simp)).mul (Cn.coord (by simp)))
  set κ' : Finset V → ℝ := fun U => if U ⊆ W then κ U else 0 with hκ'
  have k0' : ∀ U, 0 ≤ κ' U := fun U => by simp only [hκ']; split_ifs <;> [exact k0 U; exact le_rfl]
  refine ⟨fun U => 2 * κ' U / 2 ^ U.card, fun U => by have := k0' U; positivity, ?_⟩
  refine kk_inj (Nn_pos (V := V)).ne' ?_
  rw [trunc, mul_sum]
  -- the clusters
  have e1 : ∀ T : Finset V, (if u ∈ T ∧ w ∈ T then kk (2 : ℂ) * (kk ((Kk (J2 J) (W ∩ T) fun s => sg (s u) * sg (s w) : ℝ) : ℂ) * Rs J (W \ T)) else 0)
      = ∑ U : Finset V, if U ⊆ T then kk ((2 * κ' U : ℝ) : ℂ) * (kk ((Kk (J2 J) ((W ∩ T) \ U) fun _ => 1 : ℝ) : ℂ) * Rs J (W \ T)) else 0 := fun T => by
    split_ifs with h
    · rw [k2 (W ∩ T) (by intro x hx; rcases mem_insert.1 hx with h' | h'; exacts [h' ▸ mem_inter.2 ⟨hu, h.1⟩, mem_singleton.1 h' ▸ mem_inter.2 ⟨hw, h.2⟩]), Complex.ofReal_sum, map_sum, sum_mul, mul_sum, ← sum_filter]
      have : (univ.filter fun U => U ⊆ T) = T.powerset := by ext; simp
      rw [this, ← sum_subset (powerset_mono.2 inter_subset_right : (W ∩ T).powerset ⊆ T.powerset) fun U hU hU' => by
        have : ¬ U ⊆ W := fun k => hU' (mem_powerset.2 (subset_inter k (mem_powerset.1 hU)))
        simp only [hκ', this, ite_false, mul_zero, Complex.ofReal_zero, map_zero, zero_mul]]
      refine sum_congr rfl fun U hU => ?_
      have : κ' U = κ U := by simp only [hκ', (mem_powerset.1 hU).trans inter_subset_left, ite_true]
      rw [this]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, map_mul, map_mul, Complex.ofReal_ofNat]; ring
    · symm
      refine sum_eq_zero fun U _ => ?_
      split_ifs with h'
      · by_cases z : κ' U = 0
        · rw [z, mul_zero, Complex.ofReal_zero, map_zero, zero_mul]
        · have := (k1 U fun z' => z (by simp only [hκ', z', ite_self])).trans h'
          exact (h ⟨this (by simp), this (by simp)⟩).elim
      · rfl
  rw [sum_congr rfl fun T _ => e1 T, sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [mul_left_comm, Ph_off, ← sum_filter, ← mul_sum, ← mul_assoc, ← map_mul, ← Complex.ofReal_mul, div_mul_cancel₀ _ (by positivity)]

end DSTriviality.Urs
