module

public import DSTriviality.HalfSum
public import DSTriviality.SphereCrit
public import DSTriviality.DCPSet

/-!
# The estimate for the lower bound

`Low S J c C` collects bounds for the two-point function `S` of the flat model: monotonicity, the sliding-scale bound and `J ∑_{|v| ≤ r} S(v) ≤ C r²`.
`est`: in a cube `Q` of size `m` at height at least `2h`, with `m ≤ h/K`, the correction for the image and for the mass are at most half of `∑_{x,y ∈ Q} S(x - y)`.
The constant `K` depends on `c`, `C` and the bound `T` of the mass only.
-/

@[expose] public section

open Finset
open scoped NNReal

namespace DSTriviality.Flat

open Current

/-- What is needed from the flat model. -/
structure Low (S : Z4 → ℝ) (J c C : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ S x
  mono : ∀ x y : Z4, (∀ i, |x i| ≤ |y i|) → S y ≤ S x
  four : Mono4 S
  slide : Slide S c
  J0 : 0 ≤ J
  chi : ∀ r : ℕ, 1 ≤ r → J * chiB S r ≤ C * (r : ℝ) ^ 2

/-- The cube of radius `2m` with centre `q`. -/
def QQ (q : Z4) (m : ℕ) : Finset Z4 := (zb (2 * m)).image fun z => q + z

lemma mem_QQ {q x : Z4} {m : ℕ} : x ∈ QQ q m ↔ nrm (x - q) ≤ 2 * m := by
  unfold QQ
  rw [mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩; rw [add_sub_cancel_left]; exact mem_zb.1 hz
  · intro h; exact ⟨x - q, mem_zb.2 h, add_sub_cancel _ _⟩

lemma QQ_card (q : Z4) (m : ℕ) : (QQ q m).card = (4 * m + 1) ^ 4 := by
  unfold QQ; rw [card_image_of_injective _ (add_right_injective q), zb_card]; congr 1; ring

variable {S : Z4 → ℝ} {J c C : ℝ} (H : Low S J c C)
include H

lemma Low.symm (x y : Z4) : S (x - y) = S (y - x) :=
  le_antisymm (H.mono _ _ fun i => by rw [Pi.sub_apply, Pi.sub_apply, abs_sub_comm]) (H.mono _ _ fun i => by rw [Pi.sub_apply, Pi.sub_apply, abs_sub_comm])

lemma Low.chi0 (r : ℕ) : 0 ≤ chiB S r := sum_nonneg fun _ _ => H.nonneg _

lemma Low.up {m r : ℕ} (hm : 1 ≤ m) (h : m ≤ r) : (m : ℝ) ^ 2 * chiB S r ≤ c * (r : ℝ) ^ 2 * chiB S m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have r0 : (0 : ℝ) < r := by exact_mod_cast hm.trans h
  have := H.slide m r hm h
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)] at this
  linarith

/-- Decay at large distance. -/
lemma Low.far {m r : ℕ} (hm : 1 ≤ m) (h : m ≤ r) {v : Z4} (hv : 4 * r ≤ nrm v) : 4 * (m : ℝ) ^ 2 * (2 * r + 1) ^ 2 * S v ≤ c * chiB S m := by
  have a : (2 * r + 1 : ℝ) ^ 4 * S v ≤ chiB S r := by
    have : ∑ _u ∈ zb r, S v ≤ chiB S r := sum_le_sum fun u hu => H.four u v ((Nat.mul_le_mul_left 4 (mem_zb.1 hu)).trans hv)
    rw [sum_const, zb_card, nsmul_eq_mul] at this
    exact_mod_cast this
  have b := H.up hm h
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have r0 : (0 : ℝ) < 2 * r + 1 := by positivity
  have cb : 0 ≤ c * chiB S m := by
    have r1 : (0 : ℝ) < r := by exact_mod_cast hm.trans h
    have : 0 ≤ (r : ℝ) ^ 2 * (c * chiB S m) := by
      have := (mul_nonneg (sq_nonneg (m : ℝ)) (H.chi0 r)).trans b; linarith
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have d : (2 * r + 1 : ℝ) ^ 2 * (4 * (m : ℝ) ^ 2 * (2 * r + 1) ^ 2 * S v) ≤ (2 * r + 1 : ℝ) ^ 2 * (c * chiB S m) := by
    have a' := mul_le_mul_of_nonneg_left a (sq_nonneg (m : ℝ))
    have k : (4 * r ^ 2 : ℝ) * (c * chiB S m) ≤ (2 * r + 1 : ℝ) ^ 2 * (c * chiB S m) := mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) cb
    nlinarith
  exact le_of_mul_le_mul_left d (by positivity)

/-- The potential of the cube. -/
lemma Low.pot (c1 : 1 ≤ c) {m : ℕ} (hm : 1 ≤ m) (q u : Z4) : max (nrm (u - q) : ℝ) m ^ 2 * ∑ x ∈ QQ q m, S (x - u) ≤ 10000 * c * (m : ℝ) ^ 2 * chiB S m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have b0 := H.chi0 m
  have cb0 : 0 ≤ c * chiB S m := mul_nonneg (by linarith) b0
  have r0 : 0 ≤ ∑ x ∈ QQ q m, S (x - u) := sum_nonneg fun _ _ => H.nonneg _
  rcases le_or_gt (nrm (u - q)) (8 * m) with h | h
  · have a : ∑ x ∈ QQ q m, S (x - u) ≤ chiB S (10 * m) := by
      rw [← sum_image (s := QQ q m) (g := fun x => x - u) (f := S) fun x _ y _ h => by simpa using h]
      refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => H.nonneg _
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      have := nrm_sub_le (x - q) (u - q)
      rw [sub_sub_sub_cancel_right] at this
      have := mem_QQ.1 hx
      exact mem_zb.2 (by omega)
    have b := H.up hm (r := 10 * m) (by omega)
    push_cast at b
    have b' : chiB S (10 * m) ≤ 100 * (c * chiB S m) := by
      refine le_of_mul_le_mul_left (b.trans (le_of_eq ?_)) (by positivity : (0 : ℝ) < m ^ 2); ring
    have k : max (nrm (u - q) : ℝ) m ≤ 8 * m := max_le (by exact_mod_cast h) (by linarith)
    have k0 : 0 ≤ max (nrm (u - q) : ℝ) m := m0.le.trans (le_max_right _ _)
    calc _ ≤ (8 * (m : ℝ)) ^ 2 * (100 * (c * chiB S m)) := mul_le_mul (pow_le_pow_left₀ k0 k 2) (a.trans b') r0 (by positivity)
      _ = 6400 * (m : ℝ) ^ 2 * (c * chiB S m) := by ring
      _ ≤ 10000 * (m : ℝ) ^ 2 * (c * chiB S m) := by gcongr; norm_num
      _ = _ := by ring
  · set d := nrm (u - q) with hd
    set r := d / 8 with hr
    have mr : m ≤ r := by omega
    have dr : (d : ℝ) ≤ 8 * (2 * r + 1) := by
      have : d ≤ 8 * (2 * r + 1) := by omega
      exact_mod_cast this
    have pt : ∀ x ∈ QQ q m, 4 * (m : ℝ) ^ 2 * (2 * r + 1) ^ 2 * S (x - u) ≤ c * chiB S m := fun x hx => H.far hm mr (by
      have := le_nrm_sub (u - q) (x - q)
      rw [sub_sub_sub_cancel_right] at this
      have := mem_QQ.1 hx
      have e : nrm (x - u) = nrm (u - x) := by unfold nrm; congr 1; ext i; rw [Pi.sub_apply, Pi.sub_apply]; omega
      omega)
    have s := sum_le_card_nsmul _ _ _ pt
    rw [← mul_sum, QQ_card, nsmul_eq_mul] at s
    push_cast at s
    have mx : max (d : ℝ) m = d := max_eq_left (by exact_mod_cast (by omega : m ≤ d))
    rw [mx]
    set P := ∑ x ∈ QQ q m, S (x - u)
    have t : (4 * m + 1 : ℝ) ^ 4 ≤ 625 * (m : ℝ) ^ 4 := by
      calc (4 * m + 1 : ℝ) ^ 4 ≤ (5 * m) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        _ = _ := by ring
    have dd : (d : ℝ) ^ 2 ≤ 64 * (2 * r + 1) ^ 2 := by
      calc (d : ℝ) ^ 2 ≤ (8 * (2 * r + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) dr 2
        _ = _ := by ring
    have f : (4 * (m : ℝ) ^ 2) * ((d : ℝ) ^ 2 * P) ≤ (4 * (m : ℝ) ^ 2) * (10000 * c * (m : ℝ) ^ 2 * chiB S m) := by
      calc _ ≤ (4 * (m : ℝ) ^ 2) * (64 * (2 * r + 1) ^ 2 * P) := by gcongr
        _ = 64 * (4 * (m : ℝ) ^ 2 * (2 * r + 1) ^ 2 * P) := by ring
        _ ≤ 64 * (625 * (m : ℝ) ^ 4 * (c * chiB S m)) := by
          refine mul_le_mul_of_nonneg_left (s.trans (mul_le_mul_of_nonneg_right t cb0)) (by norm_num)
        _ = _ := by ring
    exact le_of_mul_le_mul_left f (by positivity)

/-- The main term. -/
lemma Low.main {m : ℕ} (hm : 1 ≤ m) (q : Z4) : 16 * (m : ℝ) ^ 4 * chiB S m ≤ ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, S (x - y) := by
  rw [sum_comm]
  have s : (zb m).image (fun z => q + z) ⊆ QQ q m := image_subset_image fun z hz => mem_zb.2 ((mem_zb.1 hz).trans (by omega))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg s fun _ _ _ => sum_nonneg fun _ _ => H.nonneg _)
  have k : ∀ y ∈ (zb m).image (fun z => q + z), chiB S m ≤ ∑ x ∈ QQ q m, S (x - y) := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    have i : (zb m).image (fun v => q + z + v) ⊆ QQ q m := fun x hx => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      rw [mem_QQ]
      refine nrm_le.2 fun i => ?_
      have := le_nrm z i
      have := le_nrm v i
      have := mem_zb.1 hz
      have := mem_zb.1 hv
      simp only [Pi.sub_apply, Pi.add_apply]; omega
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg i fun _ _ _ => H.nonneg _)
    rw [sum_image fun a _ b _ h => by simpa using h]
    simp only [add_sub_cancel_left]; rfl
  refine le_trans ?_ (card_nsmul_le_sum _ _ _ k)
  rw [card_image_of_injective _ (add_right_injective q), zb_card, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (H.chi0 m)
  push_cast
  calc 16 * (m : ℝ) ^ 4 = (2 * m) ^ 4 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 4

/-- The image term. -/
lemma Low.image (c1 : 1 ≤ c) {m h : ℕ} (hm : 1 ≤ m) (h8 : 8 * m ≤ h) (hc : 400000 * c * (m : ℝ) ^ 2 ≤ (h : ℝ) ^ 2) {q : Z4} (hq : 2 * (h : ℤ) ≤ q 3) :
    ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, S (x - rth (-h) (3, false) y) ≤ 4 * (m : ℝ) ^ 4 * chiB S m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have b0 := H.chi0 m
  have cb0 : 0 ≤ c * chiB S m := mul_nonneg (by linarith) b0
  set r := h / 4 with hr
  have pt : ∀ x ∈ QQ q m, ∀ y ∈ QQ q m, 4 * (m : ℝ) ^ 2 * (2 * r + 1) ^ 2 * S (x - rth (-h) (3, false) y) ≤ c * chiB S m := fun x hx y hy => H.far hm (by omega) (by
    have a := le_nrm (x - rth (-h) (3, false) y) 3
    have b := (le_nrm (x - q) 3).trans (mem_QQ.1 hx)
    have d := (le_nrm (y - q) 3).trans (mem_QQ.1 hy)
    have e : (rth (-h) (3, false) y) 3 = 2 * h - y 3 := by simp [rth, sgq, Spin.refl]
    rw [Pi.sub_apply] at a b d
    rw [e] at a
    omega)
  have s := sum_le_card_nsmul _ _ _ fun x hx => sum_le_card_nsmul _ _ _ (pt x hx)
  simp only [← mul_sum, QQ_card, nsmul_eq_mul] at s
  push_cast at s
  set P := ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, S (x - rth (-h) (3, false) y)
  have P0 : 0 ≤ P := sum_nonneg fun _ _ => sum_nonneg fun _ _ => H.nonneg _
  have hr' : (h : ℝ) ^ 2 ≤ 4 * (4 * (2 * r + 1) ^ 2) := by
    have : (h : ℝ) ≤ 4 * (2 * r + 1) := by exact_mod_cast (by omega : h ≤ 4 * (2 * r + 1))
    calc (h : ℝ) ^ 2 ≤ (4 * (2 * r + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by ring
  have t : (4 * m + 1 : ℝ) ^ 4 ≤ 625 * (m : ℝ) ^ 4 := by
    calc (4 * m + 1 : ℝ) ^ 4 ≤ (5 * m) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = _ := by ring
  have h0 : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have f : ((m : ℝ) ^ 2 * h ^ 2) * P ≤ ((m : ℝ) ^ 2 * h ^ 2) * (4 * (m : ℝ) ^ 4 * chiB S m) := by
    calc _ ≤ (m : ℝ) ^ 2 * (4 * (4 * (2 * r + 1) ^ 2)) * P := by gcongr
      _ = 4 * (4 * (m : ℝ) ^ 2 * (2 * r + 1) ^ 2 * P) := by ring
      _ ≤ 4 * ((4 * m + 1 : ℝ) ^ 4 * ((4 * m + 1 : ℝ) ^ 4 * (c * chiB S m))) := mul_le_mul_of_nonneg_left s (by norm_num)
      _ ≤ 4 * ((625 * (m : ℝ) ^ 4) * ((625 * (m : ℝ) ^ 4) * (c * chiB S m))) := by gcongr
      _ = 4 * (390625 * c * (m : ℝ) ^ 2 * ((m : ℝ) ^ 6 * chiB S m)) := by ring
      _ ≤ 4 * (400000 * c * (m : ℝ) ^ 2 * ((m : ℝ) ^ 6 * chiB S m)) := by gcongr; norm_num
      _ ≤ 4 * ((h : ℝ) ^ 2 * ((m : ℝ) ^ 6 * chiB S m)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left f (by positivity)

/-- The mass term. -/
lemma Low.mass (c1 : 1 ≤ c) {T : ℝ} (hT : 0 ≤ T) {m h : ℕ} (hm : 1 ≤ m) (hh : 1 ≤ h) (hc : 6000000000000 * c ^ 2 * C * T * m ≤ h) (q : Z4) {D : Z4 → Z4 → ℝ} {W : Finset Z4} (hW : ∀ u ∈ W, (h : ℤ) < u 3)
    (hD : ∀ u ∈ W, ∀ v ∈ W, D u v ≤ if nrm (u - v) ≤ 1 then J * T / ((u 3 : ℝ) * v 3) else 0) :
    ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, ∑ u ∈ W, ∑ v ∈ W, S (x - u) * D u v * S (v - y) ≤ 4 * (m : ℝ) ^ 4 * chiB S m := by
  classical
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : (0 : ℝ) < h := by exact_mod_cast hh
  have b0 := H.chi0 m
  have J0 := H.J0
  have pos : ∀ u ∈ W, (0 : ℝ) < u 3 := fun u hu => by
    have := hW u hu
    exact_mod_cast (by omega : (0 : ℤ) < u 3)
  set R : Z4 → ℝ := fun u => ∑ x ∈ QQ q m, S (x - u) with hR
  have R0 : ∀ u, 0 ≤ R u := fun u => sum_nonneg fun _ _ => H.nonneg _
  set p : Z4 → ℝ := fun u => R u / u 3 with hp
  set M : Z4 → ℝ := fun u => max (nrm (u - q) : ℝ) m with hM
  have M0 : ∀ u, 0 < M u := fun u => m0.trans_le (le_max_right _ _)
  set A := 10000 * c * (m : ℝ) ^ 2 * chiB S m with hA
  have e1 : ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, ∑ u ∈ W, ∑ v ∈ W, S (x - u) * D u v * S (v - y) = ∑ u ∈ W, ∑ v ∈ W, R u * D u v * R v := by
    calc _ = ∑ x ∈ QQ q m, ∑ u ∈ W, ∑ v ∈ W, S (x - u) * D u v * R v := sum_congr rfl fun x _ => by
          rw [sum_comm]
          refine sum_congr rfl fun u _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [← mul_sum]; congr 1
          exact sum_congr rfl fun y _ => H.symm v y
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun u _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_mul, ← sum_mul]
  have cnt : ∀ u, ∑ v ∈ W, (if nrm (u - v) ≤ 1 then (1 : ℝ) else 0) ≤ 81 := fun u => by
    rw [sum_boole]
    have : (W.filter fun v => nrm (u - v) ≤ 1).card ≤ (zb 1).card :=
      card_le_card_of_injOn (fun v => u - v) (fun v hv => mem_zb.2 (mem_filter.1 hv).2) fun a _ b _ h => by simpa using h
    rw [zb_card] at this
    exact_mod_cast this
  have e2 : ∑ u ∈ W, ∑ v ∈ W, R u * D u v * R v ≤ J * T * (81 * ∑ u ∈ W, p u ^ 2) := by
    calc _ ≤ ∑ u ∈ W, ∑ v ∈ W, J * T * ((p u ^ 2 + p v ^ 2) / 2 * if nrm (u - v) ≤ 1 then (1 : ℝ) else 0) := sum_le_sum fun u hu => sum_le_sum fun v hv => by
          have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD u hu v hv) (R0 u)) (R0 v)
          refine a.trans ?_
          have pu := pos u hu
          have pv := pos v hv
          split_ifs
          · have : R u * (J * T / ((u 3 : ℝ) * v 3)) * R v = J * T * (p u * p v) := by rw [hp]; field_simp
            rw [this, mul_one]
            exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p u - p v)]) (mul_nonneg J0 hT)
          · simp
      _ = J * T * ((∑ u ∈ W, p u ^ 2 * ∑ v ∈ W, (if nrm (u - v) ≤ 1 then (1 : ℝ) else 0)) / 2 + (∑ v ∈ W, p v ^ 2 * ∑ u ∈ W, (if nrm (u - v) ≤ 1 then (1 : ℝ) else 0)) / 2) := by
          simp only [← mul_sum]
          congr 1
          have : ∀ u v, (p u ^ 2 + p v ^ 2) / 2 * (if nrm (u - v) ≤ 1 then (1 : ℝ) else 0) = p u ^ 2 * (if nrm (u - v) ≤ 1 then (1 : ℝ) else 0) / 2 + p v ^ 2 * (if nrm (u - v) ≤ 1 then (1 : ℝ) else 0) / 2 := fun u v => by ring
          simp only [this, sum_add_distrib, ← sum_div, ← mul_sum]
          congr 2
          rw [sum_comm]
          exact sum_congr rfl fun v _ => by rw [mul_sum]
      _ ≤ J * T * ((∑ u ∈ W, p u ^ 2 * 81) / 2 + (∑ v ∈ W, p v ^ 2 * 81) / 2) := by
          have cnt' : ∀ v, ∑ u ∈ W, (if nrm (u - v) ≤ 1 then (1 : ℝ) else 0) ≤ 81 := fun v => by
            refine le_trans (le_of_eq (sum_congr rfl fun u _ => ?_)) (cnt v)
            have : nrm (u - v) = nrm (v - u) := by unfold nrm; congr 1; ext i; rw [Pi.sub_apply, Pi.sub_apply]; omega
            rw [this]
          have JT := mul_nonneg J0 hT
          gcongr with u _ v _
          · exact cnt u
          · exact cnt' v
      _ = _ := by rw [← sum_mul]; ring
  have e3 : ∑ u ∈ W, p u ^ 2 ≤ A ^ 2 * (729 / (m * h)) := by
    have := Half.half_sum hm hh W hW q (D := M) (fun u i => by
      refine le_trans ?_ (le_max_left _ _)
      have := le_nrm (u - q) i
      rw [Pi.sub_apply] at this
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast this) fun u => le_max_right _ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (sq_nonneg A))
    rw [mul_sum]
    refine sum_le_sum fun u hu => ?_
    have pu := pos u hu
    have k := H.pot c1 hm q u
    change M u ^ 2 * R u ≤ A at k
    have Mu := M0 u
    have k2 : (M u ^ 2 * R u) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (R0 u)) k 2
    calc p u ^ 2 = (M u ^ 2 * R u) ^ 2 * (M u ^ 4 * (u 3 : ℝ) ^ 2)⁻¹ := by rw [hp]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right k2 (by positivity)
  rw [e1]
  have ch := H.chi m hm
  have c0 : 0 ≤ c := by linarith
  calc _ ≤ J * T * (81 * (A ^ 2 * (729 / (m * h)))) := e2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 (by norm_num)) (mul_nonneg J0 hT))
    _ = (J * chiB S m) * (5904900000000 * c ^ 2 * T * (m : ℝ) ^ 3 * chiB S m / h) := by rw [hA]; field_simp; ring
    _ ≤ (C * (m : ℝ) ^ 2) * (5904900000000 * c ^ 2 * T * (m : ℝ) ^ 3 * chiB S m / h) := mul_le_mul_of_nonneg_right ch (by positivity)
    _ = (5904900000000 * c ^ 2 * C * T * m) * ((m : ℝ) ^ 4 * chiB S m / h) := by ring
    _ ≤ h * ((m : ℝ) ^ 4 * chiB S m / h) := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hc) (by positivity)
        have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((mul_nonneg J0 b0).trans ch) (by positivity)
        gcongr; norm_num
    _ = (m : ℝ) ^ 4 * chiB S m := by field_simp
    _ ≤ _ := by have : 0 ≤ (m : ℝ) ^ 4 * chiB S m := by positivity
                linarith

omit H in
/-- **The estimate.** -/
theorem est (c1 : 1 ≤ c) {T : ℝ} (hT : 0 ≤ T) : ∃ K : ℕ, 8 ≤ K ∧ ∀ {S : Z4 → ℝ} {J : ℝ}, Low S J c C → ∀ {m h : ℕ}, 1 ≤ m → K * m ≤ h → ∀ {q : Z4}, 2 * (h : ℤ) ≤ q 3 →
    16 * (m : ℝ) ^ 4 * chiB S m ≤ ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, S (x - y) ∧
    ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, S (x - rth (-h) (3, false) y) ≤ 4 * (m : ℝ) ^ 4 * chiB S m ∧
    ∀ {D : Z4 → Z4 → ℝ} {W : Finset Z4}, (∀ u ∈ W, (h : ℤ) < u 3) → (∀ u ∈ W, ∀ v ∈ W, D u v ≤ if nrm (u - v) ≤ 1 then J * T / ((u 3 : ℝ) * v 3) else 0) →
      ∑ x ∈ QQ q m, ∑ y ∈ QQ q m, ∑ u ∈ W, ∑ v ∈ W, S (x - u) * D u v * S (v - y) ≤ 4 * (m : ℝ) ^ 4 * chiB S m := by
  obtain ⟨K₁, h1⟩ := exists_nat_ge (400000 * c)
  obtain ⟨K₂, h2⟩ := exists_nat_ge (6000000000000 * c ^ 2 * C * T)
  refine ⟨8 + K₁ + K₂, by omega, fun {S J} H {m h} hm hK {q} hq => ⟨H.main hm q, H.image c1 hm ?_ ?_ hq, fun hW hD => H.mass c1 hT hm ?_ ?_ q hW hD⟩⟩
  · exact (Nat.mul_le_mul_right m (by omega)).trans hK
  · have a : (K₁ + 1 : ℝ) * m ≤ h := by exact_mod_cast (Nat.mul_le_mul_right m (by omega : K₁ + 1 ≤ 8 + K₁ + K₂)).trans hK
    have b := pow_le_pow_left₀ (by positivity) a 2
    refine le_trans ?_ b
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [(Nat.cast_nonneg K₁ : (0 : ℝ) ≤ K₁)]
  · exact hm.trans ((Nat.le_mul_of_pos_left m (by omega)).trans hK)
  · have a : (K₂ : ℝ) * m ≤ h := by exact_mod_cast (Nat.mul_le_mul_right m (by omega : K₂ ≤ 8 + K₁ + K₂)).trans hK
    exact (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg m)).trans a

end DSTriviality.Flat
