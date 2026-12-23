module

public import DSTriviality.AddBonds
public import DSTriviality.FlatResp

/-!
# A small offset, and the local flat limit

`G` is a two-point function on the lattice with `G ≤ G₀ + G₀ v G` (`Added`), `0 ≤ v(u,w) ≤ s J a² Ω(u) Ω(w)` for `|u-w| ≤ 1` and `v(u,w) = 0` otherwise.

* `resp_small`: (R) holds with a fixed constant if `s S₀` is small.
* `loc_lim`: if (R) holds, `s a² → 0` and `s² a² S₀ → 0`, then `G(x,y)/G₀(x-y) → 1` uniformly for `|x-y| ≤ ℓ`.  No continuity in the coupling is used.
* `S0_low`: `S₀ ≥ c a`, from (C2).
-/

@[expose] public section

open Finset Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Current

open Spin (Om Om_pos)

/-- The bound for the added couplings. -/
noncomputable def vv (J : ℝ≥0) (s a : ℝ) (u w : Z4) : ℝ≥0∞ := if nrm (u - w) ≤ 1 then ENNReal.ofReal (s * (a ^ 2 * J) * (Om a u * Om a w)) else 0

/-- `G ≤ G₀ + G₀ v G`. -/
def Added (G₀ : Z4 → ℝ) (J : ℝ≥0) (s a : ℝ) (G : Z4 → Z4 → ℝ≥0∞) : Prop :=
  ∀ x y, G x y ≤ flat G₀ x y + ∑' u, ∑' w, flat G₀ x u * vv J s a u w * G w y

variable {G₀ : Z4 → ℝ} {J : ℝ≥0} {a s : ℝ} {G : Z4 → Z4 → ℝ≥0∞}

/-- `Ω` at two points. -/
lemma Om_ratio (a : ℝ) (x u : Z4) : Om a x ≤ 8 * (1 + (a * nrm (x - u)) ^ 2) * Om a u := by
  have h := sq_sum_le a (x - u)
  have p : a ^ 2 * ∑ l, (u l : ℝ) ^ 2 ≤ 2 * (a ^ 2 * ∑ l, (x l : ℝ) ^ 2) + 2 * (a ^ 2 * ∑ l, (((x - u) l : ℤ) : ℝ) ^ 2) := by
    have : ∑ l, (u l : ℝ) ^ 2 ≤ 2 * ∑ l, (x l : ℝ) ^ 2 + 2 * ∑ l, (((x - u) l : ℤ) : ℝ) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun l _ => ?_
      rw [Pi.sub_apply]; push_cast
      nlinarith [sq_nonneg (2 * (x l : ℝ) - u l)]
    have := mul_le_mul_of_nonneg_left this (sq_nonneg a)
    linarith
  have X0 : 0 ≤ a ^ 2 * ∑ l, (x l : ℝ) ^ 2 := by positivity
  have U0 : 0 ≤ a ^ 2 * ∑ l, (u l : ℝ) ^ 2 := by positivity
  set X := a ^ 2 * ∑ l, (x l : ℝ) ^ 2
  set U := a ^ 2 * ∑ l, (u l : ℝ) ^ 2
  set D := (a * nrm (x - u)) ^ 2
  have D0 : 0 ≤ D := sq_nonneg _
  change 2 / (1 + X) ≤ 8 * (1 + D) * (2 / (1 + U))
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg X0 D0]

lemma Om_near (ha : 0 < a) (h1 : a ≤ 1) {u w : Z4} (h : nrm (u - w) ≤ 1) : Om a u ≤ 16 * Om a w := by
  have k := Om_ratio a u w
  have n : a * nrm (u - w) ≤ 1 := (mul_le_mul h1 (by exact_mod_cast h) (by positivity) zero_le_one).trans_eq (one_mul 1)
  have n2 : (a * nrm (u - w)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) n
  have := Om_pos a w
  nlinarith

/-- Sums over the neighbours. -/
lemma near_sum (w : Z4) (c : ℝ≥0∞) {f : Z4 → ℝ≥0∞} (h : ∀ u, f u ≤ if nrm (u - w) ≤ 1 then c else 0) : ∑' u, f u ≤ 81 * c := by
  refine (_root_.tsum_le_tsum h).trans ?_
  rw [← (Equiv.addRight w).tsum_eq, tsum_eq_sum (s := zb 1) fun u hu => ?_]
  · refine (sum_le_card_nsmul _ _ c fun u _ => ?_).trans_eq ?_
    · split_ifs; exacts [le_rfl, zero_le]
    · rw [zb_card, nsmul_eq_mul]; norm_num
  · have : ¬ nrm (u + w - w) ≤ 1 := by rw [add_sub_cancel_right]; exact fun h => hu (mem_zb.2 h)
    simp only [Equiv.coe_addRight, this, ite_false]

lemma near_sum' (u : Z4) (c : ℝ≥0∞) {f : Z4 → ℝ≥0∞} (h : ∀ w, f w ≤ if nrm (u - w) ≤ 1 then c else 0) : ∑' w, f w ≤ 81 * c :=
  near_sum u c fun w => by rw [nrm_sub_comm]; exact h w

lemma flat_symm (even : ∀ v, G₀ (-v) = G₀ v) (x y : Z4) : flat G₀ x y = flat G₀ y x := by unfold flat; rw [← even, neg_sub]

lemma om_top (ha : 0 < a) (h1 : a ≤ 1) : ∑' y, (omw a y : ℝ≥0∞) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 40000 / a ^ 4)) ?_
  rw [_root_.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  simp only [omw_enn]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => by have := Om_pos a y; positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_comm]; exact sum_Om ha h1 s

lemma HI_fin (ha : 0 < a) (h1 : a ≤ 1) {B : ℝ} (bd : ∀ x y, G x y ≤ ENNReal.ofReal B) (x : Z4) : HI G a x ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := B)) (om_top ha h1)) ?_
  unfold HI
  rw [← ENNReal.tsum_mul_left]
  exact _root_.tsum_le_tsum fun y => mul_le_mul_left (bd x y) _

/-- **(R) for a small offset**: if (R) holds at `s = 0` with the constant `M`, and `s S₀` is small, it holds with `2M`. -/
theorem resp_small (ha : 0 < a) (h1 : a ≤ 1) (s0 : 0 ≤ s) (even : ∀ v, G₀ (-v) = G₀ v) (sym : ∀ x y, G x y = G y x) {B : ℝ} (bd : ∀ x y, G x y ≤ ENNReal.ofReal B)
    (add : Added G₀ J s a G) {M : ℝ≥0} (R0 : ∀ x, ENNReal.ofReal (a ^ 2 * J) * HI (flat G₀) a x ≤ M * SP J (flat G₀) a * ENNReal.ofReal (Om a x))
    (small : 41472 * (M * (ENNReal.ofReal s * SP J (flat G₀) a)) ≤ 1) (x : Z4) :
    ENNReal.ofReal (a ^ 2 * J) * HI G a x ≤ (2 * M : ℝ≥0) * SP J (flat G₀) a * ENNReal.ofReal (Om a x) := by
  have J0 : (0 : ℝ) ≤ J := J.2
  set S := SP J (flat G₀) a with hS
  set A := ENNReal.ofReal (a ^ 2 * J) with hA
  set q := M * (ENNReal.ofReal s * S) with hq
  -- the sum over the end of the first leg
  have col : ∀ w, ∑' u, HI (flat G₀) a u * vv J s a u w ≤ 20736 * q * omw a w := fun w => by
    refine (near_sum w (256 * q * omw a w) fun u => ?_).trans_eq (by ring)
    unfold vv
    split_ifs with k
    · have o := Om_near ha h1 k
      have pu := Om_pos a u
      have pw := Om_pos a w
      have c : Om a u * Om a w * Om a u ≤ 256 * Om a w ^ 3 := by
        calc _ ≤ (16 * Om a w) * Om a w * (16 * Om a w) := by gcongr
          _ = _ := by ring
      calc _ = ENNReal.ofReal s * ENNReal.ofReal (Om a u * Om a w) * (A * HI (flat G₀) a u) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul s0]; ring
        _ ≤ ENNReal.ofReal s * ENNReal.ofReal (Om a u * Om a w) * (M * S * ENNReal.ofReal (Om a u)) := mul_le_mul_right (R0 u) _
        _ = q * ENNReal.ofReal (Om a u * Om a w * Om a u) := by rw [ENNReal.ofReal_mul (by positivity) (q := Om a u), hq]; ring
        _ ≤ q * ENNReal.ofReal (256 * Om a w ^ 3) := mul_le_mul_right (ENNReal.ofReal_le_ofReal c) _
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), omw_enn, ENNReal.ofReal_ofNat]; ring
    · simp
  have H : HI G a x ≤ HI (flat G₀) a x + 20736 * q * HI G a x := by
    calc HI G a x = ∑' y, G y x * omw a y := tsum_congr fun y => by rw [sym]
      _ ≤ ∑' y, (flat G₀ x y * omw a y + ∑' u, ∑' w, flat G₀ u y * omw a y * (vv J s a u w * G x w)) := by
          refine _root_.tsum_le_tsum fun y => ?_
          refine (mul_le_mul_left (add y x) _).trans_eq ?_
          rw [add_mul, flat_symm even y x, ← ENNReal.tsum_mul_right]
          congr 1
          refine tsum_congr fun u => ?_
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun w => by rw [flat_symm even y u, sym w x]; ring
      _ = HI (flat G₀) a x + ∑' w, (∑' u, HI (flat G₀) a u * vv J s a u w) * G x w := by
          rw [_root_.tsum_add]
          congr 1
          rw [_root_.tsum_comm]
          have : ∀ u, ∑' y, ∑' w, flat G₀ u y * omw a y * (vv J s a u w * G x w) = ∑' w, HI (flat G₀) a u * vv J s a u w * G x w := fun u => by
            rw [_root_.tsum_comm]
            refine tsum_congr fun w => ?_
            rw [ENNReal.tsum_mul_right, mul_assoc]; rfl
          simp only [this]
          rw [_root_.tsum_comm]
          exact tsum_congr fun w => ENNReal.tsum_mul_right
      _ ≤ HI (flat G₀) a x + ∑' w, 20736 * q * (G x w * omw a w) := by
          refine add_le_add le_rfl (_root_.tsum_le_tsum fun w => (mul_le_mul_left (col w) _).trans_eq (by ring))
      _ = _ := by rw [ENNReal.tsum_mul_left]; rfl
  have fin := HI_fin ha h1 bd x
  have H2 : HI G a x ≤ 2 * HI (flat G₀) a x := by
    have h2 : 2 * HI G a x ≤ 2 * HI (flat G₀) a x + HI G a x := by
      calc _ ≤ 2 * (HI (flat G₀) a x + 20736 * q * HI G a x) := mul_le_mul_right H _
        _ = 2 * HI (flat G₀) a x + 41472 * q * HI G a x := by ring
        _ ≤ _ := add_le_add le_rfl ((mul_le_mul_left small _).trans_eq (one_mul _))
    rw [two_mul] at h2
    exact (ENNReal.add_le_add_iff_right fin).1 h2
  calc A * HI G a x ≤ A * (2 * HI (flat G₀) a x) := mul_le_mul_right H2 _
    _ = 2 * (A * HI (flat G₀) a x) := by ring
    _ ≤ 2 * (M * S * ENNReal.ofReal (Om a x)) := mul_le_mul_right (R0 x) _
    _ = _ := by push_cast; ring

/-- `J G₀(v) ≤ C₁/max(1,|v|)²`. -/
lemma C1_mx {C₁ : ℝ} (C1 : ∀ v, v ≠ 0 → J * G₀ v ≤ C₁ / (nrm v : ℝ) ^ 2) (C1' : J * G₀ 0 ≤ C₁) (v : Z4) : J * G₀ v ≤ C₁ * (1 / (mx v : ℝ) ^ 2) := by
  by_cases h : v = 0
  · subst h
    have : mx 0 = 1 := by unfold mx; rw [nrm_zero]; rfl
    rw [this]; simpa using C1'
  · have : mx v = nrm v := max_eq_right (nrm_pos h)
    rw [this, mul_one_div]; exact C1 v h

/-- **The sum over the added couplings**, split at `|x - u| = N`. -/
theorem loc_bound (ha : 0 < a) (h1 : a ≤ 1) (Jp : 0 < J) (s0 : 0 ≤ s) (G0 : ∀ v, 0 < G₀ v) (sym : ∀ x y, G x y = G y x) {B : ℝ} (B0 : 0 ≤ B) (bd : ∀ x y, G x y ≤ ENNReal.ofReal B)
    (add : Added G₀ J s a G) {C₁ : ℝ} (C0 : 0 ≤ C₁) (C1 : ∀ v, v ≠ 0 → J * G₀ v ≤ C₁ / (nrm v : ℝ) ^ 2) (C1' : J * G₀ 0 ≤ C₁) {Sig : ℝ≥0} {S : ℝ≥0∞}
    (R : ∀ x, ENNReal.ofReal (a ^ 2 * J) * HI G a x ≤ Sig * S * ENNReal.ofReal (Om a x)) {N : ℕ} (hN : 1 ≤ N) {ℓ : ℕ} {x y : Z4} (hxy : nrm (x - y) ≤ ℓ) :
    G x y ≤ flat G₀ x y + (ENNReal.ofReal (202500 * B * C₁ * (s * a ^ 2 * (N : ℝ) ^ 2))
      + ENNReal.ofReal (1327104 * (1 + (ℓ : ℝ) ^ 2) * C₁ / J * (s * (1 / (N : ℝ) ^ 2 + a ^ 2))) * (Sig * S)) := by
  classical
  have J0 : (0 : ℝ) < J := Jp
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have Ox := Om_pos a x
  set q := 1 / (N : ℝ) ^ 2 + a ^ 2 with hq
  have q0 : 0 < q := by positivity
  set D := 2048 * C₁ * (s * a ^ 2) * q / Om a x with hD
  have D0 : 0 ≤ D := by positivity
  -- one term
  have term : ∀ u w, flat G₀ x u * vv J s a u w * G w y
      ≤ (if nrm (x - u) ≤ N then ENNReal.ofReal (G₀ (x - u)) else 0) * (if nrm (u - w) ≤ 1 then ENNReal.ofReal (4 * (s * (a ^ 2 * J)) * B) else 0)
        + (if nrm (u - w) ≤ 1 then ENNReal.ofReal D * (G y w * omw a w) else 0) := fun u w => by
    unfold vv
    by_cases k : nrm (u - w) ≤ 1
    · simp only [k, ite_true]
      have pu := Om_pos a u
      have pw := Om_pos a w
      by_cases n : nrm (x - u) ≤ N
      · simp only [n, ite_true]
        refine le_trans ?_ le_self_add
        unfold flat
        rw [mul_assoc]
        refine mul_le_mul_right ?_ _
        rw [ENNReal.ofReal_mul (p := 4 * (s * (a ^ 2 * J))) (by positivity)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (bd w y)
        have o : Om a u * Om a w ≤ 4 := (mul_le_mul (Om_two a u) (Om_two a w) pw.le (by norm_num)).trans_eq (by norm_num)
        calc _ ≤ s * (a ^ 2 * J) * 4 := mul_le_mul_of_nonneg_left o (by positivity)
          _ = _ := by ring
      · refine le_trans ?_ le_add_self
        unfold flat
        rw [← ENNReal.ofReal_mul (G0 _).le, omw_enn, sym w y, mul_comm (G y w), ← mul_assoc (ENNReal.ofReal D), ← ENNReal.ofReal_mul D0]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        -- the far part
        have n' : N < nrm (x - u) := not_le.1 n
        have v0 : x - u ≠ 0 := fun h => by rw [h, nrm_zero] at n'; omega
        set d : ℝ := ((nrm (x - u) : ℕ) : ℝ) with hd
        have dN : (N : ℝ) ≤ d := Nat.cast_le.2 n'.le
        have d0 : 0 < d := N0.trans_le dN
        have g := C1 _ v0
        have r := Om_ratio a x u
        rw [← hd] at r
        have o := Om_near ha h1 k
        have b1 : 1 / d ^ 2 * (1 + (a * d) ^ 2) ≤ q := by
          have : 1 / d ^ 2 * (1 + (a * d) ^ 2) = 1 / d ^ 2 + a ^ 2 := by field_simp
          rw [this, hq]
          have := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ N0.le dN 2)
          linarith
        have b2 : 1 / d ^ 2 * Om a x ≤ 8 * q * Om a u := by
          calc _ ≤ 1 / d ^ 2 * (8 * (1 + (a * d) ^ 2) * Om a u) := mul_le_mul_of_nonneg_left r (by positivity)
            _ = 8 * (1 / d ^ 2 * (1 + (a * d) ^ 2)) * Om a u := by ring
            _ ≤ _ := by gcongr
        have b3 : Om a u * (Om a u * Om a w) ≤ 256 * Om a w ^ 3 := by
          calc _ ≤ (16 * Om a w) * ((16 * Om a w) * Om a w) := by gcongr
            _ = _ := by ring
        rw [hD, div_mul_eq_mul_div, le_div_iff₀ Ox]
        calc G₀ (x - u) * (s * (a ^ 2 * J) * (Om a u * Om a w)) * Om a x = (J * G₀ (x - u)) * (s * a ^ 2) * (Om a u * Om a w) * Om a x := by ring
          _ ≤ (C₁ / d ^ 2) * (s * a ^ 2) * (Om a u * Om a w) * Om a x := by gcongr
          _ = C₁ * (s * a ^ 2) * (Om a u * Om a w) * (1 / d ^ 2 * Om a x) := by ring
          _ ≤ C₁ * (s * a ^ 2) * (Om a u * Om a w) * (8 * q * Om a u) := by gcongr
          _ = 8 * C₁ * (s * a ^ 2) * q * (Om a u * (Om a u * Om a w)) := by ring
          _ ≤ 8 * C₁ * (s * a ^ 2) * q * (256 * Om a w ^ 3) := by gcongr
          _ = _ := by ring
    · simp [k]
  refine (add x y).trans (add_le_add le_rfl ?_)
  refine (_root_.tsum_le_tsum fun u => _root_.tsum_le_tsum fun w => term u w).trans ?_
  simp only [_root_.tsum_add]
  refine add_le_add ?_ ?_
  · -- the near part
    have inner : ∀ u, ∑' w, (if nrm (x - u) ≤ N then ENNReal.ofReal (G₀ (x - u)) else 0) * (if nrm (u - w) ≤ 1 then ENNReal.ofReal (4 * (s * (a ^ 2 * J)) * B) else 0)
        ≤ (if nrm (x - u) ≤ N then ENNReal.ofReal (G₀ (x - u)) else 0) * (81 * ENNReal.ofReal (4 * (s * (a ^ 2 * J)) * B)) := fun u => by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (near_sum' u _ fun w => le_rfl) _
    refine (_root_.tsum_le_tsum inner).trans ?_
    rw [ENNReal.tsum_mul_right]
    have e : ∑' u, (if nrm (x - u) ≤ N then ENNReal.ofReal (G₀ (x - u)) else 0) = ENNReal.ofReal (chiB G₀ N) := by
      rw [← (Equiv.subLeft x).tsum_eq fun u => if nrm (x - u) ≤ N then ENNReal.ofReal (G₀ (x - u)) else 0]
      simp only [Equiv.subLeft_apply, sub_sub_cancel]
      rw [tsum_eq_sum (s := zb N) fun u hu => ite_eq_right (mt mem_zb.2 hu), chiB, ENNReal.ofReal_sum_of_nonneg fun v _ => (G0 v).le]
      exact sum_congr rfl fun v hv => ite_eq_left (mem_zb.1 hv)
    have χ0 : 0 ≤ chiB G₀ N := sum_nonneg fun v _ => (G0 v).le
    have near : J * chiB G₀ N ≤ C₁ * (625 * (N : ℝ) ^ 2) := by
      unfold chiB
      rw [mul_sum]
      refine (sum_le_sum fun v _ => C1_mx C1 C1' v).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_inv N hN) C0
    rw [e, show (81 : ℝ≥0∞) = ENNReal.ofReal 81 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul χ0]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = 324 * B * (s * a ^ 2) * (J * chiB G₀ N) := by ring
      _ ≤ 324 * B * (s * a ^ 2) * (C₁ * (625 * (N : ℝ) ^ 2)) := by gcongr
      _ = _ := by ring
  · -- the far part
    rw [_root_.tsum_comm]
    refine (_root_.tsum_le_tsum fun w => near_sum w (ENNReal.ofReal D * (G y w * omw a w)) fun u => le_rfl).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    change 81 * (ENNReal.ofReal D * HI G a y) ≤ _
    have Oy : Om a y ≤ 8 * (1 + (ℓ : ℝ) ^ 2) * Om a x := by
      refine (Om_ratio a y x).trans ?_
      have n : a * nrm (y - x) ≤ ℓ := by
        rw [nrm_sub_comm]
        have : (nrm (x - y) : ℝ) ≤ ℓ := by exact_mod_cast hxy
        exact (mul_le_mul h1 this (by positivity) zero_le_one).trans_eq (one_mul _)
      have := pow_le_pow_left₀ (by positivity) n 2
      gcongr
    set E := 2048 * C₁ * s * q / (J * Om a x) with hE
    have E0 : 0 ≤ E := by positivity
    have DE : D = E * (a ^ 2 * J) := by rw [hD, hE]; field_simp
    calc _ = 81 * ENNReal.ofReal E * (ENNReal.ofReal (a ^ 2 * J) * HI G a y) := by rw [DE, ENNReal.ofReal_mul E0]; ring
      _ ≤ 81 * ENNReal.ofReal E * (Sig * S * ENNReal.ofReal (Om a y)) := mul_le_mul_right (R y) _
      _ = ENNReal.ofReal (81 * E * Om a y) * (Sig * S) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 81 = 81 by simp]; ring
      _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          calc 81 * E * Om a y ≤ 81 * E * (8 * (1 + (ℓ : ℝ) ^ 2) * Om a x) := by gcongr
            _ = _ := by rw [hE]; field_simp; ring

/-- **`S₀ ≥ c a`**, from (C2). -/
theorem S0_low {c₂ : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (G0 : ∀ v, 0 < G₀ v) (c0 : 0 < c₂) (C2 : ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * G₀ v) :
    ENNReal.ofReal (c₂ * a) ≤ ENNReal.ofReal 2000000 * SP J (flat G₀) a := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (S0_ge_chi (J := J) ha h1 G0)
  obtain ⟨l1, l2, -⟩ := step_in ha h1
  set ℓ := ⌊1 / a⌋₊
  have J0 : (0 : ℝ) ≤ J := J.2
  have ℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast l1
  have cd : ℓ ^ 4 ≤ #((zb ℓ).erase 0) := by
    rw [card_erase_of_mem (mem_zb.2 (by rw [nrm_zero]; omega)), zb_card]
    have : ℓ ^ 4 + 1 ≤ (2 * ℓ + 1) ^ 4 := by
      calc ℓ ^ 4 + 1 ≤ (ℓ + 1) ^ 4 := by ring_nf; omega
        _ ≤ _ := Nat.pow_le_pow_left (by omega) 4
    omega
  have low : c₂ * ℓ ≤ J * chiB G₀ ℓ := by
    unfold chiB
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset 0 _) fun v _ _ => mul_nonneg J0 (G0 v).le)
    refine le_trans ?_ (card_nsmul_le_sum _ _ (c₂ / (ℓ : ℝ) ^ 3) fun v hv => ?_)
    · rw [nsmul_eq_mul]
      calc c₂ * ℓ = (ℓ ^ 4 : ℕ) * (c₂ / (ℓ : ℝ) ^ 3) := by push_cast; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cd) (by positivity)
    · obtain ⟨v0, hv⟩ := mem_erase.1 hv
      have n0 : (0 : ℝ) < nrm v := by exact_mod_cast nrm_pos v0
      have : (nrm v : ℝ) ≤ ℓ := by exact_mod_cast mem_zb.1 hv
      exact (div_le_div_of_nonneg_left c0.le (by positivity) (pow_le_pow_left₀ n0.le this 3)).trans (C2 v v0)
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  calc c₂ * a * (ℓ : ℝ) ^ 2 = c₂ * ℓ * (a * ℓ) := by ring
    _ ≤ c₂ * ℓ * 1 := by gcongr
    _ ≤ _ := by rw [mul_one]; exact low

/-- If `s S₀` is bounded, then `s a² → 0` and `s² a² S₀ → 0`. -/
theorem cond_small {c₂ : ℝ} {a s : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (G0 : ∀ v, 0 < G₀ v) (c0 : 0 < c₂) (C2 : ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * G₀ v)
    (h : ∀ᶠ n in atTop, 0 < a n ∧ 0 ≤ s n ∧ ENNReal.ofReal (s n) * SP J (flat G₀) (a n) ≤ 1) :
    Tendsto (fun n => s n * a n ^ 2) atTop (𝓝 0) ∧ Tendsto (fun n => (s n * a n) ^ 2 * (SP J (flat G₀) (a n)).toReal) atTop (𝓝 0) := by
  set k := 2000000 / c₂ with hk
  have k0 : 0 < k := by positivity
  have key : ∀ᶠ n in atTop, 0 < a n ∧ 0 ≤ s n ∧ s n * a n ≤ k ∧ s n * (SP J (flat G₀) (a n)).toReal ≤ 1 := by
    filter_upwards [h, ha.eventually_le_const zero_lt_one] with n hn a1
    obtain ⟨an, sn, hs⟩ := hn
    have low := mul_le_mul_right (S0_low (J := J) an a1 G0 c0 C2) (ENNReal.ofReal (s n))
    refine ⟨an, sn, ?_, ?_⟩
    · have : ENNReal.ofReal (s n * (c₂ * a n)) ≤ ENNReal.ofReal 2000000 := by
        rw [ENNReal.ofReal_mul sn]
        calc _ ≤ ENNReal.ofReal (s n) * (ENNReal.ofReal 2000000 * SP J (flat G₀) (a n)) := low
          _ = ENNReal.ofReal 2000000 * (ENNReal.ofReal (s n) * SP J (flat G₀) (a n)) := by ring
          _ ≤ ENNReal.ofReal 2000000 * 1 := mul_le_mul_right hs _
          _ = _ := mul_one _
      have := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 this
      rw [hk, le_div_iff₀ c0]; linarith
    · have := ENNReal.toReal_mono ENNReal.one_ne_top hs
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal sn, ENNReal.toReal_one] at this
  have lk : Tendsto (fun n => k * a n) atTop (𝓝 0) := by simpa using ha.const_mul k
  constructor
  · refine squeeze_zero' (key.mono fun n hn => mul_nonneg hn.2.1 (sq_nonneg _)) (key.mono fun n hn => ?_) lk
    calc s n * a n ^ 2 = (s n * a n) * a n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hn.2.2.1 hn.1.le
  · refine squeeze_zero' (key.mono fun n _ => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) (key.mono fun n hn => ?_) lk
    obtain ⟨an, sn, e1, e2⟩ := hn
    calc (s n * a n) ^ 2 * (SP J (flat G₀) (a n)).toReal = (s n * a n) * a n * (s n * (SP J (flat G₀) (a n)).toReal) := by ring
      _ ≤ k * a n * 1 := mul_le_mul (mul_le_mul_of_nonneg_right e1 an.le) e2 (mul_nonneg sn ENNReal.toReal_nonneg) (by positivity)
      _ = _ := mul_one _

/-- The same if `s a → 0`. -/
theorem cond_lim {C₁ : ℝ} {a s : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (G0 : ∀ v, 0 < G₀ v) (C0 : 0 ≤ C₁) (C1 : ∀ v, v ≠ 0 → J * G₀ v ≤ C₁ / (nrm v : ℝ) ^ 2) (C1' : J * G₀ 0 ≤ C₁)
    (h : ∀ᶠ n in atTop, 0 < a n) (sa : Tendsto (fun n => s n * a n) atTop (𝓝 0)) :
    Tendsto (fun n => s n * a n ^ 2) atTop (𝓝 0) ∧ Tendsto (fun n => (s n * a n) ^ 2 * (SP J (flat G₀) (a n)).toReal) atTop (𝓝 0) := by
  constructor
  · have := sa.mul ha
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  · have L : Tendsto (fun n => (s n * a n) ^ 2 * (2400000000 * C₁)) atTop (𝓝 0) := by simpa using (sa.pow 2).mul_const (2400000000 * C₁)
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) ?_ L
    filter_upwards [h, ha.eventually_le_const zero_lt_one] with n an a1
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) (S0_le (J := J) an a1 G0 C0 C1 C1')) (sq_nonneg _)

/-- **The local flat limit from (R)**, without continuity in the coupling. -/
theorem loc_lim {a s : ℕ → ℝ} {G : ℕ → Z4 → Z4 → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0)) (Jp : 0 < J) (G0 : ∀ v, 0 < G₀ v) {B C₁ : ℝ} (B0 : 0 ≤ B) (C0 : 0 ≤ C₁)
    (C1 : ∀ v, v ≠ 0 → J * G₀ v ≤ C₁ / (nrm v : ℝ) ^ 2) (C1' : J * G₀ 0 ≤ C₁) {Sig : ℝ≥0}
    (h : ∀ᶠ n in atTop, 0 < a n ∧ 0 ≤ s n ∧ (∀ x y, G n x y = G n y x) ∧ (∀ x y, G n x y ≤ ENNReal.ofReal B) ∧ Added G₀ J (s n) (a n) (G n) ∧ (∀ x y, flat G₀ x y ≤ G n x y)
      ∧ ∀ x, ENNReal.ofReal (a n ^ 2 * J) * HI (G n) (a n) x ≤ Sig * SP J (flat G₀) (a n) * ENNReal.ofReal (Om (a n) x))
    (sa : Tendsto (fun n => s n * a n ^ 2) atTop (𝓝 0)) (sS : Tendsto (fun n => (s n * a n) ^ 2 * (SP J (flat G₀) (a n)).toReal) atTop (𝓝 0))
    (ℓ : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ x y, nrm (x - y) ≤ ℓ → |(G n x y).toReal / G₀ (x - y) - 1| ≤ δ := by
  have J0 : (0 : ℝ) < J := Jp
  -- the smallest value of `G₀`
  obtain ⟨v₀, -, hv₀⟩ := exists_min_image (zb ℓ) G₀ ⟨0, mem_zb.2 (by rw [nrm_zero]; omega)⟩
  set η := δ * G₀ v₀ with hη
  have η0 : 0 < η := mul_pos hδ (G0 _)
  set c := 202500 * B * C₁ with hc
  have c0 : 0 ≤ c := by positivity
  set ε := η / (2 * (c + 1)) with hε
  have ε0 : 0 < ε := by positivity
  set D := 2400000000 * C₁
  set K := 1327104 * (1 + (ℓ : ℝ) ^ 2) * C₁ / J with hK
  have K0 : 0 ≤ K := by positivity
  have L1 : Tendsto (fun n => s n * a n ^ 2 / ε + a n ^ 2) atTop (𝓝 0) := by simpa using (sa.div_const ε).add (ha.pow 2)
  have L2 : Tendsto (fun n => K * (5 * ((s n * a n) ^ 2 * (SP J (flat G₀) (a n)).toReal / ε + s n * a n ^ 2 * D)) * Sig) atTop (𝓝 0) := by
    simpa using (((sS.div_const ε).add (sa.mul_const D)).const_mul 5 |>.const_mul K).mul_const (Sig : ℝ)
  filter_upwards [h, L1.eventually_le_const zero_lt_one, L2.eventually_le_const (half_pos η0), ha.eventually_le_const zero_lt_one] with n hn q1 e2 a1 x y hxy
  obtain ⟨an, sn, sym, bd, add, griff, R⟩ := hn
  set q := s n * a n ^ 2 / ε + a n ^ 2 with hq
  have q0 : 0 < q := by positivity
  have r0 : 0 < √q := Real.sqrt_pos.2 q0
  have r1 : √q ≤ 1 := Real.sqrt_le_one.2 q1
  obtain ⟨N1, N2, N3⟩ := step_in r0 r1
  set N := ⌊1 / √q⌋₊
  have N0 : (0 : ℝ) < N := by exact_mod_cast N1
  have rr : √q ^ 2 = q := Real.sq_sqrt q0.le
  have u1 : q * (N : ℝ) ^ 2 ≤ 1 := by
    rw [← rr, ← mul_pow]; exact pow_le_one₀ (by positivity) N2
  have u2 : 1 / (N : ℝ) ^ 2 ≤ 4 * q := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 / 2 : ℝ) ^ 2 ≤ (√q * N) ^ 2 := pow_le_pow_left₀ (by norm_num) N3 2
    rw [mul_pow, rr] at this
    linarith
  have sa0 : 0 ≤ s n * a n ^ 2 := by positivity
  have n1 : s n * a n ^ 2 * (N : ℝ) ^ 2 ≤ ε := by
    have : s n * a n ^ 2 / ε * (N : ℝ) ^ 2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (by rw [hq]; linarith [sq_nonneg (a n)]) (by positivity)) u1
    rw [div_mul_eq_mul_div, div_le_iff₀ ε0] at this
    linarith
  have sD := S0_le (J := J) an a1 G0 C0 C1 C1'
  have st := ne_top_of_le_ne_top ENNReal.ofReal_ne_top sD
  set σ := (SP J (flat G₀) (a n)).toReal with hσ
  have σ0 : 0 ≤ σ := ENNReal.toReal_nonneg
  have σD : σ ≤ D := ENNReal.toReal_le_of_le_ofReal (by positivity) sD
  have es : SP J (flat G₀) (a n) = ENNReal.ofReal σ := (ENNReal.ofReal_toReal st).symm
  have b := loc_bound an a1 Jp sn G0 sym B0 bd add C0 C1 C1' R N1 hxy
  have E1 : c * (s n * a n ^ 2 * (N : ℝ) ^ 2) ≤ η / 2 := by
    calc _ ≤ c * ε := mul_le_mul_of_nonneg_left n1 c0
      _ ≤ (c + 1) * ε := by nlinarith
      _ = _ := by rw [hε]; field_simp
  have E2 : K * (s n * (1 / (N : ℝ) ^ 2 + a n ^ 2)) * (Sig * σ) ≤ η / 2 := by
    refine le_trans ?_ e2
    have a5 : 1 / (N : ℝ) ^ 2 + a n ^ 2 ≤ 5 * q := by have : a n ^ 2 ≤ q := le_add_of_nonneg_left (by positivity)
                                                      linarith
    have : s n * (1 / (N : ℝ) ^ 2 + a n ^ 2) * σ ≤ 5 * ((s n * a n) ^ 2 * σ / ε + s n * a n ^ 2 * D) := by
      calc _ ≤ s n * (5 * q) * σ := by gcongr
        _ = 5 * ((s n * a n) ^ 2 * σ / ε + s n * a n ^ 2 * σ) := by rw [hq]; ring
        _ ≤ _ := by gcongr
    have := mul_le_mul_of_nonneg_left this (mul_nonneg K0 (NNReal.coe_nonneg Sig))
    calc _ = K * Sig * (s n * (1 / (N : ℝ) ^ 2 + a n ^ 2) * σ) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have g := G0 (x - y)
  have gm : G₀ v₀ ≤ G₀ (x - y) := hv₀ _ (mem_zb.2 hxy)
  have T : G n x y ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bd x y)
  have up : (G n x y).toReal ≤ G₀ (x - y) + η := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (b.trans ?_)
    rw [es, ← ENNReal.ofReal_coe_nnreal (p := Sig), ← ENNReal.ofReal_mul (NNReal.coe_nonneg Sig), ← ENNReal.ofReal_mul (by positivity), flat,
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (mul_nonneg (NNReal.coe_nonneg Sig) σ0)), ← ENNReal.ofReal_add g.le (add_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (NNReal.coe_nonneg Sig) σ0)))]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  have lo : G₀ (x - y) ≤ (G n x y).toReal := by
    have k := ENNReal.toReal_mono T (griff x y)
    unfold flat at k
    rwa [ENNReal.toReal_ofReal g.le] at k
  have h1 : 1 ≤ (G n x y).toReal / G₀ (x - y) := (one_le_div g).2 lo
  have h2 : (G n x y).toReal / G₀ (x - y) ≤ 1 + δ := (div_le_iff₀ g).2 (up.trans (by rw [hη]; nlinarith))
  rw [abs_of_nonneg (by linarith)]; linarith

end DSTriviality.Current
