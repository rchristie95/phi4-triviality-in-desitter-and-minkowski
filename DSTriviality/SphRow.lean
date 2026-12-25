module

public import DSTriviality.SphSum
public import DSTriviality.CmpGap
public import DSTriviality.LayerSum

/-!
# Row sums of the propagator on the sphere

`up_far`: far out the two-point function summed against the source of `W` is at most `(1 + η) W`.  `low_far`: the propagator on the sphere is bounded below, with a constant that does not depend on the ball.  Both need only `(l/J_c²) log^{3/2} → 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm nrm_sub_comm le_nrm_sub nrm_sub_le nrm_pos nrm_le mx sum_inv)
open DSTriviality.S4 (W W_pos W_two W_cont W_den)
open GS (nphi nphi_law)

set_option maxHeartbeats 2000000

namespace FlatTriviality

local notation "E4" => Fin 4 → ℝ

/-- The rows of the propagator on the sphere. -/
lemma row_eq {l mu : ℝ} {J : ℝ≥0} {a : ℝ} (a0 : 0 < a) (V : Finset Z4) (x : Z4) : 2 * ∑ z ∈ V, ms a z * Gs l mu J a V x z = Ug l mu J V (hW a) x / W (pt a x) := by
  unfold Ug
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  have := W_pos (pt a x); have := W_pos (pt a z)
  unfold ms Gs hW; field_simp

lemma sq2_sub {δ : ℝ} (d0 : 0 < δ) {x z : Z4} (h : (nrm z : ℝ) ≤ δ * nrm x) : (1 - 4 * δ) * sq2 x ≤ sq2 (x - z) := by
  have h1 : (1 - 2 * δ) * sq2 x - 1 / (2 * δ) * sq2 z ≤ sq2 (x - z) := by
    unfold sq2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply]; push_cast
    have k : 0 ≤ 1 / (2 * δ) * (2 * δ * (x i : ℝ) - z i) ^ 2 := by positivity
    have e : 1 / (2 * δ) * (2 * δ * (x i : ℝ) - z i) ^ 2 = 2 * δ * (x i : ℝ) ^ 2 - 2 * x i * z i + 1 / (2 * δ) * (z i : ℝ) ^ 2 := by field_simp; ring
    rw [e] at k
    nlinarith [sq_nonneg (z i : ℝ)]
  have h2 : sq2 z ≤ 4 * δ ^ 2 * sq2 x := by
    calc _ ≤ 4 * (nrm z : ℝ) ^ 2 := sq2_up z
      _ ≤ 4 * (δ * nrm x) ^ 2 := by gcongr
      _ = 4 * δ ^ 2 * (nrm x : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sq2_low x) (by positivity)
  have h3 : 1 / (2 * δ) * sq2 z ≤ 2 * δ * sq2 x := by
    calc _ ≤ 1 / (2 * δ) * (4 * δ ^ 2 * sq2 x) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp; ring
  linarith

lemma nrm_le_sq (v : Z4) {m : ℕ} (h : 1 ≤ nrm v) : 0 < sq2 v := by
  have : (1 : ℝ) ≤ nrm v := by exact_mod_cast h
  have := sq2_low v; nlinarith

/-- **Rows far out.** -/
theorem up_far {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) {η : ℝ} (η0 : 0 < η) (η1 : η ≤ 1) : ∃ R κ0 a₀ : ℝ, 1 ≤ R ∧ 0 < κ0 ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ {l mu a : ℝ} {V : Finset Z4} {N : ℕ}, 0 < l → 0 < a → a ≤ a₀ →
      (l / (Jc (nphi l mu) : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + 2 * N)) ^ 3 ≤ κ0 → V ⊆ zb N → ∀ x ∈ V, R ≤ a * nrm x → Ug l mu (Jc (nphi l mu)) V (hW a) x ≤ (1 + η) * W (pt a x) := by
  have C1 := (I one_pos 0).one
  set e := η / 16 with he
  have e0 : 0 < e := by positivity
  have e1 : e ≤ 1 / 16 := by rw [he]; linarith
  set δ := e / 4 with hδ
  have δ0 : 0 < δ := by positivity
  set η' := η / (80 * C) with hη'
  have η'0 : 0 < η' := by positivity
  have η'e : η' ≤ e := by rw [hη', he]; exact div_le_div_of_nonneg_left η0.le (by norm_num) (by linarith)
  obtain ⟨r₀, κ0, r00, κ00, hpt⟩ := Mom.flat_pt3 I e0
  obtain ⟨a1, a10, a11, hup⟩ := hW_sum η'0
  obtain ⟨a2, K', a20, a21, K'0, hlo⟩ := ball_riem (g := fun x => W x ^ 3) (W_cont.pow 3) (by norm_num) (W_dec' 3) (fun x => (pow_pos (W_pos x) 3).le) (half_pos η'0)
  set R := 1 + K' / δ + 1 / e + 2 ^ 14 * C / (δ ^ 6 * η) with hR
  have p1 : 0 ≤ K' / δ := by positivity
  have p2 : 0 ≤ 1 / e := by positivity
  have p3 : 0 ≤ 2 ^ 14 * C / (δ ^ 6 * η) := by positivity
  refine ⟨R, κ0, min (1 / (2 * r₀)) (min a1 a2), by rw [hR]; linarith, κ00, by positivity, ((min_le_right _ _).trans (min_le_left _ _)).trans a11, ?_⟩
  intro l mu a V N hl a0 ha hκ hV x hx hxR
  have h1 : a ≤ 1 / (2 * r₀) := ha.trans (min_le_left _ _)
  have h2 : a ≤ a1 := ha.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : a ≤ a2 := ha.trans ((min_le_right _ _).trans (min_le_right _ _))
  set J := Jc (nphi l mu) with hJ
  set n : ℝ := ((nrm x : ℕ) : ℝ) with hn
  set T := a * n with hT
  have T1 : 1 ≤ T := by rw [hR] at hxR; linarith
  have T0 : 0 < T := by linarith
  have TK : K' ≤ δ * T := by
    have : K' / δ ≤ T := by rw [hR] at hxR; linarith
    rw [div_le_iff₀ δ0] at this; linarith
  have Te : 1 ≤ e * T ^ 2 := by
    have : 1 / e ≤ T := by rw [hR] at hxR; linarith
    rw [div_le_iff₀ e0] at this; nlinarith
  have TC : 2 ^ 14 * C ≤ δ ^ 6 * η * T ^ 2 := by
    have : 2 ^ 14 * C / (δ ^ 6 * η) ≤ T := by rw [hR] at hxR; linarith
    rw [div_le_iff₀ (by positivity)] at this
    have k : 0 ≤ δ ^ 6 * η * T := by positivity
    nlinarith
  have n0 : 0 < n := by by_contra k; have : a * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos a0.le (not_lt.1 k); linarith
  have n1 : 1 ≤ nrm x := by have k : (0 : ℝ) < ((nrm x : ℕ) : ℝ) := n0
                            have : 0 < nrm x := by exact_mod_cast k
                            omega
  set Q := a ^ 2 * sq2 x with hQ
  have s0 : 0 < sq2 x := nrm_le_sq (m := 0) x n1
  have QT : T ^ 2 ≤ Q := by
    calc T ^ 2 = a ^ 2 * n ^ 2 := by rw [hT]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sq2_low x) (sq_nonneg a)
  have QT' : Q ≤ 4 * T ^ 2 := by
    calc Q ≤ a ^ 2 * (4 * n ^ 2) := mul_le_mul_of_nonneg_left (sq2_up x) (sq_nonneg a)
      _ = _ := by rw [hT]; ring
  have Q0 : 0 < Q := by nlinarith
  have hWx : W (pt a x) = 2 / (1 + Q) := W_sq2 a x
  set m := ⌊δ * n⌋₊ with hm
  have ml : (m : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
  have p3' : 3 < Real.pi := Real.pi_gt_three
  have d4 : 4 * δ = e := by rw [hδ]; ring
  classical
  -- the near part
  have near : ∑ z ∈ V.filter (· ∈ zb m), gg l mu J V x z * hW a z ≤ (1 + 4 * e) * (2 / Q) := by
    have g : ∀ z ∈ V.filter (· ∈ zb m), gg l mu J V x z * hW a z ≤ (1 + e) / (4 * Real.pi ^ 2 * ((1 - e) * sq2 x)) * hW a z := fun z hz => by
      obtain ⟨zV, zm⟩ := Finset.mem_filter.1 hz
      have zn : (nrm z : ℝ) ≤ δ * n := (by exact_mod_cast mem_zb.1 zm : (nrm z : ℝ) ≤ m).trans ml
      refine mul_le_mul_of_nonneg_right ((gg_le hl V x z).trans ?_) (hW_nn a z)
      have q := sq2_sub δ0 zn
      rw [d4] at q
      have q' : 0 < (1 - e) * sq2 x := mul_pos (by linarith) s0
      have far : r₀ ≤ nrm (x - z) := by
        have t : ((nrm x : ℕ) : ℝ) ≤ nrm (x - z) + nrm z := by exact_mod_cast le_nrm_sub x z
        rw [← hn] at t
        have : n / 2 ≤ nrm (x - z) := by
          have : δ * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right (by rw [hδ]; linarith) n0.le
          linarith
        refine le_trans ?_ this
        rw [le_div_iff₀ (by positivity)] at h1
        have k : 1 ≤ a * n := T1
        have : a * (2 * r₀) ≤ a * n := by linarith
        have := le_of_mul_le_mul_left this a0
        linarith
      have big : (nrm (x - z) : ℝ) ≤ 2 * N := by
        have := nrm_sub_le x z; have := mem_zb.1 (hV hx); have := mem_zb.1 (hV zV)
        exact_mod_cast (by omega : nrm (x - z) ≤ 2 * N)
      have b := (abs_le.1 (hpt hl hκ (x - z) far big)).2
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ g0 l mu J (x - z) * (4 * Real.pi ^ 2 * sq2 (x - z)) := by
            refine mul_le_mul_of_nonneg_left ?_ (g0_nn hl _)
            gcongr
        _ ≤ _ := by linarith
    refine (Finset.sum_le_sum g).trans ?_
    rw [← Finset.mul_sum]
    have s := hup a a0 h2 (V.filter (· ∈ zb m))
    have s' : ∑ z ∈ V.filter (· ∈ zb m), hW a z ≤ 8 * Real.pi ^ 2 * (1 + e) / a ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      refine s.trans ?_
      have p9 : 9 < Real.pi ^ 2 := by nlinarith
      have := mul_lt_mul_of_pos_left p9 e0
      linarith
    calc _ ≤ (1 + e) / (4 * Real.pi ^ 2 * ((1 - e) * sq2 x)) * (8 * Real.pi ^ 2 * (1 + e) / a ^ 2) := mul_le_mul_of_nonneg_left s' (div_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by linarith) s0.le)))
      _ = (1 + e) ^ 2 / (1 - e) * (2 / Q) := by
          have : 1 - e ≠ 0 := (by linarith : 0 < 1 - e).ne'
          rw [hQ]; field_simp; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ (by linarith)]; nlinarith
  -- the far part
  set h' : Z4 → ℝ := fun z => if z ∈ zb m then 0 else hW a z with hh'
  have h'0 : ∀ z, 0 ≤ h' z := fun z => by simp only [hh']; split_ifs; exacts [le_rfl, hW_nn a z]
  have tail : ∑ z ∈ V, h' z ≤ 2 * η' / a ^ 2 := by
    have sub : zb m ⊆ V ∪ zb m := Finset.subset_union_right
    have e1 : ∑ z ∈ V ∪ zb m, h' z = ∑ z ∈ V ∪ zb m, hW a z - ∑ z ∈ zb m, hW a z := by
      rw [← Finset.sum_sdiff sub (f := hW a), add_sub_cancel_right, ← Finset.sum_sdiff sub, Finset.sum_eq_zero (s := zb m) fun z hz => ite_eq_left hz, add_zero]
      exact Finset.sum_congr rfl fun z hz => ite_eq_right (Finset.mem_sdiff.1 hz).2
    have b := hup a a0 h2 (V ∪ zb m)
    have b' := hlo a a0 h3 (zb m) fun k hk => mem_zb.2 (by
      refine Nat.le_floor ?_
      have : a * nrm k ≤ a * (δ * n) := hk.trans (TK.trans (le_of_eq (by rw [hT]; ring)))
      exact le_of_mul_le_mul_left this a0)
    rw [S4.W3_val] at b'
    have e2 : a ^ 2 * ∑ v ∈ zb m, hW a v = 2 * (a ^ 4 * ∑ k ∈ zb m, W (pt a k) ^ 3) := by unfold hW; rw [← Finset.mul_sum]; ring
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left : V ⊆ V ∪ zb m) fun z _ _ => h'0 z).trans ?_
    rw [e1, le_div_iff₀ (by positivity)]
    linarith
  have far := Ug_ir hl (I hl mu) V h'0 x n1 (s := 2 * a ^ 2 * (4 / (δ * T) ^ 2) ^ 3) (fun z _ => by
    simp only [hh']
    split_ifs with k
    · positivity
    · unfold hW
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (W_pos _).le (W_far a0 (by positivity) ?_) 3) (by positivity)
      have : m < nrm z := by rw [mem_zb] at k; omega
      have : δ * n < nrm z := (Nat.floor_lt (by positivity)).1 this
      rw [hT]; nlinarith) tail
  have far' : Ug l mu J V h' x ≤ 2 * e * (2 / Q) := by
    refine far.trans ?_
    have t1 : 2 * a ^ 2 * (4 / (δ * T) ^ 2) ^ 3 * (C * n ^ 2) ≤ e / 4 * (2 / Q) := by
      calc _ = 128 * C / (δ ^ 6 * T ^ 4) := by
            have : n = T / a := by rw [hT]; field_simp
            rw [this]; field_simp; norm_num
        _ ≤ e / 4 * (2 / (4 * T ^ 2)) := by
            rw [he, div_le_iff₀ (by positivity)]
            have : η / 16 / 4 * (2 / (4 * T ^ 2)) * (δ ^ 6 * T ^ 4) = δ ^ 6 * η * T ^ 2 / 128 := by field_simp; norm_num
            rw [this]; linarith
        _ ≤ _ := by gcongr
    have t2 : C / n ^ 2 * (2 * η' / a ^ 2) ≤ 7 * e / 4 * (2 / Q) := by
      calc _ = 2 * C * η' / T ^ 2 := by rw [hT]; field_simp
        _ = η / 40 / T ^ 2 := by rw [hη']; field_simp; norm_num
        _ ≤ 7 * e / 4 * (2 / (4 * T ^ 2)) := by
            rw [he, div_le_iff₀ (by positivity)]
            have : 7 * (η / 16) / 4 * (2 / (4 * T ^ 2)) * T ^ 2 = 7 * η / 128 := by field_simp; norm_num
            rw [this]; linarith
        _ ≤ _ := by gcongr
    linarith
  have split : Ug l mu J V (hW a) x = ∑ z ∈ V.filter (· ∈ zb m), gg l mu J V x z * hW a z + Ug l mu J V h' x := by
    unfold Ug
    rw [← Finset.sum_filter_add_sum_filter_not V (· ∈ zb m) fun z => gg l mu J V x z * hW a z]
    congr 1
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun z _ => by simp only [hh']; split_ifs <;> simp_all
  have fin : 2 / Q ≤ (1 + e) * W (pt a x) := by
    rw [hWx, ← mul_div_assoc, div_le_div_iff₀ Q0 (by linarith)]
    have := mul_le_mul_of_nonneg_left QT e0.le
    linarith
  rw [split]
  calc _ ≤ (1 + 6 * e) * (2 / Q) := by linarith
    _ ≤ (1 + 6 * e) * ((1 + e) * W (pt a x)) := by gcongr
    _ ≤ _ := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (W_pos _).le
        have : η = 16 * e := by rw [he]; ring
        rw [this]; nlinarith

lemma chord (a : ℝ) (x z : Z4) : a ^ 2 * sq2 (x - z) * (W (pt a x) * W (pt a z)) ≤ 4 := by
  have X : 0 ≤ a ^ 2 * sq2 x := mul_nonneg (sq_nonneg a) (sq2_nn x)
  have Z : 0 ≤ a ^ 2 * sq2 z := mul_nonneg (sq_nonneg a) (sq2_nn z)
  set s := ∑ i, (x i : ℝ) * z i with hs
  have cs : s ^ 2 ≤ sq2 x * sq2 z := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have e : sq2 (x - z) = sq2 x + sq2 z - 2 * s := by
    unfold sq2; rw [hs, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; push_cast; ring
  have k : a ^ 2 * sq2 (x - z) ≤ (1 + a ^ 2 * sq2 x) * (1 + a ^ 2 * sq2 z) := by
    rw [e]
    have := mul_le_mul_of_nonneg_left cs (sq_nonneg (a ^ 2))
    nlinarith [sq_nonneg (1 + a ^ 2 * s)]
  rw [W_sq2, W_sq2, div_mul_div_comm, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

/-- **The lower bound.** -/
theorem low_far {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) {R : ℝ} (R0 : 0 ≤ R) : ∃ K κ0 a₀ : ℝ, 0 < K ∧ 0 < κ0 ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ {l mu a : ℝ} {V : Finset Z4} {N : ℕ}, 0 < l → 0 < a → a ≤ a₀ →
      (l / (Jc (nphi l mu) : ℝ) ^ 2) ^ 2 * (1 + Real.log (1 + 2 * N)) ^ 3 ≤ κ0 → V ⊆ zb N → (∀ x : Z4, a * nrm x ≤ K → x ∈ V) → ∀ x z : Z4, a * nrm x ≤ R → a * nrm z ≤ R → 1 / 1024 ≤ Gs l mu (Jc (nphi l mu)) a V x z := by
  have C1 := (I one_pos 0).one
  obtain ⟨r₀, κ1, r00, κ10, hpt⟩ := Mom.flat_pt3 I (η := 1 / 2) (by norm_num)
  set r := ⌈r₀⌉₊ with hr
  have r1 : 1 ≤ r := Nat.one_le_ceil_iff.2 r00
  have rl : r₀ ≤ r := Nat.le_ceil _
  have r1' : (1 : ℝ) ≤ r := by exact_mod_cast r1
  set w := 2 / (1 + 4 * R ^ 2) with hw
  have w0 : 0 < w := by positivity
  set K := 16 * R + 8 + 2 ^ 10 * C / w with hK
  have q3 : 0 ≤ 2 ^ 10 * C / w := by positivity
  have K8 : 8 ≤ K := by rw [hK]; linarith
  have Kw : 2 ^ 17 * C ≤ K ^ 2 * w ^ 2 := by
    have : 2 ^ 10 * C / w ≤ K := by rw [hK]; linarith
    rw [div_le_iff₀ w0] at this
    have := pow_le_pow_left₀ (by positivity) this 2
    nlinarith
  refine ⟨K, min κ1 ((1 / (2 ^ 49 * C ^ 4)) ^ 2), 1 / (2 * r), by linarith, by positivity, by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  intro l mu a V N hl a0 ha hκ hV reg x z hx hz
  have ar : a * r ≤ 1 / 2 := by rw [le_div_iff₀ (by positivity)] at ha; linarith
  have a1 : a ≤ 1 / 2 := by nlinarith
  set J := Jc (nphi l mu) with hJ
  have J0 : 0 < J := Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (Flat.bdd_phi hl mu)
  have M := g0_mon hl mu
  rw [← hJ] at M
  have Wx := W_pos (pt a x)
  have Wz := W_pos (pt a z)
  have wl : ∀ y : Z4, a * nrm y ≤ R → w ≤ W (pt a y) := fun y hy => by
    rw [W_sq2, hw]
    refine div_le_div_of_nonneg_left zero_le_two (by have := mul_nonneg (sq_nonneg a) (sq2_nn y); linarith) ?_
    have : a ^ 2 * sq2 y ≤ 4 * R ^ 2 := by
      calc _ ≤ a ^ 2 * (4 * (nrm y : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sq2_up y) (sq_nonneg a)
        _ = 4 * (a * nrm y) ^ 2 := by ring
        _ ≤ _ := by gcongr
    linarith
  -- the radius of the cube
  set ρ := ⌊K / (2 * a)⌋₊ with hρ
  have ρu : (ρ : ℝ) ≤ K / (2 * a) := Nat.floor_le (by positivity)
  have ρl : K / (4 * a) ≤ ρ := by
    have := Nat.lt_floor_add_one (K / (2 * a)); rw [← hρ] at this
    have h : 1 ≤ K / (4 * a) := by rw [le_div_iff₀ (by positivity)]; linarith
    have : K / (2 * a) = K / (4 * a) + K / (4 * a) := by field_simp; norm_num
    linarith
  have aρ : a * ρ ≤ K / 2 := by
    calc _ ≤ a * (K / (2 * a)) := by gcongr
      _ = _ := by field_simp
  have aρ' : K / 4 ≤ a * ρ := by
    calc K / 4 = a * (K / (4 * a)) := by field_simp
      _ ≤ _ := by gcongr
  have ρ0' : (0 : ℝ) < ρ := lt_of_lt_of_le (by positivity) ρl
  have ρ0 : 0 < ρ := by exact_mod_cast ρ0'
  have RK : 16 * R ≤ K := by rw [hK]; linarith
  have sub : cu x ρ ⊆ V := fun v hv => reg v (by
    have h1 : nrm v ≤ nrm (v - x) + nrm x := le_nrm_sub v x
    have h2 := (mem_cu.1 hv).le
    have : (nrm v : ℝ) ≤ ρ + nrm x := by exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
    nlinarith)
  have ρN : ρ ≤ N := by
    -- a site of the cube at distance ρ
    set v : Z4 := fun _ => (ρ : ℤ) with hv
    have nv : nrm v = ρ := le_antisymm (nrm_le.2 fun i => by simp [hv]) (by have := le_nrm v 0; simpa [hv] using this)
    have := mem_zb.1 (hV (reg v (by rw [nv]; linarith)))
    omega
  have rN : r ≤ 2 * N := by
    have : (r : ℝ) ≤ ρ := by
      have : a * r ≤ a * ρ := by linarith
      exact le_of_mul_le_mul_left this a0
    have : r ≤ ρ := by exact_mod_cast this
    omega
  have hκ1 := hκ.trans (min_le_left _ _)
  have X1 : 1 ≤ 1 + Real.log (1 + 2 * (N : ℝ)) := le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hκ2 := one_log (div_nonneg hl.le (sq_nonneg _)) X1 (by positivity) (hκ.trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at hκ2
  obtain ⟨-, -, ph2⟩ := ph_bound1 hl (I hl mu) hJ (L := 2 * N) (by push_cast; linarith) ρ ρ0 (by omega)
  -- the distance
  set v := x - z with hv
  have vR : (nrm v : ℝ) ≤ ρ / 2 := by
    have : (nrm v : ℝ) ≤ nrm x + nrm z := by exact_mod_cast nrm_sub_le x z
    have : a * nrm v ≤ a * (ρ / 2) := by nlinarith
    exact le_of_mul_le_mul_left this a0
  -- the exit
  have ex : g0 l mu J v ≤ gg l mu J V x z + 2 * (4 * C / (ρ : ℝ) ^ 2) := by
    refine le_of_tendsto (gg_lim hl x z) ?_
    filter_upwards [eventually_ge_atTop (nrm x)] with M' hM'
    refine (step_up hl J0 (zb M') (mem_zb.2 hM') ρ0 z).trans (add_le_add (gg_mono hl sub x z) ?_)
    have t : ∀ y ∈ zb ρ, E l mu J ρ y * gg l mu J (zb M') (y + x) z ≤ E l mu J ρ y * (4 * C / (ρ : ℝ) ^ 2) := fun y hy => by
      by_cases k : y ∈ bl ρ
      · have : E l mu J ρ y = 0 := by unfold Exit.E ex; exact ite_eq_left k
        rw [this, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ((gg_le hl _ _ _).trans ((g0_mx (I hl mu) _).trans ?_)) (E_nn hl _ _)
      have ny : ρ ≤ nrm y := by rw [mem_bl] at k; omega
      have n1 : (ρ : ℝ) / 2 ≤ mx (y + x - z) := by
        have e : y = (y + x - z) - v := by rw [hv]; abel
        have : nrm y ≤ nrm (y + x - z) + nrm v := by conv_lhs => rw [e]
                                                     exact nrm_sub_le _ _
        have : (ρ : ℝ) ≤ nrm (y + x - z) + nrm v := by exact_mod_cast ny.trans this
        have := mx_nrm (y + x - z)
        linarith
      calc _ ≤ C / ((ρ : ℝ) / 2) ^ 2 := by gcongr
        _ = _ := by field_simp; norm_num
    refine (Finset.sum_le_sum t).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact ph2.trans (by norm_num)
  have err : 2 * (4 * C / (ρ : ℝ) ^ 2) ≤ a ^ 2 * (W (pt a x) * W (pt a z)) / 1024 := by
    have h1 : 8 * C / (ρ : ℝ) ^ 2 ≤ 128 * C * a ^ 2 / K ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ (by positivity) aρ' 2
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 128 * C)
      linarith
    have h2 : 128 * C * a ^ 2 / K ^ 2 ≤ a ^ 2 * (w * w) / 1024 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left Kw (sq_nonneg a)
      linarith
    have h3 : a ^ 2 * (w * w) / 1024 ≤ a ^ 2 * (W (pt a x) * W (pt a z)) / 1024 := by
      have := wl x hx; have := wl z hz
      gcongr
    have h4 : 2 * (4 * C / (ρ : ℝ) ^ 2) = 8 * C / (ρ : ℝ) ^ 2 := by ring
    rw [h4]; linarith
  -- the lower bound in infinite volume
  have p4 : Real.pi ^ 2 ≤ 16 := by have := Real.pi_le_four; have := Real.pi_pos; nlinarith
  have pp : 0 < Real.pi ^ 2 := by have := Real.pi_pos; positivity
  have main : a ^ 2 * (W (pt a x) * W (pt a z)) / 512 ≤ g0 l mu J v := by
    have lb : ∀ u : Z4, r ≤ nrm u → nrm u ≤ 2 * N → 1 / (8 * Real.pi ^ 2) ≤ g0 l mu J u * sq2 u := fun u h1 h2 => by
      have := (abs_le.1 (hpt hl hκ1 u (rl.trans (by exact_mod_cast h1)) (by exact_mod_cast h2))).1
      rw [div_le_iff₀ (by positivity)]; linarith
    by_cases far : r ≤ nrm v
    · have b := lb v far (by
        have : (nrm v : ℝ) ≤ ρ := by linarith
        have : nrm v ≤ ρ := by exact_mod_cast this
        omega)
      have s0 : 0 < sq2 v := nrm_le_sq (m := 0) v (r1.trans far)
      have c := chord a x z
      rw [← hv] at c
      have : 1 / 128 ≤ 1 / (8 * Real.pi ^ 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
      refine le_of_mul_le_mul_right ?_ s0
      linarith
    · set u : Z4 := fun _ => (r : ℤ) with hu
      have nu : nrm u = r := le_antisymm (nrm_le.2 fun i => by simp [hu]) (by have := le_nrm u 0; simpa [hu] using this)
      have b := lb u nu.ge (nu.le.trans rN)
      have m1 : g0 l mu J u ≤ g0 l mu J v := M.mono v u fun i => by
        have := le_nrm v i
        simp only [hu]; rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.natAbs_natCast]; omega
      have su : sq2 u = 4 * (r : ℝ) ^ 2 := by simp [sq2, hu]
      rw [su] at b
      have : 1 / 128 ≤ 1 / (8 * Real.pi ^ 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
      have b' : 1 / 512 ≤ g0 l mu J u * (r : ℝ) ^ 2 := by linarith
      refine le_trans ?_ m1
      refine le_of_mul_le_mul_right (le_trans ?_ b') (by positivity : 0 < (r : ℝ) ^ 2)
      have w4 : W (pt a x) * W (pt a z) ≤ 4 := by have := mul_le_mul (W_two (pt a x)) (W_two (pt a z)) Wz.le zero_le_two; linarith
      have ar2 : (a * r) ^ 2 ≤ 1 / 4 := by have := pow_le_pow_left₀ (by positivity) ar 2; linarith
      calc _ = (a * r) ^ 2 * (W (pt a x) * W (pt a z)) / 512 := by ring
        _ ≤ 1 / 4 * 4 / 512 := by gcongr
        _ = _ := by norm_num
  unfold Gs
  rw [le_div_iff₀ (by positivity)]
  linarith

end FlatTriviality
