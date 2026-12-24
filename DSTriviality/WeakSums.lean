module

public import DSTriviality.WeakProp
public import DSTriviality.CritThm

/-!
# The kernel `Ω` on the half-space and its three sums

Lemma 3 of `ads_weak_window.md`, for every real `α > -1/2`. Distances are in the maximum norm, which changes the constants only.
-/

@[expose] public section

open Filter Topology Real
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm)

namespace DSTriviality.Weak4

/-- The height of a site, as a real number. -/
noncomputable def zz (x : Z4) : ℝ := (x 3 : ℝ)

/-- `max(1, |x - y|)`. -/
noncomputable def rs (x y : Z4) : ℝ := max 1 (nrm (x - y) : ℝ)

/-- The kernel `Ω`. -/
noncomputable def Om (α : ℝ) (x y : Z4) : ℝ := (rs x y ^ 2)⁻¹ * (zz x * zz y / (max (zz x) (rs x y) * max (zz y) (rs x y))) ^ α

lemma rs_one (x y : Z4) : 1 ≤ rs x y := le_max_left _ _
lemma rs_symm (x y : Z4) : rs x y = rs y x := by unfold rs; rw [Current.nrm_sub_comm]
lemma rs_tri (x y w : Z4) : rs x y ≤ rs x w + rs w y := by
  have h : nrm (x - y) ≤ nrm (x - w) + nrm (w - y) := by have := Current.le_nrm_sub (x - y) (w - y); rwa [sub_sub_sub_cancel_right] at this
  have h' : (nrm (x - y) : ℝ) ≤ nrm (x - w) + nrm (w - y) := by exact_mod_cast h
  have a := rs_one x w
  have b := rs_one w y
  have a' : (nrm (x - w) : ℝ) ≤ rs x w := le_max_right _ _
  have b' : (nrm (w - y) : ℝ) ≤ rs w y := le_max_right _ _
  exact max_le (by linarith) (by linarith)
lemma zz_le (x y : Z4) : zz x ≤ zz y + rs x y := by
  have h := le_nrm (x - y) 3
  have h1 : |x 3 - y 3| ≤ (nrm (x - y) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  have h2 : |(x 3 : ℝ) - y 3| ≤ nrm (x - y) := by exact_mod_cast h1
  have := le_max_right (1:ℝ) (nrm (x - y) : ℝ)
  unfold zz rs
  linarith [(abs_le.1 h2).2]

/-- Powers of comparable numbers. -/
lemma rp_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 1 ≤ c) (h1 : a ≤ c * b) (h2 : b ≤ c * a) (p : ℝ) : a ^ p ≤ c ^ |p| * b ^ p := by
  have c0 : 0 < c := by linarith
  rcases le_total 0 p with h | h
  · rw [abs_of_nonneg h, ← mul_rpow c0.le hb.le]; exact rpow_le_rpow ha.le h1 h
  · rw [abs_of_nonpos h]
    have := rpow_le_rpow_of_nonpos (by positivity : 0 < b / c) (by rwa [div_le_iff₀ c0, mul_comm] : b / c ≤ a) h
    refine this.trans (le_of_eq ?_)
    rw [div_rpow hb.le c0.le, rpow_neg c0.le]; field_simp

/-- The size of `Ω/(h h)`, seen from one point. -/
noncomputable def gg (α : ℝ) (x : Z4) (s : ℝ) : ℝ := (s ^ 2)⁻¹ * max (zz x) s ^ (-2 * α)

lemma gg_pos (α : ℝ) (x : Z4) {s : ℝ} (hs : 0 < s) : 0 < gg α x s := mul_pos (by positivity) (rpow_pos_of_pos (lt_max_of_lt_right hs) _)

/-- `Ω = h h Γ` with `Γ` comparable to `gg`. -/
lemma Om_le (α : ℝ) {x y : Z4} (hx : 1 ≤ zz x) (hy : 1 ≤ zz y) : Om α x y ≤ 2 ^ |α| * (zz x ^ α * zz y ^ α * gg α x (rs x y)) := by
  set r := rs x y with hr
  have r1 : 1 ≤ r := rs_one x y
  have a := zz_le x y
  have b := zz_le y x
  rw [rs_symm y x, ← hr] at b
  rw [← hr] at a
  have m0 : 0 < max (zz x) r := lt_max_of_lt_right (by linarith)
  have n0 : 0 < max (zz y) r := lt_max_of_lt_right (by linarith)
  have k1 : max (zz x) r ≤ 2 * max (zz y) r := max_le (by linarith [le_max_left (zz y) r, le_max_right (zz y) r]) (by linarith [le_max_right (zz y) r])
  have k2 : max (zz y) r ≤ 2 * max (zz x) r := max_le (by linarith [le_max_left (zz x) r, le_max_right (zz x) r]) (by linarith [le_max_right (zz x) r])
  have key := rp_le n0 m0 one_le_two k2 k1 (-α)
  rw [abs_neg] at key
  unfold Om gg
  rw [← hr, div_rpow (by positivity) (by positivity), mul_rpow (by linarith) (by linarith), mul_rpow m0.le n0.le, div_eq_mul_inv, mul_inv, ← rpow_neg m0.le, ← rpow_neg n0.le]
  have e : max (zz x) r ^ (-2 * α) = max (zz x) r ^ (-α) * max (zz x) r ^ (-α) := by rw [← rpow_add m0]; congr 1; ring
  rw [e]
  have q : 0 ≤ (r ^ 2)⁻¹ * (zz x ^ α * zz y ^ α * max (zz x) r ^ (-α)) := by positivity
  calc _ = (r ^ 2)⁻¹ * (zz x ^ α * zz y ^ α * max (zz x) r ^ (-α)) * max (zz y) r ^ (-α) := by ring
    _ ≤ (r ^ 2)⁻¹ * (zz x ^ α * zz y ^ α * max (zz x) r ^ (-α)) * (2 ^ |α| * max (zz x) r ^ (-α)) := mul_le_mul_of_nonneg_left key q
    _ = _ := by ring

lemma le_Om (α : ℝ) {x y : Z4} (hx : 1 ≤ zz x) (hy : 1 ≤ zz y) : zz x ^ α * zz y ^ α * gg α x (rs x y) ≤ 2 ^ |α| * Om α x y := by
  set r := rs x y with hr
  have r1 : 1 ≤ r := rs_one x y
  have a := zz_le x y
  have b := zz_le y x
  rw [rs_symm y x, ← hr] at b
  rw [← hr] at a
  have m0 : 0 < max (zz x) r := lt_max_of_lt_right (by linarith)
  have n0 : 0 < max (zz y) r := lt_max_of_lt_right (by linarith)
  have k1 : max (zz x) r ≤ 2 * max (zz y) r := max_le (by linarith [le_max_left (zz y) r, le_max_right (zz y) r]) (by linarith [le_max_right (zz y) r])
  have k2 : max (zz y) r ≤ 2 * max (zz x) r := max_le (by linarith [le_max_left (zz x) r, le_max_right (zz x) r]) (by linarith [le_max_right (zz x) r])
  have key := rp_le m0 n0 one_le_two k1 k2 (-α)
  rw [abs_neg] at key
  unfold Om gg
  rw [← hr, div_rpow (by positivity) (by positivity), mul_rpow (by linarith) (by linarith), mul_rpow m0.le n0.le, div_eq_mul_inv, mul_inv, ← rpow_neg m0.le, ← rpow_neg n0.le]
  have e : max (zz x) r ^ (-2 * α) = max (zz x) r ^ (-α) * max (zz x) r ^ (-α) := by rw [← rpow_add m0]; congr 1; ring
  rw [e]
  have q : 0 ≤ (r ^ 2)⁻¹ * (zz x ^ α * zz y ^ α * max (zz x) r ^ (-α)) := by positivity
  calc _ = (r ^ 2)⁻¹ * (zz x ^ α * zz y ^ α * max (zz x) r ^ (-α)) * max (zz x) r ^ (-α) := by ring
    _ ≤ (r ^ 2)⁻¹ * (zz x ^ α * zz y ^ α * max (zz x) r ^ (-α)) * (2 ^ |α| * max (zz y) r ^ (-α)) := mul_le_mul_of_nonneg_left key q
    _ = _ := by ring

lemma Om_symm (α : ℝ) (x y : Z4) : Om α x y = Om α y x := by
  unfold Om; rw [rs_symm x y, mul_comm (zz x), mul_comm (max (zz x) _)]

lemma Om_pos (α : ℝ) {x y : Z4} (hx : 1 ≤ zz x) (hy : 1 ≤ zz y) : 0 < Om α x y := by
  have r1 := rs_one x y
  have m0 : 0 < max (zz x) (rs x y) := lt_max_of_lt_right (by linarith)
  have n0 : 0 < max (zz y) (rs x y) := lt_max_of_lt_right (by linarith)
  unfold Om
  positivity

/-- `gg` decreases, up to a constant. -/
lemma gg_mono {α : ℝ} (hα : -1 < α) {x : Z4} (hx : 1 ≤ zz x) {s s' : ℝ} (hs : 1 ≤ s) (hs' : 1 ≤ s') (h : s ≤ 4 * s') :
    gg α x s' ≤ 16 * 4 ^ (2 * |α|) * gg α x s := by
  set m := max (zz x) s with hm
  set m' := max (zz x) s' with hm'
  have m0 : 0 < m := lt_max_of_lt_right (by linarith)
  have m0' : 0 < m' := lt_max_of_lt_right (by linarith)
  have a1 : m ≤ 4 * m' := max_le (by linarith [le_max_left (zz x) s']) (by linarith [le_max_right (zz x) s'])
  have a2 : m' * s ≤ 4 * (m * s') := by
    have p := le_max_left (zz x) s
    have q := le_max_right (zz x) s
    rcases max_choice (zz x) s' with e | e
    · rw [hm', e]; nlinarith
    · rw [hm', e]; nlinarith
  unfold gg
  rw [← hm, ← hm']
  have s0 : 0 < s := by linarith
  have s0' : 0 < s' := by linarith
  have F1 : (1:ℝ) ≤ 4 ^ (2 * |α|) := one_le_rpow (by norm_num) (by positivity)
  rcases le_total 0 α with h0 | h0
  · rw [abs_of_nonneg h0]
    have k : m' ^ (-2 * α) ≤ 4 ^ (2 * α) * m ^ (-2 * α) := by
      have := rpow_le_rpow_of_nonpos (by positivity : 0 < m / 4) (by linarith : m / 4 ≤ m') (by linarith : -2 * α ≤ 0)
      refine this.trans (le_of_eq ?_)
      rw [div_rpow m0.le (by norm_num), show 2 * α = -(-2 * α) by ring, rpow_neg (by norm_num : (0:ℝ) ≤ 4)]; field_simp
    have l : (s' ^ 2)⁻¹ ≤ 16 * (s ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ (by norm_num)]; nlinarith
    calc _ ≤ (16 * (s ^ 2)⁻¹) * (4 ^ (2 * α) * m ^ (-2 * α)) := mul_le_mul l k (by positivity) (by positivity)
      _ = _ := by ring
  · rw [abs_of_nonpos h0]
    set b := -2 * α with hb
    have b0 : 0 ≤ b := by linarith
    have b2 : b ≤ 2 := by linarith
    have k : m' ^ b ≤ (4 * (m * s') / s) ^ b := rpow_le_rpow m0'.le (by rwa [le_div_iff₀ s0]) b0
    have e : (4 * (m * s') / s) ^ b = 4 ^ b * m ^ b * (s' / s) ^ b := by
      rw [← mul_rpow (by norm_num) m0.le, ← mul_rpow (by positivity) (by positivity)]; congr 1; ring
    have l : (s' ^ 2)⁻¹ * (s' / s) ^ b ≤ 16 * (s ^ 2)⁻¹ := by
      have t : (s' / s) ^ b ≤ 16 * (s' / s) ^ 2 := by
        have t0 : 1 / 4 ≤ s' / s := by rw [le_div_iff₀ s0]; linarith
        rcases le_total 1 (s' / s) with t1 | t1
        · have := rpow_le_rpow_of_exponent_le t1 b2
          rw [rpow_two] at this
          nlinarith [sq_nonneg (s' / s)]
        · have := rpow_le_one (by positivity : 0 ≤ s' / s) t1 b0
          nlinarith
      calc _ ≤ (s' ^ 2)⁻¹ * (16 * (s' / s) ^ 2) := mul_le_mul_of_nonneg_left t (by positivity)
        _ = _ := by field_simp
    have e2 : 2 * -α = b := by rw [hb]; ring
    rw [e2]
    calc _ ≤ (s' ^ 2)⁻¹ * (4 ^ b * m ^ b * (s' / s) ^ b) := mul_le_mul_of_nonneg_left (k.trans_eq e) (by positivity)
      _ = 4 ^ b * m ^ b * ((s' ^ 2)⁻¹ * (s' / s) ^ b) := by ring
      _ ≤ 4 ^ b * m ^ b * (16 * (s ^ 2)⁻¹) := mul_le_mul_of_nonneg_left l (by positivity)
      _ = _ := by ring

/-! ### Sums over balls -/

lemma pow_sum {γ : ℝ} (h1 : -1 < γ) (h0 : γ ≤ 0) (n : ℕ) : ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ γ ≤ (n : ℝ) ^ (1 + γ) / (1 + γ) := by
  have p : 0 < 1 + γ := by linarith
  induction n with
  | zero => simp [zero_rpow p.ne']
  | succ n ih =>
    rw [Finset.sum_range_succ]
    set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
    have N0 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have e : (n : ℝ) = N * (1 + -(1 / N)) := by rw [hN]; field_simp; push_cast; ring
    have i : -1 ≤ -(1 / N) := by rw [neg_le_neg_iff, div_le_one (by linarith)]; exact N0
    have b := rpow_one_add_le_one_add_mul_self i p.le (by linarith)
    have c : (n : ℝ) ^ (1 + γ) ≤ N ^ (1 + γ) - (1 + γ) * N ^ γ := by
      rw [e, mul_rpow (by linarith) (by linarith)]
      refine (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq ?_)
      have : N ^ (1 + γ) = N * N ^ γ := by rw [rpow_add (by linarith), rpow_one]
      rw [this]; field_simp; ring
    calc _ ≤ (N ^ (1 + γ) - (1 + γ) * N ^ γ) / (1 + γ) + N ^ γ := by gcongr; exact ih.trans (by gcongr)
      _ = _ := by field_simp; ring

/-- The sum over heights. -/
lemma line_sum {γ : ℝ} (hγ : -1 < γ) : ∃ c : ℝ, 0 < c ∧ ∀ z : ℤ, 1 ≤ z → ∀ n : ℕ, 1 ≤ n →
    ∑ k ∈ (Finset.Icc (z - n) (z + n)).filter (1 ≤ ·), (k : ℝ) ^ γ ≤ c * (n * max (z : ℝ) n ^ γ) := by
  refine ⟨3 * 2 ^ |γ| + 3 ^ (1 + γ) / (1 + γ) * 2 ^ |γ|, ?_, fun z hz n hn => ?_⟩
  · have : 0 < 1 + γ := by linarith
    positivity
  have p : 0 < 1 + γ := by linarith
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have z1 : (1:ℝ) ≤ z := by exact_mod_cast hz
  set m := max (z : ℝ) n with hm
  have m0 : 0 < m := lt_max_of_lt_right (by linarith)
  have A : 0 ≤ 3 * 2 ^ |γ| * (n * m ^ γ) := by positivity
  have B : 0 ≤ 3 ^ (1 + γ) / (1 + γ) * 2 ^ |γ| * (n * m ^ γ) := by positivity
  rw [add_mul]
  by_cases h : 0 ≤ γ ∨ 2 * (n : ℝ) ≤ z
  · -- termwise
    refine le_trans ?_ (le_add_of_nonneg_right B)
    have t : ∀ k ∈ (Finset.Icc (z - n) (z + n)).filter (1 ≤ ·), (k : ℝ) ^ γ ≤ 2 ^ |γ| * m ^ γ := fun k hk => by
      obtain ⟨hk, k1⟩ := Finset.mem_filter.1 hk
      obtain ⟨a, b⟩ := Finset.mem_Icc.1 hk
      have a' : (z : ℝ) - n ≤ k := by exact_mod_cast a
      have b' : (k : ℝ) ≤ z + n := by exact_mod_cast b
      have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
      have u : (k : ℝ) ≤ 2 * m := by linarith [le_max_left (z : ℝ) n, le_max_right (z : ℝ) n]
      rcases h with h | h
      · rw [abs_of_nonneg h, ← mul_rpow (by norm_num) m0.le]; exact rpow_le_rpow (by linarith) u h
      · exact rp_le (by linarith) m0 one_le_two u (max_le (by linarith) (by linarith)) γ
    refine (Finset.sum_le_card_nsmul _ _ _ t).trans ?_
    have c : (((Finset.Icc (z - n) (z + n)).filter (1 ≤ ·)).card : ℝ) ≤ 3 * n := by
      have : ((Finset.Icc (z - n) (z + n)).filter (1 ≤ ·)).card ≤ 3 * n := (Finset.card_filter_le _ _).trans (by rw [Int.card_Icc]; omega)
      exact_mod_cast this
    rw [nsmul_eq_mul]
    calc _ ≤ 3 * n * (2 ^ |γ| * m ^ γ) := by gcongr
      _ = _ := by ring
  · push Not at h
    obtain ⟨g0, zn⟩ := h
    refine le_trans ?_ (le_add_of_nonneg_left A)
    have s : ∑ k ∈ (Finset.Icc (z - n) (z + n)).filter (1 ≤ ·), (k : ℝ) ^ γ ≤ ∑ k ∈ Finset.range (3 * n), ((k + 1 : ℕ) : ℝ) ^ γ := by
      have zn' : z < 2 * n := by exact_mod_cast zn
      have im : ∑ k ∈ (Finset.Icc (z - n) (z + n)).filter (1 ≤ ·), (k : ℝ) ^ γ
          = ∑ i ∈ ((Finset.Icc (z - n) (z + n)).filter (1 ≤ ·)).image (fun k => (k - 1).toNat), ((i + 1 : ℕ) : ℝ) ^ γ := by
        rw [Finset.sum_image fun k hk k' hk' e => by
          have k1 := (Finset.mem_filter.1 hk).2
          have k2 := (Finset.mem_filter.1 hk').2
          omega]
        refine Finset.sum_congr rfl fun k hk => ?_
        have k1 := (Finset.mem_filter.1 hk).2
        have : (((k - 1).toNat + 1 : ℕ) : ℤ) = k := by omega
        have : (((k - 1).toNat + 1 : ℕ) : ℝ) = k := by exact_mod_cast this
        rw [this]
      rw [im]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => by positivity
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨hk, k1⟩ := Finset.mem_filter.1 hk
      obtain ⟨a, b⟩ := Finset.mem_Icc.1 hk
      rw [Finset.mem_range]; omega
    refine (s.trans (pow_sum hγ g0.le _)).trans ?_
    have e : ((3 * n : ℕ) : ℝ) ^ (1 + γ) = 3 ^ (1 + γ) * (n * (n : ℝ) ^ γ) := by
      push_cast
      rw [mul_rpow (by norm_num) (by linarith), rpow_add (by linarith : (0:ℝ) < n), rpow_one]
    have f : (n : ℝ) ^ γ ≤ 2 ^ |γ| * m ^ γ := rp_le (by linarith) m0 one_le_two (by linarith [le_max_right (z : ℝ) n]) (max_le (by linarith) (by linarith)) γ
    rw [e]
    calc _ ≤ 3 ^ (1 + γ) * (n * (2 ^ |γ| * m ^ γ)) / (1 + γ) := by gcongr
      _ = _ := by ring

/-- The sum over a ball in the half-space. -/
lemma ball_sum (S : Finset Z4) (hS : ∀ w ∈ S, 1 ≤ w 3) {f : ℤ → ℝ} (f0 : ∀ k, 1 ≤ k → 0 ≤ f k) (x : Z4) (n : ℕ) :
    ∑ w ∈ S.filter (fun w => nrm (x - w) ≤ n), f (w 3) ≤ (2 * n + 1) ^ 3 * ∑ k ∈ (Finset.Icc (x 3 - n) (x 3 + n)).filter (1 ≤ ·), f k := by
  let t : Fin 4 → Finset ℤ := fun i => if i = 3 then (Finset.Icc (x 3 - n) (x 3 + n)).filter (1 ≤ ·) else Finset.Icc (x i - n) (x i + n)
  let F : Fin 4 → ℤ → ℝ := fun i k => if i = 3 then f k else 1
  have e := Finset.prod_univ_sum t F
  have e1 : ∏ i, ∑ j ∈ t i, F i j = (2 * n + 1) ^ 3 * ∑ k ∈ (Finset.Icc (x 3 - n) (x 3 + n)).filter (1 ≤ ·), f k := by
    have c : ∀ i, (Finset.Icc (x i - n) (x i + n)).card = 2 * n + 1 := fun i => by rw [Int.card_Icc]; omega
    rw [Fin.prod_univ_four]
    have k : ∀ i : Fin 4, i ≠ 3 → ∑ j ∈ t i, F i j = 2 * n + 1 := fun i hi => by
      simp only [t, F, hi, ite_false, Finset.sum_const, c, nsmul_eq_mul, mul_one]; push_cast; ring
    rw [k 0 (by decide), k 1 (by decide), k 2 (by decide)]
    simp only [t, F, ite_true]
    ring
  have e2 : ∀ p : Z4, ∏ i, F i (p i) = f (p 3) := fun p => by rw [Fin.prod_univ_four]; simp [F]
  rw [← e1, e]
  simp only [e2]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun p hp _ => ?_
  · obtain ⟨wS, hw⟩ := Finset.mem_filter.1 hw
    rw [Fintype.mem_piFinset]
    intro i
    have h := (le_nrm (x - w) i).trans hw
    rw [Pi.sub_apply] at h
    have m : w i ∈ Finset.Icc (x i - n) (x i + n) := by rw [Finset.mem_Icc]; omega
    by_cases i3 : i = 3
    · subst i3; simp only [t, ite_true]; exact Finset.mem_filter.2 ⟨m, hS w wS⟩
    · simp only [t, i3, ite_false]; exact m
  · have := (Fintype.mem_piFinset.1 hp) 3
    simp only [t, ite_true] at this
    exact f0 _ (Finset.mem_filter.1 this).2

lemma shell_ball {γ : ℝ} (hγ : -1 < γ) : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset Z4), (∀ w ∈ S, 1 ≤ w 3) → ∀ x : Z4, 1 ≤ x 3 → ∀ n : ℕ, 1 ≤ n →
    ∑ w ∈ S.filter (fun w => nrm (x - w) ≤ 2 * n), zz w ^ γ ≤ c * ((n : ℝ) ^ 4 * max (zz x) n ^ γ) := by
  obtain ⟨c, c0, h⟩ := line_sum hγ
  refine ⟨125 * (c * 2 * 2 ^ |γ|), by positivity, fun S hS x hx n hn => ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a := ball_sum S hS (f := fun k => (k : ℝ) ^ γ) (fun k hk => rpow_nonneg (by exact_mod_cast (by omega : (0:ℤ) ≤ k)) _) x (2 * n)
  have b := h (x 3) hx (2 * n) (by omega)
  push_cast at a b
  have m0 : 0 < max (zz x) n := lt_max_of_lt_right (by linarith)
  have m0' : 0 < max (zz x) (2 * n) := lt_max_of_lt_right (by linarith)
  have d : max (zz x) (2 * n) ^ γ ≤ 2 ^ |γ| * max (zz x) n ^ γ := rp_le m0' m0 one_le_two
    (max_le (by linarith [le_max_left (zz x) n, (lt_of_lt_of_le zero_lt_one (by unfold zz; exact_mod_cast hx) : 0 < zz x)]) (by linarith [le_max_right (zz x) n]))
    (max_le (by linarith [le_max_left (zz x) (2 * n)]) (by linarith [le_max_right (zz x) (2 * n)])) γ
  have g : (2 * (2 * (n : ℝ)) + 1) ^ 3 ≤ 125 * n ^ 3 := by
    calc _ ≤ (5 * (n : ℝ)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have b' := b.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d (by positivity)) c0.le)
  calc _ ≤ _ := a
    _ ≤ (2 * (2 * (n : ℝ)) + 1) ^ 3 * (c * (2 * n * (2 ^ |γ| * max (zz x) n ^ γ))) := mul_le_mul_of_nonneg_left b' (by positivity)
    _ ≤ 125 * (n : ℝ) ^ 3 * (c * (2 * n * (2 ^ |γ| * max (zz x) n ^ γ))) := mul_le_mul_of_nonneg_right g (by positivity)
    _ = _ := by ring

/-! ### Dyadic shells -/

/-- The part of `S` at distance between `2^j` and `2^(j+1)` from `x`. -/
def sh (S : Finset Z4) (x : Z4) (j : ℕ) : Finset Z4 := S.filter fun w => Nat.log 2 (max 1 (nrm (x - w))) = j

lemma mem_sh {S : Finset Z4} {x w : Z4} {j : ℕ} (h : w ∈ sh S x j) : w ∈ S ∧ (2:ℝ) ^ j ≤ rs x w ∧ rs x w ≤ 2 * 2 ^ j ∧ nrm (x - w) ≤ 2 * 2 ^ j := by
  obtain ⟨a, b⟩ := Finset.mem_filter.1 h
  have n0 : max 1 (nrm (x - w)) ≠ 0 := by have := le_max_left 1 (nrm (x - w)); omega
  have l := Nat.pow_log_le_self 2 n0
  have u := Nat.lt_pow_succ_log_self one_lt_two (max 1 (nrm (x - w)))
  rw [b] at l u
  rw [pow_succ, mul_comm] at u
  have e : rs x w = ((max 1 (nrm (x - w)) : ℕ) : ℝ) := by unfold rs; push_cast; rfl
  refine ⟨a, ?_, ?_, (le_max_right _ _).trans u.le⟩
  · rw [e]; exact_mod_cast l
  · rw [e]; exact_mod_cast u.le

lemma shells (S : Finset Z4) (x : Z4) {R : ℝ} (hR : ∀ w ∈ S, rs x w ≤ R) {T : Z4 → ℝ} {B : ℕ → ℝ} (hB : ∀ j, (2:ℝ) ^ j ≤ R → ∑ w ∈ sh S x j, T w ≤ B j) :
    ∃ J : ℕ, (S.Nonempty → (2:ℝ) ^ J ≤ R) ∧ ∑ w ∈ S, T w ≤ ∑ j ∈ Finset.range (J + 1), if (2:ℝ) ^ j ≤ R then B j else 0 := by
  let f : Z4 → ℕ := fun w => Nat.log 2 (max 1 (nrm (x - w)))
  rcases S.eq_empty_or_nonempty with e | ne
  · subst e
    refine ⟨0, fun h => absurd h (by simp), ?_⟩
    rw [Finset.sum_empty]
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs with h
    · have := hB j h; simpa [sh] using this
    · exact le_rfl
  obtain ⟨w, hw, m⟩ := Finset.exists_max_image S f ne
  refine ⟨f w, fun _ => ?_, ?_⟩
  · have := (mem_sh (S := S) (x := x) (w := w) (j := f w) (Finset.mem_filter.2 ⟨hw, rfl⟩)).2.1
    exact this.trans (hR w hw)
  · rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range (f w + 1)) (g := f) fun v hv => Finset.mem_range.2 (Nat.lt_succ_of_le (m v hv))]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h
    · exact hB j h
    · refine le_of_eq (Finset.sum_eq_zero fun v hv => ?_)
      have := mem_sh (S := S) (x := x) (w := v) (j := j) hv
      exact absurd (this.2.1.trans (hR v this.1)) h

/-- Shells that grow. -/
lemma shells_up (S : Finset Z4) (x : Z4) {R C : ℝ} (hC : 0 ≤ C) (hR0 : 0 ≤ R) (hR : ∀ w ∈ S, rs x w ≤ R) {T : Z4 → ℝ} {q : ℕ} (q0 : q ≠ 0)
    (hB : ∀ j, (2:ℝ) ^ j ≤ R → ∑ w ∈ sh S x j, T w ≤ C * ((2:ℝ) ^ j) ^ q) : ∑ w ∈ S, T w ≤ 2 * C * R ^ q := by
  obtain ⟨J, hJ, h⟩ := shells S x hR hB
  rcases S.eq_empty_or_nonempty with e | ne
  · subst e; simp; positivity
  have geo : ∀ J : ℕ, ∑ j ∈ Finset.range (J + 1), ((2:ℝ) ^ j) ^ q ≤ 2 * ((2:ℝ) ^ J) ^ q := fun J => by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ]
      have : 2 * ((2:ℝ) ^ J) ^ q ≤ ((2:ℝ) ^ (J + 1)) ^ q := by
        rw [pow_succ (2:ℝ) J, mul_pow, mul_comm]
        gcongr
        exact le_self_pow₀ one_le_two q0
      linarith
  calc _ ≤ _ := h
    _ ≤ ∑ j ∈ Finset.range (J + 1), C * ((2:ℝ) ^ j) ^ q := Finset.sum_le_sum fun j _ => by split_ifs <;> [exact le_rfl; positivity]
    _ = C * ∑ j ∈ Finset.range (J + 1), ((2:ℝ) ^ j) ^ q := by rw [Finset.mul_sum]
    _ ≤ C * (2 * ((2:ℝ) ^ J) ^ q) := mul_le_mul_of_nonneg_left (geo J) hC
    _ ≤ C * (2 * R ^ q) := by gcongr; exact hJ ne
    _ = _ := by ring

/-- Shells that shrink. -/
lemma shells_down (S : Finset Z4) (x : Z4) {C r : ℝ} (hC : 0 ≤ C) (r0 : 0 ≤ r) (r1 : r < 1) {T : Z4 → ℝ}
    (hB : ∀ j, ∑ w ∈ sh S x j, T w ≤ C * r ^ j) : ∑ w ∈ S, T w ≤ C * (1 - r)⁻¹ := by
  obtain ⟨J, -, h⟩ := shells S x (R := ∑ w ∈ S, rs x w) (fun w hw => Finset.single_le_sum (f := fun w => rs x w) (fun w _ => zero_le_one.trans (rs_one x w)) hw) fun j _ => hB j
  calc _ ≤ _ := h
    _ ≤ ∑ j ∈ Finset.range (J + 1), C * r ^ j := Finset.sum_le_sum fun j _ => by split_ifs <;> [exact le_rfl; positivity]
    _ = C * ∑ j ∈ Finset.range (J + 1), r ^ j := by rw [Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        rw [← tsum_geometric_of_lt_one r0 r1]
        exact (summable_geometric_of_lt_one r0 r1).sum_le_tsum _ fun _ _ => by positivity

lemma sh_sub (S : Finset Z4) (x : Z4) (j : ℕ) : sh S x j ⊆ S.filter fun w => nrm (x - w) ≤ 2 * 2 ^ j := fun _ hw =>
  Finset.mem_filter.2 ⟨(mem_sh hw).1, (mem_sh hw).2.2.2⟩

/-- A shell with weight `z^γ`. -/
lemma shell_pow {γ : ℝ} (hγ : -1 < γ) : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset Z4), (∀ w ∈ S, 1 ≤ w 3) → ∀ x : Z4, 1 ≤ x 3 → ∀ j : ℕ,
    ∑ w ∈ sh S x j, zz w ^ γ ≤ c * (((2:ℝ) ^ j) ^ 4 * max (zz x) (2 ^ j) ^ γ) := by
  obtain ⟨c, c0, h⟩ := shell_ball hγ
  refine ⟨c, c0, fun S hS x hx j => ?_⟩
  have := h S hS x hx (2 ^ j) Nat.one_le_two_pow
  push_cast at this
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (sh_sub S x j) fun w hw _ => rpow_nonneg ?_ _) this
  have := hS w (Finset.mem_filter.1 hw).1
  unfold zz; exact_mod_cast (by omega : (0:ℤ) ≤ w 3)

/-- The same with `z^{4α}`, for `α > -1/2`. -/
lemma shell_four {α : ℝ} (hα : -1 / 2 < α) : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset Z4), (∀ w ∈ S, 1 ≤ w 3) → ∀ x : Z4, 1 ≤ x 3 → ∀ j : ℕ,
    (4 * (2:ℝ) ^ j ≤ zz x → ∑ w ∈ sh S x j, zz w ^ (4 * α) ≤ c * (((2:ℝ) ^ j) ^ 4 * zz x ^ (4 * α))) ∧
    ∑ w ∈ sh S x j, zz w ^ (4 * α) ≤ c * (((2:ℝ) ^ j) ^ 4 * max (zz x) (2 ^ j) ^ (4 * α + 2 * max (-α) 0)) := by
  obtain ⟨c1, c10, h1⟩ := shell_pow (γ := 0) (by norm_num)
  obtain ⟨c2, c20, h2⟩ := shell_pow (γ := 4 * α + 2 * max (-α) 0) (by rcases max_cases (-α) 0 with h | h <;> linarith)
  refine ⟨c1 * 2 ^ |4 * α| + c2, by positivity, fun S hS x hx j => ?_⟩
  have zx : 1 ≤ zz x := by unfold zz; exact_mod_cast hx
  have zw : ∀ w ∈ sh S x j, 1 ≤ zz w := fun w hw => by unfold zz; exact_mod_cast hS w (mem_sh hw).1
  constructor
  · intro h
    have b := h1 S hS x hx j
    simp only [rpow_zero, mul_one] at b
    have t : ∑ w ∈ sh S x j, zz w ^ (4 * α) ≤ ∑ w ∈ sh S x j, 2 ^ |4 * α| * zz x ^ (4 * α) * 1 := Finset.sum_le_sum fun w hw => by
      have a := zz_le x w
      have a' := zz_le w x
      rw [rs_symm w x] at a'
      have r := (mem_sh hw).2.2.1
      rw [mul_one]
      exact rp_le (by linarith [zw w hw]) (by linarith) one_le_two (by linarith) (by linarith) _
    refine t.trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ 2 ^ |4 * α| * zz x ^ (4 * α) * (c1 * ((2:ℝ) ^ j) ^ 4) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = c1 * 2 ^ |4 * α| * (((2:ℝ) ^ j) ^ 4 * zz x ^ (4 * α)) := by ring
      _ ≤ _ := by gcongr; linarith
  · refine le_trans (Finset.sum_le_sum fun w hw => rpow_le_rpow_of_exponent_le (zw w hw) (by linarith [le_max_right (-α) 0] : 4 * α ≤ 4 * α + 2 * max (-α) 0)) ((h2 S hS x hx j).trans ?_)
    gcongr
    have : 0 ≤ c1 * 2 ^ |4 * α| := by positivity
    linarith

/-! ### The three sums -/

section three
variable {α : ℝ} (hα : -1 / 2 < α)

lemma pw_mul {z : ℝ} (hz : 0 < z) (a b c : ℝ) (h : a + b = c) : z ^ a * z ^ b = z ^ c := by rw [← rpow_add hz, h]

include hα in
/-- The sum in (i), from one point. -/
lemma one_sum : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset Z4), (∀ w ∈ S, 1 ≤ w 3) → ∀ x : Z4, 1 ≤ x 3 → ∀ R : ℝ, 0 ≤ R → (∀ w ∈ S, rs x w ≤ R) →
    ∑ w ∈ S, zz w ^ (2 * α) * gg α x (rs x w) ≤ c * R ^ 2 := by
  obtain ⟨c, c0, h⟩ := shell_pow (γ := 2 * α) (by linarith)
  set k : ℝ := 16 * 4 ^ (2 * |α|) with hk
  have k0 : 0 < k := by positivity
  refine ⟨2 * (k * c), by positivity, fun S hS x hx R R0 hR => shells_up S x (by positivity) R0 hR two_ne_zero fun j _ => ?_⟩
  have zx : 1 ≤ zz x := by unfold zz; exact_mod_cast hx
  set s : ℝ := 2 ^ j with hs
  have s1 : 1 ≤ s := one_le_pow₀ one_le_two
  have m0 : 0 < max (zz x) s := lt_max_of_lt_right (by linarith)
  have t : ∑ w ∈ sh S x j, zz w ^ (2 * α) * gg α x (rs x w) ≤ ∑ w ∈ sh S x j, zz w ^ (2 * α) * (k * gg α x s) := Finset.sum_le_sum fun w hw => by
    have m := mem_sh hw
    have : 0 ≤ zz w := by have := hS w m.1; unfold zz; exact_mod_cast (by omega : (0:ℤ) ≤ w 3)
    exact mul_le_mul_of_nonneg_left (gg_mono (by linarith) zx s1 (rs_one x w) (by linarith [rs_one x w, m.2.1])) (by positivity)
  refine t.trans ?_
  rw [← Finset.sum_mul]
  have g0 := gg_pos α x (by linarith : 0 < s)
  refine (mul_le_mul_of_nonneg_right (h S hS x hx j) (by positivity)).trans (le_of_eq ?_)
  have e := pw_mul m0 (2 * α) (-2 * α) 0 (by ring)
  rw [rpow_zero] at e
  unfold gg
  calc _ = k * c * (s ^ 4 * (s ^ 2)⁻¹) * (max (zz x) s ^ (2 * α) * max (zz x) s ^ (-2 * α)) := by ring
    _ = _ := by rw [e]; field_simp

include hα in
/-- (i). -/
lemma sum_i : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset Z4), (∀ w ∈ S, 1 ≤ w 3) → ∀ x ∈ S, ∀ y ∈ S, ∀ R : ℝ, 0 ≤ R → (∀ v ∈ S, ∀ w ∈ S, rs v w ≤ R) →
    ∑ w ∈ S, Om α x w * Om α w y ≤ c * R ^ 2 * Om α x y := by
  obtain ⟨c, c0, h⟩ := one_sum hα
  set k : ℝ := 2 ^ |α| with hk
  set k' : ℝ := 16 * 4 ^ (2 * |α|) with hk'
  have k0 : 0 < k := by positivity
  have k0' : 0 < k' := by positivity
  refine ⟨2 * (k ^ 3 * k' * c), by positivity, fun S hS x hx y hy R R0 hR => ?_⟩
  have z1 : ∀ w ∈ S, 1 ≤ zz w := fun w hw => by unfold zz; exact_mod_cast hS w hw
  have O := Om_pos α (z1 x hx) (z1 y hy)
  have t : ∀ w ∈ S, Om α x w * Om α w y ≤ k ^ 3 * k' * Om α x y * (zz w ^ (2 * α) * gg α x (rs x w) + zz w ^ (2 * α) * gg α y (rs y w)) := fun w hw => by
    have zx := z1 x hx
    have zy := z1 y hy
    have zw := z1 w hw
    have r1 := rs_one x w
    have r2 := rs_one y w
    have r := rs_one x y
    have tri := rs_tri x y w
    rw [rs_symm w y] at tri
    have a1 := Om_le α zx zw
    have a2 := Om_le α zy zw
    have g1 := gg_pos α x (by linarith : 0 < rs x w)
    have g2 := gg_pos α y (by linarith : 0 < rs y w)
    have e : zz w ^ α * zz w ^ α = zz w ^ (2 * α) := pw_mul (by linarith) _ _ _ (by ring)
    rw [Om_symm α w y]
    have o1 := Om_pos α zx zw
    have o2 := Om_pos α zy zw
    have hx0 : 0 < zz x ^ α := by positivity
    have hy0 : 0 < zz y ^ α := by positivity
    have hw0 : 0 < zz w ^ α := by positivity
    rcases le_total (rs x y) (2 * rs x w) with d | d
    · -- `x w` is long
      have b := gg_mono (by linarith : -1 < α) zx r r1 (by linarith)
      have q := le_Om α zx zy
      calc _ ≤ (k * (zz x ^ α * zz w ^ α * (k' * gg α x (rs x y)))) * (k * (zz y ^ α * zz w ^ α * gg α y (rs y w))) :=
            mul_le_mul (a1.trans (by gcongr)) a2 o2.le (by have := gg_pos α x (by linarith : 0 < rs x y); positivity)
        _ = k ^ 2 * k' * (zz x ^ α * zz y ^ α * gg α x (rs x y)) * ((zz w ^ α * zz w ^ α) * gg α y (rs y w)) := by ring
        _ ≤ k ^ 2 * k' * (k * Om α x y) * ((zz w ^ α * zz w ^ α) * gg α y (rs y w)) := by gcongr
        _ = k ^ 3 * k' * Om α x y * (0 + zz w ^ (2 * α) * gg α y (rs y w)) := by rw [e]; ring
        _ ≤ _ := by gcongr; positivity
    · have b := gg_mono (by linarith : -1 < α) zy r r2 (by linarith)
      have q := le_Om α zy zx
      rw [rs_symm y x, Om_symm α y x] at q
      calc _ ≤ (k * (zz x ^ α * zz w ^ α * gg α x (rs x w))) * (k * (zz y ^ α * zz w ^ α * (k' * gg α y (rs x y)))) :=
            mul_le_mul a1 (a2.trans (by gcongr)) o2.le (by positivity)
        _ = k ^ 2 * k' * (zz y ^ α * zz x ^ α * gg α y (rs x y)) * ((zz w ^ α * zz w ^ α) * gg α x (rs x w)) := by ring
        _ ≤ k ^ 2 * k' * (k * Om α x y) * ((zz w ^ α * zz w ^ α) * gg α x (rs x w)) := by gcongr
        _ = k ^ 3 * k' * Om α x y * (zz w ^ (2 * α) * gg α x (rs x w) + 0) := by rw [e]; ring
        _ ≤ _ := by gcongr; positivity
  refine (Finset.sum_le_sum t).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 := h S hS x (hS x hx) R R0 (hR x hx)
  have h2 := h S hS y (hS y hy) R R0 (hR y hy)
  calc _ ≤ k ^ 3 * k' * Om α x y * (c * R ^ 2 + c * R ^ 2) := by gcongr
    _ = _ := by ring

include hα in
/-- (iii), in the form that is used. -/
lemma sum_iii : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset Z4), (∀ w ∈ S, 1 ≤ w 3) → ∀ x ∈ S, ∀ R : ℝ, 0 ≤ R → (∀ w ∈ S, rs x w ≤ R) →
    ∑ w ∈ S, Om α x w ^ 2 ≤ c * R := by
  obtain ⟨c, c0, h⟩ := shell_pow (γ := 2 * α) (by linarith)
  set k : ℝ := 2 ^ |α| with hk
  set k' : ℝ := 16 * 4 ^ (2 * |α|) with hk'
  have k0 : 0 < k := by positivity
  have k0' : 0 < k' := by positivity
  refine ⟨2 * (k ^ 2 * k' ^ 2 * c), by positivity, fun S hS x hx R R0 hR => ?_⟩
  have z1 : ∀ w ∈ S, 1 ≤ zz w := fun w hw => by unfold zz; exact_mod_cast hS w hw
  have zx := z1 x hx
  refine (shells_up S x (C := k ^ 2 * k' ^ 2 * c) (by positivity) R0 hR one_ne_zero fun j _ => ?_).trans (le_of_eq (by rw [pow_one]))
  set s : ℝ := 2 ^ j with hs
  have s1 : 1 ≤ s := one_le_pow₀ one_le_two
  have s0 : 0 < s := by linarith
  have m0 : 0 < max (zz x) s := lt_max_of_lt_right s0
  have g0 := gg_pos α x s0
  have t : ∑ w ∈ sh S x j, Om α x w ^ 2 ≤ ∑ w ∈ sh S x j, zz w ^ (2 * α) * (k ^ 2 * k' ^ 2 * (zz x ^ (2 * α) * gg α x s ^ 2)) := Finset.sum_le_sum fun w hw => by
    have m := mem_sh hw
    have zw := z1 w m.1
    have b := gg_mono (by linarith : -1 < α) zx s1 (rs_one x w) (by linarith [rs_one x w, m.2.1])
    have a := (Om_le α zx zw).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) k0.le)
    have e : zz w ^ α * zz w ^ α = zz w ^ (2 * α) := pw_mul (by linarith) _ _ _ (by ring)
    have e' : zz x ^ α * zz x ^ α = zz x ^ (2 * α) := pw_mul (by linarith) _ _ _ (by ring)
    refine (pow_le_pow_left₀ (Om_pos α zx zw).le a 2).trans (le_of_eq ?_)
    rw [← e, ← e']; ring
  refine t.trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (h S hS x (hS x hx) j) (by positivity)).trans ?_
  set m := max (zz x) s with hm
  have e1 := pw_mul m0 (-2 * α) (-2 * α) (-4 * α) (by ring)
  have e2 := pw_mul m0 (2 * α) (-4 * α) (-2 * α) (by ring)
  have key : zz x ^ (2 * α) * m ^ (-2 * α) ≤ s := by
    have z0 : 0 < zz x := by linarith
    have mz : m ≤ zz x * s := max_le (by nlinarith) (by nlinarith)
    rcases le_total 0 α with a0 | a0
    · calc _ ≤ m ^ (2 * α) * m ^ (-2 * α) := mul_le_mul_of_nonneg_right (rpow_le_rpow z0.le (le_max_left _ _) (by linarith)) (by positivity)
        _ = 1 := by rw [pw_mul m0 _ _ 0 (by ring), rpow_zero]
        _ ≤ s := s1
    · calc _ ≤ zz x ^ (2 * α) * (zz x * s) ^ (-2 * α) := mul_le_mul_of_nonneg_left (rpow_le_rpow m0.le mz (by linarith)) (by positivity)
        _ = s ^ (-2 * α) := by rw [mul_rpow z0.le s0.le, ← mul_assoc, pw_mul z0 _ _ 0 (by ring), rpow_zero, one_mul]
        _ ≤ s ^ (1:ℝ) := rpow_le_rpow_of_exponent_le s1 (by linarith)
        _ = s := rpow_one s
  unfold gg
  rw [← hm]
  calc _ = k ^ 2 * k' ^ 2 * c * (s ^ 4 * (s ^ 2)⁻¹ ^ 2) * (zz x ^ (2 * α) * (m ^ (2 * α) * (m ^ (-2 * α) * m ^ (-2 * α)))) := by ring
    _ = k ^ 2 * k' ^ 2 * c * (zz x ^ (2 * α) * m ^ (-2 * α)) := by rw [e1, e2]; field_simp
    _ ≤ k ^ 2 * k' ^ 2 * c * s ^ 1 := by rw [pow_one]; gcongr

lemma pos_part (α : ℝ) : 4 * α + 2 * max (-α) 0 = 2 * α + 2 * max α 0 := by
  rcases le_total 0 α with h | h
  · rw [max_eq_right (by linarith : -α ≤ 0), max_eq_left h]; ring
  · rw [max_eq_left (by linarith : 0 ≤ -α), max_eq_right h]; ring

include hα in
/-- The first term in (ii). -/
lemma p_sum : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset Z4), (∀ w ∈ S, 1 ≤ w 3) → ∀ x : Z4, 1 ≤ x 3 →
    ∑ w ∈ S, zz x ^ (2 * α) * (zz w ^ (4 * α) * gg α x (rs x w) ^ 3) ≤ c := by
  obtain ⟨c, c0, h⟩ := shell_four hα
  set k' : ℝ := 16 * 4 ^ (2 * |α|) with hk'
  have k0' : 0 < k' := by positivity
  set θ := min 2 (2 + 4 * α) with hθ
  have θ0 : 0 < θ := lt_min two_pos (by linarith)
  have r1 : (2:ℝ) ^ (-θ) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set F : ℝ := 4 ^ (4 * |α|) with hF
  have F1 : 1 ≤ F := one_le_rpow (by norm_num) (by positivity)
  refine ⟨k' ^ 3 * c * F * (1 - (2:ℝ) ^ (-θ))⁻¹, mul_pos (by positivity) (inv_pos.2 (by linarith)), fun S hS x hx => ?_⟩
  have zx : 1 ≤ zz x := by unfold zz; exact_mod_cast hx
  have z0 : 0 < zz x := by linarith
  refine shells_down S x (by positivity) (by positivity) r1 fun j => ?_
  have ej : ((2:ℝ) ^ (-θ)) ^ j = ((2:ℝ) ^ j) ^ (-θ) := by rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul two_pos.le, ← rpow_mul two_pos.le, mul_comm]
  rw [ej]
  set s : ℝ := 2 ^ j with hs
  have s1 : 1 ≤ s := one_le_pow₀ one_le_two
  have s0 : 0 < s := by linarith
  have m0 : 0 < max (zz x) s := lt_max_of_lt_right s0
  have g0 := gg_pos α x s0
  have t : ∑ w ∈ sh S x j, zz x ^ (2 * α) * (zz w ^ (4 * α) * gg α x (rs x w) ^ 3) ≤ ∑ w ∈ sh S x j, zz w ^ (4 * α) * (k' ^ 3 * (zz x ^ (2 * α) * gg α x s ^ 3)) :=
    Finset.sum_le_sum fun w hw => by
      have m := mem_sh hw
      have zw : 0 ≤ zz w := by have := hS w m.1; unfold zz; exact_mod_cast (by omega : (0:ℤ) ≤ w 3)
      have b := gg_mono (by linarith : -1 < α) zx s1 (rs_one x w) (by linarith [rs_one x w, m.2.1])
      have b' := pow_le_pow_left₀ (gg_pos α x (by linarith [rs_one x w])).le b 3
      calc _ ≤ zz x ^ (2 * α) * (zz w ^ (4 * α) * (k' * gg α x s) ^ 3) := by gcongr
        _ = _ := by ring
  refine t.trans ?_
  rw [← Finset.sum_mul]
  obtain ⟨h1, h2⟩ := h S hS x hx j
  rw [← hs] at h1 h2
  have two : s ^ (-(2:ℝ)) = (s ^ 2)⁻¹ := by rw [rpow_neg s0.le, rpow_two]
  have sθ : (s ^ 2)⁻¹ ≤ s ^ (-θ) := by rw [← two]; exact rpow_le_rpow_of_exponent_le s1 (neg_le_neg (min_le_left _ _))
  set m := max (zz x) s with hm
  by_cases d : 4 * s ≤ zz x
  · have e : m = zz x := max_eq_left (by linarith)
    refine (mul_le_mul_of_nonneg_right (h1 d) (by positivity)).trans ?_
    unfold gg
    rw [← hm, e]
    have e1 : zz x ^ (4 * α) * (zz x ^ (2 * α) * (zz x ^ (-2 * α)) ^ 3) = 1 := by
      rw [← rpow_natCast, ← rpow_mul z0.le, ← rpow_add z0, ← rpow_add z0, ← rpow_zero (zz x)]; congr 1; push_cast; ring
    calc _ = k' ^ 3 * c * (s ^ 4 * (s ^ 2)⁻¹ ^ 3) * (zz x ^ (4 * α) * (zz x ^ (2 * α) * (zz x ^ (-2 * α)) ^ 3)) := by ring
      _ = k' ^ 3 * c * 1 * (s ^ 2)⁻¹ := by rw [e1]; field_simp
      _ ≤ _ := by gcongr
  · rw [not_le] at d
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    have m4 : m ≤ 4 * s := max_le d.le (by linarith)
    have m1 : 1 ≤ m := zx.trans (le_max_left _ _)
    have key : zz x ^ (2 * α) * (m ^ (4 * α + 2 * max (-α) 0) * (m ^ (-2 * α)) ^ 3) * (s ^ 2)⁻¹ ≤ F * s ^ (-θ) := by
      rw [← rpow_natCast (m ^ (-2 * α)), ← rpow_mul m0.le, ← rpow_add m0]
      rcases le_total 0 α with a0 | a0
      · rw [max_eq_right (by linarith : -α ≤ 0)]
        have a : zz x ^ (2 * α) * m ^ (4 * α + 2 * 0 + -2 * α * ((3:ℕ):ℝ)) ≤ 1 := by
          calc _ ≤ m ^ (2 * α) * m ^ (4 * α + 2 * 0 + -2 * α * ((3:ℕ):ℝ)) := mul_le_mul_of_nonneg_right (rpow_le_rpow z0.le (le_max_left _ _) (by linarith)) (by positivity)
            _ = 1 := by rw [pw_mul m0 _ _ 0 (by push_cast; ring), rpow_zero]
        calc _ ≤ 1 * (s ^ 2)⁻¹ := by gcongr
          _ ≤ F * s ^ (-θ) := mul_le_mul F1 sθ (by positivity) (by positivity)
      · rw [max_eq_left (by linarith : 0 ≤ -α)]
        have a : zz x ^ (2 * α) ≤ 1 := rpow_le_one_of_one_le_of_nonpos zx (by linarith)
        have b : m ^ (4 * α + 2 * -α + -2 * α * ((3:ℕ):ℝ)) ≤ F * s ^ (-4 * α) := by
          rw [show 4 * α + 2 * -α + -2 * α * ((3:ℕ):ℝ) = -4 * α by push_cast; ring, hF, abs_of_nonpos a0, show 4 * -α = -4 * α by ring, ← mul_rpow (by norm_num) s0.le]
          exact rpow_le_rpow m0.le m4 (by linarith)
        have e : s ^ (-4 * α) * (s ^ 2)⁻¹ = s ^ (-θ) := by
          rw [← two, pw_mul s0 _ _ (-θ)]; rw [hθ, min_eq_right (by linarith)]; ring
        calc _ ≤ 1 * (F * s ^ (-4 * α)) * (s ^ 2)⁻¹ := by gcongr
          _ = F * (s ^ (-4 * α) * (s ^ 2)⁻¹) := by ring
          _ = _ := by rw [e]
    unfold gg
    rw [← hm]
    calc _ = k' ^ 3 * c * (s ^ 4 * (s ^ 2)⁻¹ ^ 2) * (zz x ^ (2 * α) * (m ^ (4 * α + 2 * max (-α) 0) * (m ^ (-2 * α)) ^ 3) * (s ^ 2)⁻¹) := by ring
      _ = k' ^ 3 * c * 1 * (zz x ^ (2 * α) * (m ^ (4 * α + 2 * max (-α) 0) * (m ^ (-2 * α)) ^ 3) * (s ^ 2)⁻¹) := by congr 2; field_simp
      _ ≤ k' ^ 3 * c * 1 * (F * s ^ (-θ)) := by gcongr
      _ = _ := by ring

/-- The size of the sum below. -/
noncomputable def DD (α : ℝ) (y : Z4) (r : ℝ) : ℝ := if 4 * r ≤ zz y then zz y ^ (2 * α) else r ^ (2 * max α 0)

include hα in
/-- The second term in (ii): the sum. -/
lemma q_sum : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset Z4), (∀ w ∈ S, 1 ≤ w 3) → ∀ y : Z4, 1 ≤ y 3 → ∀ r : ℝ, 1 ≤ r → (∀ w ∈ S, rs y w ≤ r) →
    ∑ w ∈ S, zz w ^ (4 * α) * gg α y (rs y w) ≤ c * (DD α y r * r ^ 2) := by
  obtain ⟨c, c0, h⟩ := shell_four hα
  set k' : ℝ := 16 * 4 ^ (2 * |α|) with hk'
  have k0' : 0 < k' := by positivity
  set F : ℝ := 4 ^ (2 * max α 0) with hF
  have p0 : 0 ≤ max α 0 := le_max_right _ _
  have F1 : 1 ≤ F := one_le_rpow (by norm_num) (by positivity)
  refine ⟨2 * (k' * c * F), by positivity, fun S hS y hy r r1 hr => ?_⟩
  have zy : 1 ≤ zz y := by unfold zz; exact_mod_cast hy
  have z0 : 0 < zz y := by linarith
  have r0 : 0 < r := by linarith
  have D0 : 0 < DD α y r := by unfold DD; split_ifs <;> positivity
  refine (shells_up S y (C := k' * c * F * DD α y r) (by positivity) r0.le hr two_ne_zero fun j jr => ?_).trans (le_of_eq (by ring))
  set s : ℝ := 2 ^ j with hs
  have s1 : 1 ≤ s := one_le_pow₀ one_le_two
  have s0 : 0 < s := by linarith
  have m0 : 0 < max (zz y) s := lt_max_of_lt_right s0
  have g0 := gg_pos α y s0
  have t : ∑ w ∈ sh S y j, zz w ^ (4 * α) * gg α y (rs y w) ≤ ∑ w ∈ sh S y j, zz w ^ (4 * α) * (k' * gg α y s) := Finset.sum_le_sum fun w hw => by
    have m := mem_sh hw
    have zw : 0 ≤ zz w := by have := hS w m.1; unfold zz; exact_mod_cast (by omega : (0:ℤ) ≤ w 3)
    exact mul_le_mul_of_nonneg_left (gg_mono (by linarith) zy s1 (rs_one y w) (by linarith [rs_one y w, m.2.1])) (by positivity)
  refine t.trans ?_
  rw [← Finset.sum_mul]
  obtain ⟨h1, h2⟩ := h S hS y hy j
  rw [← hs] at h1 h2
  set m := max (zz y) s with hm
  have big : ∀ u : ℝ, 0 < u → u ≤ 4 * r → u ^ (2 * max α 0) ≤ F * r ^ (2 * max α 0) := fun u u0 ur => by
    rw [hF, ← mul_rpow (by norm_num) r0.le]; exact rpow_le_rpow u0.le ur (by linarith)
  by_cases d : 4 * s ≤ zz y
  · have e : m = zz y := max_eq_left (by linarith)
    refine (mul_le_mul_of_nonneg_right (h1 d) (by positivity)).trans ?_
    have dd : zz y ^ (2 * α) ≤ F * DD α y r := by
      unfold DD
      split_ifs with q
      · exact le_mul_of_one_le_left (by positivity) F1
      · exact (rpow_le_rpow_of_exponent_le zy (by linarith [le_max_left α 0])).trans (big _ z0 (not_le.1 q).le)
    unfold gg
    rw [← hm, e]
    calc _ = k' * c * (s ^ 4 * (s ^ 2)⁻¹) * (zz y ^ (4 * α) * zz y ^ (-2 * α)) := by ring
      _ = k' * c * zz y ^ (2 * α) * s ^ 2 := by rw [pw_mul z0 _ _ (2 * α) (by ring)]; field_simp
      _ ≤ k' * c * (F * DD α y r) * s ^ 2 := by gcongr
      _ = _ := by ring
  · rw [not_le] at d
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    have dd : m ^ (2 * max α 0) ≤ F * DD α y r := by
      unfold DD
      rw [ite_eq_right (by linarith)]
      exact big _ m0 (max_le (by linarith) (by linarith))
    unfold gg
    rw [← hm, pos_part]
    calc _ = k' * c * (s ^ 4 * (s ^ 2)⁻¹) * (m ^ (2 * α + 2 * max α 0) * m ^ (-2 * α)) := by ring
      _ = k' * c * m ^ (2 * max α 0) * s ^ 2 := by rw [pw_mul m0 _ _ (2 * max α 0) (by ring)]; field_simp
      _ ≤ k' * c * (F * DD α y r) * s ^ 2 := by gcongr
      _ = _ := by ring

include hα in
/-- The second term in (ii): the factor in front. -/
lemma q_key {x y : Z4} (zx : 1 ≤ zz x) (zy : 1 ≤ zz y) : zz x ^ (2 * α) * gg α y (rs x y) ^ 2 * (DD α y (rs x y) * rs x y ^ 2)
    ≤ 5 ^ (2 * |α|) * 4 ^ (4 * |α|) := by
  have r1 := rs_one x y
  have a := zz_le x y
  have b := zz_le y x
  rw [rs_symm y x] at b
  set r := rs x y with hr
  have r0 : 0 < r := by linarith
  have x0 : 0 < zz x := by linarith
  have y0 : 0 < zz y := by linarith
  have A1 : (1:ℝ) ≤ 5 ^ (2 * |α|) := one_le_rpow (by norm_num) (by positivity)
  have A2 : (1:ℝ) ≤ 4 ^ (4 * |α|) := one_le_rpow (by norm_num) (by positivity)
  have ri : (r ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ r1)
  unfold DD gg
  split_ifs with d
  · rw [max_eq_left (by linarith : r ≤ zz y)]
    have e : zz x ^ (2 * α) ≤ 5 ^ (2 * |α|) * zz y ^ (2 * α) := by
      have := rp_le x0 y0 (by norm_num : (1:ℝ) ≤ 5) (by linarith) (by linarith) (2 * α)
      rwa [abs_mul, abs_two] at this
    have e1 : zz y ^ (2 * α) * ((zz y ^ (-2 * α)) ^ 2 * zz y ^ (2 * α)) = 1 := by
      rw [← rpow_natCast, ← rpow_mul y0.le, ← rpow_add y0, ← rpow_add y0, ← rpow_zero (zz y)]; congr 1; push_cast; ring
    calc _ ≤ 5 ^ (2 * |α|) * zz y ^ (2 * α) * ((r ^ 2)⁻¹ * zz y ^ (-2 * α)) ^ 2 * (zz y ^ (2 * α) * r ^ 2) := by gcongr
      _ = 5 ^ (2 * |α|) * ((r ^ 2)⁻¹ ^ 2 * r ^ 2) * (zz y ^ (2 * α) * ((zz y ^ (-2 * α)) ^ 2 * zz y ^ (2 * α))) := by ring
      _ = 5 ^ (2 * |α|) * (r ^ 2)⁻¹ := by rw [e1]; field_simp
      _ ≤ 5 ^ (2 * |α|) * 4 ^ (4 * |α|) := by gcongr; linarith
  · rw [not_le] at d
    set m := max (zz y) r with hm
    have m0 : 0 < m := lt_max_of_lt_right r0
    have mr : r ≤ m := le_max_right _ _
    have p0 : 0 ≤ max α 0 := le_max_right _ _
    have pa : max α 0 ≤ |α| := max_le (le_abs_self _) (abs_nonneg _)
    have e : zz x ^ (2 * α) ≤ 5 ^ (2 * |α|) * r ^ (2 * max α 0) := by
      calc _ ≤ zz x ^ (2 * max α 0) := rpow_le_rpow_of_exponent_le zx (by linarith [le_max_left α 0])
        _ ≤ (5 * r) ^ (2 * max α 0) := rpow_le_rpow x0.le (by linarith) (by linarith)
        _ = 5 ^ (2 * max α 0) * r ^ (2 * max α 0) := mul_rpow (by norm_num) r0.le
        _ ≤ _ := by gcongr; norm_num
    have f : (m ^ (-2 * α)) ^ 2 ≤ 4 ^ (4 * |α|) * r ^ (-4 * α) := by
      have := rp_le m0 r0 (by norm_num : (1:ℝ) ≤ 4) (max_le (by linarith) (by linarith)) (by linarith) (-4 * α)
      rw [abs_mul, show |(-4:ℝ)| = 4 by norm_num] at this
      rw [← rpow_natCast, ← rpow_mul m0.le, show -2 * α * ((2:ℕ):ℝ) = -4 * α by push_cast; ring]
      exact this
    have two : (r ^ 2)⁻¹ = r ^ (-(2:ℝ)) := by rw [rpow_neg r0.le, rpow_two]
    have g : r ^ (2 * max α 0) * (r ^ (-4 * α) * (r ^ (2 * max α 0) * (r ^ 2)⁻¹)) ≤ 1 := by
      rw [two, ← rpow_add r0, ← rpow_add r0, ← rpow_add r0]
      refine rpow_le_one_of_one_le_of_nonpos r1 ?_
      rcases max_cases α 0 with h | h <;> linarith
    calc _ ≤ 5 ^ (2 * |α|) * r ^ (2 * max α 0) * ((r ^ 2)⁻¹ * m ^ (-2 * α)) ^ 2 * (r ^ (2 * max α 0) * r ^ 2) := by gcongr
      _ = 5 ^ (2 * |α|) * r ^ (2 * max α 0) * ((r ^ 2)⁻¹ ^ 2 * r ^ 2) * r ^ (2 * max α 0) * (m ^ (-2 * α)) ^ 2 := by ring
      _ ≤ 5 ^ (2 * |α|) * r ^ (2 * max α 0) * ((r ^ 2)⁻¹ ^ 2 * r ^ 2) * r ^ (2 * max α 0) * (4 ^ (4 * |α|) * r ^ (-4 * α)) := by gcongr
      _ = 5 ^ (2 * |α|) * 4 ^ (4 * |α|) * (r ^ (2 * max α 0) * (r ^ (-4 * α) * (r ^ (2 * max α 0) * (r ^ 2)⁻¹))) := by field_simp
      _ ≤ 5 ^ (2 * |α|) * 4 ^ (4 * |α|) * 1 := by gcongr
      _ = _ := mul_one _

include hα in
/-- (ii). The constant does not depend on the set of sites. -/
lemma sum_ii : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset Z4), (∀ w ∈ S, 1 ≤ w 3) → ∀ x ∈ S, ∀ y ∈ S, ∑ w ∈ S, Om α x w ^ 3 * Om α w y ≤ c * Om α x y := by
  obtain ⟨c1, c10, h1⟩ := p_sum hα
  obtain ⟨c2, c20, h2⟩ := q_sum hα
  set k : ℝ := 2 ^ |α| with hk
  set k' : ℝ := 16 * 4 ^ (2 * |α|) with hk'
  set K : ℝ := 5 ^ (2 * |α|) * 4 ^ (4 * |α|) with hK
  have k0 : 0 < k := by positivity
  have k0' : 0 < k' := by positivity
  have K0 : 0 < K := by positivity
  refine ⟨k ^ 5 * k' * c1 + k ^ 5 * k' ^ 3 * k ^ 4 * (c2 * K), by positivity, fun S hS x hx y hy => ?_⟩
  have z1 : ∀ w ∈ S, 1 ≤ zz w := fun w hw => by unfold zz; exact_mod_cast hS w hw
  have zx := z1 x hx
  have zy := z1 y hy
  have r := rs_one x y
  have O := Om_pos α zx zy
  have hx0 : 0 < zz x ^ α := by positivity
  have hy0 : 0 < zz y ^ α := by positivity
  have qx := le_Om α zx zy
  have qy := le_Om α zy zx
  rw [rs_symm y x, Om_symm α y x] at qy
  have gx := gg_pos α x (by linarith : 0 < rs x y)
  have gy := gg_pos α y (by linarith : 0 < rs x y)
  have ex : zz x ^ α * zz x ^ α = zz x ^ (2 * α) := pw_mul (by linarith) _ _ _ (by ring)
  -- the two points of view agree
  have cmp : gg α x (rs x y) ≤ k ^ 2 * gg α y (rs x y) := by
    have u := Om_le α zy zx
    rw [rs_symm y x, Om_symm α y x] at u
    have v := qx.trans (mul_le_mul_of_nonneg_left u k0.le)
    refine le_of_mul_le_mul_left (v.trans (le_of_eq ?_)) (mul_pos hx0 hy0)
    ring
  have t : ∀ w ∈ S, Om α x w ^ 3 * Om α w y ≤ k ^ 5 * k' * Om α x y * (zz x ^ (2 * α) * (zz w ^ (4 * α) * gg α x (rs x w) ^ 3))
      + if rs y w ≤ rs x y then k ^ 5 * k' ^ 3 * k ^ 4 * Om α x y * (zz x ^ (2 * α) * gg α y (rs x y) ^ 2) * (zz w ^ (4 * α) * gg α y (rs y w)) else 0 := fun w hw => by
    have zw := z1 w hw
    have r1 := rs_one x w
    have r2 := rs_one y w
    have tri := rs_tri x y w
    have tri2 := rs_tri x w y
    rw [rs_symm w y] at tri
    have a1 := Om_le α zx zw
    have a2 := Om_le α zy zw
    have g1 := gg_pos α x (by linarith : 0 < rs x w)
    have g2 := gg_pos α y (by linarith : 0 < rs y w)
    have hw0 : 0 < zz w ^ α := by positivity
    have e : (zz w ^ α) ^ 4 = zz w ^ (4 * α) := by rw [← rpow_natCast, ← rpow_mul (by linarith)]; congr 1; push_cast; ring
    rw [Om_symm α w y]
    have o1 := Om_pos α zx zw
    have o2 := Om_pos α zy zw
    rcases le_total (rs x y) (2 * rs y w) with d | d
    · have b := gg_mono (by linarith : -1 < α) zy r r2 (by linarith)
      refine le_trans ?_ (le_add_of_nonneg_right (by split_ifs <;> positivity))
      calc _ ≤ (k * (zz x ^ α * zz w ^ α * gg α x (rs x w))) ^ 3 * (k * (zz y ^ α * zz w ^ α * (k' * gg α y (rs x y)))) :=
            mul_le_mul (pow_le_pow_left₀ o1.le a1 3) (a2.trans (by gcongr)) o2.le (by positivity)
        _ = k ^ 4 * k' * (zz y ^ α * zz x ^ α * gg α y (rs x y)) * ((zz x ^ α * zz x ^ α) * ((zz w ^ α) ^ 4 * gg α x (rs x w) ^ 3)) := by ring
        _ ≤ k ^ 4 * k' * (k * Om α x y) * ((zz x ^ α * zz x ^ α) * ((zz w ^ α) ^ 4 * gg α x (rs x w) ^ 3)) := by gcongr
        _ = _ := by rw [e, ex]; ring
    · have b := gg_mono (by linarith : -1 < α) zx r r1 (by linarith)
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [ite_eq_left (by linarith)]
      calc _ ≤ (k * (zz x ^ α * zz w ^ α * (k' * gg α x (rs x y)))) ^ 3 * (k * (zz y ^ α * zz w ^ α * gg α y (rs y w))) :=
            mul_le_mul (pow_le_pow_left₀ o1.le (a1.trans (by gcongr)) 3) a2 o2.le (by positivity)
        _ = k ^ 4 * k' ^ 3 * (zz x ^ α * zz y ^ α * gg α x (rs x y)) * ((zz x ^ α * zz x ^ α) * gg α x (rs x y) ^ 2) * ((zz w ^ α) ^ 4 * gg α y (rs y w)) := by ring
        _ ≤ k ^ 4 * k' ^ 3 * (k * Om α x y) * ((zz x ^ α * zz x ^ α) * (k ^ 2 * gg α y (rs x y)) ^ 2) * ((zz w ^ α) ^ 4 * gg α y (rs y w)) := by gcongr
        _ = _ := by rw [e, ex]; ring
  refine (Finset.sum_le_sum t).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, add_mul]
  refine add_le_add ?_ ?_
  · rw [← Finset.mul_sum]
    have := h1 S hS x (hS x hx)
    calc _ ≤ k ^ 5 * k' * Om α x y * c1 := by gcongr
      _ = _ := by ring
  · have a := h2 (S.filter fun w => rs y w ≤ rs x y) (fun w hw => hS w (Finset.mem_filter.1 hw).1) y (hS y hy) (rs x y) r fun w hw => (Finset.mem_filter.1 hw).2
    have b := q_key hα zx zy
    rw [← Finset.mul_sum]
    calc _ ≤ k ^ 5 * k' ^ 3 * k ^ 4 * Om α x y * (zz x ^ (2 * α) * gg α y (rs x y) ^ 2) * (c2 * (DD α y (rs x y) * rs x y ^ 2)) :=
          mul_le_mul_of_nonneg_left a (by positivity)
      _ = k ^ 5 * k' ^ 3 * k ^ 4 * Om α x y * c2 * (zz x ^ (2 * α) * gg α y (rs x y) ^ 2 * (DD α y (rs x y) * rs x y ^ 2)) := by ring
      _ ≤ k ^ 5 * k' ^ 3 * k ^ 4 * Om α x y * c2 * K := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by ring

end three

end DSTriviality.Weak4
