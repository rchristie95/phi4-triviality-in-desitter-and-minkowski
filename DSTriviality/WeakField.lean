module

public import DSTriviality.WeakSums

/-!
# Sums of the kernel `Ω` against a test function

`X` is a set of sites at distance of order `L` from the wall and from the point `(0,0,0,L)`.
`src_sum`: the sum of `Ω(x,u)` over `x ∈ X`.  `quart_sum`: the sum of its fourth power over all `u`.  `two_sum`: the double sum over `X`.
-/

@[expose] public section

open Filter Topology Real
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm)

namespace DSTriviality.Weak4

/-- A point at height `L`. -/
def oo (L : ℕ) : Z4 := fun i => if i = 3 then (L : ℤ) else 0

/-- `X` lies in the bulk, on the scale `L`. -/
structure Bulk (X : Finset Z4) (L : ℕ) (K : ℝ) : Prop where
  up : ∀ x ∈ X, rs (oo L) x ≤ K * L
  lo : ∀ x ∈ X, (L : ℝ) ≤ K * zz x

/-- The distance from `(0,0,0,L)`, at least `L`. -/
noncomputable def rr (L : ℕ) (u : Z4) : ℝ := max (L : ℝ) (rs (oo L) u)

lemma zz_oo (L : ℕ) : zz (oo L) = L := by simp [zz, oo]

/-- The sum of `|x-u|⁻²`. -/
lemma inv_sum : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset Z4), (∀ w ∈ S, 1 ≤ w 3) → ∀ x : Z4, 1 ≤ x 3 → ∀ R : ℝ, 0 ≤ R → (∀ w ∈ S, rs x w ≤ R) →
    ∑ w ∈ S, (rs x w ^ 2)⁻¹ ≤ c * R ^ 2 := by
  obtain ⟨c, c0, h⟩ := one_sum (α := 0) (by norm_num)
  refine ⟨c, c0, fun S hS x hx R R0 hR => (Finset.sum_congr rfl fun w _ => ?_).trans_le (h S hS x hx R R0 hR)⟩
  simp [gg]

lemma card_ball : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset Z4), (∀ w ∈ S, 1 ≤ w 3) → ∀ x : Z4, 1 ≤ x 3 → ∀ R : ℝ, 1 ≤ R → (∀ w ∈ S, rs x w ≤ R) → (S.card : ℝ) ≤ c * R ^ 4 := by
  obtain ⟨c, c0, h⟩ := shell_ball (γ := 0) (by norm_num)
  refine ⟨c * 2 ^ 4, by positivity, fun S hS x hx R R1 hR => ?_⟩
  have n1 : 1 ≤ ⌈R⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have a := h S hS x hx ⌈R⌉₊ n1
  have b := Nat.le_ceil R
  have d := Nat.ceil_lt_add_one (by linarith : 0 ≤ R)
  have e : S.filter (fun w => nrm (x - w) ≤ 2 * ⌈R⌉₊) = S := Finset.filter_true_of_mem fun w hw => by
    have h1 : (nrm (x - w) : ℝ) ≤ rs x w := le_max_right _ _
    have h2 : (nrm (x - w) : ℝ) ≤ ⌈R⌉₊ := (h1.trans (hR w hw)).trans b
    have : nrm (x - w) ≤ ⌈R⌉₊ := by exact_mod_cast h2
    omega
  rw [e] at a
  simp only [rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at a
  calc _ ≤ _ := a
    _ ≤ c * (2 * R) ^ 4 := by gcongr; linarith
    _ = _ := by ring

variable {α : ℝ} (hα : -1 / 2 < α)

/-- **The sum over the source.** -/
lemma src_sum {K : ℝ} (hK : 1 ≤ K) : ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ), 1 ≤ L → ∀ (X : Finset Z4), (∀ x ∈ X, 1 ≤ x 3) → Bulk X L K → ∀ u : Z4, 1 ≤ u 3 →
    ∑ x ∈ X, Om α x u ≤ c * ((L : ℝ) ^ (4 + α) * zz u ^ α * rr L u ^ (-2 - 2 * α)) := by
  obtain ⟨c1, c10, h1⟩ := inv_sum
  obtain ⟨c2, c20, h2⟩ := card_ball
  set k : ℝ := 2 ^ |α| with hk
  set K' : ℝ := 2 * K ^ 2 with hK'
  have k0 : 0 < k := by positivity
  have K0 : 0 < K := by linarith
  have K1' : 1 ≤ K' := by rw [hK']; nlinarith
  have KK : K ≤ K' := by rw [hK']; nlinarith
  set k1 : ℝ := K' ^ |α| with hk1
  set k2 : ℝ := K' ^ |-2 * α| with hk2
  have k10 : 0 < k1 := by positivity
  have k20 : 0 < k2 := by positivity
  refine ⟨k * k1 * k2 * (c1 * (3 * K) ^ 2 * (2 * K) ^ 2 + 4 * c2 * K ^ 4), by positivity, fun L hL X hX B u hu => ?_⟩
  have L1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have L0 : (0:ℝ) < L := by linarith
  have zu : 1 ≤ zz u := by unfold zz; exact_mod_cast hu
  have oo1 : 1 ≤ oo L 3 := by simp [oo]; exact_mod_cast hL
  set r := rr L u with hr
  have rL : (L : ℝ) ≤ r := le_max_left _ _
  have ro : rs (oo L) u ≤ r := le_max_right _ _
  have r0 : 0 < r := by linarith
  -- one term
  have t : ∀ x ∈ X, Om α x u ≤ k * k1 * k2 * ((L : ℝ) ^ α * zz u ^ α * r ^ (-2 * α)) * (rs u x ^ 2)⁻¹ := fun x hx => by
    have zx : 1 ≤ zz x := by unfold zz; exact_mod_cast hX x hx
    have a1 := B.up x hx
    have a2 := B.lo x hx
    have a3 := rs_one x u
    have a4 := zz_le x (oo L)
    rw [zz_oo, rs_symm] at a4
    have a5 := rs_tri x u (oo L)
    rw [rs_symm x (oo L)] at a5
    have a6 := rs_tri (oo L) u x
    have e1 : zz x ^ α ≤ k1 * (L : ℝ) ^ α := rp_le (by linarith) L0 K1' (by nlinarith) (a2.trans (by gcongr)) α
    have m0 : 0 < max (zz x) (rs x u) := lt_max_of_lt_left (by linarith)
    have e2 : max (zz x) (rs x u) ^ (-2 * α) ≤ k2 * r ^ (-2 * α) := by
      refine rp_le m0 r0 K1' (max_le ?_ ?_) (max_le ?_ ?_) _
      · nlinarith
      · nlinarith
      · refine a2.trans ?_
        gcongr; exact le_max_left _ _
      · refine a6.trans ?_
        have b1 := le_max_left (zz x) (rs x u)
        have b2 := le_max_right (zz x) (rs x u)
        have b3 : K * L ≤ K ^ 2 * max (zz x) (rs x u) := by
          calc K * L ≤ K * (K * zz x) := by gcongr
            _ = K ^ 2 * zz x := by ring
            _ ≤ _ := by gcongr
        nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : (1:ℝ) ≤ K ^ 2) m0.le]
    refine (Om_le α zx zu).trans ?_
    unfold gg
    rw [rs_symm u x]
    calc _ ≤ k * (k1 * (L : ℝ) ^ α * zz u ^ α * ((rs x u ^ 2)⁻¹ * (k2 * r ^ (-2 * α)))) := by gcongr
      _ = _ := by ring
  -- the sum of the inverse squares
  have s : ∑ x ∈ X, (rs u x ^ 2)⁻¹ ≤ (c1 * (3 * K) ^ 2 * (2 * K) ^ 2 + 4 * c2 * K ^ 4) * ((L : ℝ) ^ 4 * (r ^ 2)⁻¹) := by
    by_cases d : rs (oo L) u ≤ 2 * K * L
    · have a := h1 X hX u hu (3 * K * L) (by positivity) fun x hx => by
        have := rs_tri u x (oo L)
        rw [rs_symm u (oo L)] at this
        linarith [B.up x hx]
      have rK : r ≤ 2 * K * L := max_le (by nlinarith) d
      have : (1:ℝ) ≤ (2 * K) ^ 2 * L ^ 2 * (r ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul, ← mul_pow]; gcongr
      calc _ ≤ c1 * (3 * K * L) ^ 2 * 1 := by rw [mul_one]; exact a
        _ ≤ c1 * (3 * K * L) ^ 2 * ((2 * K) ^ 2 * L ^ 2 * (r ^ 2)⁻¹) := by gcongr
        _ = (c1 * (3 * K) ^ 2 * (2 * K) ^ 2) * ((L : ℝ) ^ 4 * (r ^ 2)⁻¹) := by ring
        _ ≤ _ := by gcongr; linarith [(by positivity : 0 ≤ 4 * c2 * K ^ 4)]
    · rw [not_le] at d
      have re : r = rs (oo L) u := max_eq_right (by nlinarith)
      have a : ∀ x ∈ X, (rs u x ^ 2)⁻¹ ≤ 4 * (r ^ 2)⁻¹ := fun x hx => by
        have h := rs_tri (oo L) u x
        have h' := B.up x hx
        rw [rs_symm x u] at h
        have h2 : r ≤ 2 * rs u x := by rw [re]; linarith
        rw [← div_eq_mul_inv, inv_le_comm₀ (by have := rs_one u x; positivity) (by positivity), inv_div, div_le_iff₀ (by norm_num)]
        nlinarith
      have b := h2 X hX (oo L) oo1 (K * L) (by nlinarith) B.up
      calc _ ≤ X.card • (4 * (r ^ 2)⁻¹) := Finset.sum_le_card_nsmul _ _ _ a
        _ = X.card * (4 * (r ^ 2)⁻¹) := nsmul_eq_mul _ _
        _ ≤ c2 * (K * L) ^ 4 * (4 * (r ^ 2)⁻¹) := by gcongr
        _ = (4 * c2 * K ^ 4) * ((L : ℝ) ^ 4 * (r ^ 2)⁻¹) := by ring
        _ ≤ _ := by gcongr; linarith [(by positivity : 0 ≤ c1 * (3 * K) ^ 2 * (2 * K) ^ 2)]
  refine (Finset.sum_le_sum t).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left s (by positivity)).trans (le_of_eq ?_)
  have e1 : (L : ℝ) ^ (4 + α) = (L : ℝ) ^ 4 * (L : ℝ) ^ α := by rw [rpow_add L0]; norm_cast
  have e2 : r ^ (-2 - 2 * α) = (r ^ 2)⁻¹ * r ^ (-2 * α) := by
    rw [show -2 - 2 * α = -(2:ℝ) + -2 * α by ring, rpow_add r0, rpow_neg r0.le, rpow_two]
  rw [e1, e2]; ring

include hα in
/-- **The double sum over the source.** -/
lemma two_sum {K : ℝ} (hK : 1 ≤ K) : ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ), 1 ≤ L → ∀ (X : Finset Z4), (∀ x ∈ X, 1 ≤ x 3) → Bulk X L K →
    ∑ y ∈ X, ∑ x ∈ X, Om α x y ≤ c * (L : ℝ) ^ 6 := by
  obtain ⟨c1, c10, h1⟩ := src_sum (α := α) hK
  obtain ⟨c2, c20, h2⟩ := card_ball
  set K' : ℝ := 2 * K with hK'
  have K0 : 0 < K := by linarith
  set k1 : ℝ := K' ^ |α| with hk1
  set k2 : ℝ := K' ^ |-2 - 2 * α| with hk2
  refine ⟨c2 * K ^ 4 * (c1 * (k1 * k2)), by positivity, fun L hL X hX B => ?_⟩
  have L1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have L0 : (0:ℝ) < L := by linarith
  have oo1 : 1 ≤ oo L 3 := by simp [oo]; exact_mod_cast hL
  have t : ∀ y ∈ X, ∑ x ∈ X, Om α x y ≤ c1 * (k1 * k2) * (L : ℝ) ^ 2 := fun y hy => by
    refine (h1 L hL X hX B y (hX y hy)).trans ?_
    have a1 := B.up y hy
    have a2 := B.lo y hy
    have zy : 1 ≤ zz y := by unfold zz; exact_mod_cast hX y hy
    have a4 := zz_le y (oo L)
    rw [zz_oo, rs_symm] at a4
    have e1 : zz y ^ α ≤ k1 * (L : ℝ) ^ α := rp_le (by linarith) L0 (by rw [hK']; linarith) (by nlinarith) (by nlinarith) α
    have r0 : 0 < rr L y := lt_max_of_lt_left L0
    have e2 : rr L y ^ (-2 - 2 * α) ≤ k2 * (L : ℝ) ^ (-2 - 2 * α) := rp_le r0 L0 (by rw [hK']; linarith) (max_le (by nlinarith) (by nlinarith))
      ((le_max_left _ _).trans (by have : rr L y ≤ K' * rr L y := le_mul_of_one_le_left r0.le (by rw [hK']; linarith)
                                   exact this)) _
    calc _ ≤ c1 * ((L : ℝ) ^ (4 + α) * (k1 * (L : ℝ) ^ α) * (k2 * (L : ℝ) ^ (-2 - 2 * α))) := by gcongr
      _ = c1 * (k1 * k2) * ((L : ℝ) ^ (4 + α) * (L : ℝ) ^ α * (L : ℝ) ^ (-2 - 2 * α)) := by ring
      _ = _ := by rw [← rpow_add L0, ← rpow_add L0, show 4 + α + α + (-2 - 2 * α) = (2:ℝ) by ring, rpow_two]
  refine (Finset.sum_le_card_nsmul _ _ _ t).trans ?_
  rw [nsmul_eq_mul]
  calc _ ≤ c2 * (K * L) ^ 4 * (c1 * (k1 * k2) * (L : ℝ) ^ 2) := by gcongr; exact h2 X hX (oo L) oo1 (K * L) (by nlinarith) B.up
    _ = _ := by ring

/-- A sum over scales with a maximum at `L`. -/
lemma peak_sum {L : ℝ} (hL : 0 < L) (n : ℕ) : ∑ j ∈ Finset.range n, min ((2:ℝ) ^ j) (L ^ 2 / 2 ^ j) ≤ 6 * L := by
  set ψ : ℕ → ℝ := fun j => 6 * L * ((2:ℝ) ^ j / (2 ^ j + L)) with hψ
  have s : ∀ j, min ((2:ℝ) ^ j) (L ^ 2 / 2 ^ j) ≤ ψ (j + 1) - ψ j := fun j => by
    set x : ℝ := 2 ^ j with hx
    have x0 : 0 < x := by positivity
    have e : ψ (j + 1) - ψ j = 6 * L ^ 2 * x / ((2 * x + L) * (x + L)) := by
      simp only [hψ, pow_succ, ← hx]; field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    rcases le_total x L with h | h
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
      have : (2 * x + L) * (x + L) ≤ 6 * L ^ 2 := by nlinarith
      nlinarith
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ x0]
      have : (2 * x + L) * (x + L) ≤ 6 * (x * x) := by nlinarith
      nlinarith [sq_nonneg L]
  refine (Finset.sum_le_sum fun j _ => s j).trans ?_
  rw [Finset.sum_range_sub]
  have a : ψ n ≤ 6 * L := by
    simp only [hψ]
    refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have b : 0 ≤ ψ 0 := by simp only [hψ]; positivity
  linarith

include hα in
/-- **The fourth power.** The sum over all sites is at most of order `L`. -/
lemma quart_sum {K : ℝ} (hK : 1 ≤ K) : ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ), 1 ≤ L → ∀ (X S : Finset Z4), (∀ x ∈ X, 1 ≤ x 3) → (∀ u ∈ S, 1 ≤ u 3) → Bulk X L K →
    ∑ u ∈ S, (((L : ℝ) ^ 3)⁻¹ * ∑ x ∈ X, Om α x u) ^ 4 ≤ c * L := by
  obtain ⟨c1, c10, h1⟩ := src_sum (α := α) hK
  obtain ⟨c2, c20, h2⟩ := shell_four hα
  have ex : 1 ≤ 4 + 4 * α - 2 * max (-α) 0 := by rcases max_cases (-α) 0 with h | h <;> linarith
  have b0 : 0 ≤ max (-α) 0 := le_max_right _ _
  have b1 : 2 * max (-α) 0 ≤ 1 := by rcases max_cases (-α) 0 with h | h <;> linarith
  set g := 4 * α + 2 * max (-α) 0 with hg
  refine ⟨c1 ^ 4 * c2 * 6, by positivity, fun L hL X S hX hS B => ?_⟩
  have L1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have L0 : (0:ℝ) < L := by linarith
  have oo1 : 1 ≤ oo L 3 := by simp [oo]; exact_mod_cast hL
  have O0 : ∀ u ∈ S, 0 ≤ ∑ x ∈ X, Om α x u := fun u hu => Finset.sum_nonneg fun x hx =>
    (Om_pos α (by unfold zz; exact_mod_cast hX x hx) (by unfold zz; exact_mod_cast hS u hu)).le
  obtain ⟨n, -, h⟩ := shells S (oo L) (R := ∑ w ∈ S, rs (oo L) w) (fun w hw => Finset.single_le_sum (f := fun w => rs (oo L) w) (fun w _ => zero_le_one.trans (rs_one _ w)) hw)
    (T := fun u => (((L : ℝ) ^ 3)⁻¹ * ∑ x ∈ X, Om α x u) ^ 4) (B := fun j => c1 ^ 4 * c2 * min ((2:ℝ) ^ j) ((L:ℝ) ^ 2 / 2 ^ j)) fun j _ => by
    set s : ℝ := 2 ^ j with hs
    have s1 : 1 ≤ s := one_le_pow₀ one_le_two
    have s0 : 0 < s := by linarith
    set M := max (L : ℝ) s with hM
    have M0 : 0 < M := lt_max_of_lt_left L0
    have t : ∀ u ∈ sh S (oo L) j, (((L : ℝ) ^ 3)⁻¹ * ∑ x ∈ X, Om α x u) ^ 4 ≤ zz u ^ (4 * α) * (c1 ^ 4 * ((L : ℝ) ^ (4 + 4 * α) * M ^ (-8 - 8 * α))) := fun u hu => by
      have m := mem_sh hu
      have zu : 1 ≤ zz u := by unfold zz; exact_mod_cast hS u m.1
      have a := h1 L hL X hX B u (hS u m.1)
      have Mr : M ≤ rr L u := max_le_max le_rfl m.2.1
      have q : rr L u ^ (-2 - 2 * α) ≤ M ^ (-2 - 2 * α) := rpow_le_rpow_of_nonpos M0 Mr (by linarith)
      have a' := pow_le_pow_left₀ (mul_nonneg (by positivity) (O0 u m.1)) (mul_le_mul_of_nonneg_left (a.trans (by gcongr : _ ≤ c1 * ((L : ℝ) ^ (4 + α) * zz u ^ α * M ^ (-2 - 2 * α)))) (by positivity : 0 ≤ ((L : ℝ) ^ 3)⁻¹)) 4
      refine a'.trans (le_of_eq ?_)
      have e1 : ((L : ℝ) ^ 3)⁻¹ ^ 4 * ((L : ℝ) ^ (4 + α)) ^ 4 = (L : ℝ) ^ (4 + 4 * α) := by
        rw [← rpow_natCast (L:ℝ) 3, ← rpow_neg L0.le, ← rpow_natCast _ 4, ← rpow_natCast _ 4, ← rpow_mul L0.le, ← rpow_mul L0.le, ← rpow_add L0]; congr 1; push_cast; ring
      have e2 : (zz u ^ α) ^ 4 = zz u ^ (4 * α) := by rw [← rpow_natCast, ← rpow_mul (by linarith)]; congr 1; push_cast; ring
      have e3 : (M ^ (-2 - 2 * α)) ^ 4 = M ^ (-8 - 8 * α) := by rw [← rpow_natCast, ← rpow_mul M0.le]; congr 1; push_cast; ring
      rw [← e1, ← e2, ← e3]; ring
    refine (Finset.sum_le_sum t).trans ?_
    rw [← Finset.sum_mul]
    have b := (h2 S hS (oo L) oo1 j).2
    rw [zz_oo, ← hs, ← hM] at b
    refine (mul_le_mul_of_nonneg_right b (by positivity)).trans ?_
    have e : M ^ g * M ^ (-8 - 8 * α) = M ^ (-(8 + 8 * α - g)) := pw_mul M0 _ _ _ (by ring)
    have key : s ^ 4 * ((L : ℝ) ^ (4 + 4 * α) * M ^ (-(8 + 8 * α - g))) ≤ min s ((L:ℝ) ^ 2 / s) := by
      rcases le_total s L with d | d
      · have eM : M = L := max_eq_left d
        rw [eM, pw_mul L0 _ _ (-4 + 2 * max (-α) 0) (by rw [hg]; ring)]
        have f : (L : ℝ) ^ (-4 + 2 * max (-α) 0) ≤ ((L:ℝ) ^ 3)⁻¹ := by
          rw [← rpow_natCast, ← rpow_neg L0.le]; exact rpow_le_rpow_of_exponent_le L1 (by push_cast; linarith)
        have p : s ^ 4 * ((L:ℝ) ^ 3)⁻¹ ≤ s := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          have := pow_le_pow_left₀ s0.le d 3
          nlinarith
        refine (mul_le_mul_of_nonneg_left f (by positivity)).trans (p.trans (le_min le_rfl ?_))
        rw [le_div_iff₀ s0]; nlinarith
      · have eM : M = s := max_eq_right d
        rw [eM]
        have f : (L : ℝ) ^ (4 + 4 * α) * s ^ (-(8 + 8 * α - g)) ≤ (L:ℝ) ^ 2 * (s ^ 5)⁻¹ := by
          have i : (L : ℝ) ^ (2 + 4 * α) ≤ s ^ (2 + 4 * α) := rpow_le_rpow L0.le d (by linarith)
          have j1 : (L : ℝ) ^ (4 + 4 * α) = (L:ℝ) ^ 2 * (L : ℝ) ^ (2 + 4 * α) := by rw [← rpow_two, ← rpow_add L0]; congr 1; ring
          have j2 : s ^ (2 + 4 * α) * s ^ (-(8 + 8 * α - g)) ≤ (s ^ 5)⁻¹ := by
            rw [← rpow_natCast, ← rpow_neg s0.le, ← rpow_add s0]
            exact rpow_le_rpow_of_exponent_le s1 (by rw [hg]; push_cast; linarith)
          rw [j1]
          calc _ ≤ (L:ℝ) ^ 2 * s ^ (2 + 4 * α) * s ^ (-(8 + 8 * α - g)) := by gcongr
            _ = (L:ℝ) ^ 2 * (s ^ (2 + 4 * α) * s ^ (-(8 + 8 * α - g))) := by ring
            _ ≤ _ := by gcongr
        have p : s ^ 4 * ((L:ℝ) ^ 2 * (s ^ 5)⁻¹) = (L:ℝ) ^ 2 / s := by field_simp
        refine (mul_le_mul_of_nonneg_left f (by positivity)).trans (p.le.trans (le_min ?_ le_rfl))
        rw [div_le_iff₀ s0]; nlinarith
    calc _ = c1 ^ 4 * c2 * (s ^ 4 * ((L : ℝ) ^ (4 + 4 * α) * (M ^ g * M ^ (-8 - 8 * α)))) := by ring
      _ ≤ _ := by rw [e]; gcongr
  refine h.trans ?_
  calc _ ≤ ∑ j ∈ Finset.range (n + 1), c1 ^ 4 * c2 * min ((2:ℝ) ^ j) ((L:ℝ) ^ 2 / 2 ^ j) := Finset.sum_le_sum fun j _ => by
        split_ifs <;> [exact le_rfl; positivity]
    _ = c1 ^ 4 * c2 * ∑ j ∈ Finset.range (n + 1), min ((2:ℝ) ^ j) ((L:ℝ) ^ 2 / 2 ^ j) := by rw [Finset.mul_sum]
    _ ≤ c1 ^ 4 * c2 * (6 * L) := by gcongr; exact peak_sum L0 _
    _ = _ := by ring

end DSTriviality.Weak4
