module

public import DSTriviality.CmpZ
public import DSTriviality.SphRow

/-!
# The propagator on the sphere with its own constant

From the profile of the two-point function (`ScaleProf.lean`): the propagator divided by the constant `ζ` is bounded below on balls (`lowZ`), and the sums of its power `3/2` are bounded (`pow_sumZ`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm nrm_sub_comm le_nrm_sub nrm_sub_le nrm_pos nrm_le mx sum_inv zb_card)
open DSTriviality.S4 (W W_pos W_two W_cont W_den)
open GS (nphi nphi_law)

set_option maxHeartbeats 2000000

namespace FlatTriviality

local notation "E4" => Fin 4 → ℝ

lemma Fc_mono {l mu : ℝ} {J : ℝ≥0} {θ θ' : ℝ} (h : θ ≤ θ') {r : ℕ} (F : DSTriviality.Exit.Fc l mu J θ r) : DSTriviality.Exit.Fc l mu J θ' r :=
  ⟨F.one, F.up.trans (by linarith), F.up', F.m, F.d.trans h⟩

/-- The facts about all cubes up to the size `Λ/a`. -/
lemma fac_uni {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) {θ : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) : ∃ κ : ℝ, 0 < κ ∧ ∀ {l mu a : ℝ}, 0 < l → 0 < a →
    l / (Jc (nphi l mu) : ℝ) ^ 2 * (1 + Real.log (1 + 1 / a)) ≤ κ → ∀ n : ℕ, 0 < n → a * n ≤ Λ → DSTriviality.Exit.Fc l mu (Jc (nphi l mu)) θ n := by
  have C1 := (I one_pos 0).one
  have lK : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
  refine ⟨θ / (2 ^ 49 * C ^ 4 * (1 + Real.log Λ)), by positivity, fun {l mu a} hl a0 small n n0 nL => ?_⟩
  refine fac1 hl (I hl mu) rfl (L := n) ?_ θ1 n0 le_rfl
  have n' : (n : ℝ) ≤ Λ * (1 / a) := by rw [mul_one_div, le_div_iff₀ a0]; linarith
  have i0 : 0 < 1 / a := by positivity
  have L1 : Real.log (1 + (n : ℝ)) ≤ Real.log Λ + Real.log (1 + 1 / a) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    nlinarith
  have L2 : 0 ≤ Real.log (1 + 1 / a) := Real.log_nonneg (by linarith)
  have L3 : 1 + Real.log (1 + (n : ℝ)) ≤ (1 + Real.log Λ) * (1 + Real.log (1 + 1 / a)) := by nlinarith
  rw [le_div_iff₀ (by positivity)] at small
  calc _ ≤ 2 ^ 49 * C ^ 4 * (l / (Jc (nphi l mu) : ℝ) ^ 2 * ((1 + Real.log Λ) * (1 + Real.log (1 + 1 / a)))) := by gcongr
    _ = _ := by ring
    _ ≤ _ := small

/-- **The two-point function from below**, from the sum over an annulus. -/
lemma g0_lowZ {l mu D : ℝ} (hl : 0 < l) (D1 : 1 ≤ D) {L : ℕ} (hL : 128 * D ≤ L) {θ : ℝ} {r j m : ℕ} (r0 : 0 < r) (F : DSTriviality.Exit.Fc l mu (Jc (nphi l mu)) θ r) (P : Prof l mu (Jc (nphi l mu)) (zt l mu (Jc (nphi l mu)) r) j D)
    (rm : r ≤ m) (jm : j ≤ 16 * m) (hθ : θ * (2 ^ 9 * ((L * m : ℕ) : ℝ) ^ 2) ≤ (r : ℝ) ^ 2) {v : Z4} (hv : nrm v ≤ m) :
    zt l mu (Jc (nphi l mu)) r / (2 ^ 17 * (L : ℝ) ^ 2) ≤ g0 l mu (Jc (nphi l mu)) v * (m : ℝ) ^ 2 := by
  set J := Jc (nphi l mu) with hJ
  set ζ := zt l mu J r with hζ
  have r0' : (0 : ℝ) < r := by exact_mod_cast r0
  have m1 : 1 ≤ m := r0.trans_le rm
  have m0 : (0 : ℝ) < m := by exact_mod_cast m1
  have L0' : (128 : ℝ) ≤ L := by linarith
  have L128 : 128 ≤ L := by exact_mod_cast L0'
  have Lm : m ≤ L * m := Nat.le_mul_of_pos_left m (by omega)
  have ml := mo_low hl F
  have M0 : 0 < mo l mu J r := lt_of_lt_of_le (by positivity) ml
  have N0 := NN_pos (mu := mu) hl hJ r0
  have ζ0 : 0 < ζ := by rw [hζ]; unfold zt; positivity
  have Nz : ζ * (r : ℝ) ^ 2 ≤ 8 * NN l mu J r := by
    have : ζ * mo l mu J r = 8 * NN l mu J r := by rw [hζ]; unfold zt; field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_left ml ζ0.le
  -- the large cube
  have b := nn_low (mu := mu) hl hJ r0 (rm.trans Lm) F hθ
  have b' : ζ * ((L * m : ℕ) : ℝ) ^ 2 ≤ 512 * NN l mu J (L * m) := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (r : ℝ) ^ 2)
    have := mul_le_mul_of_nonneg_right Nz (by positivity : 0 ≤ ((L * m : ℕ) : ℝ) ^ 2)
    linarith
  have s1 : NN l mu J (L * m) ≤ ∑ v ∈ zb (L * m), g0 l mu J v := by
    refine (Finset.sum_le_sum fun v _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => mem_zb.2 (mem_bl.1 hv).le) fun _ _ _ => g0_nn hl _)
    have := gg_le (mu := mu) (J := J) hl (bl (L * m)) 0 v
    rwa [zero_sub, g0_neg hl] at this
  have s2 := P.sum (4 * m) (by omega) (by omega)
  have sub : zb (4 * m) ⊆ zb (L * m) := fun v hv => mem_zb.2 ((mem_zb.1 hv).trans (Nat.mul_le_mul_right m (by omega)))
  have low := low_from (nphi_law (mu := mu) hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (Flat.bdd_phi hl mu) le_rfl le_rfl
  have s3 : ∑ w ∈ zb (L * m) \ zb (4 * m), g0 l mu J w ≤ 81 * (L : ℝ) ^ 4 * (m : ℝ) ^ 4 * g0 l mu J v := by
    have k : ∀ w ∈ zb (L * m) \ zb (4 * m), g0 l mu J w ≤ g0 l mu J v := fun w hw => by
      have h := (Finset.mem_sdiff.1 hw).2
      rw [mem_zb] at h
      exact mul_le_mul_of_nonneg_left (low.four v w (by omega)) low.J0
    refine (Finset.sum_le_card_nsmul _ _ _ k).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (g0_nn hl _)
    have c : ((zb (L * m) \ zb (4 * m)).card : ℝ) ≤ (zb (L * m)).card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    refine c.trans ?_
    rw [zb_card]; push_cast
    have : (1 : ℝ) ≤ L * m := by exact_mod_cast m1.trans Lm
    calc _ ≤ (3 * ((L : ℝ) * m)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = _ := by ring
  have e := Finset.sum_sdiff (f := g0 l mu J) sub
  push_cast at s2 b'
  have L2 : 2 ^ 14 * D ≤ (L : ℝ) ^ 2 := by nlinarith
  have k1 : 16 * D * ζ * (m : ℝ) ^ 2 ≤ ζ * ((L : ℝ) * m) ^ 2 / 1024 := by
    have := mul_le_mul_of_nonneg_right L2 (by positivity : 0 ≤ ζ * (m : ℝ) ^ 2)
    linarith
  have k2 : ζ * ((L : ℝ) * m) ^ 2 / 1024 ≤ 81 * (L : ℝ) ^ 4 * (m : ℝ) ^ 4 * g0 l mu J v := by linarith
  have g00 := g0_nn (mu := mu) (J := J) hl v
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (L : ℝ) ^ 2 * (m : ℝ) ^ 2)
  have k3 : 0 ≤ (L : ℝ) ^ 4 * (m : ℝ) ^ 4 * g0 l mu J v := by positivity
  linarith

/-- **The propagator on the sphere from below**, relative to its constant. -/
theorem lowZ {D : ℝ} (D1 : 1 ≤ D) : ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ, 8 ≤ K ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∃ θ : ℝ, 0 < θ ∧ ∀ {l mu a : ℝ} {V : Finset Z4} {j r : ℕ}, 0 < l → 0 < a → a ≤ ρ / 2 →
      r = ⌊ρ / a⌋₊ → a * j ≤ 1 → (∀ n : ℕ, 0 < n → a * n ≤ K → DSTriviality.Exit.Fc l mu (Jc (nphi l mu)) θ n) → Prof l mu (Jc (nphi l mu)) (zt l mu (Jc (nphi l mu)) r) j D → (∀ x : Z4, a * nrm x ≤ K → x ∈ V) →
      ∀ x z : Z4, a * nrm x ≤ R → a * nrm z ≤ R → c ≤ Gs l mu (Jc (nphi l mu)) a V x z / zt l mu (Jc (nphi l mu)) r := by
  obtain ⟨L, hL⟩ := exists_nat_ge (128 * D)
  have L0 : (0 : ℝ) < L := by linarith
  set c := 1 / (32 * (2 ^ 17 * (L : ℝ) ^ 2)) with hc
  have c0 : 0 < c := by positivity
  have cL : 1 / (2 ^ 17 * (L : ℝ) ^ 2) = 32 * c := by rw [hc]; field_simp
  have L1 : (1 : ℝ) ≤ L := by linarith
  have c1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    have := one_le_pow₀ (n := 2) L1; linarith
  refine ⟨c, c0, fun R R0 => ?_⟩
  set w := 2 / (1 + 4 * R ^ 2) with hw
  have w0 : 0 < w := by positivity
  set K := 16 * R + 8 + 128 * D / (c * w) with hK
  have q3 : 0 ≤ 128 * D / (c * w) := by positivity
  have K8 : 8 ≤ K := by rw [hK]; linarith
  have Kw : 128 * D ≤ K ^ 2 * w ^ 2 * c := by
    have : 128 * D / (c * w) ≤ K := by rw [hK]; linarith
    rw [div_le_iff₀ (by positivity)] at this
    have h2 := pow_le_pow_left₀ (by positivity) this 2
    have h3 : 128 * D ≤ (128 * D) ^ 2 := by nlinarith
    have h4 : (K * (c * w)) ^ 2 ≤ K ^ 2 * w ^ 2 * c := by
      have : 0 ≤ K ^ 2 * w ^ 2 * c := by positivity
      calc _ = K ^ 2 * w ^ 2 * c * c := by ring
        _ ≤ _ := mul_le_of_le_one_right this c1
    linarith
  refine ⟨K, K8, fun ρ ρ0 ρ1 => ?_⟩
  set θ := ρ ^ 2 / (4 * (2 ^ 9 * ((L : ℝ) * (2 * R + 2)) ^ 2)) with hθ
  refine ⟨θ, by positivity, ?_⟩
  intro l mu a V j r hl a0 ha hr aj Fa P reg x z hx hz
  set J := Jc (nphi l mu) with hJ
  have J0 : 0 < J := Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (Flat.bdd_phi hl mu)
  set ζ := zt l mu J r with hζ
  have a1 : a ≤ 1 / 2 := by linarith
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
  -- the cube of the constant
  have aρ : 2 ≤ ρ / a := by rw [le_div_iff₀ a0]; linarith
  have rl : (r : ℝ) ≤ ρ / a := by rw [hr]; exact Nat.floor_le (by positivity)
  have ru : ρ / a / 2 ≤ r := by have := Nat.lt_floor_add_one (ρ / a); rw [← hr] at this; linarith
  have r0' : (0 : ℝ) < r := by linarith
  have r0 : 0 < r := by exact_mod_cast r0'
  have ar : a * r ≤ ρ := by rw [le_div_iff₀ a0] at rl; linarith
  have ar' : ρ / 2 ≤ a * r := by have := mul_le_mul_of_nonneg_left ru a0.le; have e : a * (ρ / a / 2) = ρ / 2 := by field_simp
                                 linarith
  have Fr := Fa r r0 (by linarith)
  have ζ0 : 0 < ζ := by
    have := mo_low hl Fr
    have : 0 < mo l mu J r := lt_of_lt_of_le (by positivity) this
    have := NN_pos (mu := mu) hl hJ r0
    rw [hζ]; unfold zt; positivity
  -- the radius of the cube
  set q := ⌊K / (2 * a)⌋₊ with hq
  have qu : (q : ℝ) ≤ K / (2 * a) := Nat.floor_le (by positivity)
  have ql : K / (4 * a) ≤ q := by
    have := Nat.lt_floor_add_one (K / (2 * a)); rw [← hq] at this
    have h : 1 ≤ K / (4 * a) := by rw [le_div_iff₀ (by positivity)]; linarith
    have : K / (2 * a) = K / (4 * a) + K / (4 * a) := by field_simp; norm_num
    linarith
  have aq : a * q ≤ K / 2 := by
    calc _ ≤ a * (K / (2 * a)) := by gcongr
      _ = _ := by field_simp
  have aq' : K / 4 ≤ a * q := by
    calc K / 4 = a * (K / (4 * a)) := by field_simp
      _ ≤ _ := by gcongr
  have q0' : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) ql
  have q0 : 0 < q := by exact_mod_cast q0'
  have RK : 16 * R ≤ K := by rw [hK]; linarith
  have sub : cu x q ⊆ V := fun v hv => reg v (by
    have h1 : nrm v ≤ nrm (v - x) + nrm x := le_nrm_sub v x
    have h2 := (mem_cu.1 hv).le
    have : (nrm v : ℝ) ≤ q + nrm x := by exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
    nlinarith)
  have ph2 := (Fa q q0 (by linarith)).up'
  -- the distance
  set v := x - z with hv
  have vR2 : a * nrm v ≤ 2 * R := by
    have : (nrm v : ℝ) ≤ nrm x + nrm z := by exact_mod_cast nrm_sub_le x z
    nlinarith
  have vR : (nrm v : ℝ) ≤ q / 2 := by
    have : a * nrm v ≤ a * (q / 2) := by linarith
    exact le_of_mul_le_mul_left this a0
  -- the exit
  have ex : g0 l mu J v ≤ gg l mu J V x z + 2 * (4 * (D * ζ) / (q : ℝ) ^ 2) := by
    refine le_of_tendsto (gg_lim hl x z) ?_
    filter_upwards [eventually_ge_atTop (nrm x)] with M' hM'
    refine (step_up hl J0 (zb M') (mem_zb.2 hM') q0 z).trans (add_le_add (gg_mono hl sub x z) ?_)
    have t : ∀ y ∈ zb q, E l mu J q y * gg l mu J (zb M') (y + x) z ≤ E l mu J q y * (4 * (D * ζ) / (q : ℝ) ^ 2) := fun y hy => by
      by_cases k : y ∈ bl q
      · have : E l mu J q y = 0 := by unfold Exit.E ex; exact ite_eq_left k
        rw [this, zero_mul, zero_mul]
      have ny : q ≤ nrm y := by rw [mem_bl] at k; omega
      have n1 : (q : ℝ) / 2 ≤ mx (y + x - z) := by
        have e : y = (y + x - z) - v := by rw [hv]; abel
        have : nrm y ≤ nrm (y + x - z) + nrm v := by conv_lhs => rw [e]
                                                     exact nrm_sub_le _ _
        have : (q : ℝ) ≤ nrm (y + x - z) + nrm v := by exact_mod_cast ny.trans this
        have := mx_nrm (y + x - z)
        linarith
      have n2 : j ≤ 4 * mx (y + x - z) := by
        have : a * j ≤ a * (4 * mx (y + x - z)) := by nlinarith
        exact_mod_cast le_of_mul_le_mul_left this a0
      refine mul_le_mul_of_nonneg_left ((gg_le hl _ _ _).trans ((P.far _ n2).trans ?_)) (E_nn hl _ _)
      calc _ ≤ D * ζ / ((q : ℝ) / 2) ^ 2 := by gcongr
        _ = _ := by field_simp; norm_num
    refine (Finset.sum_le_sum t).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact ph2.trans (by norm_num)
  have WW : w * w ≤ W (pt a x) * W (pt a z) := mul_le_mul (wl x hx) (wl z hz) w0.le Wx.le
  have err : 2 * (4 * (D * ζ) / (q : ℝ) ^ 2) ≤ c * ζ * (a ^ 2 * (W (pt a x) * W (pt a z))) := by
    have h1 : 8 * D / (q : ℝ) ^ 2 ≤ 128 * D * a ^ 2 / K ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ (by positivity) aq' 2
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 128 * D)
      linarith
    have h2 : 128 * D * a ^ 2 / K ^ 2 ≤ c * (a ^ 2 * (w * w)) := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left Kw (sq_nonneg a)
      linarith
    calc _ = ζ * (8 * D / (q : ℝ) ^ 2) := by ring
      _ ≤ ζ * (c * (a ^ 2 * (w * w))) := mul_le_mul_of_nonneg_left (h1.trans h2) ζ0.le
      _ ≤ ζ * (c * (a ^ 2 * (W (pt a x) * W (pt a z)))) := by gcongr
      _ = _ := by ring
  -- the lower bound in infinite volume
  have main : 2 * (c * ζ * (a ^ 2 * (W (pt a x) * W (pt a z)))) ≤ g0 l mu J v := by
    set k := ⌈1 / a⌉₊ with hk
    have k1 : 1 / a ≤ k := Nat.le_ceil _
    have k2 : a * k ≤ 2 := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / a)).le
      have := mul_le_mul_of_nonneg_left this a0.le
      have e : a * (1 / a + 1) = 1 + a := by field_simp
      rw [e] at this; linarith
    have k3 : 1 ≤ a * k := by rw [div_le_iff₀ a0] at k1; linarith
    set m := max (nrm v) k with hm
    have mk : (k : ℝ) ≤ m := by exact_mod_cast le_max_right _ _
    have am : a * m ≤ 2 * R + 2 := by
      rcases max_choice (nrm v) k with h | h
      · rw [hm, h]; linarith
      · rw [hm, h]; linarith
    have amk : 1 ≤ a * m := k3.trans (mul_le_mul_of_nonneg_left mk a0.le)
    have rm : r ≤ m := by
      have : a * r ≤ a * m := by linarith
      exact_mod_cast le_of_mul_le_mul_left this a0
    have jm : j ≤ m := by
      have : a * j ≤ a * m := by linarith
      exact_mod_cast le_of_mul_le_mul_left this a0
    have b := g0_lowZ hl D1 hL r0 Fr P rm (by omega) (by
      push_cast
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < a ^ 2)
      calc _ = θ * (2 ^ 9 * ((L : ℝ) * (a * m)) ^ 2) := by ring
        _ ≤ θ * (2 ^ 9 * ((L : ℝ) * (2 * R + 2)) ^ 2) := by gcongr
        _ = (ρ / 2) ^ 2 := by rw [hθ]; field_simp; norm_num
        _ ≤ (a * r) ^ 2 := by gcongr
        _ = _ := by ring) (le_max_left (nrm v) k)
    have m0 : (0 : ℝ) < m := by by_contra h; have : a * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos a0.le (not_lt.1 h); linarith
    have b' : 32 * c * ζ ≤ g0 l mu J v * (m : ℝ) ^ 2 := by rw [← cL]; refine le_trans (le_of_eq (by ring)) b
    have WW4 : W (pt a x) * W (pt a z) ≤ 4 := by have := mul_le_mul (W_two (pt a x)) (W_two (pt a z)) Wz.le zero_le_two; linarith
    have h16 : a ^ 2 * (W (pt a x) * W (pt a z)) * (m : ℝ) ^ 2 ≤ 16 := by
      rcases max_choice (nrm v) k with h | h
      · have c := chord a x z
        rw [← hv] at c
        have s := sq2_low v
        have : 0 ≤ a ^ 2 * (W (pt a x) * W (pt a z)) := by positivity
        have := mul_le_mul_of_nonneg_left s this
        rw [hm, h]; linarith
      · have : (a * k) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) k2 2
        rw [hm, h]
        calc _ = (a * k) ^ 2 * (W (pt a x) * W (pt a z)) := by ring
          _ ≤ 2 ^ 2 * 4 := by gcongr
          _ = _ := by norm_num
    refine le_of_mul_le_mul_right (le_trans ?_ b') (by positivity : 0 < (m : ℝ) ^ 2)
    have := mul_le_mul_of_nonneg_left h16 (by positivity : 0 ≤ 2 * (c * ζ))
    linarith
  unfold Gs
  rw [le_div_iff₀ ζ0, le_div_iff₀ (by positivity)]
  linarith

/-! ### Powers `3/2` -/

lemma sum35' (k : ℕ) : ∑ v ∈ zb (2 ^ k), (1 : ℝ) / ((mx v : ℝ) ^ 3 * √(mx v : ℝ)) ≤ 6250 * √((2 : ℝ) ^ k) := by
  have s1 : ∀ v, 1 ≤ √(mx v : ℝ) := fun v => Real.one_le_sqrt.2 (mx1 v)
  have b : ∀ v, (1 : ℝ) / ((mx v : ℝ) ^ 3 * √(mx v : ℝ)) ≤ (1 : ℝ) / (mx v : ℝ) ^ 2 := fun v => by
    have m1 := mx1 v; have := s1 v
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (mx v : ℝ) ^ 2 ≤ (mx v : ℝ) ^ 3 := pow_le_pow_right₀ m1 (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) this
  induction k with
  | zero =>
    have := sum_inv 1 le_rfl
    refine (Finset.sum_le_sum fun v _ => b v).trans ?_
    rw [pow_zero, pow_zero, Real.sqrt_one]; push_cast at this; linarith
  | succ k ih =>
    have sub : zb (2 ^ k) ⊆ zb (2 ^ (k + 1)) := fun v hv => mem_zb.2 ((mem_zb.1 hv).trans (Nat.pow_le_pow_right two_pos k.le_succ))
    rw [← Finset.sum_sdiff sub]
    have p : (0 : ℝ) < 2 ^ k := by positivity
    set q := √((2 : ℝ) ^ k) with hq
    have q0 : 0 < q := Real.sqrt_pos.2 p
    have qq : q ^ 2 = 2 ^ k := Real.sq_sqrt p.le
    have out : ∑ v ∈ zb (2 ^ (k + 1)) \ zb (2 ^ k), (1 : ℝ) / ((mx v : ℝ) ^ 3 * √(mx v : ℝ)) ≤ 2500 * q := by
      calc _ ≤ ∑ v ∈ zb (2 ^ (k + 1)) \ zb (2 ^ k), 1 / q ^ 3 * ((1 : ℝ) / (mx v : ℝ) ^ 2) := Finset.sum_le_sum fun v hv => by
            have n := mx_out (Finset.mem_sdiff.1 hv).2
            push_cast at n
            have m1 := mx1 v
            have sq : q ≤ √(mx v : ℝ) := Real.sqrt_le_sqrt n
            rw [one_div_mul_one_div]
            refine one_div_le_one_div_of_le (by positivity) ?_
            calc q ^ 3 * (mx v : ℝ) ^ 2 = (q ^ 2 * q) * (mx v : ℝ) ^ 2 := by ring
              _ ≤ (mx v * √(mx v : ℝ)) * (mx v : ℝ) ^ 2 := by rw [qq]; gcongr
              _ = _ := by ring
        _ ≤ 1 / q ^ 3 * ∑ v ∈ zb (2 ^ (k + 1)), (1 : ℝ) / (mx v : ℝ) ^ 2 := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ => by positivity) (by positivity)
        _ ≤ 1 / q ^ 3 * (625 * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sum_inv _ Nat.one_le_two_pow) (by positivity)
        _ = _ := by push_cast; rw [pow_succ (2 : ℝ) k, ← qq]; field_simp; ring
    have e : √((2 : ℝ) ^ (k + 1)) = q * √2 := by rw [pow_succ, Real.sqrt_mul p.le]
    have r2 : 1.4 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [e]; nlinarith

lemma sum35 {N : ℕ} (hN : 1 ≤ N) : ∑ v ∈ zb N, (1 : ℝ) / ((mx v : ℝ) ^ 3 * √(mx v : ℝ)) ≤ 10000 * √(N : ℝ) := by
  obtain ⟨k, h1, h2⟩ := dy hN
  have h2' : (2 : ℝ) ^ k ≤ 2 * N := by exact_mod_cast h2
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => mem_zb.2 ((mem_zb.1 hv).trans h1)) fun v _ _ => by positivity).trans ((sum35' k).trans ?_)
  have h : √((2 : ℝ) ^ k) ≤ √2 * √N := by rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt h2'
  have r2 : √2 ≤ 1.5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have := mul_le_mul_of_nonneg_right r2 (Real.sqrt_nonneg (N : ℝ))
  have := Real.sqrt_nonneg (N : ℝ)
  linarith

/-- The power `3/2` of the two-point function, from the profile. -/
lemma pow_ptZ {l mu ζ D a : ℝ} {J : ℝ≥0} (hl : 0 < l) (D1 : 1 ≤ D) (ζ0 : 0 < ζ) (a0 : 0 < a) {j : ℕ} (aj : a * j ≤ 1) (P : Prof l mu J ζ j D) (v : Z4) :
    √(g0 l mu J v / ζ) ^ 3 ≤ √D ^ 3 * (1 / (mx v : ℝ) ^ 3 + 1 / √a * (1 / ((mx v : ℝ) ^ 3 * √(mx v : ℝ)))) := by
  have m1 := mx1 v
  have m0 : (0 : ℝ) < mx v := by linarith
  have sa : 0 < √a := Real.sqrt_pos.2 a0
  have sm : 0 < √(mx v : ℝ) := Real.sqrt_pos.2 m0
  have sD : 0 < √D := Real.sqrt_pos.2 (by linarith)
  have G := g0_nn (mu := mu) (J := J) hl v
  rcases le_total (mx v) j with h | h
  · have n := P.near v h
    set y := g0 l mu J v * (mx v : ℝ) ^ 2 / (D * ζ) with hy
    have y0 : 0 ≤ y := by positivity
    have y3 : y ^ 3 ≤ 1 / (a * mx v) := by
      rw [hy, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ = a * ((g0 l mu J v * (mx v : ℝ) ^ 2) ^ 3 * mx v) := by ring
        _ ≤ a * ((D * ζ) ^ 3 * j) := by gcongr
        _ = (a * j) * (D * ζ) ^ 3 := by ring
        _ ≤ _ := by gcongr
    have sy : √y ^ 3 ≤ 1 / (√a * √(mx v : ℝ)) := by
      have : √y ^ 3 = √(y ^ 3) := by
        rw [show y ^ 3 = y ^ 2 * y by ring, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq y0]
        calc √y ^ 3 = √y ^ 2 * √y := by ring
          _ = _ := by rw [Real.sq_sqrt y0]
      rw [this, ← Real.sqrt_mul a0.le, show 1 / √(a * (mx v : ℝ)) = √(1 / (a * mx v)) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
      exact Real.sqrt_le_sqrt y3
    have e : √(g0 l mu J v / ζ) = √D / mx v * √y := by
      have : g0 l mu J v / ζ = (√D / mx v) ^ 2 * y := by rw [div_pow, Real.sq_sqrt (by linarith), hy]; field_simp
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    calc _ = √D ^ 3 * (1 / (mx v : ℝ) ^ 3) * √y ^ 3 := by rw [e]; field_simp
      _ ≤ √D ^ 3 * (1 / (mx v : ℝ) ^ 3) * (1 / (√a * √(mx v : ℝ))) := by gcongr
      _ = √D ^ 3 * (1 / √a * (1 / ((mx v : ℝ) ^ 3 * √(mx v : ℝ)))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · have f := P.far v (by omega)
    have : √(g0 l mu J v / ζ) ≤ √D / mx v := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_pow, Real.sq_sqrt (by linarith), div_le_iff₀ ζ0]
      exact f.trans (le_of_eq (by ring))
    calc _ ≤ (√D / mx v) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 3
      _ = √D ^ 3 * (1 / (mx v : ℝ) ^ 3) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- **Powers `3/2`**: bounded. -/
lemma pow_sumZ {D : ℝ} (D1 : 1 ≤ D) : ∃ S a₀ : ℝ, 0 ≤ S ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ {l mu a ζ : ℝ} {J : ℝ≥0} {j : ℕ}, 0 < l → 0 < ζ → 0 < a → a ≤ a₀ → a * j ≤ 1 → Prof l mu J ζ j D → ∀ (V : Finset Z4) (x : Z4), ∑ z ∈ V, ms a z * √(Gs l mu J a V x z / ζ) ^ 3 ≤ S := by
  obtain ⟨a₀, h0, h1, hs⟩ := sum_up (g := fun x => √(W x) ^ 5) (by have := W_cont; fun_prop) (by norm_num : (4 : ℝ) < 5) W5_dec (fun x => by positivity) one_pos
  set P := (∫ x, √(W x) ^ 5) + 1 with hP
  have P0 : 0 ≤ P := add_nonneg (integral_nonneg fun x => by positivity) zero_le_one
  refine ⟨√D ^ 3 * (256 * P + 1024 * 80000), a₀, by positivity, h0, h1, fun {l mu a ζ J j} hl ζ0 a0 ha aj Pr V x => ?_⟩
  have a1 := ha.trans h1
  have sa : 0 < √a := Real.sqrt_pos.2 a0
  have Wx := W_pos (pt a x)
  set s := √(W (pt a x)) with hs'
  have s0 : 0 < s := Real.sqrt_pos.2 Wx
  have ss : s ^ 2 = W (pt a x) := Real.sq_sqrt Wx.le
  have s2 : s ≤ 2 := by have := W_two (pt a x); nlinarith
  set M := ⌈1 / (a * s)⌉₊ with hM
  have M1 : 1 ≤ M := Nat.one_le_ceil_iff.2 (by positivity)
  have Ml : 1 / (a * s) ≤ M := Nat.le_ceil _
  have Mu : (M : ℝ) ≤ 1 / (a * s) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  classical
  set F : Z4 → ℝ := fun v => 1 / (mx v : ℝ) ^ 3 + 1 / √a * (1 / ((mx v : ℝ) ^ 3 * √(mx v : ℝ))) with hF
  have F0 : ∀ v, 0 ≤ F v := fun v => by simp only [hF]; positivity
  have p1 : ∀ z, ms a z * √(Gs l mu J a V x z / ζ) ^ 3 ≤ √D ^ 3 * (256 * (a ^ 4 * √(W (pt a z)) ^ 5) + 1024 * (a * s ^ 2 * if x - z ∈ zb M then F (x - z) else 0)) := fun z => by
    have Wz := W_pos (pt a z)
    set t := √(W (pt a z)) with ht
    have t0 : 0 < t := Real.sqrt_pos.2 Wz
    have tt : t ^ 2 = W (pt a z) := Real.sq_sqrt Wz.le
    have n1 := mx1 (x - z)
    have pw := pow_ptZ hl D1 ζ0 a0 aj Pr (x - z)
    change _ ≤ √D ^ 3 * F (x - z) at pw
    have u : √(Gs l mu J a V x z / ζ) ≤ √(g0 l mu J (x - z) / ζ) / (a * (s * t)) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_pow, Real.sq_sqrt (div_nonneg (g0_nn hl _) ζ0.le)]
      unfold Gs
      rw [← ss, ← tt]
      calc _ ≤ g0 l mu J (x - z) / (a ^ 2 * (s ^ 2 * t ^ 2)) / ζ := by gcongr; exact gg_le hl V x z
        _ = _ := by field_simp
    have step : ms a z * √(Gs l mu J a V x z / ζ) ^ 3 ≤ √D ^ 3 * (a * t ^ 5 / s ^ 3 * F (x - z)) := by
      calc _ ≤ ms a z * (√(g0 l mu J (x - z) / ζ) / (a * (s * t))) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) u 3) (ms_pos a0 z).le
        _ = a * t ^ 5 / s ^ 3 * √(g0 l mu J (x - z) / ζ) ^ 3 := by unfold ms; rw [← tt]; field_simp
        _ ≤ a * t ^ 5 / s ^ 3 * (√D ^ 3 * F (x - z)) := by gcongr
        _ = _ := by ring
    refine step.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have q1 : 0 ≤ 256 * (a ^ 4 * t ^ 5) := by positivity
    have q2 : 0 ≤ 1024 * (a * s ^ 2 * if x - z ∈ zb M then F (x - z) else 0) := by have := F0 (x - z); split_ifs <;> positivity
    set n : ℝ := ((mx (x - z) : ℕ) : ℝ) with hn
    have n0 : 0 < n := by linarith
    have far : 1 / (n * s) ≤ 4 * a → a * t ^ 5 / s ^ 3 * F (x - z) ≤ 256 * (a ^ 4 * t ^ 5) := fun h => by
      have an : 1 / 9 ≤ a * n := by
        rw [div_le_iff₀ (by positivity)] at h
        have : a * n * s ≤ a * n * 2 := mul_le_mul_of_nonneg_left s2 (by positivity)
        linarith
      have r3 : 1 / 3 ≤ √a * √n := by
        rw [← Real.sqrt_mul a0.le]; exact Real.le_sqrt_of_sq_le (by linarith)
      have sn : 0 < √n := Real.sqrt_pos.2 n0
      have r3' : 1 / (√a * √n) ≤ 3 := by rw [div_le_iff₀ (by positivity)]; linarith
      have Fe : F (x - z) = 1 / n ^ 3 * (1 + 1 / (√a * √n)) := by simp only [hF, ← hn]; field_simp
      calc a * t ^ 5 / s ^ 3 * F (x - z) = a * t ^ 5 * (1 / (n * s)) ^ 3 * (1 + 1 / (√a * √n)) := by rw [Fe]; field_simp
        _ ≤ a * t ^ 5 * (4 * a) ^ 3 * (1 + 3) := by gcongr
        _ = _ := by ring
    rcases dich a0 x z with h | h
    · by_cases k : x - z ∈ zb M
      · refine le_trans ?_ (le_add_of_nonneg_left q1)
        rw [ite_eq_left k]
        have : t ≤ 4 * s := by
          rw [← ss, ← tt] at h
          exact le_of_sq_le_sq (by linarith) (by positivity)
        have := F0 (x - z)
        calc _ ≤ a * (4 * s) ^ 5 / s ^ 3 * F (x - z) := by gcongr
          _ = _ := by field_simp; ring
      · refine le_trans (far ?_) (le_add_of_nonneg_right q2)
        have := Ml.trans (mx_out k)
        rw [div_le_iff₀ (by positivity)] at this
        rw [div_le_iff₀ (by positivity)]
        have : 0 < a * (n * s) := by positivity
        linarith
    · refine le_trans (far ?_) (le_add_of_nonneg_right q2)
      have d := dich2 a0 h
      rw [← ss] at d
      rw [div_le_iff₀ (by positivity)]
      by_contra c
      have c0 : 0 ≤ 4 * a * (n * s) := by positivity
      nlinarith [not_le.1 c]
  have as4 : a * s ^ 2 * M ≤ 4 := by
    have h2 := W_two (pt a x)
    rw [← ss] at h2
    calc _ ≤ a * s ^ 2 * (1 / (a * s) + 1) := by gcongr
      _ = s + a * s ^ 2 := by field_simp
      _ ≤ _ := by nlinarith [sq_nonneg (s - 1), mul_le_mul_of_nonneg_right a1 (sq_nonneg s)]
  have as5 : a * s ^ 2 * (1 / √a * √(M : ℝ)) ≤ 4 := by
    have e : a * s ^ 2 * (1 / √a * √(M : ℝ)) = s * √(a * s ^ 2 * M) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul a0.le, Real.sqrt_sq s0.le]
      have : √a * √a = a := Real.mul_self_sqrt a0.le
      have h : a * (1 / √a) = √a := by rw [mul_one_div, div_eq_iff sa.ne']; exact this.symm
      calc _ = a * (1 / √a) * (s ^ 2 * √(M : ℝ)) := by ring
        _ = _ := by rw [h]; ring
    have : √(a * s ^ 2 * M) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    rw [e]
    have := mul_le_mul s2 this (Real.sqrt_nonneg _) zero_le_two
    linarith
  have SF : ∑ z ∈ V, (if x - z ∈ zb M then F (x - z) else 0) ≤ 10000 * M + 1 / √a * (10000 * √(M : ℝ)) := by
    rw [← Finset.sum_filter]
    refine (sum_tr (N := M) x (F := F) F0 fun z hz => mem_zb.1 (Finset.mem_filter.1 hz).2).trans ?_
    simp only [hF]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (sum3 M1) (mul_le_mul_of_nonneg_left (sum35 M1) (by positivity))
  calc _ ≤ _ := Finset.sum_le_sum fun z _ => p1 z
    _ = √D ^ 3 * (256 * (a ^ 4 * ∑ z ∈ V, √(W (pt a z)) ^ 5) + 1024 * (a * s ^ 2 * ∑ z ∈ V, if x - z ∈ zb M then F (x - z) else 0)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp only [Finset.mul_sum]
    _ ≤ √D ^ 3 * (256 * P + 1024 * (a * s ^ 2 * (10000 * M + 1 / √a * (10000 * √(M : ℝ))))) := by
        have := hs a a0 ha V
        gcongr
    _ ≤ _ := by
        have e : a * s ^ 2 * (10000 * M + 1 / √a * (10000 * √(M : ℝ))) = 10000 * (a * s ^ 2 * M) + 10000 * (a * s ^ 2 * (1 / √a * √(M : ℝ))) := by ring
        rw [e]
        gcongr
        linarith

end FlatTriviality
