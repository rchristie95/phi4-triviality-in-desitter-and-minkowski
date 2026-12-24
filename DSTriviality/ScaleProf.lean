module

public import DSTriviality.ScaleZ
public import DSTriviality.SphSum

/-!
# The two-point function relative to the scale `1/a`

`prof`: at the critical coupling, and `(l/J²) (1 + log(1 + j))` small, the two-point function in infinite volume is at most `D ζ/|v|²` at the distances `|v| ≥ j/4`, and at most `D ζ (j/|v|)^{1/3}/|v|²` at shorter ones.
Here `ζ = 8 NN r/mo r` for a cube of a size `r` comparable to `j`; it is one for the free field.  The constant `D` does not depend on the ratio `j/r`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Exit

open Current Flat
open GS (nphi nphi_law)
open _root_.FlatTriviality (mx1 mx_nrm)

/-- The sum of the critical two-point function over a cube. -/
noncomputable def ch (l mu : ℝ) (n : ℕ) : ℝ := ∑ v ∈ zb n, g0 l mu (Jc (nphi l mu)) v

/-- The constant of the two-point function, from a cube of size `r`. -/
noncomputable def zt (l mu : ℝ) (J : ℝ≥0) (r : ℕ) : ℝ := 8 * NN l mu J r / mo l mu J r

/-- Upper bounds for the two-point function with the constant `ζ`, at the scale `j`. -/
structure Prof (l mu : ℝ) (J : ℝ≥0) (ζ : ℝ) (j : ℕ) (D : ℝ) : Prop where
  far : ∀ v : Z4, j ≤ 4 * mx v → g0 l mu J v ≤ D * ζ / (mx v : ℝ) ^ 2
  near : ∀ v : Z4, mx v ≤ j → (g0 l mu J v * (mx v : ℝ) ^ 2) ^ 3 * mx v ≤ (D * ζ) ^ 3 * j
  sum : ∀ m : ℕ, 1 ≤ m → j ≤ 4 * m → ∑ v ∈ zb m, g0 l mu J v ≤ D * ζ * (m : ℝ) ^ 2

section
variable {l : ℝ} (hl : 0 < l) (mu : ℝ)
include hl

lemma ch_nn (n : ℕ) : 0 ≤ ch l mu n := sum_nonneg fun _ _ => g0_nn hl _

lemma ch_mono {m n : ℕ} (h : m ≤ n) : ch l mu m ≤ ch l mu n :=
  sum_le_sum_of_subset_of_nonneg (fun v hv => mem_zb.2 ((mem_zb.1 hv).trans h)) fun _ _ _ => g0_nn hl _

lemma ch_eq (n : ℕ) : ch l mu n = Jc (nphi l mu) * chiB (GJ (nphi l mu) (Jc (nphi l mu))) n := by unfold ch chiB; rw [mul_sum]; rfl

lemma ch_slide {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : ch l mu n ≤ cSl * (ch l mu m / (m : ℝ) ^ 2) * (n : ℝ) ^ 2 := by
  have low := FlatTriviality.low_from (nphi_law (mu := mu) hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu) le_rfl le_rfl
  have s := low.slide m n hm h
  have n0 : (0 : ℝ) < n := by exact_mod_cast hm.trans h
  rw [div_le_iff₀ (by positivity)] at s
  rw [ch_eq hl, ch_eq hl]
  exact (mul_le_mul_of_nonneg_left s low.J0).trans (le_of_eq (by ring))

/-- Decay beyond the distance `n`. -/
lemma g0_far {n : ℕ} (hn : 1 ≤ n) {v : Z4} (hv : n ≤ nrm v) : g0 l mu (Jc (nphi l mu)) v ≤ 256 * (cSl * (ch l mu n / (n : ℝ) ^ 2)) / (nrm v : ℝ) ^ 2 := by
  have low := FlatTriviality.low_from (nphi_law (mu := mu) hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu) le_rfl le_rfl
  have h := far_chi (J := Jc (nphi l mu)) (fun v => GJ_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu) v) low.four low.slide hn hv
  rw [ch_eq hl, mul_div_assoc (Jc (nphi l mu) : ℝ)]
  exact h

/-- **The sum in infinite volume from the sum over a larger cube.** -/
lemma ch_NN {K : ℕ} (K2 : 2 ≤ K) (hK : 2 ^ 20 * cSl ≤ K) {θ : ℝ} {n : ℕ} (hn : 1 ≤ n) (F : Fc l mu (Jc (nphi l mu)) θ (K * n)) : ch l mu n ≤ 2 * NN l mu (Jc (nphi l mu)) (K * n) := by
  have c1 : (1 : ℝ) ≤ cSl := FlatTriviality.one_cSl
  set J := Jc (nphi l mu) with hJ
  have J0 : 0 < J := Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have r0 : 0 < K * n := by positivity
  have X0 := ch_nn hl mu n
  set X := ch l mu n with hX
  set δ := 1024 * cSl * X / ((K : ℝ) ^ 2 * (n : ℝ) ^ 4) with hδ
  have δ0 : 0 ≤ δ := by positivity
  have pt : ∀ v ∈ zb n, g0 l mu J v ≤ gg l mu J (bl (K * n)) 0 v + 2 * δ := fun v hv => by
    have lim := gg_lim (mu := mu) (J := J) hl 0 v
    rw [zero_sub, g0_neg hl] at lim
    refine le_of_tendsto lim (Eventually.of_forall fun M => ?_)
    have s := step_up (mu := mu) hl J0 (zb M) (x := 0) (mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)) r0 v
    have e : cu 0 (K * n) = bl (K * n) := by ext w; rw [mem_cu, mem_bl, sub_zero]
    rw [e] at s
    refine s.trans (add_le_add_right ?_ _)
    have t : ∀ z ∈ zb (K * n), E l mu J (K * n) z * gg l mu J (zb M) (z + 0) v ≤ E l mu J (K * n) z * δ := fun z _ => by
      by_cases k : z ∈ bl (K * n)
      · have : E l mu J (K * n) z = 0 := by unfold E ex; exact ite_eq_left k
        rw [this, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ((gg_le hl _ _ _).trans ?_) (E_nn hl _ _)
      rw [add_zero]
      have nz : K * n ≤ nrm z := by rw [mem_bl] at k; omega
      have h1 := le_nrm_sub z v
      have h2 := mem_zb.1 hv
      have h3 : K * n ≤ 2 * nrm (z - v) := by
        have : 2 * n ≤ K * n := Nat.mul_le_mul_right n K2
        omega
      have h4 : n ≤ nrm (z - v) := by
        have : 2 * n ≤ K * n := Nat.mul_le_mul_right n K2
        omega
      refine (g0_far hl mu hn h4).trans ?_
      have h5 : (K : ℝ) * n / 2 ≤ nrm (z - v) := by
        have : ((K * n : ℕ) : ℝ) ≤ ((2 * nrm (z - v) : ℕ) : ℝ) := by exact_mod_cast h3
        push_cast at this; linarith
      calc _ ≤ 256 * (cSl * (X / (n : ℝ) ^ 2)) / ((K : ℝ) * n / 2) ^ 2 := by gcongr
        _ = _ := by rw [hδ]; field_simp; ring
    refine (sum_le_sum t).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (F.up'.trans (by norm_num)) δ0
  have h1 : X ≤ NN l mu J (K * n) + (zb n).card * (2 * δ) := by
    refine (sum_le_sum pt).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    refine add_le_add_left (sum_le_sum_of_subset_of_nonneg (fun v hv => mem_bl.2 ?_) fun _ _ _ => gg_nn hl _ _ _) _
    have := mem_zb.1 hv
    have : 2 * n ≤ K * n := Nat.mul_le_mul_right n K2
    omega
  have c4 : ((zb n).card : ℝ) ≤ 81 * (n : ℝ) ^ 4 := by
    rw [zb_card]; push_cast
    have : (2 * (n : ℝ) + 1) ≤ 3 * n := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                                           linarith
    calc _ ≤ (3 * (n : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
      _ = _ := by ring
  have h2 : ((zb n).card : ℝ) * (2 * δ) ≤ X / 2 := by
    calc _ ≤ 81 * (n : ℝ) ^ 4 * (2 * δ) := mul_le_mul_of_nonneg_right c4 (by positivity)
      _ = 165888 * cSl / (K : ℝ) ^ 2 * X := by rw [hδ]; field_simp; ring
      _ ≤ 1 / 2 * X := by
          refine mul_le_mul_of_nonneg_right ?_ X0
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul hK hK (by positivity) K0.le
          nlinarith
      _ = _ := by ring
  linarith

set_option maxHeartbeats 1000000 in
/-- **The profile of the two-point function.** -/
theorem prof {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) : ∃ D : ℝ, 1 ≤ D ∧ ∀ Q : ℝ, 1 ≤ Q → ∃ κ : ℝ, 0 < κ ∧ ∀ {l mu : ℝ} {r j : ℕ}, 0 < l → 0 < r → r ≤ j → (j : ℝ) ≤ Q * r →
      l / (Jc (nphi l mu) : ℝ) ^ 2 * (1 + Real.log (1 + j)) ≤ κ →
      0 < zt l mu (Jc (nphi l mu)) r ∧ zt l mu (Jc (nphi l mu)) r ≤ D ∧ Prof l mu (Jc (nphi l mu)) (zt l mu (Jc (nphi l mu)) r) j D := by
  clear hl
  have C1 := (I one_pos 0).one
  have c1 : (1 : ℝ) ≤ cSl := FlatTriviality.one_cSl
  set K : ℕ := ⌈2 ^ 20 * cSl⌉₊ + 2 with hKd
  have hK : 2 ^ 20 * cSl ≤ (K : ℝ) := by rw [hKd]; push_cast; have := Nat.le_ceil (2 ^ 20 * cSl); linarith
  have K2 : 2 ≤ K := by omega
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  set A := 2 ^ 8 * (K : ℝ) ^ 2 with hA
  have A1 : 1 ≤ A := by have := one_le_pow₀ (n := 2) K1; linarith
  have cc : cSl ≤ cSl ^ 2 := by nlinarith
  have cc1 : 1 ≤ cSl ^ 2 := one_le_pow₀ c1
  set D := 128 * (2 ^ 14 * cSl ^ 2 * A) + 2 ^ 12 * C with hD
  have DA : 2 ^ 21 * cSl ^ 2 * A ≤ D := by rw [hD]; linarith
  have D0 : 0 ≤ D := by positivity
  refine ⟨D, by nlinarith, fun Q Q1 => ?_⟩
  set P := (2 ^ 18 : ℝ) ^ 2 + (K : ℝ) ^ 2 + Q ^ 2 with hP
  have P0 : 0 < P := by positivity
  set θ := 1 / (2 ^ 9 * P) with hθ
  have θ0 : 0 < θ := by positivity
  have θP : θ * (2 ^ 9 * P) = 1 := by rw [hθ]; field_simp
  have P1 : 1 ≤ P := by have := one_le_pow₀ (n := 2) K1; have := sq_nonneg Q; rw [hP]; linarith
  have θ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
  have lK : 0 ≤ Real.log K := Real.log_nonneg K1
  refine ⟨θ / (2 ^ 49 * C ^ 4 * (1 + Real.log K)), by positivity, ?_⟩
  intro l mu r j hl r0 rj jQ small
  set J := Jc (nphi l mu) with hJ
  have j0 : 0 < j := r0.trans_le rj
  have j0' : (0 : ℝ) < j := by exact_mod_cast j0
  have r0' : (0 : ℝ) < r := by exact_mod_cast r0
  have rj' : (r : ℝ) ≤ j := by exact_mod_cast rj
  -- the facts up to the size `K j`
  have F : ∀ n : ℕ, 0 < n → n ≤ K * j → Fc l mu J θ n := fun n n0 nL => by
    refine fac1 hl (I hl mu) hJ (L := K * j) ?_ θ1 n0 nL
    have L1 : Real.log (1 + ((K * j : ℕ) : ℝ)) ≤ Real.log K + Real.log (1 + j) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      push_cast; nlinarith
    have L2 : 0 ≤ Real.log (1 + (j : ℝ)) := Real.log_nonneg (by linarith)
    have L3 : 1 + Real.log (1 + ((K * j : ℕ) : ℝ)) ≤ (1 + Real.log K) * (1 + Real.log (1 + j)) := by nlinarith
    rw [le_div_iff₀ (by positivity)] at small
    calc _ ≤ 2 ^ 49 * C ^ 4 * (l / (J : ℝ) ^ 2 * ((1 + Real.log K) * (1 + Real.log (1 + j)))) := by gcongr
      _ = _ := by ring
      _ ≤ _ := small
  -- two scales
  have two : ∀ {s : ℝ} {m n : ℕ}, 0 < m → s ^ 2 ≤ P → 0 ≤ s → (n : ℝ) ≤ s * m → θ * (2 ^ 9 * (n : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 := fun {s m n} m0 sP s0 h => by
    have h1 : (n : ℝ) ^ 2 ≤ s ^ 2 * (m : ℝ) ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    calc _ ≤ θ * (2 ^ 9 * (P * (m : ℝ) ^ 2)) := by gcongr; exact h1.trans (by gcongr)
      _ = θ * (2 ^ 9 * P) * (m : ℝ) ^ 2 := by ring
      _ = _ := by rw [θP, one_mul]
  have sM : (2 ^ 18 : ℝ) ^ 2 ≤ P := by have := sq_nonneg (K : ℝ); have := sq_nonneg Q; rw [hP]; linarith
  have sK : (K : ℝ) ^ 2 ≤ P := by have := sq_nonneg Q; rw [hP]; linarith [sq_nonneg (2 ^ 18 : ℝ)]
  have sQ : Q ^ 2 ≤ P := by have := sq_nonneg (K : ℝ); rw [hP]; linarith [sq_nonneg (2 ^ 18 : ℝ)]
  have Np : ∀ n : ℕ, 0 < n → 0 < NN l mu J n := fun n n0 => NN_pos hl hJ n0
  have jK : j ≤ K * j := Nat.le_mul_of_pos_left j (by omega)
  -- the sum in infinite volume
  have cN : ∀ n : ℕ, 1 ≤ n → n ≤ j → ch l mu n ≤ A * NN l mu J n := fun n n1 nj => by
    have a := ch_NN hl mu K2 hK n1 (F _ (by positivity) (Nat.mul_le_mul_left K nj))
    have b := nx_up (mu := mu) hl hJ n1 (Nat.le_mul_of_pos_left n (by omega) : n ≤ K * n) (F n n1 (nj.trans jK)) (two n1 sK (by positivity) (by push_cast; exact le_rfl)) 0
    change NN l mu J (K * n) * _ ≤ _ at b
    have n0 : (0 : ℝ) < n := by exact_mod_cast n1
    have b' : NN l mu J (K * n) ≤ 128 * (K : ℝ) ^ 2 * NN l mu J n := by
      refine le_of_mul_le_mul_right (b.trans (le_of_eq ?_)) (by positivity : 0 < (n : ℝ) ^ 2)
      push_cast; ring
    rw [hA]; linarith
  set X := NN l mu J j / (j : ℝ) ^ 2 with hX
  have X0 : 0 < X := div_pos (Np j j0) (by positivity)
  have Xj : X * (j : ℝ) ^ 2 = NN l mu J j := by rw [hX]; field_simp
  -- growth towards smaller scales
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 ^ 18 := ⟨_, rfl⟩
  have MR : (M : ℝ) = 2 ^ 18 := by rw [hM]; norm_num
  have M2 : 2 ≤ M := by rw [hM]; norm_num
  have sM' : (M : ℝ) ^ 2 ≤ P := by rw [MR]; exact sM
  have grow : ∀ p : ℕ, ∀ k : ℕ, 0 < k → k ≤ j → j < M ^ (p + 1) * k → (NN l mu J k / (k : ℝ) ^ 2) ^ 3 * k ≤ (64 * X) ^ 3 * j := fun p => by
    induction p with
    | zero =>
      intro k k0 kj h
      have k0' : (0 : ℝ) < k := by exact_mod_cast k0
      have h' : (j : ℝ) ≤ M * k := by rw [zero_add, pow_one] at h; exact_mod_cast h.le
      have b := nn_low (mu := mu) hl hJ k0 kj (F k k0 (kj.trans jK)) (two k0 sM' (Nat.cast_nonneg _) h')
      have : NN l mu J k / (k : ℝ) ^ 2 ≤ 64 * X := by
        rw [hX, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have q : 0 ≤ NN l mu J k / (k : ℝ) ^ 2 := div_nonneg (Np k k0).le (by positivity)
      have kj' : (k : ℝ) ≤ j := by exact_mod_cast kj
      exact mul_le_mul (pow_le_pow_left₀ q this 3) kj' k0'.le (by positivity)
    | succ p ih =>
      intro k k0 kj h
      by_cases c : j < M ^ (p + 1) * k
      · exact ih k k0 kj c
      have k0' : (0 : ℝ) < k := by exact_mod_cast k0
      have hk : M * k ≤ j := (Nat.mul_le_mul_right k (Nat.le_self_pow (by omega) M)).trans (not_lt.1 c)
      have Mk0 : 0 < M * k := by positivity
      have b := nn_low (mu := mu) hl hJ k0 (Nat.le_mul_of_pos_left k (by omega) : k ≤ M * k) (F k k0 (kj.trans jK)) (two (n := M * k) k0 sM' (Nat.cast_nonneg _) (by push_cast; exact le_rfl))
      have i := ih (M * k) Mk0 hk (by rw [pow_succ, mul_assoc] at h; exact h)
      set N' := NN l mu J (M * k)
      push_cast at i b
      rw [MR] at i b
      have q : 0 ≤ NN l mu J k / (k : ℝ) ^ 2 := div_nonneg (Np k k0).le (by positivity)
      have : NN l mu J k / (k : ℝ) ^ 2 ≤ 64 * (N' / (2 ^ 18 * (k : ℝ)) ^ 2) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ 1)
        linarith
      calc _ ≤ (64 * (N' / (2 ^ 18 * (k : ℝ)) ^ 2)) ^ 3 * k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q this 3) k0'.le
        _ = (N' / (2 ^ 18 * (k : ℝ)) ^ 2) ^ 3 * (2 ^ 18 * k) := by ring
        _ ≤ _ := i
  have gr : ∀ k : ℕ, 0 < k → k ≤ j → (NN l mu J k / (k : ℝ) ^ 2) ^ 3 * k ≤ (64 * X) ^ 3 * j := fun k k0 kj => grow j k k0 kj (by
    have h1 : j + 1 < M ^ (j + 1) := Nat.lt_pow_self (by omega)
    have h2 := Nat.le_mul_of_pos_right (M ^ (j + 1)) k0
    omega)
  -- the constant of the cube
  have Fr := F r r0 (rj.trans jK)
  have m1 := mo_low hl Fr
  have m8 := mo_up hl Fr
  have m0 : 0 < mo l mu J r := lt_of_lt_of_le (by positivity) m1
  have Nr := Np r r0
  set ζ := zt l mu J r with hζ
  have ζ0 : 0 < ζ := by rw [hζ]; unfold zt; positivity
  have h2 := two r0 sQ (by linarith) jQ
  have Xζ : X ≤ 128 * ζ := by
    have b := nx_up (mu := mu) hl hJ r0 rj Fr h2 0
    change NN l mu J j * _ ≤ _ at b
    have : X ≤ 128 * (NN l mu J r / (r : ℝ) ^ 2) := by
      rw [hX, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [hζ]; unfold zt
    rw [div_le_div_iff₀ (by positivity) m0]
    have := mul_le_mul_of_nonneg_left m8 Nr.le
    linarith
  have ζD : ζ ≤ D := by
    have u := Nx_up (mu := mu) hl (I hl mu) r0 0
    change NN l mu J r ≤ _ at u
    have : ζ ≤ 32 * C := by
      rw [hζ]; unfold zt
      rw [div_le_iff₀ m0]
      have := mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ 32 * C)
      linarith
    have : 0 ≤ cSl ^ 2 * A := by positivity
    rw [hD]; linarith
  -- sums at large scales
  have big : ∀ m : ℕ, 1 ≤ m → j ≤ 4 * m → ch l mu m ≤ 16 * cSl * A * X * (m : ℝ) ^ 2 := fun m m1 h => by
    have cj := cN j j0 le_rfl
    rw [← Xj] at cj
    have m0' : (0 : ℝ) < m := by exact_mod_cast m1
    rcases le_total j m with k | k
    · refine (ch_slide hl mu j0 k).trans ?_
      have : ch l mu j / (j : ℝ) ^ 2 ≤ A * X := by rw [div_le_iff₀ (by positivity)]; linarith
      have q : 0 ≤ cSl * (A * X) * (m : ℝ) ^ 2 := by positivity
      calc _ ≤ cSl * (A * X) * (m : ℝ) ^ 2 := by gcongr
        _ ≤ _ := by linarith
    · have h' : (j : ℝ) ≤ 4 * m := by exact_mod_cast h
      refine ((ch_mono hl mu k).trans cj).trans ?_
      calc _ ≤ A * (X * (4 * (m : ℝ)) ^ 2) := by gcongr
        _ = 1 * (16 * A * X * (m : ℝ) ^ 2) := by ring
        _ ≤ cSl * (16 * A * X * (m : ℝ) ^ 2) := by gcongr
        _ = _ := by ring
  have mxc : ∀ v : Z4, (v = 0 ∧ mx v = 1) ∨ (mx v = nrm v ∧ 1 ≤ nrm v) := fun v => by
    by_cases h : v = 0
    · exact Or.inl ⟨h, by rw [h]; unfold mx; rw [nrm_zero]; rfl⟩
    · exact Or.inr ⟨max_eq_right (nrm_pos h), nrm_pos h⟩
  have pt : ∀ v : Z4, g0 l mu J v * (mx v : ℝ) ^ 2 ≤ 256 * cSl * (ch l mu (mx v) / (mx v : ℝ) ^ 2) := fun v => by
    rcases mxc v with ⟨rfl, h⟩ | ⟨h, h1⟩
    · rw [h]; simp only [Nat.cast_one, one_pow, mul_one, div_one]
      have : g0 l mu J 0 ≤ ch l mu 1 := single_le_sum (f := g0 l mu J) (fun _ _ => g0_nn hl _) (mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _))
      exact this.trans (le_mul_of_one_le_left (ch_nn hl mu 1) (by linarith))
    · have g := g0_far hl mu h1 (le_refl (nrm v))
      rw [h]
      have : (0 : ℝ) < nrm v := by exact_mod_cast h1
      rw [le_div_iff₀ (by positivity)] at g
      exact g.trans (le_of_eq (by ring))
  refine ⟨ζ0, ζD, ⟨fun v hv => ?_, fun v hv => ?_, fun m m1 h => ?_⟩⟩
  · have m1 : 1 ≤ mx v := le_max_left 1 _
    have m0' : (0 : ℝ) < mx v := by exact_mod_cast m1
    rw [le_div_iff₀ (by positivity)]
    refine (pt v).trans ?_
    have b := big (mx v) m1 hv
    rw [← div_le_iff₀ (by positivity)] at b
    calc _ ≤ 256 * cSl * (16 * cSl * A * X) := by gcongr
      _ ≤ 256 * cSl * (16 * cSl * A * (128 * ζ)) := by gcongr
      _ = 2 ^ 19 * cSl ^ 2 * A * ζ := by ring
      _ ≤ D * ζ := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ DA) ζ0.le
          gcongr <;> norm_num
  · have m1 : 1 ≤ mx v := le_max_left 1 _
    have m0' : (0 : ℝ) < mx v := by exact_mod_cast m1
    have g := gr (mx v) m1 hv
    have p : g0 l mu J v * (mx v : ℝ) ^ 2 ≤ 256 * cSl * A * (NN l mu J (mx v) / (mx v : ℝ) ^ 2) := by
      refine (pt v).trans ?_
      have := div_le_div_of_nonneg_right (cN (mx v) m1 hv) (by positivity : 0 ≤ (mx v : ℝ) ^ 2)
      calc _ ≤ 256 * cSl * (A * NN l mu J (mx v) / (mx v : ℝ) ^ 2) := by gcongr
        _ = _ := by ring
    have g00 := g0_nn (mu := mu) (J := J) hl v
    calc _ ≤ (256 * cSl * A * (NN l mu J (mx v) / (mx v : ℝ) ^ 2)) ^ 3 * mx v := by gcongr
      _ = (256 * cSl * A) ^ 3 * ((NN l mu J (mx v) / (mx v : ℝ) ^ 2) ^ 3 * mx v) := by ring
      _ ≤ (256 * cSl * A) ^ 3 * ((64 * X) ^ 3 * j) := by gcongr
      _ = (2 ^ 14 * cSl * A * X) ^ 3 * j := by ring
      _ ≤ (D * ζ) ^ 3 * j := by
          have : 2 ^ 14 * cSl * A * X ≤ D * ζ := by
            calc _ ≤ 2 ^ 14 * cSl ^ 2 * A * (128 * ζ) := by gcongr
              _ = 2 ^ 21 * cSl ^ 2 * A * ζ := by ring
              _ ≤ _ := by gcongr
          gcongr
  · refine (big m m1 h).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc _ ≤ 16 * cSl ^ 2 * A * (128 * ζ) := by gcongr
      _ = 2 ^ 11 * cSl ^ 2 * A * ζ := by ring
      _ ≤ D * ζ := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ DA) ζ0.le
          gcongr <;> norm_num

end

end DSTriviality.Exit
