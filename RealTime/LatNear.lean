import RealTime.LatScale

/-!
# The critical two-point function at short distances

`Crit S J ζ a`: what is used about the critical two-point function `S` along the scales `a n`.  `dn n x = J S(x)/(a² ζ(a))` tends to `1/(4π²|u|²)`.
`Crit.near`: the sums of `a³ dn` over the sites of a spatial slice at distance at most `r` from the origin are small, if `r` is small, uniformly in `a` and in the slice.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Current DSTriviality.Flat

/-- `1/(4π²|u|²)`. -/
noncomputable def Kf (u : Fin 4 → ℝ) : ℝ := 1 / (4 * Real.pi ^ 2 * ∑ j, u j ^ 2)

structure Crit (S : Z4 → ℝ) (J : ℝ) (ζ : ℝ → ℝ) (a : ℕ → ℝ) : Prop where
  Jp : 0 < J
  S0 : ∀ x, 0 ≤ S x
  top : ∀ x, S x ≤ S 0
  ap : ∀ n, 0 < a n
  a0 : Tendsto a atTop (𝓝 0)
  zp : ∀ k, 0 < k → k < Real.pi → 0 < ζ k
  mono : ∀ k k', 0 < k → k ≤ k' → k' < Real.pi → ζ k ≤ ζ k'
  far : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (k : ℕ) (x : Z4), 4 * 2 ^ k ≤ nrm x → J * S x ≤ C₁ * ζ ((1 / 2) ^ k) / 4 ^ k
  tame : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ m : ℕ, 2 ^ m * a n ≤ 2 → ζ (2 ^ m * a n) ≤ C * (3 / 2) ^ m * ζ (a n)
  pt : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (x : ℕ → Z4) (u : Fin 4 → ℝ), u ≠ 0 → (∀ j, Tendsto (fun n => a (φ n) * x n j) atTop (𝓝 (u j))) →
    Tendsto (fun n => J * S (x n) / (a (φ n) ^ 2 * ζ (a (φ n)))) atTop (𝓝 (Kf u))

/-- The normalised two-point function. -/
noncomputable def dn (S : Z4 → ℝ) (J : ℝ) (ζ : ℝ → ℝ) (a : ℝ) (x : Z4) : ℝ := J * S x / (a ^ 2 * ζ a)

section mod
variable {ρ ρ' : Measure ℝ} (M : Gap.Mod ρ ρ')
include M

open Gap in
theorem crit_mod {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) (cr : Slow ρ (Jc ρ') a) (tm : Tame ρ (Jc ρ') a) : Crit (GJ ρ' (Jc ρ')) (Jc ρ') (zeta ρ (Jc ρ')) a := by
  obtain ⟨-, -, -, -, -, -, zp, -, mono, -⟩ := (transform_of M).2 _ ((M.crit _).2 rfl)
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F'⟩ := facts_crit M.law M.lieb M.fin M.bdd
  have m4 : Mono4 (GJ ρ' (Jc ρ')) := F'.C3
  have S0 : ∀ x, 0 ≤ GJ ρ' (Jc ρ') x := fun _ => ENNReal.toReal_nonneg
  have Jp := M.Jpos
  refine ⟨Jp, S0, fun x => m4 0 x (by rw [show nrm (0 : Z4) = 0 from Nat.le_zero.1 (nrm_le.2 fun i => by simp)]; simp), ap, a0, zp, mono, ?_, tm, fun φ hφ x u u0 hx => ?_⟩
  · obtain ⟨gl, gt, cg, gi, hg⟩ := M.hat
    have cu : 0 ≤ cUp := cUp_nonneg
    refine ⟨4 * cUp * Real.pi ^ 2, by positivity, fun k x hk => ?_⟩
    have c := chi_ge m4 (v := x) (r := 2 ^ k) hk
    have s := (cmp_s M.law M.lieb M.fin M.bdd gl hg (a := (1 / 2) ^ k) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).2
    have e : (1 : ℝ) / (1 / 2) ^ k = ((2 ^ k : ℕ) : ℝ) := by rw [one_div, one_div, inv_pow, inv_inv]; push_cast; rfl
    rw [e, Nat.floor_natCast] at s
    rw [zeta_eq]
    set z := zc (critHat ρ (Jc ρ')) ((1 / 2) ^ k)
    set X := chiB (GJ ρ' (Jc ρ')) (2 ^ k)
    have q : (0 : ℝ) < 2 ^ k := by positivity
    have q4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have qi : ((1 / 2 : ℝ) ^ k) ^ 2 = 1 / (2 ^ k) ^ 2 := by rw [one_div, inv_pow, inv_pow, one_div]
    rw [qi, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at s
    push_cast at c
    have c' : ((2 : ℝ) ^ k) ^ 4 * GJ ρ' (Jc ρ') x ≤ X := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q.le (by linarith) 4) (S0 x)).trans c
    rw [q4, le_div_iff₀ (by positivity)]
    have h : ((2 : ℝ) ^ k) ^ 2 * (GJ ρ' (Jc ρ') x * (2 ^ k) ^ 2) ≤ (2 ^ k) ^ 2 * (4 * cUp * Real.pi ^ 2 * z) := by nlinarith
    have h := le_of_mul_le_mul_left h (by positivity)
    nlinarith
  · have cr' : Slow ρ (Jc ρ') (a ∘ φ) := fun k k0 => (cr k k0).comp hφ.tendsto_atTop
    have t := (critA_of M _ ((M.crit _).2 rfl) (a ∘ φ) (fun n => ap _) (a0.comp hφ.tendsto_atTop) cr').2.1 x u u0 hx
    rw [M.tpc] at t
    refine t.congr fun n => ?_
    simp only [Function.comp]
    rw [← div_eq_inv_mul, div_div]

end mod

section crit
variable {S : Z4 → ℝ} {J : ℝ} {ζ : ℝ → ℝ} {a : ℕ → ℝ} (c : Crit S J ζ a)
include c

lemma Crit.za : ∀ᶠ n in atTop, 0 < ζ (a n) := (c.a0.eventually_lt_const Real.pi_pos).mono fun n hn => c.zp _ (c.ap n) hn

omit c in
/-- The dyadic scale. -/
lemma dyad_scale {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) : ∃ M : ℕ, (2 : ℝ) ^ M * a ≤ 1 ∧ 1 < (2 : ℝ) ^ (M + 1) * a := by
  refine ⟨Nat.log 2 ⌊1 / a⌋₊, ?_, ?_⟩
  · have f1 : 1 ≤ ⌊1 / a⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ a0]; linarith)
    have : ((2 ^ Nat.log 2 ⌊1 / a⌋₊ : ℕ) : ℝ) ≤ 1 / a := (Nat.cast_le.2 (Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le (by positivity))
    rw [le_div_iff₀ a0] at this; exact_mod_cast this
  · have h1 : (⌊1 / a⌋₊ : ℝ) + 1 ≤ ((2 ^ (Nat.log 2 ⌊1 / a⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two _
    have := (Nat.lt_floor_add_one (1 / a)).trans_le h1
    rw [div_lt_iff₀ a0] at this; exact_mod_cast this

/-- `a/ζ(a) → 0`. -/
lemma Crit.diag : Tendsto (fun n => a n / ζ (a n)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := c.tame
  have pi3 := Real.pi_gt_three
  have zh := c.zp (1 / 2) (by norm_num) (by linarith)
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (show 0 < ε * ζ (1 / 2) / (|C| + 1) by positivity) (show (3 / 4 : ℝ) < 1 by norm_num)
  filter_upwards [hC, c.za, c.a0.eventually_le_const one_pos, c.a0.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ L by positivity)] with n h1 h2 h3 h4
  obtain ⟨M, m1, m2⟩ := dyad_scale (c.ap n) h3
  have ap := c.ap n
  have q : (0 : ℝ) < 2 ^ M := by positivity
  have LM : L ≤ M := by
    by_contra k
    push Not at k
    have : (2 : ℝ) ^ (M + 1) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) k
    have e : (2 : ℝ) ^ L * (1 / 2) ^ L = 1 := by rw [← mul_pow]; norm_num
    have : (2 : ℝ) ^ (M + 1) * a n ≤ 2 ^ L * (1 / 2) ^ L := mul_le_mul this h4.le ap.le (by positivity)
    linarith
  have t := h1 M (by linarith)
  have t2 := c.mono (1 / 2) (2 ^ M * a n) (by norm_num) (by rw [pow_succ] at m2; linarith) (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ h2]
  have A : ζ (1 / 2) ≤ (|C| + 1) * (3 / 2) ^ M * ζ (a n) := (t2.trans t).trans (by gcongr; linarith [le_abs_self C])
  have B : a n * (3 / 2 : ℝ) ^ M ≤ (3 / 4) ^ M := by
    have : (3 / 2 : ℝ) ^ M = (3 / 4) ^ M * 2 ^ M := by rw [← mul_pow]; norm_num
    rw [this]; have : (0 : ℝ) < (3 / 4) ^ M := by positivity
    nlinarith
  have D : (3 / 4 : ℝ) ^ M ≤ (3 / 4) ^ L := pow_le_pow_of_le_one (by norm_num) (by norm_num) LM
  have E := lt_of_le_of_lt (B.trans D) hL
  rw [lt_div_iff₀ (by positivity)] at E
  have : a n * ζ (1 / 2) < ε * ζ (a n) * ζ (1 / 2) := by
    calc a n * ζ (1 / 2) ≤ a n * ((|C| + 1) * (3 / 2) ^ M * ζ (a n)) := by gcongr
      _ = (a n * (3 / 2) ^ M * (|C| + 1)) * ζ (a n) := by ring
      _ < (ε * ζ (1 / 2)) * ζ (a n) := by gcongr
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right this zh.le

omit c in
lemma slice_card (R : ℕ) (A : Finset (Fin 3 → ℤ)) (h : ∀ z ∈ A, ∀ i, (z i).natAbs ≤ R) : (#A : ℝ) ≤ (2 * R + 1) ^ 3 := by
  have : A ⊆ Fintype.piFinset fun _ : Fin 3 => Icc (-(R : ℤ)) R := fun z hz => by
    rw [Fintype.mem_piFinset]; intro i; have := h z hz i; rw [mem_Icc]; omega
  have k := card_le_card this
  rw [Fintype.card_piFinset] at k
  simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin] at k
  have e : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [e] at k
  exact_mod_cast k

omit c in
lemma nrm_cons (j : ℤ) (z : Fin 3 → ℤ) (i : Fin 3) : (z i).natAbs ≤ nrm (Fin.cons j z : Z4) := le_nrm (Fin.cons j z : Z4) i.succ

set_option maxHeartbeats 1000000 in
/-- **Short distances.** -/
theorem Crit.near {δ : ℝ} (δ0 : 0 < δ) : ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ (j : ℤ) (A : Finset (Fin 3 → ℤ)), (∀ z ∈ A, ∀ i, a n * |(z i : ℝ)| ≤ r) →
    ∑ z ∈ A, a n ^ 3 * dn S J ζ (a n) (Fin.cons j z) ≤ δ := by
  classical
  obtain ⟨C₁, C1, far⟩ := c.far
  obtain ⟨C, hC⟩ := c.tame
  set B := 32768 * C₁ * (|C| + 1) * (3 / 2) * 4 + 1 with hB
  have B0 : 0 < B := by positivity
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 / B by positivity) (show (3 / 4 : ℝ) < 1 by norm_num)
  have pi3 := Real.pi_gt_three
  refine ⟨(1 / 2) ^ (L + 1), by positivity, ?_⟩
  have dg := (c.diag.mul_const (J * S 0 * 343)).eventually_lt_const (show 0 * (J * S 0 * 343) < δ / 2 by linarith)
  filter_upwards [hC, c.za, c.a0.eventually_le_const one_pos, dg] with n h1 h2 h3 h4 j A hA
  obtain ⟨M, m1, m2⟩ := dyad_scale (c.ap n) h3
  have ap := c.ap n
  have Jp := c.Jp
  have val : ∀ x, a n ^ 3 * dn S J ζ (a n) x = a n / ζ (a n) * (J * S x) := fun x => by
    unfold dn; field_simp
  simp only [val]
  -- the sup norm in space
  set s : (Fin 3 → ℤ) → ℕ := fun z => univ.sup fun i => (z i).natAbs with hs
  have sl : ∀ z i, (z i).natAbs ≤ s z := fun z i => le_sup (f := fun i => (z i).natAbs) (mem_univ i)
  have sn : ∀ z, s z ≤ nrm (Fin.cons j z : Z4) := fun z => Finset.sup_le fun i _ => nrm_cons j z i
  have sr : ∀ z ∈ A, a n * s z ≤ (1 / 2) ^ (L + 1) := fun z hz => by
    obtain ⟨i, -, hi⟩ := exists_mem_eq_sup (univ : Finset (Fin 3)) univ_nonempty fun i => (z i).natAbs
    have := hA z hz i
    change s z = (z i).natAbs at hi
    rw [hi, Nat.cast_natAbs, Int.cast_abs]; exact this
  rw [← sum_filter_add_sum_filter_not A (fun z => s z < 4)]
  have p1 : ∑ z ∈ A with s z < 4, a n / ζ (a n) * (J * S (Fin.cons j z)) ≤ δ / 2 := by
    have q : 0 ≤ a n / ζ (a n) * (J * S 0) := mul_nonneg (by positivity) (mul_nonneg Jp.le (c.S0 0))
    refine (sum_le_card_nsmul _ _ (a n / ζ (a n) * (J * S 0)) fun z _ => by have := c.top (Fin.cons j z); gcongr).trans ?_
    rw [nsmul_eq_mul]
    have k := slice_card 3 ({z ∈ A | s z < 4}) fun z hz i => (sl z i).trans (by have := (mem_filter.1 hz).2; omega)
    have k : (#{z ∈ A | s z < 4} : ℝ) ≤ 343 := k.trans_eq (by norm_num)
    have : (#{z ∈ A | s z < 4} : ℝ) * (a n / ζ (a n) * (J * S 0)) ≤ 343 * (a n / ζ (a n) * (J * S 0)) := mul_le_mul_of_nonneg_right k q
    linarith
  have p2 : ∑ z ∈ A with ¬ s z < 4, a n / ζ (a n) * (J * S (Fin.cons j z)) ≤ δ / 2 := by
    -- dyadic shells
    set f : (Fin 3 → ℤ) → ℕ := fun z => Nat.log 2 (s z) - 2 with hf
    have lg : ∀ z, 4 ≤ s z → 4 * 2 ^ f z ≤ s z ∧ s z < 8 * 2 ^ f z := fun z hz => by
      have a1 := Nat.pow_log_le_self 2 (show s z ≠ 0 by omega)
      have a2 := Nat.lt_pow_succ_log_self one_lt_two (s z)
      have a3 : 2 ≤ Nat.log 2 (s z) := by
        have := Nat.log_mono_right (b := 2) hz
        rwa [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.log_pow one_lt_two] at this
      have e : Nat.log 2 (s z) = f z + 2 := by change _ = Nat.log 2 (s z) - 2 + 2; omega
      rw [e] at a1 a2
      rw [Nat.succ_eq_add_one, pow_succ] at a2
      rw [pow_add] at a1 a2
      omega
    have up : ∀ z ∈ A, 4 ≤ s z → f z + L < M + 1 := fun z hz h => by
      have b := sr z hz
      have b1 : ((4 * 2 ^ f z : ℕ) : ℝ) ≤ s z := by exact_mod_cast (lg z h).1
      push_cast at b1
      by_contra k
      push Not at k
      have e : (2 : ℝ) ^ L * (1 / 2) ^ L = 1 := by rw [← mul_pow]; norm_num
      have k1 : (2 : ℝ) ^ (M + 1) ≤ 2 ^ (f z + L) := pow_le_pow_right₀ (by norm_num) k
      have k2 : (2 : ℝ) ^ (M + 1) * a n ≤ 2 ^ f z * 2 ^ L * a n := by rw [← pow_add]; gcongr
      have k3 : 4 * 2 ^ f z * a n ≤ (1 / 2) ^ L := by
        have h5 : (1 / 2 : ℝ) ^ (L + 1) ≤ (1 / 2) ^ L := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        nlinarith
      have k4 : 4 * 2 ^ f z * a n * 2 ^ L ≤ (1 / 2) ^ L * 2 ^ L := by gcongr
      have : 0 ≤ 2 ^ f z * 2 ^ L * a n := by positivity
      nlinarith
    have mp : ∀ z ∈ ({z ∈ A | ¬ s z < 4} : Finset _), f z ∈ range (M + 1 - L) := fun z hz => by
      have := mem_filter.1 hz
      have := up z this.1 (not_lt.1 this.2)
      rw [mem_range]; omega
    rw [← sum_fiberwise_of_maps_to mp]
    -- one shell
    have shell : ∀ k ∈ range (M + 1 - L), ∑ z ∈ ({z ∈ A | ¬ s z < 4} : Finset _) with f z = k, a n / ζ (a n) * (J * S (Fin.cons j z)) ≤ 32768 * C₁ * (|C| + 1) * (3 / 2) * (3 / 4) ^ (M - k) := fun k hk => by
      have kM : k ≤ M := by have := mem_range.1 hk; omega
      have zk : 0 < ζ ((1 / 2) ^ k) := c.zp _ (by positivity) ((pow_le_one₀ (by norm_num) (by norm_num)).trans_lt (by linarith))
      have v : ∀ z ∈ ({z ∈ ({z ∈ A | ¬ s z < 4} : Finset _) | f z = k} : Finset _), a n / ζ (a n) * (J * S (Fin.cons j z)) ≤ a n / ζ (a n) * (C₁ * ζ ((1 / 2) ^ k) / 4 ^ k) := fun z hz => by
        obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
        have h4 := not_lt.1 (mem_filter.1 hz1).2
        have := far k (Fin.cons j z) (by rw [← hz2]; exact (lg z h4).1.trans (sn z))
        gcongr
      refine (sum_le_card_nsmul _ _ _ v).trans ?_
      rw [nsmul_eq_mul]
      have cd : (#({z ∈ ({z ∈ A | ¬ s z < 4} : Finset _) | f z = k} : Finset _) : ℝ) ≤ 32768 * 8 ^ k := by
        refine (slice_card (8 * 2 ^ k) _ fun z hz i => (sl z i).trans ?_).trans ?_
        · obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
          have := (lg z (not_lt.1 (mem_filter.1 hz1).2)).2
          rw [hz2] at this; exact this.le
        · have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          have e8 : (8 : ℝ) ^ k = (2 ^ k) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [e8, show (32768 : ℝ) * (2 ^ k) ^ 3 = (32 * 2 ^ k) ^ 3 by ring]
          push_cast
          exact pow_le_pow_left₀ (by positivity) (by linarith) 3
      have tk : ζ ((1 / 2) ^ k) ≤ (|C| + 1) * (3 / 2) ^ (M + 1 - k) * ζ (a n) := by
        have e : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
        have e2 : (2 : ℝ) ^ (M + 1) = 2 ^ (M + 1 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
        have qk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        have l2 : 2 ^ (M + 1 - k) * a n ≤ 2 := by
          have : (2 : ℝ) ^ (M + 1 - k) ≤ 2 ^ (M + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          rw [pow_succ 2 M] at this
          have : (2 : ℝ) ^ (M + 1 - k) * a n ≤ 2 ^ M * 2 * a n := by gcongr
          linarith
        have l1 : (1 / 2 : ℝ) ^ k ≤ 2 ^ (M + 1 - k) * a n := by
          rw [e2] at m2
          have : (2 : ℝ) ^ k * (1 / 2) ^ k ≤ 2 ^ k * (2 ^ (M + 1 - k) * a n) := by rw [e]; linarith
          exact le_of_mul_le_mul_left this (by positivity)
        refine ((c.mono _ _ (by positivity) l1 (by linarith)).trans (h1 _ l2)).trans ?_
        gcongr; linarith [le_abs_self C]
      calc _ ≤ 32768 * 8 ^ k * (a n / ζ (a n) * (C₁ * ((|C| + 1) * (3 / 2) ^ (M + 1 - k) * ζ (a n)) / 4 ^ k)) := by gcongr
        _ = 32768 * C₁ * (|C| + 1) * (a n * ((8 : ℝ) ^ k / 4 ^ k) * (3 / 2) ^ (M + 1 - k)) := by field_simp
        _ ≤ 32768 * C₁ * (|C| + 1) * ((3 / 2) * (3 / 4) ^ (M - k)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← div_pow, show (8 / 4 : ℝ) = 2 by norm_num, show M + 1 - k = (M - k) + 1 by omega, pow_succ]
          have e1 : (3 / 2 : ℝ) ^ (M - k) = (3 / 4) ^ (M - k) * 2 ^ (M - k) := by rw [← mul_pow]; norm_num
          have e2 : (2 : ℝ) ^ M = 2 ^ (M - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
          rw [e1]
          have : (0 : ℝ) < (3 / 4) ^ (M - k) := by positivity
          calc a n * 2 ^ k * ((3 / 4) ^ (M - k) * 2 ^ (M - k) * (3 / 2)) = (3 / 2) * (3 / 4) ^ (M - k) * (2 ^ M * a n) := by rw [e2]; ring
            _ ≤ (3 / 2) * (3 / 4) ^ (M - k) * 1 := by gcongr
            _ = _ := mul_one _
        _ = _ := by ring
    refine (sum_le_sum shell).trans ?_
    rw [← mul_sum]
    have geo : ∑ k ∈ range (M + 1 - L), (3 / 4 : ℝ) ^ (M - k) ≤ 4 * (3 / 4) ^ L := by
      have g : ∀ K : ℕ, K + L ≤ M + 1 → ∑ k ∈ range K, (3 / 4 : ℝ) ^ (M - k) ≤ 4 * (3 / 4) ^ (M + 1 - K) := fun K => by
        induction K with
        | zero => intro _; rw [range_zero, sum_empty]; positivity
        | succ K ih =>
          intro h
          rw [sum_range_succ]
          have := ih (by omega)
          rw [show M + 1 - K = (M - K) + 1 by omega, pow_succ] at this
          rw [show M + 1 - (K + 1) = M - K by omega]
          linarith
      rcases le_or_gt L (M + 1) with h | h
      · have := g (M + 1 - L) (by omega)
        rwa [show M + 1 - (M + 1 - L) = L by omega] at this
      · rw [show M + 1 - L = 0 by omega, range_zero, sum_empty]; positivity
    calc _ ≤ 32768 * C₁ * (|C| + 1) * (3 / 2) * (4 * (3 / 4) ^ L) := by gcongr
      _ = (B - 1) * (3 / 4) ^ L := by rw [hB]; ring
      _ ≤ B * (3 / 4) ^ L := by gcongr; linarith
      _ ≤ B * (δ / 2 / B) := by gcongr
      _ = δ / 2 := by field_simp
  linarith

end crit

end RealTime.Lat
