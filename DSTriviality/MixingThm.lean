import DSTriviality.MixingVar
import Mathlib.Combinatorics.Pigeonhole

/-!
# Moving the far source, and the mixing theorem

* `Many`: the number of regular scales, (C5) of `sphere_paper.tex`; `scales_exist` picks well-separated ones.
* `far_site`: `lem:far` for a single far site at a regular scale, from (H1) and (P2).
* `move`: `lem:move`.
* `mixing_theorem`: `thm:mix`, from (H1), (H2), (C1), (C2) and (C5).
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

/-! ## Scales -/

/-- (C5): for `a ≥ 2` and `B ≥ a³` there are at least `c₅ log(B/a)` regular `k` with `a ≤ 2^k ≤ B`. -/
def Many (G₀ : Z4 → ℝ) (P c₀ c₅ : ℝ) : Prop := ∀ a B : ℕ, 2 ≤ a → a ^ 3 ≤ B →
  ∃ s : Finset ℕ, (∀ k ∈ s, a ≤ 2 ^ k ∧ 2 ^ k ≤ B ∧ Reg G₀ P c₀ k) ∧ c₅ * Real.log ((B : ℝ) / a) ≤ s.card

/-- The distance of the chosen scales. -/
noncomputable def gapN (P : ℝ) : ℕ := ⌈P⌉₊ + 2

lemma gapN_lt (P : ℝ) : P < 2 ^ gapN P := by
  have h1 : (⌈P⌉₊ : ℝ) < 2 ^ gapN P := by
    have : ⌈P⌉₊ < 2 ^ gapN P := (Nat.lt_add_of_pos_right (by norm_num)).trans (Nat.lt_two_pow_self (n := gapN P))
    exact_mod_cast this
  exact (Nat.le_ceil P).trans_lt h1

/-- The constant in the number of chosen scales. -/
noncomputable def cSc (P c₅ : ℝ) : ℝ := c₅ / (64 * gapN P)

lemma cSc_pos {P c₅ : ℝ} (h : 0 < c₅) : 0 < cSc P c₅ := by
  have : (0 : ℝ) < gapN P := by exact_mod_cast (by unfold gapN; omega : 0 < gapN P)
  unfold cSc; positivity

lemma cube_le {r : ℕ} (h : 8 ≤ r) : (r + 1) ^ 3 ≤ 2 * r ^ 3 := by
  have h1 : 8 * r ≤ r * r := Nat.mul_le_mul_right r h
  have h2 : 8 * (r * r) ≤ r * (r * r) := Nat.mul_le_mul_right _ h
  calc (r + 1) ^ 3 = r * (r * r) + 3 * (r * r) + 3 * r + 1 := by ring
    _ ≤ r * (r * r) + r * (r * r) := by omega
    _ = 2 * r ^ 3 := by ring

/-- If `N < (r+1)^e` then `log N ≤ 2e log r`. -/
lemma log_root {r N e : ℕ} (hr : 2 ≤ r) (N0 : 0 < N) (h : N < (r + 1) ^ e) : Real.log N ≤ 2 * e * Real.log r := by
  have h1 : N ≤ r ^ (2 * e) := by
    rw [pow_mul]
    exact (le_of_lt h).trans (Nat.pow_le_pow_left (by nlinarith) e)
  have h2 : (N : ℝ) ≤ (r : ℝ) ^ (2 * e) := by exact_mod_cast h1
  calc Real.log N ≤ Real.log ((r : ℝ) ^ (2 * e)) := Real.log_le_log (by exact_mod_cast N0) h2
    _ = _ := by rw [Real.log_pow]; push_cast; ring

lemma log_num {c₅ g : ℝ} (hc : 0 < c₅) {r N m : ℕ} (r8 : 8 ≤ r) (l1 : Real.log N ≤ 128 * Real.log r) (g0 : 0 < g)
    (hcard : c₅ * Real.log (((2 * r ^ 3 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ≤ m) : c₅ / (64 * g) * Real.log N ≤ m / g := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have l2 : 2 * Real.log r ≤ Real.log (((2 * r ^ 3 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
    rw [show 2 * Real.log r = Real.log ((r : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    have r1' : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    push_cast
    rw [le_div_iff₀ (by positivity)]
    have : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := pow_le_pow_right₀ r1' (by norm_num)
    linarith [show (r : ℝ) ^ 2 * (r + 1) = (r : ℝ) ^ 3 + (r : ℝ) ^ 2 by ring]
  have l3 := (mul_le_mul_of_nonneg_left l2 hc.le).trans hcard
  have l4 := mul_le_mul_of_nonneg_left l1 hc.le
  rw [show c₅ / (64 * g) * Real.log N = c₅ * Real.log N / 64 / g by field_simp]
  refine div_le_div_of_nonneg_right ?_ g0.le
  linarith

/-- **The set `𝒦` of the paper exists.** -/
lemma scales_exist {G₀ : Z4 → ℝ} {P c₀ c₅ : ℝ} (hc : 0 < c₅) (H : Many G₀ P c₀ c₅) {n N : ℕ} (hn : 2 ≤ n)
    (hN : n ^ 768 ≤ N) : ∃ 𝒦 : Finset ℕ, (∀ k ∈ 𝒦, N ≤ (2 ^ k) ^ 64 ∧ (2 ^ (k + 1)) ^ 16 ≤ N) ∧
      (∀ k ∈ 𝒦, Reg G₀ P c₀ k) ∧ (∀ k ∈ 𝒦, ∀ l ∈ 𝒦, k < l → k + 2 ≤ l ∧ P * 2 ^ k < 2 ^ l) ∧
      cSc P c₅ * Real.log N ≤ 𝒦.card := by
  obtain ⟨r, r1, r2, r3⟩ := exists_root (e := 64) (N := N) (k := n ^ 12) (by norm_num) (by rwa [← pow_mul])
  have r8 : 8 ≤ r := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
      _ ≤ n ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ r := r1
  obtain ⟨s, hs, hcard⟩ := H (r + 1) (2 * r ^ 3) (by omega) (cube_le r8)
  set g := gapN P with hg
  have g2 : 2 ≤ g := by rw [hg]; unfold gapN; omega
  have g0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  obtain ⟨y, _, hy⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := s) (t := range g) (f := fun k => k % g)
    (b := (s.card : ℝ) / g) (fun k _ => mem_range.2 (Nat.mod_lt _ (by omega))) ⟨0, mem_range.2 (by omega)⟩
    (by rw [card_range, nsmul_eq_mul]; field_simp; exact le_rfl)
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  refine ⟨s.filter fun k => k % g = y, fun k hk => ?_, fun k hk => (hs k (mem_filter.1 hk).1).2.2, fun k hk l hl h => ?_, ?_⟩
  · obtain ⟨h1, h2, _⟩ := hs k (mem_filter.1 hk).1
    refine ⟨r3.le.trans (Nat.pow_le_pow_left h1 64), le_trans ?_ r2⟩
    have : 2 ^ (k + 1) ≤ r ^ 4 := by
      calc 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        _ ≤ 4 * r ^ 3 := by omega
        _ ≤ r * r ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = r ^ 4 := by ring
    calc (2 ^ (k + 1)) ^ 16 ≤ (r ^ 4) ^ 16 := Nat.pow_le_pow_left this 16
      _ = r ^ 64 := by rw [← pow_mul]
  · have e : k + g ≤ l := by
      have a : k % g = l % g := (mem_filter.1 hk).2.trans (mem_filter.1 hl).2.symm
      have b : g ∣ l - k := (Nat.modEq_iff_dvd' h.le).1 a
      have := Nat.le_of_dvd (by omega) b
      omega
    refine ⟨by omega, ?_⟩
    calc P * 2 ^ k < 2 ^ g * 2 ^ k := mul_lt_mul_of_pos_right (gapN_lt P) (by positivity)
      _ = 2 ^ (k + g) := by ring
      _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) e
  · refine le_trans ?_ hy
    have N0 : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by omega)) hN
    have l1 := log_root (by omega) N0 r3
    norm_num at l1
    exact log_num hc r8 l1 (by exact_mod_cast (by omega : 0 < g)) hcard

section
variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {b : ℕ}
  {K : Sym2 (V × Fin b) → ℝ≥0} {Q J : ℝ≥0} {p : V → Z4} {G₀ : Z4 → ℝ} {L : ℕ} {η C₁ c₂ : ℝ}

/-! ## A single far site -/

/-- The weight of a single far site. -/
def one1 (z : V) (y : V) : ℝ≥0 := if y = z then 1 else 0

lemma hh_one (x z : V) : hh K Q univ (one1 z) x = GG K Q x z := by
  unfold hh one1
  rw [sum_eq_single z (fun y _ h => by simp [h]) (fun h => absurd (mem_univ z) h)]
  simp

/-- **`lem:far` for a single site** `z` at a regular scale `k`, from (H1) and (P2). -/
lemma far_site {P c₀ : ℝ} (hP : 0 ≤ P) (A : Close K Q p G₀ L η) {k : ℕ} (R : Reg G₀ P c₀ k) {z : V} (hz : z ∈ Ann p k)
    (hzL : 4 * nrm (p z) ≤ L) {N : ℕ} (N0 : 0 < N) (hN : N ≤ nrm (p z)) {u v : V} (hu : 4 * nrm (p u) ≤ 2 ^ k)
    (hv : 4 * nrm (p v) ≤ 2 ^ k) :
    hh K Q univ (one1 z) u ≤ ENNReal.ofReal (1 + (6 * P + 4) * ((nrm (p u - p v) : ℝ) / N + η)) * hh K Q univ (one1 z) v := by
  have hz := mem_Ann.1 hz
  have h0 := A.η0
  have h1 := A.η1
  have a1 := nrm_sub_le (p u) (p z)
  have a2 := le_nrm_sub (p z) (p u)
  have a3 := nrm_sub_le (p v) (p z)
  have a4 := le_nrm_sub (p z) (p v)
  rw [nrm_sub_comm] at a2 a4
  have l1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  set t : ℝ := (nrm (p u - p v) : ℝ) / N with ht
  have t0 : 0 ≤ t := by positivity
  have g := (A.two (x := v) (y := z) (by omega) (by omega)).1
  have c : G₀ (p u - p z) ≤ (1 + 2 * P * t) * G₀ (p v - p z) := by
    have h := (abs_le.1 (R.P2 (p v - p z) (p u - p z) (by omega) (by omega) (by omega) (by omega))).1
    have e : p v - p z - (p u - p z) = p v - p u := by abel
    rw [e, nrm_sub_comm] at h
    have n0 : (0 : ℝ) < N := by exact_mod_cast N0
    have n1 : (N : ℝ) ≤ 2 * nrm (p v - p z) := by exact_mod_cast (by omega : N ≤ 2 * nrm (p v - p z))
    have n2 : (nrm (p u - p v) : ℝ) / nrm (p v - p z) ≤ 2 * t := by
      rw [ht, div_le_iff₀ (by linarith)]
      calc (nrm (p u - p v) : ℝ) = (nrm (p u - p v) : ℝ) / N * N := by field_simp
        _ ≤ (nrm (p u - p v) : ℝ) / N * (2 * nrm (p v - p z)) := mul_le_mul_of_nonneg_left n1 (by positivity)
        _ = _ := by ring
    have n4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n2 hP) g.le
    linarith
  rw [hh_one, hh_one]
  refine (A.ratio (x := u) (y := z) (x' := v) (y' := z) (by omega) (by omega) (by omega) (by omega) (by positivity) c).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have p1 : 0 ≤ P * t := by positivity
  have p2 : 0 ≤ P * η := by positivity
  nlinarith

/-! ## The laws `P^{x,h}` and `P^{x,u}` -/

variable (K Q) in
/-- Averaged sources, first currents only. -/
lemma EJ_fst (wt : ι → V → ℝ≥0) (x : ι → V) (E : Fam V ι κ b → ℝ≥0∞) :
    EJ K Q wt x (fun _ n _ => E n) = Puh K Q wt κ x E := by
  have key : ∀ A : ι ⊕ κ → V × Fin b → ZMod 2, PJ K A 0 (fun n _ => E n) = P1 K A E := fun A => by
    have h := M2_mul K A 0 E fun _ => 1
    simp only [mul_one] at h
    unfold PJ P1
    rw [h, M_one]
    refine ENNReal.mul_div_mul_right _ _ ?_ ?_
    · exact prod_ne_zero_iff.2 fun c _ => Z_pos inc K ∅
    · exact ENNReal.prod_ne_top fun c _ => Z_ne_top inc K ∅ _
  unfold EJ Puh
  simp only [key]

variable (K Q) in
/-- `P^{x,u}` is `P^{x,h}` for the single far sites `u_i`. -/
lemma Pxu_eq (x u : ι → V) (E : Fam V ι κ b → ℝ≥0∞) : Pxu K Q κ x u E = Puh K Q (fun i => one1 (u i)) κ x E := by
  unfold Pxu Puh
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have inj : Set.InjOn (sp u) ((univ : Finset (ι → Fin b)) : Set (ι → Fin b)) := fun j _ j' _ e => by
    funext i; exact (Prod.ext_iff.1 (congrFun e i)).2
  rw [← sum_subset (subset_univ (univ.image (sp u))), sum_image inj]
  · refine sum_congr rfl fun j _ => ?_
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [show hi K Q (fun i => one1 (u i)) i (x i) = GG K Q (x i) (u i) from hh_one _ _]
    simp [sp, one1]
  · intro Y _ hY
    have : ∃ i, (Y i).1 ≠ u i := by
      by_contra h
      push Not at h
      exact hY (mem_image.2 ⟨fun i => (Y i).2, mem_univ _, funext fun i => Prod.ext (h i).symm rfl⟩)
    obtain ⟨i, hi'⟩ := this
    rw [prod_eq_zero (mem_univ i) (by simp [one1, hi']), zero_mul]

lemma Puh_one {wt : ι → V → ℝ≥0} {x : ι → V} (h0 : ∀ i, hh K Q univ (wt i) (x i) ≠ 0) : Puh K Q wt κ x (fun _ => 1) = 1 := by
  rw [← EJ_fst]; exact EJ_one h0

lemma Puh_le {wt : ι → V → ℝ≥0} {x : ι → V} (h0 : ∀ i, hh K Q univ (wt i) (x i) ≠ 0) {E : Fam V ι κ b → ℝ≥0∞} (E1 : ∀ n, E n ≤ 1) :
    Puh K Q wt κ x E ≤ 1 := by
  rw [← Puh_one (κ := κ) h0, ← EJ_fst, ← EJ_fst]
  exact EJ_mono K Q wt x fun _ n _ => E1 n

lemma JOn_one (T : Finset (Sym2 (V × Fin b))) : JOn (C := ι ⊕ κ) T (fun _ => 1) := by
  intro n n' _; rfl

/-- Where the weight `δ(u)` does not vanish, neither do `G(x_i,u_i)` and `h_i(u_i)`. -/
lemma del_ne {wt : ι → V → ℝ≥0} {c : ι → V → ℝ≥0∞} {x u : ι → V} (h : del K Q wt c x u ≠ 0) (i : ι) :
    c i (u i) ≠ 0 ∧ GG K Q (x i) (u i) ≠ 0 ∧ hh K Q univ (wt i) (u i) ≠ 0 := by
  have h := prod_ne_zero_iff.1 h i (mem_univ i)
  have h2 := (ENNReal.div_ne_zero.1 (right_ne_zero_of_mul h)).1
  exact ⟨left_ne_zero_of_mul h, left_ne_zero_of_mul h2, right_ne_zero_of_mul h2⟩

/-! ## Comparison of the weights -/

/-- The weights for two far sources differ by a factor close to 1. -/
lemma weight_le {𝒦 : Finset ℕ} {w w' : V → ℝ≥0} {x : V} {ρ : ℝ≥0∞}
    (a0 : ∀ k ∈ 𝒦, ∑ v ∈ Ann p k, aw K Q w x v ≠ 0 ∧ ∑ v ∈ Ann p k, aw K Q w x v ≠ ∞)
    (a0' : ∀ k ∈ 𝒦, ∑ v ∈ Ann p k, aw K Q w' x v ≠ 0 ∧ ∑ v ∈ Ann p k, aw K Q w' x v ≠ ∞)
    (h : ∀ k ∈ 𝒦, ∀ u ∈ Ann p k, ∀ v ∈ Ann p k, hh K Q univ w u ≤ ρ * hh K Q univ w v)
    (h' : ∀ k ∈ 𝒦, ∀ u ∈ Ann p k, ∀ v ∈ Ann p k, hh K Q univ w' u ≤ ρ * hh K Q univ w' v) (u : V) :
    cw K Q p 𝒦 w x u * aw K Q w x u ≤ ρ ^ 2 * (cw K Q p 𝒦 w' x u * aw K Q w' x u) := by
  classical
  unfold cw
  rw [sum_mul, sum_mul, mul_sum]
  refine sum_le_sum fun k hk => ?_
  split_ifs with hu
  · obtain ⟨a1, a2⟩ := a0 k hk
    obtain ⟨a3, a4⟩ := a0' k hk
    have key : aw K Q w x u * ∑ v ∈ Ann p k, aw K Q w' x v ≤ ρ ^ 2 * (aw K Q w' x u * ∑ v ∈ Ann p k, aw K Q w x v) := by
      rw [mul_sum, mul_sum, mul_sum]
      refine sum_le_sum fun v hv => ?_
      unfold aw
      simp only [div_eq_mul_inv]
      calc _ = GG K Q x u * GG K Q x v * (hh K Q univ w x)⁻¹ * (hh K Q univ w' x)⁻¹ * (hh K Q univ w u * hh K Q univ w' v) := by ring
        _ ≤ GG K Q x u * GG K Q x v * (hh K Q univ w x)⁻¹ * (hh K Q univ w' x)⁻¹
            * ((ρ * hh K Q univ w v) * (ρ * hh K Q univ w' u)) :=
            mul_le_mul_right (mul_le_mul' (h k hk u hu v hv) (h' k hk v hv u hu)) _
        _ = _ := by ring
    set A := ∑ v ∈ Ann p k, aw K Q w x v
    set A' := ∑ v ∈ Ann p k, aw K Q w' x v
    set m := (𝒦.card : ℝ≥0∞)⁻¹
    calc m * A⁻¹ * aw K Q w x u = m * A⁻¹ * A'⁻¹ * (aw K Q w x u * A') * 1 := by
          rw [mul_one]
          calc _ = m * A⁻¹ * aw K Q w x u * (A' * A'⁻¹) := by rw [ENNReal.mul_inv_cancel a3 a4, mul_one]
            _ = _ := by ring
      _ ≤ m * A⁻¹ * A'⁻¹ * (ρ ^ 2 * (aw K Q w' x u * A)) * 1 := mul_le_mul_left (mul_le_mul_right key _) _
      _ = ρ ^ 2 * (m * A'⁻¹ * aw K Q w' x u) * (A * A⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel a1 a2, mul_one]
  · simp

/-! ## The hypotheses, collected -/

variable (K Q J p) in
/-- The hypotheses on the system. -/
structure Sys (G₀ : Z4 → ℝ) (L : ℕ) (η C₁ c₂ P c₀ : ℝ) : Prop where
  hK : Exch K
  hN : Near K Q (fun v w => nn (p v) (p w)) J
  hp : Function.Injective p
  hV : ∀ z : Z4, 2 * nrm z ≤ L → ∃ v, p v = z
  A : Prop4 p K Q J G₀ L η C₁ c₂
  hP : 0 ≤ P
  hc : 0 < c₀

/-- The scales `n`, `N` and the set `𝒦`. -/
structure Sca (G₀ : Z4 → ℝ) (L : ℕ) (P c₀ c₅ : ℝ) (n N : ℕ) (𝒦 : Finset ℕ) : Prop where
  hn : 2 ≤ n
  hnN : n ^ 768 ≤ N
  hL : 8 * N ≤ L
  h𝒦 : ∀ k ∈ 𝒦, N ≤ (2 ^ k) ^ 64 ∧ (2 ^ (k + 1)) ^ 16 ≤ N
  hc₅ : 0 < c₅
  reg : ∀ k ∈ 𝒦, Reg G₀ P c₀ k
  gap : ∀ k ∈ 𝒦, ∀ l ∈ 𝒦, k < l → k + 2 ≤ l ∧ P * 2 ^ k < 2 ^ l
  hcard : c₅ * Real.log N ≤ 𝒦.card

variable (K Q p) in
/-- The far sources, with `lem:far`. -/
structure Src (η C₃ : ℝ) (N : ℕ) (wt : ι → V → ℝ≥0) (x : ι → V) : Prop where
  hw : ∀ i y, wt i y ≠ 0 → N < nrm (p y)
  h0 : ∀ i, hh K Q univ (wt i) (x i) ≠ 0
  far : ∀ i u v, nrm (p u) ^ 16 ≤ 2 ^ 16 * N → nrm (p v) ^ 16 ≤ 2 ^ 16 * N →
    hh K Q univ (wt i) u ≤ ENNReal.ofReal (1 + C₃ * ((nrm (p u - p v) : ℝ) / N + η)) * hh K Q univ (wt i) v

variable {P c₀ c₅ C₃ : ℝ} {n N : ℕ} {𝒦 : Finset ℕ}

lemma Src.mono {C₃' : ℝ} {wt : ι → V → ℝ≥0} {x : ι → V} (S : Src K Q p η C₃ N wt x) (h0 : 0 ≤ η) (h : C₃ ≤ C₃') :
    Src K Q p η C₃' N wt x := ⟨S.hw, S.h0, fun i u v hu hv => (S.far i u v hu hv).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
        have : 0 ≤ (nrm (p u - p v) : ℝ) / N + η := by positivity
        nlinarith)) _)⟩

/-- The constant of `mixing_regular`. -/
noncomputable def cReg (C₁ c₂ C₃ P c₀ c₅ : ℝ) (k₁ k₂ : ℕ) : ℝ := cstMix C₁ c₂ (1 + 5 * C₃) (cVar P c₀ C₃ c₅) k₁ k₂

lemma cReg_nonneg (h1 : 0 ≤ C₁) (h2 : 0 < c₂) (h3 : 0 ≤ C₃) (k₁ k₂ : ℕ) : 0 ≤ cReg C₁ c₂ C₃ P c₀ c₅ k₁ k₂ := by
  have := cstTwo_nonneg h1 h2 (by positivity : 0 ≤ 1 + 5 * C₃) k₁ k₂
  unfold cReg cstMix; positivity

/-- `(log N)^{-1/2} + η^{1/2}`. -/
noncomputable def err0 (N : ℕ) (η : ℝ) : ℝ := 1 / √(Real.log N) + √η

lemma err0_nonneg (N : ℕ) (η : ℝ) : 0 ≤ err0 N η := by unfold err0; positivity

/-- From real numbers back to `[0, ∞]`. -/
lemma two_sided {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) {r : ℝ} (hr : 0 ≤ r) (h : |a.toReal - b.toReal| ≤ r) :
    a ≤ b + ENNReal.ofReal r ∧ b ≤ a + ENNReal.ofReal r := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hr]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hr]
    exact ENNReal.ofReal_le_ofReal (by linarith)

lemma two_abs {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) {r : ℝ} (hr : 0 ≤ r) (h1 : a ≤ b + ENNReal.ofReal r)
    (h2 : b ≤ a + ENNReal.ofReal r) : |a.toReal - b.toReal| ≤ r := by
  have z1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩) h1
  have z2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, ENNReal.ofReal_ne_top⟩) h2
  rw [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr] at z1
  rw [ENNReal.toReal_add ha ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr] at z2
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable (K Q p) in
/-- The weights `δ(u)`. -/
noncomputable abbrev dlt (𝒦 : Finset ℕ) (wt : ι → V → ℝ≥0) (x u : ι → V) : ℝ≥0∞ :=
  del K Q wt (fun i => cw K Q p 𝒦 (wt i) (x i)) x u

/-- `mixing_regular` with the collected hypotheses, as two inequalities. -/
lemma mix (S : Sys K Q J p G₀ L η C₁ c₂ P c₀) (T : Sca G₀ L P c₀ c₅ n N 𝒦) (hC₃ : 0 ≤ C₃) {wt : ι → V → ℝ≥0} {x : ι → V}
    (hx : ∀ i, nrm (p (x i)) ≤ n) (R : Src K Q p η C₃ N wt x) {E F : Fam V ι κ b → ℝ≥0∞}
    (hE : JOn (within (bk b (bx p n))) E) (hF : JOn (within (bk b (bx p N)ᶜ)) F) (E1 : ∀ n, E n ≤ 1) (F1 : ∀ n, F n ≤ 1) :
    ∑ u : ι → V, dlt K Q p 𝒦 wt x u = 1 ∧
    Puh K Q wt κ x (fun n => E n * F n) ≤ ∑ u : ι → V, dlt K Q p 𝒦 wt x u * (Pxu K Q κ x u E * Puh K Q wt κ u F)
      + ENNReal.ofReal (cReg C₁ c₂ C₃ P c₀ c₅ (Fintype.card ι) (Fintype.card (ι ⊕ κ)) * err0 N η) ∧
    ∑ u : ι → V, dlt K Q p 𝒦 wt x u * (Pxu K Q κ x u E * Puh K Q wt κ u F) ≤ Puh K Q wt κ x (fun n => E n * F n)
      + ENNReal.ofReal (cReg C₁ c₂ C₃ P c₀ c₅ (Fintype.card ι) (Fintype.card (ι ⊕ κ)) * err0 N η) := by
  obtain ⟨h1, h2⟩ := mixing_regular S.hK S.hN S.hp S.hV S.A T.hn T.hnN T.hL R.hw hx R.h0 T.h𝒦 S.hP S.hc T.hc₅ T.reg T.gap T.hcard
    hC₃ R.far hE hF E1 F1
  rw [EJ_fst K Q wt x fun n => E n * F n] at h2
  have r0 := mul_nonneg (cReg_nonneg (P := P) (c₀ := c₀) (c₅ := c₅) S.A.C0 S.A.c0 hC₃ (Fintype.card ι) (Fintype.card (ι ⊕ κ)))
    (err0_nonneg N η)
  have f1 : Puh K Q wt κ x (fun n => E n * F n) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Puh_le R.h0 fun n => mul_le_one (E1 n) (F1 n))
  have f2 : ∑ u : ι → V, dlt K Q p 𝒦 wt x u * (Pxu K Q κ x u E * Puh K Q wt κ u F) ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ((sum_le_sum fun u _ => ?_).trans_eq h1)
    by_cases h : dlt K Q p 𝒦 wt x u = 0
    · simp [h]
    · have d := del_ne h
      refine (mul_le_mul_right (mul_le_one ?_ (Puh_le (fun i => (d i).2.2) F1)) _).trans_eq (mul_one _)
      rw [Pxu_eq]; exact Puh_le (fun i => by rw [hh_one]; exact (d i).2.1) E1
  exact ⟨h1, two_sided f1 f2 r0 h2⟩

/-! ## Moving the far source -/

lemma Sys.scal (S : Sys K Q J p G₀ L η C₁ c₂ P c₀) (T : Sca G₀ L P c₀ c₅ n N 𝒦) (hC₃ : 0 ≤ C₃) {wt : ι → V → ℝ≥0} {x : ι → V}
    (hx : ∀ i, nrm (p (x i)) ≤ n) (R : Src K Q p η C₃ N wt x) (i : ι) : Scal K Q p G₀ L P c₀ C₃ η N 𝒦 (wt i) (x i) := by
  have hn := T.hn
  have big : ∀ {t : ℕ}, t ≤ N → t ≤ 2 ^ 16 * N := fun h => h.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have n16 : n ^ 16 ≤ N := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans T.hnN
  have xs : nrm (p (x i)) ^ 16 ≤ 2 ^ 16 * N := big ((Nat.pow_le_pow_left (hx i) 16).trans n16)
  exact
    { close := S.A.close
      inj := S.hp
      sur := S.hV
      hP := S.hP
      hc := S.hc
      hC := hC₃
      hL := T.hL
      hx := fun k hk => by
        have h1 : (n ^ 12) ^ 64 ≤ (2 ^ k) ^ 64 := by rw [← pow_mul]; exact T.hnN.trans (T.h𝒦 k hk).1
        have h2 := (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
        calc 2 * nrm (p (x i)) ≤ n * n := Nat.mul_le_mul hn (hx i)
          _ = n ^ 2 := (sq n).symm
          _ ≤ n ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
          _ ≤ _ := h2
      hk := fun k hk => by
        calc 2 * 2 ^ k = 2 ^ (k + 1) := by ring
          _ ≤ (2 ^ (k + 1)) ^ 16 := Nat.le_self_pow (by norm_num) _
          _ ≤ N := (T.h𝒦 k hk).2
      reg := T.reg
      gap := T.gap
      h0 := R.h0 i
      far := fun k hk u hu => by
        have u16 : nrm (p u) ^ 16 ≤ 2 ^ 16 * N := big ((Nat.pow_le_pow_left (by rw [pow_succ]; omega) 16).trans (T.h𝒦 k hk).2)
        refine ⟨R.far i u (x i) u16 xs, ?_⟩
        rw [nrm_sub_comm]; exact R.far i (x i) u xs u16 }

/-- The constant from the comparison of the weights. -/
noncomputable def cWt (C₃ : ℝ) (k₁ : ℕ) : ℝ := 2 * (((2 * k₁ : ℕ) : ℝ) * (256 * C₃) * (1 + 3 * (256 * C₃)) ^ (2 * k₁))

lemma cWt_nonneg (h : 0 ≤ C₃) (k₁ : ℕ) : 0 ≤ cWt C₃ k₁ := by unfold cWt; positivity

lemma log_pos_of (T : Sca G₀ L P c₀ c₅ n N 𝒦) : 1 < N ∧ 0 < Real.log N ∧ 1 / Real.log N ≤ 2 := by
  have h1 : 1 < N := lt_of_lt_of_le T.hn ((Nat.le_self_pow (by norm_num) n).trans T.hnN)
  have l0 : 0 < Real.log N := Real.log_pos (by exact_mod_cast h1)
  refine ⟨h1, l0, ?_⟩
  rw [div_le_iff₀ l0]
  have : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast h1)
  have l2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at l2
  linarith

/-- `h` is almost constant on an annulus. -/
lemma flat_ann (T : Sca G₀ L P c₀ c₅ n N 𝒦) (hC₃ : 0 ≤ C₃) (η0 : 0 ≤ η) {w : ι → V → ℝ≥0} {x : ι → V}
    (R : Src K Q p η C₃ N w x) (i : ι) {k : ℕ} (hk : k ∈ 𝒦) {u v : V} (hu : u ∈ Ann p k) (hv : v ∈ Ann p k) :
    hh K Q univ (w i) u ≤ ENNReal.ofReal (1 + 256 * C₃ * (1 / Real.log N + η)) * hh K Q univ (w i) v := by
  obtain ⟨N1, l0, l1⟩ := log_pos_of T
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hu := mem_Ann.1 hu
  have hv := mem_Ann.1 hv
  have b : ∀ z : V, nrm (p z) < 2 * 2 ^ k → nrm (p z) ^ 16 ≤ 2 ^ 16 * N := fun z hz =>
    ((Nat.pow_le_pow_left (by rw [pow_succ]; omega) 16).trans (T.h𝒦 k hk).2).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  refine (R.far i u v (b u hu.2) (b v hv.2)).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have pk : (0 : ℝ) < 2 ^ k := by positivity
  have d1 : (nrm (p u - p v) : ℝ) ≤ 4 * 2 ^ k := by
    have := nrm_sub_le (p u) (p v)
    exact_mod_cast (by omega : nrm (p u - p v) ≤ 4 * 2 ^ k)
  have d2 : (2 : ℝ) ^ k * 2 ^ k ≤ N := by
    have : 2 ^ k * 2 ^ k ≤ N := by
      calc 2 ^ k * 2 ^ k = (2 ^ k) ^ 2 := (sq _).symm
        _ ≤ (2 ^ (k + 1)) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)) 2
        _ ≤ (2 ^ (k + 1)) ^ 16 := Nat.pow_le_pow_right Nat.one_le_two_pow (by norm_num)
        _ ≤ N := (T.h𝒦 k hk).2
    exact_mod_cast this
  have d3 : Real.log N ≤ 64 * 2 ^ k := by
    have : (N : ℝ) ≤ ((2 : ℝ) ^ k) ^ 64 := by exact_mod_cast (T.h𝒦 k hk).1
    calc Real.log N ≤ Real.log (((2 : ℝ) ^ k) ^ 64) := Real.log_le_log N0 this
      _ = 64 * Real.log ((2 : ℝ) ^ k) := by rw [Real.log_pow]; norm_num
      _ ≤ 64 * 2 ^ k := by
          have := Real.log_le_sub_one_of_pos pk
          linarith
  have d4 : (nrm (p u - p v) : ℝ) / N ≤ 256 * (1 / Real.log N) := by
    rw [mul_one_div, div_le_div_iff₀ N0 l0]
    calc (nrm (p u - p v) : ℝ) * Real.log N ≤ (4 * 2 ^ k) * (64 * 2 ^ k) := mul_le_mul d1 d3 l0.le (by positivity)
      _ = 256 * (2 ^ k * 2 ^ k) := by ring
      _ ≤ 256 * N := by linarith
  have d5 : (nrm (p u - p v) : ℝ) / N + η ≤ 256 * (1 / Real.log N + η) := by linarith
  calc 1 + C₃ * ((nrm (p u - p v) : ℝ) / N + η) ≤ 1 + C₃ * (256 * (1 / Real.log N + η)) := by
        have := mul_le_mul_of_nonneg_left d5 hC₃; linarith
    _ = _ := by ring

/-- The sums with the weights for two far sources. -/
lemma sum_weights (S : Sys K Q J p G₀ L η C₁ c₂ P c₀) (T : Sca G₀ L P c₀ c₅ n N 𝒦) (hC₃ : 0 ≤ C₃) {wt wt' : ι → V → ℝ≥0}
    {x : ι → V} (hx : ∀ i, nrm (p (x i)) ≤ n) (R : Src K Q p η C₃ N wt x) (R' : Src K Q p η C₃ N wt' x)
    {f : (ι → V) → ℝ≥0∞} (hf : ∑ u : ι → V, dlt K Q p 𝒦 wt' x u * f u ≤ 1) :
    ∑ u : ι → V, dlt K Q p 𝒦 wt x u * f u ≤ ∑ u : ι → V, dlt K Q p 𝒦 wt' x u * f u
      + ENNReal.ofReal (cWt C₃ (Fintype.card ι) * err0 N η) := by
  obtain ⟨N1, l0, l1⟩ := log_pos_of T
  have η0 := S.A.η0
  have η1 := S.A.η1
  set t : ℝ := 1 / Real.log N + η with ht
  have t0 : 0 ≤ t := by positivity
  have t3 : t ≤ 3 := by linarith
  set ρ : ℝ := 1 + 256 * C₃ * t with hρ
  have ρ0 : 0 ≤ ρ := by positivity
  have wl : ∀ u : ι → V, dlt K Q p 𝒦 wt x u ≤ ENNReal.ofReal (ρ ^ (2 * Fintype.card ι)) * dlt K Q p 𝒦 wt' x u := fun u => by
    have : ∀ i, cw K Q p 𝒦 (wt i) (x i) (u i) * aw K Q (wt i) (x i) (u i)
        ≤ ENNReal.ofReal ρ ^ 2 * (cw K Q p 𝒦 (wt' i) (x i) (u i) * aw K Q (wt' i) (x i) (u i)) := fun i =>
      weight_le (fun k hk => (S.scal T hC₃ hx R i).A_ne hk) (fun k hk => (S.scal T hC₃ hx R' i).A_ne hk)
        (fun k hk u hu v hv => flat_ann T hC₃ η0 R i hk hu hv) (fun k hk u hu v hv => flat_ann T hC₃ η0 R' i hk hu hv) (u i)
    refine (prod_le_prod fun i _ => this i).trans_eq ?_
    rw [prod_mul_distrib, prod_const, card_univ, ← pow_mul, ENNReal.ofReal_pow ρ0]
    rfl
  have p1 : ρ ^ (2 * Fintype.card ι) ≤ 1 + cWt C₃ (Fintype.card ι) * err0 N η := by
    refine (pow_lin (by positivity) t0 t3 _).trans ?_
    have e1 : t ≤ 2 * err0 N η := by
      have a1 : 1 / Real.log N ≤ 2 * (1 / √(Real.log N)) := by
        have s0 : 0 < √(Real.log N) := Real.sqrt_pos.2 l0
        have s1 := Real.mul_self_sqrt l0.le
        have s2 : 1 / 2 ≤ √(Real.log N) := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [div_le_iff₀ l0] at l1; linarith
        rw [mul_one_div, div_le_div_iff₀ l0 s0]
        nlinarith
      have a2 : η ≤ √η := by
        refine Real.le_sqrt_of_sq_le ?_; nlinarith
      unfold err0
      have := Real.sqrt_nonneg η
      linarith
    have := mul_le_mul_of_nonneg_left e1 (by positivity :
      0 ≤ ((2 * Fintype.card ι : ℕ) : ℝ) * (256 * C₃) * (1 + 3 * (256 * C₃)) ^ (2 * Fintype.card ι))
    unfold cWt
    linarith
  have c0 := mul_nonneg (cWt_nonneg hC₃ (Fintype.card ι)) (err0_nonneg N η)
  calc _ ≤ ∑ u : ι → V, ENNReal.ofReal (ρ ^ (2 * Fintype.card ι)) * (dlt K Q p 𝒦 wt' x u * f u) :=
        sum_le_sum fun u _ => (mul_le_mul_left (wl u) _).trans_eq (mul_assoc _ _ _)
    _ = ENNReal.ofReal (ρ ^ (2 * Fintype.card ι)) * ∑ u : ι → V, dlt K Q p 𝒦 wt' x u * f u := (mul_sum _ _ _).symm
    _ ≤ (1 + ENNReal.ofReal (cWt C₃ (Fintype.card ι) * err0 N η)) * ∑ u : ι → V, dlt K Q p 𝒦 wt' x u * f u := by
        refine mul_le_mul_left ((ENNReal.ofReal_le_ofReal p1).trans_eq ?_) _
        rw [ENNReal.ofReal_add zero_le_one c0, ENNReal.ofReal_one]
    _ ≤ _ := by
        rw [add_mul, one_mul]
        exact add_le_add le_rfl ((mul_le_mul_right hf _).trans_eq (mul_one _))

/-- The constant of `lem:move`. -/
noncomputable def cMove (C₁ c₂ C₃ P c₀ c₅ : ℝ) (k₁ k₂ : ℕ) : ℝ := 2 * cReg C₁ c₂ C₃ P c₀ c₅ k₁ k₂ + cWt C₃ k₁

/-- **Moving the far source (`lem:move`)**: exchange `wt` and `wt'` for the other direction. -/
theorem move (S : Sys K Q J p G₀ L η C₁ c₂ P c₀) (T : Sca G₀ L P c₀ c₅ n N 𝒦) (hC₃ : 0 ≤ C₃) {wt wt' : ι → V → ℝ≥0}
    {x : ι → V} (hx : ∀ i, nrm (p (x i)) ≤ n) (R : Src K Q p η C₃ N wt x) (R' : Src K Q p η C₃ N wt' x)
    {E : Fam V ι κ b → ℝ≥0∞} (hE : JOn (within (bk b (bx p n))) E) (E1 : ∀ n, E n ≤ 1) :
    Puh K Q wt κ x E ≤ Puh K Q wt' κ x E
      + ENNReal.ofReal (cMove C₁ c₂ C₃ P c₀ c₅ (Fintype.card ι) (Fintype.card (ι ⊕ κ)) * err0 N η) := by
  have r0 := mul_nonneg (cReg_nonneg (P := P) (c₀ := c₀) (c₅ := c₅) S.A.C0 S.A.c0 hC₃ (Fintype.card ι) (Fintype.card (ι ⊕ κ)))
    (err0_nonneg N η)
  have c0 := mul_nonneg (cWt_nonneg hC₃ (Fintype.card ι)) (err0_nonneg N η)
  have red : ∀ (w : ι → V → ℝ≥0) (u : ι → V), dlt K Q p 𝒦 w x u * (Pxu K Q κ x u E * Puh K Q w κ u fun _ => 1)
      = dlt K Q p 𝒦 w x u * Pxu K Q κ x u E := fun w u => by
    by_cases h : dlt K Q p 𝒦 w x u = 0
    · rw [h, zero_mul, zero_mul]
    · rw [Puh_one fun i => (del_ne h i).2.2, mul_one]
  obtain ⟨_, a1, _⟩ := mix S T hC₃ hx R hE (JOn_one _) E1 fun _ => le_rfl
  obtain ⟨s', _, a2⟩ := mix S T hC₃ hx R' hE (JOn_one _) E1 fun _ => le_rfl
  rw [sum_congr rfl fun u _ => red wt u] at a1
  rw [sum_congr rfl fun u _ => red wt' u] at a2
  simp only [mul_one] at a1 a2
  have hf : ∑ u : ι → V, dlt K Q p 𝒦 wt' x u * Pxu K Q κ x u E ≤ 1 := by
    refine (sum_le_sum fun u _ => ?_).trans_eq s'
    by_cases h : dlt K Q p 𝒦 wt' x u = 0
    · rw [h, zero_mul]
    · refine (mul_le_mul_right ?_ _).trans_eq (mul_one _)
      rw [Pxu_eq]; exact Puh_le (fun i => by rw [hh_one]; exact (del_ne h i).2.1) E1
  refine (a1.trans (add_le_add ((sum_weights S T hC₃ hx R R' hf).trans (add_le_add a2 le_rfl)) le_rfl)).trans_eq ?_
  rw [add_assoc, add_assoc, ← ENNReal.ofReal_add c0 r0, ← ENNReal.ofReal_add r0 (add_nonneg c0 r0)]
  congr 2
  unfold cMove; ring

/-! ## The mixing theorem -/

/-- The constant of the mixing theorem. -/
noncomputable def cThm (C₁ c₂ P c₀ c₅ : ℝ) (k₁ k₂ : ℕ) : ℝ :=
  2 * cReg C₁ c₂ 1 P c₀ (cSc P c₅) k₁ k₂ + 16 * cMove C₁ c₂ (6 * P + 5) P c₀ (cSc P c₅) k₁ k₂

/-- (H2) makes `h` positive. -/
lemma pos_of_H2 {w : V → ℝ≥0} (hη : η ≤ 1 / 2) {x : V} (hx : 2 * nrm (p x) ≤ L)
    (H2 : ∀ u v, 2 * nrm (p u) ≤ L → 2 * nrm (p v) ≤ L → |(hh K Q univ w u).toReal / (hh K Q univ w v).toReal - 1| ≤ η) :
    hh K Q univ w x ≠ 0 := fun h => by
  have := H2 x x hx hx
  rw [h] at this
  norm_num at this
  linarith

/-- The intermediate sites `u_i` as far sources, seen from the smaller scale `q`. -/
lemma src_site (A : Close K Q p G₀ L η) (hP : 0 ≤ P) {q : ℕ} (hn : 2 ≤ n) (q1 : n ^ 768 ≤ q) (q2 : q ^ 128 ≤ N) (hL : 8 * N ≤ L)
    (k1 : ∀ k ∈ 𝒦, N ≤ (2 ^ k) ^ 64 ∧ (2 ^ (k + 1)) ^ 16 ≤ N) (k2 : ∀ k ∈ 𝒦, Reg G₀ P c₀ k) {x u : ι → V}
    (hu : ∀ i, ∃ k ∈ 𝒦, u i ∈ Ann p k) (hG : ∀ i, GG K Q (x i) (u i) ≠ 0) :
    Src K Q p η (6 * P + 4) q (fun i => one1 (u i)) x := by
  have q8 : 2 ^ 8 ≤ q := (Nat.pow_le_pow_left hn 8).trans ((Nat.pow_le_pow_right (by omega) (by norm_num)).trans q1)
  have qq : q < q ^ 2 := by nlinarith
  have low : ∀ k ∈ 𝒦, q ^ 2 ≤ 2 ^ k := fun k hk => by
    have h1 : (q ^ 2) ^ 64 ≤ (2 ^ k) ^ 64 := by rw [← pow_mul]; exact q2.trans (k1 k hk).1
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
  have big : ∀ i, q ^ 2 ≤ nrm (p (u i)) := fun i => by
    obtain ⟨k, hk, hk'⟩ := hu i
    exact (low k hk).trans (mem_Ann.1 hk').1
  have small : ∀ z : V, nrm (p z) ^ 16 ≤ 2 ^ 16 * q → 4 * nrm (p z) ≤ q ^ 2 := fun z hz => by
    have h3 : nrm (p z) ^ 2 ≤ q := by
      by_contra g
      have g1 : q ^ 8 < (nrm (p z) ^ 2) ^ 8 := Nat.pow_lt_pow_left (not_le.1 g) (by norm_num)
      have g2 : 2 ^ 16 * q ≤ q ^ 8 := by
        calc 2 ^ 16 * q = (2 ^ 8) ^ 2 * q := by norm_num
          _ ≤ q ^ 2 * q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left q8 2)
          _ = q ^ 3 := by ring
          _ ≤ q ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      rw [← pow_mul] at g1
      exact absurd (g1.trans_le (hz.trans g2)) (lt_irrefl _)
    have h4 : nrm (p z) ≤ q := (Nat.le_self_pow (by norm_num) _).trans h3
    calc 4 * nrm (p z) ≤ q * q := Nat.mul_le_mul (by omega) h4
      _ = q ^ 2 := (sq q).symm
  refine ⟨fun i y h => ?_, fun i => by rw [hh_one]; exact hG i, fun i v v' hv hv' => ?_⟩
  · have : y = u i := by
      by_contra g; exact h (ite_eq_right g)
    rw [this]; exact qq.trans_le (big i)
  · obtain ⟨k, hk, hk'⟩ := hu i
    have hkN : nrm (p (u i)) ≤ N := by
      have h1 := (mem_Ann.1 hk').2
      have h2 := (Nat.le_self_pow (by norm_num) (2 ^ (k + 1))).trans (k1 k hk).2
      rw [pow_succ] at h2; omega
    exact far_site hP A (k2 k hk) hk' (by omega) (by omega) (qq.le.trans (big i)) ((small v hv).trans (low k hk))
      ((small v' hv').trans (low k hk))

/-- The four inequalities put together. -/
lemma chain4 {X S1 S2 PE PF : ℝ≥0∞} {e d : ℝ} (e0 : 0 ≤ e) (d0 : 0 ≤ d) (PE1 : PE ≤ 1)
    (a1 : X ≤ S1 + ENNReal.ofReal e) (a2 : S1 ≤ X + ENNReal.ofReal e) (b1 : PF ≤ S2 + ENNReal.ofReal e)
    (b2 : S2 ≤ PF + ENNReal.ofReal e) (c1 : S1 ≤ PE * S2 + ENNReal.ofReal d) (c2 : PE * S2 ≤ S1 + ENNReal.ofReal d) :
    X ≤ PE * PF + ENNReal.ofReal (2 * e + d) ∧ PE * PF ≤ X + ENNReal.ofReal (2 * e + d) := by
  have tot : ENNReal.ofReal (2 * e + d) = ENNReal.ofReal e + ENNReal.ofReal d + ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_add e0 d0, ← ENNReal.ofReal_add (add_nonneg e0 d0) e0]; congr 1; ring
  have m : PE * ENNReal.ofReal e ≤ ENNReal.ofReal e := (mul_le_mul_left PE1 _).trans_eq (one_mul _)
  rw [tot]
  constructor
  · calc X ≤ PE * S2 + ENNReal.ofReal d + ENNReal.ofReal e := a1.trans (add_le_add c1 le_rfl)
      _ ≤ PE * (PF + ENNReal.ofReal e) + ENNReal.ofReal d + ENNReal.ofReal e :=
          add_le_add (add_le_add (mul_le_mul_right b2 _) le_rfl) le_rfl
      _ ≤ PE * PF + ENNReal.ofReal e + ENNReal.ofReal d + ENNReal.ofReal e := by
          rw [mul_add]; exact add_le_add (add_le_add (add_le_add le_rfl m) le_rfl) le_rfl
      _ = _ := by ring
  · calc PE * PF ≤ PE * (S2 + ENNReal.ofReal e) := mul_le_mul_right b1 _
      _ ≤ PE * S2 + ENNReal.ofReal e := by rw [mul_add]; exact add_le_add le_rfl m
      _ ≤ S1 + ENNReal.ofReal d + ENNReal.ofReal e := add_le_add c2 le_rfl
      _ ≤ X + ENNReal.ofReal e + ENNReal.ofReal d + ENNReal.ofReal e := add_le_add (add_le_add a2 le_rfl) le_rfl
      _ = _ := by ring

/-- A weighted average of products, if one factor is almost constant. -/
lemma avg_const {α : Type*} [Fintype α] {δ f g : α → ℝ≥0∞} {c r : ℝ≥0∞} (sd : ∑ u, δ u = 1)
    (h : ∀ u, δ u ≠ 0 → f u ≤ c + r ∧ c ≤ f u + r ∧ g u ≤ 1) :
    ∑ u, δ u * (f u * g u) ≤ c * ∑ u, δ u * g u + r ∧ c * ∑ u, δ u * g u ≤ ∑ u, δ u * (f u * g u) + r := by
  have sr : ∑ u, δ u * r = r := by rw [← sum_mul, sd, one_mul]
  have tail : ∀ u, δ u ≠ 0 → δ u * (r * g u) ≤ δ u * r := fun u hu =>
    mul_le_mul_right ((mul_le_mul_right (h u hu).2.2 _).trans_eq (mul_one _)) _
  constructor
  · calc _ ≤ ∑ u, (c * (δ u * g u) + δ u * r) := sum_le_sum fun u _ => by
          by_cases hu : δ u = 0
          · rw [hu]; simp
          · calc δ u * (f u * g u) ≤ δ u * ((c + r) * g u) := mul_le_mul_right (mul_le_mul_left (h u hu).1 _) _
              _ = c * (δ u * g u) + δ u * (r * g u) := by ring
              _ ≤ _ := add_le_add le_rfl (tail u hu)
      _ = _ := by rw [sum_add_distrib, sr, mul_sum]
  · calc _ = ∑ u, c * (δ u * g u) := mul_sum _ _ _
      _ ≤ ∑ u, (δ u * (f u * g u) + δ u * r) := sum_le_sum fun u _ => by
          by_cases hu : δ u = 0
          · rw [hu]; simp
          · calc c * (δ u * g u) = δ u * (c * g u) := by ring
              _ ≤ δ u * ((f u + r) * g u) := mul_le_mul_right (mul_le_mul_left (h u hu).2.1 _) _
              _ = δ u * (f u * g u) + δ u * (r * g u) := by ring
              _ ≤ _ := add_le_add le_rfl (tail u hu)
      _ = _ := by rw [sum_add_distrib, sr]

lemma err0_scale {q : ℕ} (hq : 2 ≤ q) (hN : 0 < N) (q3 : N < (q + 1) ^ 128) (l0 : 0 < Real.log N) :
    err0 q η ≤ 16 * err0 N η := by
  have l0' : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have lq : Real.log N ≤ 256 * Real.log q := by
    have h := log_root hq hN q3
    norm_num at h
    exact h
  have h1 : √(Real.log N) ≤ 16 * √(Real.log q) := by
    calc √(Real.log N) ≤ √(256 * Real.log q) := Real.sqrt_le_sqrt lq
      _ = 16 * √(Real.log q) := by
          rw [Real.sqrt_mul (by norm_num), show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : 1 / √(Real.log q) ≤ 16 * (1 / √(Real.log N)) := by
    rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.2 l0') (Real.sqrt_pos.2 l0)]; linarith
  unfold err0
  have := Real.sqrt_nonneg η
  linarith

/-- **The mixing theorem (`thm:mix`), conditionally.**  `Puh K Q wt κ x` is the law `P^{x,D}`: the currents `n_i`, `i ∈ ι`, have a
source in the block of `x_i ∈ Λ_n` and a far source averaged with the weight `wt i`; those of `κ` are sourceless.  `E` depends on
edges within `Λ_n` and `F` on edges with both ends outside `Λ_N`, and `n^{768·128} ≤ N ≤ L/8`.

Hypotheses: exchangeable blocks (`hK`); couplings at most `2JQ²` between neighbours and zero otherwise (`hN`); `V` is a finite subset
of `ℤ⁴` (`hp`) that contains `Λ_{L/2}` (`hV`); (H1), (C1), (C2) (`A`); (C5) (`C5`); far sources outside `Λ_N` (`hw`); (H2). -/
theorem mixing_theorem (hK : Exch K) (hN : Near K Q (fun v w => nn (p v) (p w)) J)
    (hp : Function.Injective p) (hV : ∀ z : Z4, 2 * nrm z ≤ L → ∃ v, p v = z)
    (A : Prop4 p K Q J G₀ L η C₁ c₂)
    {P c₀ c₅ : ℝ} (hP : 0 ≤ P) (hc₀ : 0 < c₀) (hc₅ : 0 < c₅) (C5 : Many G₀ P c₀ c₅)
    {n N : ℕ} (hn : 2 ≤ n) (hnN : (n ^ 768) ^ 128 ≤ N) (hL : 8 * N ≤ L)
    {wt : ι → V → ℝ≥0} (hw : ∀ i y, wt i y ≠ 0 → N < nrm (p y))
    (H2 : ∀ i u v, 2 * nrm (p u) ≤ L → 2 * nrm (p v) ≤ L →
      |(hh K Q univ (wt i) u).toReal / (hh K Q univ (wt i) v).toReal - 1| ≤ η)
    {x : ι → V} (hx : ∀ i, nrm (p (x i)) ≤ n)
    {E F : Fam V ι κ b → ℝ≥0∞} (hE : JOn (within (bk b (bx p n))) E) (hF : JOn (within (bk b (bx p N)ᶜ)) F)
    (E1 : ∀ n, E n ≤ 1) (F1 : ∀ n, F n ≤ 1) :
    |(Puh K Q wt κ x (fun n => E n * F n)).toReal - (Puh K Q wt κ x E).toReal * (Puh K Q wt κ x F).toReal|
      ≤ cThm C₁ c₂ P c₀ c₅ (Fintype.card ι) (Fintype.card (ι ⊕ κ)) * (1 / √(Real.log N) + √η) := by
  have S : Sys K Q J p G₀ L η C₁ c₂ P c₀ := ⟨hK, hN, hp, hV, A, hP, hc₀⟩
  have η0 := A.η0
  have η1 := A.η1
  -- the smaller scale `q = ⌊N^{1/128}⌋`
  obtain ⟨q, q1, q2, q3⟩ := exists_root (e := 128) (N := N) (by norm_num) hnN
  have qn : n ≤ q := (Nat.le_self_pow (by norm_num) n).trans q1
  have qN : q ≤ N := (Nat.le_self_pow (by norm_num) q).trans q2
  have hnN' : n ^ 768 ≤ N := q1.trans qN
  obtain ⟨𝒦, k1, k2, k3, k4⟩ := scales_exist hc₅ C5 hn hnN'
  obtain ⟨𝒦', k1', k2', k3', k4'⟩ := scales_exist hc₅ C5 hn q1
  have T : Sca G₀ L P c₀ (cSc P c₅) n N 𝒦 := ⟨hn, hnN', hL, k1, cSc_pos hc₅, k2, k3, k4⟩
  have T' : Sca G₀ L P c₀ (cSc P c₅) n q 𝒦' := ⟨hn, q1, by omega, k1', cSc_pos hc₅, k2', k3', k4'⟩
  have xL : ∀ i, 2 * nrm (p (x i)) ≤ L := fun i => by have := hx i; omega
  have h0 : ∀ i, hh K Q univ (wt i) (x i) ≠ 0 := fun i => pos_of_H2 η1 (xL i) (H2 i)
  have R : Src K Q p η 1 N wt x := ⟨hw, h0, fun i u v => far_of_H2' hL η0 η1 (H2 i) u v⟩
  have R1 : Src K Q p η 1 q wt x :=
    ⟨fun i y h => qN.trans_lt (hw i y h), h0, fun i u v => far_of_H2' (by omega) η0 η1 (H2 i) u v⟩
  have R' : Src K Q p η (6 * P + 5) q wt x := R1.mono η0 (by linarith)
  have hC : 0 ≤ 6 * P + 5 := by positivity
  obtain ⟨sd, a1, a2⟩ := mix S T zero_le_one hx R hE hF E1 F1
  obtain ⟨_, b1, b2⟩ := mix S T zero_le_one hx R (JOn_one _) hF (fun _ => le_rfl) F1
  have px1 : ∀ u : ι → V, dlt K Q p 𝒦 wt x u * (Pxu K Q κ x u (fun _ => 1) * Puh K Q wt κ u F)
      = dlt K Q p 𝒦 wt x u * Puh K Q wt κ u F := fun u => by
    by_cases hu : dlt K Q p 𝒦 wt x u = 0
    · rw [hu, zero_mul, zero_mul]
    · rw [Pxu_eq, Puh_one fun i => by rw [hh_one]; exact (del_ne hu i).2.1, one_mul]
  rw [sum_congr rfl fun u _ => px1 u] at b1 b2
  simp only [one_mul] at b1 b2
  have e0 := mul_nonneg (cReg_nonneg (P := P) (c₀ := c₀) (c₅ := cSc P c₅) A.C0 A.c0 zero_le_one (Fintype.card ι)
    (Fintype.card (ι ⊕ κ))) (err0_nonneg N η)
  have m0 : 0 ≤ cMove C₁ c₂ (6 * P + 5) P c₀ (cSc P c₅) (Fintype.card ι) (Fintype.card (ι ⊕ κ)) := by
    have h1 := cReg_nonneg (P := P) (c₀ := c₀) (c₅ := cSc P c₅) A.C0 A.c0 hC (Fintype.card ι) (Fintype.card (ι ⊕ κ))
    have h2 := cWt_nonneg hC (Fintype.card ι)
    unfold cMove; linarith
  have d0 := mul_nonneg m0 (err0_nonneg q η)
  -- the far source moved from `u` to `D`
  have mv := avg_const (δ := fun u : ι → V => dlt K Q p 𝒦 wt x u) (f := fun u => Pxu K Q κ x u E)
    (g := fun u => Puh K Q wt κ u F) (c := Puh K Q wt κ x E) (r := ENNReal.ofReal
      (cMove C₁ c₂ (6 * P + 5) P c₀ (cSc P c₅) (Fintype.card ι) (Fintype.card (ι ⊕ κ)) * err0 q η)) sd fun u hu => by
    have hd := del_ne hu
    have R'' : Src K Q p η (6 * P + 5) q (fun i => one1 (u i)) x :=
      (src_site A.close hP hn q1 q2 hL k1 k2 (fun i => by
        obtain ⟨k, hk, hk'⟩ := exists_ne_zero_of_sum_ne_zero (hd i).1
        exact ⟨k, hk, by by_contra g; exact hk' (ite_eq_right g)⟩) fun i => (hd i).2.1).mono η0 (by linarith)
    refine ⟨?_, ?_, Puh_le (fun i => (hd i).2.2) F1⟩
    · rw [Pxu_eq]; exact move S T' hC hx R'' R' hE E1
    · rw [Pxu_eq]; exact move S T' hC hx R' R'' hE E1
  obtain ⟨up, lo⟩ := chain4 e0 d0 (Puh_le h0 E1) a1 a2 b1 b2 mv.1 mv.2
  have fin : ∀ {G : Fam V ι κ b → ℝ≥0∞}, (∀ n, G n ≤ 1) → Puh K Q wt κ x G ≠ ∞ := fun h =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (Puh_le h0 h)
  rw [← ENNReal.toReal_mul]
  refine (two_abs (fin fun n => mul_le_one (E1 n) (F1 n)) (ENNReal.mul_ne_top (fin E1) (fin F1)) (by linarith) up lo).trans ?_
  have fd := mul_le_mul_of_nonneg_left (err0_scale (η := η) (hn.trans qn) (by omega) q3 (log_pos_of T).2.1) m0
  change _ ≤ cThm C₁ c₂ P c₀ c₅ _ _ * err0 N η
  unfold cThm
  linarith

end

end DSTriviality.Current
