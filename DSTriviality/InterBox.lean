import DSTriviality.Inter

/-!
# Intersections: the estimates of `lem:inter` in boxes of `ℤ⁴`

(H1), (H2), (C1) and (C2) are inserted in the bounds of `Inter.lean`.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} {K : Sym2 (V × Fin b) → ℝ≥0} {Q J : ℝ≥0} {p : V → Z4} {G₀ : Z4 → ℝ}
  {L : ℕ} {η C₁ c₂ : ℝ}

/-! ## The backbone returns -/

open Classical in
/-- The backbone from the centre leaves `Λ_{r₂}` and later enters `Λ_{r₁}`: at most `C r₁³ / r₂`. -/
lemma reB_box (A : Prop4 p K Q J G₀ L η C₁ c₂) (hp : Function.Injective p) {r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (h2 : 2 * r₁ + 2 ≤ r₂)
    (hL : 2 * r₂ + 2 ≤ L) {x : V} (hx : nrm (p x) ≤ r₁) {h : V → ℝ≥0∞} (hh : ∀ v, nrm (p v) ≤ r₁ → h v ≤ 2 * h x) :
    reB K Q (fun v w => nn (p v) (p w)) J (bx p r₂) (bx p r₁) h x ≤ ENNReal.ofReal (23887872 * C₁ ^ 2 * ((r₁ : ℝ) ^ 3 / r₂)) := by
  have r20 : (0 : ℝ) < r₂ := by exact_mod_cast (by omega : 0 < r₂)
  have C0 := A.C0
  set β : ℝ := 8 * C₁ / (r₂ : ℝ) ^ 2 with hβ
  have β0 : 0 ≤ β := by positivity
  have far : ∀ a s : V, nrm (p a) ≤ r₁ + 1 → r₂ ≤ nrm (p s) → nrm (p s) ≤ r₂ + 1 → (J : ℝ≥0∞) * GG K Q a s ≤ ENNReal.ofReal β :=
    fun a s ha hs hs' => by
      have d1 : r₂ ≤ 2 * nrm (p a - p s) := by
        have := le_nrm_sub (p s) (p a)
        rw [nrm_sub_comm] at this; omega
      refine (A.up (d := nrm (p a - p s)) (by omega) (by omega) (by omega) le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      have d2 : (r₂ : ℝ) ≤ 2 * nrm (p a - p s) := by exact_mod_cast d1
      have d3 : (0 : ℝ) < nrm (p a - p s) := by linarith
      rw [hβ, div_le_div_iff₀ (by positivity) (by positivity)]
      have d4 : (r₂ : ℝ) ^ 2 ≤ (2 * nrm (p a - p s)) ^ 2 := pow_le_pow_left₀ r20.le d2 2
      nlinarith [mul_le_mul_of_nonneg_left d4 C0]
  have sym : ∀ v w : V, nn (p v) (p w) → nn (p w) (p v) := fun v w ⟨i, e, h⟩ => ⟨i, !e, by
    rw [h]; cases e <;> simp⟩
  have e1 : reB K Q (fun v w => nn (p v) (p w)) J (bx p r₂) (bx p r₁) h x
      = ∑ v ∈ bx p r₂, ∑ v' ∈ (bx p r₂)ᶜ, (if nn (p v) (p v') then ∑ u' ∈ bx p r₁, ∑ u ∈ (bx p r₁)ᶜ,
        (if nn (p u') (p u) then 4 * (J : ℝ≥0∞) ^ 2 * GG K Q x v * GG K Q v' u * h u' / h x else 0) else 0) := by
    unfold reB
    refine sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
    by_cases k : nn (p v) (p v')
    · rw [ite_eq_left k, sum_comm]
      refine sum_congr rfl fun u' _ => sum_congr rfl fun u _ => ?_
      by_cases k' : nn (p u') (p u)
      · rw [ite_eq_left k', ite_eq_left ⟨k, sym _ _ k'⟩]
      · rw [ite_eq_right k', ite_eq_right fun q => k' (sym _ _ q.2), ENNReal.zero_div]
    · rw [ite_eq_right k]
      exact sum_eq_zero fun u _ => sum_eq_zero fun u' _ => by rw [ite_eq_right fun q => k q.1, ENNReal.zero_div]
  have inner : ∀ v v' : V, nrm (p v) ≤ r₂ → r₂ < nrm (p v') → nn (p v) (p v') →
      ∑ u' ∈ bx p r₁, ∑ u ∈ (bx p r₁)ᶜ, (if nn (p u') (p u) then 4 * (J : ℝ≥0∞) ^ 2 * GG K Q x v * GG K Q v' u * h u' / h x else 0)
        ≤ 216 * (r₁ : ℝ≥0∞) ^ 3 * (8 * ENNReal.ofReal β ^ 2) := fun v v' hv hv' e => by
    have hn := nn_nrm e
    refine edge_sum hp h1 (f := fun u' u => 4 * (J : ℝ≥0∞) ^ 2 * GG K Q x v * GG K Q v' u * h u' / h x) fun u' u hu' hu e' => ?_
    have hn' := nn_nrm e'
    have f1 := far x v (by omega) (by omega) (by omega)
    have f2 := far u v' (by omega) (by omega) (by omega)
    rw [GG_symm] at f2
    refine ENNReal.div_le_of_le_mul ?_
    calc 4 * (J : ℝ≥0∞) ^ 2 * GG K Q x v * GG K Q v' u * h u' = 4 * (J * GG K Q x v) * (J * GG K Q v' u) * h u' := by ring
      _ ≤ 4 * ENNReal.ofReal β * ENNReal.ofReal β * (2 * h x) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul_right f1 _) f2) (hh u' hu')
      _ = _ := by ring
  rw [e1]
  refine (edge_sum hp (by omega) (f := fun v v' => ∑ u' ∈ bx p r₁, ∑ u ∈ (bx p r₁)ᶜ,
    (if nn (p u') (p u) then 4 * (J : ℝ≥0∞) ^ 2 * GG K Q x v * GG K Q v' u * h u' / h x else 0)) inner).trans_eq ?_
  have cu : ∀ r : ℕ, 216 * (r : ℝ≥0∞) ^ 3 = ENNReal.ofReal (216 * (r : ℝ) ^ 3) := fun r => by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity)]; simp
  have cb : 8 * ENNReal.ofReal β ^ 2 = ENNReal.ofReal (8 * β ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow β0]; simp
  rw [cu, cu, cb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hβ]; field_simp; ring

/-! ## Moments -/

/-- `B_r = ∑_{|v| ≤ r} G₀(v)²`. -/
noncomputable def bub (G₀ : Z4 → ℝ) (r : ℕ) : ℝ := ∑ v ∈ zb r, G₀ v ^ 2

lemma bub_nonneg (r : ℕ) : 0 ≤ bub G₀ r := sum_nonneg fun _ _ => sq_nonneg _

lemma bub_mono {r s : ℕ} (h : r ≤ s) : bub G₀ r ≤ bub G₀ s :=
  sum_le_sum_of_subset_of_nonneg (fun _ hv => mem_zb.2 ((mem_zb.1 hv).trans h)) fun _ _ _ => sq_nonneg _

lemma mid_sum (hp : Function.Injective p) (hV : ∀ z : Z4, 2 * nrm z ≤ L → ∃ v, p v = z) {m M : ℕ} (hm : 1 ≤ m) (h : m ≤ M)
    (hL : 2 * M ≤ L) : ∑ v ∈ mid p m M, G₀ (p v) ^ 2 = bub G₀ M - bub G₀ (m - 1) := by
  have e : (mid p m M).image p = zb M \ zb (m - 1) := by
    ext z
    simp only [mem_image, mid, mem_filter, mem_univ, true_and, mem_sdiff, mem_zb]
    constructor
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; omega
    · rintro ⟨h1, h2⟩
      obtain ⟨v, rfl⟩ := hV z (by omega)
      exact ⟨v, by omega, rfl⟩
  rw [← sum_image (f := fun z => G₀ z ^ 2) fun v _ w _ k => hp k, e, eq_sub_iff_add_eq]
  exact sum_sdiff fun v hv => mem_zb.2 ((mem_zb.1 hv).trans (by omega))

section
variable {wt : Fin 2 → V → ℝ≥0} {x : Fin 2 → V}

/-- **The first moment of `𝓜`.** -/
lemma moment_one (A : Close K Q p G₀ L η) (hp : Function.Injective p) (hV : ∀ z : Z4, 2 * nrm z ≤ L → ∃ v, p v = z)
    (hx : ∀ i, p (x i) = 0) (h0 : ∀ i, hh K Q univ (wt i) (x i) ≠ 0)
    (far : ∀ i u v, 2 * nrm (p u) ≤ L → 2 * nrm (p v) ≤ L → hh K Q univ (wt i) u ≤ 2 * hh K Q univ (wt i) v) {m M : ℕ} (hm : 1 ≤ m)
    (h : m ≤ M) (hL : 2 * M ≤ L) :
    ENNReal.ofReal ((bub G₀ M - bub G₀ (m - 1)) / 16)
      ≤ ∑ v ∈ mid p m M, ∏ i, GG K Q (x i) v * hh K Q univ (wt i) v / hh K Q univ (wt i) (x i) := by
  have hη := A.η1
  rw [← mid_sum hp hV hm h hL, sum_div, ENNReal.ofReal_sum_of_nonneg fun v _ => by positivity]
  refine sum_le_sum fun v hv => ?_
  have hv := (mem_filter.1 hv).2
  have one : ∀ i, ENNReal.ofReal (G₀ (p v) / 4) ≤ GG K Q (x i) v * hh K Q univ (wt i) v / hh K Q univ (wt i) (x i) := fun i => by
    have x0 : nrm (p (x i)) = 0 := by rw [hx i, nrm_zero]
    obtain ⟨g0, _, g1⟩ := A.two (x := v) (y := x i) (by omega) (by omega)
    rw [hx i, sub_zero] at g0 g1
    rw [GG_symm] at g1
    have ht : hh K Q univ (wt i) (x i) ≠ ∞ := hi_ne_top K Q wt i (x i)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (h0 i)) (Or.inl ht)]
    calc ENNReal.ofReal (G₀ (p v) / 4) * hh K Q univ (wt i) (x i)
        ≤ ENNReal.ofReal (G₀ (p v) / 4) * (2 * hh K Q univ (wt i) v) := mul_le_mul_right (far i _ _ (by omega) (by omega)) _
      _ = ENNReal.ofReal (G₀ (p v) / 4 * 2) * hh K Q univ (wt i) v := by
          rw [ENNReal.ofReal_mul (by positivity)]; simp only [ENNReal.ofReal_ofNat]; ring
      _ ≤ _ := mul_le_mul_left ((ENNReal.ofReal_le_ofReal (by nlinarith)).trans g1) _
  have x0 : nrm (p (x 0)) = 0 := by rw [hx 0, nrm_zero]
  have g0 := (A.two (x := v) (y := x 0) (by omega) (by omega)).1
  rw [hx 0, sub_zero] at g0
  rw [Fin.prod_univ_two]
  refine le_trans (le_of_eq ?_) (mul_le_mul' (one 0) (one 1))
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- **The second moment of `𝓜`.** -/
lemma moment_two (A : Close K Q p G₀ L η) (hp : Function.Injective p) (hV : ∀ z : Z4, 2 * nrm z ≤ L → ∃ v, p v = z)
    (hx : ∀ i, p (x i) = 0)
    (far : ∀ i u v, 2 * nrm (p u) ≤ L → 2 * nrm (p v) ≤ L → hh K Q univ (wt i) u ≤ 2 * hh K Q univ (wt i) v) {m M : ℕ} (hm : 1 ≤ m)
    (h : m ≤ M) (hL : 2 * M ≤ L) :
    ∑ v ∈ mid p m M, ∑ u ∈ mid p m M, ∏ i, (GG K Q (x i) v * GG K Q v u * hh K Q univ (wt i) u
          + GG K Q (x i) u * GG K Q u v * hh K Q univ (wt i) v) / hh K Q univ (wt i) (x i)
      ≤ ENNReal.ofReal (256 * (bub G₀ M - bub G₀ (m - 1)) * bub G₀ (2 * M)) := by
  have hη := A.η1
  have x0 : ∀ i, nrm (p (x i)) = 0 := fun i => by rw [hx i, nrm_zero]
  have up : ∀ v u : V, nrm (p v) ≤ M → nrm (p u) ≤ M → 0 < G₀ (p v - p u) ∧ GG K Q v u ≤ ENNReal.ofReal (2 * G₀ (p v - p u)) :=
    fun v u hv hu => by
      obtain ⟨g0, g1, _⟩ := A.two (x := v) (y := u) (by omega) (by omega)
      exact ⟨g0, g1.trans (ENNReal.ofReal_le_ofReal (by nlinarith))⟩
  have upo : ∀ i (v : V), nrm (p v) ≤ M → 0 < G₀ (p v) ∧ GG K Q (x i) v ≤ ENNReal.ofReal (2 * G₀ (p v)) := fun i v hv => by
    have g := up v (x i) hv (by rw [x0]; omega)
    rwa [hx i, sub_zero, GG_symm] at g
  have term : ∀ v ∈ mid p m M, ∀ u ∈ mid p m M, ∏ i, (GG K Q (x i) v * GG K Q v u * hh K Q univ (wt i) u
          + GG K Q (x i) u * GG K Q u v * hh K Q univ (wt i) v) / hh K Q univ (wt i) (x i)
      ≤ ENNReal.ofReal (128 * (G₀ (p v) ^ 2 * G₀ (p v - p u) ^ 2) + 128 * (G₀ (p u) ^ 2 * G₀ (p v - p u) ^ 2)) := fun v hv u hu => by
    have hv := (mem_filter.1 hv).2
    have hu := (mem_filter.1 hu).2
    obtain ⟨k0, k1⟩ := up v u hv.2 hu.2
    set k := G₀ (p v - p u)
    have one : ∀ i, (GG K Q (x i) v * GG K Q v u * hh K Q univ (wt i) u
          + GG K Q (x i) u * GG K Q u v * hh K Q univ (wt i) v) / hh K Q univ (wt i) (x i)
        ≤ ENNReal.ofReal (8 * (k * (G₀ (p v) + G₀ (p u)))) := fun i => by
      obtain ⟨a0, a1⟩ := upo i v hv.2
      obtain ⟨b0, b1⟩ := upo i u hu.2
      have hi := x0 i
      refine ENNReal.div_le_of_le_mul ?_
      have k1' : GG K Q u v ≤ ENNReal.ofReal (2 * k) := by rw [GG_symm]; exact k1
      calc _ ≤ ENNReal.ofReal (2 * G₀ (p v)) * ENNReal.ofReal (2 * k) * (2 * hh K Q univ (wt i) (x i))
            + ENNReal.ofReal (2 * G₀ (p u)) * ENNReal.ofReal (2 * k) * (2 * hh K Q univ (wt i) (x i)) :=
            add_le_add (mul_le_mul' (mul_le_mul' a1 k1) (far i _ _ (by omega) (by omega)))
              (mul_le_mul' (mul_le_mul' b1 k1') (far i _ _ (by omega) (by omega)))
        _ = (ENNReal.ofReal (2 * G₀ (p v) * (2 * k) * 2) + ENNReal.ofReal (2 * G₀ (p u) * (2 * k) * 2)) * hh K Q univ (wt i) (x i) := by
            have t : ∀ a : ℝ, 0 < a → ENNReal.ofReal (2 * a * (2 * k) * 2) = ENNReal.ofReal (2 * a) * ENNReal.ofReal (2 * k) * 2 :=
              fun a ha => by
                rw [ENNReal.ofReal_mul (p := 2 * a * (2 * k)) (by positivity), ENNReal.ofReal_mul (p := 2 * a) (by positivity)]
                simp only [ENNReal.ofReal_ofNat]
            rw [t _ a0, t _ b0]; ring
        _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring
    have a0 := (upo 0 v hv.2).1
    have b0 := (upo 0 u hu.2).1
    rw [Fin.prod_univ_two]
    refine (mul_le_mul' (one 0) (one 1)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg (G₀ (p v) - G₀ (p u)))]
  refine (sum_le_sum fun v hv => sum_le_sum fun u hu => term v hv u hu).trans ?_
  have shift : ∀ f : V → Z4, Function.Injective f → (∀ u ∈ mid p m M, nrm (f u) ≤ 2 * M) →
      ∑ u ∈ mid p m M, G₀ (f u) ^ 2 ≤ bub G₀ (2 * M) := fun f hf hb => by
    rw [← sum_image (f := fun z => G₀ z ^ 2) fun v _ w _ k => hf k]
    refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
    exact mem_zb.2 (hb u hu)
  have rb : ∀ v ∈ mid p m M, ∀ u ∈ mid p m M, nrm (p v - p u) ≤ 2 * M := fun v hv u hu => by
    have hv := (mem_filter.1 hv).2
    have hu := (mem_filter.1 hu).2
    have := nrm_sub_le (p v) (p u); omega
  rw [← mid_sum hp hV hm h hL]
  set D := ∑ v ∈ mid p m M, G₀ (p v) ^ 2 with hD
  have s1 : ∑ v ∈ mid p m M, ∑ u ∈ mid p m M, G₀ (p v) ^ 2 * G₀ (p v - p u) ^ 2 ≤ D * bub G₀ (2 * M) := by
    rw [hD, sum_mul]
    refine sum_le_sum fun v hv => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (shift (fun u => p v - p u) (fun a c e => hp (sub_right_injective e)) (rb v hv)) (sq_nonneg _)
  have s2 : ∑ v ∈ mid p m M, ∑ u ∈ mid p m M, G₀ (p u) ^ 2 * G₀ (p v - p u) ^ 2 ≤ D * bub G₀ (2 * M) := by
    rw [hD, sum_mul, sum_comm]
    refine sum_le_sum fun u hu => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (shift (fun v => p v - p u) (fun a c e => hp (sub_left_injective e)) fun v hv => rb v hv u hu)
      (sq_nonneg _)
  rw [sum_congr rfl fun v _ => (ENNReal.ofReal_sum_of_nonneg fun u _ => by positivity).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun v _ => sum_nonneg fun u _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ∑ v ∈ mid p m M, ∑ u ∈ mid p m M, (128 * (G₀ (p v) ^ 2 * G₀ (p v - p u) ^ 2) + 128 * (G₀ (p u) ^ 2 * G₀ (p v - p u) ^ 2))
      = 128 * (∑ v ∈ mid p m M, ∑ u ∈ mid p m M, G₀ (p v) ^ 2 * G₀ (p v - p u) ^ 2)
        + 128 * ∑ v ∈ mid p m M, ∑ u ∈ mid p m M, G₀ (p u) ^ 2 * G₀ (p v - p u) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
  rw [e]
  linarith

end

end DSTriviality.Current
