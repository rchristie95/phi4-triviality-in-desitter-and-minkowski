import DSTriviality.Mixing

/-!
# The variance of the weighted number of connected sites

`var_N` is the second half of `lem:N` of `sphere_paper.tex`: `E[(N-1)²] ≤ C (1/log N + η)`, from (H1), `lem:far` and the properties
(P1) to (P4) of the regular scales.  `mixing_regular` is the mixing proposition without the hypothesis on the variance.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

/-! ## Regular scales -/

/-- The box of radius `r` in `ℤ⁴`. -/
def zb (r : ℕ) : Finset Z4 := Fintype.piFinset fun _ => Icc (-r : ℤ) r

lemma mem_zb {r : ℕ} {v : Z4} : v ∈ zb r ↔ nrm v ≤ r := by
  rw [zb, Fintype.mem_piFinset, nrm_le]
  refine forall_congr' fun i => ?_
  rw [mem_Icc]; omega

lemma zb_card (r : ℕ) : (zb r).card = (2 * r + 1) ^ 4 := by
  rw [zb, Fintype.card_piFinset, prod_const, Int.card_Icc]
  simp only [card_univ, Fintype.card_fin]
  congr 1; omega

lemma nrm_zero : nrm 0 = 0 := Nat.le_zero.1 (nrm_le.2 fun i => by simp)

/-- `χ_r = ∑_{|v| ≤ r} G₀(v)`. -/
noncomputable def chiB (G₀ : Z4 → ℝ) (r : ℕ) : ℝ := ∑ v ∈ zb r, G₀ v

/-- (P1) to (P4) at the scale `ℓ = 2^k`, with constants `P` and `c₀`. -/
structure Reg (G₀ : Z4 → ℝ) (P c₀ : ℝ) (k : ℕ) : Prop where
  P1 : ∀ v w, 2 ^ k ≤ 2 * nrm v → nrm v ≤ 4 * 2 ^ k → 2 ^ k ≤ 2 * nrm w → nrm w ≤ 4 * 2 ^ k → G₀ v ≤ P * G₀ w
  P2 : ∀ v w, 2 ^ k ≤ 2 * nrm v → nrm v ≤ 4 * 2 ^ k → 2 ^ k ≤ 2 * nrm w → nrm w ≤ 4 * 2 ^ k →
    |G₀ v - G₀ w| ≤ P * ((nrm (v - w) : ℝ) / nrm v) * G₀ v
  P3 : ∀ v w, nrm v ≤ 2 ^ k → P * 2 ^ k < nrm w → G₀ w ≤ 1 / 2 * G₀ v
  P4 : (1 + c₀) * chiB G₀ (2 ^ k) ≤ chiB G₀ (2 * 2 ^ k)

/-- A site at the scale `2^k`. -/
def ek (k : ℕ) : Z4 := fun _ => 2 ^ k

lemma nrm_ek (k : ℕ) : nrm (ek k) = 2 ^ k := by
  have : ((2 : ℤ) ^ k).natAbs = 2 ^ k := by rw [Int.natAbs_pow]; rfl
  simp only [nrm, ek, this]
  exact sup_const univ_nonempty _

/-- A sum of numbers that at least double from one to the next is at most twice the last. -/
lemma sum_double (f : ℕ → ℝ) (s : Finset ℕ) : (∀ k ∈ s, ∀ l ∈ s, k < l → 2 * f k ≤ f l) → ∀ B : ℝ, 0 ≤ B →
    (∀ k ∈ s, 0 ≤ f k ∧ 2 * f k ≤ B) → ∑ k ∈ s, f k ≤ B := by
  induction s using Finset.induction_on_max with
  | empty => intro _ B hB _; simpa using hB
  | insert a s hs ih =>
    intro h B _ hB'
    have ha := hB' a (mem_insert_self a s)
    rw [sum_insert fun k => lt_irrefl a (hs a k)]
    have := ih (fun k hk l hl => h k (mem_insert_of_mem hk) l (mem_insert_of_mem hl)) (f a) ha.1
      fun k hk => ⟨(hB' k (mem_insert_of_mem hk)).1, h k (mem_insert_of_mem hk) a (mem_insert_self a s) (hs k hk)⟩
    linarith [ha.2]

/-! ## Numbers -/

/-- The constant of the first term. -/
noncomputable def cE (P C₃ : ℝ) : ℝ := 4 * (1 + 8 * P) * (1 + 5 * C₃) + 8 * P * (1 + 5 * C₃) + 4 * C₃

lemma three_fac {P C₃ t η : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C₃) (t0 : 0 ≤ t) (t1 : t ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    (1 + 4 * η) * (1 + 8 * P * t) * (1 + C₃ * (4 * t + η)) ≤ 1 + cE P C₃ * (t + η) := by
  have b1 : 1 + 8 * P * t ≤ 1 + 8 * P := by nlinarith
  have c1 : 1 + C₃ * (4 * t + η) ≤ 1 + 5 * C₃ := by nlinarith
  have b0 : 0 ≤ 8 * P * t := by positivity
  have c0 : 0 ≤ C₃ * (4 * t + η) := by positivity
  have x1 : 4 * η * ((1 + 8 * P * t) * (1 + C₃ * (4 * t + η))) ≤ 4 * (t + η) * ((1 + 8 * P) * (1 + 5 * C₃)) :=
    mul_le_mul (by linarith) (mul_le_mul b1 c1 (by linarith) (by linarith)) (by positivity) (by positivity)
  have x2 : 8 * P * t * (1 + C₃ * (4 * t + η)) ≤ 8 * P * (t + η) * (1 + 5 * C₃) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) c1 (by linarith) (by positivity)
  have x3 : C₃ * (4 * t + η) ≤ 4 * C₃ * (t + η) := by nlinarith
  unfold cE
  nlinarith

section
variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ}
  {K : Sym2 (V × Fin b) → ℝ≥0} {Q : ℝ≥0} {p : V → Z4} {G₀ : Z4 → ℝ} {L : ℕ} {η : ℝ}

variable (K Q p) in
/-- (H1), with `0 ≤ η ≤ ½`. -/
structure Close (G₀ : Z4 → ℝ) (L : ℕ) (η : ℝ) : Prop where
  η0 : 0 ≤ η
  η1 : η ≤ 1 / 2
  H1 : ∀ x y, 2 * nrm (p x) ≤ L → 2 * nrm (p y) ≤ L → |(GG K Q x y).toReal / G₀ (p x - p y) - 1| ≤ η

lemma Prop4.close {J : ℝ≥0} {C₁ c₂ : ℝ} (A : Prop4 p K Q J G₀ L η C₁ c₂) : Close K Q p G₀ L η := ⟨A.η0, A.η1, A.H1⟩

/-- (H1) as two inequalities; it also gives `G₀ > 0`. -/
lemma Close.two (A : Close K Q p G₀ L η) {x y : V} (hx : 2 * nrm (p x) ≤ L) (hy : 2 * nrm (p y) ≤ L) :
    0 < G₀ (p x - p y) ∧ GG K Q x y ≤ ENNReal.ofReal ((1 + η) * G₀ (p x - p y)) ∧
      ENNReal.ofReal ((1 - η) * G₀ (p x - p y)) ≤ GG K Q x y := by
  have h := abs_le.1 (A.H1 x y hx hy)
  have h1 := A.η1
  have r0 : 0 < (GG K Q x y).toReal / G₀ (p x - p y) := by linarith [h.1]
  have g0 : 0 < G₀ (p x - p y) := by
    rcases (div_pos_iff.1 r0) with k | k
    · exact k.2
    · exact absurd k.1 (not_lt.2 ENNReal.toReal_nonneg)
  refine ⟨g0, ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal (GG_ne_top K Q x y)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_le_iff₀ g0]; linarith [h.2]
  · rw [← ENNReal.ofReal_toReal (GG_ne_top K Q x y)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← le_div_iff₀ g0]; linarith [h.1]

/-- Two values of `G` compared through `G₀`. -/
lemma Close.ratio (A : Close K Q p G₀ L η) {x y x' y' : V} (hx : 2 * nrm (p x) ≤ L) (hy : 2 * nrm (p y) ≤ L)
    (hx' : 2 * nrm (p x') ≤ L) (hy' : 2 * nrm (p y') ≤ L) {r : ℝ} (hr : 0 ≤ r)
    (h : G₀ (p x - p y) ≤ r * G₀ (p x' - p y')) :
    GG K Q x y ≤ ENNReal.ofReal ((1 + 4 * η) * r) * GG K Q x' y' := by
  obtain ⟨g1, u1, _⟩ := A.two hx hy
  obtain ⟨g2, _, l2⟩ := A.two hx' hy'
  have h0 := A.η0
  have h1 := A.η1
  refine u1.trans (le_trans ?_ (mul_le_mul_right l2 _))
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : 1 + η ≤ (1 + 4 * η) * (1 - η) := by nlinarith
  calc (1 + η) * G₀ (p x - p y) ≤ (1 + η) * (r * G₀ (p x' - p y')) := mul_le_mul_of_nonneg_left h (by linarith)
    _ ≤ (1 + 4 * η) * (1 - η) * (r * G₀ (p x' - p y')) := mul_le_mul_of_nonneg_right e (by positivity)
    _ = _ := by ring

variable (K Q) in
/-- The bound of `eq. (second)`. -/
noncomputable def sec (w : V → ℝ≥0) (x u v : V) : ℝ≥0∞ :=
  (GG K Q x u * GG K Q u v * hh K Q univ w v + GG K Q x v * GG K Q v u * hh K Q univ w u) / hh K Q univ w x

/-- The bracket in the proof of `lem:N`. -/
lemma sec_le {w : V → ℝ≥0} {x u v : V} (h0 : hh K Q univ w x ≠ 0) {r₁ s₁ r₂ s₂ : ℝ≥0∞}
    (a1 : GG K Q u v ≤ r₁ * GG K Q x v) (a2 : hh K Q univ w x ≤ s₁ * hh K Q univ w u)
    (a3 : GG K Q v u ≤ r₂ * GG K Q x u) (a4 : hh K Q univ w x ≤ s₂ * hh K Q univ w v) :
    sec K Q w x u v ≤ (r₁ * s₁ + r₂ * s₂) * (aw K Q w x u * aw K Q w x v) := by
  have ht : hh K Q univ w x ≠ ∞ := hi_ne_top K Q (fun _ : Unit => w) () x
  unfold sec aw
  refine ENNReal.div_le_of_le_mul ?_
  have c := ENNReal.mul_inv_cancel h0 ht
  set H := hh K Q univ w x
  have t1 : GG K Q x u * GG K Q u v * hh K Q univ w v
      ≤ r₁ * s₁ * (GG K Q x u * hh K Q univ w u * (GG K Q x v * hh K Q univ w v) * H⁻¹) := by
    calc _ = GG K Q x u * GG K Q u v * hh K Q univ w v * (H * H⁻¹) := by rw [c, mul_one]
      _ ≤ GG K Q x u * (r₁ * GG K Q x v) * hh K Q univ w v * ((s₁ * hh K Q univ w u) * H⁻¹) :=
          mul_le_mul' (mul_le_mul_left (mul_le_mul_right a1 _) _) (mul_le_mul_left a2 _)
      _ = _ := by ring
  have t2 : GG K Q x v * GG K Q v u * hh K Q univ w u
      ≤ r₂ * s₂ * (GG K Q x u * hh K Q univ w u * (GG K Q x v * hh K Q univ w v) * H⁻¹) := by
    calc _ = GG K Q x v * GG K Q v u * hh K Q univ w u * (H * H⁻¹) := by rw [c, mul_one]
      _ ≤ GG K Q x v * (r₂ * GG K Q x u) * hh K Q univ w u * ((s₂ * hh K Q univ w v) * H⁻¹) :=
          mul_le_mul' (mul_le_mul_left (mul_le_mul_right a3 _) _) (mul_le_mul_left a4 _)
      _ = _ := by ring
  refine (add_le_add t1 t2).trans_eq ?_
  simp only [div_eq_mul_inv]
  calc _ = (r₁ * s₁ + r₂ * s₂) * (GG K Q x u * hh K Q univ w u * (GG K Q x v * hh K Q univ w v) * H⁻¹) * (H * H⁻¹) := by
        rw [c]; ring
    _ = _ := by ring

/-- The setting of `lem:N`: `x ∈ Λ_n`, the scales `𝒦`, and `lem:far`. -/
structure Scal (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0) (p : V → Z4) (G₀ : Z4 → ℝ) (L : ℕ) (P c₀ C₃ η : ℝ) (N : ℕ) (𝒦 : Finset ℕ)
    (w : V → ℝ≥0) (x : V) : Prop where
  close : Close K Q p G₀ L η
  inj : Function.Injective p
  sur : ∀ z : Z4, 2 * nrm z ≤ L → ∃ v, p v = z
  hP : 0 ≤ P
  hc : 0 < c₀
  hC : 0 ≤ C₃
  hL : 8 * N ≤ L
  hx : ∀ k ∈ 𝒦, 2 * nrm (p x) ≤ 2 ^ k
  hk : ∀ k ∈ 𝒦, 2 * 2 ^ k ≤ N
  reg : ∀ k ∈ 𝒦, Reg G₀ P c₀ k
  gap : ∀ k ∈ 𝒦, ∀ l ∈ 𝒦, k < l → k + 2 ≤ l ∧ P * 2 ^ k < 2 ^ l
  h0 : hh K Q univ w x ≠ 0
  far : ∀ k ∈ 𝒦, ∀ u, nrm (p u) < 2 * 2 ^ k →
    hh K Q univ w u ≤ ENNReal.ofReal (1 + C₃ * ((nrm (p u - p x) : ℝ) / N + η)) * hh K Q univ w x ∧
    hh K Q univ w x ≤ ENNReal.ofReal (1 + C₃ * ((nrm (p u - p x) : ℝ) / N + η)) * hh K Q univ w u

variable {P c₀ C₃ : ℝ} {N : ℕ} {𝒦 : Finset ℕ} {w : V → ℝ≥0} {x : V}

lemma mem_Ann {k : ℕ} {u : V} : u ∈ Ann p k ↔ 2 ^ k ≤ nrm (p u) ∧ nrm (p u) < 2 * 2 ^ k := by
  simp [Ann, pow_succ, mul_comm]

lemma Scal.pos (S : Scal K Q p G₀ L P c₀ C₃ η N 𝒦 w x) {z : Z4} (hz : 2 * nrm z ≤ L) : 0 < G₀ z := by
  obtain ⟨v, hv⟩ := S.sur z hz
  obtain ⟨o, ho⟩ := S.sur 0 (by rw [nrm_zero]; omega)
  have := (S.close.two (x := v) (y := o) (by rw [hv]; exact hz) (by rw [ho, nrm_zero]; omega)).1
  rwa [hv, ho, sub_zero] at this

lemma Scal.gpos (S : Scal K Q p G₀ L P c₀ C₃ η N 𝒦 w x) {k : ℕ} (hk : k ∈ 𝒦) : 0 < G₀ (ek k) :=
  S.pos (by have := S.hk k hk; have := S.hL; rw [nrm_ek]; omega)

lemma Scal.far' (S : Scal K Q p G₀ L P c₀ C₃ η N 𝒦 w x) {k : ℕ} (hk : k ∈ 𝒦) {u : V} (hu : u ∈ Ann p k) {t : ℝ}
    (ht : (4 * 2 ^ k : ℝ) / N ≤ 4 * t) :
    hh K Q univ w u ≤ ENNReal.ofReal (1 + C₃ * (4 * t + η)) * hh K Q univ w x ∧
    hh K Q univ w x ≤ ENNReal.ofReal (1 + C₃ * (4 * t + η)) * hh K Q univ w u := by
  have hu := mem_Ann.1 hu
  have h := S.far k hk u hu.2
  have d : nrm (p u - p x) ≤ 4 * 2 ^ k := by
    have := nrm_sub_le (p u) (p x)
    have := S.hx k hk
    omega
  have hC := S.hC
  have m : 1 + C₃ * ((nrm (p u - p x) : ℝ) / N + η) ≤ 1 + C₃ * (4 * t + η) := by
    have : (nrm (p u - p x) : ℝ) / N ≤ 4 * t :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast d) (Nat.cast_nonneg N)) ht
    nlinarith
  exact ⟨h.1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal m) _), h.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal m) _)⟩

lemma Scal.farC (S : Scal K Q p G₀ L P c₀ C₃ η N 𝒦 w x) {k : ℕ} (hk : k ∈ 𝒦) {u : V} (hu : u ∈ Ann p k) :
    hh K Q univ w u ≤ ENNReal.ofReal (1 + 5 * C₃) * hh K Q univ w x ∧
    hh K Q univ w x ≤ ENNReal.ofReal (1 + 5 * C₃) * hh K Q univ w u := by
  have hN : (0 : ℝ) < N := by
    have := S.hk k hk
    have : 0 < 2 ^ k := by positivity
    exact_mod_cast (by omega : 0 < N)
  have h := S.far' hk hu (t := 1) (by
    rw [div_le_iff₀ hN]
    have : (2 * 2 ^ k : ℝ) ≤ N := by exact_mod_cast S.hk k hk
    have : (0 : ℝ) < 2 ^ k := by positivity
    linarith)
  have m : 1 + C₃ * (4 * 1 + η) ≤ 1 + 5 * C₃ := by have := S.hC; have := S.close.η1; nlinarith
  exact ⟨h.1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal m) _), h.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal m) _)⟩

/-- The bound for two different annuli, `k < l`. -/
noncomputable def bOff (G₀ : Z4 → ℝ) (P C₃ η : ℝ) (k l : ℕ) : ℝ :=
  1 + cE P C₃ * ((2 : ℝ) ^ k / 2 ^ l + η) + 3 * P ^ 2 * (1 + 5 * C₃) * (G₀ (ek l) / G₀ (ek k))

/-- **Two sites in different annuli.** -/
lemma Scal.off (S : Scal K Q p G₀ L P c₀ C₃ η N 𝒦 w x) {k l : ℕ} (hk : k ∈ 𝒦) (hl : l ∈ 𝒦) (hkl : k < l) {u v : V}
    (hu : u ∈ Ann p k) (hv : v ∈ Ann p l) :
    sec K Q w x u v ≤ ENNReal.ofReal (bOff G₀ P C₃ η k l) * (aw K Q w x u * aw K Q w x v) := by
  have hu' := mem_Ann.1 hu
  have hv' := mem_Ann.1 hv
  have gp := (S.gap k hk l hl hkl).1
  have hx := S.hx k hk
  have hN := S.hk l hl
  have hL := S.hL
  have hP := S.hP
  have hC := S.hC
  have h0 := S.close.η0
  have h1 := S.close.η1
  have e4 : 4 * 2 ^ k ≤ 2 ^ l := by
    calc 4 * 2 ^ k = 2 ^ (k + 2) := by ring
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) gp
  have gk := S.gpos hk
  have gl := S.gpos hl
  have pk : (0 : ℝ) < 2 ^ k := by positivity
  have pl : (0 : ℝ) < 2 ^ l := by positivity
  set t : ℝ := (2 : ℝ) ^ k / 2 ^ l with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 := by
    rw [ht, div_le_one pl]
    exact pow_le_pow_right₀ (by norm_num) hkl.le
  -- distances
  have d1 := nrm_sub_le (p u) (p v)
  have d2 := le_nrm_sub (p v) (p u)
  have d3 := nrm_sub_le (p x) (p v)
  have d4 := le_nrm_sub (p v) (p x)
  have d5 := nrm_sub_le (p x) (p u)
  have d6 := le_nrm_sub (p u) (p x)
  have d7 := nrm_sub_le (p v) (p u)
  rw [nrm_sub_comm] at d4 d6
  have d2' := d2
  rw [nrm_sub_comm] at d2'
  -- (P2) at the scale of `v`
  have c1 : G₀ (p u - p v) ≤ (1 + 8 * P * t) * G₀ (p x - p v) := by
    have h := (abs_le.1 ((S.reg l hl).P2 (p x - p v) (p u - p v) (by omega) (by omega) (by omega) (by omega))).1
    have g := S.pos (z := p x - p v) (by omega)
    have e : p x - p v - (p u - p v) = p x - p u := by abel
    rw [e] at h
    have n1 : (nrm (p x - p u) : ℝ) ≤ 4 * 2 ^ k := by exact_mod_cast (by omega : nrm (p x - p u) ≤ 4 * 2 ^ k)
    have n2 : (2 : ℝ) ^ l ≤ 2 * nrm (p x - p v) := by exact_mod_cast (by omega : 2 ^ l ≤ 2 * nrm (p x - p v))
    have n3 : (nrm (p x - p u) : ℝ) / nrm (p x - p v) ≤ 8 * t := by
      rw [ht, div_le_iff₀ (by linarith)]
      calc (nrm (p x - p u) : ℝ) ≤ 4 * 2 ^ k := n1
        _ = 4 * (2 ^ k / 2 ^ l) * 2 ^ l := by field_simp
        _ ≤ 4 * (2 ^ k / 2 ^ l) * (2 * nrm (p x - p v)) := mul_le_mul_of_nonneg_left n2 (by positivity)
        _ = _ := by ring
    have n4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n3 hP) g.le
    linarith
  -- (P1) at both scales
  have c2 : G₀ (p v - p u) ≤ P ^ 2 * (G₀ (ek l) / G₀ (ek k)) * G₀ (p x - p u) := by
    have a1 := (S.reg l hl).P1 (p v - p u) (ek l) (by omega) (by omega) (by rw [nrm_ek]; omega) (by rw [nrm_ek]; omega)
    have a2 := (S.reg k hk).P1 (ek k) (p x - p u) (by rw [nrm_ek]; omega) (by rw [nrm_ek]; omega) (by omega) (by omega)
    calc _ ≤ P * G₀ (ek l) := a1
      _ = P * (G₀ (ek l) / G₀ (ek k)) * G₀ (ek k) := by field_simp
      _ ≤ P * (G₀ (ek l) / G₀ (ek k)) * (P * G₀ (p x - p u)) := mul_le_mul_of_nonneg_left a2 (by positivity)
      _ = _ := by ring
  have r1 := S.close.ratio (x := u) (y := v) (x' := x) (y' := v) (by omega) (by omega) (by omega) (by omega) (by positivity) c1
  have r2 := S.close.ratio (x := v) (y := u) (x' := x) (y' := u) (by omega) (by omega) (by omega) (by omega) (by positivity) c2
  have f1 := (S.far' hk hu (t := t) (by
    rw [ht, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left pk.le pl ?_) (by norm_num)
    exact_mod_cast (by omega : 2 ^ l ≤ N))).2
  refine (sec_le S.h0 r1 f1 r2 (S.farC hl hv).2).trans (mul_le_mul_left ?_ _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (add_le_add (three_fac hP hC t0 t1 h0 h1) ?_)
  have q0 : 0 ≤ P ^ 2 * (G₀ (ek l) / G₀ (ek k)) * (1 + 5 * C₃) := by positivity
  calc _ = (1 + 4 * η) * (P ^ 2 * (G₀ (ek l) / G₀ (ek k)) * (1 + 5 * C₃)) := by ring
    _ ≤ 3 * (P ^ 2 * (G₀ (ek l) / G₀ (ek k)) * (1 + 5 * C₃)) := mul_le_mul_of_nonneg_right (by linarith) q0
    _ = _ := by ring

/-! ## One annulus -/

/-- `χ_{4ℓ}` at a regular scale. -/
lemma Scal.chi_le (S : Scal K Q p G₀ L P c₀ C₃ η N 𝒦 w x) {k : ℕ} (hk : k ∈ 𝒦) :
    chiB G₀ (4 * 2 ^ k) ≤ 6561 * (2 + 1 / c₀) * P * ((2 ^ k : ℝ) ^ 4 * G₀ (ek k)) := by
  have hN := S.hk k hk
  have hL := S.hL
  have hP := S.hP
  have hc := S.hc
  have g := S.gpos hk
  have l1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  -- the shells
  have sh : ∀ r : ℕ, 2 ^ k ≤ r → r ≤ 4 * 2 ^ k → chiB G₀ r - chiB G₀ (2 ^ k) ≤ 6561 * P * ((2 ^ k : ℝ) ^ 4 * G₀ (ek k)) := fun r h1 h2 => by
    have sub : zb (2 ^ k) ⊆ zb r := fun v hv => mem_zb.2 ((mem_zb.1 hv).trans h1)
    unfold chiB
    rw [← sum_sdiff sub, add_sub_cancel_right]
    refine (sum_le_card_nsmul _ _ (P * G₀ (ek k)) fun v hv => ?_).trans ?_
    · have hv := mem_sdiff.1 hv
      have v1 := mem_zb.1 hv.1
      have v2 : 2 ^ k < nrm v := not_le.1 fun h => hv.2 (mem_zb.2 h)
      exact (S.reg k hk).P1 _ _ (by omega) (by omega) (by rw [nrm_ek]; omega) (by rw [nrm_ek]; omega)
    · rw [nsmul_eq_mul]
      have c1 : (zb r \ zb (2 ^ k)).card ≤ (9 * 2 ^ k) ^ 4 :=
        (card_le_card sdiff_subset).trans (by rw [zb_card]; exact Nat.pow_le_pow_left (by omega) 4)
      have c2 : ((zb r \ zb (2 ^ k)).card : ℝ) ≤ (9 * 2 ^ k) ^ 4 := by exact_mod_cast c1
      calc _ ≤ (9 * (2 : ℝ) ^ k) ^ 4 * (P * G₀ (ek k)) := mul_le_mul_of_nonneg_right c2 (by positivity)
        _ = _ := by ring
  have s2 := sh (2 * 2 ^ k) (by omega) (by omega)
  have s4 := sh (4 * 2 ^ k) (by omega) (by omega)
  have p4 := (S.reg k hk).P4
  set X := 6561 * P * ((2 ^ k : ℝ) ^ 4 * G₀ (ek k)) with hX
  have X0 : 0 ≤ X := by positivity
  have small : chiB G₀ (2 ^ k) ≤ 1 / c₀ * X := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]; linarith
  calc chiB G₀ (4 * 2 ^ k) ≤ X + 1 / c₀ * X := by linarith
    _ ≤ (2 + 1 / c₀) * X := by linarith
    _ = _ := by rw [hX]; ring

/-- The number of sites of an annulus. -/
lemma Scal.ann_card (S : Scal K Q p G₀ L P c₀ C₃ η N 𝒦 w x) {k : ℕ} (hk : k ∈ 𝒦) : 2 * (2 ^ k) ^ 4 ≤ (Ann p k).card := by
  have hN := S.hk k hk
  have hL := S.hL
  have l1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  set l := 2 ^ k with hl
  let T : Finset Z4 := Fintype.piFinset fun j => if j = 0 then Icc (l : ℤ) (2 * l - 1) else Icc (-(2 * l - 1) : ℤ) (2 * l - 1)
  have c : 2 * l ^ 4 ≤ T.card := by
    have : T.card = l * (4 * l - 1) ^ 3 := by
      rw [Fintype.card_piFinset, Fin.prod_univ_four]
      simp only [Fin.isValue, ite_true, one_ne_zero, ite_false, Fin.reduceEq, Int.card_Icc]
      rw [show (2 * (l : ℤ) - 1 + 1 - l).toNat = l by omega, show (2 * (l : ℤ) - 1 + 1 - -(2 * l - 1)).toNat = 4 * l - 1 by omega]
      ring
    rw [this]
    calc 2 * l ^ 4 ≤ l * (3 * l) ^ 3 := by nlinarith [Nat.zero_le (l ^ 4)]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  refine c.trans (card_le_card_of_surjOn p fun z hz => ?_)
  have hz := Fintype.mem_piFinset.1 (mem_coe.1 hz)
  have z0 := hz 0
  simp only [ite_true, mem_Icc] at z0
  have n1 : l ≤ nrm z := by have := le_nrm z 0; omega
  have n2 : nrm z ≤ 2 * l - 1 := nrm_le.2 fun j => by
    have hj := hz j
    split_ifs at hj <;> rw [mem_Icc] at hj <;> omega
  obtain ⟨v, hv⟩ := S.sur z (by omega)
  exact ⟨v, mem_coe.2 (mem_Ann.2 (by rw [hv]; omega)), hv⟩

/-- The constant for one annulus. -/
noncomputable def cD (P c₀ C₃ : ℝ) : ℝ := 3 * (1 + 5 * C₃) ^ 3 * (6561 * (2 + 1 / c₀) * P ^ 2)

lemma sec_both (w : V → ℝ≥0) (x : V) (T : Finset V) : ∑ u ∈ T, ∑ v ∈ T, sec K Q w x u v
    = 2 * ∑ u ∈ T, ∑ v ∈ T, GG K Q x u * GG K Q u v * hh K Q univ w v / hh K Q univ w x := by
  have h : ∑ u ∈ T, ∑ v ∈ T, GG K Q x v * GG K Q v u * hh K Q univ w u / hh K Q univ w x
      = ∑ u ∈ T, ∑ v ∈ T, GG K Q x u * GG K Q u v * hh K Q univ w v / hh K Q univ w x := sum_comm
  unfold sec
  simp only [ENNReal.add_div, sum_add_distrib]
  rw [h, two_mul]

lemma diag_num {h e c : ℝ} (hh : 0 ≤ h) (he : 0 ≤ e) (hc : 2 * e * h ^ 3 = c) {A B : ℝ≥0∞}
    (H : B ≤ ENNReal.ofReal h * (ENNReal.ofReal e * (ENNReal.ofReal h * A)) * (ENNReal.ofReal h * A)) :
    2 * B ≤ ENNReal.ofReal c * (A * A) := by
  refine (mul_le_mul_right H 2).trans_eq ?_
  rw [← hc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow hh, ENNReal.ofReal_ofNat]
  ring

set_option maxHeartbeats 1000000 in
/-- **Two sites in one annulus.** -/
lemma Scal.diag (S : Scal K Q p G₀ L P c₀ C₃ η N 𝒦 w x) {k : ℕ} (hk : k ∈ 𝒦) :
    ∑ u ∈ Ann p k, ∑ v ∈ Ann p k, sec K Q w x u v
      ≤ ENNReal.ofReal (cD P c₀ C₃) * ((∑ u ∈ Ann p k, aw K Q w x u) * ∑ v ∈ Ann p k, aw K Q w x v) := by
  have hN := S.hk k hk
  have hL := S.hL
  have hP := S.hP
  have hc := S.hc
  have hC := S.hC
  have hx := S.hx k hk
  have h0 := S.close.η0
  have h1 := S.close.η1
  have g := S.gpos hk
  have ht : hh K Q univ w x ≠ ∞ := hi_ne_top K Q (fun _ : Unit => w) () x
  set H : ℝ≥0∞ := ENNReal.ofReal (1 + 5 * C₃) with hH
  set A := ∑ u ∈ Ann p k, aw K Q w x u with hA
  set T := ∑ u ∈ Ann p k, GG K Q x u with hT
  -- `T ≤ H A`
  have t1 : T ≤ H * A := by
    rw [hT, hA, mul_sum]
    refine sum_le_sum fun u hu => ?_
    have f := (S.farC hk hu).2
    calc GG K Q x u = GG K Q x u * (hh K Q univ w x * (hh K Q univ w x)⁻¹) := by rw [ENNReal.mul_inv_cancel S.h0 ht, mul_one]
      _ ≤ GG K Q x u * ((H * hh K Q univ w u) * (hh K Q univ w x)⁻¹) := mul_le_mul_right (mul_le_mul_left f _) _
      _ = _ := by unfold aw; rw [div_eq_mul_inv]; ring
  -- a lower bound on `T`
  have t2 : ENNReal.ofReal ((2 ^ k : ℝ) ^ 4 * G₀ (ek k)) ≤ ENNReal.ofReal P * T := by
    have low : ∀ u ∈ Ann p k, ENNReal.ofReal (1 / 2 * G₀ (ek k)) ≤ ENNReal.ofReal P * GG K Q x u := fun u hu => by
      have hu := mem_Ann.1 hu
      have d5 := nrm_sub_le (p x) (p u)
      have d6 := le_nrm_sub (p u) (p x)
      rw [nrm_sub_comm] at d6
      have a2 := (S.reg k hk).P1 (ek k) (p x - p u) (by rw [nrm_ek]; omega) (by rw [nrm_ek]; omega) (by omega) (by omega)
      obtain ⟨g1, _, l2⟩ := S.close.two (x := x) (y := u) (by omega) (by omega)
      refine le_trans ?_ (mul_le_mul_right l2 _)
      rw [← ENNReal.ofReal_mul hP]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ P * G₀ (p x - p u) := by positivity
      nlinarith
    have := card_nsmul_le_sum (Ann p k) _ _ low
    rw [← mul_sum, nsmul_eq_mul] at this
    refine le_trans ?_ this
    have c : (2 * (2 ^ k : ℝ) ^ 4) ≤ (Ann p k).card := by exact_mod_cast S.ann_card hk
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  -- the inner sum
  have t3 : ∀ u ∈ Ann p k, ∑ v ∈ Ann p k, GG K Q u v ≤ ENNReal.ofReal (3 / 2 * chiB G₀ (4 * 2 ^ k)) := fun u hu => by
    have hu := mem_Ann.1 hu
    have b1 : ∀ v ∈ Ann p k, GG K Q u v ≤ ENNReal.ofReal (3 / 2 * G₀ (p u - p v)) := fun v hv => by
      have hv := mem_Ann.1 hv
      obtain ⟨g1, u1, _⟩ := S.close.two (x := u) (y := v) (by omega) (by omega)
      exact u1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) g1.le))
    have b2 : ∀ z ∈ zb (4 * 2 ^ k), 0 ≤ G₀ z := fun z hz => (S.pos (by have := mem_zb.1 hz; omega)).le
    have inj : Set.InjOn (fun v => p u - p v) (Ann p k : Set V) := fun v _ v' _ e => S.inj (sub_right_injective e)
    have sub : (Ann p k).image (fun v => p u - p v) ⊆ zb (4 * 2 ^ k) := fun z hz => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
      have hv := mem_Ann.1 hv
      exact mem_zb.2 ((nrm_sub_le _ _).trans (by omega))
    refine (sum_le_sum b1).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun v hv => mul_nonneg (by norm_num) (b2 _ (sub (mem_image_of_mem _ hv)))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← sum_image (f := G₀) (g := fun v => p u - p v) inj]
    exact sum_le_sum_of_subset_of_nonneg sub fun z hz _ => b2 z hz
  -- the constant
  set c1 : ℝ := 6561 * (2 + 1 / c₀) * P with hc1
  have t4 : ENNReal.ofReal (3 / 2 * chiB G₀ (4 * 2 ^ k)) ≤ ENNReal.ofReal (3 / 2 * (c1 * P)) * T := by
    calc _ ≤ ENNReal.ofReal (3 / 2 * c1 * ((2 ^ k : ℝ) ^ 4 * G₀ (ek k))) :=
          ENNReal.ofReal_le_ofReal (by have := S.chi_le hk; rw [← hc1] at this; linarith)
      _ = ENNReal.ofReal (3 / 2 * c1) * ENNReal.ofReal ((2 ^ k : ℝ) ^ 4 * G₀ (ek k)) := ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (3 / 2 * c1) * (ENNReal.ofReal P * T) := mul_le_mul_right t2 _
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  -- one of the two terms
  have half : ∑ u ∈ Ann p k, ∑ v ∈ Ann p k, GG K Q x u * GG K Q u v * hh K Q univ w v / hh K Q univ w x
      ≤ H * (ENNReal.ofReal (3 / 2 * (c1 * P)) * T) * T := by
    calc _ ≤ ∑ u ∈ Ann p k, ∑ v ∈ Ann p k, H * (GG K Q x u * GG K Q u v) := by
          refine sum_le_sum fun u _ => sum_le_sum fun v hv => ENNReal.div_le_of_le_mul ?_
          exact (mul_le_mul_right (S.farC hk hv).1 _).trans_eq (by ring)
      _ = H * ∑ u ∈ Ann p k, GG K Q x u * ∑ v ∈ Ann p k, GG K Q u v := by simp only [mul_sum]
      _ ≤ H * ∑ u ∈ Ann p k, GG K Q x u * (ENNReal.ofReal (3 / 2 * (c1 * P)) * T) :=
          mul_le_mul_right (sum_le_sum fun u hu => mul_le_mul_right ((t3 u hu).trans t4) _) _
      _ = _ := by rw [← sum_mul]; ring
  have both := sec_both (K := K) (Q := Q) w x (Ann p k)
  rw [both]
  exact diag_num (by positivity) (by positivity) (by rw [hc1]; unfold cD; ring) (half.trans
    (mul_le_mul' (mul_le_mul_right (mul_le_mul_right t1 _) _) t1))

/-! ## The sum over scales -/

lemma sec_symm (w : V → ℝ≥0) (x u v : V) : sec K Q w x u v = sec K Q w x v u := by unfold sec; rw [add_comm]

lemma cw_app (𝒦 : Finset ℕ) (w : V → ℝ≥0) (x : V) (φ : V → ℝ≥0∞) :
    ∑ u, cw K Q p 𝒦 w x u * φ u
      = ∑ k ∈ 𝒦, ((𝒦.card : ℝ≥0∞)⁻¹ * (∑ v ∈ Ann p k, aw K Q w x v)⁻¹) * ∑ u ∈ Ann p k, φ u := by
  classical
  unfold cw
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, ← mul_sum]

lemma second_sum (hK : Exch K) (w : V → ℝ≥0) (x : V) (c : V → ℝ≥0∞) :
    Eav K Q univ w x (fun a n n' => N1 K Q c x a n n' ^ 2) ≤ ∑ u, c u * ∑ v, c v * sec K Q w x u v := by
  have e : (fun a n n' => N1 K Q c x a n n' ^ 2)
      = fun a n n' => ∑ u, c u * ∑ v, c v * (II Q x u a n n' * II Q x v a n n') := by
    funext a n n'
    unfold N1
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by ring
  rw [e, Eav_sum K Q univ w univ c x fun u a n n' => ∑ v, c v * (II Q x u a n n' * II Q x v a n n')]
  refine sum_le_sum fun u _ => mul_le_mul_right ?_ _
  rw [Eav_sum K Q univ w univ c x fun v a n n' => II Q x u a n n' * II Q x v a n n']
  exact sum_le_sum fun v _ => mul_le_mul_right (second_I Q univ w hK x u v) _

lemma Scal.A_ne (S : Scal K Q p G₀ L P c₀ C₃ η N 𝒦 w x) {k : ℕ} (hk : k ∈ 𝒦) :
    ∑ v ∈ Ann p k, aw K Q w x v ≠ 0 ∧ ∑ v ∈ Ann p k, aw K Q w x v ≠ ∞ := by
  have hN := S.hk k hk
  have hL := S.hL
  have hx := S.hx k hk
  have fin : ∀ v, hh K Q univ w v ≠ ∞ := fun v => hi_ne_top K Q (fun _ : Unit => w) () v
  constructor
  · obtain ⟨v, hv⟩ := S.sur (ek k) (by rw [nrm_ek]; omega)
    have l1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hvn : nrm (p v) = 2 ^ k := by rw [hv, nrm_ek]
    have hvA : v ∈ Ann p k := mem_Ann.2 (by rw [hvn]; omega)
    refine fun h => absurd (sum_eq_zero_iff.1 h v hvA) (ENNReal.div_ne_zero.2 ⟨mul_ne_zero (fun g => ?_) (fun g => ?_), fin x⟩)
    · obtain ⟨g1, _, l2⟩ := S.close.two (x := x) (y := v) (by omega) (by omega)
      rw [g] at l2
      have := S.close.η1
      exact absurd (ENNReal.ofReal_pos.2 (mul_pos (by linarith) g1)) (not_lt.2 l2)
    · have := (S.farC hk hvA).2
      rw [g, mul_zero] at this
      exact S.h0 (nonpos_iff_eq_zero.1 this)
  · exact ENNReal.sum_ne_top.2 fun v _ => ENNReal.div_ne_top (ENNReal.mul_ne_top (GG_ne_top K Q _ _) (fin v)) S.h0

/-- The bound for two annuli, in any order. -/
noncomputable def bTwo (G₀ : Z4 → ℝ) (P c₀ C₃ η : ℝ) (k l : ℕ) : ℝ :=
  if k < l then bOff G₀ P C₃ η k l else if l < k then bOff G₀ P C₃ η l k else cD P c₀ C₃

lemma Scal.two_ann (S : Scal K Q p G₀ L P c₀ C₃ η N 𝒦 w x) {k l : ℕ} (hk : k ∈ 𝒦) (hl : l ∈ 𝒦) :
    ∑ u ∈ Ann p k, ∑ v ∈ Ann p l, sec K Q w x u v ≤ ENNReal.ofReal (bTwo G₀ P c₀ C₃ η k l)
      * ((∑ u ∈ Ann p k, aw K Q w x u) * ∑ v ∈ Ann p l, aw K Q w x v) := by
  unfold bTwo
  rcases lt_trichotomy k l with h | h | h
  · rw [ite_eq_left h, sum_mul_sum, mul_sum]
    refine sum_le_sum fun u hu => ?_
    rw [mul_sum]
    exact sum_le_sum fun v hv => S.off hk hl h hu hv
  · subst h
    rw [ite_eq_right (lt_irrefl k), ite_eq_right (lt_irrefl k)]
    exact S.diag hk
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, sum_mul_sum, mul_sum]
    refine sum_le_sum fun u hu => ?_
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [sec_symm]
    exact (S.off hl hk h hv hu).trans_eq (by ring)

/-- The constant of the terms with a factor `1/|𝒦|`. -/
noncomputable def cF (P c₀ C₃ : ℝ) : ℝ := 2 * (cE P C₃ + 3 * P ^ 2 * (1 + 5 * C₃)) + cD P c₀ C₃

lemma Scal.sum_two (S : Scal K Q p G₀ L P c₀ C₃ η N 𝒦 w x) :
    ∑ k ∈ 𝒦, ∑ l ∈ 𝒦, bTwo G₀ P c₀ C₃ η k l
      ≤ (𝒦.card : ℝ) ^ 2 * (1 + cE P C₃ * η) + 𝒦.card * cF P c₀ C₃ := by
  have hP := S.hP
  have hC := S.hC
  have hc := S.hc
  have h0 := S.close.η0
  have E0 : 0 ≤ cE P C₃ := by unfold cE; positivity
  have D0 : 0 ≤ cD P c₀ C₃ := by unfold cD; positivity
  set F : ℝ := 3 * P ^ 2 * (1 + 5 * C₃) with hF
  have F0 : 0 ≤ F := by positivity
  let φ : ℕ → ℕ → ℝ := fun k l => cE P C₃ * ((2 : ℝ) ^ k / 2 ^ l) + F * (G₀ (ek l) / G₀ (ek k))
  -- one column
  have col : ∀ l ∈ 𝒦, ∑ k ∈ 𝒦, (if k < l then φ k l else 0) ≤ cE P C₃ + F := fun l hl => by
    have gl := S.gpos hl
    have dbl : ∀ k ∈ 𝒦, ∀ m ∈ 𝒦, k < m → 2 * (G₀ (ek k))⁻¹ ≤ (G₀ (ek m))⁻¹ := fun k hk m hm h => by
      have gk := S.gpos hk
      have gm := S.gpos hm
      have := (S.reg k hk).P3 (ek k) (ek m) (nrm_ek k).le (by rw [nrm_ek]; push_cast; exact (S.gap k hk m hm h).2)
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ gk gm]; linarith
    have s1 : ∑ k ∈ 𝒦.filter (· < l), (2 : ℝ) ^ k ≤ 2 ^ l := by
      have t : ∀ k m : ℕ, k < m → 2 * (2 : ℝ) ^ k ≤ 2 ^ m := fun k m h => by
        calc 2 * (2 : ℝ) ^ k = 2 ^ (k + 1) := by ring
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) h
      exact sum_double (fun k => (2 : ℝ) ^ k) _ (fun k _ m _ h => t k m h) _ (by positivity)
        fun k hk => ⟨by positivity, t k l (mem_filter.1 hk).2⟩
    have s2 : ∑ k ∈ 𝒦.filter (· < l), (G₀ (ek k))⁻¹ ≤ (G₀ (ek l))⁻¹ :=
      sum_double (fun k => (G₀ (ek k))⁻¹) _ (fun k hk m hm h => dbl k (mem_filter.1 hk).1 m (mem_filter.1 hm).1 h) _
        (inv_nonneg.2 gl.le) fun k hk => ⟨inv_nonneg.2 (S.gpos (mem_filter.1 hk).1).le,
          dbl k (mem_filter.1 hk).1 l hl (mem_filter.1 hk).2⟩
    have pl : (0 : ℝ) < 2 ^ l := by positivity
    rw [← sum_filter]
    calc ∑ k ∈ 𝒦.filter (· < l), φ k l
        = cE P C₃ * ((∑ k ∈ 𝒦.filter (· < l), (2 : ℝ) ^ k) / 2 ^ l)
          + F * (G₀ (ek l) * ∑ k ∈ 𝒦.filter (· < l), (G₀ (ek k))⁻¹) := by
          rw [sum_div, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun k _ => by simp only [φ, div_eq_mul_inv]
      _ ≤ cE P C₃ * 1 + F * 1 := by
          refine add_le_add (mul_le_mul_of_nonneg_left ((div_le_one pl).2 s1) E0) (mul_le_mul_of_nonneg_left ?_ F0)
          exact (mul_le_mul_of_nonneg_left s2 gl.le).trans_eq (mul_inv_cancel₀ gl.ne')
      _ = _ := by ring
  have e : ∀ k l, bTwo G₀ P c₀ C₃ η k l ≤ (1 + cE P C₃ * η) + (if k < l then φ k l else 0) + (if l < k then φ l k else 0)
      + (if k = l then cD P c₀ C₃ else 0) := fun k l => by
    have : 0 ≤ cE P C₃ * η := by positivity
    unfold bTwo bOff
    rcases lt_trichotomy k l with h | h | h
    · simp only [h, h.ne, not_lt.2 h.le, ite_true, ite_false, φ]; rw [← hF]; linarith
    · subst h; simp only [lt_irrefl, ite_true, ite_false]; linarith
    · simp only [h, h.ne', not_lt.2 h.le, ite_true, ite_false, φ]; rw [← hF]; linarith
  refine (sum_le_sum fun k _ => sum_le_sum fun l _ => e k l).trans ?_
  simp only [sum_add_distrib]
  have x1 : ∑ k ∈ 𝒦, ∑ l ∈ 𝒦, (if k < l then φ k l else 0) ≤ 𝒦.card * (cE P C₃ + F) := by
    rw [sum_comm, ← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ col
  have x2 : ∑ k ∈ 𝒦, ∑ l ∈ 𝒦, (if l < k then φ l k else 0) ≤ 𝒦.card * (cE P C₃ + F) := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ col
  have x3 : ∑ k ∈ 𝒦, ∑ l ∈ 𝒦, (if k = l then cD P c₀ C₃ else 0) = 𝒦.card * cD P c₀ C₃ := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun k hk => by rw [sum_ite_eq, ite_eq_left hk]
  have x4 : ∑ k ∈ 𝒦, ∑ l ∈ 𝒦, (1 : ℝ) + ∑ k ∈ 𝒦, ∑ l ∈ 𝒦, cE P C₃ * η = (𝒦.card : ℝ) ^ 2 * (1 + cE P C₃ * η) := by
    simp only [sum_const, nsmul_eq_mul]; ring
  rw [x3]
  unfold cF
  rw [← hF]
  linarith

/-- The constant of the variance bound. -/
noncomputable def cVar (P c₀ C₃ c₅ : ℝ) : ℝ := cE P C₃ + cF P c₀ C₃ / c₅

lemma cVar_nonneg {P c₀ C₃ c₅ : ℝ} (h1 : 0 ≤ P) (h2 : 0 < c₀) (h3 : 0 ≤ C₃) (h4 : 0 < c₅) : 0 ≤ cVar P c₀ C₃ c₅ := by
  unfold cVar cF cE cD; positivity

/-- **The variance bound of `lem:N`**: `E[(N-1)²] ≤ C (1/log N + η)`, if `|𝒦| ≥ c₅ log N`. -/
theorem var_N (hK : Exch K) (S : Scal K Q p G₀ L P c₀ C₃ η N 𝒦 w x) {c₅ : ℝ} (h5 : 0 < c₅) (hlog : 0 < Real.log N)
    (hcard : c₅ * Real.log N ≤ 𝒦.card) :
    Eav K Q univ w x (fun a n n' => sqd (N1 K Q (cw K Q p 𝒦 w x) x a n n'))
      ≤ ENNReal.ofReal (cVar P c₀ C₃ c₅ * (1 / Real.log N + η)) := by
  have hP := S.hP
  have hC := S.hC
  have hc := S.hc
  have h0 := S.close.η0
  have E0 : 0 ≤ cE P C₃ := by unfold cE; positivity
  have F0 : 0 ≤ cF P c₀ C₃ := by unfold cF cE cD; positivity
  have m0 : (0 : ℝ) < 𝒦.card := (mul_pos h5 hlog).trans_le hcard
  have hne : 𝒦.Nonempty := card_pos.1 (by exact_mod_cast m0)
  set c := cw K Q p 𝒦 w x with hcw
  have cfin : ∀ u, c u ≠ ∞ := fun u => ENNReal.sum_ne_top.2 fun k hk => by
    split_ifs
    · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (card_pos.2 hne).ne')) (ENNReal.inv_ne_top.2 (S.A_ne hk).1)
    · exact ENNReal.zero_ne_top
  have b0 : ∀ k ∈ 𝒦, ∀ l ∈ 𝒦, 0 ≤ bTwo G₀ P c₀ C₃ η k l := fun k hk l hl => by
    have gk := S.gpos hk
    have gl := S.gpos hl
    unfold bTwo bOff cD
    split_ifs <;> positivity
  -- the second moment
  have m2 : Eav K Q univ w x (fun a n n' => N1 K Q c x a n n' ^ 2) ≤ ENNReal.ofReal (1 + cVar P c₀ C₃ c₅ * (1 / Real.log N + η)) := by
    set m : ℝ≥0∞ := (𝒦.card : ℝ≥0∞)⁻¹ with hm
    calc _ ≤ ∑ u, c u * ∑ v, c v * sec K Q w x u v := second_sum hK w x c
      _ = ∑ k ∈ 𝒦, ∑ l ∈ 𝒦, (m * (∑ v ∈ Ann p k, aw K Q w x v)⁻¹) * ((m * (∑ v ∈ Ann p l, aw K Q w x v)⁻¹)
          * ∑ u ∈ Ann p k, ∑ v ∈ Ann p l, sec K Q w x u v) := by
          rw [cw_app]
          refine sum_congr rfl fun k _ => ?_
          rw [← mul_sum]
          congr 1
          rw [sum_congr rfl fun u _ => cw_app 𝒦 w x (sec K Q w x u), sum_comm]
          exact sum_congr rfl fun l _ => (mul_sum _ _ _).symm
      _ ≤ ∑ k ∈ 𝒦, ∑ l ∈ 𝒦, m ^ 2 * ENNReal.ofReal (bTwo G₀ P c₀ C₃ η k l) := by
          refine sum_le_sum fun k hk => sum_le_sum fun l hl => ?_
          obtain ⟨a1, a2⟩ := S.A_ne hk
          obtain ⟨a3, a4⟩ := S.A_ne hl
          refine (mul_le_mul_right (mul_le_mul_right (S.two_ann hk hl) _) _).trans_eq ?_
          set A := ∑ v ∈ Ann p k, aw K Q w x v
          set A' := ∑ v ∈ Ann p l, aw K Q w x v
          calc _ = m ^ 2 * ENNReal.ofReal (bTwo G₀ P c₀ C₃ η k l) * (A * A⁻¹) * (A' * A'⁻¹) := by ring
            _ = _ := by rw [ENNReal.mul_inv_cancel a1 a2, ENNReal.mul_inv_cancel a3 a4, mul_one, mul_one]
      _ = ENNReal.ofReal (((𝒦.card : ℝ)⁻¹) ^ 2 * ∑ k ∈ 𝒦, ∑ l ∈ 𝒦, bTwo G₀ P c₀ C₃ η k l) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos m0,
            ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun k hk => sum_nonneg fun l hl => b0 k hk l hl, mul_sum]
          refine sum_congr rfl fun k hk => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun l hl => b0 k hk l hl, mul_sum]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left S.sum_two (by positivity)).trans ?_)
          have e : ((𝒦.card : ℝ)⁻¹) ^ 2 * ((𝒦.card : ℝ) ^ 2 * (1 + cE P C₃ * η) + 𝒦.card * cF P c₀ C₃)
              = 1 + cE P C₃ * η + cF P c₀ C₃ / 𝒦.card := by field_simp
          have f : cF P c₀ C₃ / 𝒦.card ≤ cF P c₀ C₃ / c₅ * (1 / Real.log N) := by
            calc _ ≤ cF P c₀ C₃ / (c₅ * Real.log N) := div_le_div_of_nonneg_left F0 (mul_pos h5 hlog) hcard
              _ = _ := by field_simp
          have g1 : 0 ≤ cF P c₀ C₃ / c₅ * η := by positivity
          have g2 : 0 ≤ cE P C₃ * (1 / Real.log N) := by positivity
          rw [e]; unfold cVar; nlinarith
  -- from the second moment to the variance
  have mean : Eav K Q univ w x (fun a n n' => N1 K Q c x a n n') = 1 :=
    mean_one Q hK w x (cw_sum hne (fun k hk => (S.A_ne hk).1) fun k hk => (S.A_ne hk).2)
  have h1 : Eav K Q univ w x (fun a n n' => N1 K Q c x a n n' ^ 2 + 1)
      = Eav K Q univ w x (fun a n n' => sqd (N1 K Q c x a n n') + 2 * N1 K Q c x a n n') := by
    congr 1; funext a n n'
    exact sq_sqd (ENNReal.sum_ne_top.2 fun u _ => ENNReal.mul_ne_top (cfin u) (II_ne_top Q _ _ _ _ _))
  rw [Eav_add, Eav_add, Eav_mulc, Eav_one Q w x S.h0, mean, mul_one] at h1
  replace h1 := h1.trans (show _ = Eav K Q univ w x (fun a n n' => sqd (N1 K Q c x a n n')) + 1 + 1 by
    rw [add_assoc, one_add_one_eq_two])
  have h2 := (ENNReal.add_left_inj ENNReal.one_ne_top).1 h1
  have v0 : 0 ≤ cVar P c₀ C₃ c₅ * (1 / Real.log N + η) :=
    mul_nonneg (cVar_nonneg hP hc hC h5) (by positivity)
  rw [h2, ENNReal.ofReal_add zero_le_one v0, ENNReal.ofReal_one, add_comm] at m2
  exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 m2

/-- For the source averaged over `D`, the hypothesis `far` of `mixing_regular` follows from (H2), with `C₃ = 1`. -/
lemma far_of_H2' {w : V → ℝ≥0} {N : ℕ} (hL : 8 * N ≤ L) (h0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (H2 : ∀ u v, 2 * nrm (p u) ≤ L → 2 * nrm (p v) ≤ L → |(hh K Q univ w u).toReal / (hh K Q univ w v).toReal - 1| ≤ η)
    (u v : V) (hu : nrm (p u) ^ 16 ≤ 2 ^ 16 * N) (hv : nrm (p v) ^ 16 ≤ 2 ^ 16 * N) :
    hh K Q univ w u ≤ ENNReal.ofReal (1 + 1 * ((nrm (p u - p v) : ℝ) / N + η)) * hh K Q univ w v := by
  have rad : ∀ r : ℕ, r ^ 16 ≤ 2 ^ 16 * N → 2 * r ≤ L := fun r h => by
    have h1 : r ^ 16 ≤ (2 * N) ^ 16 := by
      rw [mul_pow]; exact h.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) N))
    have := (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
    omega
  have fu : hh K Q univ w u ≠ ∞ := hi_ne_top K Q (fun _ : Unit => w) () u
  have fv : hh K Q univ w v ≠ ∞ := hi_ne_top K Q (fun _ : Unit => w) () v
  have h := H2 u v (rad _ hu) (rad _ hv)
  have pos : 0 < (hh K Q univ w v).toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun k => ?_
    rw [← k, div_zero, zero_sub, abs_neg, abs_one] at h
    linarith
  have d0 : 0 ≤ (nrm (p u - p v) : ℝ) / N := by positivity
  have h1 : (hh K Q univ w u).toReal ≤ (1 + 1 * ((nrm (p u - p v) : ℝ) / N + η)) * (hh K Q univ w v).toReal := by
    rw [← div_le_iff₀ pos]; linarith [(abs_le.1 h).2]
  rw [← ENNReal.ofReal_toReal fu, ← ENNReal.ofReal_toReal fv, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h1

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {J : ℝ≥0} {C₁ c₂ : ℝ}

open Classical in
/-- **The mixing proposition (`prop:one`), without a hypothesis on the variance.**  As `mixing_conditional`, but `𝒦` is a set of
regular scales, that is with (P1) to (P4), any two of which are far apart (`gap`), and `|𝒦| ≥ c₅ log N`; and `far` is `lem:far`
as in the paper, with `|z| ≥ N` for a single far site `z`. -/
theorem mixing_regular (hK : Exch K) (hN : Near K Q (fun v w => nn (p v) (p w)) J)
    (hp : Function.Injective p) (hV : ∀ z : Z4, 2 * nrm z ≤ L → ∃ v, p v = z)
    (A : Prop4 p K Q J G₀ L η C₁ c₂)
    {n N : ℕ} (hn : 2 ≤ n) (hnN : n ^ 768 ≤ N) (hL : 8 * N ≤ L)
    {wt : ι → V → ℝ≥0} (hw : ∀ i y, wt i y ≠ 0 → N < nrm (p y))
    {x : ι → V} (hx : ∀ i, nrm (p (x i)) ≤ n) (h0 : ∀ i, hh K Q univ (wt i) (x i) ≠ 0)
    {𝒦 : Finset ℕ} (h𝒦 : ∀ k ∈ 𝒦, N ≤ (2 ^ k) ^ 64 ∧ (2 ^ (k + 1)) ^ 16 ≤ N)
    {P c₀ c₅ : ℝ} (hP : 0 ≤ P) (hc₀ : 0 < c₀) (hc₅ : 0 < c₅)
    (reg : ∀ k ∈ 𝒦, Reg G₀ P c₀ k) (gap : ∀ k ∈ 𝒦, ∀ l ∈ 𝒦, k < l → k + 2 ≤ l ∧ P * 2 ^ k < 2 ^ l)
    (hcard : c₅ * Real.log N ≤ 𝒦.card)
    {C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (far : ∀ i u v, nrm (p u) ^ 16 ≤ 2 ^ 16 * N → nrm (p v) ^ 16 ≤ 2 ^ 16 * N →
      hh K Q univ (wt i) u ≤ ENNReal.ofReal (1 + C₃ * ((nrm (p u - p v) : ℝ) / N + η)) * hh K Q univ (wt i) v)
    {E F : Fam V ι κ b → ℝ≥0∞} (hE : JOn (within (bk b (bx p n))) E) (hF : JOn (within (bk b (bx p N)ᶜ)) F)
    (E1 : ∀ n, E n ≤ 1) (F1 : ∀ n, F n ≤ 1) :
    ∑ u : ι → V, del K Q wt (fun i => cw K Q p 𝒦 (wt i) (x i)) x u = 1 ∧
    |(EJ K Q wt x (fun _ n _ => E n * F n)).toReal
      - (∑ u : ι → V, del K Q wt (fun i => cw K Q p 𝒦 (wt i) (x i)) x u
          * (Pxu K Q κ x u E * Puh K Q wt κ u F)).toReal|
      ≤ cstMix C₁ c₂ (1 + 5 * C₃) (cVar P c₀ C₃ c₅) (Fintype.card ι) (Fintype.card (ι ⊕ κ))
        * (1 / √(Real.log N) + √η) := by
  have η0 := A.η0
  have η1 := A.η1
  have n1 : n ≤ N := (Nat.le_self_pow (by norm_num) n).trans hnN
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hne : 𝒦.Nonempty := card_pos.1 (by exact_mod_cast (mul_pos hc₅ hlog).trans_le hcard)
  have big : ∀ {t : ℕ}, t ≤ N → t ≤ 2 ^ 16 * N := fun h => h.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have n16 : n ^ 16 ≤ N := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans hnN
  have xs : ∀ i, nrm (p (x i)) ^ 16 ≤ 2 ^ 16 * N := fun i => big ((Nat.pow_le_pow_left (hx i) 16).trans n16)
  have rad : ∀ r : ℕ, r ^ 16 ≤ 2 ^ 16 * N → r ≤ 2 * N := fun r h => by
    have h1 : r ^ 16 ≤ (2 * N) ^ 16 := by
      rw [mul_pow]; exact h.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) N))
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
  have scal : ∀ i, Scal K Q p G₀ L P c₀ C₃ η N 𝒦 (wt i) (x i) := fun i =>
    { close := A.close
      inj := hp
      sur := hV
      hP := hP
      hc := hc₀
      hC := hC₃
      hL := hL
      hx := fun k hk => by
        have h1 : (n ^ 12) ^ 64 ≤ (2 ^ k) ^ 64 := by rw [← pow_mul]; exact hnN.trans (h𝒦 k hk).1
        have h2 := (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
        calc 2 * nrm (p (x i)) ≤ n * n := Nat.mul_le_mul hn (hx i)
          _ = n ^ 2 := (sq n).symm
          _ ≤ n ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
          _ ≤ _ := h2
      hk := fun k hk => by
        calc 2 * 2 ^ k = 2 ^ (k + 1) := by ring
          _ ≤ (2 ^ (k + 1)) ^ 16 := Nat.le_self_pow (by norm_num) _
          _ ≤ N := (h𝒦 k hk).2
      reg := reg
      gap := gap
      h0 := h0 i
      far := fun k hk u hu => by
        have u16 : nrm (p u) ^ 16 ≤ 2 ^ 16 * N := big ((Nat.pow_le_pow_left (by rw [pow_succ]; omega) 16).trans (h𝒦 k hk).2)
        refine ⟨far i u (x i) u16 (xs i), ?_⟩
        rw [nrm_sub_comm]; exact far i (x i) u (xs i) u16 }
  refine mixing_conditional hK hN hp hV A hn hnN hL hw hx h0 hne h𝒦 (by positivity) (fun i u v hu hv => ?_)
    (cVar_nonneg hP hc₀ hC₃ hc₅) (fun i => var_N hK (scal i) hc₅ hlog hcard) hE hF E1 F1
  refine (far i u v hu hv).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have d : (nrm (p u - p v) : ℝ) / N ≤ 4 := by
    rw [div_le_iff₀ N0]
    have := nrm_sub_le (p u) (p v)
    have := rad _ hu
    have := rad _ hv
    exact_mod_cast (by omega : nrm (p u - p v) ≤ 4 * N)
  nlinarith

end

end DSTriviality.Current
