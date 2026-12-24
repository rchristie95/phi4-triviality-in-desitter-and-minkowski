module

public import DSTriviality.BoxGrow
public import DSTriviality.ReflLow
public import DSTriviality.LowEst
public import DSTriviality.DCPLow

/-!
# Free boxes at the critical coupling

`box_compare`: for `x`, `y` near the centre, `S(x - y) ≤ ⟨φ_x φ_y⟩_{Λ_r} + 9 E/r²`, if `S(v) ≤ E/|v|²` for large `v`.  The box of radius `r` is compared with that of radius `3r + 2` by the
reflection inequality for the eight planes that bound it, and so on.
`first_scale`: at the critical coupling `⟨S_Λ²⟩_Λ/|Λ|` is, for some cube `Λ`, larger than any given multiple of the side.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (Law gV gInf)
open GS (WickLaw LiebLaw)

variable {ρ : Measure ℝ} {J : ℝ≥0}

/-- The box `lo ≤ x ≤ hi`. -/
def IB (lo hi : Z4) : Finset Z4 := Fintype.piFinset fun j => Icc (lo j) (hi j)

lemma mem_IB {lo hi x : Z4} : x ∈ IB lo hi ↔ ∀ j, lo j ≤ x j ∧ x j ≤ hi j := by simp [IB]

/-- One reflection. -/
lemma refl_step (hρ : Law ρ) (hR : ReflLaw ρ) (fin : ∀ x, SS ρ J x ≠ ∞) {n : ℤ} {q : Fin 4 × Bool} {V : Finset Z4} (hV : ∀ x ∈ V, rth n q x ∈ V) {x y : Z4}
    (hx : x ∈ side n q V) (hy : y ∈ side n q V) {e : ℝ} (he : (SS ρ J (x - rth n q y)).toReal ≤ e) : gV ρ (fl J) V x y ≤ gV ρ (fl J) (side n q V) x y + e := by
  refine (hR n q J V hV x hx y hy).trans (add_le_add_right (le_trans ?_ he) _)
  refine (ENNReal.ofReal_le_iff_le_toReal (fin _)).1 ?_
  rw [← gInf_trans hρ]
  exact le_iSup (fun V => ENNReal.ofReal (gV ρ (fl J) V x (rth n q y))) V

/-- Both planes in the direction `i`. -/
lemma two_planes (hρ : Law ρ) (hR : ReflLaw ρ) (fin : ∀ x, SS ρ J x ≠ ∞) {r s : ℕ} (hs : 2 * s ≤ r) {e : ℝ} (he : ∀ v : Z4, r ≤ nrm v → (SS ρ J v).toReal ≤ e) (lo hi : Z4) (i : Fin 4)
    {x y : Z4} (hx : nrm x ≤ s) (hy : nrm y ≤ s) (mx : x ∈ IB (Function.update lo i (-r)) (Function.update hi i r)) (my : y ∈ IB (Function.update lo i (-r)) (Function.update hi i r)) :
    gV ρ (fl J) (IB (Function.update lo i (-(5 * r + 4))) (Function.update hi i (3 * r + 2))) x y ≤ gV ρ (fl J) (IB (Function.update lo i (-r)) (Function.update hi i r)) x y + 2 * e := by
  have mm : ∀ (a b : ℤ) (x : Z4), x ∈ IB (Function.update lo i a) (Function.update hi i b) ↔ (a ≤ x i ∧ x i ≤ b) ∧ ∀ j, j ≠ i → lo j ≤ x j ∧ x j ≤ hi j := fun a b x => by
    rw [mem_IB]
    constructor
    · intro h
      refine ⟨by simpa only [Function.update_self] using h i, fun j hj => ?_⟩
      have := h j; rwa [Function.update_of_ne hj, Function.update_of_ne hj] at this
    · rintro ⟨p, q⟩ j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, Function.update_self]; exact p
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact q j hj
  have rv : ∀ b (z : Z4), rth (r + 1) (i, b) z i = 2 * (sgq (i, b) * (r + 1)) - z i := fun b z => Spin.refl_same _ _ _
  have ro : ∀ b (z : Z4) j, j ≠ i → rth (r + 1) (i, b) z j = z j := fun b z j hj => Spin.refl_other hj _ _
  have xi := (le_nrm x i).trans hx
  have yi := (le_nrm y i).trans hy
  have far : ∀ b, (SS ρ J (x - rth (r + 1) (i, b) y)).toReal ≤ e := fun b => he _ (by
    refine le_trans ?_ (le_nrm _ i)
    rw [Pi.sub_apply, rv]
    cases b <;> simp only [sgq, ite_true, Bool.false_eq_true, ite_false] <;> omega)
  have s1 : side (r + 1) (i, false) (IB (Function.update lo i (-(5 * r + 4))) (Function.update hi i (3 * r + 2))) = IB (Function.update lo i (-r)) (Function.update hi i (3 * r + 2)) := by
    ext z
    rw [side, mem_filter, mm, mm]
    simp only [ht, sgq, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨by omega, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨by omega, b⟩, by omega⟩
  have s2 : side (r + 1) (i, true) (IB (Function.update lo i (-r)) (Function.update hi i (3 * r + 2))) = IB (Function.update lo i (-r)) (Function.update hi i r) := by
    ext z
    rw [side, mem_filter, mm, mm]
    simp only [ht, sgq, ite_true]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨by omega, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨by omega, b⟩, by omega⟩
  have up1 : ∀ {z}, z ∈ IB (Function.update lo i (-r)) (Function.update hi i r) → z ∈ IB (Function.update lo i (-r)) (Function.update hi i (3 * r + 2)) := fun {z} hz => by
    rw [mm] at hz ⊢; exact ⟨by omega, hz.2⟩
  have a := refl_step hρ hR fin (n := r + 1) (q := (i, false)) (V := IB (Function.update lo i (-(5 * r + 4))) (Function.update hi i (3 * r + 2))) (fun z hz => by
      rw [mm] at hz ⊢
      refine ⟨by rw [rv]; simp only [sgq, Bool.false_eq_true, ite_false]; omega, fun j hj => by rw [ro _ _ _ hj]; exact hz.2 j hj⟩) (x := x) (y := y) (by rw [s1]; exact up1 mx) (by rw [s1]; exact up1 my) (far false)
  have b := refl_step hρ hR fin (n := r + 1) (q := (i, true)) (V := IB (Function.update lo i (-r)) (Function.update hi i (3 * r + 2))) (fun z hz => by
      rw [mm] at hz ⊢
      refine ⟨by rw [rv]; simp only [sgq, ite_true]; omega, fun j hj => by rw [ro _ _ _ hj]; exact hz.2 j hj⟩) (x := x) (y := y) (by rw [s2]; exact mx) (by rw [s2]; exact my) (far true)
  rw [s1] at a
  rw [s2] at b
  linarith

/-- The box of radius `r` and that of radius `3r + 2`. -/
lemma box_three (hρ : Law ρ) (hR : ReflLaw ρ) (fin : ∀ x, SS ρ J x ≠ ∞) {r s : ℕ} (hs : 2 * s ≤ r) {e : ℝ} (he : ∀ v : Z4, r ≤ nrm v → (SS ρ J v).toReal ≤ e)
    {x y : Z4} (hx : nrm x ≤ s) (hy : nrm y ≤ s) : gV ρ (fl J) (zb (3 * r + 2)) x y ≤ gV ρ (fl J) (zb r) x y + 8 * e := by
  let L : ℕ → Z4 := fun k j => if j.1 < k then -(r : ℤ) else -(5 * r + 4)
  let U : ℕ → Z4 := fun k j => if j.1 < k then (r : ℤ) else 3 * r + 2
  have bd : ∀ z : Z4, nrm z ≤ s → ∀ j, -(r : ℤ) ≤ z j ∧ z j ≤ r := fun z hz j => by have := (le_nrm z j).trans hz; omega
  have st : ∀ k : Fin 4, gV ρ (fl J) (IB (L k) (U k)) x y ≤ gV ρ (fl J) (IB (L (k + 1 : ℕ)) (U (k + 1 : ℕ))) x y + 2 * e := fun k => by
    have e1 : L k = Function.update (L k) k (-(5 * r + 4)) := by
      ext j; by_cases h : j = k
      · subst h; rw [Function.update_self]; simp [L]
      · rw [Function.update_of_ne h]
    have e2 : U k = Function.update (U k) k (3 * r + 2) := by
      ext j; by_cases h : j = k
      · subst h; rw [Function.update_self]; simp [U]
      · rw [Function.update_of_ne h]
    have e3 : L (k + 1 : ℕ) = Function.update (L k) k (-r) := by
      ext j; by_cases h : j = k
      · subst h; rw [Function.update_self]; simp [L]
      · rw [Function.update_of_ne h]
        have : j.1 ≠ k.1 := fun q => h (Fin.ext q)
        have : j.1 < k.1 + 1 ↔ j.1 < k.1 := by omega
        simp only [L, this]
    have e4 : U (k + 1 : ℕ) = Function.update (U k) k r := by
      ext j; by_cases h : j = k
      · subst h; rw [Function.update_self]; simp [U]
      · rw [Function.update_of_ne h]
        have : j.1 ≠ k.1 := fun q => h (Fin.ext q)
        have : j.1 < k.1 + 1 ↔ j.1 < k.1 := by omega
        simp only [U, this]
    have ins : ∀ z : Z4, nrm z ≤ s → z ∈ IB (L (k + 1 : ℕ)) (U (k + 1 : ℕ)) := fun z hz => mem_IB.2 fun j => by
      have := bd z hz j
      simp only [L, U]; split_ifs <;> omega
    have := two_planes hρ hR fin hs he (L k) (U k) k hx hy (by rw [← e3, ← e4]; exact ins x hx) (by rw [← e3, ← e4]; exact ins y hy)
    rwa [← e1, ← e2, ← e3, ← e4] at this
  have h0 := st 0
  have h1 := st 1
  have h2 := st 2
  have h3 := st 3
  have f0 : zb (3 * r + 2) ⊆ IB (L 0) (U 0) := fun z hz => mem_IB.2 fun j => by
    have := (le_nrm z j).trans (mem_zb.1 hz)
    simp only [L, U, Nat.not_lt_zero, ite_false]; omega
  have f4 : IB (L 4) (U 4) = zb r := by
    ext z
    rw [mem_IB, mem_zb, nrm_le]
    refine forall_congr' fun j => ?_
    have := j.2
    simp only [L, U, this, ite_true]; omega
  have g := Spin.gV_mono hρ (K := fl J) fl_nonneg f0 x y
  change gV ρ (fl J) (IB (L 0) (U 0)) x y ≤ gV ρ (fl J) (IB (L 1) (U 1)) x y + 2 * e at h0
  change gV ρ (fl J) (IB (L 1) (U 1)) x y ≤ gV ρ (fl J) (IB (L 2) (U 2)) x y + 2 * e at h1
  change gV ρ (fl J) (IB (L 2) (U 2)) x y ≤ gV ρ (fl J) (IB (L 3) (U 3)) x y + 2 * e at h2
  change gV ρ (fl J) (IB (L 3) (U 3)) x y ≤ gV ρ (fl J) (IB (L 4) (U 4)) x y + 2 * e at h3
  rw [f4] at h3
  linarith

/-- **A free box and the whole lattice.** -/
theorem box_compare (hρ : Law ρ) (hR : ReflLaw ρ) (fin : ∀ x, SS ρ J x ≠ ∞) {r s : ℕ} (r1 : 1 ≤ r) (hs : 2 * s ≤ r) {E : ℝ} (E0 : 0 ≤ E)
    (he : ∀ v : Z4, r ≤ nrm v → (SS ρ J v).toReal ≤ E / (nrm v : ℝ) ^ 2) {x y : Z4} (hx : nrm x ≤ s) (hy : nrm y ≤ s) :
    (SS ρ J (x - y)).toReal ≤ gV ρ (fl J) (zb r) x y + 9 * E / (r : ℝ) ^ 2 := by
  have key : ∀ k r : ℕ, 1 ≤ r → 2 * s ≤ r → (∀ v : Z4, r ≤ nrm v → (SS ρ J v).toReal ≤ E / (nrm v : ℝ) ^ 2) → gV ρ (fl J) (zb (r + k)) x y ≤ gV ρ (fl J) (zb r) x y + 9 * E / (r : ℝ) ^ 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro r r1 hs he
      have r0 : (0 : ℝ) < r := by exact_mod_cast r1
      have b := box_three hρ hR fin hs (e := E / (r : ℝ) ^ 2) (fun v hv => (he v hv).trans (by gcongr)) hx hy
      by_cases c : k ≤ 2 * r + 2
      · refine (Spin.gV_mono hρ fl_nonneg (fun z hz => mem_zb.2 ((mem_zb.1 hz).trans (by omega))) x y).trans (b.trans ?_)
        have : 0 ≤ E / (r : ℝ) ^ 2 := by positivity
        rw [mul_div_assoc]; linarith
      · have q := ih (k - (2 * r + 2)) (by omega) (3 * r + 2) (by omega) (by omega) fun v hv => he v (by omega)
        rw [show 3 * r + 2 + (k - (2 * r + 2)) = r + k by omega] at q
        have : 9 * E / ((3 * r + 2 : ℕ) : ℝ) ^ 2 ≤ E / (r : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          have : (9 : ℝ) * r ^ 2 ≤ (3 * r + 2) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left this E0]
        rw [mul_div_assoc] at this ⊢
        rw [mul_div_assoc] at q
        linarith
  set B := gV ρ (fl J) (zb r) x y + 9 * E / (r : ℝ) ^ 2
  have B0 : 0 ≤ B := add_nonneg (Spin.gV_nonneg hρ fl_nonneg _ _ _) (by positivity)
  refine ENNReal.toReal_le_of_le_ofReal B0 ?_
  rw [← gInf_trans hρ]
  refine iSup_le fun V => ENNReal.ofReal_le_ofReal ?_
  refine le_trans ?_ (key (V.sup nrm) r r1 hs he)
  exact Spin.gV_mono hρ fl_nonneg (fun z hz => mem_zb.2 ((le_sup hz).trans (Nat.le_add_left _ _))) x y

end DSTriviality.Flat
