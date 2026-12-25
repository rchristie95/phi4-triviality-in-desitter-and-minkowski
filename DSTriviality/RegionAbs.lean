module

public import DSTriviality.RegionStep
public import DSTriviality.WalkPerturb

/-!
# A light field in a part of a region and in the whole region

`J` is the critical coupling in the whole region, `K = J + A m` the coupling of the light field, and `P` the part.  `K0` is `K` in `P` alone, and `K1` is `K` without the couplings between `P` and the rest, whose sum is at most `β`.
`Rg.main`: if `β (1 + T)` is small, `T = ⟨(∑_P m φ)²⟩` in `P` alone, then `⟨cos⟩`, `⟨sin⟩`, `⟨exp⟩` of linear functions on `P` change by at most the factor `exp (C β (1 + T)²)`, and the field outside of `P` is small.
Only `∑ m G₀^{3/2} ≤ S` is used of the critical propagator, so no logarithm of the size of the region occurs.
-/

@[expose] public section

open MeasureTheory Filter Topology Real

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Src (lin)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `R` in the bounds. -/
def RR (S V : ℝ) : ℝ := 2 * (S + V) + 6 * (6 * S + 1) ^ 2

/-- A light field in a region with a part `P`. -/
structure Rg (lam b m : ι → ℝ) (J : Matrix ι ι ℝ) (P : ι → Prop) [DecidablePred P] (A Q V v β : ℝ) : Prop where
  hl : ∀ i, 0 < lam i
  m0 : ∀ i, 0 ≤ m i
  hJ : EntryNonneg J
  sJ : J.IsSymm
  A0 : 0 ≤ A
  /-- `ζ` is a constant of the propagator, `Q` the bound for the solutions of `g ≤ G₀ m + A G₀ g`. -/
  hS : ∃ ζ D S : ℝ, 0 < ζ ∧ ζ ≤ D ∧ 1 ≤ D ∧ 0 ≤ S ∧ ζ * A ≤ 3 ∧ (∀ x, ∑ z, m z * √(S2 lam b J x z / ζ) ^ 3 ≤ S) ∧ D * RR S V ≤ Q
  hV : ∑ z, m z ≤ V
  hv : ∑ z, (if P z then 0 else m z) ≤ v
  small : 4 * Q * v ≤ 1
  hβ : ∑ z, ∑ z', (if P z ↔ P z' then 0 else J z z') ≤ β

namespace Rg

variable {lam b m : ι → ℝ} {J : Matrix ι ι ℝ} {P : ι → Prop} [DecidablePred P] {A Q V v β : ℝ}

/-- The couplings, with a factor `s` between `P` and the rest. -/
def Ms (m : ι → ℝ) (J : Matrix ι ι ℝ) (P : ι → Prop) [DecidablePred P] (A s : ℝ) : Matrix ι ι ℝ := (Matrix.of fun x y => if P x ↔ P y then J x y else s * J x y) + Matrix.diagonal fun x => A * m x
/-- The couplings between `P` and the rest. -/
def Bc (J : Matrix ι ι ℝ) (P : ι → Prop) [DecidablePred P] : Matrix ι ι ℝ := Matrix.of fun x y => if P x ↔ P y then 0 else J x y
/-- The couplings in `P`. -/
def K0 (m : ι → ℝ) (J : Matrix ι ι ℝ) (P : ι → Prop) [DecidablePred P] (A : ℝ) : Matrix ι ι ℝ := Matrix.of fun x y => if P x ∧ P y then (J + Matrix.diagonal fun x => A * m x) x y else 0
/-- The couplings in the rest. -/
def Br (m : ι → ℝ) (J : Matrix ι ι ℝ) (P : ι → Prop) [DecidablePred P] (A : ℝ) : Matrix ι ι ℝ := Matrix.of fun x y => if ¬ P x ∧ ¬ P y then (J + Matrix.diagonal fun x => A * m x) x y else 0
/-- The weights in `P`. -/
def mP (m : ι → ℝ) (P : ι → Prop) [DecidablePred P] (x : ι) : ℝ := if P x then m x else 0

lemma Ms_line (s : ℝ) : Ms m J P A 0 + s • Bc J P = Ms m J P A s := by
  ext x y
  simp only [Ms, Bc, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> ring

lemma Ms_one : Ms m J P A 1 = J + Matrix.diagonal fun x => A * m x := by
  ext x y
  simp only [Ms, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> ring

lemma K0_Br : K0 m J P A + Br m J P A = Ms m J P A 0 := by
  ext x y
  simp only [K0, Br, Ms, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hx : P x <;> by_cases hy : P y
  · simp [hx, hy]
  · have : x ≠ y := fun h => hy (h ▸ hx)
    simp [hx, hy, this]
  · have : x ≠ y := fun h => hx (h ▸ hy)
    simp [hx, hy, this]
  · simp [hx, hy]

variable (H : Rg lam b m J P A Q V v β)
include H

lemma dn : EntryNonneg (J + Matrix.diagonal fun x => A * m x) := fun x y => by
  rw [Matrix.add_apply, Matrix.diagonal_apply]
  refine add_nonneg (H.hJ x y) ?_
  split_ifs; exacts [mul_nonneg H.A0 (H.m0 x), le_rfl]

lemma K0_nn : EntryNonneg (K0 m J P A) := fun x y => by unfold K0; rw [Matrix.of_apply]; split_ifs; exacts [H.dn x y, le_rfl]
lemma Br_nn : EntryNonneg (Br m J P A) := fun x y => by unfold Br; rw [Matrix.of_apply]; split_ifs; exacts [H.dn x y, le_rfl]
lemma Bc_nn : EntryNonneg (Bc J P) := fun x y => by unfold Bc; rw [Matrix.of_apply]; split_ifs; exacts [le_rfl, H.hJ x y]
lemma V0 : 0 ≤ V := (Finset.sum_nonneg fun z _ => H.m0 z).trans H.hV
lemma R0 : 0 ≤ Q := by
  obtain ⟨ζ, D, S, z0, zD, D1, S0, -, -, h⟩ := H.hS
  have := H.V0
  refine le_trans ?_ h
  unfold RR; positivity
lemma v0 : 0 ≤ v := le_trans (Finset.sum_nonneg fun z _ => by split_ifs; exacts [le_rfl, H.m0 z]) H.hv
lemma β0 : 0 ≤ β := le_trans (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ => by split_ifs; exacts [le_rfl, H.hJ z z']) H.hβ
lemma mP0 (x : ι) : 0 ≤ mP m P x := by unfold mP; split_ifs; exacts [H.m0 x, le_rfl]
lemma mPm (x : ι) : mP m P x ≤ m x := by unfold mP; split_ifs; exacts [le_rfl, H.m0 x]

lemma Ms_nn {s : ℝ} (s0 : 0 ≤ s) : EntryNonneg (Ms m J P A s) := by
  rw [← Ms_line]
  refine line_nn H.hl (fun x y => ?_) H.Bc_nn s0
  rw [← K0_Br]; exact add_nonneg (H.K0_nn x y) (H.Br_nn x y)

/-- The mean field, for all strengths of the coupling to the rest. -/
lemma mf_le {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (z : ι) : mf lam b (Ms m J P A s) m z ≤ Q * (1 + avg lam b (Ms m J P A s) fun φ => lin m φ ^ 2) := by
  have hM : EntryNonneg (Matrix.of fun x y => if P x ↔ P y then J x y else s * J x y) := fun x y => by
    rw [Matrix.of_apply]; split_ifs; exacts [H.hJ x y, mul_nonneg s0 (H.hJ x y)]
  have sM : (Matrix.of fun x y => if P x ↔ P y then J x y else s * J x y).IsSymm := by
    ext x y
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
    simp only [H.sJ.apply x y, iff_comm (a := P y)]
  have le : ∀ x y, (Matrix.of fun x y => if P x ↔ P y then J x y else s * J x y) x y ≤ J x y := fun x y => by
    rw [Matrix.of_apply]; split_ifs
    · exact le_rfl
    · have := mul_le_mul_of_nonneg_right s1 (H.hJ x y); linarith
  have dv : EntryNonneg (Matrix.diagonal fun x => A * m x) := fun x y => by
    rw [Matrix.diagonal_apply]; split_ifs; exacts [mul_nonneg H.A0 (H.m0 x), le_rfl]
  have p := S2_nonneg (b := b) H.hl H.hJ
  have q := S2_nonneg (b := b) H.hl (H.Ms_nn s0)
  have gn := mf_nn (b := b) H.hl (H.Ms_nn s0) H.m0
  suffices hg : ∀ x, mf lam b (Ms m J P A s) m x ≤ ∑ z, m z * S2 lam b J x z + A * ∑ z, m z * (S2 lam b J x z * mf lam b (Ms m J P A s) m z) by
    obtain ⟨ζ, D, S, z0, zD, D1, S0, zA, hS, hQ⟩ := H.hS
    have V0 := H.V0
    have h := sup_g H.m0 (fun x y => div_nonneg (p x y) z0.le) S0 hS H.hV (mul_nonneg z0.le H.A0) zA (g := fun x => mf lam b (Ms m J P A s) m x / ζ) (fun x => div_nonneg (gn x) z0.le) (fun x => by
      have e : ∑ z, m z * (S2 lam b J x z / ζ) + ζ * A * ∑ z, m z * (S2 lam b J x z / ζ * (mf lam b (Ms m J P A s) m z / ζ)) = (∑ z, m z * S2 lam b J x z + A * ∑ z, m z * (S2 lam b J x z * mf lam b (Ms m J P A s) m z)) / ζ := by
        have e1 : ∑ z, m z * (S2 lam b J x z / ζ) = (∑ z, m z * S2 lam b J x z) / ζ := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
        have e2 : ∑ z, m z * (S2 lam b J x z / ζ * (mf lam b (Ms m J P A s) m z / ζ)) = (∑ z, m z * (S2 lam b J x z * mf lam b (Ms m J P A s) m z)) / ζ / ζ := by rw [Finset.sum_div, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [e1, e2]; field_simp
      rw [e]; exact div_le_div_of_nonneg_right (hg x) z0.le) z
    change _ ≤ RR S V * _ at h
    have e3 : ∑ z, m z * (mf lam b (Ms m J P A s) m z / ζ) = (∑ z, m z * mf lam b (Ms m J P A s) m z) / ζ := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e3, div_le_iff₀ z0] at h
    rw [sq_sum H.hl]
    have T0 : 0 ≤ ∑ z, m z * mf lam b (Ms m J P A s) m z := Finset.sum_nonneg fun z _ => mul_nonneg (H.m0 z) (gn z)
    have r0 : 0 ≤ RR S V := by unfold RR; positivity
    set T := ∑ z, m z * mf lam b (Ms m J P A s) m z with hT
    calc _ ≤ RR S V * (1 + T / ζ) * ζ := h
      _ = RR S V * (ζ + T) := by field_simp
      _ ≤ RR S V * (D * (1 + T)) := mul_le_mul_of_nonneg_left (by nlinarith) r0
      _ = D * RR S V * (1 + T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hQ (by linarith)
  intro x
  · have sl : ∀ y, S2 lam b (Ms m J P A s) x y ≤ S2 lam b J x y + A * ∑ z, m z * (S2 lam b J x z * S2 lam b (Ms m J P A s) z y) := fun y => by
      have w := walk_SL H.hl hM sM dv (Matrix.isSymm_diagonal _) b x y
      refine w.trans (add_le_add (S2_mono H.hl hM le x y) ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [Finset.sum_eq_single z (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj]; ring) (by simp), Matrix.diagonal_apply_eq]
      have := mul_le_mul_of_nonneg_right (S2_mono (b := b) H.hl hM le x z) (mul_nonneg (mul_nonneg H.A0 (H.m0 z)) (q z y))
      change _ * _ * S2 lam b (Ms m J P A s) z y ≤ _
      linarith
    unfold mf
    calc _ ≤ ∑ y, (S2 lam b J x y + A * ∑ z, m z * (S2 lam b J x z * S2 lam b (Ms m J P A s) z y)) * m y := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (sl y) (H.m0 y)
      _ = _ := by
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        · simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The second moment in the whole region and in `P`. -/
lemma tot_le {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : 1 + avg lam b (Ms m J P A s) (fun φ => lin m φ ^ 2) ≤ 2 * (1 + avg lam b (Ms m J P A s) fun φ => lin (mP m P) φ ^ 2) := by
  set M := Ms m J P A s with hM
  set T := avg lam b M fun φ => lin m φ ^ 2 with hT
  have q := S2_nonneg (b := b) H.hl (H.Ms_nn s0)
  have g := H.mf_le s0 s1
  have T0 : 0 ≤ T := avg_nonneg' H.hl M fun φ => sq_nonneg _
  have mf0 := mf_nn (b := b) H.hl (H.Ms_nn s0) H.m0
  have r : ∑ z, (if P z then 0 else m z) * mf lam b M m z ≤ v * (Q * (1 + T)) := by
    calc _ ≤ ∑ z, (if P z then 0 else m z) * (Q * (1 + T)) := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (g z) (by split_ifs; exacts [le_rfl, H.m0 z])
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right H.hv (mul_nonneg H.R0 (by linarith))
  have e1 : T = ∑ z, ∑ x, m z * m x * S2 lam b M z x := by
    rw [hT, sq_sum H.hl]; unfold mf; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e2 : avg lam b M (fun φ => lin (mP m P) φ ^ 2) = ∑ z, ∑ x, mP m P z * mP m P x * S2 lam b M z x := by
    rw [sq_sum H.hl]; unfold mf; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e3 : ∑ z, (if P z then 0 else m z) * mf lam b M m z = ∑ z, ∑ x, (if P z then 0 else m z) * m x * S2 lam b M z x := by
    unfold mf; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e4 : ∑ z, (if P z then 0 else m z) * mf lam b M m z = ∑ z, ∑ x, (if P x then 0 else m x) * m z * S2 lam b M z x := by
    rw [e3, Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by rw [S2_symm]
  have k : T ≤ avg lam b M (fun φ => lin (mP m P) φ ^ 2) + 2 * ∑ z, (if P z then 0 else m z) * mf lam b M m z := by
    rw [two_mul]; nth_rw 2 [e4]; rw [e1, e2, e3]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun x _ => ?_
    have a := mul_nonneg (mul_nonneg (H.m0 z) (H.m0 x)) (q z x)
    unfold mP
    by_cases hz : P z <;> by_cases hx : P x <;> simp only [hz, hx, ite_true, ite_false] <;> nlinarith
  have := H.small
  have hh : 2 * (v * (Q * (1 + T))) ≤ 1 / 2 * (1 + T) := by nlinarith
  linarith

lemma BB_le {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : BB lam b (Ms m J P A s) (Bc J P) (mP m P) ≤ 4 * β * Q ^ 2 * (1 + avg lam b (Ms m J P A s) fun φ => lin (mP m P) φ ^ 2) ^ 2 := by
  set M := Ms m J P A s with hM
  set t := avg lam b M fun φ => lin (mP m P) φ ^ 2 with ht
  have g : ∀ z, mf lam b M (mP m P) z ≤ Q * (2 * (1 + t)) := fun z =>
    (mf_mono H.hl (H.Ms_nn s0) (fun _ _ => le_rfl) H.mP0 H.mPm z).trans ((H.mf_le s0 s1 z).trans (mul_le_mul_of_nonneg_left (H.tot_le s0 s1) H.R0))
  have g0 := mf_nn (b := b) H.hl (H.Ms_nn s0) H.mP0
  have c0 : 0 ≤ Q * (2 * (1 + t)) := by
    have : 0 ≤ t := avg_nonneg' H.hl M fun φ => sq_nonneg _
    exact mul_nonneg H.R0 (by linarith)
  unfold BB
  calc _ ≤ ∑ z, ∑ z', Bc J P z z' * (Q * (2 * (1 + t)) * (Q * (2 * (1 + t)))) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left (mul_le_mul (g z) (g z') (g0 z') c0) (H.Bc_nn z z')
    _ = (∑ z, ∑ z', Bc J P z z') * (Q * (2 * (1 + t)) * (Q * (2 * (1 + t)))) := by simp only [Finset.sum_mul]
    _ ≤ β * (Q * (2 * (1 + t)) * (Q * (2 * (1 + t)))) := mul_le_mul_of_nonneg_right H.hβ (mul_nonneg c0 c0)
    _ = _ := by ring

/-- Without couplings to the rest, there is no field in the rest. -/
lemma BB_rest {s : ℝ} : BB lam b (K0 m J P A + s • Br m J P A) (Br m J P A) (mP m P) = 0 := by
  have z : ∀ z, ¬ P z → mf lam b (K0 m J P A + s • Br m J P A) (mP m P) z = 0 := fun z hz => Finset.sum_eq_zero fun x _ => by
    unfold mP
    split_ifs with hx
    · rw [S2_dec (fun x => ¬ P x) (fun x y hx hy => ?_) hz (not_not.2 hx), zero_mul]
      simp only [K0, Br, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply]
      simp [hx, not_not.1 hy]
    · exact mul_zero _
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hx : P x
  · have : Br m J P A x y = 0 := by unfold Br; rw [Matrix.of_apply]; exact ite_eq_right fun h => h.1 hx
    rw [this, zero_mul]
  · rw [z x hx, zero_mul, mul_zero]

/-- **The comparison.** -/
theorem main {T : ℝ} (hT : avg lam b (K0 m J P A) (fun φ => lin (mP m P) φ ^ 2) ≤ T) (sm : 8 * β * Q ^ 2 * (1 + T) ≤ 1) :
    (∀ z, mf lam b (J + Matrix.diagonal fun x => A * m x) m z ≤ Q * (4 * (1 + T))) ∧
    ∀ q : ℝ, 0 ≤ q → avg lam b (J + Matrix.diagonal fun x => A * m x) (fun φ => exp (lin (q • mP m P) φ)) ≤ exp (8 * q ^ 2 * β * Q ^ 2 * (1 + T) ^ 2) * avg lam b (K0 m J P A) (fun φ => exp (lin (q • mP m P) φ)) ∧
      ∀ k : ι → ℝ, (∀ x, |k x| ≤ q * mP m P x) →
        |avg lam b (J + Matrix.diagonal fun x => A * m x) (fun φ => cos (lin k φ)) - avg lam b (K0 m J P A) fun φ => cos (lin k φ)| ≤ (exp (8 * q ^ 2 * β * Q ^ 2 * (1 + T) ^ 2) - 1) * avg lam b (K0 m J P A) (fun φ => exp (lin (q • mP m P) φ)) ∧
        |avg lam b (J + Matrix.diagonal fun x => A * m x) (fun φ => sin (lin k φ)) - avg lam b (K0 m J P A) fun φ => sin (lin k φ)| ≤ (exp (8 * q ^ 2 * β * Q ^ 2 * (1 + T) ^ 2) - 1) * avg lam b (K0 m J P A) (fun φ => exp (lin (q • mP m P) φ)) := by
  have hl := H.hl
  set t : Matrix ι ι ℝ → ℝ := fun M => avg lam b M fun φ => lin (mP m P) φ ^ 2 with ht
  have t0 : ∀ M, 0 ≤ t M := fun M => avg_nonneg' hl M fun φ => sq_nonneg _
  have R0 := H.R0
  have β0 := H.β0
  -- the second moment
  have a1 : t (Ms m J P A 0) ≤ t (K0 m J P A) := by
    have h := sq_grow (b := b) hl H.K0_nn H.Br_nn H.mP0 (δ := 0) fun s _ _ => by rw [H.BB_rest, zero_mul]
    rw [K0_Br, sub_zero] at h
    have := (one_div_le_one_div (by have := t0 (K0 m J P A); simp only [ht] at this; linarith) (by have := t0 (Ms m J P A 0); simp only [ht] at this; linarith)).1 h
    simp only [ht]; linarith
  have a2 := sq_grow (b := b) hl (H.Ms_nn le_rfl) H.Bc_nn H.mP0 (δ := 4 * β * Q ^ 2) fun s s0 s1 => by rw [Ms_line]; exact H.BB_le s0 s1
  have e1 : Ms m J P A 0 + Bc J P = Ms m J P A 1 := by rw [← Ms_line 1, one_smul]
  rw [e1] at a2
  change 1 / (1 + t (Ms m J P A 0)) - _ ≤ 1 / (1 + t (Ms m J P A 1)) at a2
  have T0 : 0 ≤ T := (t0 _).trans hT
  have a3 : 1 / (1 + T) ≤ 1 / (1 + t (Ms m J P A 0)) := one_div_le_one_div_of_le (by have := t0 (Ms m J P A 0); linarith) (by have := a1.trans hT; linarith)
  have a4 : 4 * β * Q ^ 2 ≤ 1 / 2 * (1 / (1 + T)) := by
    rw [← div_eq_mul_one_div, le_div_iff₀ (by linarith)]; linarith
  have a5 : 1 / (2 * (1 + T)) ≤ 1 / (1 + t (Ms m J P A 1)) := by
    have : 1 / (2 * (1 + T)) = 1 / 2 * (1 / (1 + T)) := by rw [one_div_mul_one_div]
    rw [this]; linarith
  have a6 : 1 + t (Ms m J P A 1) ≤ 2 * (1 + T) := (one_div_le_one_div (by linarith) (by have := t0 (Ms m J P A 1); linarith)).1 a5
  have a7 := H.tot_le zero_le_one le_rfl
  refine ⟨fun z => ?_, fun q q0 => ?_⟩
  · have := H.mf_le zero_le_one le_rfl z
    rw [Ms_one] at this a7
    rw [Ms_one] at a6
    exact this.trans (mul_le_mul_of_nonneg_left (a7.trans (by linarith)) R0)
  have h0 : ∀ x, 0 ≤ (q • mP m P) x := fun x => mul_nonneg q0 (H.mP0 x)
  have BBq : ∀ M B : Matrix ι ι ℝ, BB lam b M B (q • mP m P) = q ^ 2 * BB lam b M B (mP m P) := fun M B => by
    have : ∀ z, mf lam b M (q • mP m P) z = q * mf lam b M (mP m P) z := fun z => by
      unfold mf; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    unfold BB; simp only [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have P0 : ∀ M, 0 ≤ avg lam b M fun φ => exp (lin (q • mP m P) φ) := fun M => avg_nonneg' hl M fun φ => (exp_pos _).le
  have x1 : avg lam b (Ms m J P A 0) (fun φ => exp (lin (q • mP m P) φ)) ≤ avg lam b (K0 m J P A) fun φ => exp (lin (q • mP m P) φ) := by
    have h := exp_grow (b := b) hl H.K0_nn H.Br_nn h0
    have z : BB lam b (K0 m J P A + Br m J P A) (Br m J P A) (mP m P) = 0 := by have := H.BB_rest (s := 1); rwa [one_smul] at this
    rwa [BBq, z, mul_zero, mul_zero, exp_zero, one_mul, K0_Br] at h
  have x2 : avg lam b (Ms m J P A 1) (fun φ => exp (lin (q • mP m P) φ)) ≤ exp (8 * q ^ 2 * β * Q ^ 2 * (1 + T) ^ 2) * avg lam b (K0 m J P A) (fun φ => exp (lin (q • mP m P) φ)) := by
    have h := exp_grow (b := b) hl (H.Ms_nn le_rfl) H.Bc_nn h0
    rw [e1, BBq] at h
    refine h.trans (mul_le_mul (exp_le_exp.2 ?_) x1 (P0 _) (exp_pos _).le)
    have w := H.BB_le zero_le_one le_rfl
    change _ ≤ _ * (1 + t (Ms m J P A 1)) ^ 2 at w
    have w2 := pow_le_pow_left₀ (by have := t0 (Ms m J P A 1); linarith) a6 2
    have w3 := w.trans (mul_le_mul_of_nonneg_left w2 (by positivity))
    have := mul_le_mul_of_nonneg_left w3 (by positivity : 0 ≤ 1 / 2 * q ^ 2)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
  have le : ∀ x y, K0 m J P A x y ≤ (J + Matrix.diagonal fun x => A * m x) x y := fun x y => by
    unfold K0; rw [Matrix.of_apply]; split_ifs; exacts [le_rfl, H.dn x y]
  rw [Ms_one] at x2
  refine ⟨x2, fun k hk => ?_⟩
  obtain ⟨c, s⟩ := trig_mono (b := b) hl H.K0_nn le (h := q • mP m P) (k := k) hk
  exact ⟨c.trans (by rw [sub_mul, one_mul]; linarith), s.trans (by rw [sub_mul, one_mul]; linarith)⟩

end Rg

end DSTriviality.PhiFour
