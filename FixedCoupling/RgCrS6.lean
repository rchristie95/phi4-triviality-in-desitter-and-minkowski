import FixedCoupling.RgCrS5
/-!
# Second-order map, part 6: `Loc_x F_C[V_x; V(Λ)]` for a potential of the symmetric class

`crS_Loc`: with `S_k = ∑ f^k`, `D = ∑ f Δf`, `S** = ∑ z_0² f`, `S3** = ∑ z_0² f³`, `R = ∑ z_0² f A f`:
`φ⁴`: `72 a4² S_2 + 16 a4 a2 S_1`; `φ²`: `96 a4² S_3 + 24 a4 (a2 S_2 + b D) + 4 a2² S_1`; `φ Δ_μ φ`: `48 a4² S3** + 12 a4 R + 2 a2² S** + 8 a2 b S_1`;
the squared differences: `12 a4 R`; all other coefficients vanish.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
section six
variable {L N : ℕ} [NeZero L] {f : norm_Site 4 (L ^ N) → ℝ}
lemma crS_Good.even (hG : crS_Good f) (z) : f (-z) = f z := by
  rw [← hG.inv ⟨Equiv.refl _, fun _ => -1, fun _ => Or.inr rfl, 0⟩ z]
  congr 1; funext i
  show -z i = ((-1 : ℤ) : ZMod (L ^ N)) * z i
  simp
lemma crS_Good.cube (hG : crS_Good f) : crS_Good fun z => f z ^ 3 where
  inv T z := by rw [hG.inv]
  rng z h := hG.rng z fun e => h (by rw [e]; ring)
lemma crS_Good.fA (hG : crS_Good f) (a2 b : ℝ) : crS_Good fun z => f z * crS_A a2 b f z where
  inv T z := by rw [hG.inv, crS_A_inv a2 b hG.inv]
  rng z h := hG.rng z fun e => h (by rw [e]; ring)
lemma crS_N0 (hM : 4 < L ^ N) : crS_N 2 (0 : norm_Site 4 (L ^ N)) := fun i => by
  have : crS_co i (0 : norm_Site 4 (L ^ N)) = 0 := by simp [crS_co]
  rw [this]; norm_num; exact_mod_cast hM
omit [NeZero L] in
lemma crS_A_tr (a2 b : ℝ) (v : norm_Site 4 (L ^ N) → ℝ) (x z) : crS_A a2 b v (x + z) = crS_A a2 b (fun z => v (x + z)) z := by
  simp only [crS_A, add_assoc, add_sub_assoc]
omit [NeZero L] in
lemma crS_A_one (a2 b : ℝ) (y : norm_Site 4 (L ^ N)) : crS_A a2 b (1 : norm_Site 4 (L ^ N) → ℝ) y = a2 := by
  simp [crS_A]; right; norm_num
lemma crS_be_symm (a4 a2 b : ℝ) (x : norm_Site 4 (L ^ N)) (v w z) : crS_be f a4 a2 b x v w z = crS_be f a4 a2 b x w v z := by
  simp only [crS_be]; ring
/-- Second derivative in the directions `v`, `1`, for `v(x) = 0`, `Δv = d` near `x`. -/
lemma crS_b1 (hG : crS_Good f) (hM : 4 < L ^ N) (a4 a2 b : ℝ) (x : norm_Site 4 (L ^ N)) (v V : norm_Site 4 (L ^ N) → ℝ) (d : ℝ) (hV : ∀ z, v (x + z) = V z)
    (h0 : V 0 = 0) (hd : ∀ z, crS_N 1 z → crS_lap V z = d) : ∑ z, crS_be f a4 a2 b x v 1 z =
      96 * a4 ^ 2 * ∑ z, f z ^ 3 * V z + 24 * a4 * ∑ z, f z * crS_A a2 b f z * V z + 4 * a2 ^ 2 * ∑ z, f z * V z + 8 * a2 * b * d * ∑ z, f z := by
  have ev : ∀ z, crS_A a2 b v (x + z) = crS_A a2 b V z := fun z => by rw [crS_A_tr]; simp only [hV]
  have vx : v x = 0 := by have := hV 0; rwa [add_zero, h0] at this
  have Ax : crS_A a2 b v x = b * d := by have := ev 0; rw [add_zero] at this; rw [this, (crS_near a2 b hd (crS_N0 hM)).1, h0]; ring
  have s0 : ∑ z, crS_A a2 b f z = a2 * ∑ z, f z := by
    have := crS_adj a2 b f 1
    simp only [Pi.one_apply, mul_one, crS_A_one] at this
    rw [this, ← sum_mul]; ring
  have n1 : ∀ z, f z * crS_A a2 b V z = a2 * (f z * V z) + b * d * f z := fun z => by
    by_cases h : f z = 0
    · rw [h]; ring
    · rw [(crS_near a2 b hd (hG.rng z h)).1]; ring
  have n2 : ∀ z, f z * crS_A a2 b (crS_A a2 b V) z = a2 ^ 2 * (f z * V z) + 2 * a2 * b * d * f z := fun z => by
    by_cases h : f z = 0
    · rw [h]; ring
    · rw [(crS_near a2 b hd (hG.rng z h)).2]; ring
  have s1 : ∑ z, f z * crS_A a2 b V z = a2 * ∑ z, f z * V z + b * d * ∑ z, f z := by
    rw [sum_congr rfl fun z _ => n1 z, sum_add_distrib, mul_sum, mul_sum]
  have s2 := crS_adj a2 b f V
  have s3 : ∑ z, crS_A a2 b f z * crS_A a2 b V z = a2 ^ 2 * ∑ z, f z * V z + 2 * a2 * b * d * ∑ z, f z := by
    rw [crS_adj, sum_congr rfl fun z _ => n2 z, sum_add_distrib, mul_sum, mul_sum]
  have s4 := crS_adj a2 b (crS_A a2 b f) V
  have e : ∀ z, crS_be f a4 a2 b x v 1 z = 96 * a4 ^ 2 * (f z ^ 3 * V z) + 24 * a4 * (f z * crS_A a2 b f z * V z) + (a2 * b * d) * f z + a2 * (f z * crS_A a2 b V z) +
      (b * d) * crS_A a2 b f z + a2 * (crS_A a2 b f z * V z) + crS_A a2 b f z * crS_A a2 b V z + crS_A a2 b (crS_A a2 b f) z * V z := fun z => by
    simp only [crS_be, ev, hV, vx, Ax, Pi.one_apply, crS_A_one]; ring
  rw [sum_congr rfl fun z _ => e z]
  simp only [sum_add_distrib, ← mul_sum]
  rw [s4, s3, s2, s1, s0]; ring
lemma crS_b11 (a4 a2 b : ℝ) (x : norm_Site 4 (L ^ N)) : ∑ z, crS_be f a4 a2 b x 1 1 z =
    192 * a4 ^ 2 * ∑ z, f z ^ 3 + 48 * a4 * (a2 * ∑ z, f z ^ 2 + b * ∑ z, f z * crS_lap f z) + 8 * a2 ^ 2 * ∑ z, f z := by
  have s0 : ∀ f : norm_Site 4 (L ^ N) → ℝ, ∑ z, crS_A a2 b f z = a2 * ∑ z, f z := fun f => by
    have := crS_adj a2 b f 1
    simp only [Pi.one_apply, mul_one, crS_A_one] at this
    rw [this, ← sum_mul]; ring
  have e : ∀ z, crS_be f a4 a2 b x 1 1 z = 192 * a4 ^ 2 * f z ^ 3 + 48 * a4 * a2 * f z ^ 2 + 48 * a4 * b * (f z * crS_lap f z) + 2 * a2 ^ 2 * f z +
      4 * a2 * crS_A a2 b f z + 2 * crS_A a2 b (crS_A a2 b f) z := fun z => by
    simp only [crS_be, Pi.one_apply, crS_A_one, crS_A_eq a2 b f z]; ring
  rw [sum_congr rfl fun z _ => e z]
  simp only [sum_add_distrib, ← mul_sum]
  rw [s0 (crS_A a2 b f), s0 f]; ring
/-- Second derivative in two directions that vanish at `x`, with `Δ = 0` near `x`. -/
lemma crS_b2 (hM : 4 < L ^ N) (a4 a2 b : ℝ) (x : norm_Site 4 (L ^ N)) (v V w W : norm_Site 4 (L ^ N) → ℝ) (hV : ∀ z, v (x + z) = V z) (hW : ∀ z, w (x + z) = W z)
    (h0 : V 0 = 0) (h1 : W 0 = 0) (hd : ∀ z, crS_N 1 z → crS_lap V z = 0) (hd' : ∀ z, crS_N 1 z → crS_lap W z = 0) :
    ∑ z, crS_be f a4 a2 b x v w z = 24 * a4 * ∑ z, f z * crS_A a2 b f z * (V z * W z) := by
  have g : ∀ v V : norm_Site 4 (L ^ N) → ℝ, (∀ z, v (x + z) = V z) → V 0 = 0 → (∀ z, crS_N 1 z → crS_lap V z = 0) → v x = 0 ∧ crS_A a2 b v x = 0 := fun v V hV h0 hd => by
    have a := hV 0
    have c := crS_A_tr a2 b v x 0
    rw [add_zero] at a c
    simp only [hV] at c
    rw [a, c, (crS_near a2 b hd (crS_N0 hM)).1, h0]; simp
  obtain ⟨a1, a2'⟩ := g v V hV h0 hd
  obtain ⟨b1, b2⟩ := g w W hW h1 hd'
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by simp only [crS_be, a1, a2', b1, b2, hV, hW]; ring
variable {C : st_Cov L N} (hCf : ∀ x y, C x y = f (y - x)) (hG : crS_Good f) (hM : 4 < L ^ N)
include hCf hG hM
/-- The coefficients of `Loc_x F_C[V_x; V(Λ)]`. -/
theorem crS_Loc (a4 a2 b : ℝ) (u) (x : norm_Site 4 (L ^ N)) :
    let F := st_FC C (st_Vx (crS_V a4 a2 b u) x) (st_VX (crS_V a4 a2 b u) univ)
    let R := ∑ z, f z * crS_A a2 b f z * (crS_co 0 z : ℝ) ^ 2
    st_locx x F four = ((72 * a4 ^ 2 * ∑ z, f z ^ 2 + 16 * a4 * a2 * ∑ z, f z : ℝ) : ℂ) ∧
    st_locx x F two = ((96 * a4 ^ 2 * ∑ z, f z ^ 3 + 24 * a4 * (a2 * ∑ z, f z ^ 2 + b * ∑ z, f z * crS_lap f z) + 4 * a2 ^ 2 * ∑ z, f z : ℝ) : ℂ) ∧
    (∀ μ, st_locx x F (d1 μ) = 0) ∧
    (∀ p, st_locx x F (dd p) = if p.1.1 = p.1.2 then ((48 * a4 ^ 2 * ∑ z, f z ^ 3 * (crS_co 0 z : ℝ) ^ 2 + 12 * a4 * R +
      2 * a2 ^ 2 * ∑ z, f z * (crS_co 0 z : ℝ) ^ 2 + 8 * a2 * b * ∑ z, f z : ℝ) : ℂ) else 0) ∧
    ∀ p, st_locx x F (gg p) = if p.1.1 = p.1.2 then ((12 * a4 * R : ℝ) : ℂ) else 0 := by
  intro F R
  obtain ⟨hq, hB⟩ := crS_FV hCf hG.even a4 a2 b u x
  change st_flq 4 F = _ at hq
  change ∀ v w, stA_B F v w = _ at hB
  have cr : ∀ μ z, stA_cr x μ (x + z) = (crS_co μ z : ℝ) := fun μ z => by simp [stA_cr, st_ctr, crS_co]
  have c0 : ∀ μ, (crS_co μ (0 : norm_Site 4 (L ^ N)) : ℝ) = 0 := fun μ => by simp [crS_co]
  have g3 := hG.cube
  have gA := hG.fA a2 b
  have sy : ∀ v w, stA_B F v w = stA_B F w v := fun v w => by rw [hB, hB]; simp only [crS_be_symm a4 a2 b x v w]
  refine ⟨?_, ?_, fun μ => ?_, fun p => ?_, fun p => ?_⟩
  · rw [st_flq_four, hq]; congr 1
    have s0 : ∑ z, crS_A a2 b f z = a2 * ∑ z, f z := by
      have := crS_adj a2 b f 1
      simp only [Pi.one_apply, mul_one, crS_A_one] at this
      rw [this, ← sum_mul]; ring
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, s0]; ring
  · rw [stA_locx_two, hB, crS_b11]; push_cast; ring
  · rw [stA_locx_d1, sy 1, hB, crS_b1 hG hM a4 a2 b x _ (fun z => (crS_co μ z : ℝ)) 0 (cr μ) (c0 μ) (crS_lap_co μ), crS_odd g3 μ, crS_odd gA μ, crS_odd hG μ]
    simp
  · rw [stA_locx_dd, sy 1, hB, crS_b1 hG hM a4 a2 b x _ (fun z => (crS_co p.1.1 z : ℝ) * crS_co p.1.2 z) (if p.1.1 = p.1.2 then 2 else 0)
      (fun z => by rw [Pi.mul_apply, cr, cr]) (by rw [c0, zero_mul]) (crS_lap_coco p.1.1 p.1.2)]
    by_cases h : p.1.1 = p.1.2
    · have k : sY_kap p = 2 := by simp [sY_kap, h]
      rw [k, ite_eq_left h, ite_eq_left h, h, crS_diag g3, crS_diag gA, crS_diag hG]
      simp only [R]; push_cast; ring
    · rw [ite_eq_right h, ite_eq_right h, crS_offd g3 h, crS_offd gA h, crS_offd hG h]; simp
  · rw [stA_locx_gg, sy (stA_cr x p.1.2), hB, crS_b2 hM a4 a2 b x _ _ _ _ (cr p.1.1) (cr p.1.2) (c0 _) (c0 _) (crS_lap_co _) (crS_lap_co _)]
    by_cases h : p.1.1 = p.1.2
    · have k : sY_kap p = 2 := by simp [sY_kap, h]
      rw [k, ite_eq_left h, h, crS_diag gA]
      simp only [R]; push_cast; ring
    · rw [ite_eq_right h, crS_offd gA h]; simp
end six
end Rg
