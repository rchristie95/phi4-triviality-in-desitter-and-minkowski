import FixedCoupling.RgCrS4
/-!
# Second-order map, part 5: lattice sums with an invariant function of short range

`crS_co i z` is the representative of `z_i` in `(-M/2, M/2]`, `M = L^N`. `crS_Good f`: `f` is invariant under the signed permutations of the
coordinates and vanishes unless `2 (|z_i| + 2) < M`.
* `crS_adj`: `∑ (A f) v = ∑ f (A v)`; `crS_near`: `A v`, `A A v` where `Δ v` is constant near zero;
* `crS_odd`, `crS_offd`, `crS_diag`: `∑ G z_μ = 0`, `∑ G z_μ z_ν = 0`, `∑ G z_μ² = ∑ G z_0²`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSimpArgs false
namespace Rg
open sY_Idx
section sums
variable {L N : ℕ}
/-- The coordinate `i` of a site, an integer. -/
def crS_co (i : Fin 4) (z : norm_Site 4 (L ^ N)) : ℤ := (z i).valMinAbs
/-- `2 (|z_i| + k) < M` for all `i`. -/
def crS_N (k : ℤ) (z : norm_Site 4 (L ^ N)) : Prop := ∀ i, 2 * (|crS_co i z| + k) < ((L ^ N : ℕ) : ℤ)
lemma crS_co_spec (i : Fin 4) (z : norm_Site 4 (L ^ N)) {a : ℤ} [NeZero L] (h : z i = (a : ZMod (L ^ N))) (h2 : 2 * |a| < ((L ^ N : ℕ) : ℤ)) : crS_co i z = a := by
  rw [crS_co, ZMod.valMinAbs_spec]
  have := abs_lt.1 (show |a| < |a| + 1 by omega)
  have h3 := neg_abs_le a
  have h4 := le_abs_self a
  exact ⟨h, by omega, by omega⟩
variable [NeZero L]
lemma crS_co_cast (i : Fin 4) (z : norm_Site 4 (L ^ N)) : ((crS_co i z : ℤ) : ZMod (L ^ N)) = z i := ZMod.coe_valMinAbs _
lemma crS_co_p {k : ℤ} (hk : 1 ≤ k) {z : norm_Site 4 (L ^ N)} (h : crS_N k z) (i μ : Fin 4) :
    crS_co i (z + Pi.single μ 1) = crS_co i z + if i = μ then 1 else 0 := by
  have h1 := h i
  refine crS_co_spec i _ ?_ ?_
  · by_cases e : i = μ
    · subst e; simp [crS_co_cast]
    · simp [e, crS_co_cast]
  · split_ifs
    · have := abs_add_le (crS_co i z) 1; rw [abs_one] at this; omega
    · rw [add_zero]; omega
lemma crS_co_m {k : ℤ} (hk : 1 ≤ k) {z : norm_Site 4 (L ^ N)} (h : crS_N k z) (i μ : Fin 4) :
    crS_co i (z - Pi.single μ 1) = crS_co i z - if i = μ then 1 else 0 := by
  have h1 := h i
  refine crS_co_spec i _ ?_ ?_
  · by_cases e : i = μ
    · subst e; simp [crS_co_cast]
    · simp [e, crS_co_cast]
  · split_ifs
    · have := abs_sub (crS_co i z) 1; rw [abs_one] at this; omega
    · rw [sub_zero]; omega
lemma crS_N_p {k : ℤ} (hk : 1 ≤ k) {z : norm_Site 4 (L ^ N)} (h : crS_N k z) (μ : Fin 4) : crS_N (k - 1) (z + Pi.single μ 1) := fun i => by
  have h1 := h i
  rw [crS_co_p hk h]
  split_ifs
  · have := abs_add_le (crS_co i z) 1; rw [abs_one] at this; omega
  · rw [add_zero]; omega
lemma crS_N_m {k : ℤ} (hk : 1 ≤ k) {z : norm_Site 4 (L ^ N)} (h : crS_N k z) (μ : Fin 4) : crS_N (k - 1) (z - Pi.single μ 1) := fun i => by
  have h1 := h i
  rw [crS_co_m hk h]
  split_ifs
  · have := abs_sub (crS_co i z) 1; rw [abs_one] at this; omega
  · rw [sub_zero]; omega
/-- `Δ f`. -/
noncomputable def crS_lap (f : norm_Site 4 (L ^ N) → ℝ) (y : norm_Site 4 (L ^ N)) : ℝ :=
  ∑ μ : Fin 4, (f (y + Pi.single μ 1) + f (y - Pi.single μ 1) - 2 * f y)
omit [NeZero L] in
lemma crS_A_eq (a2 b : ℝ) (f : norm_Site 4 (L ^ N) → ℝ) (y) : crS_A a2 b f y = a2 * f y + b * crS_lap f y := rfl
lemma crS_lap_adj (f v : norm_Site 4 (L ^ N) → ℝ) : ∑ z, crS_lap f z * v z = ∑ z, f z * crS_lap v z := by
  have p : ∀ (μ : Fin 4) (g : norm_Site 4 (L ^ N) → norm_Site 4 (L ^ N) → ℝ), ∑ z, g (z + Pi.single μ 1) z = ∑ z, g z (z - Pi.single μ 1) := fun μ g =>
    Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1)) _ _ fun z => by simp
  simp only [crS_lap, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (norm_Site 4 (L ^ N))))]
  refine sum_congr rfl fun μ _ => ?_
  have h1 := p μ fun a b => f a * v b
  have h2 := p μ fun a b => f b * v a
  simp only [add_mul, sub_mul, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [h1, ← h2, add_comm]
  congr 1; exact sum_congr rfl fun z _ => by ring
lemma crS_adj (a2 b : ℝ) (f v : norm_Site 4 (L ^ N) → ℝ) : ∑ z, crS_A a2 b f z * v z = ∑ z, f z * crS_A a2 b v z := by
  have h := crS_lap_adj f v
  simp only [crS_A_eq, add_mul, mul_add, sum_add_distrib]
  rw [show ∑ z, b * crS_lap f z * v z = b * ∑ z, crS_lap f z * v z by rw [mul_sum]; exact sum_congr rfl fun z _ => by ring, h, mul_sum]
  congr 1 <;> exact sum_congr rfl fun z _ => by ring
/-- If `Δ v = d` near zero then `A v = a2 v + b d` and `A A v = a2² v + 2 a2 b d` near zero. -/
lemma crS_near (a2 b : ℝ) {v : norm_Site 4 (L ^ N) → ℝ} {d : ℝ} (hv : ∀ z, crS_N 1 z → crS_lap v z = d) {z} (h : crS_N 2 z) :
    crS_A a2 b v z = a2 * v z + b * d ∧ crS_A a2 b (crS_A a2 b v) z = a2 ^ 2 * v z + 2 * a2 * b * d := by
  have n1 : ∀ {z : norm_Site 4 (L ^ N)}, crS_N 2 z → crS_N 1 z := fun h i => by have := h i; omega
  have e : ∀ z : norm_Site 4 (L ^ N), crS_N 1 z → crS_A a2 b v z = a2 * v z + b * d := fun z h => by rw [crS_A_eq, hv z h]
  refine ⟨e z (n1 h), ?_⟩
  have h2 : crS_lap (crS_A a2 b v) z = a2 * d := by
    rw [← hv z (n1 h), crS_lap, crS_lap, mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    have hp := crS_N_p (by norm_num) h μ
    have hm := crS_N_m (by norm_num) h μ
    norm_num at hp hm
    rw [e _ (n1 h), e _ hp, e _ hm]; ring
  rw [crS_A_eq, h2, e z (n1 h)]; ring
lemma crS_lap_co (μ : Fin 4) (z : norm_Site 4 (L ^ N)) (h : crS_N 1 z) : crS_lap (fun z => (crS_co μ z : ℝ)) z = 0 := by
  refine sum_eq_zero fun ν _ => ?_
  dsimp only; rw [crS_co_p le_rfl h, crS_co_m le_rfl h]; push_cast; ring
lemma crS_lap_coco (μ ν : Fin 4) (z : norm_Site 4 (L ^ N)) (h : crS_N 1 z) : crS_lap (fun z => (crS_co μ z : ℝ) * crS_co ν z) z = if μ = ν then 2 else 0 := by
  have : ∀ ρ : Fin 4, (crS_co μ (z + Pi.single ρ 1) : ℝ) * crS_co ν (z + Pi.single ρ 1) + (crS_co μ (z - Pi.single ρ 1) : ℝ) * crS_co ν (z - Pi.single ρ 1) -
      2 * ((crS_co μ z : ℝ) * crS_co ν z) = if μ = ρ then (if ν = ρ then 2 else 0) else 0 := fun ρ => by
    rw [crS_co_p le_rfl h, crS_co_m le_rfl h, crS_co_p le_rfl h, crS_co_m le_rfl h]; push_cast
    split_ifs <;> ring
  rw [crS_lap, sum_congr rfl fun ρ _ => this ρ, sum_ite_eq]; simp [eq_comm]
/-- Invariant, of short range. -/
structure crS_Good (f : norm_Site 4 (L ^ N) → ℝ) : Prop where
  inv : ∀ T z, f (stB_lin (L ^ N) T z) = f z
  rng : ∀ z, f z ≠ 0 → crS_N 2 z
omit [NeZero L] in
lemma crS_A_inv (a2 b : ℝ) {f : norm_Site 4 (L ^ N) → ℝ} (hf : ∀ T z, f (stB_lin (L ^ N) T z) = f z) (T z) :
    crS_A a2 b f (stB_lin (L ^ N) T z) = crS_A a2 b f z := by
  simp only [crS_A, hf]
  congr 2
  refine (Fintype.sum_equiv T.σ _ _ fun μ => ?_).symm
  have h1 := hf T (z + Pi.single μ 1)
  have h2 := hf T (z - Pi.single μ 1)
  rw [map_add] at h1
  rw [map_sub] at h2
  have := stB_lin_unit (L ^ N) T μ
  unfold cov_unit at this
  rcases this with e | e <;> rw [e] at h1 h2
  · rw [h1, h2]
  · rw [← sub_eq_add_neg] at h1; rw [sub_neg_eq_add] at h2; rw [h1, h2]; ring
/-- The reflection of the coordinate `μ`. -/
def crS_rf (μ : Fin 4) : sY_Sym 4 := ⟨Equiv.refl _, fun i => if i = μ then -1 else 1, fun i => by split_ifs <;> simp, 0⟩
lemma crS_co_rf (μ i : Fin 4) {z : norm_Site 4 (L ^ N)} (h : crS_N 2 z) : crS_co i (stB_lin (L ^ N) (crS_rf μ) z) = if i = μ then -crS_co i z else crS_co i z := by
  have h1 := h i
  refine crS_co_spec i _ ?_ (by split_ifs <;> (try rw [abs_neg]) <;> omega)
  show (((if i = μ then -1 else 1 : ℤ)) : ZMod (L ^ N)) * z i = _
  split_ifs <;> simp [crS_co_cast]
variable {G : norm_Site 4 (L ^ N) → ℝ} (hG : crS_Good G)
include hG
lemma crS_refl (μ : Fin 4) (P : norm_Site 4 (L ^ N) → ℝ) (hP : ∀ z, crS_N 2 z → P (stB_lin (L ^ N) (crS_rf μ) z) = -P z) : ∑ z, G z * P z = 0 := by
  have h : ∑ z, G z * P z = ∑ z, -(G z * P z) := by
    refine (Fintype.sum_equiv (stB_lin (L ^ N) (crS_rf μ)).toEquiv (fun z => -(G z * P z)) _ fun z => ?_).symm
    change -(G z * P z) = G (stB_lin (L ^ N) (crS_rf μ) z) * P (stB_lin (L ^ N) (crS_rf μ) z)
    rw [hG.inv]
    by_cases h0 : G z = 0
    · rw [h0]; ring
    · rw [hP z (hG.rng z h0)]; ring
  rw [sum_neg_distrib] at h; linarith
lemma crS_odd (μ : Fin 4) : ∑ z, G z * (crS_co μ z : ℝ) = 0 :=
  crS_refl hG μ _ fun z h => by rw [crS_co_rf μ μ h]; simp
lemma crS_offd {μ ν : Fin 4} (h : μ ≠ ν) : ∑ z, G z * ((crS_co μ z : ℝ) * crS_co ν z) = 0 :=
  crS_refl hG μ _ fun z hz => by rw [crS_co_rf μ μ hz, crS_co_rf μ ν hz, ite_eq_right h.symm]; simp
lemma crS_diag (μ : Fin 4) : ∑ z, G z * ((crS_co μ z : ℝ) * crS_co μ z) = ∑ z, G z * (crS_co 0 z : ℝ) ^ 2 := by
  let T : sY_Sym 4 := ⟨Equiv.swap 0 μ, fun _ => 1, fun _ => Or.inl rfl, 0⟩
  refine Fintype.sum_equiv (stB_lin (L ^ N) T).toEquiv _ _ fun z => ?_
  change _ = G (stB_lin (L ^ N) T z) * (crS_co 0 (stB_lin (L ^ N) T z) : ℝ) ^ 2
  rw [hG.inv]
  have : crS_co 0 (stB_lin (L ^ N) T z) = crS_co μ z := by
    show ZMod.valMinAbs (((1 : ℤ) : ZMod (L ^ N)) * z ((Equiv.swap 0 μ).symm 0)) = _
    simp [crS_co]
  rw [this]; ring
end sums
end Rg
