import FixedCoupling.RgStH7e
import FixedCoupling.RgFlDef
import FixedCoupling.RgFlA1
/-!
# Packages F3, F4, part 1: derivatives in complex directions
`flC_An f V K`: `f` is analytic at `(V,K)` along every complex plane with admissible directions. `flC_D` is the derivative along one direction. It is
linear (`flC_comb`) and is the sum of the two `st_der` in `fl_Par.dstep` (`flC_der`). `flC_sec` is the second derivative along a joint segment.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
section
variable {L N j : ℕ} [NeZero L] {f : st_Pot L N → st_Act L N j → ℂ} {V : st_Pot L N} {K : st_Act L N j} {q : st_Prm} {g : ℝ}

/-- Directions: admissible, of finite norm. -/
def flC_Dir (q : st_Prm) (g : ℝ) (k : st_Act L N j) : Prop := st_Adm k ∧ st_nK q 1 g k ≠ ⊤
def flC_An (q : st_Prm) (g : ℝ) (f : st_Pot L N → st_Act L N j → ℂ) (V : st_Pot L N) (K : st_Act L N j) : Prop :=
  ∀ (v : Fin 2 → st_Pot L N) (k : Fin 2 → st_Act L N j), (∀ i, flC_Dir q g (k i)) →
    AnalyticAt ℂ (fun z : Fin 2 → ℂ => f (V + ∑ i, z i • v i) (K + ∑ i, z i • k i)) 0
noncomputable def flC_D (f : st_Pot L N → st_Act L N j → ℂ) (V : st_Pot L N) (K : st_Act L N j) (v : st_Pot L N) (k : st_Act L N j) : ℂ :=
  deriv (fun w : ℂ => f (V + w • v) (K + w • k)) 0

theorem flC_dir_zero : flC_Dir q g (0 : st_Act L N j) := ⟨stH_adm_zero, by rw [stH_nK_zero]; exact ENNReal.zero_ne_top⟩
theorem flC_dir_add (hρ : 0 < q.ρ) {k k' : st_Act L N j} (h : flC_Dir q g k) (h' : flC_Dir q g k') : flC_Dir q g (k + k') :=
  ⟨stH_adm_add h.1 h'.1, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h.2, h'.2⟩) (stH_nK_add hρ h.1 h'.1)⟩
theorem flC_dir_smul (hρ : 0 < q.ρ) (c : ℂ) {k : st_Act L N j} (h : flC_Dir q g k) : flC_Dir q g (c • k) :=
  ⟨stH_adm_smul c h.1, ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) h.2) (stH_nK_smul hρ c h.1)⟩
theorem flC_dir_sub (hρ : 0 < q.ρ) {k k' : st_Act L N j} (h : flC_Dir q g k) (h' : flC_Dir q g k') : flC_Dir q g (k - k') := by
  have := flC_dir_add hρ h (flC_dir_smul hρ (-1) h'); rwa [neg_one_smul, ← sub_eq_add_neg] at this

theorem flC_comb (h : flC_An q g f V K) {v v' : st_Pot L N} {k k' : st_Act L N j} (hk : flC_Dir q g k) (hk' : flC_Dir q g k') (a b : ℂ) :
    HasDerivAt (fun w : ℂ => f (V + w • (a • v + b • v')) (K + w • (a • k + b • k'))) (a * flC_D f V K v k + b * flC_D f V K v' k') 0 := by
  have H := (h ![v, v'] ![k, k'] (fun i => by fin_cases i <;> simpa)).differentiableAt
  have h0 := (stH_ln H (Pi.single 0 1)).deriv
  have h1 := (stH_ln H (Pi.single 1 1)).deriv
  have h2 := stH_ln H (a • Pi.single 0 1 + b • Pi.single 1 1)
  rw [map_add, map_smul, map_smul, ← h0, ← h1] at h2
  have e0 : (fun w : ℂ => f (V + ∑ i, ((0 : Fin 2 → ℂ) + w • (Pi.single 0 1 : Fin 2 → ℂ)) i • ![v, v'] i) (K + ∑ i, ((0 : Fin 2 → ℂ) + w • (Pi.single 0 1 : Fin 2 → ℂ)) i • ![k, k'] i)) =
      fun w => f (V + w • v) (K + w • k) := by funext w; simp [Fin.sum_univ_two]
  have e1 : (fun w : ℂ => f (V + ∑ i, ((0 : Fin 2 → ℂ) + w • (Pi.single 1 1 : Fin 2 → ℂ)) i • ![v, v'] i) (K + ∑ i, ((0 : Fin 2 → ℂ) + w • (Pi.single 1 1 : Fin 2 → ℂ)) i • ![k, k'] i)) =
      fun w => f (V + w • v') (K + w • k') := by funext w; simp [Fin.sum_univ_two]
  rw [e0, e1] at h2
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  simp [Fin.sum_univ_two, smul_smul, smul_add]

theorem flC_hd (h : flC_An q g f V K) (v : st_Pot L N) {k : st_Act L N j} (hk : flC_Dir q g k) :
    HasDerivAt (fun w : ℂ => f (V + w • v) (K + w • k)) (flC_D f V K v k) 0 := by
  have := flC_comb h (v := v) (v' := 0) hk flC_dir_zero 1 0
  simpa using this
theorem flC_lin (h : flC_An q g f V K) (v v' : st_Pot L N) {k k' : st_Act L N j} (hk : flC_Dir q g k) (hk' : flC_Dir q g k') (a b : ℂ) :
    flC_D f V K (a • v + b • v') (a • k + b • k') = a * flC_D f V K v k + b * flC_D f V K v' k' := (flC_comb h hk hk' a b).deriv
/-- The derivative in `fl_Par.dstep`. -/
theorem flC_der (h : flC_An q g f V K) (v : st_Pot L N) {k : st_Act L N j} (hk : flC_Dir q g k) :
    st_der (m := 1) (n := 0) f V K (fun _ => v) (fun _ => 0) + st_der (m := 0) (n := 1) f V K (fun _ => 0) (fun _ => k) = flC_D f V K v k := by
  have a := flC_hd h v (flC_dir_zero (q := q) (g := g))
  have b := flC_hd h 0 hk
  simp only [smul_zero, add_zero] at a b
  rw [flA_der10 (dV := fun _ => v) (dK := fun _ => 0) a, flA_der01 (dV := fun _ => 0) (dK := fun _ => k) b]
  have := flC_lin h v 0 (flC_dir_zero (q := q) (g := g)) hk 1 1
  simpa using this.symm

theorem flC_sec {v : st_Pot L N} {k : st_Act L N j} (h : AnalyticAt ℂ (st_line f V K (fun _ : Fin 1 => v) fun _ : Fin 1 => k) 0)
    (h2 : AnalyticAt ℂ (st_line f V K (fun _ : Fin 2 => v) fun _ : Fin 0 => 0) 0) (h3 : AnalyticAt ℂ (st_line f V K (fun _ : Fin 0 => 0) fun _ : Fin 2 => k) 0)
    (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => deriv (fun w : ℂ => f (V + ((s - t : ℝ) : ℂ) • ((a : ℂ) • v) + w • ((a : ℂ) • v)) (K + ((s - t : ℝ) : ℂ) • ((b : ℂ) • k) + w • ((b : ℂ) • k))) 0)
      ((a : ℂ) ^ 2 * st_der f V K (fun _ : Fin 2 => v) (fun _ : Fin 0 => 0) + 2 * a * b * st_der f V K (fun _ : Fin 1 => v) (fun _ : Fin 1 => k) +
        (b : ℂ) ^ 2 * st_der f V K (fun _ : Fin 0 => 0) (fun _ : Fin 2 => k)) t := by
  set H := st_line f V K (fun _ : Fin 1 => v) fun _ : Fin 1 => k with hH
  let e1 : Fin 1 ⊕ Fin 1 → ℂ := Pi.single (.inl 0) 1
  let e2 : Fin 1 ⊕ Fin 1 → ℂ := Pi.single (.inr 0) 1
  have m12 : st_der f V K (fun _ : Fin 1 => v) (fun _ : Fin 1 => k) = fderiv ℂ (fderiv ℂ H) 0 e1 e2 := iteratedFDeriv_two_apply _ _ _
  have m21 : fderiv ℂ (fderiv ℂ H) 0 e2 e1 = fderiv ℂ (fderiv ℂ H) 0 e1 e2 := by
    have : IsSymmSndFDerivAt ℂ H 0 := (h.contDiffAt (n := ⊤)).isSymmSndFDerivAt (by simp)
    exact this _ _
  have m11 : st_der f V K (fun _ : Fin 2 => v) (fun _ : Fin 0 => 0) = fderiv ℂ (fderiv ℂ H) 0 e1 e1 := by
    have i1 : st_der f V K (fun _ : Fin 2 => v) (fun _ : Fin 0 => 0) = _ := iteratedFDeriv_two_apply _ _ _
    rw [i1]
    have x := stH_ln2 h2 (Pi.single (.inl 0) 1) (Pi.single (.inl 1) 1) 0
    have y := stH_ln2 h e1 e1 0
    refine x.unique (y.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
    dsimp only
    congr 1; funext w
    simp [-Complex.coe_smul, st_line, Fin.sum_univ_two, hH, e1, add_assoc, add_smul]
  have m22 : st_der f V K (fun _ : Fin 0 => 0) (fun _ : Fin 2 => k) = fderiv ℂ (fderiv ℂ H) 0 e2 e2 := by
    have i1 : st_der f V K (fun _ : Fin 0 => 0) (fun _ : Fin 2 => k) = _ := iteratedFDeriv_two_apply _ _ _
    rw [i1]
    have x := stH_ln2 h3 (Pi.single (.inr 0) 1) (Pi.single (.inr 1) 1) 0
    have y := stH_ln2 h e2 e2 0
    refine x.unique (y.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
    dsimp only
    congr 1; funext w
    simp [-Complex.coe_smul, st_line, Fin.sum_univ_two, hH, e2, add_assoc, add_smul]
  have z := stH_ln2 h ((a : ℂ) • e1 + (b : ℂ) • e2) ((a : ℂ) • e1 + (b : ℂ) • e2) t
  have ev : fderiv ℂ (fderiv ℂ H) 0 ((a : ℂ) • e1 + (b : ℂ) • e2) ((a : ℂ) • e1 + (b : ℂ) • e2) =
      (a : ℂ) ^ 2 * st_der f V K (fun _ : Fin 2 => v) (fun _ : Fin 0 => 0) + 2 * a * b * st_der f V K (fun _ : Fin 1 => v) (fun _ : Fin 1 => k) +
        (b : ℂ) ^ 2 * st_der f V K (fun _ : Fin 0 => 0) (fun _ : Fin 2 => k) := by
    rw [m11, m22, m12]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, m21]; ring
  rw [ev] at z
  refine z.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  congr 1; funext w
  simp [-Complex.coe_smul, st_line, hH, e1, e2, smul_smul, add_smul, mul_comm, mul_left_comm, add_assoc]
end
end Rg
