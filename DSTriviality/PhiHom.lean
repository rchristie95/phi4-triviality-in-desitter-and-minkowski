module

public import DSTriviality.HomIneq

/-!
# The curvature of the magnetization for `φ⁴`

`phi_hom`: the limit of large blocks in `blk_hom`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.GS

open Current Src
open PhiFour (nsq pair)
open Spin (Tm G G4 ising ising_law Law)

variable {V : Type} [Fintype V] [DecidableEq V] {l mu : ℝ}

/-- Expectations in a field converge. -/
lemma st_lim (hl : 0 < l) (K : Matrix V V ℝ) (h : V → ℝ) {f : (V → ℝ) → ℝ} (fc : Continuous f) (hf : Tm nsq f) :
    Tendsto (fun b => ∫ φ, f φ ∂st (bl l mu b) K h) atTop (𝓝 (∫ φ, f φ ∂st (nphi l mu) K h)) := by
  have lc : Continuous (lin h) := by unfold lin; fun_prop
  have lt : Tm (nsq (ι := V)) fun φ => Real.exp (lin h φ) := by
    have := tm_exp_lin (0 : Matrix V V ℝ) h
    have e : ∀ φ : V → ℝ, pair (0 : Matrix V V ℝ) φ = 0 := fun φ => by unfold pair; simp
    simpa only [e, zero_add] using this
  have e : ∀ b, ∫ φ, f φ ∂st (bl l mu b) K h = Spin.ev (bl l mu b) K (fun φ => f φ * Real.exp (lin h φ)) / Spin.ev (bl l mu b) K fun φ => Real.exp (lin h φ) := fun b =>
    st_evl (blk_law _ _ _) K h f
  simp only [e]
  rw [st_evl (nphi_law hl) K h f]
  refine (ev_lim hl K (fc.mul lc.rexp) (hf.mul lt)).div (ev_lim hl K lc.rexp lt) ?_
  have := zz_pos (nphi_law (mu := mu) hl) K h
  refine (div_pos ?_ (Spin.Z_pos (nphi_law hl) K)).ne'
  refine this.trans_eq (integral_congr_ae (ae_of_all _ fun φ => ?_))
  simp only []
  rw [← Real.exp_add, add_comm]

variable {M Q : Matrix V V ℝ} {o : V}

lemma mg_lim (hl : 0 < l) (s h : ℝ) : Tendsto (fun b => mg (bl l mu b) M Q o s h) atTop (𝓝 (mg (nphi l mu) M Q o s h)) :=
  st_lim hl _ _ (by fun_prop) (Spin.tm_coord o)

lemma mg1_lim (hl : 0 < l) (s h : ℝ) : Tendsto (fun b => mg1 (bl l mu b) M Q o s h) atTop (𝓝 (mg1 (nphi l mu) M Q o s h)) :=
  tendsto_finsetSum _ fun y _ => (st_lim hl _ _ (by fun_prop) ((Spin.tm_coord o).mul (Spin.tm_coord y))).sub
    ((st_lim hl _ _ (by fun_prop) (Spin.tm_coord o)).mul (st_lim hl _ _ (by fun_prop) (Spin.tm_coord y)))

lemma mg2_lim (hl : 0 < l) (s h : ℝ) : Tendsto (fun b => mg2 (bl l mu b) M Q o s h) atTop (𝓝 (mg2 (nphi l mu) M Q o s h)) := by
  refine tendsto_finsetSum _ fun y _ => tendsto_finsetSum _ fun z _ => ?_
  have a := fun {f : (V → ℝ) → ℝ} (fc : Continuous f) (hf : Tm nsq f) => st_lim (mu := mu) hl (Ks M Q s) (fun _ => h) fc hf
  have c := fun x : V => a (by fun_prop) (Spin.tm_coord x)
  have d := fun x y : V => a (by fun_prop) ((Spin.tm_coord x).mul (Spin.tm_coord y))
  exact ((((a (by fun_prop) ((Spin.tm_coord o).mul ((Spin.tm_coord y).mul (Spin.tm_coord z)))).sub ((d o y).mul (c z))).sub ((d o z).mul (c y))).sub ((c o).mul (d y z))).add
    ((((c o).mul (c y)).mul (c z)).const_mul 2)

lemma mgD_lim (hl : 0 < l) (s h : ℝ) : Tendsto (fun b => mgD (bl l mu b) M Q o s h) atTop (𝓝 (mgD (nphi l mu) M Q o s h)) := by
  refine (tendsto_finsetSum _ fun y _ => tendsto_finsetSum _ fun z _ => ?_).const_mul _
  have a := fun {f : (V → ℝ) → ℝ} (fc : Continuous f) (hf : Tm nsq f) => st_lim (mu := mu) hl (Ks M Q s) (fun _ => h) fc hf
  exact ((a (by fun_prop) ((Spin.tm_coord o).mul ((Spin.tm_coord y).mul (Spin.tm_coord z)))).sub ((a (by fun_prop) (Spin.tm_coord o)).mul (a (by fun_prop) ((Spin.tm_coord y).mul (Spin.tm_coord z))))).const_mul _

/-- **`φ⁴`.** -/
theorem phi_hom (hl : 0 < l) (mu : ℝ) {J : V → V → ℝ≥0} (sJ : ∀ x y, J x y = J y x) (H : Hom (mJ J) 1 o 1 0) {h : ℝ} (h0 : 0 < h) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) :
    h * (mg2 (nphi l mu) (mJ J) 1 o 0 h + 2 * δ * (12 * l) * (mg1 (nphi l mu) (mJ J) 1 o 0 h ^ 2 * mgD (nphi l mu) (mJ J) 1 o 0 h))
      ≤ 2 * δ ^ 2 * (7 * (12 * l) ^ 2 * (∑ y, G (nphi l mu) (mJ J) o y ^ 2) + 12 * l) * mg1 (nphi l mu) (mJ J) 1 o 0 0 ^ 2 * mg (nphi l mu) (mJ J) 1 o 0 h ^ 2 := by
  set ν := mu * al l ^ 2 with hν
  have a0 := al_pos hl
  have a4 := al_four hl
  obtain ⟨N, hN⟩ := eventually_atTop.1 (den_pos ν)
  set α : ℕ → ℝ := fun k => 1 / (al l ^ 4 * (1 + ν / be k ^ 2)) with hα
  have c1 : Tendsto α atTop (𝓝 (12 * l)) := by
    have : Tendsto α atTop (𝓝 (1 / (al l ^ 4 * (1 + 0)))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp be_top)))) (by positivity)
    convert this using 2
    field_simp
    linarith
  have c2 : Tendsto (fun k => al l ^ 4 * α k ^ 2) atTop (𝓝 (12 * l)) := by
    have := (c1.pow 2).const_mul (al l ^ 4)
    convert this using 2
    linear_combination (-(144 * l) : ℝ) * a4
  have lB : Tendsto (fun k => ∑ y, G (bl l mu k) (mJ J) o y ^ 2) atTop (𝓝 (∑ y, G (nphi l mu) (mJ J) o y ^ 2)) :=
    tendsto_finsetSum _ fun y _ => (ev_lim hl _ (by fun_prop) ((Spin.tm_coord _).mul (Spin.tm_coord _))).pow 2
  refine le_of_tendsto_of_tendsto (((mg2_lim hl 0 h).add ((c1.const_mul (2 * δ)).mul (((mg1_lim hl 0 h).pow 2).mul (mgD_lim hl 0 h)))).const_mul h)
    ((((((c1.pow 2).const_mul 7).mul lB).add c2).const_mul (2 * δ ^ 2)).mul ((mg1_lim hl 0 0).pow 2) |>.mul ((mg_lim hl 0 h).pow 2)) ?_
  filter_upwards [eventually_ge_atTop (max N 2)] with k hk
  obtain ⟨b0, hp⟩ := hN k ((le_max_left _ _).trans hk)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = th ν k := ⟨⟨th ν k, one_div_nonneg.2 hp.le⟩, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0, (q : ℝ) = al l / be k ^ 3 := ⟨⟨al l / be k ^ 3, div_nonneg a0.le (pow_pos b0 _).le⟩, rfl⟩
  have q0 : 0 < q := by rw [← NNReal.coe_pos, hq]; positivity
  have m := blk_hom sJ H ((le_max_right _ _).trans hk) θ q q0 h0 δ0 δ1
  rw [hθ, hq] at m
  have q' : 0 < 1 + ν / be k ^ 2 := by
    have : 1 + ν / be k ^ 2 = (be k ^ 4 + ν * be k ^ 2) / be k ^ 4 := by field_simp
    rw [this]; positivity
  have t : th ν k = al l ^ 4 * α k / be k ^ 4 := by
    unfold th
    have : be k ^ 4 + ν * be k ^ 2 = be k ^ 4 * (1 + ν / be k ^ 2) := by field_simp
    rw [this, hα]; field_simp
  have n1 : th ν k / ((k : ℝ) ^ 2 * (al l / be k ^ 3) ^ 4) = α k := by rw [t, ← be_four k]; field_simp
  have n2 : th ν k ^ 2 / ((k : ℝ) * (al l / be k ^ 3) ^ 4) = al l ^ 4 * α k ^ 2 := by rw [t, ← be_four k]; field_simp
  rw [n1, n2] at m
  exact m

end DSTriviality.GS
