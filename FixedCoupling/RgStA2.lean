import FixedCoupling.RgStA1
import FixedCoupling.RgLat3
/-!
# Package 1, part 2: the heat operator on the algebra of polynomials. Spec1b, Spec1c, Spec1d
`stA_Pol σ`: the algebra of all polynomial functions of the field. `stA_Th c S`: `e^{cΔ_S}` on it, a group in `c` and additive in `S`
(`stA_Th_add`), no positivity needed. `stA_Th_heat`: it is `st_heat` for degree at most 19.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
section alg
variable (σ : Type*) [Fintype σ] [DecidableEq σ]
/-- The algebra of polynomials, as functions of the field. -/
def stA_Pol : Subalgebra ℂ ((σ → ℝ) → ℂ) where
  carrier := {F | ∃ k, mom_pol k F}
  mul_mem' := fun ⟨k, hF⟩ ⟨m, hG⟩ => ⟨k + m + 1, stA_pol_mul _ k m rfl (stA_pol_mono (by omega) hF) (stA_pol_mono (by omega) hG)⟩
  add_mem' := fun ⟨k, hF⟩ ⟨m, hG⟩ => ⟨max k m, stA_pol_add (stA_pol_mono (le_max_left _ _) hF) (stA_pol_mono (le_max_right _ _) hG)⟩
  algebraMap_mem' := fun a => ⟨1, stA_pol_const a⟩
variable {σ}
noncomputable instance stA_alg : Algebra ℝ (stA_Pol σ) := Subalgebra.algebra' _
lemma stA_dd_add {F G : (σ → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (v) : stA_dd v (F + G) = stA_dd v F + stA_dd v G := by
  funext φ; simp only [stA_dd, Pi.add_apply]
  rw [fderiv_add (hF.differentiable (by simp) φ) (hG.differentiable (by simp) φ)]; rfl
lemma stA_dd_csmul {F : (σ → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) (a : ℂ) (v) : stA_dd v (a • F) = a • stA_dd v F := by
  funext φ; simp only [stA_dd, Pi.smul_apply]
  rw [fderiv_const_smul (hF.differentiable (by simp) φ)]; rfl
lemma stA_dd_rsmul {F : (σ → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) (a : ℝ) (v) : stA_dd v (a • F) = a • stA_dd v F := by
  funext φ; simp only [stA_dd, Pi.smul_apply]
  rw [fderiv_const_smul (hF.differentiable (by simp) φ)]; rfl
lemma stA_dd_pol {k : ℕ} {F : (σ → ℝ) → ℂ} (hF : mom_pol k F) (v) : mom_pol (k - 1) (stA_dd v F) := by
  rcases k with _ | k
  · rw [stA_pol_zero.1 hF]
    have : stA_dd v (0 : (σ → ℝ) → ℂ) = 0 := by funext φ; simp only [stA_dd]; rw [show (0 : (σ → ℝ) → ℂ) = fun _ => 0 from rfl, fderiv_fun_const]; rfl
    rw [this]; exact stA_pol_z _
  · exact (stA_pol_succ.1 hF).2 v
lemma stA_two {F : (σ → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) (φ v w) : iteratedFDeriv ℝ 2 F φ ![v, w] = stA_dd v (stA_dd w F) φ := by
  have := stA_dd_iter hF w 1 φ ![v]
  rw [iteratedFDeriv_one_apply] at this
  rw [show (![v, w] : Fin 2 → σ → ℝ) = Fin.snoc ![v] w by funext i; fin_cases i <;> rfl, ← this]; rfl
lemma stA_dd_comm {F : (σ → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) (v w) : stA_dd v (stA_dd w F) = stA_dd w (stA_dd v F) := by
  funext φ
  rw [← stA_two hF, ← stA_two hF, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- `∂_v` on polynomials. -/
noncomputable def stA_Dv (v : σ → ℝ) : Module.End ℝ (stA_Pol σ) where
  toFun F := ⟨stA_dd v F.1, F.2.choose - 1, stA_dd_pol F.2.choose_spec v⟩
  map_add' F G := Subtype.ext (stA_dd_add F.2.choose_spec.1 G.2.choose_spec.1 v)
  map_smul' a F := Subtype.ext (stA_dd_rsmul F.2.choose_spec.1 a v)
lemma stA_Dv_comm (v w : σ → ℝ) : Commute (stA_Dv v) (stA_Dv w) := LinearMap.ext fun F => Subtype.ext (stA_dd_comm F.2.choose_spec.1 v w)
/-- `Δ_S` on polynomials. -/
noncomputable def stA_Lp (S : Matrix σ σ ℝ) : Module.End ℝ (stA_Pol σ) := ∑ x, ∑ y, S x y • (stA_Dv (Pi.single x 1) * stA_Dv (Pi.single y 1))
lemma stA_Lp_add (S S' : Matrix σ σ ℝ) : stA_Lp (S + S') = stA_Lp S + stA_Lp S' := by
  simp only [stA_Lp, Matrix.add_apply, add_smul, sum_add_distrib]
lemma stA_Lp_comm (S S' : Matrix σ σ ℝ) : Commute (stA_Lp S) (stA_Lp S') := by
  refine Commute.sum_left _ _ _ fun x _ => Commute.sum_left _ _ _ fun y _ => Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ => ?_
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  have h := fun v w : σ → ℝ => stA_Dv_comm v w
  exact ((h _ _).mul_right (h _ _)).mul_left ((h _ _).mul_right (h _ _))
lemma stA_Lp_val (S : Matrix σ σ ℝ) (F : stA_Pol σ) : (stA_Lp S F).1 = mom_Dl S F.1 := by
  funext φ
  have e : (stA_Lp S F).1 = ∑ x, ∑ y, S x y • stA_dd (Pi.single x 1) (stA_dd (Pi.single y 1) F.1) := by
    simp only [stA_Lp, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]; rfl
  rw [e]
  simp only [Finset.sum_apply, Pi.smul_apply, mom_Dl, stA_two F.2.choose_spec.1]
lemma stA_Lp_deg (S : Matrix σ σ ℝ) {k : ℕ} (F : stA_Pol σ) (hF : mom_pol k F.1) : mom_pol (k - 2) (stA_Lp S F).1 := by
  have e : (stA_Lp S F).1 = ∑ x, ∑ y, S x y • stA_dd (Pi.single x 1) (stA_dd (Pi.single y 1) F.1) := by
    simp only [stA_Lp, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]; rfl
  rw [e]
  refine stA_pol_sum _ fun x _ => stA_pol_sum _ fun y _ => ?_
  have := stA_dd_pol (stA_dd_pol hF (Pi.single y 1)) (Pi.single x 1)
  rw [Nat.sub_sub] at this
  exact this.smul (S x y)
lemma stA_cLp_deg (S : Matrix σ σ ℝ) (c : ℝ) {k : ℕ} (F : stA_Pol σ) (hF : mom_pol k F.1) : mom_pol (k - 2) ((c • stA_Lp S) F).1 :=
  (stA_Lp_deg S F hF).smul c
lemma stA_cLp_pow_deg (S : Matrix σ σ ℝ) (c : ℝ) (m : ℕ) {k : ℕ} (F : stA_Pol σ) (hF : mom_pol k F.1) : mom_pol (k - 2 * m) (((c • stA_Lp S) ^ m) F).1 := by
  induction m with
  | zero => exact hF
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have := stA_cLp_deg S c _ ih
    rwa [show k - 2 * (m + 1) = k - 2 * m - 2 by omega]
lemma stA_cLp_zero (S : Matrix σ σ ℝ) (c : ℝ) {m k : ℕ} (h : k ≤ 2 * m) (F : stA_Pol σ) (hF : mom_pol k F.1) : ((c • stA_Lp S) ^ m) F = 0 := by
  have := stA_cLp_pow_deg S c m F hF
  rw [Nat.sub_eq_zero_of_le h] at this
  exact Subtype.ext (stA_pol_zero.1 this)
lemma stA_nil (S : Matrix σ σ ℝ) (c : ℝ) (F : stA_Pol σ) : ∃ n, ((c • stA_Lp S) ^ n) F = 0 :=
  ⟨F.2.choose, stA_cLp_zero S c (by omega) F F.2.choose_spec⟩
/-- `e^{cΔ_S}` on polynomials. -/
noncomputable def stA_Th (c : ℝ) (S : Matrix σ σ ℝ) : stA_Pol σ →ₗ[ℝ] stA_Pol σ := lat_exp (c • stA_Lp S) (stA_nil S c)
lemma stA_nil2 (S S' : Matrix σ σ ℝ) (c c' : ℝ) (F : stA_Pol σ) : ∃ n, ∀ i j, n ≤ i + j → ((c • stA_Lp S) ^ i) (((c' • stA_Lp S') ^ j) F) = 0 := by
  obtain ⟨k, hk⟩ := F.2
  refine ⟨k, fun i j h => ?_⟩
  exact stA_cLp_zero S c (k := k - 2 * j) (by omega) _ (stA_cLp_pow_deg S' c' j F hk)
theorem stA_Th_add (S S' : Matrix σ σ ℝ) (c : ℝ) (F : stA_Pol σ) : stA_Th c (S + S') F = stA_Th c S (stA_Th c S' F) := by
  have e : c • stA_Lp (S + S') = c • stA_Lp S + c • stA_Lp S' := by rw [stA_Lp_add, smul_add]
  have h := lat_exp_add (a := c • stA_Lp S) (b := c • stA_Lp S') (((stA_Lp_comm S S').smul_left c).smul_right c) (stA_nil2 S S' c c)
    (stA_nil S c) (stA_nil S' c) (by rw [← e]; exact stA_nil _ c) F
  simp only [← e] at h; exact h
lemma stA_Th_zero (S : Matrix σ σ ℝ) (F : stA_Pol σ) : stA_Th 0 S F = F := by
  have h : ((0 : ℝ) • stA_Lp S) ^ 1 = 0 := by simp
  rw [stA_Th, lat_exp_eq (stA_nil S 0) (n := 1) (by rw [h]; rfl)]; simp [lat_eN]
theorem stA_Th_addc (S : Matrix σ σ ℝ) (c c' : ℝ) (F : stA_Pol σ) : stA_Th (c + c') S F = stA_Th c S (stA_Th c' S F) := by
  have e : (c + c') • stA_Lp S = c • stA_Lp S + c' • stA_Lp S := add_smul _ _ _
  have h := lat_exp_add (a := c • stA_Lp S) (b := c' • stA_Lp S) (((stA_Lp_comm S S).smul_left c).smul_right c') (stA_nil2 S S c c')
    (stA_nil S c) (stA_nil S c') (by rw [← e]; exact stA_nil _ _) F
  simp only [← e] at h; exact h
theorem stA_Th_inv (S : Matrix σ σ ℝ) (c : ℝ) (F : stA_Pol σ) : stA_Th c S (stA_Th (-c) S F) = F := by
  rw [← stA_Th_addc, add_neg_cancel, stA_Th_zero]
/-- `e^{½Δ_S}` as an equivalence, for `lat_F`, `lat_Wrec`, `lat_pert`. -/
noncomputable def stA_Te (S : Matrix σ σ ℝ) : stA_Pol σ ≃ₗ[ℝ] stA_Pol σ :=
  LinearEquiv.ofLinearMap (stA_Th (1 / 2) S) (stA_Th (-(1 / 2)) S) (LinearMap.ext fun F => stA_Th_inv S _ F)
    (LinearMap.ext fun F => by have := stA_Th_inv S (-(1 / 2)) F; rwa [neg_neg] at this)
lemma stA_Te_add (S S' : Matrix σ σ ℝ) : stA_Te (S' + S) = (stA_Te S).trans (stA_Te S') :=
  LinearEquiv.ext fun F => stA_Th_add S' S (1 / 2) F
lemma stA_pow_val (S : Matrix σ σ ℝ) (m : ℕ) (F : stA_Pol σ) : ((stA_Lp S ^ m) F).1 = (mom_Dl S)^[m] F.1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, stA_Lp_val, ih, Function.iterate_succ_apply']
/-- The operator on the algebra is the truncated series. -/
theorem stA_Th_val (c : ℝ) (S : Matrix σ σ ℝ) {K : ℕ} (F : stA_Pol σ) (hF : mom_pol (2 * K) F.1) : (stA_Th c S F).1 = mom_eDl c S K F.1 := by
  rw [stA_Th, lat_exp_eq (stA_nil S c) (stA_cLp_zero S c le_rfl F hF), lat_eN]
  funext φ
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, mom_eDl]
  refine sum_congr rfl fun m _ => ?_
  rw [smul_pow, ← stA_pow_val]
  change ((m.factorial : ℝ)⁻¹ • (c ^ m • ((stA_Lp S ^ m) F).1 φ)) = _
  rw [smul_smul]; congr 1; ring
/-- Degrees are preserved. -/
theorem stA_Th_deg (c : ℝ) (S : Matrix σ σ ℝ) {k : ℕ} (F : stA_Pol σ) (hF : mom_pol k F.1) : mom_pol k (stA_Th c S F).1 := by
  rw [stA_Th, lat_exp_eq (stA_nil S c) (stA_cLp_zero S c (m := k) (by omega) F hF), lat_eN]
  simp only [AddSubmonoidClass.coe_finsetSum]
  exact stA_pol_sum _ fun m _ => (stA_pol_mono (Nat.sub_le _ _) (stA_cLp_pow_deg S c m F hF)).smul _
/-- Complex scalars. -/
theorem stA_Th_csmul (c : ℝ) (S : Matrix σ σ ℝ) (a : ℂ) (F : stA_Pol σ) : stA_Th c S (a • F) = a • stA_Th c S F := by
  have h1 : ∀ F : stA_Pol σ, (c • stA_Lp S) (a • F) = a • (c • stA_Lp S) F := fun F => by
    have hD : ∀ (v : σ → ℝ) (F : stA_Pol σ), stA_Dv v (a • F) = a • stA_Dv v F := fun v F => Subtype.ext (stA_dd_csmul F.2.choose_spec.1 a v)
    simp only [stA_Lp, LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp, hD, smul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [smul_comm (S x y) a, smul_comm c a]
  have h2 : ∀ (m : ℕ) (F : stA_Pol σ), ((c • stA_Lp S) ^ m) (a • F) = a • ((c • stA_Lp S) ^ m) F := fun m F => by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, h1]; rfl
  obtain ⟨n, hn⟩ := stA_nil S c F
  rw [stA_Th, lat_exp_eq (stA_nil S c) hn, lat_exp_eq (stA_nil S c) (n := n) (by rw [h2, hn, smul_zero]), lat_eN, lat_eN, smul_sum]
  exact sum_congr rfl fun m _ => by rw [h2, smul_comm]
/-- Parity. -/
lemma stA_fd_neg (F : (σ → ℝ) → ℂ) (φ v : σ → ℝ) : fderiv ℝ (fun φ => F (-φ)) φ v = -(fderiv ℝ F (-φ) v) := by
  have := fderiv_comp_smul (𝕜 := ℝ) (-1 : ℝ) (f := F) (x := φ)
  simp only [neg_one_smul] at this
  rw [this]; rfl
theorem stA_Dl_even (S : Matrix σ σ ℝ) {F : (σ → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) (h : ∀ φ, F (-φ) = F φ) (φ) : mom_Dl S F (-φ) = mom_Dl S F φ := by
  have o : ∀ (v φ), stA_dd v F (-φ) = -stA_dd v F φ := fun v φ => by
    have e : F = fun φ => F (-φ) := funext fun φ => (h φ).symm
    simp only [stA_dd]
    rw [show fderiv ℝ F φ = fderiv ℝ (fun φ => F (-φ)) φ by rw [← e], stA_fd_neg, neg_neg]
  have o2 : ∀ (v w φ), stA_dd v (stA_dd w F) (-φ) = stA_dd v (stA_dd w F) φ := fun v w φ => by
    have e : stA_dd w F = fun φ => -stA_dd w F (-φ) := funext fun φ => by rw [o, neg_neg]
    conv_rhs => rw [e, stA_dd, fderiv_fun_neg]
    change _ = -(fderiv ℝ (fun φ => stA_dd w F (-φ)) φ v)
    rw [stA_fd_neg, neg_neg]; rfl
  simp only [mom_Dl, stA_two hF, o2]
end alg

section spec
variable {L N : ℕ} [NeZero L]
abbrev stA_R (L N : ℕ) [NeZero L] := stA_Pol (norm_Site 4 (L ^ N))
/-- A polynomial as an element of the algebra. -/
def stA_mk {k : ℕ} {F : st_Fn L N} (hF : mom_pol k F) : stA_R L N := ⟨F, k, hF⟩
theorem stA_Th_heat (c : ℝ) (C : st_Cov L N) (F : stA_R L N) (hF : mom_pol 20 F.1) : (stA_Th c C F).1 = st_heat c C F.1 :=
  stA_Th_val c C F hF
theorem stA_heat_even {C : st_Cov L N} (hC : C.PosSemidef) (c : ℝ) {F : st_Fn L N} (hF : mom_pol 20 F) (h : ∀ φ, F (-φ) = F φ) (φ) :
    st_heat c C F (-φ) = st_heat c C F φ := by
  have : ∀ m φ, (mom_Dl C)^[m] F (-φ) = (mom_Dl C)^[m] F φ := fun m => by
    induction m with
    | zero => exact h
    | succ m ih => rw [Function.iterate_succ_apply']; exact stA_Dl_even C (mom_Dl_iter_pol hC hF m).1 ih
  simp only [st_heat, mom_eDl, this]
theorem stA_heat_deg (c : ℝ) (C : st_Cov L N) {k : ℕ} (hk : k ≤ 20) {F : st_Fn L N} (hF : mom_pol k F) : mom_pol k (st_heat c C F) := by
  have := stA_Th_deg c C (stA_mk hF) hF
  rwa [stA_Th_heat c C _ (stA_pol_mono hk hF)] at this
theorem stA_heat_add (c : ℝ) (C C' : st_Cov L N) {F : st_Fn L N} (hF : mom_pol 20 F) : st_heat c (C + C') F = st_heat c C (st_heat c C' F) := by
  have := congrArg Subtype.val (stA_Th_add C C' c (stA_mk hF))
  rw [stA_Th_heat c _ _ hF, stA_Th_heat c C _ (stA_Th_deg c C' _ hF), stA_Th_heat c C' _ hF] at this; exact this
theorem stA_heat_inv (c : ℝ) (C : st_Cov L N) {F : st_Fn L N} (hF : mom_pol 20 F) : st_heat c C (st_heat (-c) C F) = F := by
  have := congrArg Subtype.val (stA_Th_inv C c (stA_mk hF))
  rw [stA_Th_heat c C _ (stA_Th_deg _ C _ hF), stA_Th_heat _ C _ hF] at this; exact this
theorem stA_heat_lin (c : ℝ) (C : st_Cov L N) (a : ℂ) {F G : st_Fn L N} (hF : mom_pol 20 F) (hG : mom_pol 20 G) :
    st_heat c C (a • F + G) = a • st_heat c C F + st_heat c C G := by
  have := congrArg Subtype.val ((map_add (stA_Th c C) (a • stA_mk hF) (stA_mk hG)).trans (congrArg (· + _) (stA_Th_csmul c C a (stA_mk hF))))
  rw [stA_Th_heat c C _ (stA_pol_add (stA_pol_smul hF a) hG)] at this
  change _ = a • (stA_Th c C (stA_mk hF)).1 + (stA_Th c C (stA_mk hG)).1 at this
  rw [stA_Th_heat c C _ hF, stA_Th_heat c C _ hG] at this; exact this
/-- `F_C` in the algebra. -/
theorem stA_FC_val (C : st_Cov L N) {A A' : stA_R L N} (hA : mom_pol 5 A.1) (hA' : mom_pol 5 A'.1) : (lat_F (R := stA_R L N) (stA_Te C) A A').1 = st_FC C A.1 A'.1 := by
  have h1 := stA_Th_deg (-(1 / 2)) C A hA
  have h2 := stA_Th_deg (-(1 / 2)) C A' hA'
  have h3 : mom_pol 20 ((stA_Th (-(1 / 2)) C A).1 * (stA_Th (-(1 / 2)) C A').1) := stA_mul (a := 4) (b := 4) (by omega) h1 h2
  change (stA_Th (1 / 2) C (stA_Th (-(1 / 2)) C A * stA_Th (-(1 / 2)) C A')).1 - A.1 * A'.1 = _
  rw [stA_Th_heat _ C _ h3]
  change st_heat (1 / 2) C ((stA_Th (-(1 / 2)) C A).1 * (stA_Th (-(1 / 2)) C A').1) - _ = _
  rw [stA_Th_heat _ C _ (stA_pol_mono (by omega) hA), stA_Th_heat _ C _ (stA_pol_mono (by omega) hA')]; rfl
theorem stA_FC_pol (C : st_Cov L N) {A A' : st_Fn L N} (hA : mom_pol 5 A) (hA' : mom_pol 5 A') : mom_pol 9 (st_FC C A A') := by
  have h1 := stA_heat_deg (-(1 / 2)) C (by omega) hA
  have h2 := stA_heat_deg (-(1 / 2)) C (by omega) hA'
  have h3 := stA_heat_deg (1 / 2) C (by omega) (stA_mul (a := 4) (b := 4) (k := 9) (by omega) h1 h2)
  have := stA_pol_add h3 (stA_pol_smul (stA_mul (a := 4) (b := 4) (k := 9) (by omega) hA hA') (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at this
theorem stA_FC_comm (C : st_Cov L N) (A A' : st_Fn L N) : st_FC C A A' = st_FC C A' A := by unfold st_FC; rw [mul_comm A, mul_comm (st_heat _ C A)]
theorem stA_FC_lin (C : st_Cov L N) (a : ℂ) {F G A : st_Fn L N} (hF : mom_pol 5 F) (hG : mom_pol 5 G) (hA : mom_pol 5 A) :
    st_FC C (a • F + G) A = a • st_FC C F A + st_FC C G A := by
  have m : ∀ {F : st_Fn L N}, mom_pol 5 F → mom_pol 20 F := fun h => stA_pol_mono (by omega) h
  have d : ∀ {F G : st_Fn L N}, mom_pol 5 F → mom_pol 5 G → mom_pol 20 (F * G) := fun h h' => stA_mul (a := 4) (b := 4) (by omega) h h'
  have h := fun {F : st_Fn L N} (hF : mom_pol 5 F) => stA_heat_deg (-(1 / 2)) C (by omega) hF
  unfold st_FC
  rw [stA_heat_lin _ C a (m hF) (m hG), add_mul, smul_mul_assoc, stA_heat_lin _ C a (d (h hF) (h hA)) (d (h hG) (h hA)), add_mul, smul_mul_assoc]
  module

/-- **Spec1b.** -/
theorem st_1b : Spec1b := fun _ _ C C' hC _ c _ hF =>
  ⟨fun _ hk h => stA_heat_deg c C hk h, stA_heat_add c C C' hF, stA_heat_inv c C hF, stA_heat_even hC c hF⟩
/-- **Spec1c.** -/
theorem st_1c : Spec1c := fun _ _ C _ c a F G A hF hG => ⟨stA_heat_lin c C a hF hG, fun h1 h2 h3 => ⟨stA_FC_lin C a h1 h2 h3, by
  rw [stA_FC_comm C A, stA_FC_comm C A, stA_FC_comm C A]; exact stA_FC_lin C a h1 h2 h3⟩⟩
/-- **Spec1d.** -/
theorem st_1d : Spec1d := fun E _ Γ hΓ => ⟨fun _ hF => st_E_heat hΓ hF, fun (A A' : E.Fn) hA hA' => by
  have m : ∀ {F : E.Fn}, mom_pol 5 F → mom_pol 20 F := fun h => stA_pol_mono (by omega) h
  have h1 := stA_heat_deg (1 / 2) Γ (by omega) hA
  have h2 := stA_heat_deg (1 / 2) Γ (by omega) hA'
  have i := fun {F : E.Fn} (hF : mom_pol 20 F) => stA_heat_inv (-(1 / 2)) Γ hF
  simp only [neg_neg] at i
  rw [st_Cv, st_E_heat hΓ (m hA), st_E_heat hΓ (m hA'), st_E_heat hΓ (stA_mul (a := 4) (b := 4) (by omega) hA hA'), st_FC, i (m hA), i (m hA')]⟩
end spec
end Rg
