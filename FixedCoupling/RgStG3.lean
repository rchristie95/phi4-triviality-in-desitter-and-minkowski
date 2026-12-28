import FixedCoupling.RgStG2b
/-!
# Package 7: 7p, the pointwise majorant of Map 3 (`q = 1`, `r = 6`)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open st_Env

theorem stG_Sv0 (E : st_Env) (s : Bool) (b : E.Bk) (φ ζ : E.Fld) (t) : 0 ≤ stG_Sv E s b φ ζ t := by
  have := stG_nz0 E E.j b ζ; have := stG_nz0 E (E.j + 1) b ζ
  unfold stG_Sv; split_ifs
  · have := (stG_R_pos E true 1 {b} (φ + (t : ℝ) • ζ)).le; positivity
  · positivity

theorem stG_R_Sv {E : st_Env} (hE : E.Ok) (s : Bool) (b : E.Bk) (φ ζ : E.Fld) (hφ : s = false → φ = 0) : E.R s 1 {b} (φ + ζ) ≤ stG_Sv E s b φ ζ 1 := by
  have R0 := (stG_R_pos E s 1 {b} (φ + ζ)).le
  cases s
  · have := stG_Sv_ge hE (s := false) (b := b) (φ := φ) (ζ := ζ) 1 (R := 1) (x := 1) (k := 0) (by norm_num) zero_le_one (by simp) le_rfl
    rw [one_mul, pow_zero, mul_one, one_mul] at this
    refine le_trans (le_of_eq ?_) this
    rw [hφ rfl, zero_add]
    simp only [R, Bool.false_eq_true, ite_false, Real.rpow_one, st_RG, norm_G, sum_singleton]; rfl
  · have := stG_Sv_ge hE (s := true) (b := b) (φ := φ) (ζ := ζ) 1 (R := E.R true 1 {b} (φ + ((1 : unitInterval) : ℝ) • ζ)) (x := 0) (k := 0)
      (by norm_num) (by simpa using R0) (by simp) zero_le_one
    simpa using this

theorem stG_R_prod (E : st_Env) (s : Bool) (X : Finset E.Bk) (φ : E.Fld) : E.R s 1 X φ = ∏ b ∈ X, E.R s 1 {b} φ := by
  cases s
  · simp only [R, Bool.false_eq_true, ite_false, Real.rpow_one, st_RG, norm_G, sum_singleton, Real.exp_sum]
  · simp only [R, ite_true]; rw [stG_RcG_prod]

theorem stG_comps_prod {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} (W : Finset α) (f : α → ℝ≥0∞) : ∏ S ∈ comps G W, ∏ b ∈ S, f b = ∏ b ∈ W, f b := by
  conv_rhs => rw [← alg_sup_comps (G := G) W, sup_eq_biUnion]
  rw [prod_biUnion]
  · rfl
  · intro S hS S' hS' hne
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra h
    exact hne (alg_comps_eq_of_inter hS hS' (ne_empty_iff_nonempty.1 h))

/-- The integrand of Map 3 from bounds of its factors. -/
theorem stG_H {E : st_Env} (hE : E.Ok) (h6f : Spec6f) (p : Seminorm ℝ E.Fld) (s : Bool) (hp : ∀ (F : E.Fn) φ, norm_T p F φ ≤ E.T' s F φ)
    {A : E.Pot} {k : E.Act} (hk : st_Adm k) {Y W : Finset E.Bk} (hW : W ⊆ Y) {D : E.Bk → ℝ} {m : Finset E.Bk → ℝ} (φ ζ : E.Fld) (hφ : s = false → φ = 0)
    (hD : ∀ b, 0 ≤ D b) (hm : ∀ S ∈ comps E.G W, 0 ≤ m S)
    (h1 : ∀ b, norm_T p (fun ψ => E.dI A b ψ ζ) φ ≤ ENNReal.ofReal (D b) * ⨆ t, ENNReal.ofReal (stG_Sv E s b φ ζ t))
    (h2 : ∀ S ∈ comps E.G W, E.T' s (k S) (φ + ζ) ≤ ENNReal.ofReal (m S * E.R s 1 S (φ + ζ))) :
    norm_T p (fun ψ => (∏ b ∈ Y \ W, E.dI A b ψ ζ) * ext E.G k W (ψ + ζ)) φ ≤
      ENNReal.ofReal ((∏ b ∈ Y \ W, D b) * ∏ S ∈ comps E.G W, m S) * ⨆ t : E.Bk → unitInterval, ENNReal.ofReal (∏ b ∈ Y, stG_Sv E s b φ ζ (t b)) := by
  have sh : ContDiff ℝ ∞ (fun ψ : E.Fld => ψ + ζ) := contDiff_id.add contDiff_const
  have sd : ∀ b, ContDiff ℝ ∞ (fun ψ => E.dI A b ψ ζ) := fun b => by
    unfold dI
    exact (((h6f E hE 0 A (st_up b)).2.2.2.2.2 b).1.smooth.comp sh).sub (stG_It_smooth h6f hE A b)
  have sk : ∀ S ∈ comps E.G W, ContDiff ℝ ∞ (fun ψ => k S (ψ + ζ)) := fun S hS => (hk.smooth S (alg_mem_comps.1 hS).2.1).comp sh
  have se : ContDiff ℝ ∞ (fun ψ => ext E.G k W (ψ + ζ)) := by
    have : (fun ψ => ext E.G k W (ψ + ζ)) = fun ψ => ∏ S ∈ comps E.G W, k S (ψ + ζ) := by funext ψ; simp only [ext, Finset.prod_apply]
    rw [this]; exact contDiff_prod sk
  set f : E.Bk → ℝ≥0∞ := fun b => ⨆ t, ENNReal.ofReal (stG_Sv E s b φ ζ t) with hf
  have q1 : norm_T p (fun ψ => ∏ b ∈ Y \ W, E.dI A b ψ ζ) φ ≤ ENNReal.ofReal (∏ b ∈ Y \ W, D b) * ∏ b ∈ Y \ W, f b := by
    refine (norm_T_prod_le p _ (fun b _ => sd b) φ).trans ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun b _ => hD b, ← prod_mul_distrib]
    exact Finset.prod_le_prod fun b _ => h1 b
  have q2 : norm_T p (fun ψ => ext E.G k W (ψ + ζ)) φ ≤ ENNReal.ofReal (∏ S ∈ comps E.G W, m S) * ∏ b ∈ W, f b := by
    have : (fun ψ => ext E.G k W (ψ + ζ)) = fun ψ => ∏ S ∈ comps E.G W, k S (ψ + ζ) := by funext ψ; simp only [ext, Finset.prod_apply]
    rw [this]
    refine (norm_T_prod_le p _ sk φ).trans ?_
    rw [ENNReal.ofReal_prod_of_nonneg hm, ← stG_comps_prod (G := E.G) W f, ← prod_mul_distrib]
    refine Finset.prod_le_prod fun S hS => ?_
    refine (hp _ _).trans ?_
    unfold T'
    rw [stG_T_shift (st_Ph E.q E.N E.j (E.H s)) (k S) ζ φ]
    refine (h2 S hS).trans ?_
    rw [ENNReal.ofReal_mul (hm S hS), stG_R_prod, ENNReal.ofReal_prod_of_nonneg fun b _ => (stG_R_pos E s 1 {b} _).le]
    refine mul_le_mul_right (Finset.prod_le_prod fun b _ => ?_) _
    exact (ENNReal.ofReal_le_ofReal (stG_R_Sv hE s b φ ζ hφ)).trans (le_iSup (fun t => ENNReal.ofReal (stG_Sv E s b φ ζ t)) 1)
  refine (norm_T_mul_le p (contDiff_prod fun b _ => sd b) se φ).trans ((mul_le_mul' q1 q2).trans ?_)
  rw [ENNReal.ofReal_mul (prod_nonneg fun b _ => hD b)]
  calc _ = ENNReal.ofReal (∏ b ∈ Y \ W, D b) * ENNReal.ofReal (∏ S ∈ comps E.G W, m S) * ((∏ b ∈ Y \ W, f b) * ∏ b ∈ W, f b) := by ring
    _ = ENNReal.ofReal (∏ b ∈ Y \ W, D b) * ENNReal.ofReal (∏ S ∈ comps E.G W, m S) * ∏ b ∈ Y, f b := by rw [prod_sdiff hW]
    _ ≤ _ := by
      refine mul_le_mul_right ((stG_prod_iSup _ _).trans (iSup_mono fun t => ?_)) _
      rw [ENNReal.ofReal_prod_of_nonneg fun b _ => stG_Sv0 _ _ _ _ _ _]

/-- `g^x ≤ 1/K` with `K` depending also on `ℓ₀, k₀, …` and `c`. -/
theorem stG_gpow' {Φ : st_Env → ℝ → Prop} (K : ℝ → st_Prm → ℕ → ℝ → ℝ) {x : ℝ} (hx : 0 < x) (h : st_lvl1 Φ) :
    st_lvl1 fun E C => Φ E C ∧ (0 < K C E.q E.L E.c → E.g ^ x ≤ (K C E.q E.L E.c)⁻¹) := by
  refine st_lvl1_imp ?_ (st_lvl1_g (fun C q L _ c _ _ _ => if 0 < K C q L c then (K C q L c)⁻¹ ^ (1 / x) else 1)
    (fun C q L _ c _ _ _ => by split_ifs <;> positivity) h)
  rintro E hE C hC ⟨h1, h2⟩
  refine ⟨h1, fun k => ?_⟩
  rw [ite_eq_left k] at h2
  refine (Real.rpow_le_rpow hE.g0.le h2 hx.le).trans_eq ?_
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hx.ne', Real.rpow_one]

theorem stG_Tp_le {E : st_Env} (hE : E.Ok) (h5h : Spec5h) (s : Bool) (F : E.Fn) (φ : E.Fld) :
    norm_T (st_Ph E.q E.N (E.j + 1) (E.Hp s)) F φ ≤ E.T' s F φ := (h5h E hE).2.2.2.2.1 s F φ

/-- `W₊[U](b)` in the norm of scale `j+1`: `K ε² (1 + ‖φ‖)⁶`. -/
theorem stG_Wp {E : st_Env} (hE : E.Ok) {C C₆ C₇ : ℝ} (hC : 1 ≤ C) (k6 : C₆ ≤ C) (k7 : C₇ ≤ C) {A : E.Pot} {γ : ℂ} (hA : E.Vok E.c γ A)
    (f2b : ∀ (s : Bool) (V : E.Pot), E.nvp s V ≤ C₆ * E.nv s V ∧ E.nv s V ≤ C₆ * E.nvp s V ∧
      E.nv true V ≤ C₆ * E.g⁻¹ * E.nv false V ∧ (E.Gd E.c V → E.nv true V ≤ C₆ * (1 + E.B * E.g ^ (1 / 2 : ℝ))) ∧ (E.Gdp E.c V → E.nvp true V ≤ C₆ * (1 + E.B * E.g ^ (1 / 2 : ℝ))))
    (f2f : ∀ (s : Bool) (A A' : E.Pot) (φ : E.Fld) (b : E.Bk), E.Tp s (∑ x ∈ st_bl b, st_Wb (E.w + E.Γ) A A' x) φ ≤
      ENNReal.ofReal (C₇ * E.ra s * E.nvp s A * E.nvp s A' * (1 + E.php s (st_nb 15 (st_up b)) φ) ^ 6)) (s : Bool) (φ : E.Fld) (b : E.Bk) :
    E.Tp s (st_WB (E.w + E.Γ) (E.fU A) b) φ ≤
      ENNReal.ofReal (C ^ 3 * ((E.q.l₀ / E.q.k₀) ^ 2 * C ^ 2 + E.c ^ 2 + 1) * E.ep s ^ 2 * (1 + E.php s (st_nb 15 (st_up b)) φ) ^ 6) := by
  have hB := hE.B1; have g0 := hE.g0; have hc := hE.c1
  have ra0 := stG_ra0 E s
  have nv0 := stG_nv0 E s (E.fU A)
  have nvp0 := stG_nvp0 E s (E.fU A)
  have ph0 := stG_php0 E s (st_nb 15 (st_up b)) φ
  have rn : E.ra s * E.nv s (E.fU A) * E.nv s (E.fU A) ≤ ((E.q.l₀ / E.q.k₀) ^ 2 * C ^ 2 + E.c ^ 2 + 1) * E.ep s ^ 2 := by
    refine (stG_ra_nv hE (by linarith) (by linarith) hA.u (((f2b true _).2.2.2.1 hA.u).trans (mul_le_mul_of_nonneg_right k6 (by positivity))) s).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  refine LE.le.trans (f2f s (E.fU A) (E.fU A) φ b) (ENNReal.ofReal_le_ofReal ?_)
  have h1 := (f2b s (E.fU A)).1
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc C₇ * E.ra s * E.nvp s (E.fU A) * E.nvp s (E.fU A) ≤ C * E.ra s * (C * E.nv s (E.fU A)) * (C * E.nv s (E.fU A)) := by
        have : E.nvp s (E.fU A) ≤ C * E.nv s (E.fU A) := h1.trans (by gcongr)
        gcongr
    _ = C ^ 3 * (E.ra s * E.nv s (E.fU A) * E.nv s (E.fU A)) := by ring
    _ ≤ C ^ 3 * (((E.q.l₀ / E.q.k₀) ^ 2 * C ^ 2 + E.c ^ 2 + 1) * E.ep s ^ 2) := mul_le_mul_of_nonneg_left rn (by positivity)
    _ = _ := by ring
end Rg
