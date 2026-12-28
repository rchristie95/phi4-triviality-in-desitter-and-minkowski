import FixedCoupling.RgStFinal
import FixedCoupling.RgNorm9
/-!
# The norm `st_nK` of prop:step is a genuine one

It vanishes only on activities that vanish on connected polymers, and it is finite and positive on explicit Gaussian activities.
`RgStAu1`: the hypotheses of `st_PropStep` can be met with non-trivial data. `RgStAu3`: `K₊` is not zero. `RgStAu4`: the output depends on `K`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
variable {L N j : ℕ} [NeZero L]

/-! ### The norm -/
theorem stAu_T_zero {p : Seminorm ℝ (st_Fld L N)} {F : st_Fn L N} {φ : st_Fld L N} (h : norm_T p F φ = 0) : F φ = 0 := by
  have h1 := (norm_le_D p F (n := 0) φ Fin.elim0 (fun i => i.elim0)).trans (b := norm_D p F 0 φ) le_rfl
  have h2 := norm_A_le_T p F 0 φ
  rw [h, norm_A, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul] at h2
  have h3 := h1.trans h2
  simpa using h3

theorem stAu_A_pos (q : st_Prm) (hρ : 0 < q.ρ) (a : ℝ) (X : Finset (st_Blk L N j)) : 0 < st_A q a X := by
  unfold st_A wt; positivity
theorem stAu_RG_pos (q : st_Prm) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) : 1 ≤ st_RG q X φ := by
  unfold st_RG norm_G; exact Real.one_le_exp (sum_nonneg fun _ _ => sq_nonneg _)

theorem stAu_nl_zero (q : st_Prm) (a : ℝ) {K : st_Act L N j} (h : st_nl q a K = 0) :
    ∀ X, Conn (st_G L N j) X → K X = 0 := by
  intro X hX
  funext φ
  simp only [st_nl, ENNReal.iSup_eq_zero] at h
  have h1 := h X hX φ
  rw [ENNReal.div_eq_zero_iff] at h1
  exact stAu_T_zero (h1.resolve_right ENNReal.ofReal_ne_top)

/-- **The norm of the proposition vanishes exactly on the activities that vanish on connected polymers.** -/
theorem stAu_nK_zero_iff (q : st_Prm) (a g : ℝ) (K : st_Act L N j) :
    st_nK q a g K = 0 ↔ ∀ X, Conn (st_G L N j) X → K X = 0 := by
  constructor
  · intro h; exact stAu_nl_zero q a (add_eq_zero.1 h).1
  · intro h
    have h0 : ∀ (p : Seminorm ℝ (st_Fld L N)) φ, norm_T p (0 : st_Fn L N) φ = 0 := fun p φ => (norm_T_const p (0 : ℂ) φ).trans (by simp)
    have e1 : st_nl q a K = 0 := by
      simp only [st_nl, ENNReal.iSup_eq_zero]; intro X hX φ; rw [h X hX, h0, ENNReal.zero_div]
    have e2 : st_nh q a g K = 0 := by
      simp only [st_nh, ENNReal.iSup_eq_zero]; intro X hX φ; rw [h X hX, h0, ENNReal.zero_div]
    rw [st_nK, e1, e2, mul_zero, add_zero]

theorem stAu_nK_smul (q : st_Prm) (a g : ℝ) (r : ℝ) {K : st_Act L N j} (hK : st_Adm K) :
    st_nK q a g (r • K) = ‖r‖ₑ * st_nK q a g K := by
  have h : ∀ (p : Finset (st_Blk L N j) → Seminorm ℝ (st_Fld L N)) (d : Finset (st_Blk L N j) → st_Fld L N → ℝ≥0∞),
      (⨆ X, ⨆ _ : Conn (st_G L N j) X, ⨆ φ, norm_T (p X) ((r • K) X) φ / d X φ) =
      ‖r‖ₑ * ⨆ X, ⨆ _ : Conn (st_G L N j) X, ⨆ φ, norm_T (p X) (K X) φ / d X φ := fun p d => by
    simp only [ENNReal.mul_iSup]
    refine iSup_congr fun X => iSup_congr fun hX => iSup_congr fun φ => ?_
    rw [show (r • K) X = r • K X from rfl, norm_T_const_smul _ (hK.smooth X hX), mul_div_assoc]
  rw [st_nK, st_nK, st_nl, st_nh, h (fun _ => _) (fun X φ => ENNReal.ofReal (st_A q a X * st_RG q X φ)),
    h (fun _ => _) (fun X φ => ENNReal.ofReal (st_A q a X * st_RcG q g 1 X φ))]
  simp only [st_nl, st_nh]
  ring

/-! ### A Gaussian activity -/
/-- `α ∑_{x ∈ X} φ_x²`. -/
noncomputable def stAu_Q (α : ℝ) (X : Finset (st_Blk L N j)) : st_Fn L N := fun φ => ∑ x ∈ st_sites X, ((α : ℂ) * (φ x : ℂ) ^ 2)
/-- `a(X) e^{-α ∑_{x ∈ X} φ_x²}`. -/
noncomputable def stAu_K (α : ℝ) (a : Finset (st_Blk L N j) → ℝ) : st_Act L N j := fun X φ => (a X : ℂ) * Complex.exp (-stAu_Q α X φ)

theorem stAu_Q_smooth (α : ℝ) (X : Finset (st_Blk L N j)) : ContDiff ℝ ∞ (stAu_Q α X : st_Fn L N) := by
  unfold stAu_Q
  refine ContDiff.sum fun x _ => contDiff_const.mul (ContDiff.pow ?_ 2)
  exact Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : norm_Site 4 (L ^ N) => ℝ) x)

theorem stAu_self_sq {X : Finset (st_Blk L N j)} (hj : j ≤ N) {x : norm_Site 4 (L ^ N)} (hx : x ∈ st_sites X) : x ∈ st_sq X := by
  refine ⟨st_bk j x, (mem_filter.1 hx).2, stE_bl_nb 15 _ ?_⟩
  exact mem_coe.2 ((st_mem_bl hj).2 rfl)

theorem stAu_K_adm (hj : j ≤ N) (α : ℝ) (a : Finset (st_Blk L N j) → ℝ) : st_Adm (stAu_K α a : st_Act L N j) where
  smooth X _ := by unfold stAu_K; exact contDiff_const.mul (stAu_Q_smooth α X).neg.cexp
  even X _ φ := by simp [stAu_K, stAu_Q]
  dep X _ φ ψ h := by
    have : stAu_Q α X φ = stAu_Q α X ψ := sum_congr rfl fun x hx => by rw [h x (stAu_self_sq hj hx)]
    simp only [stAu_K, this]

theorem stAu_T_coord {p : Seminorm ℝ (st_Fld L N)} {h : ℝ} (hh : 0 ≤ h) (x : norm_Site 4 (L ^ N)) (hp : ∀ f, |f x| ≤ h * p f) (φ : st_Fld L N) :
    norm_T p (fun φ : st_Fld L N => (φ x : ℂ)) φ ≤ ENNReal.ofReal (|φ x| + h) := by
  let ℓ : st_Fld L N →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj x)
  have hs : ContDiff ℝ ∞ (fun φ : st_Fld L N => (φ x : ℂ)) := ℓ.contDiff
  have hd : ∀ n, 2 ≤ n → ∀ ψ, iteratedFDeriv ℝ n (fun φ : st_Fld L N => (φ x : ℂ)) ψ = 0 := fun n hn ψ => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← norm_eq_zero, show 2 + m = (1 + m) + 1 by omega, ← norm_iteratedFDeriv_fderiv]
    have : fderiv ℝ (fun φ : st_Fld L N => (φ x : ℂ)) = fun _ => ℓ := funext fun φ => (ℓ.hasFDerivAt (x := φ)).fderiv
    rw [this, iteratedFDeriv_const_of_ne (by omega)]; simp
  have hz : ∀ n, 2 ≤ n → norm_A p (fun φ : st_Fld L N => (φ x : ℂ)) n φ = 0 := fun n hn => by
    have : iteratedFDeriv ℝ n (fun φ : st_Fld L N => (φ x : ℂ)) φ = 0 := hd n hn φ
    simp [norm_A, norm_D, this]
  rw [norm_T, tsum_eq_sum (s := range 2) (fun n hn => hz n (by have := mem_range.not.1 hn; omega)), sum_range_succ, sum_range_one,
    ENNReal.ofReal_add (abs_nonneg _) hh]
  refine add_le_add ?_ ?_
  · rw [norm_A, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    refine norm_D_le fun f _ => ?_
    rw [iteratedFDeriv_zero_apply, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  · rw [norm_A, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    refine norm_D_le fun f hf => ?_
    have e : iteratedFDeriv ℝ 1 (fun φ : st_Fld L N => (φ x : ℂ)) φ f = (f 0 x : ℂ) := by
      rw [iteratedFDeriv_one_apply]; exact congrFun (congrArg DFunLike.coe (ℓ.hasFDerivAt (x := φ)).fderiv) (f 0)
    rw [e, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal ((hp _).trans (mul_le_of_le_one_right hh (hf 0)))

theorem stAu_T_sum {ι : Type*} (p : Seminorm ℝ (st_Fld L N)) (s : Finset ι) (F : ι → st_Fn L N) (hF : ∀ i, ContDiff ℝ ∞ (F i)) (φ : st_Fld L N) :
    norm_T p (fun φ => ∑ i ∈ s, F i φ) φ ≤ ∑ i ∈ s, norm_T p (F i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; rw [norm_T_const]; simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (norm_T_add_le p (hF i) (ContDiff.sum fun i _ => hF i) φ).trans (add_le_add le_rfl ih)

theorem stAu_T_Q {p : Seminorm ℝ (st_Fld L N)} {h α : ℝ} (hh : 0 ≤ h) (hα : 0 ≤ α) (hp : ∀ x (f : st_Fld L N), |f x| ≤ h * p f)
    (X : Finset (st_Blk L N j)) (φ : st_Fld L N) :
    norm_T p (stAu_Q α X) φ ≤ ENNReal.ofReal (∑ x ∈ st_sites X, α * (|φ x| + h) ^ 2) := by
  have hc : ∀ x : norm_Site 4 (L ^ N), ContDiff ℝ ∞ (fun φ : st_Fld L N => (φ x : ℂ)) := fun x => Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : norm_Site 4 (L ^ N) => ℝ) x)
  refine (stAu_T_sum p _ (fun x φ => (α : ℂ) * (φ x : ℂ) ^ 2) (fun x => contDiff_const.mul ((hc x).pow 2)) φ).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => by positivity]
  refine sum_le_sum fun x _ => ?_
  refine (norm_T_mul_le p contDiff_const ((hc x).pow 2) φ).trans ?_
  rw [norm_T_const, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hα, ENNReal.ofReal_mul hα]
  refine mul_le_mul' le_rfl ?_
  simp only [pow_two]
  refine (norm_T_mul_le p (hc x) (hc x) φ).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (stAu_T_coord hh x (hp x) φ) (stAu_T_coord hh x (hp x) φ)

theorem stAu_T_K {p : Seminorm ℝ (st_Fld L N)} {h α : ℝ} (hh : 0 ≤ h) (hα : 0 ≤ α) (hp : ∀ x (f : st_Fld L N), |f x| ≤ h * p f)
    (a : Finset (st_Blk L N j) → ℝ) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) :
    norm_T p (stAu_K α a X) φ ≤ ENNReal.ofReal (|a X| * Real.exp (3 * α * h ^ 2 * (st_sites X).card) * Real.exp (-(α / 2) * ∑ x ∈ st_sites X, φ x ^ 2)) := by
  have h1 := stAu_T_Q hh hα hp X φ
  have hfin : norm_T p (stAu_Q α X) φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have h0 : 0 ≤ ∑ x ∈ st_sites X, α * (|φ x| + h) ^ 2 := sum_nonneg fun x _ => by positivity
  refine (norm_T_mul_le p contDiff_const (stAu_Q_smooth α X).neg.cexp φ).trans ?_
  rw [norm_T_const, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, mul_assoc, ENNReal.ofReal_mul (abs_nonneg _)]
  refine mul_le_mul' le_rfl ((norm_T_exp_neg p (stAu_Q_smooth α X) φ hfin).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : (norm_T p (stAu_Q α X) φ).toReal ≤ ∑ x ∈ st_sites X, α * (|φ x| + h) ^ 2 := by
    rw [← ENNReal.toReal_ofReal h0]; exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  have h3 : (stAu_Q α X φ).re = ∑ x ∈ st_sites X, α * φ x ^ 2 := by
    rw [stAu_Q, Complex.re_sum]; refine sum_congr rfl fun x _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h4 : 3 * α * h ^ 2 * (st_sites X).card = ∑ x ∈ st_sites X, 3 * α * h ^ 2 := by rw [sum_const, nsmul_eq_mul]; ring
  rw [h3, h4, mul_sum]
  refine (add_le_add le_rfl h2).trans ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h5 := sq_abs (φ x)
  nlinarith [mul_nonneg hα (sq_nonneg (|φ x| - 2 * h)), mul_nonneg hα (sq_nonneg (|φ x|))]

/-- The large-field regulator is at least a Gaussian. -/
theorem stAu_RcG_ge (hj : j ≤ N) (q : st_Prm) (g : ℝ) (hκ : 0 ≤ q.κ) (X : Finset (st_Blk L N j)) (φ : st_Fld L N) :
    Real.exp (-(q.κ / (st_h q.k₀ L j g : ℝ) ^ 2) * ∑ x ∈ st_sites X, φ x ^ 2) ≤ st_RcG q g 1 X φ := by
  unfold st_RcG norm_cG
  rw [div_one, Real.rpow_one, Real.rpow_one]
  have h1 : 1 ≤ norm_Gt (mom_l q.l₀ L j) ((L ^ j : ℕ) : ℝ≥0) q.P (st_nb 16) st_cht X fun _ : st_Blk L N j => φ := by
    unfold norm_Gt; exact Real.one_le_exp (by positivity)
  refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le h1)
  unfold norm_H
  refine Real.exp_le_exp.2 ?_
  rw [st_sum_sites hj, mul_sum, mul_sum]
  refine sum_le_sum fun b _ => ?_
  have hc : (1 : ℝ) ≤ (st_bl b).card := by
    rw [stE_card hj]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (pow_ne_zero _ (NeZero.ne L)))
  have h2 : norm_avg (st_bl b) (st_h q.k₀ L j g) φ ≤ ((st_h q.k₀ L j g : ℝ) ^ 2)⁻¹ * ∑ x ∈ st_bl b, φ x ^ 2 := by
    rw [norm_avg]
    refine (div_le_self (sum_nonneg fun _ _ => sq_nonneg _) hc).trans (le_of_eq ?_)
    rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [div_pow]; ring
  have := mul_le_mul_of_nonneg_left h2 hκ
  rw [div_eq_mul_inv]; linarith

/-- **The Gaussian activities have finite norm.** -/
theorem stAu_K_fin (hj : j ≤ N) (q : st_Prm) {g α : ℝ} (hρ : 0 < q.ρ) (hl : 0 < q.l₀) (hh : 0 < st_h q.k₀ L j g) (hκ : 0 ≤ q.κ)
    (hα : 2 * q.κ / (st_h q.k₀ L j g : ℝ) ^ 2 ≤ α) (e : ℝ) (a : Finset (st_Blk L N j) → ℝ) : st_nK q e g (stAu_K α a : st_Act L N j) ≠ ⊤ := by
  have hα0 : 0 ≤ α := le_trans (by positivity) hα
  have hl' : mom_l q.l₀ L j ≠ 0 := mom_l_ne hl.ne' (NeZero.ne L) j
  have key : ∀ (h : ℝ≥0), h ≠ 0 → ∀ R : Finset (st_Blk L N j) → st_Fld L N → ℝ,
      (∀ X φ, Real.exp (-(α / 2) * ∑ x ∈ st_sites X, φ x ^ 2) ≤ R X φ) →
      (⨆ X, ⨆ _ : Conn (st_G L N j) X, ⨆ φ, norm_T (st_Ph q N j h) (stAu_K α a X) φ / ENNReal.ofReal (st_A q e X * R X φ)) ≠ ⊤ := by
    intro h hh0 R hR
    refine ne_top_of_le_ne_top (b := ∑ X : Finset (st_Blk L N j), ENNReal.ofReal (|a X| * Real.exp (3 * α * h ^ 2 * (st_sites X).card) / st_A q e X))
      (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) (iSup_le fun X => iSup_le fun _ => iSup_le fun φ => ?_)
    refine le_trans ?_ (single_le_sum (f := fun X : Finset (st_Blk L N j) => ENNReal.ofReal (|a X| * Real.exp (3 * α * h ^ 2 * (st_sites X).card) / st_A q e X)) (fun _ _ => zero_le) (mem_univ X))
    have hA := stAu_A_pos q hρ e X
    have hE := Real.exp_pos (-(α / 2) * ∑ x ∈ st_sites X, φ x ^ 2)
    have hR0 : 0 < R X φ := hE.trans_le (hR X φ)
    rw [ENNReal.div_le_iff (by simpa using mul_pos hA hR0) ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity)]
    refine (stAu_T_K h.2 hα0 (fun x f => norm_abs_le_Phi hh0 q.P f x) a X φ).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show ∀ c A r : ℝ, c / A * (A * r) = c * r * (A / A) from fun c A r => by ring, div_self hA.ne', mul_one]
    exact mul_le_mul_of_nonneg_left (hR X φ) (by positivity)
  have h1 : st_nl q e (stAu_K α a : st_Act L N j) ≠ ⊤ := key _ hl' _ fun X φ => by
    refine le_trans ?_ (stAu_RG_pos q X φ)
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ∑ x ∈ st_sites X, φ x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have := mul_nonneg hα0 this
    linarith
  have h2 : st_nh q e g (stAu_K α a : st_Act L N j) ≠ ⊤ := key _ hh.ne' _ fun X φ => by
    refine le_trans (Real.exp_le_exp.2 ?_) (stAu_RcG_ge hj q g hκ X φ)
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    rw [mul_div_assoc] at hα; linarith
  exact ENNReal.add_ne_top.2 ⟨h1, ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2⟩

theorem stAu_conn_single {α : Type*} [DecidableEq α] (G : SimpleGraph α) (b : α) : Conn G {b} := by
  unfold Conn
  have : Unique ((({b} : Finset α) : Set α) : Type _) := ⟨⟨⟨b, by simp⟩⟩, fun x => Subtype.ext (by simpa using x.2)⟩
  exact ⟨by intro x y; rw [Subsingleton.elim x y]⟩

theorem stAu_h_pos (L j : ℕ) [NeZero L] {k₀ g : ℝ} (hk : 0 < k₀) (hg : 0 < g) : 0 < st_h k₀ L j g := by
  have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  unfold st_h; rw [Real.toNNReal_pos]; positivity

/-- **Finite and positive for an activity that depends on the field**, whatever the factor `a`, not zero on single blocks. -/
theorem stAu_norm_genuine (hj : j ≤ N) (q : st_Prm) {g : ℝ} (hρ : 0 < q.ρ) (hl : 0 < q.l₀) (hk : 0 < q.k₀) (hg : 0 < g) (hκ : 0 ≤ q.κ)
    (a : Finset (st_Blk L N j) → ℝ) (ha : ∃ b, a {b} ≠ 0) :
    let K : st_Act L N j := stAu_K (2 * q.κ / (st_h q.k₀ L j g : ℝ) ^ 2) a
    st_Adm K ∧ 0 < st_nK q 1 g K ∧ st_nK q 1 g K < ⊤ := by
  refine ⟨stAu_K_adm hj _ a, pos_iff_ne_zero.2 fun h => ?_, (stAu_K_fin hj q hρ hl (stAu_h_pos L j hk hg) hκ le_rfl 1 a).lt_top⟩
  obtain ⟨b, hb⟩ := ha
  have := congrFun ((stAu_nK_zero_iff q 1 g _).1 h {b} (stAu_conn_single _ b)) 0
  simp [stAu_K, hb] at this

/-- Any activity of finite norm has a positive multiple in any ball. -/
theorem stAu_scale (q : st_Prm) (g : ℝ) {K : st_Act L N j} (hK : st_Adm K) (hf : st_nK q 1 g K ≠ ⊤) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ st_nK q 1 g (r • K) ≤ ENNReal.ofReal R := by
  have hn := ENNReal.toReal_nonneg (a := st_nK q 1 g K)
  refine ⟨R / (1 + (st_nK q 1 g K).toReal), by positivity, ?_⟩
  rw [stAu_nK_smul q 1 g _ hK, Real.eNorm_eq_ofReal (by positivity)]
  nth_rw 2 [← ENNReal.ofReal_toReal hf]
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith
theorem stAu_adm_smul (r : ℝ) {K : st_Act L N j} (hK : st_Adm K) : st_Adm (r • K) where
  smooth X hX := (contDiff_const (c := r)).smul (hK.smooth X hX)
  even X hX φ := by simp only [Pi.smul_apply, hK.even X hX φ]
  dep X hX φ ψ h := by simp only [Pi.smul_apply, hK.dep X hX φ ψ h]
end Rg
