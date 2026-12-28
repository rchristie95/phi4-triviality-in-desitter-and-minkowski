import FixedCoupling.RgStSpec9
/-!
# Package 1, part 1: polynomials of the field (closure under sums and products, directional derivatives), Spec1a
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace Rg
open sY_Idx

section pol
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- Directional derivative. -/
noncomputable def stA_dd (v : E) (F : E → A) : E → A := fun φ => fderiv ℝ F φ v

lemma stA_dd_smooth {F : E → A} (hF : ContDiff ℝ ∞ F) (v : E) : ContDiff ℝ ∞ (stA_dd v F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma stA_dd_iter {F : E → A} (hF : ContDiff ℝ ∞ F) (v : E) (k : ℕ) (ψ : E) (m : Fin k → E) :
    iteratedFDeriv ℝ k (stA_dd v F) ψ m = iteratedFDeriv ℝ (k + 1) F ψ (Fin.snoc m v) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) (by simp)
  have h2 := (ContinuousLinearMap.apply ℝ A v).iteratedFDeriv_comp_left (h1.contDiffAt (x := ψ)) (i := k) (mom_le _)
  rw [iteratedFDeriv_succ_apply_right]
  simp only [Fin.init_snoc, Fin.snoc_last]
  have h3 := congrFun (congrArg DFunLike.coe h2) m
  exact h3

lemma stA_pol_succ {k : ℕ} {F : E → A} : mom_pol (k + 1) F ↔ ContDiff ℝ ∞ F ∧ ∀ v, mom_pol k (stA_dd v F) := by
  constructor
  · rintro ⟨h, h0⟩
    refine ⟨h, fun v => ⟨stA_dd_smooth h v, fun ψ => ?_⟩⟩
    ext m; rw [stA_dd_iter h, h0]; rfl
  · rintro ⟨h, h0⟩
    refine ⟨h, fun ψ => ?_⟩
    ext m
    have := congrFun (congrArg DFunLike.coe ((h0 (m (Fin.last k))).2 ψ)) (Fin.init m)
    rw [stA_dd_iter h, Fin.snoc_init_self] at this
    exact this

lemma stA_pol_zero {F : E → A} : mom_pol 0 F ↔ F = 0 := by
  constructor
  · rintro ⟨-, h⟩; funext ψ
    have := h ψ
    rw [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero] at this; exact this
  · rintro rfl
    exact ⟨contDiff_const, fun ψ => by rw [← norm_eq_zero, norm_iteratedFDeriv_zero]; simp⟩

lemma stA_pol_mono {k m : ℕ} (h : k ≤ m) {F : E → A} (hF : mom_pol k F) : mom_pol m F :=
  ⟨hF.1, norm_deriv_zero hF.2 _ h⟩

lemma stA_pol_add {k : ℕ} {F G : E → A} (hF : mom_pol k F) (hG : mom_pol k G) : mom_pol k (F + G) :=
  ⟨hF.1.add hG.1, fun ψ => by
    rw [iteratedFDeriv_add_apply (hF.1.contDiffAt.of_le (mom_le _)) (hG.1.contDiffAt.of_le (mom_le _)), hF.2, hG.2, add_zero]⟩

lemma stA_pol_const (a : A) : mom_pol 1 (fun _ : E => a) :=
  ⟨contDiff_const, fun ψ => by rw [iteratedFDeriv_const_of_ne (by norm_num)]; rfl⟩

lemma stA_pol_z (k : ℕ) : mom_pol k (0 : E → A) := stA_pol_mono (Nat.zero_le k) (stA_pol_zero.2 rfl)

lemma stA_dd_mul {F G : E → A} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (v : E) :
    stA_dd v (F * G) = stA_dd v F * G + F * stA_dd v G := by
  funext φ
  simp only [stA_dd, Pi.add_apply, Pi.mul_apply]
  rw [fderiv_mul (hF.differentiable (by simp) φ) (hG.differentiable (by simp) φ)]
  simp [mul_comm, add_comm]

/-- Degrees add. -/
lemma stA_pol_mul : ∀ (n a b : ℕ), a + b = n → ∀ {F G : E → A}, mom_pol (a + 1) F → mom_pol (b + 1) G → mom_pol (a + b + 1) (F * G) := by
  intro n
  induction n with
  | zero =>
    intro a b h F G hF hG
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    refine stA_pol_succ.2 ⟨hF.1.mul hG.1, fun v => ?_⟩
    rw [stA_dd_mul hF.1 hG.1, stA_pol_zero.1 ((stA_pol_succ.1 hF).2 v), stA_pol_zero.1 ((stA_pol_succ.1 hG).2 v)]
    simpa using stA_pol_z 0
  | succ n ih =>
    intro a b h F G hF hG
    refine stA_pol_succ.2 ⟨hF.1.mul hG.1, fun v => ?_⟩
    rw [stA_dd_mul hF.1 hG.1]
    refine stA_pol_add ?_ ?_
    · rcases a with _ | a
      · rw [stA_pol_zero.1 ((stA_pol_succ.1 hF).2 v), zero_mul]; exact stA_pol_z _
      · have := ih a b (by omega) ((stA_pol_succ.1 hF).2 v) hG
        rwa [show a + 1 + b = a + b + 1 by omega]
    · rcases b with _ | b
      · rw [stA_pol_zero.1 ((stA_pol_succ.1 hG).2 v), mul_zero]; exact stA_pol_z _
      · exact ih a b (by omega) hF ((stA_pol_succ.1 hG).2 v)

lemma stA_mul {a b k : ℕ} (hk : a + b + 1 ≤ k) {F G : E → A} (hF : mom_pol (a + 1) F) (hG : mom_pol (b + 1) G) : mom_pol k (F * G) :=
  stA_pol_mono hk (stA_pol_mul _ a b rfl hF hG)

lemma stA_pol_smul {k : ℕ} {F : E → ℂ} (hF : mom_pol k F) (a : ℂ) : mom_pol k (a • F) := by
  rcases k with _ | k
  · rw [stA_pol_zero.1 hF, smul_zero]; exact stA_pol_z _
  · have := stA_mul (a := 0) (b := k) (k := k + 1) (by omega) (stA_pol_const a) hF
    exact this

lemma stA_pol_sum {ι : Type*} (s : Finset ι) {k : ℕ} {F : ι → E → A} (h : ∀ i ∈ s, mom_pol k (F i)) : mom_pol k (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stA_pol_z k
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact stA_pol_add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma stA_pol_lin (l : E →L[ℝ] ℂ) : mom_pol 2 (fun φ => l φ) := by
  refine stA_pol_succ.2 ⟨l.contDiff, fun v => ?_⟩
  have : stA_dd v (fun φ => l φ) = fun _ => l v := by funext φ; simp [stA_dd]
  rw [this]; exact stA_pol_const _
end pol

/-! ### The monomials as products of linear forms -/
section mon
variable {M : ℕ} [NeZero M]
/-- The evaluation at a site, as a complex function. -/
noncomputable def stA_ev (x : norm_Site 4 M) : (norm_Site 4 M → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj x)
@[simp] lemma stA_ev_apply (x : norm_Site 4 M) (φ : norm_Site 4 M → ℝ) : stA_ev x φ = φ x := rfl
/-- `D_μ` as a linear form. -/
noncomputable def stA_fD (μ : Fin 4) (x : norm_Site 4 M) : (norm_Site 4 M → ℝ) →L[ℝ] ℂ :=
  (1 / 2 : ℝ) • (stA_ev (x + Pi.single μ 1) - stA_ev (x - Pi.single μ 1))
/-- `Δ_μ` or `D_μ D_ν` as a linear form. -/
noncomputable def stA_fDD (p : sY_Pr 4) (x : norm_Site 4 M) : (norm_Site 4 M → ℝ) →L[ℝ] ℂ :=
  if p.1.1 = p.1.2 then stA_ev (x + Pi.single p.1.1 1) + stA_ev (x - Pi.single p.1.1 1) - (2 : ℝ) • stA_ev x
  else (1 / 2 : ℝ) • (stA_fD p.1.2 (x + Pi.single p.1.1 1) - stA_fD p.1.2 (x - Pi.single p.1.1 1))
/-- The difference form. -/
noncomputable def stA_fd (x y : norm_Site 4 M) : (norm_Site 4 M → ℝ) →L[ℝ] ℂ := stA_ev y - stA_ev x

lemma stA_fD_apply (μ : Fin 4) (x : norm_Site 4 M) (φ : norm_Site 4 M → ℝ) : stA_fD μ x φ = (st_D μ φ x : ℝ) := by
  simp [stA_fD, st_D]; ring
lemma stA_fDD_apply (p : sY_Pr 4) (x : norm_Site 4 M) (φ : norm_Site 4 M → ℝ) :
    stA_fDD p x φ = ((if p.1.1 = p.1.2 then st_L p.1.1 φ x else st_D p.1.1 (st_D p.1.2 φ) x : ℝ) : ℂ) := by
  unfold stA_fDD
  split_ifs with h
  · simp [st_L]
  · change ((1 / 2 : ℝ) : ℝ) • (stA_fD p.1.2 (x + Pi.single p.1.1 1) φ - stA_fD p.1.2 (x - Pi.single p.1.1 1) φ) = _
    rw [stA_fD_apply, stA_fD_apply, show st_D p.1.1 (st_D p.1.2 φ) x = (st_D p.1.2 φ (x + Pi.single p.1.1 1) - st_D p.1.2 φ (x - Pi.single p.1.1 1)) / 2 from rfl, Complex.real_smul]; push_cast; ring

/-- A quadratic monomial is `∑_i c_i a_i(φ) b_i(φ)` with two terms; `quad S x i = (c, a, b)`. -/
noncomputable def stA_a (S : sY_Idx 4) (x : norm_Site 4 M) (i : Fin 2) : (norm_Site 4 M → ℝ) →L[ℝ] ℂ :=
  match S with
  | one => 0
  | four => 0
  | two => if i = 0 then stA_ev x else 0
  | d1 _ => if i = 0 then stA_ev x else 0
  | dd _ => if i = 0 then stA_ev x else 0
  | gg p => if p.1.1 = p.1.2 then (if i = 0 then (1 / 2 : ℝ) • stA_fd x (x + Pi.single p.1.1 1) else (1 / 2 : ℝ) • stA_fd x (x - Pi.single p.1.1 1))
      else if i = 0 then stA_fD p.1.1 x else 0
noncomputable def stA_b (S : sY_Idx 4) (x : norm_Site 4 M) (i : Fin 2) : (norm_Site 4 M → ℝ) →L[ℝ] ℂ :=
  match S with
  | one => 0
  | four => 0
  | two => if i = 0 then stA_ev x else 0
  | d1 μ => if i = 0 then stA_fD μ x else 0
  | dd p => if i = 0 then stA_fDD p x else 0
  | gg p => if p.1.1 = p.1.2 then (if i = 0 then stA_fd x (x + Pi.single p.1.1 1) else stA_fd x (x - Pi.single p.1.1 1))
      else if i = 0 then stA_fD p.1.2 x else 0
/-- All quadratic monomials at once. -/
theorem stA_mon_eq (S : sY_Idx 4) (x : norm_Site 4 M) (φ : norm_Site 4 M → ℝ) : (st_mon S φ x : ℂ) =
    (if S = one then 1 else 0) + (if S = four then stA_ev x φ ^ 4 else 0) + ∑ i, stA_a S x i φ * stA_b S x i φ := by
  cases S with
  | one => simp [st_mon, stA_a]
  | two => simp [st_mon, stA_a, stA_b]; ring
  | four => simp [st_mon, stA_a, stA_b]
  | d1 μ => simp [st_mon, stA_a, stA_b, stA_fD_apply]
  | dd p => simp only [st_mon, stA_a, stA_b, Fin.sum_univ_two, stA_fDD_apply, ite_true, stA_ev_apply]; by_cases h : p.1.1 = p.1.2 <;> simp [h]
  | gg p =>
    by_cases h : p.1.1 = p.1.2
    · simp [st_mon, stA_a, stA_b, h, stA_fd]; ring
    · simp [st_mon, stA_a, stA_b, h, stA_fD_apply]
theorem stA_mon_fun (S : sY_Idx 4) (x : norm_Site 4 M) : (fun φ : norm_Site 4 M → ℝ => (st_mon S φ x : ℂ)) =
    (fun _ => if S = one then 1 else 0) + (if S = four then (fun φ => stA_ev x φ) * ((fun φ => stA_ev x φ) * ((fun φ => stA_ev x φ) * (fun φ => stA_ev x φ))) else 0) +
      ∑ i, (fun φ => stA_a S x i φ) * (fun φ => stA_b S x i φ) := by
  funext φ; rw [stA_mon_eq]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply]
  split_ifs <;> simp <;> ring
theorem stA_mon_pol (S : sY_Idx 4) (x : norm_Site 4 M) : mom_pol (sY_deg S + 1) (fun φ : norm_Site 4 M → ℝ => (st_mon S φ x : ℂ)) := by
  rw [stA_mon_fun]
  have h1 := fun l : (norm_Site 4 M → ℝ) →L[ℝ] ℂ => stA_pol_lin l
  refine stA_pol_add (stA_pol_add (stA_pol_mono (k := 1) (by omega) (stA_pol_const _)) ?_) (stA_pol_sum _ fun i _ => ?_)
  · split_ifs with h
    · subst h
      exact stA_mul (a := 1) (b := 3) le_rfl (h1 _) (stA_mul (a := 1) (b := 2) le_rfl (h1 _) (stA_mul (a := 1) (b := 1) le_rfl (h1 _) (h1 _)))
    · exact stA_pol_z _
  · cases S with
    | one => rw [show (fun φ : norm_Site 4 M → ℝ => stA_a one x i φ) = 0 from rfl, zero_mul]; exact stA_pol_z _
    | four => rw [show (fun φ : norm_Site 4 M → ℝ => stA_a four x i φ) = 0 from rfl, zero_mul]; exact stA_pol_z _
    | _ => exact stA_mul (a := 1) (b := 1) le_rfl (h1 _) (h1 _)
theorem stA_mon_even (S : sY_Idx 4) (x : norm_Site 4 M) (φ : norm_Site 4 M → ℝ) : st_mon S (-φ) x = st_mon S φ x := by
  have := stA_mon_eq S x (-φ)
  simp only [map_neg, neg_mul_neg] at this
  rw [Even.neg_pow (by decide), ← stA_mon_eq] at this
  exact_mod_cast this

lemma stA_ctr_one {x y : norm_Site 4 M} (h : ∀ i, y i - x i = 0 ∨ y i - x i = 1 ∨ y i - x i = -1) (i : Fin 4) : |st_ctr x y i| ≤ 1 := by
  have h1 : ((1 : ZMod M).valMinAbs.natAbs) ≤ 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    refine (min_le_left _ _).trans ?_
    rcases Nat.lt_or_ge 1 M with h | h
    · have : Fact (1 < M) := ⟨h⟩; rw [ZMod.val_one]
    · obtain rfl : M = 1 := by have := NeZero.pos M; omega
      exact (ZMod.val_lt _).le
  have h2 : ((y i - x i).valMinAbs.natAbs) ≤ 1 := by
    rcases h i with e | e | e <;> rw [e]
    · simp
    · exact h1
    · rw [ZMod.natAbs_valMinAbs_neg]; exact h1
  have h3 : |((y i - x i).valMinAbs : ℝ)| = (((y i - x i).valMinAbs.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs]; push_cast; rfl
  rw [st_ctr, h3]; exact_mod_cast h2

theorem stA_mon_dep (S : sY_Idx 4) (x : norm_Site 4 M) : norm_Dep (fun φ : norm_Site 4 M → ℝ => (st_mon S φ x : ℂ)) {y | ∀ i, |st_ctr x y i| ≤ 1} := by
  intro φ ψ h
  have h0 : φ x = ψ x := h _ fun i => stA_ctr_one (by simp) i
  have hp : ∀ μ, φ (x + Pi.single μ 1) = ψ (x + Pi.single μ 1) := fun μ => h _ fun i => stA_ctr_one (fun i => by
    by_cases e : i = μ
    · subst e; simp
    · simp [e]) i
  have hm : ∀ μ, φ (x - Pi.single μ 1) = ψ (x - Pi.single μ 1) := fun μ => h _ fun i => stA_ctr_one (fun i => by
    by_cases e : i = μ
    · subst e; simp
    · simp [e]) i
  have h2 : ∀ μ ν (s t : ZMod M), μ ≠ ν → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → φ (x + Pi.single μ s + Pi.single ν t) = ψ (x + Pi.single μ s + Pi.single ν t) :=
    fun μ ν s t hμ hs ht => h _ fun i => stA_ctr_one (fun i => by
      by_cases e : i = μ
      · subst e; simp [hμ]; tauto
      · by_cases e' : i = ν
        · subst e'; simp [e]; tauto
        · simp [e, e']) i
  have a1 : ∀ μ ν, μ ≠ ν → φ (x + Pi.single μ 1 + Pi.single ν 1) = ψ (x + Pi.single μ 1 + Pi.single ν 1) := fun μ ν e => h2 μ ν 1 1 e (by simp) (by simp)
  have a2 : ∀ μ ν, μ ≠ ν → φ (x + Pi.single μ 1 - Pi.single ν 1) = ψ (x + Pi.single μ 1 - Pi.single ν 1) := fun μ ν e => by
    have := h2 μ ν 1 (-1) e (by simp) (by simp)
    rwa [Pi.single_neg, ← sub_eq_add_neg] at this
  have a3 : ∀ μ ν, μ ≠ ν → φ (x - Pi.single μ 1 + Pi.single ν 1) = ψ (x - Pi.single μ 1 + Pi.single ν 1) := fun μ ν e => by
    have := h2 μ ν (-1) 1 e (by simp) (by simp)
    rwa [Pi.single_neg, ← sub_eq_add_neg] at this
  have a4 : ∀ μ ν, μ ≠ ν → φ (x - Pi.single μ 1 - Pi.single ν 1) = ψ (x - Pi.single μ 1 - Pi.single ν 1) := fun μ ν e => by
    have := h2 μ ν (-1) (-1) e (by simp) (by simp)
    rwa [Pi.single_neg, Pi.single_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  refine congrArg (Complex.ofReal) (?_ : st_mon S φ x = st_mon S ψ x)
  cases S with
  | one => rfl
  | two => simp only [st_mon, h0]
  | four => simp only [st_mon, h0]
  | d1 μ => simp only [st_mon, st_D, h0, hp, hm]
  | gg p => simp only [st_mon, st_D, h0, hp, hm]
  | dd p =>
    by_cases e : p.1.1 = p.1.2
    · simp only [st_mon, e, ite_true, st_L, h0, hp, hm]
    · simp only [st_mon, e, ite_false, st_D, h0, a1 _ _ e, a2 _ _ e, a3 _ _ e, a4 _ _ e]
end mon

variable {L N : ℕ} [NeZero L]
lemma stA_Vx_eq (V : st_Pot L N) (x) : st_Vx V x = ∑ S, V x S • (fun φ : st_Fld L N => (st_mon S φ x : ℂ)) := by
  funext φ; simp [st_Vx, Finset.sum_apply]
theorem stA_Vx_pol (V : st_Pot L N) (x) : mom_pol 5 (st_Vx V x) := by
  rw [stA_Vx_eq]
  exact stA_pol_sum _ fun S _ => stA_pol_smul (stA_pol_mono (by cases S <;> simp [sY_deg]) (stA_mon_pol S x)) _
theorem stA_Vx_reg (V : st_Pot L N) (x) : st_Reg (st_Vx V x) {y | ∀ i, |st_ctr x y i| ≤ 1} :=
  ⟨(stA_Vx_pol V x).1, fun φ => by simp only [st_Vx, stA_mon_even], fun φ ψ h => by
    simp only [st_Vx]; exact sum_congr rfl fun S _ => congrArg _ (stA_mon_dep S x φ ψ h)⟩
theorem stA_VX_pol (V : st_Pot L N) (s) : mom_pol 5 (st_VX V s) := stA_pol_sum _ fun x _ => stA_Vx_pol V x
/-- Without quartic term the degree is two. -/
theorem stA_Vx_pol3 (V : st_Pot L N) (x) (h : V x four = 0) : mom_pol 3 (st_Vx V x) := by
  rw [stA_Vx_eq]
  refine stA_pol_sum _ fun S _ => ?_
  by_cases hS : S = four
  · subst hS; rw [h, zero_smul]; exact stA_pol_z _
  · exact stA_pol_smul (stA_pol_mono (by cases S <;> simp_all [sY_deg]) (stA_mon_pol S x)) _

/-- **Spec1a.** -/
theorem st_1a : Spec1a := fun _ _ V x => ⟨stA_Vx_pol V x, stA_Vx_reg V x⟩
end Rg
