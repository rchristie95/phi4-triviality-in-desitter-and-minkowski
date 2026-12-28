import FixedCoupling.RgLsB11
/-!
Package S4b (second half), part 12: `lsB_Rp` for one term `∑_{a,b} κ(a,b) ∏_l D^{α_l}χ(p_l)`, `p_l ∈ {a,b}`, of an explicit polynomial (`lsB_tmRp`), and rules for finite sums.
-/
open Finset
open scoped NNReal
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
namespace Rg

section prod
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma lsB_prod_sm {n : ℕ} (lam : Fin n → E →L[ℝ] ℝ) : ContDiff ℝ ∞ fun χ => ∏ l, lam l χ := contDiff_prod fun l _ => (lam l).contDiff
lemma lsB_prod_fd {n : ℕ} (lam : Fin (n + 1) → E →L[ℝ] ℝ) (χ f : E) :
    fderiv ℝ (fun χ => ∏ l, lam l χ) χ f = ∑ l, lam l f * ∏ j, lam (l.succAbove j) χ := by
  classical
  have h := HasFDerivAt.finsetProd (u := univ) (g := fun l χ => lam l χ) (g' := lam) (x := χ) fun l _ => (lam l).hasFDerivAt
  rw [h.fderiv, _root_.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [_root_.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  have : univ.erase l = univ.image l.succAbove := by ext x; simp [Fin.exists_succAbove_eq_iff]
  rw [this, prod_image fun a _ b _ h => Fin.succAbove_right_injective h]
lemma lsB_prod_fd2 {n : ℕ} (lam : Fin (n + 2) → E →L[ℝ] ℝ) (χ f f' : E) :
    iteratedFDeriv ℝ 2 (fun χ => ∏ l, lam l χ) χ ![f, f'] = ∑ l, lam l f' * ∑ j, lam (l.succAbove j) f * ∏ k, lam (l.succAbove (j.succAbove k)) χ := by
  have hs := lsB_prod_sm lam
  have hd : ContDiff ℝ ∞ (fderiv ℝ fun χ => ∏ l, lam l χ) := hs.fderiv_right (by simp)
  rw [iteratedFDeriv_two_apply]
  have h1 : fderiv ℝ (fderiv ℝ fun χ => ∏ l, lam l χ) χ f f' = fderiv ℝ (fun χ => fderiv ℝ (fun χ => ∏ l, lam l χ) χ f') χ f := by
    have := ((hd.differentiable (by simp)) χ).hasFDerivAt.clm_apply (hasFDerivAt_const f' χ)
    rw [this.fderiv]; simp
  have h2 : (fun χ => fderiv ℝ (fun χ => ∏ l, lam l χ) χ f') = fun χ => ∑ l, lam l f' * ∏ j, lam (l.succAbove j) χ := funext fun χ => lsB_prod_fd lam χ f'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h1, h2]
  have h3 : ∀ l ∈ univ, HasFDerivAt (fun χ => lam l f' * ∏ j, lam (l.succAbove j) χ) (lam l f' • fderiv ℝ (fun χ => ∏ j, lam (l.succAbove j) χ) χ) χ := fun l _ =>
    (((lsB_prod_sm fun j => lam (l.succAbove j)).differentiable (by simp)) χ).hasFDerivAt.const_mul _
  rw [(HasFDerivAt.fun_sum h3).fderiv, _root_.sum_apply]
  exact sum_congr rfl fun l _ => by rw [_root_.smul_apply, smul_eq_mul, lsB_prod_fd fun j => lam (l.succAbove j)]
end prod

variable {P : ℕ} {S : ℝ} {M : ℕ} [NeZero M]
/-- The point. -/
def lsB_pt {n : ℕ} (σ : Fin n → Bool) (l : Fin n) (a b : norm_Site 4 M) : norm_Site 4 M := if σ l then a else b
/-- `χ ↦ D^αχ(x)`. -/
noncomputable def lsB_ev (α : lsB_Di P) (x : norm_Site 4 M) : (norm_Site 4 M → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((LinearMap.proj x).comp (norm_diffs α.2))
lemma lsB_ev_ap (α : lsB_Di P) (x : norm_Site 4 M) (χ) : lsB_ev α x χ = norm_diffs α.2 χ x := rfl
/-- One term. -/
noncomputable def lsB_tm {n : ℕ} (α : Fin n → lsB_Di P) (σ : Fin n → Bool) (κ : norm_Site 4 M → norm_Site 4 M → ℝ) (χ : norm_Site 4 M → ℝ) : ℝ :=
  ∑ a, ∑ b, κ a b * ∏ l, lsB_ev (α l) (lsB_pt σ l a b) χ

lemma lsB_pt_sum {n : ℕ} (σ : Fin n → Bool) (l : Fin n) {W : norm_Site 4 M → norm_Site 4 M → ℝ} (W0 : ∀ a b, 0 ≤ W a b) {A : ℝ} (hr : ∀ a, ∑ b, W a b ≤ A) (hc : ∀ b, ∑ a, W a b ≤ A)
    (g : norm_Site 4 M → ℝ) (g0 : ∀ x, 0 ≤ g x) : ∑ a, ∑ b, g (lsB_pt σ l a b) * W a b ≤ A * ∑ x, g x := by
  rw [mul_sum]
  cases h : σ l
  · rw [sum_comm]; refine sum_le_sum fun b _ => ?_
    simp only [lsB_pt, h, Bool.false_eq_true, ite_false]
    rw [← mul_sum, mul_comm]; exact mul_le_mul_of_nonneg_right (hc b) (g0 b)
  · refine sum_le_sum fun a _ => ?_
    simp only [lsB_pt, h, ite_true]
    rw [← mul_sum, mul_comm]; exact mul_le_mul_of_nonneg_right (hr a) (g0 a)

lemma lsB_comm3 {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] (T : ι → κ → κ' → ℝ) : ∑ l, ∑ a, ∑ b, T l a b = ∑ a, ∑ b, ∑ l, T l a b := by
  rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm

open Classical in
/-- The kernel of a term. -/
noncomputable def lsB_kt {n : ℕ} (σ : Fin (n + 1) → Bool) (W : norm_Site 4 M → norm_Site 4 M → ℝ) (x : norm_Site 4 M) (y : Fin n → norm_Site 4 M) : ℝ :=
  ∑ l, ∑ a, ∑ b, (if lsB_pt σ l a b = x then 1 else 0) * W a b * if y = fun j => lsB_pt σ (l.succAbove j) a b then 1 else 0

open Classical in
set_option maxHeartbeats 1000000 in
theorem lsB_tmRp {i : Fin 33} {U : Set (norm_Site 4 M → ℝ)} {ω0 : norm_Site 4 M → ℝ} (ω00 : ∀ x, 0 ≤ ω0 x) (hS : 0 < S) {u : ℝ} (hu : 1 ≤ u)
    (hU : ∀ χ ∈ U, ∀ n ≤ P, ∀ (w : Fin n → Fin 4 × Bool) x, S ^ n * |norm_diffs w χ x| ≤ u / S)
    (α : Fin (2 * i + 1 + 1) → lsB_Di P) (hα : ∀ l, ((α l).1 : ℕ) ≤ P) (σ : Fin (2 * i + 1 + 1) → Bool) (κ W : norm_Site 4 M → norm_Site 4 M → ℝ) (W0 : ∀ a b, 0 ≤ W a b) {A R : ℝ} (A0 : 0 ≤ A)
    (hr : ∀ a, ∑ b, W a b ≤ A) (hc : ∀ b, ∑ a, W a b ≤ A) (hR : ∀ a b, W a b ≠ 0 → (cov_len (b - a) : ℝ) ≤ R * S)
    (hκ : ∀ a b, |κ a b| * u ^ (2 * (i : ℕ)) ≤ S ^ (2 * (i : ℕ)) * S ^ (∑ l, ((α l).1 : ℕ)) * (ω0 a * W a b) ∧
      |κ a b| * u ^ (2 * (i : ℕ)) ≤ S ^ (2 * (i : ℕ)) * S ^ (∑ l, ((α l).1 : ℕ)) * (ω0 b * W a b)) :
    lsB_Rp P S ω0 (5000 * Real.exp (|R| / 100) * A) U (lsB_tm α σ κ) (Pi.single i (lsB_kt σ W)) := by
  set e := Real.exp (|R| / 100) with he
  have e1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have hi : (i : ℕ) ≤ 32 := by omega
  have hiR : ((i:ℕ) : ℝ) ≤ 32 := by exact_mod_cast hi
  have hκ' : ∀ l a b, |κ a b| * u ^ (2 * (i : ℕ)) ≤ S ^ (2 * (i : ℕ)) * S ^ (∑ l, ((α l).1 : ℕ)) * (ω0 (lsB_pt σ l a b) * W a b) := fun l a b => by
    cases h : σ l
    · simp only [lsB_pt, h, Bool.false_eq_true, ite_false]; exact (hκ a b).2
    · simp only [lsB_pt, h, ite_true]; exact (hκ a b).1
  have hlen : ∀ l l' a b, W a b ≠ 0 → Real.exp (cov_len (lsB_pt σ l a b - lsB_pt σ l' a b) / (100 * S)) ≤ e := fun l l' a b h => by
    refine Real.exp_le_exp.2 ?_
    have h1 : (cov_len (lsB_pt σ l a b - lsB_pt σ l' a b) : ℝ) ≤ |R| * S := by
      have h2 := hR a b h
      have h3 : R * S ≤ |R| * S := mul_le_mul_of_nonneg_right (le_abs_self R) hS.le
      have h4 : 0 ≤ |R| * S := by positivity
      unfold lsB_pt
      split_ifs
      · rw [sub_self, cov_len_ok.zero]; simpa using h4
      · rw [lsB_len_symm]; linarith
      · linarith
      · rw [sub_self, cov_len_ok.zero]; simpa using h4
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hW : ∀ l l' a b, W a b * Real.exp (cov_len (lsB_pt σ l a b - lsB_pt σ l' a b) / (100 * S)) ≤ W a b * e := fun l l' a b => by
    by_cases h : W a b = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hlen l l' a b h) (W0 a b)
  have hsm : ContDiff ℝ ∞ (lsB_tm α σ κ) := ContDiff.sum fun a _ => ContDiff.sum fun b _ => contDiff_const.mul (lsB_prod_sm _)
  have hnum : (2 * ((i:ℕ):ℝ) + 1 + 1) ≤ 66 := by linarith
  have hone : ∀ l (z : norm_Site 4 M), ∑ a, ∑ b, (if lsB_pt σ l a b = z then (1:ℝ) else 0) * W a b ≤ A := fun l z => by
    refine (lsB_pt_sum σ l W0 hr hc (fun x => if x = z then 1 else 0) (fun x => by split_ifs <;> norm_num)).trans (le_of_eq ?_)
    simp
  have hkt0 : ∀ x y, 0 ≤ lsB_kt σ W x y := fun x y => sum_nonneg fun l _ => sum_nonneg fun a _ => sum_nonneg fun b _ => by
    have := W0 a b; split_ifs <;> simp [this]
  have hcard : ((univ : Finset (Fin (2 * (i:ℕ) + 1 + 1))).card : ℝ) ≤ 66 := by rw [card_univ, Fintype.card_fin]; push_cast; linarith
  have hsum66 : ∀ g : Fin (2 * (i:ℕ) + 1 + 1) → ℝ, (∀ l, g l ≤ e * A) → ∑ l, g l ≤ 5000 * e * A := fun g hg => by
    refine (sum_le_card_nsmul _ _ _ fun l _ => hg l).trans ?_
    rw [nsmul_eq_mul]
    have : 0 ≤ e * A := by positivity
    nlinarith
  -- the norms of the factors
  have hS1 : ∀ (l : Fin (2 * (i:ℕ) + 1 + 1)), 0 < S ^ ((α l).1 : ℕ) := fun l => by positivity
  have hevf : ∀ {f H : norm_Site 4 M → ℝ}, lsB_Sd P S f H → ∀ l (x : norm_Site 4 M), |lsB_ev (α l) x f| ≤ (S ^ ((α l).1 : ℕ))⁻¹ * H x := fun hf l x => by
    rw [← div_eq_inv_mul, le_div_iff₀ (hS1 l), mul_comm]; exact hf.bd _ (hα l) _ x
  have hprodS : ∀ l : Fin (2 * (i:ℕ) + 1 + 1), (S ^ ((α l).1 : ℕ))⁻¹ * ∏ j, (S ^ ((α (l.succAbove j)).1 : ℕ))⁻¹ = (S ^ (∑ l, ((α l).1 : ℕ)))⁻¹ := fun l => by
    rw [← Fin.prod_univ_succAbove (fun l => (S ^ ((α l).1 : ℕ))⁻¹) l, prod_inv_distrib, prod_pow_eq_pow_sum]
  refine ⟨hsm, fun χ => ?_, fun i' x y => ?_, fun i' x j => ?_, fun i' j z => ?_, fun f H hf => ?_, fun χ hχ f H f' H' hf hf' => ?_⟩
  · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [map_neg]
    rw [prod_neg]; simp [show 2 * (i:ℕ) + 1 + 1 = 2 * (i + 1) by ring]
  · by_cases h : i' = i
    · subst h; rw [Pi.single_eq_same]; exact hkt0 x y
    · rw [Pi.single_eq_of_ne h]; exact le_rfl
  · by_cases h : i' = i
    · subst h; rw [Pi.single_eq_same]
      have h1 : ∑ y, lsB_kt σ W x y * Real.exp (cov_len (y j - x) / (100 * S)) =
          ∑ l, ∑ a, ∑ b, (if lsB_pt σ l a b = x then 1 else 0) * W a b * Real.exp (cov_len (lsB_pt σ (l.succAbove j) a b - x) / (100 * S)) := by
        simp only [lsB_kt, sum_mul]
        rw [sum_comm]; refine sum_congr rfl fun l _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
        rw [sum_eq_single (fun j => lsB_pt σ (l.succAbove j) a b) (fun y _ hy => by rw [ite_eq_right hy]; ring) (by simp)]
        simp
      rw [h1]
      refine hsum66 _ fun l => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hone l x) (by positivity : 0 ≤ e))
      simp only [mul_sum]
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      split_ifs with h
      · have := hW (l.succAbove j) l a b
        rw [h] at this; linarith
      · simp
    · rw [Pi.single_eq_of_ne h]; simp; positivity
  · by_cases h : i' = i
    · subst h; rw [Pi.single_eq_same]
      have h1 : ∑ x, ∑ y, (if y j = z then lsB_kt σ W x y * Real.exp (cov_len (z - x) / (100 * S)) else 0) =
          ∑ l, ∑ a, ∑ b, (if lsB_pt σ (l.succAbove j) a b = z then 1 else 0) * W a b * Real.exp (cov_len (z - lsB_pt σ l a b) / (100 * S)) := by
        have e2 : ∀ x (y : Fin (2 * (i':ℕ) + 1) → norm_Site 4 M), (if y j = z then lsB_kt σ W x y * Real.exp (cov_len (z - x) / (100 * S)) else 0) =
            ∑ l, ∑ a, ∑ b, (if lsB_pt σ l a b = x then 1 else 0) * W a b * (if y = fun j => lsB_pt σ (l.succAbove j) a b then 1 else 0) * ((if y j = z then 1 else 0) * Real.exp (cov_len (z - x) / (100 * S))) := fun x y => by
          split_ifs <;> simp [lsB_kt, sum_mul]
        simp only [e2]
        rw [sum_congr rfl fun x _ => sum_comm, sum_comm]; refine sum_congr rfl fun l _ => ?_
        rw [sum_congr rfl fun x _ => sum_comm, sum_comm]; refine sum_congr rfl fun a _ => ?_
        rw [sum_congr rfl fun x _ => sum_comm, sum_comm]; refine sum_congr rfl fun b _ => ?_
        rw [sum_eq_single (lsB_pt σ l a b) (fun x _ hx => sum_eq_zero fun y _ => by rw [ite_eq_right (Ne.symm hx)]; ring) (by simp),
          sum_eq_single (fun j => lsB_pt σ (l.succAbove j) a b) (fun y _ hy => by rw [ite_eq_right hy]; ring) (by simp)]
        simp only [ite_true]; ring
      rw [h1]
      refine hsum66 _ fun l => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hone (l.succAbove j) z) (by positivity : 0 ≤ e))
      simp only [mul_sum]
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      split_ifs with h
      · have := hW (l.succAbove j) l a b
        rw [h] at this; linarith
      · simp
    · rw [Pi.single_eq_of_ne h]; simp; positivity
  · -- the representation
    let c0 : (Fin (2 * i + 1) → lsB_Di P) → (Fin (2 * i + 1) → norm_Site 4 M) → ℝ := fun β y => ∑ l, ∑ a, ∑ b,
      (if y = fun j => lsB_pt σ (l.succAbove j) a b then 1 else 0) * ((if β = fun j => α (l.succAbove j) then 1 else 0) *
        (κ a b * (lsB_ev (α l) (lsB_pt σ l a b) f * ∏ j, (S ^ ((α (l.succAbove j)).1 : ℕ))⁻¹)))
    refine ⟨Pi.single i c0, fun χ => ?_, fun i' β y => ?_⟩
    · rw [sum_eq_single i (fun i' _ h => by rw [Pi.single_eq_of_ne h]; simp) (by simp), Pi.single_eq_same]
      have h1 : fderiv ℝ (lsB_tm α σ κ) χ f = ∑ a, ∑ b, κ a b * ∑ l, lsB_ev (α l) (lsB_pt σ l a b) f * ∏ j, lsB_ev (α (l.succAbove j)) (lsB_pt σ (l.succAbove j) a b) χ := by
        have hd := fun a b => ((lsB_prod_sm fun l => lsB_ev (α l) (lsB_pt σ l a b)).differentiable (by simp)) χ
        have h2 : HasFDerivAt (lsB_tm α σ κ) (∑ a, ∑ b, κ a b • fderiv ℝ (fun χ => ∏ l, lsB_ev (α l) (lsB_pt σ l a b) χ) χ) χ :=
          HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => (hd a b).hasFDerivAt.const_mul _
        rw [h2.fderiv]; simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [lsB_prod_fd]
      rw [h1]
      simp only [c0, sum_mul, mul_sum]
      symm
      refine Eq.trans ?_ (lsB_comm3 _)
      rw [sum_congr rfl fun β _ => sum_comm, sum_comm]; refine sum_congr rfl fun l _ => ?_
      rw [sum_congr rfl fun β _ => sum_comm, sum_comm]; refine sum_congr rfl fun a _ => ?_
      rw [sum_congr rfl fun β _ => sum_comm, sum_comm]; refine sum_congr rfl fun b _ => ?_
      rw [sum_eq_single (fun j => α (l.succAbove j)) (fun β _ hβ => sum_eq_zero fun y _ => by rw [ite_eq_right hβ]; ring) (by simp),
        sum_eq_single (fun j => lsB_pt σ (l.succAbove j) a b) (fun y _ hy => by rw [ite_eq_right hy]; ring) (by simp)]
      simp only [ite_true, one_mul]
      rw [mul_assoc (κ a b), mul_assoc (lsB_ev _ _ _), ← prod_mul_distrib]
      congr 2
      refine prod_congr rfl fun j _ => ?_
      rw [lsB_ev_ap, inv_mul_cancel_left₀ (hS1 _).ne']
    · by_cases h : i' = i
      swap
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]; simp
      subst h
      rw [Pi.single_eq_same, Pi.single_eq_same]
      have hb : ∀ l a b, |κ a b * (lsB_ev (α l) (lsB_pt σ l a b) f * ∏ j, (S ^ ((α (l.succAbove j)).1 : ℕ))⁻¹)| ≤
          S ^ (2 * (i' : ℕ)) * (ω0 (lsB_pt σ l a b) * H (lsB_pt σ l a b) * W a b) := fun l a b => by
        have h0 : 0 ≤ ∏ j, (S ^ ((α (l.succAbove j)).1 : ℕ))⁻¹ := prod_nonneg fun j _ => by positivity
        rw [abs_mul, abs_mul, abs_of_nonneg h0]
        have hH := hf.nonneg (lsB_pt σ l a b)
        have h2 : |κ a b| ≤ S ^ (2 * (i' : ℕ)) * S ^ (∑ l, ((α l).1 : ℕ)) * (ω0 (lsB_pt σ l a b) * W a b) :=
          (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hu)).trans (hκ' l a b)
        calc _ ≤ (S ^ (2 * (i' : ℕ)) * S ^ (∑ l, ((α l).1 : ℕ)) * (ω0 (lsB_pt σ l a b) * W a b)) *
              (((S ^ ((α l).1 : ℕ))⁻¹ * H (lsB_pt σ l a b)) * ∏ j, (S ^ ((α (l.succAbove j)).1 : ℕ))⁻¹) :=
              mul_le_mul h2 (mul_le_mul_of_nonneg_right (hevf hf l _) h0) (by positivity) ((abs_nonneg _).trans h2)
          _ = S ^ (2 * (i' : ℕ)) * S ^ (∑ l, ((α l).1 : ℕ)) * (ω0 (lsB_pt σ l a b) * W a b) * H (lsB_pt σ l a b) *
              ((S ^ ((α l).1 : ℕ))⁻¹ * ∏ j, (S ^ ((α (l.succAbove j)).1 : ℕ))⁻¹) := by ring
          _ = _ := by rw [hprodS]; field_simp
      have h3 : S ^ (2 * (i' : ℕ)) * ∑ x, ω0 x * H x * lsB_kt σ W x y = ∑ l, ∑ a, ∑ b, (if y = fun j => lsB_pt σ (l.succAbove j) a b then 1 else 0) *
          (S ^ (2 * (i' : ℕ)) * (ω0 (lsB_pt σ l a b) * H (lsB_pt σ l a b) * W a b)) := by
        simp only [lsB_kt, mul_sum]
        rw [sum_comm]; refine sum_congr rfl fun l _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
        rw [sum_eq_single (lsB_pt σ l a b) (fun x _ hx => by rw [ite_eq_right (Ne.symm hx)]; ring) (by simp)]
        simp only [ite_true]; ring
      rw [h3]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)))
      have hb' := hb l a b
      have hb0 := (abs_nonneg _).trans hb'
      rw [abs_mul, abs_mul]
      split_ifs <;> simp <;> first | (simpa [abs_mul] using hb') | (simpa using hb0)
  · -- the second derivative
    have h1 : iteratedFDeriv ℝ 2 (lsB_tm α σ κ) χ ![f, f'] = ∑ a, ∑ b, κ a b * iteratedFDeriv ℝ 2 (fun χ => ∏ l, lsB_ev (α l) (lsB_pt σ l a b) χ) χ ![f, f'] := by
      have hd := fun a b => (contDiff_const (c := κ a b)).mul (lsB_prod_sm fun l => lsB_ev (α l) (lsB_pt σ l a b))
      have h2 : iteratedFDeriv ℝ 2 (lsB_tm α σ κ) χ = ∑ a, ∑ b, iteratedFDeriv ℝ 2 (fun χ => κ a b * ∏ l, lsB_ev (α l) (lsB_pt σ l a b) χ) χ := by
        unfold lsB_tm
        rw [lsB_iter_sum 2 univ fun a _ => (ContDiff.sum fun b _ => hd a b).contDiffAt]
        exact sum_congr rfl fun a _ => lsB_iter_sum 2 univ fun b _ => (hd a b).contDiffAt
      rw [h2]
      simp only [ContinuousMultilinearMap.sum_apply]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      have h3 := iteratedFDeriv_const_smul_apply (i := 2) (a := κ a b) (((lsB_prod_sm fun l => lsB_ev (α l) (lsB_pt σ l a b)).of_le (by exact_mod_cast mom_le 2)).contDiffAt (x := χ))
      have h4 := congrArg (fun T => T ![f, f']) h3
      exact h4
    rw [h1]
    have hu0 : 0 < u := by linarith
    have hχev : ∀ l x, |lsB_ev (α l) x χ| ≤ (S ^ ((α l).1 : ℕ))⁻¹ * (u / S) := fun l x => by
      rw [← div_eq_inv_mul, le_div_iff₀ (hS1 l), mul_comm]; exact hU χ hχ _ (hα l) _ x
    have hW2 : ∀ (l l' : Fin (2 * (i:ℕ) + 1 + 1)) a b, W a b * H (lsB_pt σ l' a b) ≤ W a b * (e * H (lsB_pt σ l a b)) := fun l l' a b => by
      by_cases h : W a b = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left ((hf.slow _ (lsB_pt σ l a b)).trans (mul_le_mul_of_nonneg_right (hlen l' l a b h) (hf.nonneg _))) (W0 a b)
    have hterm : ∀ a b, |κ a b * iteratedFDeriv ℝ 2 (fun χ => ∏ l, lsB_ev (α l) (lsB_pt σ l a b) χ) χ ![f, f']| ≤
        ∑ l : Fin (2 * (i:ℕ) + 1 + 1), ∑ _j : Fin (2 * (i:ℕ) + 1), e * (ω0 (lsB_pt σ l a b) * H (lsB_pt σ l a b) * H' (lsB_pt σ l a b) * W a b) := fun a b => by
      rw [lsB_prod_fd2 (n := 2 * (i:ℕ)) (fun l => lsB_ev (α l) (lsB_pt σ l a b)), mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
      rw [mul_sum, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      have g1 := hevf hf' l (lsB_pt σ l a b)
      have g2 := hevf hf (l.succAbove j) (lsB_pt σ (l.succAbove j) a b)
      have g3 : |∏ k, lsB_ev (α (l.succAbove (j.succAbove k))) (lsB_pt σ (l.succAbove (j.succAbove k)) a b) χ| ≤ (∏ k, (S ^ ((α (l.succAbove (j.succAbove k))).1 : ℕ))⁻¹) * (u / S) ^ (2 * (i:ℕ)) := by
        rw [abs_prod]
        refine (prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => hχev _ _).trans (le_of_eq ?_)
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      have hH := hf.nonneg (lsB_pt σ (l.succAbove j) a b)
      have hH' := hf'.nonneg (lsB_pt σ l a b)
      have hw := ω00 (lsB_pt σ l a b)
      have p0 : 0 ≤ ∏ k, (S ^ ((α (l.succAbove (j.succAbove k))).1 : ℕ))⁻¹ := prod_nonneg fun k _ => by positivity
      rw [abs_mul, abs_mul, abs_mul]
      have hp : (S ^ ((α l).1 : ℕ))⁻¹ * ((S ^ ((α (l.succAbove j)).1 : ℕ))⁻¹ * ∏ k, (S ^ ((α (l.succAbove (j.succAbove k))).1 : ℕ))⁻¹) = (S ^ (∑ l, ((α l).1 : ℕ)))⁻¹ := by
        rw [← hprodS l, Fin.prod_univ_succAbove _ j]
      calc _ ≤ |κ a b| * (((S ^ ((α l).1 : ℕ))⁻¹ * H' (lsB_pt σ l a b)) * (((S ^ ((α (l.succAbove j)).1 : ℕ))⁻¹ * H (lsB_pt σ (l.succAbove j) a b)) *
              ((∏ k, (S ^ ((α (l.succAbove (j.succAbove k))).1 : ℕ))⁻¹) * (u / S) ^ (2 * (i:ℕ))))) := by gcongr
        _ = (|κ a b| * u ^ (2 * (i:ℕ))) * ((S ^ ((α l).1 : ℕ))⁻¹ * ((S ^ ((α (l.succAbove j)).1 : ℕ))⁻¹ * ∏ k, (S ^ ((α (l.succAbove (j.succAbove k))).1 : ℕ))⁻¹)) *
              (S ^ (2 * (i:ℕ)))⁻¹ * (H' (lsB_pt σ l a b) * H (lsB_pt σ (l.succAbove j) a b)) := by rw [div_pow]; ring
        _ ≤ (S ^ (2 * (i : ℕ)) * S ^ (∑ l, ((α l).1 : ℕ)) * (ω0 (lsB_pt σ l a b) * W a b)) * (S ^ (∑ l, ((α l).1 : ℕ)))⁻¹ *
              (S ^ (2 * (i:ℕ)))⁻¹ * (H' (lsB_pt σ l a b) * H (lsB_pt σ (l.succAbove j) a b)) := by
              rw [hp]
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hκ' l a b) ?_) ?_) ?_ <;> positivity
        _ = ω0 (lsB_pt σ l a b) * H' (lsB_pt σ l a b) * (W a b * H (lsB_pt σ (l.succAbove j) a b)) := by field_simp
        _ ≤ ω0 (lsB_pt σ l a b) * H' (lsB_pt σ l a b) * (W a b * (e * H (lsB_pt σ l a b))) := mul_le_mul_of_nonneg_left (hW2 l _ a b) (by positivity)
        _ = _ := by ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => hterm a b)).trans ?_)
    have h5 : ∑ a, ∑ b, ∑ l : Fin (2 * (i:ℕ) + 1 + 1), ∑ _j : Fin (2 * (i:ℕ) + 1), e * (ω0 (lsB_pt σ l a b) * H (lsB_pt σ l a b) * H' (lsB_pt σ l a b) * W a b) =
        ∑ l : Fin (2 * (i:ℕ) + 1 + 1), (2 * (i:ℕ) + 1 : ℕ) * (e * ∑ a, ∑ b, (ω0 (lsB_pt σ l a b) * H (lsB_pt σ l a b) * H' (lsB_pt σ l a b) * W a b)) := by
      rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
      refine sum_congr rfl fun l _ => ?_
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
    rw [h5]
    set Z := ∑ x, ω0 x * H x * H' x with hZ
    have Z0 : 0 ≤ Z := sum_nonneg fun x _ => mul_nonneg (mul_nonneg (ω00 x) (hf.nonneg x)) (hf'.nonneg x)
    have h6 : ∀ l : Fin (2 * (i:ℕ) + 1 + 1), ((2 * (i:ℕ) + 1 : ℕ) : ℝ) * (e * ∑ a, ∑ b, (ω0 (lsB_pt σ l a b) * H (lsB_pt σ l a b) * H' (lsB_pt σ l a b) * W a b)) ≤ 65 * (e * (A * Z)) := fun l => by
      have := lsB_pt_sum σ l W0 hr hc (fun x => ω0 x * H x * H' x) fun x => mul_nonneg (mul_nonneg (ω00 x) (hf.nonneg x)) (hf'.nonneg x)
      refine mul_le_mul (by push_cast; linarith) (mul_le_mul_of_nonneg_left this (by positivity)) ?_ (by norm_num)
      exact mul_nonneg (by positivity) (sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (mul_nonneg (mul_nonneg (ω00 _) (hf.nonneg _)) (hf'.nonneg _)) (W0 a b))
    refine (sum_le_card_nsmul _ _ _ fun l _ => h6 l).trans ?_
    rw [nsmul_eq_mul]
    have : 0 ≤ e * (A * Z) := by positivity
    calc _ ≤ 66 * (65 * (e * (A * Z))) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ 5000 * (e * (A * Z)) := by nlinarith
      _ = _ := by ring
end Rg
