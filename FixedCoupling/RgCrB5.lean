import FixedCoupling.RgStFinal
/-!
# Package C8, part 5: Taylor norms of a product of polymers, abstract part

`crB_circ_le`: `‖(I ∘ K)(X)‖_T ≤ 2^|X| ∏ f` if each factor is bounded by the product of `f ≥ 1` over its blocks.
`crB_circ_one`: `‖(I ∘ K)(X) - 1‖_T ≤ 4^|X| δ` if `‖I(b) - 1‖_T ≤ δ`, `‖K(Y)‖_T ≤ δ ≤ 1`.
`crB_T_I`: `‖e^{-V}(1+W) - 1‖_T ≤ 3(‖V‖_T + ‖W‖_T)` at a field where `V = 0`.
-/
open Finset
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg
set_option linter.unusedSectionVars false
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Seminorm ℝ E)

theorem crB_T_sum {ι : Type*} (s : Finset ι) {F : ι → E → ℂ} (h : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) (φ : E) :
    norm_T p (fun y => ∑ i ∈ s, F i y) φ ≤ ∑ i ∈ s, norm_T p (F i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm_T_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine (norm_T_add_le p (h a (by simp)) (ContDiff.sum fun i hi => h i (by simp [hi])) φ).trans ?_
    gcongr
    exact ih fun i hi => h i (by simp [hi])

theorem crB_sub1 {F : E → ℂ} (h : ContDiff ℝ ∞ F) {φ : E} (h1 : F φ = 1) : 1 + norm_T p (fun y => F y - 1) φ ≤ norm_T p F φ := by
  have hi : ∀ n : ℕ, ((n : ℕ) : ℕ∞ω) ≤ ∞ := fun n => by exact_mod_cast le_top
  rw [norm_T_eq_add, norm_T_eq_add p F φ, h1]
  simp only [sub_self, enorm_zero, zero_add]
  have : ‖(1:ℂ)‖ₑ = 1 := by simp
  rw [this]
  gcongr with n
  have := norm_A_add_le p (n := n + 1) (h.of_le (hi _)) (contDiff_const (c := (-1:ℂ))) φ
  have z : norm_A p (fun _ => (-1:ℂ)) (n + 1) φ = 0 := by rw [norm_A, norm_D_const, mul_zero]
  rw [z, add_zero] at this
  simpa only [sub_eq_add_neg] using this

theorem crB_T_exp1 {V : E → ℂ} (h : ContDiff ℝ ∞ V) {φ : E} (h0 : V φ = 0) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hV : norm_T p V φ ≤ ENNReal.ofReal x) :
    norm_T p (fun y => Complex.exp (-V y)) φ ≤ 3 ∧ norm_T p (fun y => Complex.exp (-V y) - 1) φ ≤ ENNReal.ofReal (2 * x) := by
  have ht : norm_T p V φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
  have a := norm_T_exp_neg p h φ ht
  rw [h0] at a
  have a2 : norm_T p (fun y => Complex.exp (-V y)) φ ≤ ENNReal.ofReal (Real.exp x) := a.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
    have := ENNReal.toReal_le_of_le_ofReal hx hV; simpa using this)))
  have e : Real.exp x ≤ 1 + 2 * x := by
    have := Real.abs_exp_sub_one_le (abs_le.2 ⟨by linarith, hx1⟩ : |x| ≤ 1)
    rw [abs_of_nonneg hx] at this
    linarith [(abs_le.1 this).2]
  constructor
  · refine a2.trans ?_
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have b := crB_sub1 p (F := fun y => Complex.exp (-V y)) h.neg.cexp (φ := φ) (by simp [h0])
    have c := (b.trans a2).trans (ENNReal.ofReal_le_ofReal e)
    rw [ENNReal.ofReal_add zero_le_one (by linarith), ENNReal.ofReal_one] at c
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 c

theorem crB_T_I {V W : E → ℂ} (h : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) {φ : E} (h0 : V φ = 0) {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hVx : norm_T p V φ ≤ ENNReal.ofReal x) (hWy : norm_T p W φ ≤ ENNReal.ofReal y) :
    norm_T p (fun t => Complex.exp (-V t) * (1 + W t) - 1) φ ≤ ENNReal.ofReal (3 * (x + y)) := by
  obtain ⟨a, b⟩ := crB_T_exp1 p h h0 hx hx1 hVx
  have e : (fun t => Complex.exp (-V t) * (1 + W t) - 1) = fun t => Complex.exp (-V t) * W t + (Complex.exp (-V t) - 1) := by funext t; ring
  rw [e]
  refine (norm_T_add_le p (h.neg.cexp.mul hW) (h.neg.cexp.sub contDiff_const) φ).trans ?_
  calc _ ≤ 3 * ENNReal.ofReal y + ENNReal.ofReal (2 * x) := by
        gcongr
        exact (norm_T_mul_le p h.neg.cexp hW φ).trans (by gcongr)
    _ = ENNReal.ofReal (3 * y + 2 * x) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num)]; simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

variable {β : Type*} [Fintype β] [DecidableEq β] {G : SimpleGraph β} {I : β → E → ℂ} {K : Finset β → E → ℂ}

theorem crB_term_smooth (hI : ∀ b, ContDiff ℝ ∞ (I b)) (hK : ∀ X, Conn G X → ContDiff ℝ ∞ (K X)) (X Y : Finset β) :
    ContDiff ℝ ∞ (fun y => (∏ b ∈ X \ Y, I b y) * ∏ Z ∈ comps G Y, K Z y) :=
  (contDiff_prod fun b _ => hI b).mul (contDiff_prod fun Z hZ => hK Z (alg_mem_comps.1 hZ).2.1)

theorem crB_circ_apply (X : Finset β) : circ G I K X = fun y => ∑ Y ∈ X.powerset, (∏ b ∈ X \ Y, I b y) * ∏ Z ∈ comps G Y, K Z y := by
  funext y
  simp only [circ, ext, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]

theorem crB_circ_smooth (hI : ∀ b, ContDiff ℝ ∞ (I b)) (hK : ∀ X, Conn G X → ContDiff ℝ ∞ (K X)) (X : Finset β) : ContDiff ℝ ∞ (circ G I K X) := by
  rw [crB_circ_apply]
  exact ContDiff.sum fun Y _ => crB_term_smooth hI hK X Y

theorem crB_circ_le (hI : ∀ b, ContDiff ℝ ∞ (I b)) (hK : ∀ X, Conn G X → ContDiff ℝ ∞ (K X)) (φ : E) {f : β → ℝ≥0∞}
    (hf : ∀ b, norm_T p (I b) φ ≤ f b) (hg : ∀ X, Conn G X → norm_T p (K X) φ ≤ ∏ b ∈ X, f b) (X : Finset β) :
    norm_T p (circ G I K X) φ ≤ 2 ^ X.card * ∏ b ∈ X, f b := by
  rw [crB_circ_apply]
  refine (crB_T_sum p _ (fun Y _ => crB_term_smooth hI hK X Y) φ).trans ?_
  have : ∀ Y ∈ X.powerset, norm_T p (fun y => (∏ b ∈ X \ Y, I b y) * ∏ Z ∈ comps G Y, K Z y) φ ≤ ∏ b ∈ X, f b := fun Y hY => by
    refine (norm_T_mul_le p (contDiff_prod fun b _ => hI b) (contDiff_prod fun Z hZ => hK Z (alg_mem_comps.1 hZ).2.1) φ).trans ?_
    rw [← prod_sdiff (mem_powerset.1 hY)]
    gcongr
    · exact (norm_T_prod_le p _ (fun b _ => hI b) φ).trans (prod_le_prod fun b _ => hf b)
    · refine (norm_T_prod_le p _ (fun Z hZ => hK Z (alg_mem_comps.1 hZ).2.1) φ).trans ?_
      rw [← stG_comps_prod (G := G) Y f]
      exact prod_le_prod fun Z hZ => hg Z (alg_mem_comps.1 hZ).2.1
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; rfl

theorem crB_prod_one (hI : ∀ b, ContDiff ℝ ∞ (I b)) (φ : E) {δ : ℝ≥0∞} (hδ : δ ≤ 1)
    (hf : ∀ b, norm_T p (fun y => I b y - 1) φ ≤ δ) (s : Finset β) :
    norm_T p (fun y => ∏ b ∈ s, I b y) φ ≤ 2 ^ s.card ∧ norm_T p (fun y => ∏ b ∈ s, I b y - 1) φ ≤ 2 ^ s.card * δ := by
  have hb : ∀ b, norm_T p (I b) φ ≤ 2 := fun b => by
    have := norm_T_add_le p ((hI b).sub (contDiff_const (c := (1:ℂ)))) (contDiff_const (c := (1:ℂ))) φ
    simp only [sub_add_cancel, norm_T_const] at this
    refine this.trans ?_
    calc _ ≤ (1:ℝ≥0∞) + 1 := by gcongr; exact (hf b).trans hδ; simp
      _ = 2 := by norm_num
  induction s using Finset.induction_on with
  | empty => simp [norm_T_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, card_insert_of_notMem ha]
    have hs : ContDiff ℝ ∞ fun y => ∏ b ∈ s, I b y := contDiff_prod fun b _ => hI b
    constructor
    · refine (norm_T_mul_le p (hI a) hs φ).trans ?_
      rw [pow_succ, mul_comm]; gcongr
      exacts [ih.1, hb a]
    · have e : (fun y => I a y * ∏ b ∈ s, I b y - 1) = fun y => (I a y - 1) * ∏ b ∈ s, I b y + (∏ b ∈ s, I b y - 1) := by funext y; ring
      rw [e]
      refine (norm_T_add_le p (((hI a).sub contDiff_const).mul hs) (hs.sub contDiff_const) φ).trans ?_
      calc _ ≤ δ * 2 ^ s.card + 2 ^ s.card * δ := by
            gcongr
            · exact (norm_T_mul_le p ((hI a).sub contDiff_const) hs φ).trans (mul_le_mul' (hf a) ih.1)
            · exact ih.2
        _ = _ := by rw [pow_succ]; ring

theorem crB_circ_one (hI : ∀ b, ContDiff ℝ ∞ (I b)) (hK : ∀ X, Conn G X → ContDiff ℝ ∞ (K X)) (φ : E) {δ : ℝ≥0∞} (hδ : δ ≤ 1)
    (hf : ∀ b, norm_T p (fun y => I b y - 1) φ ≤ δ) (hg : ∀ X, Conn G X → norm_T p (K X) φ ≤ δ) (X : Finset β) :
    norm_T p (fun y => circ G I K X y - 1) φ ≤ 4 ^ X.card * δ := by
  have e : (fun y => circ G I K X y - 1) = fun y => ∑ Y ∈ X.powerset, ((∏ b ∈ X \ Y, I b y) * ∏ Z ∈ comps G Y, K Z y - if Y = ∅ then 1 else 0) := by
    funext y
    rw [crB_circ_apply, sum_sub_distrib]; simp
  rw [e]
  have sm : ∀ Y ∈ X.powerset, ContDiff ℝ ∞ (fun y => (∏ b ∈ X \ Y, I b y) * ∏ Z ∈ comps G Y, K Z y - if Y = ∅ then 1 else 0) := fun Y _ =>
    (crB_term_smooth hI hK X Y).sub contDiff_const
  refine (crB_T_sum p _ sm φ).trans ?_
  have : ∀ Y ∈ X.powerset, norm_T p (fun y => (∏ b ∈ X \ Y, I b y) * ∏ Z ∈ comps G Y, K Z y - if Y = ∅ then 1 else 0) φ ≤ 2 ^ X.card * δ := fun Y hY => by
    by_cases h : Y = ∅
    · subst h
      have := (crB_prod_one p hI φ hδ hf X).2
      simpa [alg_comps_empty] using this
    · simp only [h, ite_false, sub_zero]
      refine (norm_T_mul_le p (contDiff_prod fun b _ => hI b) (contDiff_prod fun Z hZ => hK Z (alg_mem_comps.1 hZ).2.1) φ).trans ?_
      gcongr
      · refine (crB_prod_one p hI φ hδ hf (X \ Y)).1.trans ?_
        exact pow_le_pow_right₀ (by norm_num) (card_le_card sdiff_subset)
      · refine (norm_T_prod_le p _ (fun Z hZ => hK Z (alg_mem_comps.1 hZ).2.1) φ).trans ?_
        calc _ ≤ ∏ Z ∈ comps G Y, δ := prod_le_prod fun Z hZ => hg Z (alg_mem_comps.1 hZ).2.1
          _ = δ ^ (comps G Y).card := prod_const _
          _ ≤ δ ^ 1 := pow_le_pow_right_of_le_one hδ (stG_comps_ne G (ne_empty_iff_nonempty.1 h))
          _ = δ := pow_one _
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_powerset, nsmul_eq_mul, ← mul_assoc]
  push_cast
  rw [← mul_pow]; norm_num
end
end Rg
