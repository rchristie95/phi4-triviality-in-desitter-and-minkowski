import FixedCoupling.RgLsA6
import FixedCoupling.RgLsA11
/-!
Package S4b (first half), part 16: the Taylor norm of one polymer: `‖m(T) - ∏_{a ∈ T} P_a‖ ≤ ∑_{∅ ≠ V ⊆ T} ∏_{T∖V} X_a (∏_V δ_a + k_V)`, for fixed noise.
-/
open Finset MeasureTheory
open scoped ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] {g : SimpleGraph β} {π : β → α}

lemma lsA_ext_smooth {K : Finset β → E → ℂ} (hK : ∀ X, Conn g X → ContDiff ℝ ∞ (K X)) (X : Finset β) : ContDiff ℝ ∞ fun y => ext g (fun Y => K Y y) X :=
  contDiff_prod fun Y hY => hK Y (alg_mem_comps.1 hY).2.1
lemma lsA_ext_T (p : Seminorm ℝ E) {K : Finset β → E → ℂ} (hK : ∀ X, Conn g X → ContDiff ℝ ∞ (K X)) (X : Finset β) (χ : E) :
    norm_T p (fun y => ext g (fun Y => K Y y) X) χ ≤ ext g (fun Y => norm_T p (K Y) χ) X :=
  norm_T_prod_le p _ (fun Y hY => hK Y (alg_mem_comps.1 hY).2.1) χ

variable {x d : α → E → ℂ} {I : β → E → ℂ} {K : Finset β → E → ℂ}
lemma lsA_tm_smooth (hx : ∀ a, ContDiff ℝ ∞ (x a)) (hd : ∀ a, ContDiff ℝ ∞ (d a)) (hI : ∀ b, ContDiff ℝ ∞ (I b)) (hK : ∀ X, Conn g X → ContDiff ℝ ∞ (K X)) (T : Finset α) (X : Finset β) :
    ContDiff ℝ ∞ fun y => lsA_tm g π (fun a => x a y) (fun a => d a y) (fun b => I b y) (fun Y => K Y y) T X :=
  (contDiff_prod fun a _ => hx a).mul ((contDiff_prod fun a _ => hd a).mul ((contDiff_prod fun b _ => hI b).mul (lsA_ext_smooth hK X)))
lemma lsA_tm_T (p : Seminorm ℝ E) (hx : ∀ a, ContDiff ℝ ∞ (x a)) (hd : ∀ a, ContDiff ℝ ∞ (d a)) (hI : ∀ b, ContDiff ℝ ∞ (I b)) (hK : ∀ X, Conn g X → ContDiff ℝ ∞ (K X))
    (T : Finset α) (X : Finset β) (χ : E) : norm_T p (fun y => lsA_tm g π (fun a => x a y) (fun a => d a y) (fun b => I b y) (fun Y => K Y y) T X) χ ≤
      lsA_tm g π (fun a => norm_T p (x a) χ) (fun a => norm_T p (d a) χ) (fun b => norm_T p (I b) χ) (fun Y => norm_T p (K Y) χ) T X := by
  have s1 : ContDiff ℝ ∞ fun y => ∏ b ∈ lsA_pre π (X.image π) \ X, I b y := contDiff_prod fun b _ => hI b
  have s2 : ContDiff ℝ ∞ fun y => ∏ a ∈ X.image π, d a y := contDiff_prod fun a _ => hd a
  unfold lsA_tm
  refine (norm_T_mul_le p (contDiff_prod fun a _ => hx a) (s2.mul (s1.mul (lsA_ext_smooth hK X))) χ).trans (mul_le_mul' (norm_T_prod_le p _ (fun a _ => hx a) χ) ?_)
  refine (norm_T_mul_le p s2 (s1.mul (lsA_ext_smooth hK X)) χ).trans (mul_le_mul' (norm_T_prod_le p _ (fun a _ => hd a) χ) ?_)
  exact (norm_T_mul_le p s1 (lsA_ext_smooth hK X) χ).trans (mul_le_mul' (norm_T_prod_le p _ (fun b _ => hI b) χ) (lsA_ext_T p hK X χ))

lemma lsA_tm_mono {x x' d d' : α → ℝ≥0∞} {I I' : β → ℝ≥0∞} {K K' : Finset β → ℝ≥0∞} (hx : ∀ a, x a ≤ x' a) (hd : ∀ a, d a ≤ d' a) (hI : ∀ b, I b ≤ I' b)
    (hK : ∀ Y, Conn g Y → K Y ≤ K' Y) (T : Finset α) (X : Finset β) : lsA_tm g π x d I K T X ≤ lsA_tm g π x' d' I' K' T X :=
  mul_le_mul' (prod_le_prod fun a _ => hx a) (mul_le_mul' (prod_le_prod fun a _ => hd a) (mul_le_mul' (prod_le_prod fun b _ => hI b) (lsA_ext_mono fun Y _ => hK Y)))

/-- The part with small polymers. -/
noncomputable def lsA_kV (g : SimpleGraph β) (π : β → α) (lam : ℝ≥0∞) (dh : α → ℝ≥0∞) (Ih : β → ℝ≥0∞) (Kh K1 : Finset β → ℝ≥0∞) (V : Finset α) : ℝ≥0∞ :=
  open Classical in (∏ a ∈ V, dh a) * ((lam⁻¹) ^ V.card * ∑ X₁ ∈ (lsA_pre π V).powerset.filter (Conn g), (lam ^ X₁.card * K1 X₁) * circ g Ih (fun Y => lam ^ Y.card * Kh Y) (lsA_pre π V \ X₁))

lemma lsA_m_smooth (hx : ∀ a, ContDiff ℝ ∞ (x a)) (hd : ∀ a, ContDiff ℝ ∞ (d a)) (hI : ∀ b, ContDiff ℝ ∞ (I b)) (hK : ∀ X, Conn g X → ContDiff ℝ ∞ (K X)) (T : Finset α) :
    ContDiff ℝ ∞ fun y => lsA_m g π (fun a => x a y) (fun a => d a y) (fun b => I b y) (fun Y => K Y y) T := ContDiff.sum fun X _ => lsA_tm_smooth hx hd hI hK T X

theorem lsA_T_poly (p : Seminorm ℝ E) {P : α → E → ℂ} (hx : ∀ a, ContDiff ℝ ∞ (x a)) (hP : ∀ a, ContDiff ℝ ∞ (P a)) (hd : ∀ a, ContDiff ℝ ∞ (d a)) (hI : ∀ b, ContDiff ℝ ∞ (I b))
    (hK : ∀ X, Conn g X → ContDiff ℝ ∞ (K X)) (χ : E) {lam : ℝ≥0∞} (h1 : 1 ≤ lam) (h2 : lam ≠ ⊤) {dh : α → ℝ≥0∞} {Ih : β → ℝ≥0∞} {Kh K1 : Finset β → ℝ≥0∞}
    (bd : ∀ a, norm_T p (d a) χ ≤ dh a) (bI : ∀ b, norm_T p (I b) χ ≤ Ih b) (bK : ∀ X, Conn g X → norm_T p (K X) χ ≤ Kh X) (bK1 : ∀ X, Conn g X → norm_T p (K X) χ ≤ K1 X) (T : Finset α) :
    norm_T p (fun y => lsA_m g π (fun a => x a y) (fun a => d a y) (fun b => I b y) (fun Y => K Y y) T - ∏ a ∈ T, P a y) χ ≤
      ∑ V ∈ T.powerset.erase ∅, (∏ a ∈ T \ V, (norm_T p (P a) χ + norm_T p (fun y => x a y - P a y) χ)) *
        (∏ a ∈ V, norm_T p (fun y => x a y - P a y) χ + lsA_kV g π lam dh Ih Kh K1 V) := by
  classical
  have hδ : ∀ a, ContDiff ℝ ∞ fun y => x a y - P a y := fun a => (hx a).sub (hP a)
  have e : (fun y => lsA_m g π (fun a => x a y) (fun a => d a y) (fun b => I b y) (fun Y => K Y y) T - ∏ a ∈ T, P a y) =
      fun y => (∑ V ∈ T.powerset.erase ∅, (∏ a ∈ T \ V, P a y) * ∏ a ∈ V, (x a y - P a y)) +
        ∑ X ∈ (lsA_pre π T).powerset.erase ∅, lsA_tm g π (fun a => x a y) (fun a => d a y) (fun b => I b y) (fun Y => K Y y) T X := by
    funext y
    rw [lsA_m, ← add_sum_erase _ _ (empty_mem_powerset (lsA_pre π T))]
    have e1 : lsA_tm g π (fun a => x a y) (fun a => d a y) (fun b => I b y) (fun Y => K Y y) T ∅ = ∏ a ∈ T, x a y := by
      have : lsA_pre π (∅ : Finset α) = ∅ := by ext b; simp [lsA_mem_pre]
      simp [lsA_tm, this, alg_ext_empty]
    have e2 : ∏ a ∈ T, x a y = ∏ a ∈ T, P a y + ∑ V ∈ T.powerset.erase ∅, (∏ a ∈ T \ V, P a y) * ∏ a ∈ V, (x a y - P a y) := by
      have h3 : ∏ a ∈ T, x a y = ∏ a ∈ T, ((x a y - P a y) + P a y) := prod_congr rfl fun a _ => by ring
      rw [h3, prod_add, ← add_sum_erase _ _ (empty_mem_powerset T)]
      simp only [prod_empty, one_mul, sdiff_empty]
      congr 1; exact sum_congr rfl fun V _ => mul_comm _ _
    rw [e1, e2]; ring
  have s1 : ∀ V ∈ T.powerset.erase ∅, ContDiff ℝ ∞ fun y => (∏ a ∈ T \ V, P a y) * ∏ a ∈ V, (x a y - P a y) := fun V _ => (contDiff_prod fun a _ => hP a).mul (contDiff_prod fun a _ => hδ a)
  have s2 := fun (X : Finset β) (_ : X ∈ (lsA_pre π T).powerset.erase ∅) => lsA_tm_smooth (g := g) (π := π) hx hd hI hK T X
  rw [e]
  refine (norm_T_add_le p (ContDiff.sum s1) (ContDiff.sum s2) χ).trans ?_
  simp only [mul_add, sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine (lsA_T_sum p _ s1 χ).2.trans (sum_le_sum fun V _ => ?_)
    refine (norm_T_mul_le p (contDiff_prod fun a _ => hP a) (contDiff_prod fun a _ => hδ a) χ).trans (mul_le_mul' ?_ (norm_T_prod_le p _ (fun a _ => hδ a) χ))
    exact (norm_T_prod_le p _ (fun a _ => hP a) χ).trans (prod_le_prod fun a _ => le_self_add)
  · refine (lsA_T_sum p _ s2 χ).2.trans ?_
    set Km : Finset β → ℝ≥0∞ := fun X => min (Kh X) (K1 X) with hKm
    have b1 : ∀ a, norm_T p (x a) χ ≤ norm_T p (P a) χ + norm_T p (fun y => x a y - P a y) χ := fun a => by
      have := norm_T_add_le p (hP a) (hδ a) χ
      simpa using this
    refine (sum_le_sum fun X _ => (lsA_tm_T p hx hd hI hK T X χ).trans (lsA_tm_mono (K' := Km) b1 bd bI (fun Y hY => le_min (bK Y hY) (bK1 Y hY)) T X)).trans ?_
    refine (lsA_mark h1 h2 _ dh Ih Km T).trans (sum_le_sum fun V _ => mul_le_mul_right ?_ _)
    unfold lsA_kV lsA_mk
    refine mul_le_mul_right (mul_le_mul_right (sum_le_sum fun X₁ _ => mul_le_mul' (mul_le_mul_right (min_le_right _ _) _) ?_) _) _
    exact lsA_circ_mono (fun _ _ => le_rfl) fun Y _ _ => mul_le_mul_right (min_le_left _ _) _
end Rg
