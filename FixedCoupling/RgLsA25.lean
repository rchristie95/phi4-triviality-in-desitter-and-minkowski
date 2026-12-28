import FixedCoupling.RgLsA24
/-!
Package S4b (first half), part 25: the expansion on every set of big blocks, its Möbius inverse; dependence on the fields; far big blocks are independent.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
section alg
variable {α β R : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] {g : SimpleGraph β} {π : β → α} [CommSemiring R] {x d : α → R} {I : β → R} {K : Finset β → R}
/-- `lsA_expand` on the set `U`. -/
theorem lsA_expandU (hx : ∀ a, d a * ∏ b ∈ lsA_pre π {a}, I b = 1 + x a) (U : Finset α) :
    (∏ a ∈ U, d a) * circ g I K (lsA_pre π U) = ∑ T ∈ U.powerset, lsA_m g π x d I K T := by
  have h1 : ∀ X ∈ (lsA_pre π U).powerset, (∏ a ∈ U, d a) * ((∏ b ∈ lsA_pre π U \ X, I b) * ext g K X) = ∑ T ∈ U.powerset.filter (fun T : Finset α => X.image π ⊆ T), lsA_tm g π x d I K T X := by
    intro X hX
    set V := X.image π with hV
    have hVU : V ⊆ U := lsA_image_sub.2 (mem_powerset.1 hX)
    have e1 : lsA_pre π U \ X = (lsA_pre π V \ X) ∪ lsA_pre π (U \ V) := by
      ext b
      have h : b ∈ X → π b ∈ V := fun h => mem_image_of_mem _ h
      have h' : π b ∈ V → π b ∈ U := fun h => hVU h
      simp only [mem_sdiff, mem_union, lsA_mem_pre]; tauto
    have e2 : Disjoint (lsA_pre π V \ X) (lsA_pre π (U \ V)) := by
      rw [disjoint_left]; intro b h1 h2
      simp only [mem_sdiff, lsA_mem_pre] at h1 h2; tauto
    have e3 : ∏ b ∈ lsA_pre π (U \ V), I b = ∏ a ∈ U \ V, ∏ b ∈ lsA_pre π {a}, I b := by
      rw [← prod_biUnion]
      · refine prod_congr ?_ fun _ _ => rfl
        ext b; simp [lsA_mem_pre]
      · intro a _ a' _ h
        rw [Function.onFun, disjoint_left]; intro b h1 h2
        simp only [lsA_mem_pre, mem_singleton] at h1 h2; exact h (h1.symm.trans h2)
    have e4 : (∏ a ∈ U \ V, d a) * ∏ a ∈ U \ V, ∏ b ∈ lsA_pre π {a}, I b = ∑ W ∈ (U \ V).powerset, ∏ a ∈ W, x a := by
      rw [← prod_mul_distrib, prod_congr rfl fun a _ => hx a, prod_one_add]
    rw [e1, prod_union e2, e3, ← prod_sdiff hVU]
    calc _ = ((∏ a ∈ U \ V, d a) * ∏ a ∈ U \ V, ∏ b ∈ lsA_pre π {a}, I b) * ((∏ a ∈ V, d a) * ((∏ b ∈ lsA_pre π V \ X, I b) * ext g K X)) := by ring
      _ = ∑ W ∈ (U \ V).powerset, (∏ a ∈ W, x a) * ((∏ a ∈ V, d a) * ((∏ b ∈ lsA_pre π V \ X, I b) * ext g K X)) := by rw [e4, sum_mul]
      _ = _ := by
        refine sum_bij' (fun W _ => V ∪ W) (fun T _ => T \ V) ?_ ?_ ?_ ?_ ?_
        · intro W hW
          rw [mem_powerset] at hW
          exact mem_filter.2 ⟨mem_powerset.2 (union_subset hVU (hW.trans sdiff_subset)), subset_union_left⟩
        · intro T hT
          exact mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 (mem_filter.1 hT).1) Subset.rfl)
        · intro W hW
          rw [mem_powerset] at hW
          exact union_sdiff_cancel_left (disjoint_left.2 fun a h1 h2 => (mem_sdiff.1 (hW h2)).2 h1)
        · intro T hT; exact union_sdiff_of_subset (mem_filter.1 hT).2
        · intro W hW
          rw [mem_powerset] at hW
          rw [lsA_tm, ← hV, union_sdiff_cancel_left (disjoint_left.2 fun a h1 h2 => (mem_sdiff.1 (hW h2)).2 h1)]
  rw [circ, mul_sum, sum_congr rfl h1]
  simp only [lsA_m]
  refine sum_comm' fun X T => ?_
  simp only [mem_powerset, mem_filter]
  constructor
  · rintro ⟨-, h2, h3⟩; exact ⟨lsA_image_sub.1 h3, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans fun b hb => lsA_mem_pre.2 (h2 (lsA_mem_pre.1 hb)), h2, lsA_image_sub.2 h1⟩
end alg
/-- Möbius inverse. -/
theorem lsA_m_moeb {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] {g : SimpleGraph β} {π : β → α} {x d : α → ℂ} {I : β → ℂ} {K : Finset β → ℂ}
    (hx : ∀ a, d a * ∏ b ∈ lsA_pre π {a}, I b = 1 + x a) (T : Finset α) :
    lsA_m g π x d I K T = ∑ U ∈ T.powerset, (-1 : ℂ) ^ (T \ U).card * ((∏ a ∈ U, d a) * circ g I K (lsA_pre π U)) := by
  simp only [lsA_expandU hx]
  induction T using Finset.strongInduction with
  | H T ih =>
    have h2 : ∀ Y ⊆ T, ∑ V ∈ Y.powerset, (-1 : ℂ) ^ (Y \ V).card * ∑ Z ∈ V.powerset, lsA_m g π x d I K Z = lsA_m g π x d I K Y := by
      have base := fun X : Finset α => ln_moeb (fun V => ∑ Z ∈ V.powerset, lsA_m g π x d I K Z) X
      intro Y
      induction Y using Finset.strongInduction with
      | H Y ih2 =>
        intro hY
        have hb := base Y
        rw [← add_sum_erase _ _ (mem_powerset_self Y), ← add_sum_erase _ (fun Z => lsA_m g π x d I K Z) (mem_powerset_self Y)] at hb
        have : ∑ Z ∈ Y.powerset.erase Y, ∑ V ∈ Z.powerset, (-1 : ℂ) ^ (Z \ V).card * ∑ Z ∈ V.powerset, lsA_m g π x d I K Z = ∑ Z ∈ Y.powerset.erase Y, lsA_m g π x d I K Z := by
          refine sum_congr rfl fun Z hZ => ?_
          obtain ⟨a1, a2⟩ := mem_erase.1 hZ
          have a3 := mem_powerset.1 a2
          exact ih2 Z (Finset.ssubset_iff_subset_ne.2 ⟨a3, a1⟩) (a3.trans hY)
        rw [this] at hb
        exact add_right_cancel hb
    exact (h2 T Subset.rfl).symm

variable {E : fl_Par} {m : ℕ} {V : E.Pot} {K : E.Act E.J}
/-- The activity of `T` before the expectation. -/
noncomputable def lsA_mf (E : fl_Par) (m : ℕ) (V : E.Pot) (K : E.Act E.J) (T : Finset (E.Blk (E.J + m))) (χ ζ : E.Fld) : ℂ :=
  lsA_m (st_G E.L E.N E.J) (lsA_up m) (fun a => lsA_xf E m V a χ ζ) (fun a => lsA_df E m V a χ) (fun b => st_I (E.w E.J) V b (χ + ζ)) (fun X => K X (χ + ζ)) T
/-- The activity. -/
noncomputable def lsA_af (E : fl_Par) (m : ℕ) (V : E.Pot) (K : E.Act E.J) (T : Finset (E.Blk (E.J + m))) (χ : E.Fld) : ℂ := ∫ ζ, lsA_mf E m V K T χ ζ ∂(mom_ga (sh_Γ E m))
/-- The sites of a set of big blocks. -/
def lsA_YU (T : Finset (E.Blk (E.J + m))) : Set E.Site := {x | ∃ a ∈ T, x ∈ lsA_Yf E m a}

variable (H : lsA_Pr E m V K)
include H
lemma lsA_Y_far {a a' : E.Blk (E.J + m)} (h : a ≠ a') (h' : ¬ (st_G E.L E.N (E.J + m)).Adj a a') : ∀ x ∈ lsA_Yf E m a, ∀ y ∈ lsA_Yf E m a', sh_Γ E m x y = 0 := by
  rintro x ⟨b, hb, hx⟩ y ⟨b', hb', hy⟩
  refine H.rng x y ?_
  by_contra hc
  have h1 : cov_len (y - x) + 36 * E.L ^ E.J ≤ E.L ^ (E.J + m) := by
    have h2 := H.hm
    have h3 : (72:ℝ) * (E.L:ℝ) ^ E.J ≤ (E.L:ℝ) ^ (E.J + m) := by
      rw [pow_add, mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity)
    have : (cov_len (y - x) : ℝ) + 36 * (E.L:ℝ) ^ E.J ≤ (E.L:ℝ) ^ (E.J + m) := by linarith [not_le.1 hc]
    exact_mod_cast this
  rcases lsA_near H.hj hx hy h1 with q | q
  · exact h (by rw [← hb, ← hb', q])
  · exact h' (by rw [← hb, ← hb']; exact q)
lemma lsA_YU_far {A B : Finset (E.Blk (E.J + m))} (h : alg_Far (st_G E.L E.N (E.J + m)) A B) : ∀ x ∈ lsA_YU A, ∀ y ∈ lsA_YU B, sh_Γ E m x y = 0 := by
  rintro x ⟨a, ha, hx⟩ y ⟨b, hb, hy⟩
  exact lsA_Y_far H (h a ha b hb).1 (h a ha b hb).2 x hx y hy
lemma lsA_Y_sub (a : E.Blk (E.J + m)) : lsA_Yf E m a ⊆ st_nb 1 a := by
  rintro x ⟨b, rfl, hx⟩
  exact lsA_nb_up H.hj (by have := H.hm; omega) b hx

lemma lsA_VX_dep (a : E.Blk (E.J + m)) : norm_Dep (st_VX V (st_bl a)) (lsA_Yf E m a) := fun φ ψ e => by
  rw [lsA_VXb H, lsA_VXb H]
  exact sum_congr rfl fun b hb => lsA_Vb_dep b φ ψ fun x hx => e x ⟨b, by simpa [lsA_mem_pre] using hb, hx⟩
lemma lsA_A_dep (a : E.Blk (E.J + m)) {χ χ' ζ ζ' : E.Fld} (h : ∀ x ∈ lsA_Yf E m a, χ x = χ' x) (h' : ∀ x ∈ lsA_Yf E m a, ζ x = ζ' x) : lsA_Af E m V a χ ζ = lsA_Af E m V a χ' ζ' := by
  rw [lsA_Af, lsA_Af, stF_E_dep (lsA_VX_dep H a) χ χ' h, lsA_VX_dep H a (χ + ζ) (χ' + ζ') fun x hx => by simp [h x hx, h' x hx]]
lemma lsA_v_dep (a : E.Blk (E.J + m)) {χ χ' ζ ζ' : E.Fld} (h : ∀ x ∈ lsA_Yf E m a, χ x = χ' x) (h' : ∀ x ∈ lsA_Yf E m a, ζ x = ζ' x) : lsA_vf E m V a χ ζ = lsA_vf E m V a χ' ζ' :=
  sum_congr rfl fun b hb => H.Wd b _ _ fun x hx => by
    have : x ∈ lsA_Yf E m a := ⟨b, by simpa [lsA_mem_pre] using hb, hx⟩
    simp [h x this, h' x this]
lemma lsA_x_dep (a : E.Blk (E.J + m)) {χ χ' ζ ζ' : E.Fld} (h : ∀ x ∈ lsA_Yf E m a, χ x = χ' x) (h' : ∀ x ∈ lsA_Yf E m a, ζ x = ζ' x) : lsA_xf E m V a χ ζ = lsA_xf E m V a χ' ζ' := by
  rw [lsA_xf, lsA_xf, lsA_A_dep H a h h']
  congr 2
  refine prod_congr rfl fun b hb => congrArg (1 + ·) (H.Wd b _ _ fun x hx => ?_)
  have : x ∈ lsA_Yf E m a := ⟨b, by simpa [lsA_mem_pre] using hb, hx⟩
  simp [h x this, h' x this]
lemma lsA_m_dep (T : Finset (E.Blk (E.J + m))) {χ χ' ζ ζ' : E.Fld} (h : ∀ x ∈ lsA_YU T, χ x = χ' x) (h' : ∀ x ∈ lsA_YU T, ζ x = ζ' x) : lsA_mf E m V K T χ ζ = lsA_mf E m V K T χ' ζ' := by
  have hY : ∀ a ∈ T, ∀ x ∈ lsA_Yf E m a, x ∈ lsA_YU T := fun a ha x hx => ⟨a, ha, hx⟩
  have hb : ∀ b ∈ lsA_pre (lsA_up m) T, ∀ x ∈ st_nb 17 b, x ∈ lsA_YU T := fun b hb x hx => ⟨lsA_up m b, lsA_mem_pre.1 hb, b, rfl, hx⟩
  refine sum_congr rfl fun X hX => ?_
  have hX := mem_powerset.1 hX
  have hi : X.image (lsA_up m) ⊆ T := lsA_image_sub.2 hX
  unfold lsA_tm
  refine congrArg₂ (· * ·) (prod_congr rfl fun a ha => ?_) (congrArg₂ (· * ·) (prod_congr rfl fun a ha => ?_) (congrArg₂ (· * ·) (prod_congr rfl fun b hb' => ?_) ?_))
  · have ha := (mem_sdiff.1 ha).1
    exact lsA_x_dep H a (fun x hx => h x (hY a ha x hx)) fun x hx => h' x (hY a ha x hx)
  · exact congrArg Complex.exp (stF_E_dep (lsA_VX_dep H a) χ χ' fun x hx => h x (hY a (hi ha) x hx))
  · have hb' : b ∈ lsA_pre (lsA_up m) T := lsA_mem_pre.2 (hi (lsA_mem_pre.1 (mem_sdiff.1 hb').1))
    have e : ∀ x ∈ st_nb 17 b, (χ + ζ) x = (χ' + ζ') x := fun x hx => by simp [h x (hb b hb' x hx), h' x (hb b hb' x hx)]
    simp only [st_I]; rw [lsA_Vb_dep b _ _ e, H.Wd b _ _ e]
  · refine prod_congr rfl fun Y hY' => ?_
    obtain ⟨h1, h2, -⟩ := alg_mem_comps.1 hY'
    refine H.Kad.dep Y h2 _ _ ?_
    rintro x ⟨b, hbY, hx⟩
    have hb' := hX (h1 hbY)
    have hx' : x ∈ st_nb 17 b := by
      obtain ⟨n, hn, q⟩ := lsA_mem_nb.1 hx
      refine lsA_mem_nb.2 ⟨n, fun i => ?_, q⟩
      have := hn i
      push_cast at this ⊢
      have h0 : (0:ℤ) ≤ (E.L:ℤ) ^ E.J := by positivity
      constructor <;> nlinarith [this.1, this.2]
    simp [h x (hb b hb' x hx'), h' x (hb b hb' x hx')]
/-- `a_T` depends on the field near `T` only. -/
lemma lsA_af_dep (T : Finset (E.Blk (E.J + m))) : norm_Dep (lsA_af E m V K T) (lsA_YU T) := fun _ _ e =>
  integral_congr_ae (ae_of_all _ fun _ => lsA_m_dep H T e fun _ _ => rfl)
end Rg
