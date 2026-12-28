import DSTriviality.TorBox
import DSTriviality.DCPCrit
/-!
# The torus and a general finite set

`crX_torus`: if a set `S` in the box of radius `r` has flux at most `θ`, then `(1 - θ) ∑_y G_T(0, y) ≤ ∑_{x ∈ S} ⟨φ_0 φ_x⟩_S` on the torus of side `n > 2 r + 1`.
This is `sum_torus` with a set in place of a box.
-/
open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace Rg
open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Src DSTriviality.GS
open DSTriviality.Spin (G gV Law)
variable {n : ℕ} [NeZero n] {ρ : Measure ℝ} {r : ℕ} {S : Finset Z4}

lemma crX_inj (hn : 2 * r + 1 < n) (hS : S ⊆ zb r) : Set.InjOn (pr n) S := fun x hx y hy h =>
  pr_inj hn ((mem_zb.1 (hS hx)).trans (Nat.le_succ _)) (mem_zb.1 (hS hy)) h

/-- The set inside the torus. -/
def crX_emb (hn : 2 * r + 1 < n) (hS : S ⊆ zb r) : S ↪ To n := ⟨fun x => pr n x, fun x y h => Subtype.ext (crX_inj hn hS x.2 y.2 h)⟩

lemma crX_emb_mem (hn : 2 * r + 1 < n) (hS : S ⊆ zb r) (v : To n) : v ∈ univ.map (crX_emb hn hS) ↔ v ∈ S.image (pr n) := by
  rw [Finset.mem_map, mem_image]
  constructor
  · rintro ⟨x, _, rfl⟩; exact ⟨x.1, x.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩

lemma crX_fl (J : ℝ≥0) (hn : 2 * r + 1 < n) (hS : S ⊆ zb r) (x y : S) : mJ (tJ J) (crX_emb hn hS x) (crX_emb hn hS y) = fl J x y := by
  change ((tJ J (pr n x) (pr n y) : ℝ≥0) : ℝ) = _
  have k := nn_box hn (mem_zb.1 (hS x.2)) (mem_zb.1 (hS y.2))
  unfold tJ tA fl
  by_cases h : Spin.nn x.1 y.1
  · rw [ite_eq_left h, ite_eq_left (k.2 h), mul_one]
  · rw [ite_eq_right h, ite_eq_right (mt k.1 h), mul_zero, NNReal.coe_zero]

lemma crX_cut_in (hρ : Law ρ) (J : ℝ≥0) (hn : 2 * r + 1 < n) (hS : S ⊆ zb r) (S0 : (0 : Z4) ∈ S) {x : Z4} (hx : x ∈ S) :
    G ρ (mJ (Jin (tJ J) (S.image (pr n)))) 0 (pr n x) = gV ρ (fl J) S 0 x := by
  have ex : mJ (Jin (tJ J) (S.image (pr n))) = Spin.ext0 (crX_emb hn hS) (mJ (tJ J)) := by
    ext a b
    unfold mJ Jin Spin.ext0
    simp only [crX_emb_mem]
    split_ifs <;> rfl
  have g := Spin.G_ext0 hρ (crX_emb hn hS) (mJ (tJ J)) ⟨0, S0⟩ ⟨x, hx⟩
  simp only [crX_fl] at g
  rw [ex]
  unfold gV
  rw [dite_eq_left ⟨S0, hx⟩, ← g]
  change _ = G ρ _ (pr n 0) (pr n x)
  rw [pr_zero]

lemma crX_cut_out (hρ : Law ρ) (hL : LiebLaw ρ) (J : ℝ≥0) (n1 : 1 < n) (S0 : (0 : Z4) ∈ S) {v : To n} (hv : v ∉ S.image (pr n)) :
    G ρ (mJ (Jin (tJ J) (S.image (pr n)))) 0 v = 0 := by
  set B := S.image (pr n)
  have z : (0 : To n) ∈ B := mem_image.2 ⟨0, S0, pr_zero⟩
  refine le_antisymm ?_ (Spin.G_nonneg hρ (fun _ _ => NNReal.coe_nonneg _) _ _)
  refine (hL (Jin (tJ J) B) (fun a b => ?_) (fun a => ?_) B z hv).trans_eq ?_
  · unfold Jin; rw [tJ_symm]; simp only [and_comm]
  · unfold Jin tJ; rw [tA_diag n1, mul_zero, ite_self]
  · refine sum_eq_zero fun u _ => sum_eq_zero fun v hv => ?_
    have : Jin (tJ J) B u v = 0 := ite_eq_right fun h => (mem_compl.1 hv) h.2
    rw [this, NNReal.coe_zero, mul_zero, zero_mul]

open Classical in
/-- **The torus and the set.** -/
theorem crX_torus_step (hρ : Law ρ) (hA : AddLaw ρ) (hL : LiebLaw ρ) (J : ℝ≥0) (hn : 2 * r + 1 < n) (hS : S ⊆ zb r) (S0 : (0 : Z4) ∈ S) {W : Finset Z4}
    (SW : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W) (y : To n) :
    gT ρ J n 0 y ≤ G ρ (mJ (Jin (tJ J) (S.image (pr n)))) 0 y + ∑ x ∈ S, ∑ w ∈ W \ S, (if Spin.nn x w then J * gV ρ (fl J) S 0 x else 0) * gT ρ J n (pr n w) y := by
  have n1 : 1 < n := by omega
  set B := S.image (pr n) with hB
  set J₂ : To n → To n → ℝ≥0 := fun u v => if u ∈ B ∧ v ∈ B then 0 else tJ J u v with hJ₂
  have sm : (fun u v => Jin (tJ J) B u v + J₂ u v) = tJ (n := n) J := by
    ext u v; simp only [Jin, hJ₂]; split_ifs <;> simp
  have a := hA (Jin (tJ J) B) J₂ (fun a b => by unfold Jin; rw [tJ_symm]; simp only [and_comm]) (fun a b => by simp only [hJ₂]; rw [tJ_symm]; simp only [and_comm])
    (fun a => by unfold Jin tJ; rw [tA_diag n1, mul_zero, ite_self]) (fun a => by simp only [hJ₂, tJ]; rw [tA_diag n1, mul_zero, ite_self]) 0 y
  rw [sm] at a
  refine a.trans (add_le_add le_rfl ?_)
  have g0 : ∀ v, 0 ≤ gT ρ J n v y := fun v => gT_nonneg hρ J v y
  have w0 : ∀ x : Z4, 0 ≤ gV ρ (fl J) S 0 x := fun x => Spin.gV_nonneg hρ fl_nonneg _ _ _
  have s1 : ∑ u, ∑ v, G ρ (mJ (Jin (tJ J) B)) 0 u * J₂ u v * G ρ (mJ (tJ J)) v y = ∑ x ∈ S, ∑ v, gV ρ (fl J) S 0 x * J₂ (pr n x) v * gT ρ J n v y := by
    rw [← sum_subset (subset_univ B) fun u _ hu => sum_eq_zero fun v _ => by rw [crX_cut_out hρ hL J n1 S0 hu, zero_mul, zero_mul], hB, sum_image (crX_inj hn hS)]
    exact sum_congr rfl fun x hx => sum_congr rfl fun v _ => by rw [crX_cut_in hρ J hn hS S0 hx]; rfl
  rw [s1]
  refine sum_le_sum fun x hx => ?_
  have xr := mem_zb.1 (hS hx)
  set M := (W \ S).filter fun w => Spin.nn x w with hM
  have t1 : ∑ v, gV ρ (fl J) S 0 x * J₂ (pr n x) v * gT ρ J n v y ≤ ∑ v ∈ M.image (pr n), J * gV ρ (fl J) S 0 x * gT ρ J n v y := by
    rw [← sum_subset (subset_univ (M.image (pr n)))]
    · refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (g0 v)
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (w0 x)
      have : J₂ (pr n x) v ≤ J := by
        simp only [hJ₂, tJ, tA]; split_ifs <;> simp
      exact_mod_cast this
    · intro v _ hv
      have : J₂ (pr n x) v = 0 := by
        by_contra k
        have k1 : v ∉ B := fun h => k (by simp only [hJ₂]; rw [ite_eq_left ⟨mem_image.2 ⟨x, hx, rfl⟩, h⟩])
        have k2 : tnn (pr n x) v := by
          by_contra k2
          refine k ?_
          simp only [hJ₂, tJ, tA, k2, ite_false, mul_zero, ite_self]
        obtain ⟨w, h1, h2⟩ := lift_nn k2
        have wS : w ∉ S := fun h => k1 (mem_image.2 ⟨w, h, h2⟩)
        exact hv (mem_image.2 ⟨w, mem_filter.2 ⟨mem_sdiff.2 ⟨SW x hx w h1, wS⟩, h1⟩, h2⟩)
      rw [this, NNReal.coe_zero, mul_zero, zero_mul]
  refine t1.trans ?_
  have t2 : ∀ (s : Finset Z4) (F : To n → ℝ), (∀ v, 0 ≤ F v) → ∑ v ∈ s.image (pr n), F v ≤ ∑ q ∈ s, F (pr n q) := fun s F F0 => by
    rw [← sum_fiberwise_of_maps_to (g := pr n) (t := s.image (pr n)) (fun q hq => mem_image_of_mem _ hq)]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hv
    exact single_le_sum (f := fun q : Z4 => F (pr n q)) (fun q _ => F0 _) (mem_filter.2 ⟨hq, rfl⟩)
  refine (t2 M (fun v => J * gV ρ (fl J) S 0 x * gT ρ J n v y) fun v => mul_nonneg (mul_nonneg J.2 (w0 x)) (g0 v)).trans_eq ?_
  rw [hM, sum_filter]
  exact sum_congr rfl fun w _ => by split_ifs <;> simp

/-- **The susceptibility of the torus**, from the flux of a set. -/
theorem crX_torus (hρ : Law ρ) (hA : AddLaw ρ) (hL : LiebLaw ρ) (J : ℝ≥0) (hn : 2 * r + 1 < n) (hS : S ⊆ zb r) (S0 : (0 : Z4) ∈ S) {W : Finset Z4}
    (SW : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W) : (1 - Ys ρ J S W) * ∑ y, gT ρ J n 0 y ≤ ∑ x ∈ S, gV ρ (fl J) S 0 x := by
  classical
  have h := sum_le_sum fun y (_ : y ∈ univ) => crX_torus_step hρ hA hL J hn hS S0 SW y
  have c : ∑ y, G ρ (mJ (Jin (tJ J) (S.image (pr n)))) 0 y = ∑ x ∈ S, gV ρ (fl J) S 0 x := by
    rw [← sum_subset (subset_univ (S.image (pr n))) fun u _ hu => by rw [crX_cut_out hρ hL J (by omega) S0 hu], sum_image (crX_inj hn hS)]
    exact sum_congr rfl fun x hx => by rw [crX_cut_in hρ J hn hS S0 hx]
  have d : ∑ y, ∑ x ∈ S, ∑ w ∈ W \ S, (if Spin.nn x w then J * gV ρ (fl J) S 0 x else 0) * gT ρ J n (pr n w) y = Ys ρ J S W * ∑ y, gT ρ J n 0 y := by
    have t : ∀ w, ∑ y, gT ρ J n (pr n w) y = ∑ y, gT ρ J n 0 y := fun w => gT_sum hρ J _
    generalize ∑ y, gT ρ J n 0 y = X at t ⊢
    unfold Ys
    rw [sum_comm, mul_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, mul_sum, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sum, t, mul_ite, mul_zero]
  rw [sum_add_distrib, c, d] at h
  linarith

end Rg
