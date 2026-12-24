module

public import DSTriviality.RevSL
public import DSTriviality.BFFin
public import DSTriviality.DCPCrit

/-!
# The two Simon-Lieb inequalities in finite sets of `ℤ⁴`

`gg V` is `J` times the two-point function in the finite set `V`, and `ex S x z` the exit kernel: `J` times the sum of the two-point function in `S` between `x` and the neighbours of `z ∉ S`.
`sl_up` and `sl_low` are the inequality of Simon and Lieb and its reversal, for `S ⊆ V`.  The error has the factor `4 l / J²`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Exit

open Current Flat
open Spin (Law gV gInf)
open GS (nphi nphi_law)

variable {l mu : ℝ} {J : ℝ≥0}

/-- `J ⟨φ_x φ_y⟩_V`. -/
noncomputable def gg (l mu : ℝ) (J : ℝ≥0) (V : Finset Z4) (x y : Z4) : ℝ := J * gV (nphi l mu) (fl J) V x y

open scoped Classical in
/-- The exit kernel of `S`. -/
noncomputable def ex (l mu : ℝ) (J : ℝ≥0) (S : Finset Z4) (x z : Z4) : ℝ := if z ∈ S then 0 else ∑ u ∈ S, if Spin.nn u z then gg l mu J S x u else 0

/-- `X(x,y)`. -/
noncomputable def xx (l mu : ℝ) (J : ℝ≥0) (V S : Finset Z4) (x y : Z4) : ℝ := ∑ z ∈ V \ S, ex l mu J S x z * gg l mu J V z y

section
variable (hl : 0 < l)
include hl

lemma gg_nn (V : Finset Z4) (x y : Z4) : 0 ≤ gg l mu J V x y := mul_nonneg J.2 (Spin.gV_nonneg (nphi_law hl) fl_nonneg _ _ _)

omit hl in
lemma gg_symm (V : Finset Z4) (x y : Z4) : gg l mu J V x y = gg l mu J V y x := by unfold gg; rw [gV_symm]

omit hl in
lemma gg_out {V : Finset Z4} {x y : Z4} (h : x ∉ V ∨ y ∉ V) : gg l mu J V x y = 0 := by unfold gg gV; rw [dite_eq_right (by tauto), mul_zero]

lemma gg_mono {V W : Finset Z4} (h : V ⊆ W) (x y : Z4) : gg l mu J V x y ≤ gg l mu J W x y :=
  mul_le_mul_of_nonneg_left (Spin.gV_mono (nphi_law hl) fl_nonneg h x y) J.2

lemma ex_nn (S : Finset Z4) (x z : Z4) : 0 ≤ ex l mu J S x z := by
  unfold ex; split_ifs
  · exact le_rfl
  · exact sum_nonneg fun u _ => by split_ifs; exacts [gg_nn hl _ _ _, le_rfl]

lemma xx_nn (V S : Finset Z4) (x y : Z4) : 0 ≤ xx l mu J V S x y := sum_nonneg fun z _ => mul_nonneg (ex_nn hl _ _ _) (gg_nn hl _ _ _)

/-- The couplings inside `S` seen in `V`. -/
lemma S2_ins {V S : Finset Z4} (h : S ⊆ V) (B : Finset V) (hB : ∀ a : V, a ∈ B ↔ a.1 ∈ S) {x u : V} (hx : x ∈ B) (hu : u ∈ B) :
    PhiFour.S2 (fun _ => 4 * l) (fun _ => mu) (PhiFour.ins (fun a b : V => fl J a b) B) x u = gV (nphi l mu) (fl J) S x u := by
  classical
  rw [← Dom.G_S2 hl]
  set e : S ↪ V := ⟨fun a => ⟨a.1, h a.2⟩, fun a b h => Subtype.ext (by simpa using h)⟩ with he
  have im : ∀ a : V, a ∈ univ.map e ↔ a ∈ B := fun a => by
    rw [hB, Finset.mem_map]
    exact ⟨by rintro ⟨b, _, rfl⟩; exact b.2, fun h => ⟨⟨a.1, h⟩, mem_univ _, rfl⟩⟩
  have ex : PhiFour.ins (fun a b : V => fl J a b) B = Spin.ext0 e fun a b : V => fl J a b := by
    ext a b
    unfold PhiFour.ins Spin.ext0
    simp only [im]
  have xS := (hB x).1 hx
  have uS := (hB u).1 hu
  have g := Spin.G_ext0 (nphi_law (mu := mu) hl) e (fun a b : V => fl J a b) ⟨x.1, xS⟩ ⟨u.1, uS⟩
  rw [ex]
  refine (show _ = _ from g).trans ?_
  unfold gV; rw [dite_eq_left ⟨xS, uS⟩]
  rfl

lemma S2_V (V : Finset Z4) (x y : V) : PhiFour.S2 (fun _ => 4 * l) (fun _ => mu) (fun a b : V => fl J a b) x y = gV (nphi l mu) (fl J) V x y := by
  refine (Dom.G_S2 hl (fun a b : V => fl J a b) x y).symm.trans ?_
  unfold gV; rw [dite_eq_left ⟨x.2, y.2⟩]

/-- `X`, translated. -/
lemma XX_eq (J0 : 0 < J) {V S : Finset Z4} (h : S ⊆ V) (B : Finset V) (hB : ∀ a : V, a ∈ B ↔ a.1 ∈ S) {x : V} (hx : x ∈ B) (y : V) :
    J * PhiFour.XX (fun _ => 4 * l) (fun _ => mu) (fun a b : V => fl J a b) B x y = xx l mu J V S x y := by
  classical
  have xS := (hB x).1 hx
  have a1 : ∀ F : Z4 → ℝ, ∑ z ∈ V \ S, F z = ∑ z ∈ Bᶜ, F z.1 := fun F => by
    refine (sum_bij (fun (z : V) _ => z.1) (fun z hz => mem_sdiff.2 ⟨z.2, mt (hB z).2 (mem_compl.1 hz)⟩) (fun _ _ _ _ h => Subtype.ext h)
      (fun z hz => ⟨⟨z, (mem_sdiff.1 hz).1⟩, mem_compl.2 (mt (hB _).1 (mem_sdiff.1 hz).2), rfl⟩) fun _ _ => rfl).symm
  have a2 : ∀ F : Z4 → ℝ, ∑ z ∈ S, F z = ∑ z ∈ B, F z.1 := fun F => by
    refine (sum_bij (fun (z : V) _ => z.1) (fun z hz => (hB z).1 hz) (fun _ _ _ _ h => Subtype.ext h)
      (fun z hz => ⟨⟨z, h hz⟩, (hB _).2 hz, rfl⟩) fun _ _ => rfl).symm
  unfold xx PhiFour.XX
  rw [a1, mul_sum]
  have e1 : ∀ z ∈ Bᶜ, ex l mu J S x z * gg l mu J V z y = ∑ u ∈ B, (if Spin.nn u.1 z.1 then gg l mu J S x u else 0) * gg l mu J V z y := fun z hz => by
    unfold ex; rw [ite_eq_right (mt (hB z).2 (mem_compl.1 hz)), a2, sum_mul]
  rw [sum_congr rfl e1, sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [S2_ins hl h B hB hx hu, mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [S2_V hl]
  have f : fl J u z = if Spin.nn u.1 z.1 then (J : ℝ) else 0 := rfl
  change (J : ℝ) * (gV (nphi l mu) (fl J) S x u * (fl J u z * gV (nphi l mu) (fl J) V z y)) = _
  rw [f]; unfold gg
  split_ifs <;> ring

/-- **The Simon-Lieb inequality.** -/
theorem sl_up (J0 : 0 < J) {V S : Finset Z4} (h : S ⊆ V) {x : Z4} (hx : x ∈ S) (y : Z4) : gg l mu J V x y ≤ gg l mu J S x y + xx l mu J V S x y := by
  classical
  by_cases hy : y ∈ V
  swap
  · rw [gg_out (Or.inr hy)]; exact add_nonneg (gg_nn hl _ _ _) (xx_nn hl _ _ _ _)
  set B : Finset V := univ.filter fun a => a.1 ∈ S with hBd
  have hB : ∀ a : V, a ∈ B ↔ a.1 ∈ S := fun a => by simp [hBd]
  have xB : (⟨x, h hx⟩ : V) ∈ B := (hB _).2 hx
  have k := PhiFour.simon_lieb (lam := fun _ : V => 4 * l) (J := fun a b : V => fl J a b) (B := B) (fun _ => by positivity) (fun a b => fl_nonneg _ _)
    (by ext a b; exact fl_symm _ _) (fun _ => mu) xB ⟨y, hy⟩
  have k := mul_le_mul_of_nonneg_left k J.2
  rw [S2_V hl] at k
  unfold PhiFour.UB at k
  rw [mul_add] at k
  change (J : ℝ) * _ ≤ J * _ + J * _ at k
  rw [XX_eq hl J0 h B hB xB] at k
  refine k.trans (le_of_eq ?_)
  congr 1
  split_ifs with hyB
  · rw [S2_ins hl h B hB xB hyB]; rfl
  · rw [gg_out (Or.inr (mt (hB _).2 hyB)), mul_zero]

/-- **The reversed inequality.** -/
theorem sl_low (J0 : 0 < J) {V S : Finset Z4} (h : S ⊆ V) {x y : Z4} (hx : x ∈ S) (hy : y ∈ V) : gg l mu J S x y + xx l mu J V S x y
      - l / (J : ℝ) ^ 2 * ∑ v ∈ S, gg l mu J S x v * xx l mu J V S v v * (4 * (gg l mu J S v y + xx l mu J V S v y) + 8 * gg l mu J V v y) ≤ gg l mu J V x y := by
  classical
  have Jp : (0 : ℝ) < J := by exact_mod_cast J0
  set B : Finset V := univ.filter fun a => a.1 ∈ S with hBd
  have hB : ∀ a : V, a ∈ B ↔ a.1 ∈ S := fun a => by simp [hBd]
  have xB : (⟨x, h hx⟩ : V) ∈ B := (hB _).2 hx
  have a2 : ∀ F : Z4 → ℝ, ∑ z ∈ S, F z = ∑ z ∈ B, F z.1 := fun F => by
    refine (sum_bij (fun (z : V) _ => z.1) (fun z hz => (hB z).1 hz) (fun _ _ _ _ h => Subtype.ext h)
      (fun z hz => ⟨⟨z, h hz⟩, (hB _).2 hz, rfl⟩) fun _ _ => rfl).symm
  have k := PhiFour.rev_simon_lieb (lam := fun _ : V => 4 * l) (J := fun a b : V => fl J a b) (B := B) (fun _ => by positivity) (fun a b => fl_nonneg _ _)
    (by ext a b; exact fl_symm _ _) (fun _ => mu) xB ⟨y, hy⟩
  have U : ∀ v ∈ B, (J : ℝ) * PhiFour.UB (fun _ : V => 4 * l) (fun _ => mu) (fun a b : V => fl J a b) B v ⟨y, hy⟩ = gg l mu J S v y + xx l mu J V S v y := fun v hv => by
    unfold PhiFour.UB
    rw [mul_add]
    change (J : ℝ) * _ + J * _ = _
    rw [XX_eq hl J0 h B hB hv]
    congr 1
    split_ifs with hyB
    · rw [S2_ins hl h B hB hv hyB]; rfl
    · rw [gg_out (Or.inr (mt (hB _).2 hyB)), mul_zero]
  have k := mul_le_mul_of_nonneg_left k J.2
  rw [S2_V hl] at k
  rw [mul_sub] at k
  change (J : ℝ) * _ - J * _ ≤ J * _ at k
  rw [U _ xB] at k
  refine le_trans (le_of_eq ?_) k
  congr 1
  unfold PhiFour.Er
  rw [a2, ← sum_add_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [S2_V hl, S2_ins hl h B hB xB hv, ← U v hv, ← XX_eq hl J0 h B hB hv v]
  unfold gg
  field_simp
  ring

end

end DSTriviality.Exit
