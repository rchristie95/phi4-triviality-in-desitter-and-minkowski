import RealTime.LatWRef
import RealTime.GapRefl
import RealTime.SoftStatement
import RealTime.GapHalf
/-!
# Correlation inequalities for `φ⁴` with a site term `½ γ(x) φ_x²`

`dK γ`: nearest neighbour coupling `1` and the site term `γ ≥ 0`, bounded.  For states on a part `D` of the lattice:
* `cmp_two`: the two-point function decreases with `γ` and increases with `D` (Griffiths);
* `refl_pot`: with a `γ` on `ℤ⁴` that is symmetric under `x₃ ↦ -x₃`, the half-space model with a smaller site term, moved by `k`, is above `S(x,y) - S(x,θy)`, where `S` is the two-point function on `ℤ⁴`;
* `fold_pot`: `S(x,θy) ≤ S(x,y)` for `x₃, y₃ > 0` (Messager and Miracle-Solé).
-/
open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal
open FlatTriviality
namespace RealTime.AdsM
open DSTriviality DSTriviality.Dom DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb)
open DSTriviality.Phi4 (Cfg)
open DSTriviality.Spin (Law G gV gV_mono gV_nonneg griffiths2)
open RealTime.AdsT (pad)
open RealTime.Soft (potK)

open Classical in
/-- Coupling `1` between neighbours and the term `-½ γ(x) φ_x²` in the exponent. -/
noncomputable def dK (γ : Z4 → ℝ) (x y : Z4) : ℝ := fl 1 x y + if x = y then -γ x else 0

open Classical in
lemma fl_one (x y : Z4) : fl 1 x y = if nbr x y then 1 else 0 := by
  unfold fl
  by_cases k : nbr x y
  · rw [ite_eq_left k, ite_eq_left ((nbr_iff x y).1 k)]; simp
  · rw [ite_eq_right k, ite_eq_right fun h => k ((nbr_iff x y).2 h)]

open Classical in
lemma dK_of (γ : Z4 → ℝ) (x y : Z4) : (if nbr x y then (1 : ℝ) else if x = y then -γ x else 0) = dK γ x y := by
  unfold dK
  rw [fl_one]
  by_cases k : nbr x y
  · rw [ite_eq_left k, ite_eq_left k, ite_eq_right (nbr_ne k), add_zero]
  · rw [ite_eq_right k, ite_eq_right k, zero_add]

lemma potK_dK (a m : ℝ) (V : (Fin 4 → ℝ) → ℝ) : potK a m V = dK fun x => a ^ 2 * m * V fun i => a * x i := by
  ext x y; rw [← dK_of]; rfl

lemma phiK_dK (M2 : ℝ) : phiK 1 M2 = dK fun x => (M2 + 2) / (x 3 : ℝ) ^ 2 := by
  ext x y; rw [← dK_of]; unfold phiK; rw [one_mul]

variable {D D' : Z4 → Prop} {γ γ' : Z4 → ℝ} {l b U : ℝ}

lemma dK_diag (x : Z4) : dK γ x x = -γ x := by
  unfold dK; rw [fl_eq, ite_eq_left rfl, zero_add]

lemma dK_below (h : ∀ x, D x → 0 ≤ γ x) : Below 1 (dK γ) D := by
  refine ⟨fun x y _ _ k => ?_, fun x y hx _ => ?_, fun x y _ _ => ?_⟩
  · unfold dK; rw [ite_eq_right k, add_zero]; exact fl_nonneg _ _
  · unfold dK; split_ifs
    · linarith [h x hx]
    · rw [add_zero]
  · unfold dK; rw [fl_symm x y]
    by_cases h : x = y
    · rw [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- `σ` is an infinite-volume state on `D` with the site term `γ`. -/
def St (hl : 0 < l) (b : ℝ) (γ : Z4 → ℝ) (D : Z4 → Prop) (σ : ProbabilityMeasure Cfg) : Prop := IsLim (good_phi hl b).nice.law (dK γ) D σ

/-- The two-point function. -/
noncomputable def S2 (σ : ProbabilityMeasure Cfg) (x y : Z4) : ℝ := ∫ φ, φ x * φ y ∂(σ : Measure Cfg)

/-- The two-point function as a supremum over finite volumes. -/
lemma St.vol (hl : 0 < l) {σ : ProbabilityMeasure Cfg} (h : St hl b γ D σ) (g0 : ∀ x, D x → 0 ≤ γ x) (gU : ∀ x, D x → γ x ≤ U) {x y : Z4} (hx : D x) (hy : D y) :
    (∀ x y, 0 ≤ pad (dK γ) D U x y) ∧ (∀ W : Finset Z4, (∀ x ∈ W, D x) → gV (GS.nphi l (2 * b + U)) (pad (dK γ) D U) W x y ≤ S2 σ x y) ∧
      ∀ c : ℝ, (∀ W : Finset Z4, (∀ x ∈ W, D x) → gV (GS.nphi l (2 * b + U)) (pad (dK γ) D U) W x y ≤ c) → S2 σ x y ≤ c := by
  obtain ⟨M, hM⟩ := (good_phi hl b).bdd 1
  exact Lat.vol_two (good_phi hl b).nice (GS.nphi_law hl) (fun A f _ => phi_shift hl (2 * b) U A f) (dK_below g0) hM (fun x hx => by rw [dK_diag]; linarith [gU x hx]) h hx hy

lemma pad_in {k : Z4 → Z4 → ℝ} {x y : Z4} (hx : D x) (hy : D y) : pad k D U x y = k x y + if x = y then U else 0 := by
  unfold pad; rw [ite_eq_left ⟨hx, hy⟩]

lemma S2_nn (hl : 0 < l) {σ : ProbabilityMeasure Cfg} (h : St hl b γ D σ) (g0 : ∀ x, D x → 0 ≤ γ x) (gU : ∀ x, D x → γ x ≤ U) {x y : Z4} (hx : D x) (hy : D y) : 0 ≤ S2 σ x y := by
  obtain ⟨K0, t, -⟩ := h.vol hl g0 gU hx hy
  exact (gV_nonneg (GS.nphi_law hl) K0 ∅ x y).trans (t ∅ fun _ h => (notMem_empty _ h).elim)

/-- **Griffiths.** -/
theorem cmp_two (hl : 0 < l) {σ μ : ProbabilityMeasure Cfg} (hσ : St hl b γ D σ) (hμ : St hl b γ' D' μ) (sub : ∀ x, D x → D' x) (g0 : ∀ x, D x → 0 ≤ γ x) (gU : ∀ x, D x → γ x ≤ U) (g0' : ∀ x, D' x → 0 ≤ γ' x) (gU' : ∀ x, D' x → γ' x ≤ U)
    (le : ∀ x, D x → γ' x ≤ γ x) {x y : Z4} (hx : D x) (hy : D y) : S2 σ x y ≤ S2 μ x y := by
  obtain ⟨K0, -, s⟩ := hσ.vol hl g0 gU hx hy
  obtain ⟨K0', t, -⟩ := hμ.vol hl g0' gU' (sub x hx) (sub y hy)
  refine s _ fun W hW => le_trans ?_ (t W fun z hz => sub z (hW z hz))
  unfold gV
  split_ifs with h
  · refine griffiths2 (GS.nphi_law hl) (fun a b => K0 _ _) (fun a b => ?_) _ _
    have ha := hW a a.2
    have hb := hW b b.2
    rw [pad_in ha hb, pad_in (sub _ ha) (sub _ hb)]
    unfold dK
    by_cases e : (a : Z4) = b
    · simp only [ite_eq_left e]; linarith [le a ha]
    · simp only [ite_eq_right e]; exact le_rfl
  · exact le_rfl

lemma gV_sub {ρ : Measure ℝ} (hρ : Law ρ) (K : Z4 → Z4 → ℝ) (σ : Z4 ≃ Z4) (V : Finset Z4) (x y : Z4) : gV ρ K (V.map σ.toEmbedding) (σ x) (σ y) = gV ρ (fun x y => K (σ x) (σ y)) V x y := by
  have m : ∀ x, σ x ∈ V.map σ.toEmbedding ↔ x ∈ V := fun x => by simp
  unfold gV
  by_cases hx : x ∈ V ∧ y ∈ V
  · have hw : σ x ∈ V.map σ.toEmbedding ∧ σ y ∈ V.map σ.toEmbedding := ⟨(m x).2 hx.1, (m y).2 hx.2⟩
    rw [dite_eq_left hx, dite_eq_left hw]
    let e : V ≃ V.map σ.toEmbedding := ⟨fun z => ⟨σ z, (m z).2 z.2⟩, fun z => ⟨σ.symm z, (m _).1 (by rw [σ.apply_symm_apply]; exact z.2)⟩, fun z => by simp, fun z => by simp⟩
    exact Spin.ev_equiv hρ e (fun a b => K a b) fun φ => φ ⟨x, hx.1⟩ * φ ⟨y, hx.2⟩
  · rw [dite_eq_right hx, dite_eq_right fun k => hx ⟨(m x).1 k.1, (m y).1 k.2⟩]

lemma flp3 (x : Z4) : flp x 3 = -x 3 := by unfold flp; simp
lemma flpi (x : Z4) {i : Fin 4} (h : i ≠ 3) : flp x i = x i := by unfold flp; simp [h]

lemma flp_nbr (x y : Z4) : nbr (flp x) (flp y) ↔ nbr x y := by
  unfold nbr
  rw [Fin.sum_univ_four, Fin.sum_univ_four, flp3, flp3, flpi x (by decide : (0 : Fin 4) ≠ 3), flpi y (by decide : (0 : Fin 4) ≠ 3), flpi x (by decide : (1 : Fin 4) ≠ 3), flpi y (by decide : (1 : Fin 4) ≠ 3), flpi x (by decide : (2 : Fin 4) ≠ 3), flpi y (by decide : (2 : Fin 4) ≠ 3)]
  have : (-x 3 - -y 3).natAbs = (x 3 - y 3).natAbs := by omega
  rw [this]

lemma dK_flp (gs : ∀ x, γ (flp x) = γ x) (x y : Z4) : dK γ (flp x) (flp y) = dK γ x y := by
  have e : flp x = flp y ↔ x = y := ⟨fun h => by rw [← flp_flp x, h, flp_flp], fun h => by rw [h]⟩
  unfold dK
  rw [fl_one, fl_one, gs]; simp only [e]
  congr 1
  by_cases k : nbr x y
  · rw [ite_eq_left k, ite_eq_left ((flp_nbr x y).2 k)]
  · rw [ite_eq_right k, ite_eq_right fun h => k ((flp_nbr x y).1 h)]

lemma nbr_cross {x y : Z4} (hx : 0 < x 3) (hy : flp y 3 > 0) : ¬ nbr x y := by
  intro h
  rw [flp3] at hy
  unfold nbr at h
  rw [Fin.sum_univ_four] at h
  omega

/-- **The inequality of Messager and Miracle-Solé** for the plane `x₃ = 0`. -/
theorem fold_pot (hl : 0 < l) {μ : ProbabilityMeasure Cfg} (hμ : St hl b γ (fun _ => True) μ) (g0 : ∀ x, 0 ≤ γ x) (gU : ∀ x, γ x ≤ U) (gs : ∀ x, γ (flp x) = γ x) {x y : Z4} (hx : HS x) (hy : HS y) : S2 μ x (flp y) ≤ S2 μ x y := by
  obtain ⟨M, hM⟩ := (good_phi hl b).bdd 1
  have U0 : 0 ≤ U := (g0 0).trans (gU 0)
  have cr : ∀ x y : Z4, HS x → HS y → dK γ x (flp y) = 0 := fun x y hx hy => by
    have n : ¬ nbr x (flp y) := nbr_cross hx (by rw [flp_flp]; exact hy)
    have n' : x ≠ flp y := fun h => by
      have : 0 < flp y 3 := h ▸ hx
      rw [flp3] at this; have : 0 < y 3 := hy; omega
    unfold dK; rw [fl_one, ite_eq_right n, ite_eq_right n', add_zero]
  have := Lat.half_fold (good_phi hl b).nice (dK_below fun x _ => g0 x) hM U0 (fun x _ => by rw [dK_diag]; linarith [gU x]) hμ (θ := flp) (N' := HS) flp_flp (fun _ => Iff.rfl)
    (fun x hx h => by unfold HS at hx h; rw [flp3] at h; omega) (fun x h h' => by
      unfold HS at h h'; rw [flp3] at h'
      ext i; by_cases k : i = 3
      · subst k; rw [flp3]; omega
      · rw [flpi x k])
    (dK_flp gs) (fun x y hx hy => ⟨cr x y hx hy, by rw [← dK_flp gs, flp_flp]; exact cr x y hx hy⟩) (z := y) (x := x) trivial trivial hy (Or.inl hx)
  unfold S2
  simpa only [mul_comm] using this

/-- The shift by `k` in direction `3`. -/
def sft (k : ℤ) : Z4 ≃ Z4 := Equiv.addRight (Pi.single 3 k)
lemma sft3 (k : ℤ) (x : Z4) : sft k x 3 = x 3 + k := by simp [sft]
lemma sfti (k : ℤ) (x : Z4) {i : Fin 4} (h : i ≠ 3) : sft k x i = x i := by simp [sft, h]
lemma sft_nbr (k : ℤ) (x y : Z4) : nbr (sft k x) (sft k y) ↔ nbr x y := by
  unfold nbr sft; simp

/-- **The reflection inequality with a site term.** -/
theorem refl_pot (hl : 0 < l) {σ μ : ProbabilityMeasure Cfg} {k : ℤ} (k0 : 0 ≤ k) (hσ : St hl b γ' HS σ) (hμ : St hl b γ (fun _ => True) μ) (g0 : ∀ x, 0 ≤ γ x) (gU : ∀ x, γ x ≤ U) (gs : ∀ x, γ (flp x) = γ x)
    (g0' : ∀ x, HS x → 0 ≤ γ' x) (gU' : ∀ x, HS x → γ' x ≤ U) (le : ∀ x, HS x → γ' (sft k x) ≤ γ x) {x y : Z4} (hx : HS x) (hy : HS y) :
    S2 μ x y - S2 μ x (flp y) ≤ S2 σ (sft k x) (sft k y) := by
  classical
  have sH : ∀ x, HS x → HS (sft k x) := fun x hx => by unfold HS at *; rw [sft3]; omega
  obtain ⟨K0, -, s⟩ := hμ.vol hl (fun x _ => g0 x) (fun x _ => gU x) (x := x) (y := y) trivial trivial
  obtain ⟨-, t, -⟩ := hμ.vol hl (fun x _ => g0 x) (fun x _ => gU x) (x := x) (y := flp y) trivial trivial
  obtain ⟨K0', t', -⟩ := hσ.vol hl g0' gU' (sH x hx) (sH y hy)
  rw [sub_le_iff_le_add]
  refine s _ fun W _ => ?_
  have L := GS.nphi_law (mu := 2 * b + U) hl
  set ρ' := GS.nphi l (2 * b + U) with hρ
  set K := pad (dK γ) (fun _ => True) U with hK
  have Ke : ∀ x y, K x y = dK γ x y + if x = y then U else 0 := fun x y => pad_in trivial trivial
  have fi : ∀ x y : Z4, flp x = flp y ↔ x = y := fun x y => ⟨fun h => by rw [← flp_flp x, h, flp_flp], fun h => by rw [h]⟩
  -- a symmetric set
  set W' : Finset Z4 := zb (W.sup DSTriviality.Current.nrm ⊔ (DSTriviality.Current.nrm x ⊔ DSTriviality.Current.nrm y)) with hW'
  have WW : W ⊆ W' := fun z hz => mem_zb.2 ((Finset.le_sup hz).trans le_sup_left)
  have xW : x ∈ W' := mem_zb.2 (le_sup_left.trans le_sup_right)
  have yW : y ∈ W' := mem_zb.2 (le_sup_right.trans le_sup_right)
  have fW : ∀ z, z ∈ W' → flp z ∈ W' := fun z hz => flp_zb hz
  refine (gV_mono L K0 WW x y).trans ?_
  let θ : W' → W' := fun z => ⟨flp z, fW z z.2⟩
  let Up : Finset W' := univ.filter fun z => HS (z : Z4)
  let P : Finset W' := univ.filter fun z => (z : Z4) 3 = 0
  let J : W' → W' → ℝ≥0 := fun a b => ⟨K a b, K0 a b⟩
  have mi : Gap.Mi θ Up P J := by
    refine ⟨fun z => Subtype.ext (flp_flp _), fun z hz => Subtype.ext ?_, fun z => ?_, fun z hz => ?_, fun z hz => ?_, fun a b => ?_, fun a b => ?_, fun a ha b hb => ?_⟩
    · have hz := (mem_filter.1 hz).2
      show flp (z : Z4) = z
      ext i; by_cases k : i = 3
      · subst k; rw [flp3, hz]; rfl
      · rw [flpi _ k]
    · simp only [Up, P, mem_filter, mem_univ, true_and]
      show HS (z : Z4) ∨ _ ∨ HS (flp (z : Z4))
      unfold HS; rw [flp3]; omega
    · simp only [Up, mem_filter, mem_univ, true_and] at hz ⊢
      show ¬ HS (flp (z : Z4))
      unfold HS at *; rw [flp3]; omega
    · simp only [Up, P, mem_filter, mem_univ, true_and] at hz ⊢
      unfold HS at hz; omega
    · refine NNReal.eq ?_
      show K a b = K b a
      rw [Ke, Ke, (dK_below (D := fun _ => True) fun x _ => g0 x).symm a b trivial trivial]; simp only [eq_comm]
    · refine NNReal.eq ?_
      show K (flp (a : Z4)) (flp (b : Z4)) = K a b
      rw [Ke, Ke, dK_flp gs]; simp only [fi]
    · refine NNReal.eq ?_
      show K a b = 0
      have ha : 0 < (a : Z4) 3 := (mem_filter.1 ha).2
      have hb : 0 < flp (b : Z4) 3 := (mem_filter.1 hb).2
      have n : ¬ nbr (a : Z4) b := nbr_cross ha hb
      have n' : (a : Z4) ≠ b := fun h => by rw [flp3, ← h] at hb; omega
      rw [Ke]; unfold dK; rw [fl_one, ite_eq_right n, ite_eq_right n', ite_eq_right n']; simp
  have xU : (⟨x, xW⟩ : W') ∈ Up := mem_filter.2 ⟨mem_univ _, hx⟩
  have yU : (⟨y, yW⟩ : W') ∈ Up := mem_filter.2 ⟨mem_univ _, hy⟩
  have R := Gap.refG_phi hl (2 * b + U) W' θ Up P J mi ⟨_, xU⟩ ⟨_, yU⟩
  have e1 : gV ρ' K W' x y = G ρ' (fun a b : W' => (J a b : ℝ)) ⟨x, xW⟩ ⟨y, yW⟩ := by unfold gV; rw [dite_eq_left ⟨xW, yW⟩]; rfl
  have e2 : gV ρ' K W' x (flp y) = G ρ' (fun a b : W' => (J a b : ℝ)) ⟨x, xW⟩ (θ ⟨y, yW⟩) := by unfold gV; rw [dite_eq_left ⟨xW, fW y yW⟩]; rfl
  rw [e1]
  refine R.trans (add_le_add ?_ (by rw [← e2]; exact t W' fun _ _ => trivial))
  -- the upper half
  set H : Finset Z4 := W'.filter HS with hH
  have HD : ∀ z ∈ H.map (sft k).toEmbedding, HS z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
    exact sH w (mem_filter.1 hw).2
  refine le_trans ?_ (t' _ HD)
  rw [gV_sub L]
  have xH : x ∈ H := mem_filter.2 ⟨xW, hx⟩
  have yH : y ∈ H := mem_filter.2 ⟨yW, hy⟩
  let e : Up ≃ H := ⟨fun z => ⟨z.1.1, mem_filter.2 ⟨z.1.2, (mem_filter.1 z.2).2⟩⟩, fun z => ⟨⟨z.1, (mem_filter.1 z.2).1⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 z.2).2⟩⟩, fun z => rfl, fun z => rfl⟩
  have E := Spin.ev_equiv L e (fun a b : H => K a b) fun φ => φ ⟨_, xU⟩ * φ ⟨_, yU⟩
  have E : G ρ' (fun a b : H => K a b) ⟨x, xH⟩ ⟨y, yH⟩ = G ρ' (fun a b : Up => (J a b : ℝ)) ⟨_, xU⟩ ⟨_, yU⟩ := E
  rw [← E]
  unfold gV
  rw [dite_eq_left ⟨xH, yH⟩]
  refine griffiths2 L (fun a b => K0 _ _) (fun a b => ?_) _ _
  have ha : HS (a : Z4) := (mem_filter.1 a.2).2
  have hb : HS (b : Z4) := (mem_filter.1 b.2).2
  show K a b ≤ pad (dK γ') HS U (sft k a) (sft k b)
  rw [Ke, pad_in (sH _ ha) (sH _ hb)]
  have en : fl 1 (sft k a) (sft k b) = fl 1 (a : Z4) b := by
    rw [fl_one, fl_one]
    by_cases q : nbr (a : Z4) b
    · rw [ite_eq_left q, ite_eq_left ((sft_nbr k _ _).2 q)]
    · rw [ite_eq_right q, ite_eq_right fun h => q ((sft_nbr k _ _).1 h)]
  unfold dK
  rw [en]
  simp only [(sft k).injective.eq_iff]
  by_cases e : (a : Z4) = b
  · simp only [ite_eq_left e]; linarith [le a ha]
  · simp only [ite_eq_right e]; exact le_rfl

end RealTime.AdsM
