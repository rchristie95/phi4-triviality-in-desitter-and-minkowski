import FixedCoupling.RgBxS1
import DSTriviality.BridgeWallCond
import DSTriviality.SphFlat
import DSTriviality.UnifFacts
import DSTriviality.WalkPerturb
/-!
# Package B-b, part 2: decay away from the sources, for site masses that depend on the site

`bxS_Ch`: near `x` the system looks like a part of `ℤ⁴`, with site mass at least `mu` and couplings at most one, on a translate of a set `S` with small flux.
`bxS_step`: one step of Simon and Lieb.  `bxS_iter`: `m` steps.  The index set is arbitrary, so the torus and the cubes are both covered.
-/
open MeasureTheory Finset
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat DSTriviality.Current DSTriviality.GS
open DSTriviality.Spin (gV Law)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
/-- `A` is the image of a part of `S`, with `x` at the origin; `g` gives the coordinates. -/
structure bxS_Ch (mu : ℝ) (S W : Finset Z4) (b : ι → ℝ) (K : Matrix ι ι ℝ) (x : ι) (A : Finset ι) (g : ι → Z4) : Prop where
  xA : x ∈ A
  gx : g x = 0
  gS : ∀ z ∈ A, g z ∈ S
  inj : Set.InjOn g A
  Kle : ∀ z ∈ A, ∀ z' ∈ A, K z z' ≤ fl 1 (g z) (g z')
  bge : ∀ z ∈ A, mu ≤ b z
  out : ∀ z ∈ A, ∑ z' with z' ∉ A, K z z' ≤ ∑ w ∈ W \ S, if Spin.nn (g z) w then (1 : ℝ) else 0

variable {l mu : ℝ} {S W : Finset Z4} {b : ι → ℝ} {K : Matrix ι ι ℝ} {x : ι} {A : Finset ι} {g : ι → Z4}

/-- The row sums (as `crX_row` in `RgCrX7`, which is not imported because of its other imports). -/
lemma bxS_row {ρ : Measure ℝ} {J : ℝ≥0} (hρ : Spin.Law ρ) (su : ∑' x, SS ρ J x ≠ ∞) (V : Finset Z4) (x : Z4) : ∑ y ∈ V, gV ρ (fl J) V x y ≤ Xi ρ J := by
  classical
  have fin : ∀ x, SS ρ J x ≠ ∞ := fun x => ne_top_of_le_ne_top su (_root_.le_tsum _ x)
  refine (sum_le_sum fun y _ => gV_le_lim hρ fin V x y).trans ?_
  rw [← sum_image (f := fun z => (SS ρ J z).toReal) (g := fun y => x - y) fun a _ b _ h => sub_right_injective h]
  exact Xi_sum su _

/-- The two-point function inside the chart. -/
lemma bxS_in (hl : 0 < l) (K0 : EntryNonneg K) (C : bxS_Ch mu S W b K x A g) {J : Matrix ι ι ℝ} (hJ : ∀ y z, J y z = if (y ∈ A ↔ z ∈ A) then K y z else 0) {z : ι} (hz : z ∈ A) :
    S2 (fun _ => l) b J x z ≤ gV (nphi (l / 4) mu) (fl 1) S 0 (g z) := by
  have hl4 : 0 < l / 4 := by positivity
  let e : A ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have r : ∀ i, i ∉ Set.range e → i ∉ A := fun i hi h => hi ⟨⟨i, h⟩, rfl⟩
  have h1 := bxS_S2_embed e (lam := fun _ : ι => l) (b := b) (fun _ => hl) (K := J) (fun y i hi => by
    have h2 := r i hi
    have h3 : e y ∈ A := y.2
    rw [hJ, hJ]
    simp [h2, h3]) ⟨x, C.xA⟩ ⟨z, hz⟩
  change S2 (fun _ => l) b J x z = _ at h1
  rw [h1]
  have eJ : (Matrix.of fun y y' : A => J (e y) (e y')) = Matrix.of fun y y' : A => K y y' := by
    ext y y'; simp only [Matrix.of_apply]; rw [hJ]
    exact ite_eq_left (iff_of_true y.2 y'.2)
  rw [eJ]
  refine (bxS_S2_anti (ι := A) (b := fun _ => mu) (fun _ => hl) (fun y y' => K0 _ _) (fun y => C.bge y y.2) _ _).trans ?_
  let g' : A ↪ S := ⟨fun y => ⟨g y, C.gS y y.2⟩, fun y y' h => Subtype.ext (C.inj y.2 y'.2 (congrArg Subtype.val h))⟩
  refine (S2_mono (K := Matrix.of fun y y' : A => fl 1 (g y) (g y')) (fun _ => hl) (fun y y' => K0 _ _) (fun y y' => C.Kle y y.2 y' y'.2) _ _).trans ?_
  have G1 := Spin.G_embed (nphi_law (mu := mu) hl4) g' (K := fun y y' : S => fl 1 y y') (fun _ _ => fl_nonneg _ _) ⟨x, C.xA⟩ ⟨z, hz⟩
  have G2 : Spin.G (nphi (l / 4) mu) (fun y y' : A => fl 1 (g y) (g y')) ⟨x, C.xA⟩ ⟨z, hz⟩ = S2 (fun _ => l) (fun _ => mu) (Matrix.of fun y y' : A => fl 1 (g y) (g y')) ⟨x, C.xA⟩ ⟨z, hz⟩ := by
    have q := ev_avg (mu := mu) hl4 (Matrix.of fun y y' : A => fl 1 (g y) (g y')) fun φ => φ ⟨x, C.xA⟩ * φ ⟨z, hz⟩
    rw [show 4 * (l / 4) = l by ring] at q
    exact q
  rw [← G2]
  refine G1.trans (le_of_eq ?_)
  have S0 : (0 : Z4) ∈ S := by rw [← C.gx]; exact C.gS x C.xA
  unfold gV
  rw [dite_eq_left ⟨S0, C.gS z hz⟩]
  congr 1
  exact Subtype.ext C.gx

/-- **One step.** `X` bounds the susceptibility. -/
theorem bxS_step (hl : 0 < l) (K0 : EntryNonneg K) (sK : K.IsSymm) (C : bxS_Ch mu S W b K x A g) (su : ∑' x, SS (nphi (l / 4) mu) 1 x ≠ ∞)
    (fx : Ys (nphi (l / 4) mu) 1 S W ≤ 1 / 2) {h : ι → ℝ} {H M : ℝ} (H0 : 0 ≤ H) (M0 : 0 ≤ M) (hH : ∀ z ∈ A, h z ≤ H)
    (hM : ∀ z ∈ A, ∀ z', z' ∉ A → K z z' ≠ 0 → mf (fun _ => l) b K h z' ≤ M) (h0 : ∀ z, 0 ≤ h z) :
    mf (fun _ => l) b K h x ≤ H * Xi (nphi (l / 4) mu) 1 + M / 2 := by
  classical
  have hl4 : 0 < l / 4 := by positivity
  have L := nphi_law (mu := mu) hl4
  set J : Matrix ι ι ℝ := Matrix.of fun y z => if (y ∈ A ↔ z ∈ A) then K y z else 0 with hJ
  set v : Matrix ι ι ℝ := Matrix.of fun y z => if (y ∈ A ↔ z ∈ A) then 0 else K y z with hv
  have eK : K = J + v := by
    ext y z; rw [Matrix.add_apply, hJ, hv, Matrix.of_apply, Matrix.of_apply]; split_ifs <;> simp
  have J0 : EntryNonneg J := fun y z => by rw [hJ, Matrix.of_apply]; split_ifs; exacts [K0 _ _, le_rfl]
  have v0 : EntryNonneg v := fun y z => by rw [hv, Matrix.of_apply]; split_ifs; exacts [le_rfl, K0 _ _]
  have sJ : J.IsSymm := Matrix.IsSymm.ext fun y z => by
    simp only [hJ, Matrix.of_apply]; rw [sK.apply]; exact if_congr ⟨Iff.symm, Iff.symm⟩ rfl rfl
  have sv : v.IsSymm := Matrix.IsSymm.ext fun y z => by
    simp only [hv, Matrix.of_apply]; rw [sK.apply]; exact if_congr ⟨Iff.symm, Iff.symm⟩ rfl rfl
  have out0 : ∀ z, z ∉ A → S2 (fun _ => l) b J x z = 0 := fun z hz => S2_dec (fun y => y ∈ A) (fun y y' hy hy' => by
    simp [hJ, Matrix.of_apply, hy, hy']) C.xA hz
  have inn : ∀ z ∈ A, S2 (fun _ => l) b J x z ≤ gV (nphi (l / 4) mu) (fl 1) S 0 (g z) := fun z hz => bxS_in hl K0 C (fun y z => by rw [hJ, Matrix.of_apply]) hz
  have g0 : ∀ w, 0 ≤ gV (nphi (l / 4) mu) (fl 1) S 0 w := fun w => Spin.gV_nonneg L fl_nonneg _ _ _
  have fn : ∀ z, 0 ≤ mf (fun _ => l) b K h z := fun z => mf_nn (fun _ => hl) K0 h0 z
  have s1 : mf (fun _ => l) b K h x ≤ ∑ y, S2 (fun _ => l) b J x y * h y + ∑ z, ∑ z', S2 (fun _ => l) b J x z * v z z' * mf (fun _ => l) b K h z' := by
    have w := fun y => walk_SL (lam := fun _ : ι => l) (fun _ => hl) J0 sJ v0 sv b x y
    rw [← eK] at w
    unfold mf
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (w y) (h0 y)).trans (le_of_eq ?_)
    simp only [add_mul, sum_add_distrib, sum_mul, mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun z' _ => sum_congr rfl fun y _ => by ring
  refine s1.trans (add_le_add ?_ ?_)
  · rw [← sum_subset (subset_univ A) fun z _ hz => by rw [out0 z hz, zero_mul]]
    calc _ ≤ ∑ z ∈ A, gV (nphi (l / 4) mu) (fl 1) S 0 (g z) * H := sum_le_sum fun z hz => mul_le_mul (inn z hz) (hH z hz) (h0 z) (g0 _)
      _ = (∑ w ∈ A.image g, gV (nphi (l / 4) mu) (fl 1) S 0 w) * H := by rw [← sum_mul, sum_image C.inj]
      _ ≤ (∑ w ∈ S, gV (nphi (l / 4) mu) (fl 1) S 0 w) * H := mul_le_mul_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg (fun w hw => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hw; exact C.gS z hz) fun w _ _ => g0 w) H0
      _ ≤ Xi (nphi (l / 4) mu) 1 * H := mul_le_mul_of_nonneg_right (bxS_row L su S 0) H0
      _ = _ := mul_comm _ _
  · rw [← sum_subset (subset_univ A) fun z _ hz => sum_eq_zero fun z' _ => by rw [out0 z hz, zero_mul, zero_mul]]
    calc _ ≤ ∑ z ∈ A, gV (nphi (l / 4) mu) (fl 1) S 0 (g z) * ((∑ w ∈ W \ S, if Spin.nn (g z) w then (1 : ℝ) else 0) * M) := sum_le_sum fun z hz => by
          have : ∑ z', S2 (fun _ => l) b J x z * v z z' * mf (fun _ => l) b K h z' = S2 (fun _ => l) b J x z * ∑ z' with z' ∉ A, K z z' * mf (fun _ => l) b K h z' := by
            rw [mul_sum, sum_filter]
            refine sum_congr rfl fun z' _ => ?_
            by_cases k : z' ∈ A <;> simp [hv, Matrix.of_apply, hz, k]
            ring
          rw [this]
          refine mul_le_mul (inn z hz) ?_ (sum_nonneg fun z' _ => mul_nonneg (K0 _ _) (fn _)) (g0 _)
          refine le_trans (sum_le_sum fun z' hz' => ?_) (le_trans (le_of_eq (sum_mul _ _ _).symm) (mul_le_mul_of_nonneg_right (C.out z hz) M0))
          by_cases k : K z z' = 0
          · rw [k, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hM z hz z' (mem_filter.1 hz').2 k) (K0 _ _)
      _ = ∑ q ∈ A.image g, gV (nphi (l / 4) mu) (fl 1) S 0 q * ((∑ w ∈ W \ S, if Spin.nn q w then (1 : ℝ) else 0) * M) := (sum_image (f := fun q => gV (nphi (l / 4) mu) (fl 1) S 0 q * ((∑ w ∈ W \ S, if Spin.nn q w then (1 : ℝ) else 0) * M)) C.inj).symm
      _ ≤ ∑ q ∈ S, gV (nphi (l / 4) mu) (fl 1) S 0 q * ((∑ w ∈ W \ S, if Spin.nn q w then (1 : ℝ) else 0) * M) :=
          sum_le_sum_of_subset_of_nonneg (fun w hw => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hw; exact C.gS z hz) fun w _ _ =>
            mul_nonneg (g0 w) (mul_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) M0)
      _ = Ys (nphi (l / 4) mu) 1 S W * M := by
          unfold Ys
          rw [NNReal.coe_one, one_mul, sum_mul]
          refine sum_congr rfl fun q _ => ?_
          rw [← mul_assoc, mul_sum]
          congr 1
          exact sum_congr rfl fun w _ => by split_ifs <;> simp
      _ ≤ _ := by have := mul_le_mul_of_nonneg_right fx M0; linarith

/-- **`m` steps.** `lev` is a level that falls by at most `d` in one step; there is a chart at every site of level at least `R + d`, and the sources are at most `H`
at the levels `≥ R`. -/
theorem bxS_iter (hl : 0 < l) (K0 : EntryNonneg K) (sK : K.IsSymm) (su : ∑' x, SS (nphi (l / 4) mu) 1 x ≠ ∞)
    (fx : Ys (nphi (l / 4) mu) 1 S W ≤ 1 / 2) {lev : ι → ℕ} {R d : ℕ}
    (ch : ∀ x, R + d ≤ lev x → ∃ A g, bxS_Ch mu S W b K x A g ∧ (∀ z ∈ A, lev x ≤ lev z + d) ∧ ∀ z ∈ A, ∀ z', K z z' ≠ 0 → lev x ≤ lev z' + d)
    {h : ι → ℝ} (h0 : ∀ z, 0 ≤ h z) {H M : ℝ} (H0 : 0 ≤ H) (M0 : 0 ≤ M) (hH : ∀ z, R ≤ lev z → h z ≤ H) (hM : ∀ z, mf (fun _ => l) b K h z ≤ M) (m : ℕ) :
    ∀ x, R + m * d ≤ lev x → mf (fun _ => l) b K h x ≤ 2 * (H * Xi (nphi (l / 4) mu) 1) + M / 2 ^ m := by
  have X0 : 0 ≤ H * Xi (nphi (l / 4) mu) 1 := mul_nonneg H0 ENNReal.toReal_nonneg
  induction m with
  | zero => intro x _; have := hM x; rw [pow_zero, div_one]; linarith
  | succ m ih =>
    intro x hx
    have e : (m + 1) * d = m * d + d := by ring
    rw [e] at hx
    obtain ⟨A, g, C, a1, a2⟩ := ch x (by have := Nat.zero_le (m * d); omega)
    have P : (0 : ℝ) ≤ M / 2 ^ m := by positivity
    have := bxS_step hl K0 sK C su fx H0 (M := 2 * (H * Xi (nphi (l / 4) mu) 1) + M / 2 ^ m) (by linarith) (fun z hz => hH z (by have := a1 z hz; omega))
      (fun z hz z' _ k => ih z' (by have := a2 z hz z' k; omega)) h0
    refine this.trans (le_of_eq ?_)
    rw [pow_succ]; field_simp; ring
end Rg
