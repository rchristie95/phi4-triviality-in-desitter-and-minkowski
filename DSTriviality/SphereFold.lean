import DSTriviality.Folding
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Fintype.Lattice

/-!
# The response on `ℤ^d` falls along each axis

Nearest-neighbour models on `ℤ^d` with couplings `j (1 + s g(x) g(y))` and site term `½ f(x) φ_x²`, in finite sets with free
boundary and in the limit of infinite volume.  This contains the site model and the bond model of `sphere_paper.tex`.

* `gV_mono`: the two-point function increases with the volume.
* `resp_fold`: `R(θx) ≤ R(x)` for reflections at planes midway between two layers.
* `resp_axis`: `R` does not increase if `|x_i|` increases strictly.
* `resp_sphere`: the case `g = Ω`, `f = t j a² Ω²`, `w = Ω³`.
-/

open MeasureTheory Filter Topology Real
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Spin

open PhiFour

/-! ## Free boundary conditions -/

section embed
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : Measure ℝ}

lemma integral_embed [IsFiniteMeasure ρ] (e : ι ↪ κ) : ∃ c : ℝ, (ρ ≠ 0 → c ≠ 0) ∧
    ∀ f : (ι → ℝ) → ℝ, ∫ φ : κ → ℝ, f (fun x => φ (e x)) ∂free κ ρ = c * ∫ φ, f φ ∂free ι ρ := by
  classical
  let σ : ι ⊕ {k // k ∉ Set.range e} ≃ κ :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))
  have hσ : ∀ x, σ (Sum.inl x) = e x := fun x => rfl
  refine ⟨(free {k // k ∉ Set.range e} ρ).real Set.univ, fun h => ?_, fun f => ?_⟩
  · rw [Measure.real, Measure.pi_univ, ENNReal.toReal_prod]
    refine Finset.prod_ne_zero_iff.2 fun _ _ => ?_
    exact ENNReal.toReal_ne_zero.2 ⟨fun k => h (Measure.measure_univ_eq_zero.1 k), measure_ne_top _ _⟩
  · have m1 := measurePreserving_piCongrLeft (fun _ : κ => ρ) σ
    have m2 := (measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ {k // k ∉ Set.range e} => ρ)).symm
    rw [← m1.integral_comp', ← m2.integral_comp']
    have h : ∀ (p : (ι → ℝ) × ({k // k ∉ Set.range e} → ℝ)) (x : ι),
        (MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) σ)
          ((MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ {k // k ∉ Set.range e} => ℝ).symm p) (e x) = p.1 x := fun p x => by
      rw [← hσ x]
      exact Equiv.piCongrLeft_apply_apply (fun _ : κ => ℝ) σ _ (Sum.inl x)
    simp only [h]
    have := integral_prod_mul (μ := free ι ρ) (ν := free {k // k ∉ Set.range e} ρ) f fun _ => (1 : ℝ)
    simp only [mul_one, integral_const, smul_eq_mul] at this
    rw [mul_comm]
    exact this

/-- Zero field outside the image of `e`. -/
def ext0 (e : ι ↪ κ) (K : Matrix κ κ ℝ) : Matrix κ κ ℝ := fun a b =>
  if a ∈ Finset.univ.map e ∧ b ∈ Finset.univ.map e then K a b else 0

lemma pair_ext0 (e : ι ↪ κ) (K : Matrix κ κ ℝ) (φ : κ → ℝ) :
    pair (ext0 e K) φ = pair (fun x y => K (e x) (e y)) fun x => φ (e x) := by
  unfold pair
  congr 1
  rw [← Finset.sum_map Finset.univ e fun a => ∑ y, K a (e y) * φ a * φ (e y)]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_map Finset.univ e fun b => K a b * φ a * φ b]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · exact Finset.sum_congr rfl fun b hb => by simp only [ext0, ha, hb, and_self, ite_true]
    · intro b _ hb
      simp only [ext0, hb, and_false, ite_false, zero_mul]
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp only [ext0, ha, false_and, ite_false, zero_mul]

lemma G_ext0 (hρ : Law ρ) (e : ι ↪ κ) (K : Matrix κ κ ℝ) (x y : ι) :
    G ρ (ext0 e K) (e x) (e y) = G ρ (fun x y => K (e x) (e y)) x y := by
  have := hρ.fin
  obtain ⟨c, c0, hc⟩ := integral_embed (ρ := ρ) e
  simp only [G, ev, pair_ext0]
  rw [hc fun φ => φ x * φ y * exp (pair (fun x y => K (e x) (e y)) φ),
    hc fun φ => exp (pair (fun x y => K (e x) (e y)) φ), mul_div_mul_left _ _ (c0 hρ.ne)]

/-- The two-point function increases with the volume. -/
theorem G_embed (hρ : Law ρ) (e : ι ↪ κ) {K : Matrix κ κ ℝ} (h0 : ∀ x y, 0 ≤ K x y) (x y : ι) :
    G ρ (fun x y => K (e x) (e y)) x y ≤ G ρ K (e x) (e y) := by
  rw [← G_ext0 hρ e K]
  refine griffiths2 hρ (fun a b => ?_) (fun a b => ?_) _ _ <;> unfold ext0 <;> split_ifs
  · exact h0 _ _
  · exact le_rfl
  · exact le_rfl
  · exact h0 _ _

end embed

/-! ## The lattice -/

variable {d : ℕ}

/-- Nearest neighbours in `ℤ^d`. -/
def nn (x y : Fin d → ℤ) : Prop := ∃ j, (x j - y j = 1 ∨ y j - x j = 1) ∧ ∀ l, l ≠ j → x l = y l

lemma nn_symm {x y : Fin d → ℤ} : nn x y ↔ nn y x :=
  ⟨fun ⟨j, h, k⟩ => ⟨j, h.symm, fun l hl => (k l hl).symm⟩, fun ⟨j, h, k⟩ => ⟨j, h.symm, fun l hl => (k l hl).symm⟩⟩

lemma nn_ne {x : Fin d → ℤ} : ¬ nn x x := fun ⟨j, h, _⟩ => by rcases h with h | h <;> simp at h

open Classical in
/-- Bond couplings `j (1 + s g(x) g(y))`, and the site term `f` on the diagonal. -/
noncomputable def cpl (j s : ℝ) (g f : (Fin d → ℤ) → ℝ) (x y : Fin d → ℤ) : ℝ :=
  (if nn x y then j * (1 + s * (g x * g y)) else 0) + if x = y then f x else 0

/-- Reflection `x_i ↦ k - x_i`. -/
def refl (i : Fin d) (k : ℤ) (x : Fin d → ℤ) : Fin d → ℤ := Function.update x i (k - x i)

/-- The side of the plane `x_i = k/2` that contains the origin. -/
def near (i : Fin d) (k : ℤ) (x : Fin d → ℤ) : Prop := (0 < k ∧ 2 * x i < k) ∨ (k < 0 ∧ k < 2 * x i)

instance (i : Fin d) (k : ℤ) (x : Fin d → ℤ) : Decidable (near i k x) := by unfold near; infer_instance

@[simp] lemma refl_same (i : Fin d) (k : ℤ) (x : Fin d → ℤ) : refl i k x i = k - x i := by simp [refl]
lemma refl_other {i l : Fin d} (h : l ≠ i) (k : ℤ) (x : Fin d → ℤ) : refl i k x l = x l := by simp [refl, h]

lemma refl_refl (i : Fin d) (k : ℤ) (x : Fin d → ℤ) : refl i k (refl i k x) = x := by
  ext l
  by_cases h : l = i
  · subst h; simp
  · rw [refl_other h, refl_other h]

lemma near_refl {i : Fin d} {k : ℤ} (hk : Odd k) (x : Fin d → ℤ) : near i k (refl i k x) ↔ ¬ near i k x := by
  obtain ⟨m, rfl⟩ := hk
  unfold near
  rw [refl_same]
  omega

lemma nn_refl (i : Fin d) (k : ℤ) (x y : Fin d → ℤ) (h : nn x y) : nn (refl i k x) (refl i k y) := by
  obtain ⟨j, h, r⟩ := h
  refine ⟨j, ?_, fun l hl => ?_⟩
  · by_cases e : j = i
    · subst e; rw [refl_same, refl_same]; omega
    · rw [refl_other e, refl_other e]; exact h
  · by_cases e : l = i
    · subst e; rw [refl_same, refl_same, r l hl]
    · rw [refl_other e, refl_other e]; exact r l hl

/-- Only a site and its own image are neighbours across the plane. -/
lemma nn_cross {i : Fin d} {k : ℤ} {x y : Fin d → ℤ} (hx : near i k x) (hy : near i k y) (h : nn x (refl i k y)) :
    x = y := by
  obtain ⟨j, h, r⟩ := h
  have e : j = i := by
    by_contra e
    have := r i (Ne.symm e)
    rw [refl_same] at this
    unfold near at hx hy
    omega
  subst e
  rw [refl_same] at h
  ext l
  by_cases e : l = j
  · subst e; unfold near at hx hy; omega
  · rw [r l e, refl_other e]

/-- Hypotheses on the couplings: non-negative, and not larger at the mirror image of a site near the origin. -/
structure Falls (i : Fin d) (k : ℤ) (g : (Fin d → ℤ) → ℝ) : Prop where
  pos : ∀ x, 0 ≤ g x
  le : ∀ x, near i k x → g (refl i k x) ≤ g x

section
variable {j s : ℝ} {g f w : (Fin d → ℤ) → ℝ}

lemma cpl_symm (x y : Fin d → ℤ) : cpl j s g f x y = cpl j s g f y x := by
  unfold cpl
  rw [nn_symm (x := x), mul_comm (g x)]
  congr 1
  by_cases h : x = y
  · simp [h]
  · simp [h, Ne.symm h]

variable (hj : 0 ≤ j) (hs : 0 ≤ s) (g0 : ∀ x, 0 ≤ g x) (f0 : ∀ x, 0 ≤ f x)
include hj hs g0 f0

lemma cpl_nonneg (x y : Fin d → ℤ) : 0 ≤ cpl j s g f x y := by
  unfold cpl
  have := g0 x; have := g0 y; have := f0 x
  refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity

omit g0 f0 in
lemma cpl_folds {i : Fin d} {k : ℤ} (hg : Falls i k g) (hf : Falls i k f) {V : Finset (Fin d → ℤ)}
    (hV : ∀ x, x ∈ V → refl i k x ∈ V) :
    Folds (fun x : V => ⟨refl i k x, hV x x.2⟩) (Finset.univ.filter fun x : V => near i k x.1)
      (fun x y : V => cpl j s g f x y) := by
  have nr : ∀ {x y}, near i k x → near i k y → x ≠ refl i k y := fun {x y} hx hy h => by
    subst h
    unfold near at hx hy
    rw [refl_same] at hx
    omega
  have cr : ∀ {x y : Fin d → ℤ}, near i k x → near i k y → x ≠ y → cpl j s g f x (refl i k y) = 0 :=
    fun {x y} hx hy h => by
      unfold cpl
      rw [ite_eq_right fun n => h (nn_cross hx hy n), ite_eq_right (nr hx hy), add_zero]
  have mo : ∀ {x y : Fin d → ℤ}, near i k x → near i k y → cpl j s g f (refl i k x) (refl i k y) ≤ cpl j s g f x y :=
    fun {x y} hx hy => by
      have n : nn (refl i k x) (refl i k y) ↔ nn x y :=
        ⟨fun h => by simpa only [refl_refl] using nn_refl i k _ _ h, nn_refl i k x y⟩
      have q : refl i k x = refl i k y ↔ x = y :=
        ⟨fun h => by rw [← refl_refl i k x, h, refl_refl], fun h => by rw [h]⟩
      unfold cpl
      refine add_le_add ?_ ?_
      · by_cases a : nn x y
        · rw [ite_eq_left (n.2 a), ite_eq_left a]
          have := mul_le_mul (hg.le x hx) (hg.le y hy) (hg.pos _) (hg.pos _)
          gcongr
        · rw [ite_eq_right fun b => a (n.1 b), ite_eq_right a]
      · by_cases a : x = y
        · rw [ite_eq_left (q.2 a), ite_eq_left a]; exact hf.le x hx
        · rw [ite_eq_right fun b => a (q.1 b), ite_eq_right a]
  refine ⟨fun x hx y hy h => ?_, fun x hx y hy => ?_⟩ <;>
    replace hx := (Finset.mem_filter.1 hx).2 <;> replace hy := (Finset.mem_filter.1 hy).2
  · have h' : x.1 ≠ y.1 := fun e => h (Subtype.ext e)
    rw [cr hx hy h', cpl_symm (refl i k x.1), cr hy hx h'.symm, add_zero, abs_zero]
    exact add_nonneg (cpl_nonneg hj hs hg.pos hf.pos _ _) (cpl_nonneg hj hs hg.pos hf.pos _ _)
  · have e : cpl j s g f x (refl i k y) = cpl j s g f (refl i k x) y := by
      by_cases h : x.1 = y.1
      · rw [h, cpl_symm]
      · rw [cr hx hy h, cpl_symm (refl i k x.1), cr hy hx (Ne.symm h)]
    rw [e, sub_self, abs_zero]
    exact sub_nonneg.2 (mo hx hy)

end

/-! ## Finite volume and infinite volume -/

/-- The two-point function in the finite set `V` with free boundary, zero outside. -/
noncomputable def gV (ρ : Measure ℝ) (K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (V : Finset (Fin d → ℤ)) (x y : Fin d → ℤ) : ℝ :=
  if h : x ∈ V ∧ y ∈ V then G (ι := V) ρ (fun a b => K a b) ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

/-- The two-point function in infinite volume, a supremum over finite sets. -/
noncomputable def gInf (ρ : Measure ℝ) (K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (x y : Fin d → ℤ) : ℝ≥0∞ :=
  ⨆ V, ENNReal.ofReal (gV ρ K V x y)

/-- The response `R(x) = ∑_y w(y) G(x, y)` in infinite volume. -/
noncomputable def resp (ρ : Measure ℝ) (K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (w : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ≥0∞ :=
  ∑' y, ENNReal.ofReal (w y) * gInf ρ K x y

section
variable {ρ : Measure ℝ} (hρ : Law ρ) {K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (h0 : ∀ x y, 0 ≤ K x y)
include hρ h0

lemma gV_nonneg (V : Finset (Fin d → ℤ)) (x y : Fin d → ℤ) : 0 ≤ gV ρ K V x y := by
  unfold gV
  split_ifs
  · exact G_nonneg hρ (fun _ _ => h0 _ _) _ _
  · exact le_rfl

theorem gV_mono {V W : Finset (Fin d → ℤ)} (h : V ⊆ W) (x y : Fin d → ℤ) : gV ρ K V x y ≤ gV ρ K W x y := by
  by_cases hx : x ∈ V ∧ y ∈ V
  · have hw : x ∈ W ∧ y ∈ W := ⟨h hx.1, h hx.2⟩
    unfold gV
    rw [dite_eq_left hx, dite_eq_left hw]
    exact G_embed hρ (Function.Embedding.mk (fun a : V => (⟨a, h a.2⟩ : W)) fun a b e => Subtype.ext (by simpa using e))
      (K := fun a b : W => K a b) (fun _ _ => h0 _ _) ⟨x, hx.1⟩ ⟨y, hx.2⟩
  · conv_lhs => rw [gV, dite_eq_right hx]
    exact gV_nonneg hρ h0 W x y

end

section
variable {ρ : Measure ℝ} (hρ : Law ρ) {j s : ℝ} {g f w : (Fin d → ℤ) → ℝ} (hj : 0 ≤ j) (hs : 0 ≤ s) {i : Fin d} {k : ℤ}
  (hk : Odd k) (hg : Falls i k g) (hf : Falls i k f) (hw : Falls i k w)
include hρ hj hs hk hg hf hw

/-- Folding in a finite symmetric set. -/
theorem resp_fold_finite {V : Finset (Fin d → ℤ)} (hV : ∀ x, x ∈ V → refl i k x ∈ V) {z : Fin d → ℤ} (hz : z ∈ V)
    (nz : near i k z) :
    ∑ y ∈ V, w y * gV ρ (cpl j s g f) V (refl i k z) y ≤ ∑ y ∈ V, w y * gV ρ (cpl j s g f) V z y := by
  have R : Refl (fun x : V => (⟨refl i k x, hV x x.2⟩ : V)) (Finset.univ.filter fun x : V => near i k x.1) :=
    ⟨fun x => Subtype.ext (refl_refl i k x.1), fun x => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact near_refl hk x.1⟩
  have := fold_le R hρ (cpl_folds hj hs hg hf hV) (w := fun y : V => w y) (fun y => hw.pos _)
    (fun y hy => hw.le y (Finset.mem_filter.1 hy).2) (z := ⟨z, hz⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, nz⟩)
  have e : ∀ x (hx : x ∈ V), ∑ y ∈ V, w y * gV ρ (cpl j s g f) V x y
      = ∑ y : V, w y * G (ι := V) ρ (fun a b => cpl j s g f a b) ⟨x, hx⟩ y := fun x hx => by
    rw [← Finset.sum_coe_sort V fun y => w y * gV ρ (cpl j s g f) V x y]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [gV, dite_eq_left ⟨hx, y.2⟩]
  rw [e _ (hV z hz), e _ hz]
  exact this

/-- **Folding in infinite volume.** -/
theorem resp_fold {z : Fin d → ℤ} (nz : near i k z) :
    resp ρ (cpl j s g f) w (refl i k z) ≤ resp ρ (cpl j s g f) w z := by
  classical
  have c0 := cpl_nonneg hj hs hg.pos hf.pos (s := s)
  set K := cpl j s g f
  have mono : ∀ x y, Monotone fun V => ENNReal.ofReal (w y) * ENNReal.ofReal (gV ρ K V x y) := fun x y V W h =>
    mul_le_mul_right (ENNReal.ofReal_le_ofReal (gV_mono hρ c0 h x y)) _
  unfold resp gInf
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  simp only [ENNReal.mul_iSup]
  rw [ENNReal.finsetSum_iSup_of_monotone fun y => mono _ y]
  refine iSup_le fun V => ?_
  set U := insert z (V ∪ S)
  set W := U ∪ U.image (refl i k)
  have hW : ∀ x, x ∈ W → refl i k x ∈ W := fun x hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      rw [refl_refl]; exact Finset.mem_union_left _ hy
  have zW : z ∈ W := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have VW : V ⊆ W := fun x hx => Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  have SW : S ⊆ W := fun x hx => Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
  have co : ∀ x, ∑ y ∈ W, ENNReal.ofReal (w y) * ENNReal.ofReal (gV ρ K W x y)
      = ENNReal.ofReal (∑ y ∈ W, w y * gV ρ K W x y) := fun x => by
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hw.pos y) (gV_nonneg hρ c0 W x y)]
    exact Finset.sum_congr rfl fun y _ => (ENNReal.ofReal_mul (hw.pos y)).symm
  calc _ ≤ ∑ y ∈ S, ENNReal.ofReal (w y) * ENNReal.ofReal (gV ρ K W (refl i k z) y) :=
        Finset.sum_le_sum fun y _ => mono _ y VW
    _ ≤ ∑ y ∈ W, ENNReal.ofReal (w y) * ENNReal.ofReal (gV ρ K W (refl i k z) y) :=
        Finset.sum_le_sum_of_subset SW
    _ ≤ ∑ y ∈ W, ENNReal.ofReal (w y) * ENNReal.ofReal (gV ρ K W z y) := by
        rw [co, co]
        exact ENNReal.ofReal_le_ofReal (resp_fold_finite hρ hj hs hk hg hf hw hW zW nz)
    _ ≤ ∑ y ∈ W, ⨆ V, ENNReal.ofReal (w y) * ENNReal.ofReal (gV ρ K V z y) :=
        Finset.sum_le_sum fun y _ => le_iSup (fun V => ENNReal.ofReal (w y) * ENNReal.ofReal (gV ρ K V z y)) W
    _ ≤ _ := sum_le_tsum _

end

/-- **The response does not increase if one `|x_i|` increases.** -/
theorem resp_axis {ρ : Measure ℝ} (hρ : Law ρ) {j s : ℝ} (hj : 0 ≤ j) (hs : 0 ≤ s) {g f w : (Fin d → ℤ) → ℝ} {i : Fin d}
    (hg : ∀ k, Falls i k g) (hf : ∀ k, Falls i k f) (hw : ∀ k, Falls i k w) {x y : Fin d → ℤ} (hi : |x i| < |y i|)
    (ho : ∀ l, l ≠ i → x l = y l) : resp ρ (cpl j s g f) w y ≤ resp ρ (cpl j s g f) w x := by
  have step : ∀ x y : Fin d → ℤ, |x i| < |y i| → (∀ l, l ≠ i → x l = y l) → Odd (x i + y i) →
      resp ρ (cpl j s g f) w y ≤ resp ρ (cpl j s g f) w x := fun x y hi ho hk => by
    have e : y = refl i (x i + y i) x := by
      ext l
      by_cases h : l = i
      · subst h; rw [refl_same]; ring
      · rw [refl_other h, ho l h]
    have n : near i (x i + y i) x := by
      unfold near
      rcases abs_cases (x i) with h | h <;> rcases abs_cases (y i) with h' | h' <;> omega
    calc _ = resp ρ (cpl j s g f) w (refl i (x i + y i) x) := by rw [← e]
      _ ≤ _ := resp_fold hρ hj hs hk (hg _) (hf _) (hw _) n
  rcases Int.even_or_odd (x i + y i) with h | h
  · set z : Fin d → ℤ := Function.update x i (|x i| + 1)
    have zi : z i = |x i| + 1 := by simp [z]
    have zo : ∀ l, l ≠ i → z l = x l := fun l hl => by simp [z, hl]
    have a0 := abs_nonneg (x i)
    have az : |z i| = |x i| + 1 := by rw [zi, abs_of_nonneg (by omega)]
    obtain ⟨m, hm⟩ := h
    have q : |x i| + 1 < |y i| := by
      rcases abs_cases (x i) with h | h <;> rcases abs_cases (y i) with h' | h' <;> omega
    refine (step z y (by rw [az]; exact q) (fun l hl => (zo l hl).trans (ho l hl)) ?_).trans
      (step x z (by rw [az]; omega) (fun l hl => (zo l hl).symm) ?_)
    · rw [zi]
      rcases abs_cases (x i) with h | h
      · exact ⟨m, by omega⟩
      · exact ⟨m - x i, by omega⟩
    · rw [zi]
      rcases abs_cases (x i) with h | h
      · exact ⟨x i, by omega⟩
      · exact ⟨0, by omega⟩
  · exact step x y hi ho h

/-! ## The sphere -/

/-- The conformal factor `Ω = 2/(1+|ax|²)` at the lattice site `x`. -/
noncomputable def Om (a : ℝ) (x : Fin d → ℤ) : ℝ := 2 / (1 + a ^ 2 * ∑ l, (x l : ℝ) ^ 2)

lemma Om_pos (a : ℝ) (x : Fin d → ℤ) : 0 < Om a x := by unfold Om; positivity

lemma Om_falls (a : ℝ) (i : Fin d) (k : ℤ) : Falls i k (Om a) := by
  refine ⟨fun x => (Om_pos a x).le, fun x hx => ?_⟩
  unfold Om
  have h : ∑ l, (x l : ℝ) ^ 2 ≤ ∑ l, (refl i k x l : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases h : l = i
    · subst h
      rw [refl_same]
      have : (x l) ^ 2 ≤ (k - x l) ^ 2 := by
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
      exact_mod_cast this
    · rw [refl_other h]
  gcongr

lemma Falls.mul {i : Fin d} {k : ℤ} {g h : (Fin d → ℤ) → ℝ} (hg : Falls i k g) (hh : Falls i k h) :
    Falls i k fun x => g x * h x :=
  ⟨fun x => mul_nonneg (hg.pos x) (hh.pos x), fun x n => mul_le_mul (hg.le x n) (hh.le x n) (hh.pos _) (hg.pos _)⟩

lemma Falls.const {i : Fin d} {k : ℤ} {c : ℝ} (hc : 0 ≤ c) : Falls i k fun _ => c := ⟨fun _ => hc, fun _ _ => le_rfl⟩

/-- **The lemma for the sphere**: bonds `J (1 + s Ω Ω)` with `s = t a²/8` in the bond model, `s = 0` in the site model, site
term `½ c Ω² φ²` with `c = t J a²` in the site model, `c = 0` in the bond model. -/
theorem resp_sphere {ρ : Measure ℝ} (hρ : Law ρ) {J s c a : ℝ} (hJ : 0 ≤ J) (hs : 0 ≤ s) (hc : 0 ≤ c) {i : Fin d}
    {x y : Fin d → ℤ} (hi : |x i| < |y i|) (ho : ∀ l, l ≠ i → x l = y l) :
    resp ρ (cpl J s (Om a) fun x => c * (Om a x * Om a x)) (fun x => Om a x * (Om a x * Om a x)) y
      ≤ resp ρ (cpl J s (Om a) fun x => c * (Om a x * Om a x)) (fun x => Om a x * (Om a x * Om a x)) x :=
  resp_axis hρ hJ hs (fun k => Om_falls a i k) (fun k => (Falls.const hc).mul ((Om_falls a i k).mul (Om_falls a i k)))
    (fun k => (Om_falls a i k).mul ((Om_falls a i k).mul (Om_falls a i k))) hi ho

end DSTriviality.Spin
