module

public import DSTriviality.UrsellPhi
public import DSTriviality.FlatMMS

/-!
# Spin models on a part of the lattice, with smaller couplings and with masses

`D` is a set of sites, and `k` are couplings on `D` with `0 ≤ k x y ≤ J` for neighbours, `k x y = 0` for other pairs of different sites, and `k x x ≤ 0` (a mass that depends on the site).
The spins outside `D` are set to `0`.

* `IsLim ρ k D μ`: `μ` is a limit in law of the finite-volume laws in sets that exhaust `D`.  `exists_lim`: such limits exist.
* `cmp`: for sums with nonnegative weights the variance and `3⟨S²⟩² - ⟨S⁴⟩` are at most those of the model on `ℤ⁴` with coupling `J`, and Newman's inequalities hold.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Dom

open Flat
open Current (Z4 sg free_ising)
open Phi4 (Cfg ext ext_in ext_out ext_meas SubG Loc loc_int loc_lin loc_lexp tm_ext tm_ext_exp exp_abs_le)
open Spin (Tm Law G G4 ev ext0)
open PhiFour (pair nsq)

variable {ρ : Measure ℝ}

/-! ### Finite sums in finite volume -/

section fin
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma tm_lin (c : ι → ℝ) : Tm nsq fun φ : ι → ℝ => ∑ x, c x * φ x := Tm.sum PhiFour.nsq_nonneg _ fun x => (Tm.const _).mul (Spin.tm_coord x)

lemma ev_two (hρ : Law ρ) (A : Matrix ι ι ℝ) (c : ι → ℝ) : ev ρ A (fun φ => (∑ x, c x * φ x) ^ 2) = ∑ x, ∑ y, c x * c y * G ρ A x y := by
  have e : ∀ φ : ι → ℝ, (∑ x, c x * φ x) ^ 2 = ∑ x, ∑ y, c x * c y * (φ x * φ y) := fun φ => by
    rw [sq, sum_mul_sum]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have t : ∀ x y, Tm (nsq (ι := ι)) fun φ => c x * c y * (φ x * φ y) := fun x y => (Tm.const _).mul ((Spin.tm_coord _).mul (Spin.tm_coord _))
  simp only [e]
  rw [Spin.ev_sum hρ _ _ fun x => Tm.sum PhiFour.nsq_nonneg _ fun y => t x y]
  simp only [Spin.ev_sum hρ _ _ fun y => t _ y, Spin.ev_mul]
  rfl

lemma ev_four (hρ : Law ρ) (A : Matrix ι ι ℝ) (c : ι → ℝ) : ev ρ A (fun φ => (∑ x, c x * φ x) ^ 4) = ∑ x, ∑ y, ∑ z, ∑ t, c x * c y * (c z * c t) * G4 ρ A x y z t := by
  have e : ∀ φ : ι → ℝ, (∑ x, c x * φ x) ^ 4 = ∑ x, ∑ y, ∑ z, ∑ t, c x * c y * (c z * c t) * (φ x * φ y * (φ z * φ t)) := fun φ => by
    rw [show ∀ r : ℝ, r ^ 4 = (r * r) * (r * r) from fun r => by ring, sum_mul_sum]
    simp only [sum_mul, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun u _ => by ring
  have t : ∀ x y z t, Tm (nsq (ι := ι)) fun φ => c x * c y * (c z * c t) * (φ x * φ y * (φ z * φ t)) := fun x y z t => (Tm.const _).mul (Spin.tm4 _ _ _ _)
  have N := PhiFour.nsq_nonneg (ι := ι)
  simp only [e]
  rw [Spin.ev_sum hρ _ _ fun i => Tm.sum N _ fun j => Tm.sum N _ fun k => Tm.sum N _ fun l => t i j k l]
  simp only [Spin.ev_sum hρ _ _ fun j => Tm.sum N _ fun k => Tm.sum N _ fun l => t _ j k l, Spin.ev_sum hρ _ _ fun k => Tm.sum N _ fun l => t _ _ k l,
    Spin.ev_sum hρ _ _ fun l => t _ _ _ l, Spin.ev_mul]
  rfl

/-- `3⟨S²⟩² - ⟨S⁴⟩` is the sum of `-U₄`. -/
lemma cum_sum (hρ : Law ρ) (A : Matrix ι ι ℝ) (c : ι → ℝ) :
    3 * ev ρ A (fun φ => (∑ x, c x * φ x) ^ 2) ^ 2 - ev ρ A (fun φ => (∑ x, c x * φ x) ^ 4) = ∑ x, ∑ y, ∑ z, ∑ t, c x * c y * (c z * c t) * U4 ρ A x y z t := by
  rw [ev_two hρ, ev_four hρ]
  set g : ι → ι → ℝ := fun x y => G ρ A x y with hg
  set s := ∑ x, ∑ y, c x * c y * G ρ A x y with hs
  have q1 : s ^ 2 = ∑ x, ∑ y, ∑ z, ∑ u, c x * c y * (c z * c u) * (g x y * g z u) := by
    rw [sq, hs]
    simp only [sum_mul, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun u _ => by ring
  have q2 : s ^ 2 = ∑ x, ∑ y, ∑ z, ∑ u, c x * c y * (c z * c u) * (g x z * g y u) := by
    rw [q1]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun u _ => by ring
  have q3 : s ^ 2 = ∑ x, ∑ y, ∑ z, ∑ u, c x * c y * (c z * c u) * (g x u * g y z) := by
    rw [q2]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun u _ => by ring
  rw [show 3 * s ^ 2 = s ^ 2 + s ^ 2 + s ^ 2 by ring]
  nth_rewrite 1 [q1]
  nth_rewrite 1 [q2]
  rw [q3]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun u _ => ?_
  unfold U4; ring

/-- **Comparison** of two couplings with nonnegative values off the diagonal. -/
theorem comp_fin (N : Nice ρ) {A B : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ A x y) (h : ∀ x y, A x y ≤ B x y) (sA : ∀ x y, A x y = A y x) (sB : ∀ x y, B x y = B y x) {c : ι → ℝ} (hc : ∀ x, 0 ≤ c x) :
    ev ρ A (fun φ => (∑ x, c x * φ x) ^ 2) ≤ ev ρ B (fun φ => (∑ x, c x * φ x) ^ 2) ∧
    3 * ev ρ A (fun φ => (∑ x, c x * φ x) ^ 2) ^ 2 - ev ρ A (fun φ => (∑ x, c x * φ x) ^ 4) ≤ 3 * ev ρ B (fun φ => (∑ x, c x * φ x) ^ 2) ^ 2 - ev ρ B (fun φ => (∑ x, c x * φ x) ^ 4) ∧
    (ev ρ A (fun φ => (∑ x, c x * φ x) ^ 2) / 2 - (3 * ev ρ A (fun φ => (∑ x, c x * φ x) ^ 2) ^ 2 - ev ρ A fun φ => (∑ x, c x * φ x) ^ 4) / 24
      ≤ Real.log (ev ρ A fun φ => Real.exp (∑ x, c x * φ x))
    ∧ Real.log (ev ρ A fun φ => Real.exp (∑ x, c x * φ x)) ≤ ev ρ A (fun φ => (∑ x, c x * φ x) ^ 2) / 2) := by
  obtain ⟨ρ', L, nw, mn, e⟩ := N.shift (∑ x, |A x x|) (sum_nonneg fun _ _ => abs_nonneg _)
  set U := ∑ x, |A x x|
  have o : ∀ (C : Matrix ι ι ℝ) x y, (C + U • (1 : Matrix ι ι ℝ)) x y = C x y + if x = y then U else 0 := fun C x y => by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> simp
  have a0 : ∀ x y, 0 ≤ (A + U • (1 : Matrix ι ι ℝ)) x y := fun x y => by
    rw [o]
    by_cases k : x = y
    · subst k
      rw [ite_eq_left rfl]
      have := single_le_sum (f := fun x => |A x x|) (fun _ _ => abs_nonneg _) (mem_univ x)
      have := neg_abs_le (A x x)
      linarith
    · rw [ite_eq_right k, add_zero]; exact h0 x y k
  have ab : ∀ x y, (A + U • (1 : Matrix ι ι ℝ)) x y ≤ (B + U • (1 : Matrix ι ι ℝ)) x y := fun x y => by rw [o, o]; linarith [h x y]
  have s1 : ∀ (C : Matrix ι ι ℝ), (∀ x y, C x y = C y x) → ∀ x y, (C + U • (1 : Matrix ι ι ℝ)) x y = (C + U • (1 : Matrix ι ι ℝ)) y x := fun C hC x y => by
    rw [o, o, hC x y]; simp only [eq_comm]
  have m2 : Measurable fun φ : ι → ℝ => (∑ x, c x * φ x) ^ 2 := by fun_prop
  have m4 : Measurable fun φ : ι → ℝ => (∑ x, c x * φ x) ^ 4 := by fun_prop
  have me : Measurable fun φ : ι → ℝ => Real.exp (∑ x, c x * φ x) := by fun_prop
  rw [e A m2, e B m2, e A m4, e B m4, e A me]
  refine ⟨?_, ?_, nw a0 (s1 A sA) hc⟩
  · rw [ev_two L, ev_two L]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (Spin.griffiths2 L a0 ab x y) (mul_nonneg (hc x) (hc y))
  · rw [cum_sum L, cum_sum L]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (mn a0 ab (s1 A sA) (s1 B sB) x y z t) (mul_nonneg (mul_nonneg (hc x) (hc y)) (mul_nonneg (hc z) (hc t)))

omit [DecidableEq ι] in
/-- `φ ↦ -φ` does not change averages. -/
lemma ev_flip (L : Law ρ) (A : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) : ev ρ A (fun φ => f (-φ)) = ev ρ A f := by
  have := L.fin
  have m : MeasurePreserving (fun φ : ι → ℝ => fun x => -φ x) (Spin.free ι ρ) (Spin.free ι ρ) := measurePreserving_pi _ _ fun _ => L.even
  have me : MeasurableEmbedding (fun φ : ι → ℝ => fun x => -φ x) := (MeasurableEquiv.neg (ι → ℝ)).measurableEmbedding
  unfold Spin.ev
  congr 1
  rw [← m.integral_comp me fun φ => f φ * Real.exp (pair A φ)]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  have e : pair A (fun x => -φ x) = pair A φ := by
    unfold PhiFour.pair; congr 1
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e]; rfl

lemma ev_one (L : Law ρ) (A : Matrix ι ι ℝ) : ev ρ A (fun _ => 1) = 1 := by
  unfold Spin.ev; simp only [one_mul]; exact div_self (Spin.Z_pos L _).ne'

end fin

/-! ### The laws in finite volume -/

/-- The couplings in the finite set `V`. -/
def res (k : Z4 → Z4 → ℝ) (V : Finset Z4) : Matrix V V ℝ := fun x y => k x y

/-- The law in `V`, on configurations in `V`. -/
noncomputable def gib (ρ : Measure ℝ) (k : Z4 → Z4 → ℝ) (V : Finset Z4) : Measure (V → ℝ) :=
  (Spin.free V ρ).withDensity fun φ => ENNReal.ofReal (Real.exp (pair (res k V) φ) / ∫ φ, Real.exp (pair (res k V) φ) ∂Spin.free V ρ)

lemma gib_meas (k : Z4 → Z4 → ℝ) (V : Finset Z4) : Measurable fun φ : V → ℝ => ENNReal.ofReal (Real.exp (pair (res k V) φ) / ∫ φ, Real.exp (pair (res k V) φ) ∂Spin.free V ρ) :=
  ((PhiFour.measurable_pair _).exp.div_const _).ennreal_ofReal

lemma gib_prob (L : Law ρ) (k : Z4 → Z4 → ℝ) (V : Finset Z4) : IsProbabilityMeasure (gib ρ k V) := ⟨by
  have p := Spin.Z_pos (ι := V) L (res k V)
  have i := Tm.int (Spin.nsq_int L) (Spin.tm_exp (res k V))
  unfold gib
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (i.div_const _)
    (ae_of_all _ fun s => div_nonneg (Real.exp_pos _).le p.le), integral_div, div_self p.ne', ENNReal.ofReal_one]⟩

/-- The law in `V`, with the spins outside set to `0`. -/
noncomputable def law (L : Law ρ) (k : Z4 → Z4 → ℝ) (V : Finset Z4) : ProbabilityMeasure Cfg := ⟨(gib ρ k V).map (ext V),
  have := gib_prob L k V
  (Measure.isProbabilityMeasure_map_iff (ext_meas V).aemeasurable).2 inferInstance⟩

variable (L : Law ρ) {k : Z4 → Z4 → ℝ}

lemma law_ev (V : Finset Z4) {F : Cfg → ℝ} (hF : Measurable F) : ∫ σ, F σ ∂(law L k V : Measure Cfg) = ev ρ (res k V) fun φ => F (ext V φ) := by
  have p := Spin.Z_pos (ι := V) L (res k V)
  change ∫ σ, F σ ∂(gib ρ k V).map (ext V) = _
  rw [integral_map (ext_meas V).aemeasurable hF.aestronglyMeasurable]
  unfold gib
  rw [integral_withDensity_eq_integral_toReal_smul (gib_meas k V) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold Spin.ev
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le p.le), smul_eq_mul]
  ring

lemma law_int (V : Finset Z4) {F : Cfg → ℝ} (hF : Measurable F) (h : Tm nsq fun φ : V → ℝ => F (ext V φ)) : Integrable F (law L k V : Measure Cfg) := by
  have p := Spin.Z_pos (ι := V) L (res k V)
  change Integrable F ((gib ρ k V).map (ext V))
  rw [integrable_map_measure hF.aestronglyMeasurable (ext_meas V).aemeasurable]
  unfold gib
  rw [integrable_withDensity_iff_integrable_smul' (gib_meas k V) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ((Spin.ev_int L (res k V) h).div_const (∫ φ, Real.exp (pair (res k V) φ) ∂Spin.free V ρ)).congr (ae_of_all _ fun φ => ?_)
  dsimp only [Function.comp]
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le p.le), smul_eq_mul]; ring

/-- A finite sum as a sum over `V`. -/
lemma lin_ext (V s : Finset Z4) (w : Z4 → ℝ) (φ : V → ℝ) : ∑ x ∈ s, w x * ext V φ x = ∑ x : V, (if (x : Z4) ∈ s then w x else 0) * φ x := by
  have a1 : ∑ x : V, (if (x : Z4) ∈ s then w x else 0) * φ x = ∑ x ∈ V, if x ∈ s then w x * ext V φ x else 0 := by
    rw [← sum_coe_sort V]
    exact sum_congr rfl fun x _ => by rw [ext_in]; split_ifs <;> simp
  rw [a1, ← sum_filter, filter_mem_eq_inter, inter_comm]
  refine (sum_subset inter_subset_left fun x hx k => ?_).symm
  rw [ext_out φ fun hv => k (mem_inter.2 ⟨hx, hv⟩), mul_zero]

/-! ### Couplings below those of the flat lattice -/

/-- The couplings `k` on `D` are at most those of `ℤ⁴` with coupling `J`. -/
structure Below (J : ℝ≥0) (k : Z4 → Z4 → ℝ) (D : Z4 → Prop) : Prop where
  off : ∀ x y, D x → D y → x ≠ y → 0 ≤ k x y
  le : ∀ x y, D x → D y → k x y ≤ fl J x y
  symm : ∀ x y, D x → D y → k x y = k y x

lemma below_fl (J : ℝ≥0) : Below J (fl J) fun _ => True := ⟨fun x y _ _ _ => fl_nonneg x y, fun _ _ _ _ => le_rfl, fun x y _ _ => fl_symm x y⟩

/-- **Comparison in finite volume.** -/
theorem comp_law (N : Nice ρ) {J : ℝ≥0} {D : Z4 → Prop} (H : Below J k D) {V W : Finset Z4} (hV : ∀ x ∈ V, D x) (VW : V ⊆ W) {s : Finset Z4} (hs : s ⊆ V) {w : Z4 → ℝ} (w0 : ∀ x, 0 ≤ w x) :
    ∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(law N.law k V : Measure Cfg) ≤ ∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(law N.law (fl J) W : Measure Cfg) ∧
    3 * (∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(law N.law k V : Measure Cfg)) ^ 2 - ∫ σ, (∑ x ∈ s, w x * σ x) ^ 4 ∂(law N.law k V : Measure Cfg)
      ≤ 3 * (∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(law N.law (fl J) W : Measure Cfg)) ^ 2 - ∫ σ, (∑ x ∈ s, w x * σ x) ^ 4 ∂(law N.law (fl J) W : Measure Cfg) ∧
    ((∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(law N.law k V : Measure Cfg)) / 2
        - (3 * (∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(law N.law k V : Measure Cfg)) ^ 2 - ∫ σ, (∑ x ∈ s, w x * σ x) ^ 4 ∂(law N.law k V : Measure Cfg)) / 24
      ≤ Real.log (∫ σ, Real.exp (∑ x ∈ s, w x * σ x) ∂(law N.law k V : Measure Cfg))
    ∧ Real.log (∫ σ, Real.exp (∑ x ∈ s, w x * σ x) ∂(law N.law k V : Measure Cfg)) ≤ (∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(law N.law k V : Measure Cfg)) / 2) := by
  set e : V ↪ W := Function.Embedding.mk (fun a : V => (⟨a, VW a.2⟩ : W)) fun a b h => Subtype.ext (by simpa using h) with he
  have t : ∀ {F : ℝ → ℝ}, Measurable F → ∫ σ, F (∑ x ∈ s, w x * σ x) ∂(law N.law k V : Measure Cfg) = ev ρ (ext0 e (res k W)) fun φ => F (∑ x : W, (if (x : Z4) ∈ s then w x else 0) * φ x) := fun {F} hF => by
    rw [law_ev N.law V (F := fun σ => F (∑ x ∈ s, w x * σ x)) (hF.comp (by fun_prop))]
    have := Spin.ev_ext0 N.law e (res k W) fun φ => F (∑ x ∈ s, w x * ext V φ x)
    refine this.symm.trans ?_
    congr 1; ext φ; congr 1
    rw [← lin_ext W]
    refine sum_congr rfl fun x hx => ?_
    rw [ext_in _ ⟨x, hs hx⟩, ext_in φ ⟨x, VW (hs hx)⟩]; rfl
  have t' : ∀ {F : ℝ → ℝ}, Measurable F → ∫ σ, F (∑ x ∈ s, w x * σ x) ∂(law N.law (fl J) W : Measure Cfg) = ev ρ (res (fl J) W) fun φ => F (∑ x : W, (if (x : Z4) ∈ s then w x else 0) * φ x) := fun {F} hF => by
    rw [law_ev N.law W (F := fun σ => F (∑ x ∈ s, w x * σ x)) (hF.comp (by fun_prop))]
    simp only [lin_ext]
  have m2 : Measurable fun r : ℝ => r ^ 2 := by fun_prop
  have m4 : Measurable fun r : ℝ => r ^ 4 := by fun_prop
  rw [t m2, t m4, t' m2, t' m4, t Real.measurable_exp]
  have i : ∀ x : W, x ∈ univ.map e → D x := fun x hx => by
    obtain ⟨a, -, rfl⟩ := mem_map.1 hx
    exact hV a a.2
  refine comp_fin N (fun x y h => ?_) (fun x y => ?_) (fun x y => ?_) (fun x y => fl_symm _ _) fun x => by split_ifs <;> [exact w0 _; exact le_rfl]
  · unfold Spin.ext0
    split_ifs with q
    · exact H.off _ _ (i x q.1) (i y q.2) fun h' => h (Subtype.ext h')
    · exact le_rfl
  · unfold Spin.ext0
    split_ifs with q
    · exact H.le _ _ (i x q.1) (i y q.2)
    · exact fl_nonneg _ _
  · unfold Spin.ext0
    by_cases q : x ∈ univ.map e ∧ y ∈ univ.map e
    · rw [ite_eq_left q, ite_eq_left q.symm]; exact H.symm _ _ (i x q.1) (i y q.2)
    · rw [ite_eq_right q, ite_eq_right fun h => q h.symm]

/-- The variance of a flat spin is bounded, uniformly in the volume. -/
def Bdd (ρ : Measure ℝ) (J : ℝ≥0) (M : ℝ) : Prop := 0 ≤ M ∧ ∀ (V : Finset Z4) (x : V), G ρ (res (fl J) V) x x ≤ M

theorem law_sub (N : Nice ρ) {J : ℝ≥0} {D : Z4 → Prop} (H : Below J k D) {M : ℝ} (hM : Bdd ρ J M) {V : Finset Z4} (hV : ∀ x ∈ V, D x) : SubG M (law N.law k V : Measure Cfg) := by
  intro x h
  have me : Measurable fun σ : Cfg => Real.exp (h * σ x) := by fun_prop
  refine ⟨law_int N.law V me (tm_ext_exp V x h), ?_⟩
  have pos : ∀ h : ℝ, 0 ≤ h → ∫ σ, Real.exp (h * σ x) ∂(law N.law k V : Measure Cfg) ≤ Real.exp (h ^ 2 * M / 2) := fun h h0 => by
    by_cases v : x ∈ V
    · obtain ⟨a, -, -, b⟩ := comp_law N H hV Subset.rfl (s := {x}) (singleton_subset_iff.2 v) (w := fun _ => h) fun _ => h0
      simp only [sum_singleton] at a b
      have p : 0 < ∫ σ, Real.exp (h * σ x) ∂(law N.law k V : Measure Cfg) := integral_exp_pos (law_int N.law V (by fun_prop) (tm_ext_exp V x h))
      refine (Real.log_le_iff_le_exp p).1 (b.trans ?_)
      have q : ∫ σ, (h * σ x) ^ 2 ∂(law N.law (fl J) V : Measure Cfg) = h ^ 2 * G ρ (res (fl J) V) ⟨x, v⟩ ⟨x, v⟩ := by
        rw [law_ev N.law V (F := fun σ => (h * σ x) ^ 2) (by fun_prop)]
        unfold Spin.G
        rw [← Spin.ev_mul]
        congr 1; ext φ
        rw [ext_in φ ⟨x, v⟩]; ring
      rw [q] at a
      have := mul_le_mul_of_nonneg_left (hM.2 V ⟨x, v⟩) (sq_nonneg h)
      linarith
    · rw [law_ev N.law V (F := fun σ => Real.exp (h * σ x)) (by fun_prop)]
      simp only [ext_out _ v, mul_zero, Real.exp_zero]
      rw [ev_one N.law]
      have := hM.1
      exact Real.one_le_exp (by positivity)
  rcases le_total 0 h with q | q
  · exact pos h q
  · have := pos (-h) (by linarith)
    rw [neg_sq] at this
    refine le_of_eq_of_le ?_ this
    rw [law_ev N.law V (F := fun σ => Real.exp (h * σ x)) (by fun_prop), law_ev N.law V (F := fun σ => Real.exp (-h * σ x)) (by fun_prop), ← ev_flip N.law]
    congr 1; ext φ
    have : ext V (-φ) x = -ext V φ x := by unfold Phi4.ext; split_ifs <;> simp
    rw [this]; congr 1; ring

/-! ### Infinite volume -/

/-- Finite sets that exhaust `D`. -/
def Exh (D : Z4 → Prop) (V : ℕ → Finset Z4) : Prop := (∀ i, ∀ x ∈ V i, D x) ∧ ∀ x, D x → ∀ᶠ i in atTop, x ∈ V i

/-- A limit of the laws in finite volume. -/
def IsLim (L : Law ρ) (k : Z4 → Z4 → ℝ) (D : Z4 → Prop) (μ : ProbabilityMeasure Cfg) : Prop :=
  ∃ V, Exh D V ∧ Tendsto (fun i => law L k (V i)) atTop (𝓝 μ)

lemma Exh.sub {D : Z4 → Prop} {V : ℕ → Finset Z4} (h : Exh D V) {s : Finset Z4} (hs : ∀ x ∈ s, D x) : ∀ᶠ i in atTop, s ⊆ V i := by
  have := (Finset.eventually_all s).2 fun x hx => h.2 x (hs x hx)
  exact this

lemma law_neg (V : Finset Z4) {F : Cfg → ℝ} (hF : Measurable F) : ∫ σ, F (-σ) ∂(law L k V : Measure Cfg) = ∫ σ, F σ ∂(law L k V : Measure Cfg) := by
  rw [law_ev L V hF, law_ev L V (F := fun σ => F (-σ)) (hF.comp measurable_neg), ← ev_flip L]
  congr 1; ext φ; congr 1; ext x
  rw [Pi.neg_apply]
  unfold Phi4.ext; split_ifs <;> simp

/-- Limits are symmetric. -/
lemma lim_sym {D : Z4 → Prop} {μ : ProbabilityMeasure Cfg} (h : IsLim L k D μ) : (μ : Measure Cfg).map Neg.neg = μ := by
  have : IsProbabilityMeasure ((μ : Measure Cfg).map Neg.neg) := (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [integral_map measurable_neg.aemeasurable F.continuous.measurable.aestronglyMeasurable]
  obtain ⟨V, -, l⟩ := h
  have c := fun G => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 l G
  refine tendsto_nhds_unique (c (F.compContinuous ⟨Neg.neg, continuous_neg⟩)) ((c F).congr fun i => ?_)
  exact (law_neg L (V i) F.continuous.measurable).symm

/-- Averages of local functions. -/
lemma lim_loc (N : Nice ρ) {J : ℝ≥0} {D : Z4 → Prop} (H : Below J k D) {M : ℝ} (hM : Bdd ρ J M) {V : ℕ → Finset Z4} (hV : Exh D V) {μ : ProbabilityMeasure Cfg}
    (l : Tendsto (fun i => law N.law k (V i)) atTop (𝓝 μ)) {s : Finset Z4} {F : Cfg → ℝ} (hF : Loc s F) :
    Integrable F (μ : Measure Cfg) ∧ Tendsto (fun i => ∫ σ, F σ ∂(law N.law k (V i) : Measure Cfg)) atTop (𝓝 (∫ σ, F σ ∂(μ : Measure Cfg))) :=
  loc_int hM.1 (fun i => law_sub N H hM (hV.1 i)) l hF

/-- **Comparison in infinite volume.** -/
theorem cmp (N : Nice ρ) {J : ℝ≥0} {D : Z4 → Prop} (H : Below J k D) {M : ℝ} (hM : Bdd ρ J M) {ν μ : ProbabilityMeasure Cfg} (hν : IsLim N.law k D ν) (hμ : IsLim N.law (fl J) (fun _ => True) μ)
    {s : Finset Z4} (hs : ∀ x ∈ s, D x) {w : Z4 → ℝ} (w0 : ∀ x, 0 ≤ w x) :
    ∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(ν : Measure Cfg) ≤ ∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(μ : Measure Cfg) ∧
    3 * (∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(ν : Measure Cfg)) ^ 2 - ∫ σ, (∑ x ∈ s, w x * σ x) ^ 4 ∂(ν : Measure Cfg)
      ≤ 3 * (∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(μ : Measure Cfg)) ^ 2 - ∫ σ, (∑ x ∈ s, w x * σ x) ^ 4 ∂(μ : Measure Cfg) ∧
    ((∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(ν : Measure Cfg)) / 2 - (3 * (∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(ν : Measure Cfg)) ^ 2 - ∫ σ, (∑ x ∈ s, w x * σ x) ^ 4 ∂(ν : Measure Cfg)) / 24
      ≤ Real.log (∫ σ, Real.exp (∑ x ∈ s, w x * σ x) ∂(ν : Measure Cfg))
    ∧ Real.log (∫ σ, Real.exp (∑ x ∈ s, w x * σ x) ∂(ν : Measure Cfg)) ≤ (∫ σ, (∑ x ∈ s, w x * σ x) ^ 2 ∂(ν : Measure Cfg)) / 2) := by
  obtain ⟨V, hV, lν⟩ := hν
  obtain ⟨W, hW, lμ⟩ := hμ
  have a := fun {F : Cfg → ℝ} (hF : Loc s F) => lim_loc N H hM hV lν hF
  have b := fun {F : Cfg → ℝ} (hF : Loc s F) => (lim_loc N (below_fl J) hM hW lμ hF).2
  have a2 := (a ((loc_lin s w).pow 2)).2
  have a4 := (a ((loc_lin s w).pow 4)).2
  have b2 := b ((loc_lin s w).pow 2)
  have b4 := b ((loc_lin s w).pow 4)
  obtain ⟨ie, le⟩ := a (loc_lexp s w)
  have ll := le.log (integral_exp_pos ie).ne'
  have ca := ((a2.pow 2).const_mul 3).sub a4
  have cb := ((b2.pow 2).const_mul 3).sub b4
  have st := hV.sub hs
  refine ⟨le_of_tendsto a2 (st.mono fun i hi => ge_of_tendsto b2 ?_), le_of_tendsto ca (st.mono fun i hi => ge_of_tendsto cb ?_),
    le_of_tendsto_of_tendsto ((a2.div_const 2).sub (ca.div_const 24)) ll (st.mono fun i hi => ?_), le_of_tendsto_of_tendsto ll (a2.div_const 2) (st.mono fun i hi => ?_)⟩
  · filter_upwards [hW.sub (s := V i) fun _ _ => trivial] with j hj
    exact (comp_law N H (hV.1 i) hj hi w0).1
  · filter_upwards [hW.sub (s := V i) fun _ _ => trivial] with j hj
    exact (comp_law N H (hV.1 i) hj hi w0).2.1
  · exact (comp_law N H (hV.1 i) Subset.rfl hi w0).2.2.1
  · exact (comp_law N H (hV.1 i) Subset.rfl hi w0).2.2.2

/-- **Limits exist**, along a subsequence of every exhausting sequence. -/
theorem exists_lim (N : Nice ρ) {J : ℝ≥0} {D : Z4 → Prop} (H : Below J k D) {M : ℝ} (hM : Bdd ρ J M) {V : ℕ → Finset Z4} (hV : ∀ i, ∀ x ∈ V i, D x) :
    ∃ (μ : ProbabilityMeasure Cfg) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun i => law N.law k (V (φ i))) atTop (𝓝 μ) := by
  set ν : ℕ → ProbabilityMeasure Cfg := fun n => law N.law k (V n) with hν
  have T : IsTightMeasureSet {((μ : ProbabilityMeasure Cfg) : Measure Cfg) | μ ∈ Set.range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨δ, δ0, hδ⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' Z4
    have pick : ∀ x, ∃ R : ℝ, 2 * Real.exp (M / 2) * Real.exp (-R) ≤ δ x := fun x => by
      have l : Tendsto (fun R : ℝ => 2 * Real.exp (M / 2) * Real.exp (-R)) atTop (𝓝 0) := by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * Real.exp (M / 2))
      exact (l.eventually (ge_mem_nhds (by exact_mod_cast δ0 x))).exists
    choose R hR using pick
    refine ⟨Set.univ.pi fun x => Set.Icc (-R x) (R x), isCompact_univ_pi fun x => isCompact_Icc, fun μ' hμ' => ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, rfl⟩ := hμ'
    have sg := law_sub N H hM (hV n)
    have sub : (Set.univ.pi fun x => Set.Icc (-R x) (R x))ᶜ ⊆ ⋃ x, {σ : Cfg | Real.exp (R x) ≤ Real.exp (1 * σ x) + Real.exp (-1 * σ x)} := fun σ hσ => by
      simp only [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hσ
      obtain ⟨x, hx⟩ := hσ
      refine Set.mem_iUnion.2 ⟨x, ?_⟩
      have : R x < |σ x| := by by_contra k; exact hx (abs_le.1 (not_lt.1 k))
      have := (Real.exp_le_exp.2 this.le).trans (exp_abs_le (σ x))
      change _ ≤ Real.exp (1 * σ x) + Real.exp (-1 * σ x)
      rwa [one_mul, neg_one_mul]
    refine (measure_mono sub).trans ((measure_iUnion_le _).trans ((_root_.tsum_le_tsum fun x => ?_).trans hδ.le))
    have mk := mul_meas_ge_le_integral_of_nonneg (μ := (ν n : Measure Cfg)) (ae_of_all _ fun σ : Cfg => (add_pos (Real.exp_pos (1 * σ x)) (Real.exp_pos (-1 * σ x))).le) ((sg x 1).1.add (sg x (-1)).1) (Real.exp (R x))
    have e : ∫ σ : Cfg, (Real.exp (1 * σ x) + Real.exp (-1 * σ x)) ∂(ν n : Measure Cfg) ≤ 2 * Real.exp (M / 2) := by
      rw [integral_add (sg x 1).1 (sg x (-1)).1]
      have b1 := (sg x 1).2
      have b2 := (sg x (-1)).2
      norm_num at b1 b2 ⊢
      linarith
    rw [← ofReal_measureReal, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hR x))
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact mk.trans e
  obtain ⟨μ, -, φ, hφ, h⟩ := (isCompact_closure_of_isTightMeasureSet T).tendsto_subseq (x := ν) fun k => subset_closure ⟨_, rfl⟩
  exact ⟨μ, φ, hφ, h⟩

/-! ### The bound for the two laws -/

lemma bdd_ising (J : ℝ≥0) : Bdd (Spin.ising 1) J 1 := by
  refine ⟨zero_le_one, fun V x => ?_⟩
  have e : G (Spin.ising 1) (res (fl J) V) x x = ev (Spin.ising 1) (res (fl J) V) fun _ => 1 := by
    have sq1 : ∀ a : ZMod 2, sg a * sg a = 1 := fun a => by unfold sg; split_ifs <;> norm_num
    unfold Spin.G Spin.ev
    congr 1
    rw [free_ising (f := fun φ : V → ℝ => φ x * φ x * Real.exp (pair (res (fl J) V) φ)) (((measurable_pi_apply x).mul (measurable_pi_apply x)).mul (PhiFour.measurable_pair _).exp),
      free_ising (f := fun φ : V → ℝ => (1 : ℝ) * Real.exp (pair (res (fl J) V) φ)) (measurable_const.mul (PhiFour.measurable_pair _).exp)]
    exact sum_congr rfl fun s _ => by rw [sq1]
  rw [e, ev_one (Spin.ising_law 1)]

lemma bdd_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) (J : ℝ≥0) : Bdd (GS.nphi l mu) J (GS.MB l mu J 0 1) := by
  refine ⟨zero_le_one.trans (GS.MB_pos hl le_rfl), fun V x => ?_⟩
  have := GS.diag_bound (mu := mu) (J := J) (t := 0) (a := 1) hl le_rfl V x
  have e : (fun x y : V => GS.cp J 0 1 x y) = res (fl J) V := by ext x y; simp [GS.cp, Spin.cpl, fl, res]
  rwa [e] at this

end DSTriviality.Dom
