import DSTriviality.DomGauss
import DSTriviality.ReflPos
import RealTime.AdsTForm

/-!
# The two-point function of a state on a part of the lattice

For a limit `σ` of finite-volume Gibbs states with couplings `k` on a set `D` of sites (spins outside `D` are zero, and `k x x` may be negative but is bounded below), the function
`S x y = ∫ φ_x φ_y dσ` is nonnegative, has the symmetries of `k` that preserve `D`, and is reflection positive for the reflections that `k` allows (`two_pt`).
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal
open DSTriviality DSTriviality.Dom DSTriviality.Flat
open DSTriviality.Current (Z4)
open DSTriviality.Phi4 (Cfg ext ext_in ext_out loc_lin)
open DSTriviality.Spin (Law G gV gV_mono gV_nonneg Mirror rp_vol ev ev_equiv)

namespace RealTime.AdsT

open Classical in
/-- The couplings with a constant added on the diagonal, and zero outside `D`. -/
noncomputable def pad (k : Z4 → Z4 → ℝ) (D : Z4 → Prop) (U : ℝ) (x y : Z4) : ℝ := if D x ∧ D y then k x y + (if x = y then U else 0) else 0

variable {ρ : Measure ℝ} {J : ℝ≥0} {k : Z4 → Z4 → ℝ} {D : Z4 → Prop}

lemma gV_perm (hρ : Law ρ) {K : Z4 → Z4 → ℝ} (σ : Z4 ≃ Z4) (h : ∀ x y, K (σ x) (σ y) = K x y) (V : Finset Z4) (x y : Z4) : gV ρ K (V.map σ.toEmbedding) (σ x) (σ y) = gV ρ K V x y := by
  have m : ∀ x, σ x ∈ V.map σ.toEmbedding ↔ x ∈ V := fun x => by simp
  unfold gV
  by_cases hx : x ∈ V ∧ y ∈ V
  · have hw : σ x ∈ V.map σ.toEmbedding ∧ σ y ∈ V.map σ.toEmbedding := ⟨(m x).2 hx.1, (m y).2 hx.2⟩
    rw [dite_eq_left hx, dite_eq_left hw]
    let e : V ≃ V.map σ.toEmbedding := ⟨fun z => ⟨σ z, (m z).2 z.2⟩, fun z => ⟨σ.symm z, (m _).1 (by rw [σ.apply_symm_apply]; exact z.2)⟩, fun z => by simp, fun z => by simp⟩
    have := ev_equiv hρ e (fun a b => K a b) fun φ => φ ⟨x, hx.1⟩ * φ ⟨y, hx.2⟩
    refine this.trans ?_
    unfold G
    congr 1
    ext a b
    exact h a b
  · rw [dite_eq_right hx, dite_eq_right fun k => hx ⟨(m x).1 k.1, (m y).1 k.2⟩]

theorem two_pt (N : Nice ρ) (H : Below J k D) {M : ℝ} (hM : Bdd ρ J M) {U : ℝ} (U0 : 0 ≤ U) (hU : ∀ x, D x → -U ≤ k x x) {σ : ProbabilityMeasure Cfg} (hσ : IsLim N.law k D σ) :
    TwoPt D k fun x y => ∫ φ, φ x * φ y ∂(σ : Measure Cfg) := by
  classical
  obtain ⟨ρ', hρ, -, -, sh⟩ := N.shift U U0
  obtain ⟨V, hV, l⟩ := hσ
  set K := pad k D U with hK
  have K0 : ∀ x y, 0 ≤ K x y := fun x y => by
    unfold K pad
    split_ifs with h e
    · subst e; linarith [hU x h.1]
    · rw [add_zero]; exact H.off x y h.1 h.2 e
    · exact le_rfl
  have Ks : ∀ x y, K x y = K y x := fun x y => by
    unfold K pad
    by_cases h : D x ∧ D y
    · rw [ite_eq_left h, ite_eq_left h.symm, H.symm x y h.1 h.2]; simp only [eq_comm]
    · rw [ite_eq_right h, ite_eq_right fun q => h q.symm]
  set S : Z4 → Z4 → ℝ := fun x y => ∫ φ, φ x * φ y ∂(σ : Measure Cfg) with hS
  -- finite volume
  have fin : ∀ W : Finset Z4, (∀ x ∈ W, D x) → ∀ x ∈ W, ∀ y ∈ W, ∫ φ, φ x * φ y ∂(law N.law k W : Measure Cfg) = gV ρ' K W x y := fun W hW x hx y hy => by
    rw [law_ev N.law W (by fun_prop : Measurable fun φ : Cfg => φ x * φ y), sh _ (by
      have := Phi4.ext_meas W
      have m1 := (measurable_pi_apply x).comp this
      have m2 := (measurable_pi_apply y).comp this
      exact m1.mul m2)]
    unfold gV
    rw [dite_eq_left ⟨hx, hy⟩]
    unfold G
    have e : (res k W + U • (1 : Matrix W W ℝ)) = fun a b : W => K a b := by
      ext a b
      change k a b + U * (1 : Matrix W W ℝ) a b = K a b
      unfold K pad
      rw [ite_eq_left ⟨hW a a.2, hW b b.2⟩, Matrix.one_apply]
      simp only [Subtype.ext_iff]; split_ifs <;> simp
    rw [e]
    congr 1
    ext φ
    exact congrArg₂ (· * ·) (ext_in φ ⟨x, hx⟩) (ext_in φ ⟨y, hy⟩)
  have lim : ∀ x y, D x → D y → Tendsto (fun i => gV ρ' K (V i) x y) atTop (𝓝 (S x y)) := fun x y hx hy => by
    have t := (lim_loc N H hM hV l (s := {x, y}) (F := fun φ => φ x * φ y) ?_).2
    · refine t.congr' ?_
      filter_upwards [hV.2 x hx, hV.2 y hy] with i h1 h2
      exact fin (V i) (hV.1 i) x h1 y h2
    · have a := loc_lin {x, y} fun z => if z = x then 1 else 0
      have b := loc_lin {x, y} fun z => if z = y then 1 else 0
      have := a.mul b
      simpa using this
  have up : ∀ W : Finset Z4, (∀ x ∈ W, D x) → ∀ x y, D x → D y → gV ρ' K W x y ≤ S x y := fun W hW x y hx hy => by
    refine ge_of_tendsto (lim x y hx hy) ?_
    filter_upwards [hV.sub hW] with i hi
    exact gV_mono hρ K0 hi x y
  refine ⟨fun x y hx hy => ge_of_tendsto' (lim x y hx hy) fun i => gV_nonneg hρ K0 _ x y, fun e eD ek x y hx hy => ?_, fun θ N' inv θD Ki dis fix cross ι _ x hD hx c => ?_⟩
  · -- symmetries
    have le : ∀ e : Z4 ≃ Z4, (∀ x, D (e x) ↔ D x) → (∀ x y, k (e x) (e y) = k x y) → ∀ x y, D x → D y → S x y ≤ S (e x) (e y) := fun e eD ek x y hx hy => by
      refine le_of_tendsto' (lim x y hx hy) fun i => ?_
      rw [← gV_perm hρ e (fun a b => ?_) (V i) x y]
      · refine up _ (fun z hz => ?_) _ _ ((eD x).2 hx) ((eD y).2 hy)
        obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
        exact (eD w).2 (hV.1 i w hw)
      · unfold K pad; simp only [eD, ek, e.injective.eq_iff]
    refine le_antisymm ?_ (le e eD ek x y hx hy)
    have := le e.symm (fun z => by rw [← eD, e.apply_symm_apply]) (fun a b => by rw [← ek, e.apply_symm_apply, e.apply_symm_apply]) (e x) (e y) ((eD x).2 hx) ((eD y).2 hy)
    rwa [e.symm_apply_apply, e.symm_apply_apply] at this
  · -- reflection positivity
    have θD' : ∀ x, D (θ x) ↔ D x := fun x => ⟨fun h => by have := θD _ h; rwa [inv] at this, θD x⟩
    have inj : Function.Injective θ := fun a b h => by rw [← inv a, h, inv]
    have Mi : Mirror K θ N' := ⟨inv, dis, fix, K0, Ks, fun x y => by unfold K pad; simp only [θD', Ki, inj.eq_iff], fun x y a b ne => by
      unfold K pad
      have : x ≠ θ y := fun h => dis y b (h ▸ a)
      rw [cross x y a b ne, ite_eq_right this, add_zero, ite_self]⟩
    let W : ℕ → Finset Z4 := fun i => V i ∪ (V i).image θ
    have WD : ∀ i, ∀ x ∈ W i, D x := fun i x hx => by
      rcases mem_union.1 hx with h | h
      · exact hV.1 i x h
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 h; exact θD _ (hV.1 i z hz)
    have L : ∀ x y, D x → D y → Tendsto (fun i => gV ρ' K (W i) x y) atTop (𝓝 (S x y)) := fun x y hx hy =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le (lim x y hx hy) tendsto_const_nhds (fun i => gV_mono hρ K0 subset_union_left x y) fun i => up _ (WD i) x y hx hy
    refine ge_of_tendsto (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => (L (x a) (θ (x b)) (hD a) (θD _ (hD b))).const_mul (c a * c b)) ?_
    filter_upwards [hV.sub (s := univ.image x) fun z hz => by obtain ⟨a, -, rfl⟩ := mem_image.1 hz; exact hD a] with i hi
    refine rp_vol hρ Mi (fun y hy => ?_) x (fun a => mem_union_left _ (hi (mem_image_of_mem _ (mem_univ a)))) hx c
    rcases mem_union.1 hy with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    · obtain ⟨z, hz, rfl⟩ := mem_image.1 h
      rw [inv]; exact mem_union_left _ hz

end RealTime.AdsT
