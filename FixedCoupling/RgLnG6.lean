import FixedCoupling.RgLnG5
/-!
Package S4a, **Lemma 9** of `laststep.md`, preparation: analytic dependence of `F_Y` on parameters, and Schwarz' lemma in `|Y|` variables on
a closed subspace of `C(K × polydisc, ℂ)`.
-/
open Finset Filter Topology
open scoped ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg

section anal
variable {α : Type*} [LinearOrder α] {G : SimpleGraph α}

lemma ln_Xi_anal {w : Finset α → ℂ → ℂ} {B : Set ℂ} (hw : ∀ Z, DifferentiableOn ℂ (w Z) B) (V : Finset α) :
    DifferentiableOn ℂ (fun ζ => ln_Xi G (fun Z => w Z ζ) V) B := by
  simp only [ln_Xi_eq, ext]
  exact DifferentiableOn.fun_sum fun Z _ => DifferentiableOn.fun_finsetProd fun Y _ => hw Y

/-- `F_Y` is analytic in every parameter in which the activities are. -/
theorem ln_F_anal {w : Finset α → ℂ → ℂ} {B : Set ℂ} (hw : ∀ Z, DifferentiableOn ℂ (w Z) B)
    (h0 : ∀ ζ ∈ B, ∀ V, ln_Xi G (fun Z => w Z ζ) V ≠ 0)
    (h1 : ∀ ζ ∈ B, ∀ V, ∀ b ∈ V, ln_Xi G (fun Z => w Z ζ) V / ln_Xi G (fun Z => w Z ζ) (V.erase b) ∈ Complex.slitPlane) (Y : Finset α) :
    DifferentiableOn ℂ (fun ζ => ln_F G (fun Z => w Z ζ) Y) B := by
  unfold ln_F ln_L
  refine DifferentiableOn.fun_sum fun V _ => (DifferentiableOn.fun_sum fun b hb => ?_).const_mul _
  refine DifferentiableOn.clog ((ln_Xi_anal hw _).div (ln_Xi_anal hw _) fun ζ hζ => h0 ζ hζ _) fun ζ hζ => ?_
  have e : V.filter (· < b) = (V.filter (· ≤ b)).erase b := by
    ext x; simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.2.ne, h.1, h.2.le⟩, fun h => ⟨h.2.1, lt_of_le_of_ne h.2.2 h.1⟩⟩
  rw [e]
  exact h1 ζ hζ _ b (mem_filter.2 ⟨hb, le_rfl⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
variable {D : ℕ} {p : Seminorm ℝ E} {U : Set E} {κ : ℝ} {m : Finset α → E → C(K, ℂ)}

/-- The ratios are within `1/2` of `1`. -/
theorem ln_ratio_half (H : ln_Act G D p U κ m) {χ : E} (hχ : χ ∈ U) (k : K) (V : Finset α) (b : α) (hb : b ∈ V) :
    ‖ln_Xi G (fun Z => m Z χ k) V / ln_Xi G (fun Z => m Z χ k) (V.erase b) - 1‖ ≤ κ := by
  obtain ⟨a, c, -, -, h1⟩ := ln_ratio H V.card V rfl b hb
  have h3 := (norm_enorm_le_T p (fun x => a x - 1) χ).trans (h1 χ hχ).2.2.1
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff H.k0] at h3
  have e3 := congrArg (fun f : C(K, ℂ) => f k) (h1 χ hχ).1
  simp only [ContinuousMap.mul_apply, ln_XiE_apply] at e3
  rw [e3, mul_div_cancel_right₀ _ (ln_Xi_ne H hχ k _)]
  exact ((a χ - 1).norm_coe_le_norm k).trans h3

lemma ln_ratio_slit (H : ln_Act G D p U κ m) {χ : E} (hχ : χ ∈ U) (k : K) (V : Finset α) (b : α) (hb : b ∈ V) :
    ln_Xi G (fun Z => m Z χ k) V / ln_Xi G (fun Z => m Z χ k) (V.erase b) ∈ Complex.slitPlane := by
  have h := ln_ratio_half H hχ k V b hb
  have := H.k1
  refine Complex.mem_slitPlane_of_norm_lt_one (z := ln_Xi G (fun Z => m Z χ k) V / ln_Xi G (fun Z => m Z χ k) (V.erase b) - 1) (by linarith) |> fun h => by simpa using h
end anal

section poly
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {α : Type*} [DecidableEq α]

/-- The closed disc of radius `R`. -/
noncomputable abbrev ln_Dc (R : ℝ) := Metric.closedBall (0 : ℂ) R

open Classical in
/-- The disc as the image of the plane. -/
noncomputable def ln_in (R : ℝ) (hR : 0 ≤ R) (ζ : ℂ) : ln_Dc R := if h : ‖ζ‖ ≤ R then ⟨ζ, by simpa using h⟩ else ⟨0, by simpa using hR⟩

lemma ln_in_val {R : ℝ} (hR : 0 ≤ R) {ζ : ℂ} (h : ‖ζ‖ ≤ R) : (ln_in R hR ζ : ℂ) = ζ := by simp [ln_in, h]
lemma ln_in_self {R : ℝ} (hR : 0 ≤ R) (z : ln_Dc R) : ln_in R hR (z : ℂ) = z := Subtype.ext (ln_in_val hR (mem_closedBall_zero_iff.1 z.2))

/-- Functions on `K × polydisc` that are analytic in `z_b` and vanish for `z_b = 0`, for every `b ∈ Y`. -/
def ln_S (K : Type*) [TopologicalSpace K] [CompactSpace K] {R : ℝ} (hR : 0 ≤ R) (Y : Finset α) : Submodule ℝ C(K × (α → ln_Dc R), ℂ) where
  carrier := {f | ∀ b ∈ Y, ∀ k z, f (k, Function.update z b (ln_in R hR 0)) = 0 ∧
    DifferentiableOn ℂ (fun ζ => f (k, Function.update z b (ln_in R hR ζ))) (Metric.ball 0 R)}
  zero_mem' := fun b _ k z => ⟨rfl, differentiableOn_const _⟩
  add_mem' := fun {f g} hf hg b hb k z => ⟨by simp [(hf b hb k z).1, (hg b hb k z).1], (hf b hb k z).2.add (hg b hb k z).2⟩
  smul_mem' := fun c f hf b hb k z => ⟨by simp [(hf b hb k z).1], (hf b hb k z).2.const_smul c⟩

lemma ln_S_closed {R : ℝ} (hR : 0 ≤ R) (Y : Finset α) : IsClosed (ln_S K hR Y : Set C(K × (α → ln_Dc R), ℂ)) := by
  refine isClosed_of_closure_subset fun f hf => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hf
  have h1 := ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim
  intro b hb k z
  constructor
  · have h2 := h1.tendsto_at (k, Function.update z b (ln_in R hR 0))
    refine tendsto_nhds_unique h2 ?_
    have : (fun n => u n (k, Function.update z b (ln_in R hR 0))) = fun _ => 0 := by funext n; exact (hu n b hb k z).1
    rw [this]; exact tendsto_const_nhds
  · have h2 : TendstoUniformlyOn (fun n ζ => u n (k, Function.update z b (ln_in R hR ζ))) (fun ζ => f (k, Function.update z b (ln_in R hR ζ))) atTop (Metric.ball 0 R) :=
      (h1.comp fun ζ => (k, Function.update z b (ln_in R hR ζ))).tendstoUniformlyOn
    exact h2.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun n => (hu n b hb k z).2) Metric.isOpen_ball

/-- **Schwarz' lemma** in the variables `z_b`, `b ∈ Y`. -/
theorem ln_schwarz {R : ℝ} (hR : 1 < R) (hR0 : 0 ≤ R) {Y : Finset α} {f : C(K × (α → ln_Dc R), ℂ)} (hf : f ∈ ln_S K hR0 Y) (k : K) :
    ∀ T ⊆ Y, ∀ z : α → ln_Dc R, (∀ b ∈ T, (z b : ℂ) = 1) → ‖f (k, z)‖ ≤ (R⁻¹) ^ T.card * ‖f‖ := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ z _; simpa using f.norm_coe_le_norm _
  | insert b T hb ih =>
    intro hT z hz
    have hbY := hT (mem_insert_self _ _)
    have hTY := (subset_insert b T).trans hT
    obtain ⟨h0, h1⟩ := hf b hbY k z
    set g : ℂ → ℂ := fun ζ => f (k, Function.update z b (ln_in R hR0 ζ)) with hg
    have hg0 : g 0 = 0 := h0
    have hz1 : g 1 = f (k, z) := by
      have : ln_in R hR0 1 = z b := by rw [← hz b (mem_insert_self _ _)]; exact ln_in_self hR0 _
      rw [hg]; simp only; rw [this, Function.update_eq_self]
    have h2 : Set.MapsTo g (Metric.ball 0 R) (Metric.closedBall (g 0) ((R⁻¹) ^ T.card * ‖f‖)) := fun ζ _ => by
      rw [hg0, mem_closedBall_zero_iff]
      refine ih hTY _ fun c hc => ?_
      rw [Function.update_of_ne (fun e => hb (by rw [← e]; exact hc))]
      exact hz c (mem_insert_of_mem hc)
    have h3 := Complex.dist_le_div_mul_dist_of_mapsTo_ball h1 h2 (show (1:ℂ) ∈ Metric.ball 0 R by simpa using hR)
    rw [hg0, hz1, dist_zero_right] at h3
    refine h3.trans (le_of_eq ?_)
    rw [card_insert_of_notMem hb, pow_succ]; simp; ring

/-- Evaluation at `z = 1`. -/
noncomputable def ln_one (K : Type*) [TopologicalSpace K] [CompactSpace K] (α : Type*) {R : ℝ} (hR : 1 < R) : C(K × (α → ln_Dc R), ℂ) →L[ℝ] C(K, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.comp ⟨fun k => (k, fun _ => ⟨1, by simpa using hR.le⟩), by fun_prop⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl } 1 fun f => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun k => f.norm_coe_le_norm _

lemma ln_one_apply {R : ℝ} (hR : 1 < R) (f : C(K × (α → ln_Dc R), ℂ)) (k : K) : ln_one K α hR f k = f (k, fun _ => ⟨1, by simpa using hR.le⟩) := rfl

lemma ln_one_le {R : ℝ} (hR : 1 < R) (hR0 : 0 ≤ R) (Y : Finset α) : ∀ f ∈ ln_S K hR0 Y, ‖ln_one K α hR f‖ ≤ (R⁻¹) ^ Y.card * ‖f‖ := fun f hf =>
  (ContinuousMap.norm_le _ (by positivity)).2 fun k => ln_schwarz hR hR0 hf k Y Subset.rfl _ fun _ _ => rfl

/-- `f ↦ ∏_{b ∈ Y} z_b f`. -/
noncomputable def ln_zf (K : Type*) [TopologicalSpace K] [CompactSpace K] {R : ℝ} (hR : 0 ≤ R) (Y : Finset α) : C(K, ℂ) →L[ℝ] C(K × (α → ln_Dc R), ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => (∏ b ∈ Y, (x.2 b : ℂ)) * f x.1, by fun_prop⟩
      map_add' := fun f g => by ext x; simp [mul_add]
      map_smul' := fun c f => by ext x; simp; ring } (R ^ Y.card) fun f => by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    change ‖(∏ b ∈ Y, (x.2 b : ℂ)) * f x.1‖ ≤ _
    rw [norm_mul, norm_prod]
    refine mul_le_mul ?_ (f.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
    refine (prod_le_prod₀ (g := fun _ => R) (fun b _ => norm_nonneg _) fun b _ => mem_closedBall_zero_iff.1 (x.2 b).2).trans (by simp)

omit [DecidableEq α] in
lemma ln_zf_apply {R : ℝ} (hR : 0 ≤ R) (Y : Finset α) (f : C(K, ℂ)) (x : K × (α → ln_Dc R)) : ln_zf K hR Y f x = (∏ b ∈ Y, (x.2 b : ℂ)) * f x.1 := rfl
lemma ln_zf_le {R : ℝ} (hR : 0 ≤ R) (Y : Finset α) (f : C(K, ℂ)) : ‖ln_zf K hR Y f‖ ≤ R ^ Y.card * ‖f‖ :=
  LinearMap.mkContinuous_norm_le' _ _ |> fun h => ((ln_zf K hR Y).le_opNorm f).trans (mul_le_mul_of_nonneg_right (h.trans (by simp [hR])) (norm_nonneg _))
end poly
end Rg
