import RealTime.WickSub

/-!
# Covariance, locality, continuity and clustering of the field operators
-/

open Filter Topology
open scoped ComplexConjugate InnerProductSpace Real

namespace RealTime.Wick

open DSTriviality.Mink

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : K → H} [CompleteSpace H] (F : Fock e)

/-! ### Covariance -/

section cov
variable {V : K →L[ℂ] K} (hV : ∀ x y, inner ℂ (V x) (V y) = inner ℂ x y)
include hV

lemma Gam_ph (ψ : K) {x y : fin e} (h : Gam e V (x : H) = y) : Gam e V (ph F ψ x : H) = ph F (V ψ) y := by
  have a : HasDerivAt (fun t => Gam e V (WG e ψ t (x : H))) (Gam e V (Complex.I • (ph F ψ x : H))) 0 := (((Gam e V).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) (ph_deriv F ψ x)
  have b : ∀ t, Gam e V (WG e ψ t (x : H)) = WG e (V ψ) t (y : H) := fun t => by
    have := congrArg (fun L : H →L[ℂ] H => L (x : H)) (Gam_Wey F hV ((t : ℂ) • Complex.I • ψ))
    have this : Gam e V (WG e ψ t (x : H)) = Wey e (V ((t : ℂ) • Complex.I • ψ)) (Gam e V (x : H)) := this
    rw [this, h, map_smul, map_smul]; rfl
  have c := (a.congr_of_eventuallyEq (Eventually.of_forall fun t => (b t).symm)).unique (ph_deriv F (V ψ) y)
  rw [map_smul] at c
  exact smul_right_injective H Complex.I_ne_zero c

lemma Gam_prK (L : List K) : Gam e V (prK F L (vac e) : H) = prK F (L.map V) (vac e) := by
  induction L with
  | nil => change Gam e V (e 0) = e 0; rw [Gam_e F hV, map_zero]
  | cons ψ L ih =>
    have a : ∀ (ψ : K) L, prK F (ψ :: L) (vac e) = ph F ψ (prK F L (vac e)) := fun ψ L => by simp [prK]
    rw [List.map_cons, a, a]
    exact Gam_ph F hV ψ ih

variable {T : Type*} {w : T → K}

lemma Gam_list {l l' : List T} (h : List.Forall₂ (fun f f' => V (w f) = w f') l l') : Gam e V (prK F (l.map w) (vac e) : H) = prK F (l'.map w) (vac e) := by
  rw [Gam_prK F hV, List.map_map]
  congr 3
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, Function.comp_apply, a, ih]

/-- Invariance of the domain. -/
lemma Gam_dom (m : ∀ f, ∃ f', V (w f) = w f') {x : H} (hx : x ∈ dom F w) : Gam e V x ∈ dom F w := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    choose t ht using m
    have : List.Forall₂ (fun f f' => V (w f) = w f') l (l.map t) := by
      induction l with
      | nil => exact List.Forall₂.nil
      | cons a l ih => exact List.Forall₂.cons (ht a) ih
    change Gam e V (prK F (l.map w) (vac e) : H) ∈ _
    rw [Gam_list F hV this]
    exact Submodule.subset_span ⟨l.map t, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- **Covariance of the field operators.** -/
lemma Gam_fld {f f' : T} (h : V (w f) = w f') {x y : dom F w} (hxy : Gam e V (x : H) = y) : Gam e V (fld F w f x : H) = fld F w f' y := by
  have := Gam_ph F hV (w f) (x := inc F w x) (y := inc F w y) hxy
  rw [h] at this; exact this

/-- **Invariance of the Wightman functions.** -/
lemma wm_inv {l l' : List T} (h : List.Forall₂ (fun f f' => V (w f) = w f') l l') : wightman (fld F w) (vcD F w) l = wightman (fld F w) (vcD F w) l' := by
  rw [wm_eq, wm_eq, ← Gam_list F hV h]
  have v : (vac e : H) = Gam e V (vac e : H) := by change e 0 = Gam e V (e 0); rw [Gam_e F hV, map_zero]
  conv_rhs => rw [v]
  exact (Gam_iso F hV _ _).symm

end cov

/-! ### Clustering -/

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma closed_lim {Y : Type*} {l : Filter Y} {f : Y → H → ℂ} {C : ℝ} (hf : ∀ y x x', ‖f y x - f y x'‖ ≤ C * ‖x - x'‖) : IsClosed {x | Tendsto (fun y => f y x) l (𝓝 0)} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have C0 : 0 < |C| + 1 := by positivity
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hx (ε / (2 * (|C| + 1))) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 hz (ε / 2) (by positivity)] with y hy
  rw [dist_zero_right] at hy ⊢
  rw [dist_eq_norm] at hd
  have a := hf y x z
  have b := norm_sub_norm_le (f y x) (f y z)
  have c : C * ‖x - z‖ ≤ (|C| + 1) * (ε / (2 * (|C| + 1))) := mul_le_mul (by linarith [le_abs_self C]) hd.le (norm_nonneg _) C0.le
  have d : (|C| + 1) * (ε / (2 * (|C| + 1))) = ε / 2 := by field_simp
  linarith

include F in
/-- If the matrix elements of a family of isometries of `K` tend to zero, then the second quantised operators converge weakly to the projection on the vacuum. -/
theorem cluster {Y : Type*} {l : Filter Y} {V : Y → K →L[ℂ] K} (hV : ∀ y x x', inner ℂ (V y x) (V y x') = inner ℂ x x') (d : ∀ χ φ, Tendsto (fun y => inner ℂ χ (V y φ)) l (𝓝 0)) (x z : H) :
    Tendsto (fun y => inner ℂ x (Gam e (V y) z)) l (𝓝 (inner ℂ x (e 0) * inner ℂ (e 0) z)) := by
  have n0 : ‖e 0‖ = 1 := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) (e 0)
    rw [F.ip] at this
    have k : ‖e 0‖ ^ 2 = 1 := by rw [← this]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 k
  suffices Tendsto (fun y => inner ℂ x (Gam e (V y) z) - inner ℂ x (e 0) * inner ℂ (e 0) z) l (𝓝 0) by
    simpa using this.add_const (inner ℂ x (e 0) * inner ℂ (e 0) z)
  have bd : ∀ (y : Y) (x z : H), ‖inner ℂ x (Gam e (V y) z) - inner ℂ x (e 0) * inner ℂ (e 0) z‖ ≤ 2 * (‖x‖ * ‖z‖) := fun y x z => by
    have a := (norm_inner_le_norm (𝕜 := ℂ) x (Gam e (V y) z)).trans (mul_le_mul_of_nonneg_left (Gam_le F (hV y) z) (norm_nonneg _))
    have b1 := norm_inner_le_norm (𝕜 := ℂ) x (e 0)
    have b2 := norm_inner_le_norm (𝕜 := ℂ) (e 0) z
    rw [n0, mul_one] at b1; rw [n0, one_mul] at b2
    have b := mul_le_mul b1 b2 (norm_nonneg _) (norm_nonneg _)
    rw [← norm_mul] at b
    linarith [norm_sub_le (inner ℂ x (Gam e (V y) z)) (inner ℂ x (e 0) * inner ℂ (e 0) z)]
  have s1 : ∀ χ z, Tendsto (fun y => inner ℂ (e χ) (Gam e (V y) z) - inner ℂ (e χ) (e 0) * inner ℂ (e 0) z) l (𝓝 0) := fun χ => by
    have cl := closed_lim (l := l) (f := fun y z => inner ℂ (e χ) (Gam e (V y) z) - inner ℂ (e χ) (e 0) * inner ℂ (e 0) z) (C := 2 * ‖e χ‖) fun y z z' => by
      have := bd y (e χ) (z - z')
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
      congr 1; simp only [map_sub, inner_sub_right]; ring
    intro z
    have hz : z ∈ closure (Submodule.span ℂ (Set.range e) : Set H) := F.dense z
    refine closure_minimal (fun z hz => ?_) cl hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨φ, rfl⟩ := hz
      simp only [Set.mem_ofPred_eq, Gam_e F (hV _), F.ip, inner_zero_left, inner_zero_right, Complex.exp_zero, mul_one]
      have := ((Complex.continuous_exp.tendsto 0).comp (d χ φ)).sub_const 1
      simpa using this
    | zero => simpa using tendsto_const_nhds
    | add a b _ _ ha hb =>
      refine (by simpa using Tendsto.add ha hb : Tendsto _ _ _).congr fun y => ?_
      simp only [map_add, inner_add_right]; ring
    | smul c a _ ha =>
      refine (by simpa using Tendsto.const_mul c ha : Tendsto _ _ _).congr fun y => ?_
      simp only [map_smul, inner_smul_right]; ring
  have cl := closed_lim (l := l) (f := fun y x => inner ℂ x (Gam e (V y) z) - inner ℂ x (e 0) * inner ℂ (e 0) z) (C := 2 * ‖z‖) fun y x x' => by
    have := bd y (x - x') z
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
    congr 1; simp only [inner_sub_left]; ring
  have hx : x ∈ closure (Submodule.span ℂ (Set.range e) : Set H) := F.dense x
  refine closure_minimal (fun x hx => ?_) cl hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨χ, rfl⟩ := hx; exact s1 χ z
  | zero => simpa using tendsto_const_nhds
  | add a b _ _ ha hb =>
    refine (by simpa using Tendsto.add ha hb : Tendsto _ _ _).congr fun y => ?_
    simp only [inner_add_left]; ring
  | smul c a _ ha =>
    refine (by simpa using Tendsto.const_mul (conj c) ha : Tendsto _ _ _).congr fun y => ?_
    simp only [inner_smul_left]; ring

/-- **Clustering of the Wightman functions.** -/
theorem wm_cluster {T : Type*} {w : T → K} {Y : Type*} {L : Filter Y} {V : Y → K →L[ℂ] K} (hV : ∀ y x x', inner ℂ (V y x) (V y x') = inner ℂ x x') (d : ∀ χ φ, Tendsto (fun y => inner ℂ χ (V y φ)) L (𝓝 0))
    (l m : List T) {m' : Y → List T} (hm : ∀ y, List.Forall₂ (fun f f' => V y (w f) = w f') m (m' y)) :
    Tendsto (fun y => wightman (fld F w) (vcD F w) (l ++ m' y)) L (𝓝 (wightman (fld F w) (vcD F w) l * wightman (fld F w) (vcD F w) m)) := by
  have a : ∀ y, wightman (fld F w) (vcD F w) (l ++ m' y) = inner ℂ (prK F (l.map w).reverse (vac e) : H) (Gam e (V y) (prK F (m.map w) (vac e) : H)) := fun y => by
    rw [Gam_list F (hV y) (hm y), prK_symm, List.reverse_reverse, wm_eq, List.map_append]; simp [prK]
  simp only [a]
  have b := cluster F hV d (prK F (l.map w).reverse (vac e) : H) (prK F (m.map w) (vac e) : H)
  have c : inner ℂ (prK F (l.map w).reverse (vac e) : H) (e 0) = inner ℂ (vac e : H) (prK F (l.map w) (vac e) : H) := by
    have := prK_symm F (l.map w).reverse (vac e) (vac e)
    rw [List.reverse_reverse] at this; exact this
  rw [c] at b
  rw [wm_eq, wm_eq]; exact b

/-! ### Locality, field equation, continuity -/

section
variable {T : Type*} {w : T → K}

lemma fld_zero {h : T} (z : w h = 0) : fld F w h = 0 := LinearMap.ext fun x => Subtype.ext (by
  change (ph F (w h) (inc F w x) : H) = 0
  have := ph_smul F 0 (0 : K)
  rw [Complex.ofReal_zero, zero_smul, zero_smul] at this
  rw [z, this]; rfl)

lemma fld_comm {f g : T} (z : (inner ℂ (w f) (w g)).im = 0) : fld F w f * fld F w g = fld F w g * fld F w f := LinearMap.ext fun x => Subtype.ext (by
  have := congrArg (fun L : Module.End ℂ (fin e) => (L (inc F w x) : H)) (ph_comm F (w f) (w g))
  simp only [z, Complex.ofReal_zero, mul_zero, zero_smul, LinearMap.zero_apply, ZeroMemClass.coe_zero, LinearMap.sub_apply, Submodule.coe_sub] at this
  exact sub_eq_zero.1 this)

/-- For a fixed vector `x` the vectors `φ(ψ)x` depend continuously on `ψ`. -/
lemma ph_bound {x : H} (hx : x ∈ dom F w) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : K) (hx' : x ∈ fin e), ‖(ph F ψ ⟨x, hx'⟩ : H)‖ ≤ C * ‖ψ‖ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    set L := l.map w
    set P := (L.map fun ψ => ‖ψ‖).prod
    have P0 : 0 ≤ P := List.prod_nonneg (by simp)
    set A := √((2 * (L.length + 1)).factorial : ℝ)
    refine ⟨√A * P, by positivity, fun ψ hx' => ?_⟩
    have a := prK_norm F (ψ :: L)
    have b : prK F (ψ :: L) (vac e) = ph F ψ (prK F L (vac e)) := by simp [prK]
    rw [b, List.length_cons, List.map_cons, List.prod_cons] at a
    refine le_of_sq_le_sq (a.trans (le_of_eq ?_)) (by positivity)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; ring
  | zero => exact ⟨0, le_rfl, fun ψ _ => by rw [show (⟨0, _⟩ : fin e) = 0 from rfl]; simp⟩
  | add a b ha hb iha ihb =>
    obtain ⟨A, A0, hA⟩ := iha; obtain ⟨B, B0, hB⟩ := ihb
    refine ⟨A + B, by positivity, fun ψ _ => ?_⟩
    have h1 := hA ψ (dom_le F w ha)
    have h2 := hB ψ (dom_le F w hb)
    have := congrArg Subtype.val (map_add (ph F ψ) ⟨a, dom_le F w ha⟩ ⟨b, dom_le F w hb⟩)
    have this : (ph F ψ ⟨a + b, _⟩ : H) = ph F ψ ⟨a, dom_le F w ha⟩ + ph F ψ ⟨b, dom_le F w hb⟩ := this
    rw [this]
    refine (norm_add_le _ _).trans ?_
    linarith
  | smul c a ha iha =>
    obtain ⟨A, A0, hA⟩ := iha
    refine ⟨‖c‖ * A, by positivity, fun ψ _ => ?_⟩
    have := congrArg Subtype.val (map_smul (ph F ψ) c ⟨a, dom_le F w ha⟩)
    have this : (ph F ψ ⟨c • a, _⟩ : H) = c • (ph F ψ ⟨a, dom_le F w ha⟩ : H) := this
    rw [this, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA ψ _) (norm_nonneg _)

lemma ph_cont (x : dom F w) : Continuous fun ψ => (ph F ψ (inc F w x) : H) := by
  obtain ⟨C, C0, hC⟩ := ph_bound F x.2
  refine continuous_iff_continuousAt.2 fun ψ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have a : ∀ χ, ‖(ph F χ (inc F w x) : H) - ph F ψ (inc F w x)‖ ≤ C * ‖χ - ψ‖ := fun χ => by
    have := hC (χ - ψ) (inc F w x).2
    have k : ph F χ = ph F (χ - ψ) + ph F ψ := by rw [← ph_add, sub_add_cancel]
    rw [k, LinearMap.add_apply, Submodule.coe_add, add_sub_cancel_right]; exact this
  refine squeeze_zero (fun _ => norm_nonneg _) a ?_
  have : Continuous fun χ => C * ‖χ - ψ‖ := by fun_prop
  simpa using this.tendsto ψ

/-- **The fields are continuous in the test function**, on every vector of the domain. -/
lemma fld_cont [TopologicalSpace T] (hw : Continuous w) (x : dom F w) : Continuous fun h => (fld F w h x : H) := (ph_cont F x).comp hw

end

end RealTime.Wick
