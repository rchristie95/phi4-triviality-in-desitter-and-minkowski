import FixedCoupling.RgLnG8
/-!
Package S4a, **Application** of Lemmas 8, 9 and the gas part of Lemma 15 of `laststep.md`. The activities are polynomials in two complex parameters
`t`, `t'` with coefficients `a (i, j) Y : E → ℂ`; the hypothesis is `∑_{Y ∋ b} (2^{D+1} R)^{|Y|} ∑_{i,j} ρ^i σ^j ‖a (i, j) Y‖_{T(χ)} ≤ κ ≤ 1/2`.
One parameter: take `j = 0` only, `t' = 0`, `σ = 1`.
-/
open Finset Filter Topology MeasureTheory
open scoped ContDiff Nat Real
local notation "ℝ≥0∞" => ENNReal
namespace Rg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma ln_T_congrU {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set E} (hU : IsOpen U) (p : Seminorm ℝ E) {F F' : E → A}
    (h : ∀ x ∈ U, F x = F' x) {χ : E} (hχ : χ ∈ U) : norm_T p F χ = norm_T p F' χ :=
  ln_T_congr p (by filter_upwards [hU.mem_nhds hχ] with x hx using h x hx)
variable {α : Type*} [LinearOrder α] {G : SimpleGraph α}

/-- The hypotheses. -/
structure ln_Act2 (G : SimpleGraph α) (D : ℕ) (p : Seminorm ℝ E) (U : Set E) (κ R ρ σ : ℝ) (I : Finset (ℕ × ℕ)) (a : ℕ × ℕ → Finset α → E → ℂ) : Prop where
  op : IsOpen U
  deg : ∀ b, ∃ s : Finset α, s.card ≤ D ∧ ∀ c, G.Adj b c → c ∈ s
  sm : ∀ x Y, ContDiffOn ℝ ∞ (a x Y) U
  k0 : 0 ≤ κ
  k1 : κ ≤ 1/2
  hR : 1 < R
  hρ : 0 < ρ
  hσ : 0 < σ
  sum : ∀ χ ∈ U, ∀ (V : Finset α) (b : α), ∑ Y ∈ ln_thr G b V, ENNReal.ofReal (2 ^ (D + 1) * R) ^ Y.card *
    ∑ x ∈ I, ENNReal.ofReal (ρ ^ x.1 * σ ^ x.2) * norm_T p (a x Y) χ ≤ ENNReal.ofReal κ

/-- The activity at `(t, t')`. -/
noncomputable def ln_mt (I : Finset (ℕ × ℕ)) (a : ℕ × ℕ → Finset α → E → ℂ) (t t' : ℂ) (Y : Finset α) (χ : E) : ℂ := ∑ x ∈ I, t ^ x.1 * t' ^ x.2 * a x Y χ
/-- The cluster function `F_Y(t, t')`. -/
noncomputable def ln_Ft (G : SimpleGraph α) (I : Finset (ℕ × ℕ)) (a : ℕ × ℕ → Finset α → E → ℂ) (Y : Finset α) (t t' : ℂ) (χ : E) : ℂ :=
  ln_F G (fun Z => ln_mt I a t t' Z χ) Y
/-- `[t^i] F_Y(t, t')`. -/
noncomputable def ln_c1 (G : SimpleGraph α) (I : Finset (ℕ × ℕ)) (a : ℕ × ℕ → Finset α → E → ℂ) (Y : Finset α) (i : ℕ) (t' : ℂ) (χ : E) : ℂ :=
  (i ! : ℂ)⁻¹ * iteratedDeriv i (fun t => ln_Ft G I a Y t t' χ) 0
/-- `[t^i t'^j] F_Y(t, t')`. -/
noncomputable def ln_c2 (G : SimpleGraph α) (I : Finset (ℕ × ℕ)) (a : ℕ × ℕ → Finset α → E → ℂ) (Y : Finset α) (i j : ℕ) (χ : E) : ℂ :=
  (j ! : ℂ)⁻¹ * iteratedDeriv j (fun t' => ln_c1 G I a Y i t' χ) 0

variable {D : ℕ} {p : Seminorm ℝ E} {U : Set E} {κ R ρ σ : ℝ} {I : Finset (ℕ × ℕ)} {a : ℕ × ℕ → Finset α → E → ℂ}

/-- `z ↦ t^i t'^j z`. -/
noncomputable def ln_mo (hρ : 0 < ρ) (hσ : 0 < σ) (x : ℕ × ℕ) : ℂ →L[ℝ] C((Unit × ln_Dc σ) × ln_Dc ρ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun z => ⟨fun k => (k.2 : ℂ) ^ x.1 * (k.1.2 : ℂ) ^ x.2 * z, by fun_prop⟩
      map_add' := fun z w => by ext k; exact mul_add _ _ _
      map_smul' := fun c z => by ext k; exact mul_smul_comm c _ _ } (ρ ^ x.1 * σ ^ x.2) fun z => by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun k => ?_
    change ‖(k.2 : ℂ) ^ x.1 * (k.1.2 : ℂ) ^ x.2 * z‖ ≤ _
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    gcongr
    · exact mem_closedBall_zero_iff.1 k.2.2
    · exact mem_closedBall_zero_iff.1 k.1.2.2

lemma ln_mo_le (hρ : 0 < ρ) (hσ : 0 < σ) (x : ℕ × ℕ) (z : ℂ) : ‖ln_mo hρ hσ x z‖ ≤ (ρ ^ x.1 * σ ^ x.2) * ‖z‖ :=
  ((ln_mo hρ hσ x).le_opNorm z).trans (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg _))

/-- The activities with the parameters as variables. -/
noncomputable def ln_mm (hρ : 0 < ρ) (hσ : 0 < σ) (I : Finset (ℕ × ℕ)) (a : ℕ × ℕ → Finset α → E → ℂ) (Y : Finset α) (χ : E) :
    C((Unit × ln_Dc σ) × ln_Dc ρ, ℂ) := ∑ x ∈ I, ln_mo hρ hσ x (a x Y χ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [LinearOrder α] in
lemma ln_mm_apply (hρ : 0 < ρ) (hσ : 0 < σ) (Y : Finset α) (χ : E) (k : (Unit × ln_Dc σ) × ln_Dc ρ) :
    ln_mm hρ hσ I a Y χ k = ln_mt I a k.2 k.1.2 Y χ := by
  rw [ln_mm, ContinuousMap.sum_apply]; rfl

lemma ln_act2_R (H : ln_Act2 G D p U κ R ρ σ I a) : ln_ActR G D p U κ R (ln_mm H.hρ H.hσ I a) where
  op := H.op
  deg := H.deg
  sm := fun Y => ContDiffOn.sum fun x _ => (ln_mo H.hρ H.hσ x).contDiff.comp_contDiffOn (H.sm x Y)
  k0 := H.k0
  k1 := H.k1
  hR := H.hR
  sum := fun χ hχ V b => by
    refine (sum_le_sum fun Y _ => mul_le_mul_right ?_ _).trans (H.sum χ hχ V b)
    have := H.hρ; have := H.hσ
    refine (ln_T_sum H.op p hχ _ fun x _ => (ln_mo H.hρ H.hσ x).contDiff.comp_contDiffOn (H.sm x Y)).trans (sum_le_sum fun x _ => ?_)
    exact ln_T_lin H.op p hχ ⊤ (by simp) (ln_mo H.hρ H.hσ x) (by positivity) (fun f _ => ln_mo_le _ _ x f) (H.sm x Y) fun _ _ => trivial

/-- Evaluation at a point. -/
noncomputable def ln_pe {X : Type*} [TopologicalSpace X] [CompactSpace X] (k : X) : C(X, ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous { toFun := fun f => f k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1 fun f => by
    rw [one_mul]; exact f.norm_coe_le_norm k
lemma ln_pe_apply {X : Type*} [TopologicalSpace X] [CompactSpace X] (k : X) (f : C(X, ℂ)) : ln_pe k f = f k := rfl

/-- The cluster functions with the parameters as variables: value, bound, analyticity in both variables. -/
theorem ln_core (H : ln_Act2 G D p U κ R ρ σ I a) (Y : Finset α) : ∃ Φ : E → C((Unit × ln_Dc σ) × ln_Dc ρ, ℂ), ContDiffOn ℝ ∞ Φ U ∧ ∀ χ ∈ U,
    (∀ k, Φ χ k = ln_Ft G I a Y k.2 k.1.2 χ) ∧ norm_T p Φ χ ≤ ENNReal.ofReal (4 / R) ^ Y.card ∧ Φ χ ∈ ln_An (Unit × ln_Dc σ) H.hρ.le ∧
    ∀ z : ln_Dc ρ, DifferentiableOn ℂ (fun ζ => Φ χ (((), ln_in σ H.hσ.le ζ), z)) (Metric.ball 0 σ) := by
  haveI : Nonempty (ln_Dc ρ) := ⟨⟨0, by simpa using H.hρ.le⟩⟩
  haveI : Nonempty (ln_Dc σ) := ⟨⟨0, by simpa using H.hσ.le⟩⟩
  have HR := ln_act2_R H
  have HA := ln_actR_one HR
  obtain ⟨Φ, hΦ⟩ := ln_gas_dec HR
  refine ⟨Φ Y, (hΦ Y).1, fun χ hχ => ⟨fun k => ?_, ((hΦ Y).2 χ hχ).2, fun k => ?_, fun z => ?_⟩⟩
  · rw [((hΦ Y).2 χ hχ).1]; simp only [ln_mm_apply]; rfl
  · simp only [((hΦ Y).2 χ hχ).1]
    refine ln_F_anal (w := fun Z ζ => ln_mm H.hρ H.hσ I a Z χ (k, ln_in ρ H.hρ.le ζ)) (fun Z => ?_)
        (fun ζ _ V => ln_Xi_ne HA hχ _ V) (fun ζ _ V b' hb' => ln_ratio_slit HA hχ _ V b' hb') Y
    simp only [ln_mm_apply, ln_mt]
    refine DifferentiableOn.fun_sum fun x _ => ((DifferentiableOn.pow ?_ _).mul (differentiableOn_const _)).mul (differentiableOn_const _)
    exact differentiableOn_id.congr fun ζ hζ => ln_in_val H.hρ.le (by simpa using (Metric.mem_ball.1 hζ).le)
  · simp only [((hΦ Y).2 χ hχ).1]
    refine ln_F_anal (w := fun Z ζ => ln_mm H.hρ H.hσ I a Z χ (((), ln_in σ H.hσ.le ζ), z)) (fun Z => ?_)
        (fun ζ _ V => ln_Xi_ne HA hχ _ V) (fun ζ _ V b' hb' => ln_ratio_slit HA hχ _ V b' hb') Y
    simp only [ln_mm_apply, ln_mt]
    refine DifferentiableOn.fun_sum fun x _ => ((differentiableOn_const _).mul (DifferentiableOn.pow ?_ _)).mul (differentiableOn_const _)
    exact differentiableOn_id.congr fun ζ hζ => ln_in_val H.hσ.le (by simpa using (Metric.mem_ball.1 hζ).le)

/-- `Ξ` does not vanish and is the exponential of the sum of the clusters. -/
theorem ln_app_exp (H : ln_Act2 G D p U κ R ρ σ I a) {χ : E} (hχ : χ ∈ U) {t t' : ℂ} (ht : ‖t‖ ≤ ρ) (ht' : ‖t'‖ ≤ σ) (V : Finset α) :
    ln_Xi G (fun Z => ln_mt I a t t' Z χ) V = Complex.exp (∑ Y ∈ V.powerset, ln_Ft G I a Y t t' χ) := by
  haveI : Nonempty (ln_Dc ρ) := ⟨⟨0, by simpa using H.hρ.le⟩⟩
  haveI : Nonempty (ln_Dc σ) := ⟨⟨0, by simpa using H.hσ.le⟩⟩
  have h := fun V' => ln_Xi_ne (ln_actR_one (ln_act2_R H)) hχ (((), ⟨t', by simpa using ht'⟩), ⟨t, by simpa using ht⟩) V'
  simp only [ln_mm_apply] at h
  exact ln_exp_F fun V' _ => h V'

/-- **Values.** -/
theorem ln_app_val (H : ln_Act2 G D p U κ R ρ σ I a) (Y : Finset α) {t t' : ℂ} (ht : ‖t‖ ≤ ρ) (ht' : ‖t'‖ ≤ σ) :
    ContDiffOn ℝ ∞ (ln_Ft G I a Y t t') U ∧ ∀ χ ∈ U, norm_T p (ln_Ft G I a Y t t') χ ≤ ENNReal.ofReal (4 / R) ^ Y.card := by
  obtain ⟨Φ, h1, h2⟩ := ln_core H Y
  set T := ln_pe (X := (Unit × ln_Dc σ) × ln_Dc ρ) (((), ⟨t', by simpa using ht'⟩), ⟨t, by simpa using ht⟩) with hT
  have e : ∀ χ ∈ U, ln_Ft G I a Y t t' χ = T (Φ χ) := fun χ hχ => by rw [hT, ln_pe_apply, (h2 χ hχ).1]
  refine ⟨(T.contDiff.comp_contDiffOn h1).congr e, fun χ hχ => ?_⟩
  rw [ln_T_congrU H.op p e hχ]
  refine (ln_T_lin H.op p hχ ⊤ (by simp) T zero_le_one (fun f _ => by rw [one_mul]; exact f.norm_coe_le_norm _) h1 fun _ _ => trivial).trans ?_
  rw [ENNReal.ofReal_one, one_mul]; exact (h2 χ hχ).2.1

/-- **Coefficients in `t`** and the remainder (`Q_Y`, `E_Y` of the Application). -/
theorem ln_app_t (H : ln_Act2 G D p U κ R ρ σ I a) (Y : Finset α) {t' : ℂ} (ht' : ‖t'‖ ≤ σ) :
    (∀ i, ContDiffOn ℝ ∞ (ln_c1 G I a Y i t') U ∧ ∀ χ ∈ U, norm_T p (ln_c1 G I a Y i t') χ ≤ ENNReal.ofReal (ρ⁻¹ ^ i) * ENNReal.ofReal (4 / R) ^ Y.card) ∧
    (1 < ρ → ∀ n, ∀ χ ∈ U, norm_T p (fun x => ln_Ft G I a Y 1 t' x - ∑ i ∈ range n, ln_c1 G I a Y i t' x) χ ≤
      ENNReal.ofReal (ρ⁻¹ ^ n / (1 - ρ⁻¹)) * ENNReal.ofReal (4 / R) ^ Y.card) := by
  obtain ⟨Φ, h1, h2⟩ := ln_core H Y
  have hρ := H.hρ
  set k : Unit × ln_Dc σ := ((), ⟨t', by simpa using ht'⟩) with hk
  have e : ∀ i, ∀ χ ∈ U, ln_c1 G I a Y i t' χ = (ln_pe k).comp (ln_co _ H.hρ i) (Φ χ) := fun i χ hχ => by
    obtain ⟨e1, -, e3, -⟩ := h2 χ hχ
    change _ = ln_co _ H.hρ i (Φ χ) k
    rw [ln_co_deriv H.hρ i e3 k, ln_c1]
    congr 1
    refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
    filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) H.hρ] with t ht
    rw [e1, ln_in_val H.hρ.le (by simpa using ht)]
  refine ⟨fun i => ⟨(((ln_pe k).comp (ln_co _ H.hρ i)).contDiff.comp_contDiffOn h1).congr (e i), fun χ hχ => ?_⟩, fun h1ρ n χ hχ => ?_⟩
  · rw [ln_T_congrU H.op p (e i) hχ]
    refine (ln_T_lin H.op p hχ ⊤ (by simp) _ (by positivity : 0 ≤ ρ⁻¹ ^ i) (fun f _ => ?_) h1 fun _ _ => trivial).trans (mul_le_mul_right (h2 χ hχ).2.1 _)
    exact ((ln_co _ H.hρ i f).norm_coe_le_norm k).trans (ln_co_le H.hρ i f)
  · set T : C((Unit × ln_Dc σ) × ln_Dc ρ, ℂ) →L[ℝ] ℂ := ln_pe (k, ⟨1, by simpa using h1ρ.le⟩) - ∑ i ∈ range n, (ln_pe k).comp (ln_co _ H.hρ i) with hT
    have eT : ∀ f, T f = f (k, ⟨1, by simpa using h1ρ.le⟩) - ∑ i ∈ range n, ln_co _ H.hρ i f k := fun f => by
      rw [hT, _root_.sub_apply, _root_.sum_apply]; rfl
    have e2 : ∀ x ∈ U, ln_Ft G I a Y 1 t' x - ∑ i ∈ range n, ln_c1 G I a Y i t' x = T (Φ x) := fun x hx => by
      rw [eT, (h2 x hx).1]; congr 1; exact sum_congr rfl fun i _ => e i x hx
    rw [ln_T_congrU H.op p e2 hχ]
    have h3 : 0 ≤ ρ⁻¹ ^ n / (1 - ρ⁻¹) := div_nonneg (by positivity) (sub_nonneg.2 (inv_le_one_of_one_le₀ h1ρ.le))
    refine (ln_T_lin H.op p hχ (ln_An _ H.hρ.le) (ln_An_closed _) T h3 (fun f hf => ?_) h1 fun x hx => (h2 x hx).2.2.1).trans (mul_le_mul_right (h2 χ hχ).2.1 _)
    rw [eT]; exact ln_co_rem h1ρ H.hρ hf k n
end Rg
