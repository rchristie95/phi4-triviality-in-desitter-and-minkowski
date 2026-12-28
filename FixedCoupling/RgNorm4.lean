import FixedCoupling.RgNorm3

/-!
The lattice norms of `notes/t2_t4_norms.md`, Section 2, and the reduction to a set `Y` of sites.

* `norm_inf p W` is the seminorm `f ↦ inf_(w ∈ W) p(f + w)` for a subspace `W`.
* `norm_Phi h R P` is `‖f‖_(h,Φ) = h⁻¹ max_(q ≤ P) R^q max |D^q f|` on the torus `(ℤ/M)^d`, with all
  products of forward and backward differences.
* `norm_PhiY h R P Y` is `‖f‖_(h,Φ(Y))`: `W` = functions that vanish on `Y`.
* `norm_PhiA h R P Y c` is `‖f‖_(h,Φ~(Y))`: `W` = functions that are affine on `Y`. The coordinates on
  `Y` are given by a map `c` (on a torus a function is affine only with respect to a chart; the note
  has `Y` not winding around). `norm_inf_inf` says that the infimum may be taken in two steps, as in
  the text.
* `norm_T_quot`: if `F` depends on the field modulo `W` only, `p` and `norm_inf p W` give the same
  Taylor norm. So Lemmas 1 to 4 hold with `Φ(Y)`: `norm_poly_Y`, `norm_interp_Y`.
* `norm_Phi_le` is the inequality of Lemma 2 (b), `norm_T_mono_Phi` the monotonicity.

Difference from the text: the lattice is a torus in any dimension `d`, not `ℤ⁴`; the side of the
blocks `R` and `h` are any positive numbers.
-/

open scoped NNReal ContDiff
open Finset
local notation "ℝ≥0∞" => ENNReal

namespace Rg

/-! ### Infimum over a subspace -/

section inf
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem norm_inf_bdd (p : Seminorm ℝ E) (W : Submodule ℝ E) (f : E) :
    BddBelow (Set.range fun w : W => p (f + w)) :=
  ⟨0, by rintro _ ⟨w, rfl⟩; exact apply_nonneg p _⟩

/-- `f ↦ inf_(w ∈ W) p(f + w)`. -/
noncomputable def norm_inf (p : Seminorm ℝ E) (W : Submodule ℝ E) : Seminorm ℝ E :=
  Seminorm.ofSMulLE (fun f => ⨅ w : W, p (f + w))
    (le_antisymm ((ciInf_le (norm_inf_bdd p W 0) 0).trans (by simp))
      (Real.iInf_nonneg fun _ => apply_nonneg p _))
    (fun f g => by
      refine le_ciInf_add_ciInf fun v w => ?_
      refine (ciInf_le (norm_inf_bdd p W (f + g)) (v + w)).trans ?_
      have : f + g + ((v + w : W) : E) = (f + v) + (g + w) := by push_cast; abel
      rw [this]; exact map_add_le_add p _ _)
    (fun r f => by
      rw [Real.mul_iInf_of_nonneg (norm_nonneg r)]
      refine le_ciInf fun w => (ciInf_le (norm_inf_bdd p W (r • f)) (r • w)).trans ?_
      have : r • f + ((r • w : W) : E) = r • (f + w) := by push_cast; rw [smul_add]
      rw [this, map_smul_eq_mul])

theorem norm_inf_apply (p : Seminorm ℝ E) (W : Submodule ℝ E) (f : E) :
    norm_inf p W f = ⨅ w : W, p (f + w) := rfl

theorem norm_inf_le_add (p : Seminorm ℝ E) (W : Submodule ℝ E) (f : E) {w : E} (hw : w ∈ W) :
    norm_inf p W f ≤ p (f + w) := ciInf_le (norm_inf_bdd p W f) (⟨w, hw⟩ : W)

theorem norm_inf_le (p : Seminorm ℝ E) (W : Submodule ℝ E) : norm_inf p W ≤ p := fun f => by
  simpa using norm_inf_le_add p W f W.zero_mem

theorem norm_le_inf (p : Seminorm ℝ E) (W : Submodule ℝ E) (f : E) {a : ℝ}
    (h : ∀ w ∈ W, a ≤ p (f + w)) : a ≤ norm_inf p W f := le_ciInf fun w => h w w.2

theorem norm_inf_lt (p : Seminorm ℝ E) (W : Submodule ℝ E) (f : E) {a : ℝ}
    (h : norm_inf p W f < a) : ∃ w ∈ W, p (f + w) < a := by
  obtain ⟨w, hw⟩ := exists_lt_of_ciInf_lt h
  exact ⟨w, w.2, hw⟩

theorem norm_inf_mono {p p' : Seminorm ℝ E} {θ : ℝ≥0} (h : p ≤ θ • p') (W : Submodule ℝ E) :
    norm_inf p W ≤ θ • norm_inf p' W := fun f => by
  rw [smul_apply, NNReal.smul_def, smul_eq_mul, norm_inf_apply p', Real.mul_iInf_of_nonneg (NNReal.coe_nonneg θ)]
  refine le_ciInf fun w => (norm_inf_le_add p W f w.2).trans ?_
  simpa [NNReal.smul_def] using h (f + w)

/-- The infimum may be taken in two steps. -/
theorem norm_inf_inf (p : Seminorm ℝ E) {W₁ W₂ : Submodule ℝ E} (h : W₁ ≤ W₂) :
    norm_inf (norm_inf p W₁) W₂ = norm_inf p W₂ := by
  ext f
  refine le_antisymm (norm_le_inf p W₂ f fun w hw => ?_) (norm_le_inf _ W₂ f fun w hw => ?_)
  · exact (norm_inf_le_add _ W₂ f hw).trans (norm_inf_le p W₁ _)
  · refine norm_le_inf p W₁ _ fun v hv => ?_
    rw [add_assoc]
    exact norm_inf_le_add p W₂ f (W₂.add_mem hw (h hv))

theorem norm_inf_anti (p : Seminorm ℝ E) {W₁ W₂ : Submodule ℝ E} (h : W₁ ≤ W₂) :
    norm_inf p W₂ ≤ norm_inf p W₁ := by
  rw [← norm_inf_inf p h]; exact norm_inf_le _ _

end inf

section quot
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem norm_deriv_quot {F : E → A} {n : ℕ} (hF : ContDiff ℝ n F) {W : Submodule ℝ E}
    (hW : ∀ φ, ∀ w ∈ W, F (φ + w) = F φ) (φ : E) (f w : Fin n → E) (hw : ∀ i, w i ∈ W) :
    iteratedFDeriv ℝ n F φ (fun i => f i + w i) = iteratedFDeriv ℝ n F φ f := by
  have h1 := norm_pull_apply F hF φ (fun i => f i + w i) fun i => PiLp.single 1 i (1 : ℝ)
  have h2 := norm_pull_apply F hF φ f fun i => PiLp.single 1 i (1 : ℝ)
  simp only [norm_L_single] at h1 h2
  rw [← h1, ← h2]
  congr 2
  funext x
  have : φ + norm_L (fun i => f i + w i) x = (φ + norm_L f x) + ∑ i, x i • w i := by
    simp only [norm_L_apply, smul_add, Finset.sum_add_distrib]; abel
  rw [this]
  exact hW _ _ (W.sum_mem fun i _ => W.smul_mem _ (hw i))

theorem norm_D_quot (p : Seminorm ℝ E) {F : E → A} {n : ℕ} (hF : ContDiff ℝ n F)
    {W : Submodule ℝ E} (hW : ∀ φ, ∀ w ∈ W, F (φ + w) = F φ) (φ : E) :
    norm_D (norm_inf p W) F n φ = norm_D p F n φ := by
  refine le_antisymm ?_ (norm_D_anti (norm_inf_le p W) F n φ)
  by_cases ht : norm_D p F n φ = ⊤
  · rw [ht]; exact le_top
  refine norm_D_le fun f hf => ?_
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have key : ∀ ε : ℝ, 0 < ε → ‖iteratedFDeriv ℝ n F φ f‖
      ≤ (∏ _i : Fin n, (1 + ε)) * (norm_D p F n φ).toReal := by
    intro ε hε
    choose w hw hwp using fun i => norm_inf_lt p W (f i) (a := 1 + ε) (by linarith [hf i])
    rw [← norm_deriv_quot hF hW φ f w hw]
    exact norm_apply_le p F φ ht _ _ fun i => (hwp i).le
  have hc : Continuous fun ε : ℝ => (∏ _i : Fin n, (1 + ε)) * (norm_D p F n φ).toReal := by
    fun_prop
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero, Finset.prod_const_one, one_mul] at hl
  exact ge_of_tendsto hl (Filter.eventually_of_mem self_mem_nhdsWithin fun ε h => key ε h)

/-- If `F` depends on the field modulo `W` only, the seminorm modulo `W` gives the same norm. -/
theorem norm_T_quot (p : Seminorm ℝ E) {F : E → A} (hF : ContDiff ℝ ∞ F)
    {W : Submodule ℝ E} (hW : ∀ φ, ∀ w ∈ W, F (φ + w) = F φ) (φ : E) :
    norm_T (norm_inf p W) F φ = norm_T p F φ :=
  tsum_congr fun n => by
    rw [norm_A, norm_A, norm_D_quot p (hF.of_le (by exact_mod_cast le_top)) hW]

/-- **Lemma 2 (a)**, second statement. -/
theorem norm_T_poly_quot (p : Seminorm ℝ E) {F : E → A} {k : ℕ} (hF : ContDiff ℝ ∞ F)
    (hk : ∀ ψ, iteratedFDeriv ℝ (k + 1) F ψ = 0) {W : Submodule ℝ E}
    (hW : ∀ φ, ∀ w ∈ W, F (φ + w) = F φ) (φ : E) :
    norm_T p F φ ≤ norm_T p F 0 * (1 + ENNReal.ofReal (norm_inf p W φ)) ^ k := by
  rw [← norm_T_quot p hF hW, ← norm_T_quot p hF hW]
  exact norm_T_poly _ (hF.of_le (by exact_mod_cast le_top)) hk φ

/-- **Lemma 3**, second statement. -/
theorem norm_interp_quot {p p' : Seminorm ℝ E} {θ : ℝ≥0} (hθ : θ ≠ 0) (hθ1 : θ ≤ 1)
    (h : p ≤ θ • p') {F : E → A} (k : ℕ) (hF : ContDiff ℝ ∞ F) {W : Submodule ℝ E}
    (hW : ∀ φ, ∀ w ∈ W, F (φ + w) = F φ) (φ : E) :
    norm_T p' F φ ≤ (1 + ENNReal.ofReal (norm_inf p' W φ)) ^ k *
      (norm_T p' F 0 + (θ : ℝ≥0∞) ^ k * ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T p F (t • φ)) := by
  have := norm_interp hθ hθ1 (norm_inf_mono h W) (F := F) (k := k)
    (ContDiff.of_le hF (by exact_mod_cast le_top)) φ
  simpa only [norm_T_quot p hF hW, norm_T_quot p' hF hW] using this

end quot

/-! ### The norm `Φ` on the lattice -/

section lattice
variable {d M : ℕ} [NeZero M]

/-- The torus `(ℤ/M)^d`. -/
abbrev norm_Site (d M : ℕ) := Fin d → ZMod M

/-- The difference in the direction `± eᵢ`. -/
def norm_diff (e : Fin d × Bool) : (norm_Site d M → ℝ) →ₗ[ℝ] (norm_Site d M → ℝ) where
  toFun f x := f (x + Pi.single e.1 (if e.2 then 1 else -1)) - f x
  map_add' f g := by funext x; simp; ring
  map_smul' r f := by funext x; simp; ring

/-- A product of `q` differences. -/
def norm_diffs {q : ℕ} (w : Fin q → Fin d × Bool) :
    (norm_Site d M → ℝ) →ₗ[ℝ] (norm_Site d M → ℝ) :=
  (List.ofFn w).foldr (fun e T => norm_diff e ∘ₗ T) LinearMap.id

/-- `‖f‖_(h,Φ) = h⁻¹ max_(q ≤ P) R^q max |D^q f|`. -/
noncomputable def norm_Phi (h R : ℝ≥0) (P : ℕ) : Seminorm ℝ (norm_Site d M → ℝ) :=
  (univ : Finset ((Σ q : Fin (P + 1), Fin q → Fin d × Bool) × norm_Site d M)).sup fun i =>
    (h⁻¹ * R ^ (i.1.1 : ℕ)) •
      (normSeminorm ℝ ℝ).comp ((LinearMap.proj i.2).comp (norm_diffs i.1.2))

theorem norm_Phi_le_iff {h R : ℝ≥0} (hh : h ≠ 0) {P : ℕ} (f : norm_Site d M → ℝ) {a : ℝ}
    (ha : 0 ≤ a) : norm_Phi h R P f ≤ a ↔
      ∀ q ≤ P, ∀ (w : Fin q → Fin d × Bool) (x : norm_Site d M),
        (R : ℝ) ^ q * |norm_diffs w f x| ≤ a * h := by
  have hh' : (0 : ℝ) < h := by positivity
  have e : ∀ (q : ℕ) (w : Fin q → Fin d × Bool) (x : norm_Site d M),
      ((h⁻¹ * R ^ q) • (normSeminorm ℝ ℝ).comp ((LinearMap.proj x).comp (norm_diffs w)) :
        Seminorm ℝ (norm_Site d M → ℝ)) f = (h : ℝ)⁻¹ * ((R : ℝ) ^ q * |norm_diffs w f x|) := by
    intro q w x
    simp [NNReal.smul_def, mul_assoc]
  constructor
  · intro H q hq w x
    have h1 := Seminorm.le_finset_sup_apply (x := f)
      (p := fun i : (Σ q : Fin (P + 1), Fin q → Fin d × Bool) × norm_Site d M =>
        (h⁻¹ * R ^ (i.1.1 : ℕ)) •
          (normSeminorm ℝ ℝ).comp ((LinearMap.proj i.2).comp (norm_diffs i.1.2)))
      (Finset.mem_univ (⟨⟨q, by omega⟩, w⟩, x))
    have h2 := h1.trans H
    simp only [e] at h2
    rwa [inv_mul_le_iff₀ hh', mul_comm (h : ℝ)] at h2
  · intro H
    refine Seminorm.finset_sup_apply_le ha fun i _ => ?_
    rw [e, inv_mul_le_iff₀ hh', mul_comm (h : ℝ)]
    exact H _ (Nat.lt_succ_iff.1 i.1.1.2) _ _

theorem norm_abs_le_Phi {h R : ℝ≥0} (hh : h ≠ 0) (P : ℕ) (f : norm_Site d M → ℝ)
    (x : norm_Site d M) : |f x| ≤ h * norm_Phi h R P f := by
  have := (norm_Phi_le_iff hh f (apply_nonneg (norm_Phi h R P) f)).1 le_rfl 0 (Nat.zero_le _)
    Fin.elim0 x
  simpa [norm_diffs, mul_comm] using this

/-- **Lemma 2 (b)**: `‖f‖_(h,Φ) ≤ (h₊/h) ‖f‖_(h₊,Φ₊)`, if the side of the blocks grows. -/
theorem norm_Phi_le {h h' R R' : ℝ≥0} (hh : h ≠ 0) (hh' : h' ≠ 0) (hR : R ≤ R') (P : ℕ) :
    (norm_Phi h R P : Seminorm ℝ (norm_Site d M → ℝ)) ≤ (h' / h) • norm_Phi h' R' P := by
  intro f
  rw [smul_apply, NNReal.smul_def, smul_eq_mul]
  have h0 : 0 ≤ norm_Phi h' R' P f := apply_nonneg _ _
  refine (norm_Phi_le_iff hh f (by positivity)).2 fun q hq w x => ?_
  have h1 := (norm_Phi_le_iff hh' f h0).1 le_rfl q hq w x
  have h2 : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  have h3 : (R : ℝ) ^ q ≤ (R' : ℝ) ^ q := by gcongr
  calc (R : ℝ) ^ q * |norm_diffs w f x| ≤ (R' : ℝ) ^ q * |norm_diffs w f x| := by gcongr
    _ ≤ norm_Phi h' R' P f * h' := h1
    _ = _ := by push_cast; field_simp

/-- The unit of the field is a factor: `‖f‖_(h/θ,Φ) = θ ‖f‖_(h,Φ)`. -/
theorem norm_Phi_smul {h θ : ℝ≥0} (hh : h ≠ 0) (hθ : θ ≠ 0) (R : ℝ≥0) (P : ℕ) :
    (norm_Phi (h / θ) R P : Seminorm ℝ (norm_Site d M → ℝ)) = θ • norm_Phi h R P := by
  have h1 : h / θ ≠ 0 := div_ne_zero hh hθ
  refine le_antisymm ?_ fun f => ?_
  · have := norm_Phi_le (d := d) (M := M) h1 hh (le_refl R) P
    rwa [div_div_cancel₀ hh] at this
  · have h2 := norm_Phi_le (d := d) (M := M) hh h1 (le_refl R) P f
    have h3 : h / θ / h = θ⁻¹ := by field_simp
    rw [h3, smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv] at h2
    rw [smul_apply, NNReal.smul_def, smul_eq_mul]
    have h4 : (0 : ℝ) < θ := by positivity
    calc (θ : ℝ) * norm_Phi h R P f ≤ θ * ((θ : ℝ)⁻¹ * norm_Phi (h / θ) R P f) := by gcongr
      _ = _ := by field_simp

/-- Functions that vanish on `Y`. -/
def norm_van (Y : Set (norm_Site d M)) : Submodule ℝ (norm_Site d M → ℝ) where
  carrier := {f | ∀ x ∈ Y, f x = 0}
  add_mem' := fun hf hg x hx => by simp [hf x hx, hg x hx]
  zero_mem' := fun x _ => rfl
  smul_mem' := fun r f hf x hx => by simp [hf x hx]

/-- Functions that are affine on `Y` in the coordinates `c`. -/
def norm_aff (Y : Set (norm_Site d M)) (c : norm_Site d M → Fin d → ℝ) :
    Submodule ℝ (norm_Site d M → ℝ) where
  carrier := {f | ∃ (α : ℝ) (β : Fin d → ℝ), ∀ x ∈ Y, f x = α + ∑ i, β i * c x i}
  add_mem' := by
    rintro f g ⟨α, β, hf⟩ ⟨α', β', hg⟩
    refine ⟨α + α', β + β', fun x hx => ?_⟩
    simp [hf x hx, hg x hx, add_mul, Finset.sum_add_distrib]; ring
  zero_mem' := ⟨0, 0, fun x _ => by simp⟩
  smul_mem' := by
    rintro r f ⟨α, β, hf⟩
    refine ⟨r * α, r • β, fun x hx => ?_⟩
    simp [hf x hx, mul_add, Finset.mul_sum, mul_assoc]

omit [NeZero M] in
theorem norm_van_le_aff (Y : Set (norm_Site d M)) (c : norm_Site d M → Fin d → ℝ) :
    norm_van Y ≤ norm_aff Y c := fun f hf => ⟨0, 0, fun x hx => by simp [hf x hx]⟩

/-- `‖f‖_(h,Φ(Y))`. -/
noncomputable def norm_PhiY (h R : ℝ≥0) (P : ℕ) (Y : Set (norm_Site d M)) :
    Seminorm ℝ (norm_Site d M → ℝ) := norm_inf (norm_Phi h R P) (norm_van Y)

/-- `‖f‖_(h,Φ~(Y))`. -/
noncomputable def norm_PhiA (h R : ℝ≥0) (P : ℕ) (Y : Set (norm_Site d M))
    (c : norm_Site d M → Fin d → ℝ) : Seminorm ℝ (norm_Site d M → ℝ) :=
  norm_inf (norm_Phi h R P) (norm_aff Y c)

/-- **Lemma 2 (b)** for `Φ(Y)`. -/
theorem norm_PhiY_le {h h' R R' : ℝ≥0} (hh : h ≠ 0) (hh' : h' ≠ 0) (hR : R ≤ R') (P : ℕ)
    (Y : Set (norm_Site d M)) : norm_PhiY h R P Y ≤ (h' / h) • norm_PhiY h' R' P Y :=
  norm_inf_mono (norm_Phi_le hh hh' hR P) _

/-- `‖f‖_(h,Φ~(Y))` is the infimum of `‖f - u‖_(h,Φ(Y))`, as in the text. -/
theorem norm_PhiA_eq (h R : ℝ≥0) (P : ℕ) (Y : Set (norm_Site d M))
    (c : norm_Site d M → Fin d → ℝ) :
    norm_PhiA h R P Y c = norm_inf (norm_PhiY h R P Y) (norm_aff Y c) :=
  (norm_inf_inf _ (norm_van_le_aff Y c)).symm

theorem norm_PhiA_le (h R : ℝ≥0) (P : ℕ) (Y : Set (norm_Site d M))
    (c : norm_Site d M → Fin d → ℝ) : norm_PhiA h R P Y c ≤ norm_PhiY h R P Y :=
  norm_inf_anti _ (norm_van_le_aff Y c)

theorem norm_abs_le_PhiY {h R : ℝ≥0} (hh : h ≠ 0) (P : ℕ) {Y : Set (norm_Site d M)}
    (f : norm_Site d M → ℝ) {x : norm_Site d M} (hx : x ∈ Y) :
    |f x| ≤ h * norm_PhiY h R P Y f := by
  have hh' : (0 : ℝ) < h := by positivity
  rw [← div_le_iff₀' hh']
  refine norm_le_inf _ _ f fun w hw => ?_
  rw [div_le_iff₀' hh']
  have := norm_abs_le_Phi (R := R) hh P (f + w) x
  rwa [Pi.add_apply, hw x hx, add_zero] at this

/-- **Lemma 2 (b)**: monotonicity in the scale, for the lattice norms. -/
theorem norm_T_mono_Phi {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {h h' R R' : ℝ≥0}
    (hh : h ≠ 0) (hh' : h' ≠ 0) (hle : h' ≤ h) (hR : R ≤ R') (P : ℕ)
    (F : (norm_Site d M → ℝ) → A) (φ : norm_Site d M → ℝ) :
    norm_T (norm_Phi h' R' P) F φ ≤ norm_T (norm_Phi h R P) F φ :=
  norm_T_mono (div_ne_zero hh' hh) (div_le_one_of_le₀ hle zero_le) (norm_Phi_le hh hh' hR P) F φ

/-- `F` depends on the field in `Y` only. -/
def norm_Dep {A : Type*} (F : (norm_Site d M → ℝ) → A) (Y : Set (norm_Site d M)) : Prop :=
  ∀ φ ψ : norm_Site d M → ℝ, (∀ x ∈ Y, φ x = ψ x) → F φ = F ψ

omit [NeZero M] in
theorem norm_Dep_van {A : Type*} {F : (norm_Site d M → ℝ) → A} {Y : Set (norm_Site d M)}
    (hF : norm_Dep F Y) : ∀ φ, ∀ w ∈ norm_van Y, F (φ + w) = F φ :=
  fun φ w hw => hF _ _ fun x hx => by simp [hw x hx]

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- **Lemma 2 (a)** with `Φ(Y)`. -/
theorem norm_poly_Y (h R : ℝ≥0) (P : ℕ) {F : (norm_Site d M → ℝ) → A} {k : ℕ}
    (hF : ContDiff ℝ ∞ F) (hk : ∀ ψ, iteratedFDeriv ℝ (k + 1) F ψ = 0)
    {Y : Set (norm_Site d M)} (hY : norm_Dep F Y) (φ : norm_Site d M → ℝ) :
    norm_T (norm_Phi h R P) F φ
      ≤ norm_T (norm_Phi h R P) F 0 * (1 + ENNReal.ofReal (norm_PhiY h R P Y φ)) ^ k :=
  norm_T_poly_quot _ hF hk (norm_Dep_van hY) φ

/-- **Lemma 3** with `Φ(Y)`, for `0 < h' ≤ h` and the same or a larger block side. -/
theorem norm_interp_Y {h h' R R' : ℝ≥0} (hh : h ≠ 0) (hh' : h' ≠ 0) (hle : h' ≤ h) (hR : R ≤ R')
    (P : ℕ) {F : (norm_Site d M → ℝ) → A} (k : ℕ) (hF : ContDiff ℝ ∞ F)
    {Y : Set (norm_Site d M)} (hY : norm_Dep F Y) (φ : norm_Site d M → ℝ) :
    norm_T (norm_Phi h' R' P) F φ ≤ (1 + ENNReal.ofReal (norm_PhiY h' R' P Y φ)) ^ k *
      (norm_T (norm_Phi h' R' P) F 0 + ((h' / h : ℝ≥0) : ℝ≥0∞) ^ k *
        ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T (norm_Phi h R P) F (t • φ)) :=
  norm_interp_quot (div_ne_zero hh' hh) (div_le_one_of_le₀ hle zero_le)
    (norm_Phi_le hh hh' hR P) k hF (norm_Dep_van hY) φ

end lattice

end Rg
