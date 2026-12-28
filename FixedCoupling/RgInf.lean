import FixedCoupling.RgNorm9
import FixedCoupling.RgSY10

/-!
Fields on the infinite lattice `ℤ^d`: the norms of `notes/t2_t4_norms.md`, Section 2, used in
Proposition 3 and Lemma 4 of `notes/t1_t7_localisation.md`.

* `sY_Nm P h R f A` (from `RgSY9`) says `‖f‖_(h,Φ) ≤ A`, with `P` differences and blocks of side `R`.
* `inf_nrm P h R U φ` is `inf_(u ∈ U) ‖φ + u‖_(h,Φ)`. For `U = inf_van Y` (functions that vanish on `Y`)
  this is `‖φ‖_(h,Φ(Y))`, for `U = inf_aff Y` (functions that are affine on `Y`) it is `‖φ‖_(h,Φ~(Y))`.
* `inf_T P h R F φ` is `‖F‖_(h,T(φ))` for a function `F` of the fields on all of `ℤ^d`: the sum over
  `n` of `1/n!` times the supremum, over fields `f₁ … fₙ` on `ℤ^d` with `‖fᵢ‖_(h,Φ) ≤ 1`, of
  `|∂₁ ⋯ ∂ₙ F(φ + ∑ xᵢ fᵢ)|` at `x = 0`. No finite region enters this definition.
* `inf_On Y F`: `F` depends on the field in the finite set `Y` only, and is a smooth function of it.
* `inf_T_eq`: for such an `F` the norm `inf_T` is the Taylor norm `norm_T` on the finite-dimensional space
  `Y → ℝ`, for the seminorm `‖·‖_(h,Φ(Y))`. So the abstract theorems of `RgNorm7`, `RgNorm9` apply.

Difference from the text: any dimension `d`; values in any real normed space.
-/

open scoped NNReal ContDiff Topology
open Finset Filter
local notation "ℝ≥0∞" => ENNReal

namespace Rg

variable {d : ℕ} {P : ℕ} {h R : ℝ}

/-! ### The norm `Φ` -/

lemma inf_nab_add (l : List (Bool × Fin d)) (f g : sY_Site d → ℝ) (x : sY_Site d) :
    sY_nab l (f + g) x = sY_nab l f x + sY_nab l g x := by
  induction l generalizing f g with
  | nil => rfl
  | cons b l ih =>
    simp only [sY_nab]
    rw [← ih]
    congr 1; funext y; simp; ring

lemma inf_nab_smul (l : List (Bool × Fin d)) (r : ℝ) (f : sY_Site d → ℝ) (x : sY_Site d) :
    sY_nab l (r • f) x = r * sY_nab l f x := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih =>
    simp only [sY_nab]
    rw [← ih]
    congr 1; funext y; simp; ring

lemma inf_Nm_add {f g : sY_Site d → ℝ} {A B : ℝ} (hf : sY_Nm P h R f A) (hg : sY_Nm P h R g B)
    (hR : 0 ≤ R) : sY_Nm P h R (f + g) (A + B) := fun l hl x => by
  rw [inf_nab_add]
  have := hf l hl x; have := hg l hl x
  calc _ ≤ R ^ l.length * (|sY_nab l f x| + |sY_nab l g x|) := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

lemma inf_Nm_smul {f : sY_Site d → ℝ} {A : ℝ} (hf : sY_Nm P h R f A) (r : ℝ) :
    sY_Nm P h R (r • f) (|r| * A) := fun l hl x => by
  rw [inf_nab_smul, abs_mul]
  have := mul_le_mul_of_nonneg_left (hf l hl x) (abs_nonneg r)
  linarith

lemma inf_Nm_mono (hh : 0 ≤ h) {f : sY_Site d → ℝ} {A B : ℝ} (hf : sY_Nm P h R f A) (hAB : A ≤ B) :
    sY_Nm P h R f B := fun l hl x => (hf l hl x).trans (by gcongr)

lemma inf_nab_bd (l : List (Bool × Fin d)) {f : sY_Site d → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B)
    (x : sY_Site d) : |sY_nab l f x| ≤ 2 ^ l.length * B := by
  induction l generalizing f B with
  | nil => simpa [sY_nab] using hf x
  | cons b l ih =>
    simp only [sY_nab, List.length_cons]
    refine (ih (f := fun x => f (x + sY_stp b) - f x) (B := 2 * B) fun y => ?_).trans_eq (by ring)
    have := hf (y + sY_stp b); have := hf y
    exact (abs_sub _ _).trans (by linarith)

/-- Bounded functions have finite norm. -/
lemma inf_Nm_bd (P : ℕ) (hh : 0 < h) (hR : 0 ≤ R) {f : sY_Site d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B) : sY_Nm P h R f ((1 + 2 * R) ^ P / h * B) := fun l hl x => by
  calc R ^ l.length * |sY_nab l f x| ≤ R ^ l.length * (2 ^ l.length * B) := by
        gcongr; exact inf_nab_bd l hf x
    _ = (2 * R) ^ l.length * B := by rw [mul_pow]; ring
    _ ≤ (1 + 2 * R) ^ l.length * B := by gcongr; linarith
    _ ≤ (1 + 2 * R) ^ P * B := by gcongr; linarith
    _ = _ := by field_simp

/-! ### Infimum over a subspace -/

/-- `inf_(u ∈ U) ‖φ + u‖_(h,Φ)`. -/
noncomputable def inf_nrm (P : ℕ) (h R : ℝ) (U : Submodule ℝ (sY_Site d → ℝ)) (φ : sY_Site d → ℝ) :
    ℝ := sInf {A | ∃ u ∈ U, sY_Nm P h R (φ + u) A}

/-- Functions that vanish on `Y`. -/
def inf_van (Y : Finset (sY_Site d)) : Submodule ℝ (sY_Site d → ℝ) where
  carrier := {f | ∀ x ∈ Y, f x = 0}
  add_mem' := fun hf hg x hx => by simp [hf x hx, hg x hx]
  zero_mem' := fun x _ => rfl
  smul_mem' := fun r f hf x hx => by simp [hf x hx]

/-- Functions that are affine on `Y`. -/
def inf_aff (Y : Finset (sY_Site d)) : Submodule ℝ (sY_Site d → ℝ) where
  carrier := {f | ∃ (α : ℝ) (β : Fin d → ℝ), ∀ x ∈ Y, f x = α + ∑ i, β i * (x i : ℝ)}
  add_mem' := by
    rintro f g ⟨α, β, hf⟩ ⟨α', β', hg⟩
    refine ⟨α + α', β + β', fun x hx => ?_⟩
    simp [hf x hx, hg x hx, add_mul, Finset.sum_add_distrib]; ring
  zero_mem' := ⟨0, 0, fun x _ => by simp⟩
  smul_mem' := by
    rintro r f ⟨α, β, hf⟩
    refine ⟨r * α, r • β, fun x hx => ?_⟩
    simp [hf x hx, mul_add, Finset.mul_sum, mul_assoc]

theorem inf_van_le_aff (Y : Finset (sY_Site d)) : inf_van Y ≤ inf_aff Y :=
  fun f hf => ⟨0, 0, fun x hx => by simp [hf x hx]⟩

section nrm
variable {U : Submodule ℝ (sY_Site d → ℝ)} {Y : Finset (sY_Site d)}

lemma inf_nrm_bddBelow (hh : 0 < h) (U : Submodule ℝ (sY_Site d → ℝ)) (φ : sY_Site d → ℝ) :
    BddBelow {A | ∃ u ∈ U, sY_Nm P h R (φ + u) A} :=
  ⟨0, by rintro A ⟨u, _, hu⟩; exact sY_nm_nonneg hh hu⟩

/-- A bounded representative. -/
lemma inf_nrm_ex (P : ℕ) (hh : 0 < h) (hR : 0 ≤ R) (hU : inf_van Y ≤ U) {φ : sY_Site d → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hφ : ∀ x ∈ Y, |φ x| ≤ B) :
    ∃ u ∈ U, sY_Nm P h R (φ + u) ((1 + 2 * R) ^ P / h * B) := by
  refine ⟨fun x => if x ∈ Y then 0 else -φ x, hU fun x hx => by simp [hx], ?_⟩
  refine inf_Nm_bd P hh hR hB fun x => ?_
  by_cases hx : x ∈ Y
  · simpa [hx] using hφ x hx
  · simpa [hx] using hB

lemma inf_nrm_nonempty (P : ℕ) (hh : 0 < h) (hR : 0 ≤ R) (hU : inf_van Y ≤ U) (φ : sY_Site d → ℝ) :
    {A | ∃ u ∈ U, sY_Nm P h R (φ + u) A}.Nonempty := by
  obtain ⟨u, hu, hN⟩ := inf_nrm_ex P hh hR hU (B := ∑ x ∈ Y, |φ x|)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (fun x hx => Finset.single_le_sum (f := fun x => |φ x|) (fun _ _ => abs_nonneg _) hx)
  exact ⟨_, u, hu, hN⟩

lemma inf_nrm_nonneg (hh : 0 < h) (φ : sY_Site d → ℝ) : 0 ≤ inf_nrm P h R U φ :=
  Real.sInf_nonneg (by rintro A ⟨u, _, hu⟩; exact sY_nm_nonneg hh hu)

lemma inf_nrm_le (hh : 0 < h) {φ u : sY_Site d → ℝ} (hu : u ∈ U) {A : ℝ}
    (hA : sY_Nm P h R (φ + u) A) : inf_nrm P h R U φ ≤ A :=
  csInf_le (inf_nrm_bddBelow hh U φ) ⟨u, hu, hA⟩

lemma inf_nrm_lt (hh : 0 < h) (hR : 0 ≤ R) (hU : inf_van Y ≤ U) {φ : sY_Site d → ℝ} {A : ℝ}
    (hA : inf_nrm P h R U φ < A) : ∃ u ∈ U, sY_Nm P h R (φ + u) A := by
  obtain ⟨B, ⟨u, hu, hN⟩, hBA⟩ := exists_lt_of_csInf_lt (inf_nrm_nonempty P hh hR hU φ) hA
  exact ⟨u, hu, inf_Nm_mono hh.le hN hBA.le⟩

/-- `inf_nrm` as a seminorm. -/
noncomputable def inf_sem (P : ℕ) (hh : 0 < h) (hR : 0 ≤ R) (hU : inf_van Y ≤ U) :
    Seminorm ℝ (sY_Site d → ℝ) :=
  Seminorm.ofSMulLE (inf_nrm P h R U)
    (le_antisymm (inf_nrm_le hh U.zero_mem (by
      intro l hl x
      have : sY_nab l (0 + 0 : sY_Site d → ℝ) x = 0 := by
        have := inf_nab_smul l 0 (0 : sY_Site d → ℝ) x
        simpa using this
      rw [this]; simp)) (inf_nrm_nonneg hh _))
    (fun f g => le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨u, hu, hu'⟩ := inf_nrm_lt hh hR hU (show inf_nrm P h R U f < inf_nrm P h R U f + ε / 2 by linarith)
      obtain ⟨v, hv, hv'⟩ := inf_nrm_lt hh hR hU (show inf_nrm P h R U g < inf_nrm P h R U g + ε / 2 by linarith)
      refine (inf_nrm_le hh (U.add_mem hu hv) (A := (inf_nrm P h R U f + ε / 2)
        + (inf_nrm P h R U g + ε / 2)) ?_).trans (by linarith)
      have e : f + g + (u + v) = (f + u) + (g + v) := by abel
      rw [e]; exact inf_Nm_add hu' hv' hR)
    (fun r f => le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨u, hu, hu'⟩ := inf_nrm_lt hh hR hU
        (show inf_nrm P h R U f < inf_nrm P h R U f + ε / (|r| + 1) by linarith [show 0 < ε / (|r| + 1) by positivity])
      refine (inf_nrm_le hh (U.smul_mem r hu) (A := |r| * (inf_nrm P h R U f + ε / (|r| + 1))) ?_).trans ?_
      · rw [← smul_add]; exact inf_Nm_smul hu' r
      · rw [mul_add, Real.norm_eq_abs]
        have : |r| * (ε / (|r| + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg r]
        linarith)

lemma inf_sem_apply (hh : 0 < h) (hR : 0 ≤ R) (hU : inf_van Y ≤ U) (φ : sY_Site d → ℝ) :
    inf_sem P hh hR hU φ = inf_nrm P h R U φ := rfl

/-- `inf_nrm` depends on the field on `Y` only. -/
lemma inf_nrm_congr (hU : inf_van Y ≤ U) {φ ψ : sY_Site d → ℝ} (he : ∀ x ∈ Y, φ x = ψ x) :
    inf_nrm P h R U φ = inf_nrm P h R U ψ := by
  have key : ∀ {φ ψ : sY_Site d → ℝ}, (∀ x ∈ Y, φ x = ψ x) → ∀ A, (∃ u ∈ U, sY_Nm P h R (φ + u) A) →
      ∃ u ∈ U, sY_Nm P h R (ψ + u) A := by
    rintro φ ψ he A ⟨u, hu, hN⟩
    refine ⟨(φ - ψ) + u, U.add_mem (hU fun x hx => by simp [he x hx]) hu, ?_⟩
    have : ψ + ((φ - ψ) + u) = φ + u := by abel
    rwa [this]
  unfold inf_nrm
  congr 1; ext A
  exact ⟨key he A, key (fun x hx => (he x hx).symm) A⟩

lemma inf_nrm_ball (P : ℕ) (hh : 0 < h) (hR : 0 ≤ R) (hU : inf_van Y ≤ U) {φ : sY_Site d → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hφ : ∀ x ∈ Y, |φ x| ≤ B) : inf_nrm P h R U φ ≤ (1 + 2 * R) ^ P / h * B := by
  obtain ⟨u, hu, hN⟩ := inf_nrm_ex P hh hR hU hB hφ
  exact inf_nrm_le hh hu hN

lemma inf_abs_le_van (hh : 0 < h) (hR : 0 ≤ R) (φ : sY_Site d → ℝ) {x : sY_Site d} (hx : x ∈ Y) :
    |φ x| ≤ h * inf_nrm P h R (inf_van Y) φ := by
  rw [← div_le_iff₀' hh]
  refine le_csInf (inf_nrm_nonempty P hh hR le_rfl φ) ?_
  rintro A ⟨u, hu, hN⟩
  rw [div_le_iff₀' hh]
  have := sY_nm_zero hN x
  rwa [Pi.add_apply, hu x hx, add_zero] at this

/-- The unit of the field is a factor. -/
lemma inf_nrm_scale (hh : 0 < h) {v : ℝ} (hv : 0 < v) (hR : 0 ≤ R) (hU : inf_van Y ≤ U)
    (φ : sY_Site d → ℝ) : inf_nrm P (v * h) R U φ = v⁻¹ * inf_nrm P h R U φ := by
  have e : ∀ (f : sY_Site d → ℝ) A, sY_Nm P (v * h) R f A ↔ sY_Nm P h R f (v * A) := fun f A => by
    simp only [sY_Nm, show v * h * A = h * (v * A) by ring]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) ?_
  · obtain ⟨u, hu, hN⟩ := inf_nrm_lt hh hR hU
      (show inf_nrm P h R U φ < inf_nrm P h R U φ + v * ε by linarith [mul_pos hv hε])
    refine inf_nrm_le (by positivity) hu ((e _ _).2 ?_)
    convert hN using 1; field_simp
  · refine le_csInf (inf_nrm_nonempty P (by positivity) hR hU φ) ?_
    rintro A ⟨u, hu, hN⟩
    rw [inv_mul_le_iff₀ hv]
    exact inf_nrm_le hh hu ((e _ _).1 hN)

end nrm

/-! ### The seminorm on the fields on `Y` -/

section low
variable {Y : Finset (sY_Site d)}
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- `‖·‖_(h,Φ(Y))` on the finite-dimensional space of the fields on `Y`. -/
noncomputable def inf_p (P : ℕ) (Y : Finset (sY_Site d)) (hh : 0 < h) (hR : 0 ≤ R) :
    Seminorm ℝ (Y → ℝ) := (inf_sem P hh hR (le_refl (inf_van Y))).comp (sY_ext Y)

lemma inf_ext_res (φ : sY_Site d → ℝ) : ∀ x ∈ Y, sY_ext Y (sY_res Y φ) x = φ x :=
  fun _ hx => sY_ext_res φ hx

lemma inf_res_ext (ψ : Y → ℝ) : sY_res Y (sY_ext Y ψ) = ψ := by
  funext y; simp [sY_res, sY_ext]

lemma inf_p_res (hh : 0 < h) (hR : 0 ≤ R) (φ : sY_Site d → ℝ) :
    inf_p P Y hh hR (sY_res Y φ) = inf_nrm P h R (inf_van Y) φ :=
  inf_nrm_congr le_rfl (inf_ext_res φ)

lemma inf_p_norm (hh : 0 < h) (hR : 0 ≤ R) (ψ : Y → ℝ) : ‖ψ‖ ≤ h * inf_p P Y hh hR ψ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hh.le (apply_nonneg _ _))).2 fun y => ?_
  have := inf_abs_le_van (P := P) (Y := Y) hh hR (sY_ext Y ψ) y.2
  have h2 : sY_ext Y ψ y = ψ y := by simp [sY_ext]
  rw [h2] at this
  exact this

lemma inf_p_scale (hh : 0 < h) (hR : 0 ≤ R) {v : ℝ≥0} (hv : 0 < v) (hvh : 0 < (v : ℝ) * h) :
    inf_p P Y hvh hR = v⁻¹ • inf_p P Y hh hR := by
  ext ψ
  rw [smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv]
  exact inf_nrm_scale hh (by exact_mod_cast hv) hR le_rfl _

/-- `F` depends on the field in the finite set `Y` only, and it is a smooth function of it. -/
structure inf_On (Y : Finset (sY_Site d)) (F : (sY_Site d → ℝ) → A) : Prop where
  dep : ∀ φ ψ : sY_Site d → ℝ, (∀ x ∈ Y, φ x = ψ x) → F φ = F ψ
  smooth : ContDiff ℝ ∞ fun ψ : Y → ℝ => F (sY_ext Y ψ)

lemma inf_On.res {F : (sY_Site d → ℝ) → A} (hF : inf_On Y F) (φ : sY_Site d → ℝ) :
    F (sY_ext Y (sY_res Y φ)) = F φ := hF.dep _ _ (inf_ext_res φ)

/-- A larger region may be used. -/
lemma inf_On.mono {F : (sY_Site d → ℝ) → A} (hF : inf_On Y F) {Y' : Finset (sY_Site d)} (hY : Y ⊆ Y') :
    inf_On Y' F := by
  refine ⟨fun φ ψ he => hF.dep _ _ fun x hx => he x (hY hx), ?_⟩
  have h1 : (fun ψ : Y' → ℝ => F (sY_ext Y' ψ))
      = (fun ψ : Y → ℝ => F (sY_ext Y ψ)) ∘ fun ψ : Y' → ℝ => fun y : Y => ψ ⟨y, hY y.2⟩ := by
    funext ψ
    refine hF.dep _ _ fun x hx => ?_
    simp [sY_ext, hx, hY hx]
  rw [h1]
  refine hF.smooth.comp ?_
  fun_prop

lemma inf_On.sub {F G : (sY_Site d → ℝ) → A} (hF : inf_On Y F) (hG : inf_On Y G) :
    inf_On Y fun φ => F φ - G φ :=
  ⟨fun φ ψ he => by rw [hF.dep φ ψ he, hG.dep φ ψ he], hF.smooth.sub hG.smooth⟩

/-- `‖DⁿF(φ)‖_h` on the infinite lattice. -/
noncomputable def inf_D (P : ℕ) (h R : ℝ) (F : (sY_Site d → ℝ) → A) (n : ℕ) (φ : sY_Site d → ℝ) :
    ℝ≥0∞ :=
  ⨆ f : Fin n → sY_Site d → ℝ, ⨆ _ : ∀ i, sY_Nm P h R (f i) 1,
    ‖iteratedFDeriv ℝ n (fun x : PiLp 1 (fun _ : Fin n => ℝ) => F (φ + ∑ i, x i • f i)) 0
      fun i => PiLp.single 1 i 1‖ₑ

/-- `‖F‖_(h,T(φ))` on the infinite lattice. -/
noncomputable def inf_T (P : ℕ) (h R : ℝ) (F : (sY_Site d → ℝ) → A) (φ : sY_Site d → ℝ) : ℝ≥0∞ :=
  ∑' n, (n.factorial : ℝ≥0∞)⁻¹ * inf_D P h R F n φ

lemma inf_deriv_eq {F : (sY_Site d → ℝ) → A} (hF : inf_On Y F) {n : ℕ} (φ : sY_Site d → ℝ)
    (f : Fin n → sY_Site d → ℝ) :
    iteratedFDeriv ℝ n (fun x : PiLp 1 (fun _ : Fin n => ℝ) => F (φ + ∑ i, x i • f i)) 0
        (fun i => PiLp.single 1 i 1)
      = iteratedFDeriv ℝ n (fun ψ : Y → ℝ => F (sY_ext Y ψ)) (sY_res Y φ) fun i => sY_res Y (f i) := by
  have h1 : (fun x : PiLp 1 (fun _ : Fin n => ℝ) => F (φ + ∑ i, x i • f i))
      = fun x => (fun ψ : Y → ℝ => F (sY_ext Y ψ)) (sY_res Y φ + norm_L (fun i => sY_res Y (f i)) x) := by
    funext x
    refine hF.dep _ _ fun y hy => ?_
    rw [norm_L_apply]
    simp [sY_ext, sY_res, hy, Finset.sum_apply]
  rw [h1, norm_pull_apply _ (hF.smooth.of_le (by exact_mod_cast le_top))]
  simp only [norm_L_single]

theorem inf_D_eq (hh : 0 < h) (hR : 0 ≤ R) {F : (sY_Site d → ℝ) → A} (hF : inf_On Y F) (n : ℕ)
    (φ : sY_Site d → ℝ) : inf_D P h R F n φ
      = norm_D (inf_p P Y hh hR) (fun ψ : Y → ℝ => F (sY_ext Y ψ)) n (sY_res Y φ) := by
  refine le_antisymm (iSup₂_le fun f hf => ?_) (norm_D_le fun g hg => ?_)
  · rw [inf_deriv_eq hF]
    refine norm_le_D _ _ _ _ fun i => ?_
    rw [inf_p_res]
    exact inf_nrm_le hh (inf_van Y).zero_mem (by simpa using hf i)
  · set T := iteratedFDeriv ℝ n (fun ψ : Y → ℝ => F (sY_ext Y ψ)) (sY_res Y φ) with hT
    have key : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ n * ‖T g‖) ≤ inf_D P h R F n φ := by
      intro t ht
      have h1 : ∀ i, inf_nrm P h R (inf_van Y) (sY_ext Y (t • g i)) < 1 := fun i => by
        have h2 : inf_p P Y hh hR (t • g i) ≤ t * 1 := by
          rw [map_smul_eq_mul, Real.norm_of_nonneg ht.1.le]
          have := hg i
          have := ht.1
          gcongr
        exact lt_of_le_of_lt h2 (by linarith [ht.2])
      choose u hu hN using fun i => inf_nrm_lt hh hR le_rfl (h1 i)
      have h3 := le_iSup₂_of_le (f := fun (f : Fin n → sY_Site d → ℝ) (_ : ∀ i, sY_Nm P h R (f i) 1) =>
        ‖iteratedFDeriv ℝ n (fun x : PiLp 1 (fun _ : Fin n => ℝ) => F (φ + ∑ i, x i • f i)) 0
          fun i => PiLp.single 1 i 1‖ₑ) (fun i => sY_ext Y (t • g i) + u i) hN le_rfl
      refine le_trans (le_of_eq ?_) h3
      rw [inf_deriv_eq hF]
      have h4 : (fun i => sY_res Y (sY_ext Y (t • g i) + u i)) = fun i => t • g i := by
        funext i y
        simp [sY_res, sY_ext, hu i y y.2]
      rw [h4, ← hT, ContinuousMultilinearMap.map_smul_univ, ← ofReal_norm, norm_smul]
      simp [abs_of_pos ht.1]
    have h5 : Tendsto (fun t : ℝ => ENNReal.ofReal (t ^ n * ‖T g‖)) (𝓝[<] 1) (𝓝 (ENNReal.ofReal (1 ^ n * ‖T g‖))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      exact ((by fun_prop : Continuous fun t : ℝ => t ^ n * ‖T g‖).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_pow, one_mul, ofReal_norm] at h5
    exact le_of_tendsto h5 (Filter.eventually_of_mem (Ioo_mem_nhdsLT one_pos) key)

/-- The Taylor norm on `ℤ^d` is that of the finite-dimensional space of the fields on `Y`. -/
theorem inf_T_eq (hh : 0 < h) (hR : 0 ≤ R) {F : (sY_Site d → ℝ) → A} (hF : inf_On Y F)
    (φ : sY_Site d → ℝ) : inf_T P h R F φ
      = norm_T (inf_p P Y hh hR) (fun ψ : Y → ℝ => F (sY_ext Y ψ)) (sY_res Y φ) :=
  tsum_congr fun n => by rw [inf_D_eq hh hR hF, norm_A]

/-- Values are bounded by the norm. -/
theorem inf_enorm_le_T (P : ℕ) (hh : 0 < h) (hR : 0 ≤ R) {F : (sY_Site d → ℝ) → A} (hF : inf_On Y F)
    (φ : sY_Site d → ℝ) : ‖F φ‖ₑ ≤ inf_T P h R F φ := by
  rw [inf_T_eq hh hR hF]
  have := norm_enorm_le_T (inf_p P Y hh hR) (fun ψ : Y → ℝ => F (sY_ext Y ψ)) (sY_res Y φ)
  simp only [hF.res φ] at this
  exact this

/-! ### Translations -/

/-- The field `x ↦ φ(x + v)`. -/
def inf_sh (v : sY_Site d) (φ : sY_Site d → ℝ) : sY_Site d → ℝ := fun x => φ (x + v)

lemma inf_nab_sh (l : List (Bool × Fin d)) (v : sY_Site d) (f : sY_Site d → ℝ) (x : sY_Site d) :
    sY_nab l (inf_sh v f) x = sY_nab l f (x + v) := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih =>
    simp only [sY_nab]
    rw [← ih]
    congr 1; funext y; simp only [inf_sh]; congr 2; abel

lemma inf_Nm_sh {f : sY_Site d → ℝ} {a : ℝ} (hf : sY_Nm P h R f a) (v : sY_Site d) :
    sY_Nm P h R (inf_sh v f) a := fun l hl x => by rw [inf_nab_sh]; exact hf l hl _

/-- The norm is invariant under translations. -/
theorem inf_T_sh (F : (sY_Site d → ℝ) → A) (v : sY_Site d) (φ : sY_Site d → ℝ) :
    inf_T P h R (fun ψ => F (inf_sh v ψ)) φ = inf_T P h R F (inf_sh v φ) := by
  refine tsum_congr fun n => ?_
  congr 1
  have e : ∀ (f : Fin n → sY_Site d → ℝ) (x : PiLp 1 (fun _ : Fin n => ℝ)),
      inf_sh v (φ + ∑ i, x i • f i) = inf_sh v φ + ∑ i, x i • inf_sh v (f i) := fun f x => by
    funext y; simp [inf_sh, Finset.sum_apply]
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_le fun f hf => ?_)
  · simp only [e]
    exact le_iSup₂_of_le (fun i => inf_sh v (f i)) (fun i => inf_Nm_sh (hf i) v) le_rfl
  · refine le_iSup₂_of_le (fun i => inf_sh (-v) (f i)) (fun i => inf_Nm_sh (hf i) (-v)) ?_
    simp only [e]
    have : ∀ i, inf_sh v (inf_sh (-v) (f i)) = f i := fun i => by funext y; simp [inf_sh]
    simp only [this]; rfl

end low

end Rg
