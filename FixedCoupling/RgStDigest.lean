import FixedCoupling.RgCon6
import FixedCoupling.RgSob4
/-!
Small checked bridges for the interface digest `new/digest_norms.md`.

* `sd_Alg p φ`: the smooth `F : E → ℂ` with `‖F‖_(T(φ)) < ∞`, a subring, and `sd_N p φ`, the Taylor norm at `φ` as a
  `RingSeminorm` on it: the form in which `RgBnd*` want the norm.
* `sd_T_csmul`: homogeneity for complex scalars.
* `sd_loc_congr`: `sY_loc` depends on the germ of `F` at zero field only.
* `sd_T2_small`: `con_T2_small_complex` on a torus of side `M` with a proof of `M = n r`.
-/
open scoped NNReal ContDiff Topology
open Finset
local notation "ℝ≥0∞" => ENNReal
namespace Rg
section alg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth functions with finite Taylor norm at `φ`. -/
def sd_Alg (p : Seminorm ℝ E) (φ : E) : Subring (E → ℂ) where
  carrier := {F | ContDiff ℝ ∞ F ∧ norm_T p F φ ≠ ⊤}
  mul_mem' := fun {F G} hF hG => ⟨hF.1.mul hG.1,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hF.2 hG.2) (norm_T_mul_le p hF.1 hG.1 φ)⟩
  add_mem' := fun {F G} hF hG => ⟨hF.1.add hG.1,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hF.2, hG.2⟩) (norm_T_add_le p hF.1 hG.1 φ)⟩
  one_mem' := ⟨contDiff_const, by
    have := norm_T_const p (1 : ℂ) φ
    change norm_T p (fun _ => (1 : ℂ)) φ ≠ ⊤
    rw [this]; simp⟩
  zero_mem' := ⟨contDiff_const, by
    have := norm_T_const p (0 : ℂ) φ
    change norm_T p (fun _ => (0 : ℂ)) φ ≠ ⊤
    rw [this]; simp⟩
  neg_mem' := fun {F} hF => ⟨hF.1.neg, by
    change norm_T p (fun y => -F y) φ ≠ ⊤
    rw [norm_T_neg]; exact hF.2⟩

/-- The Taylor norm at `φ` as a ring seminorm. -/
noncomputable def sd_N (p : Seminorm ℝ E) (φ : E) : RingSeminorm (sd_Alg p φ) where
  toFun F := (norm_T p F.1 φ).toReal
  map_zero' := by
    have := norm_T_const p (0 : ℂ) φ
    change (norm_T p (fun _ => (0 : ℂ)) φ).toReal = 0
    rw [this]; simp
  add_le' F G := by
    rw [← ENNReal.toReal_add F.2.2 G.2.2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨F.2.2, G.2.2⟩) (norm_T_add_le p F.2.1 G.2.1 φ)
  neg' F := by
    change (norm_T p (fun y => -F.1 y) φ).toReal = _
    rw [norm_T_neg]
  mul_le' F G := by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top F.2.2 G.2.2) (norm_T_mul_le p F.2.1 G.2.1 φ)

/-- Homogeneity for complex scalars. -/
theorem sd_T_csmul (p : Seminorm ℝ E) {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (c : ℂ) (φ : E) :
    norm_T p (fun y => c * F y) φ = ‖c‖ₑ * norm_T p F φ := by
  have key : ∀ (c : ℂ) (G : E → ℂ), ContDiff ℝ ∞ G →
      norm_T p (fun y => c * G y) φ ≤ ‖c‖ₑ * norm_T p G φ := fun c G hG => by
    have := norm_T_mul_le p (F₁ := fun _ => c) contDiff_const hG φ
    rwa [norm_T_const] at this
  refine le_antisymm (key c F hF) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h := key c⁻¹ (fun y => c * F y) (contDiff_const.mul hF)
  simp only [inv_mul_cancel_left₀ hc] at h
  calc ‖c‖ₑ * norm_T p F φ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * norm_T p (fun y => c * F y) φ) := by gcongr
    _ = _ := by rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc]; simp
end alg

/-- `Loc` depends on the germ at zero field only. -/
theorem sd_loc_congr {d : ℕ} {Y : Finset (sY_Site d)} (X : Finset (sY_Site d)) {F G : (Y → ℝ) → ℝ}
    (h : F =ᶠ[𝓝 0] G) : sY_loc X F = sY_loc X G := by
  have e : ∀ n f, sY_pr n F f = sY_pr n G f := fun n f => by
    unfold sY_pr; rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]
  funext S; cases S <;> simp only [sY_loc, e, h.eq_of_nhds]

/-- The block of a site, for a torus of any side. -/
def sd_blk {M : ℕ} (n r : ℕ) (t : norm_Site 4 M) : Fin 4 → ZMod n := fun i => (((t i).val / r : ℕ) : ZMod n)

/-- (T2) for small polymers, on a torus whose side is only provably `n r`. -/
theorem sd_T2_small {P : ℕ} (hP : 3 ≤ P) : ∃ C : ℝ, 0 < C ∧
    ∀ (M n r : ℕ) [NeZero M] [NeZero n] (_ : M = n * r) (h h' L : ℝ≥0), 194 ≤ n → h ≠ 0 → h' ≠ 0 → 2 ≤ L →
    h' / h ≤ 2 / L →
    ∀ X : Finset (Fin 4 → ZMod n), Small (clos_torus n) X → ∀ b0 ∈ X,
    ∀ F : (norm_Site 4 M → ℝ) → ℂ, ContDiff ℝ ∞ F → (∀ φ, F (-φ) = F φ) →
    norm_Dep F {t | sd_blk n r t ∈ con_sq X} → ∀ φ : norm_Site 4 M → ℝ,
    norm_T (norm_Phi h' (L * r) P)
        (fun ψ => F ψ - con_LocC (con_covT r b0 30 (con_sq X)) (con_covT r b0 15 X) F ψ) φ ≤
      ENNReal.ofReal (C * ((L : ℝ) ^ 5)⁻¹) *
        (1 + ENNReal.ofReal (norm_PhiY h' (L * r) P {t | sd_blk n r t ∈ con_sq X} φ)) ^ 5 *
          ⨆ t ∈ Set.Icc (0 : ℝ) 1, norm_T (norm_Phi h r P) F (t • φ) := by
  obtain ⟨C, hC, H⟩ := con_T2_small_complex hP
  refine ⟨C, hC, ?_⟩
  intro M n r _ _ e
  subst e
  exact fun h h' L => H n r h h' L

/-- The case of the text: `M = L^N`, `n = L^(N-j)`, `r = L^j`. -/
example (L N j : ℕ) (h : j ≤ N) : L ^ N = L ^ (N - j) * L ^ j := (pow_sub_mul_pow L h).symm
end Rg
