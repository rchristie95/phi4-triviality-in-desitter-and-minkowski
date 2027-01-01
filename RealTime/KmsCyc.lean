import RealTime.KmsMix
import DSTriviality.FockRec
import DSTriviality.CurvVec

/-!
# Cyclic and separating vectors, and return to equilibrium for the whole von Neumann algebra

* `Weyl.cyclic`: if the vectors `w f`, `f ∈ P`, are total in the one-particle space, then the vectors `Φ f Ω` are total in the Fock space.
* `separating`: an operator of a von Neumann algebra that annihilates a vector which is cyclic for commuting operators is zero.
* `Weyl.relax_vN`: return to equilibrium for all operators of the von Neumann algebra.
* `stationary`: a state in which the expectations do not depend on time is the vacuum.
-/

open Set Filter Topology Complex
open scoped ComplexConjugate

namespace RealTime.Kms

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Limits of matrix elements of bounded families, in the right argument. -/
lemma lim_right {F : Filter ℝ} {T : ℝ → H →L[ℂ] H} {C : ℝ} (hT : ∀ s x, ‖T s x‖ ≤ C * ‖x‖) {A : Set H} (d : Dense (Submodule.span ℂ A : Set H)) {x v : H}
    (h : ∀ a ∈ A, Tendsto (fun s => inner ℂ x (T s a)) F (𝓝 (inner ℂ v a))) (y : H) : Tendsto (fun s => inner ℂ x (T s y)) F (𝓝 (inner ℂ v y)) := by
  have sp : ∀ a ∈ Submodule.span ℂ A, Tendsto (fun s => inner ℂ x (T s a)) F (𝓝 (inner ℂ v a)) := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha => exact h a ha
    | zero => simpa using tendsto_const_nhds
    | add b b' _ _ h1 h2 => simpa only [map_add, inner_add_right] using h1.add h2
    | smul r b _ h1 => simpa only [map_smul, inner_smul_right] using h1.const_mul r
  refine tendsto_approx fun ε e0 => ?_
  have q0 : 0 < ‖x‖ * |C| + ‖v‖ + 1 := by positivity
  obtain ⟨a, ha, ya⟩ := Metric.mem_closure_iff.1 (d y) (ε / (‖x‖ * |C| + ‖v‖ + 1)) (by positivity)
  rw [dist_eq_norm] at ya
  have k := (le_div_iff₀ q0).1 ya.le
  have n := norm_nonneg (y - a)
  have k1 : 0 ≤ ‖x‖ * |C| * ‖y - a‖ := by positivity
  have k2 : 0 ≤ ‖v‖ * ‖y - a‖ := by positivity
  refine ⟨_, _, sp a ha, fun s => ?_, ?_⟩
  · rw [← inner_sub_right, ← map_sub]
    calc ‖inner ℂ x (T s (y - a))‖ ≤ ‖x‖ * (C * ‖y - a‖) := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hT s _) (norm_nonneg x))
      _ ≤ ‖x‖ * (|C| * ‖y - a‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) n) (norm_nonneg x)
      _ ≤ ε := by nlinarith
  · rw [← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans (by nlinarith)

/-- **Separating**: an operator that commutes with all `C ∈ 𝔅`, where the vectors `C Ω` are total, is zero if it annihilates `Ω`. -/
theorem separating {𝔅 : Set (H →L[ℂ] H)} {Ω : H} (d : Dense (Submodule.span ℂ ((fun C : H →L[ℂ] H => C Ω) '' 𝔅) : Set H)) {A : H →L[ℂ] H} (c : ∀ C ∈ 𝔅, A * C = C * A) (z : A Ω = 0) : A = 0 := by
  refine ContinuousLinearMap.ext_on d ?_
  rintro _ ⟨C, hC, rfl⟩
  have := congrArg (fun B : H →L[ℂ] H => B Ω) (c C hC)
  refine (show A (C Ω) = C (A Ω) from this).trans ?_
  rw [z, map_zero]; rfl

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {T : Type*} [AddCommGroup T]
variable {w : T → K} {V : ℝ → K →L[ℂ] K} {e : K → H} {Γ : ℝ → H →L[ℂ] H} {Φ : T → H →L[ℂ] H} (F : Weyl w V e Γ Φ)
include F

/-- **The vacuum is cyclic** for the fields of a real space of test functions whose vectors are total in the one-particle space. -/
theorem Weyl.cyclic [CompleteSpace H] [CompleteSpace K] (de : Dense (Submodule.span ℂ (Set.range e) : Set H)) {P : Set T} (R : Submodule ℝ K) (hR : (R : Set K) = w '' P) (h : ∀ ψ : K, (∀ f ∈ P, inner ℂ (w f) ψ = 0) → ψ = 0) :
    Dense (Submodule.span ℂ ((fun f => Φ f (e 0)) '' P) : Set H) := by
  have FJ : DSTriviality.Mink.Fock e := ⟨F.e_inner, de⟩
  refine DSTriviality.Mink.dense_of_orth fun ψ hψ => ?_
  let R' : Submodule ℝ K := R.map ((Complex.I • (1 : K →L[ℂ] K)).restrictScalars ℝ : K →ₗ[ℝ] K)
  have d := FJ.total R' (DSTriviality.Mink.dense_of_orth fun χ hχ => h χ fun f hf => by
    have := hχ (Complex.I • w f) ⟨w f, by rw [hR]; exact ⟨f, hf, rfl⟩, rfl⟩
    rw [inner_smul_left] at this
    exact (mul_eq_zero.1 this).resolve_left (by simp))
  have z : ∀ x ∈ Submodule.span ℂ (e '' (R' : Set K)), inner ℂ x ψ = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hx
      rw [hR] at hr
      obtain ⟨f, hf, rfl⟩ := hr
      have := hψ _ ⟨f, hf, rfl⟩
      simp only [F.vac, inner_smul_left] at this
      exact (mul_eq_zero.1 this).resolve_left ((map_ne_zero _).2 (Complex.exp_ne_zero _))
    | zero => exact inner_zero_left _
    | add a b _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul c a _ h1 => rw [inner_smul_left, h1, mul_zero]
  have q : IsClosed {x : H | inner ℂ x ψ = 0} := isClosed_eq (by fun_prop) continuous_const
  exact inner_self_eq_zero.1 (closure_minimal (fun x hx => z x hx) q (d ψ))

lemma Weyl.star_range' [CompleteSpace H] (P : AddSubgroup T) : ∀ a ∈ Φ '' P, star a ∈ Φ '' P := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨-f, P.neg_mem hf, by rw [ContinuousLinearMap.star_eq_adjoint, F.adjoint]⟩

/-- The time translations carry the von Neumann algebra of `P` into itself if they carry `P` into itself. -/
lemma Weyl.flow {P : Set T} (mv : ∀ s, ∀ f ∈ P, ∃ f' ∈ P, Γ s * Φ f = Φ f' * Γ s) (s : ℝ) {B : H →L[ℂ] H} (hB : B ∈ vN (Φ '' P)) : Γ s * B * Γ (-s) ∈ vN (Φ '' P) := by
  intro C hC
  have i1 : Γ (-s) * Γ s = 1 := by rw [← F.Γ_grp.add, neg_add_cancel, F.Γ_grp.zero]
  have i3 : Γ s * Γ (-s) = 1 := by rw [← F.Γ_grp.add, add_neg_cancel, F.Γ_grp.zero]
  have c : Γ (-s) * C * Γ s ∈ (Φ '' P).centralizer := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨f', hf', e'⟩ := mv s f hf
    have i2 : Φ f = Γ (-s) * Φ f' * Γ s := by rw [mul_assoc, ← e', ← mul_assoc, i1, one_mul]
    calc Φ f * (Γ (-s) * C * Γ s) = Γ (-s) * Φ f' * (Γ s * Γ (-s)) * C * Γ s := by rw [i2]; simp only [mul_assoc]
      _ = Γ (-s) * (Φ f' * C) * Γ s := by rw [i3, mul_one]; simp only [mul_assoc]
      _ = Γ (-s) * C * (Γ s * Γ (-s)) * Φ f' * Γ s := by rw [hC _ ⟨f', hf', rfl⟩, i3, mul_one]; simp only [mul_assoc]
      _ = Γ (-s) * C * Γ s * Φ f := by rw [i2]; simp only [mul_assoc]
  calc C * (Γ s * B * Γ (-s)) = (Γ s * Γ (-s)) * C * Γ s * B * Γ (-s) := by rw [i3, one_mul]; simp only [mul_assoc]
    _ = Γ s * ((Γ (-s) * C * Γ s) * B) * Γ (-s) := by simp only [mul_assoc]
    _ = Γ s * B * Γ (-s) * C * (Γ s * Γ (-s)) := by rw [hB _ c]; simp only [mul_assoc]
    _ = Γ s * B * Γ (-s) * C := by rw [i3, mul_one]

/-- **Return to equilibrium for the whole von Neumann algebra.**  `P` is carried into itself by the time translations, and the fields of `P'` commute with those of `P`. -/
theorem Weyl.relax_vN [CompleteSpace H] (m : Mixing V) (de : Dense (Submodule.span ℂ (Set.range e) : Set H)) (dΦ : Dense (Submodule.span ℂ (Set.range fun f => Φ f (e 0)) : Set H)) {P P' : Set T}
    (mv : ∀ s, ∀ f ∈ P, ∃ f' ∈ P, Γ s * Φ f = Φ f' * Γ s) (com : ∀ f ∈ P, ∀ g ∈ P', Φ f * Φ g = Φ g * Φ f)
    (cy : Dense (Submodule.span ℂ ((fun f => Φ f (e 0)) '' P') : Set H)) {B : H →L[ℂ] H} (hB : B ∈ vN (Φ '' P)) (x y : H)
    {𝓛 : Filter ℝ} (h𝓛 : 𝓛 = atTop ∨ 𝓛 = atBot) : Tendsto (fun s => inner ℂ x (Γ s (B (Γ (-s) y)))) 𝓛 (𝓝 (inner ℂ x y * inner ℂ (e 0) (B (e 0)))) := by
  -- `Γ s` tends weakly to the projection on the vacuum
  have one : ∀ x y, Tendsto (fun s => inner ℂ x (Γ s y)) 𝓛 (𝓝 (inner ℂ (inner ℂ (e 0) x • e 0) y)) := fun x y => by
    refine lim_right (C := 1) (fun s x => by rw [F.Γ_grp.norm, one_mul]) dΦ ?_ y
    rintro _ ⟨f, rfl⟩
    have := F.relax m de (subset_closure (Submodule.subset_span ⟨f, rfl⟩)) x (e 0) h𝓛
    simp only [F.vac_inv] at this
    rwa [inner_smul_left, inner_conj_symm]
  -- the translates of `B` commute with the fields of `P'`
  have cB : ∀ s, ∀ g ∈ P', ∀ v, Γ s (B (Γ (-s) (Φ g v))) = Φ g (Γ s (B (Γ (-s) v))) := fun s g hg v =>
    (congrArg (fun A : H →L[ℂ] H => A v) (F.flow mv s hB (Φ g) (by rintro _ ⟨f, hf, rfl⟩; exact com f hf g hg))).symm
  have L := lim_right (F := 𝓛) (T := fun s => (Γ s).comp (B.comp (Γ (-s)))) (C := ‖B‖) (x := x) (v := conj (inner ℂ (e 0) (B (e 0))) • x) (fun s v => by
    change ‖Γ s (B (Γ (-s) v))‖ ≤ _
    rw [F.Γ_grp.norm]
    exact (B.le_opNorm _).trans (by rw [F.Γ_grp.norm])) cy ?_ y
  · rw [inner_smul_left, conj_conj, mul_comm] at L; exact L
  · rintro _ ⟨g, hg, rfl⟩
    have t := one (ContinuousLinearMap.adjoint (Φ g) x) (B (e 0))
    rw [inner_smul_left, inner_conj_symm, ContinuousLinearMap.adjoint_inner_left] at t
    rw [inner_smul_left, conj_conj, mul_comm]
    refine t.congr fun s => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have k := cB s g hg (e 0)
    rw [F.vac_inv] at k
    exact (congrArg (inner ℂ x) k).symm

end

/-- If the expectations tend to those of `Ω` and do not depend on time, they are those of `Ω`. -/
lemma stationary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Γ : ℝ → H →L[ℂ] H} {B : H →L[ℂ] H} {Ω x : H}
    (t : Tendsto (fun s => inner ℂ x (Γ s (B (Γ (-s) x)))) atTop (𝓝 (inner ℂ x x * inner ℂ Ω (B Ω)))) (h : ∀ s, inner ℂ x (Γ s (B (Γ (-s) x))) = inner ℂ x (B x)) :
    inner ℂ x (B x) = inner ℂ x x * inner ℂ Ω (B Ω) :=
  tendsto_nhds_unique (tendsto_const_nhds.congr fun s => (h s).symm) t

end RealTime.Kms
