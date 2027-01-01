import RealTime.WickHowe
import RealTime.WickTemp
import RealTime.WickNucH

/-!
# The field operators on de Sitter and anti-de Sitter space

`curved_field`: for every theory as in `Particle` and `FreeTheory` with a two-point function that solves the Klein–Gordon equation and tends to zero at infinity there are field operators as in `CurvedField`.
Nothing else is used of the theory.
-/

open Filter Topology FlatTriviality MeasureTheory
open scoped Matrix ComplexConjugate Distributions BoundedContinuousFunction

namespace RealTime.Wick

open DSTriviality.Mink

variable {S : Space} {W : ℂ → ℂ} {Δ : ℤ} {E : Euclid} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : E.T → K}

/-- The translations leave all compact sets. -/
lemma trans_inf (S : Space) : Tendsto (trans S) atTop (cocompact (Matrix (Fin 5) (Fin 5) ℝ)) := by
  obtain ⟨i, j, h⟩ : ∃ i j, ∀ a, trans S a i j = a := by
    cases S
    · exact ⟨0, 1, fun a => by simp [trans]⟩
    · exact ⟨1, 3, fun a => by simp [trans]⟩
  have c : Continuous fun M : Matrix (Fin 5) (Fin 5) ℝ => M i j := by fun_prop
  refine Tendsto.mono_right (tendsto_comap_iff.2 ?_) (comap_cocompact_le c)
  have : (fun M : Matrix (Fin 5) (Fin 5) ℝ => M i j) ∘ trans S = id := funext h
  rw [this]; exact atTop_le_cocompact

/-! ### The field -/

variable [CompleteSpace K] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : K → H} {Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H} {Φ : TestFn → H →L[ℂ] H}

/-- **The field operators on the curved spaces.** -/
theorem curved_field (kg : KleinGordon S W) (hW : Tendsto W (Bornology.cobounded ℂ) (𝓝 0)) (P : Particle S W Δ E k w U q) (T : FreeTheory S E w U q e Γ Φ) :
    ∃ (D : Submodule ℂ H) (φ : TestFn → D →ₗ[ℂ] D) (Ω₀ : D), CurvedField S w Γ Φ (e 0) D φ Ω₀ := by
  have F : Fock e := ⟨T.e_inner, T.e_dense⟩
  have hΦ : ∀ f, Φ f = Wey e (Complex.I • w f) := fun f => F.ext fun ψ => by
    rw [T.Φ_e, Wey_e F, norm_smul, Complex.norm_I, one_mul]
  have hΓ : ∀ Λ, Isom S Λ → Γ Λ = Gam e (U Λ) := fun Λ h => F.ext fun ψ => by rw [T.Γ_e Λ h, Gam_e F (P.U_unitary Λ h)]
  have ops := field_ops F w P.w_add P.w_smul hΦ T.Φ_cyclic
  refine ⟨dom F w, fld F w, vcD F w, ops, fun f g h => ?_, fun Λ hΛ x hx => ?_, fun Λ f f' hΛ c x y hxy => ?_, fun Λ l l' hΛ h => ?_, fun f g h => fld_comm F (w_real P h),
    fun f => fld_zero F (w_kg kg P f), fun B x => (ph_cont F x).comp (w_cont kg P B),
    fun B => tempered_of ops (toTestL B) (((w_cont kg P B).comp continuous_fst).inner ((w_cont kg P B).comp continuous_snd)), fun B n => ?_, fun ι L Λ hΛ inf l m m' hm => ?_, fun ι L Λ hΛ inf x y => ?_, trans_isom S, trans_inf S⟩
  · refine LinearMap.ext fun x => Subtype.ext ?_
    have a : inc F w (fld F w f x) = inc F w (fld F w g x) := by rw [inc_fld, inc_fld, w_surface P h]
    exact congrArg (fun z : fin e => (z : H)) a
  · rw [hΓ Λ hΛ]
    exact Gam_dom F (P.U_unitary Λ hΛ) (fun f => (P.carried Λ f hΛ).imp fun f' c => P.cov Λ f f' hΛ c) hx
  · rw [hΓ Λ hΛ] at hxy ⊢
    exact Gam_fld F (P.U_unitary Λ hΛ) (P.cov Λ f f' hΛ c) hxy
  · exact wm_inv F (P.U_unitary Λ hΛ) (h.imp fun f f' c => P.cov Λ f f' hΛ c)
  · refine nuclear_comp (w := fun B (f : Fin n → 𝓓_{B}(Fin 5 → ℝ, ℝ)) => wightman (fld F w) (vcD F w) (List.ofFn fun i => toTest (f i))) (fun B B' f f' h => ?_)
      (fun B => tempered_of ops (toTestL B) (((w_cont kg P B).comp continuous_fst).inner ((w_cont kg P B).comp continuous_snd)) n) B
    have : (fun i => toTest (f i)) = fun i => toTest (f' i) := funext fun i => Subtype.ext (funext fun x => h i x)
    simp only [this]
  · exact wm_cluster F (fun i => P.U_unitary _ (hΛ i)) (howe P.U_unitary P.U_one P.U_mul P.U_cont (w_decay hW P) hΛ inf) l m fun i => (hm i).imp fun f f' c => P.cov _ f f' (hΛ i) c
  · simp only [fun i => hΓ (Λ i) (hΛ i)]
    exact cluster F (fun i => P.U_unitary _ (hΛ i)) (howe P.U_unitary P.U_one P.U_mul P.U_cont (w_decay hW P) hΛ inf) x y

/-- `Continues` with the field operators added. -/
theorem continues_field {Z : Set (ℕ → E.T → ℂ)} (h : Continues S W Δ E) (hW : Tendsto W (Bornology.cobounded ℂ) (𝓝 0))
    (hZ : ∀ z ∈ Z, ∀ f g, E.pos f → E.pos g → Tendsto (fun n => z n (g - E.refl f)) atTop (𝓝 (Real.exp (-(E.cov (g - E.refl f) (g - E.refl f)) / 2)))) : ContinuesField S W Δ E Z := by
  obtain ⟨kg, K, i1, i2, i3, k, w, U, q, P, H, j1, j2, j3, e, Γ, Φ, T⟩ := h
  exact ⟨kg, K, i1, i2, i3, k, w, U, q, P, H, j1, j2, j3, e, Γ, Φ, T, curved_field kg hW P T, fun z hz f g hf hg => by rw [T.rec_inner f g hf hg]; exact hZ z hz f g hf hg⟩

end RealTime.Wick
