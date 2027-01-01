import RealTime.WickLoc
import RealTime.WickPoin
import RealTime.WickNucG
import RealTime.WickModels
import RealTime.WickTemp
import DSTriviality.BridgeLorentz

/-!
# The field operators on Minkowski space

`mink_field`: the field on the Fock space over `L²(d³p/2|p|)` has all the properties in `MinkowskiField`.
-/

open Filter Topology MeasureTheory FlatTriviality
open scoped ComplexConjugate InnerProductSpace Matrix

namespace RealTime.Wick

open DSTriviality.Mink

/-- Two fields. -/
lemma pairSum_two (c : Fin 2 → Fin 2 → ℂ) : pairSum c Finset.univ = c 0 1 := by
  rw [pairSum_rec (m := 0) (Finset.mem_univ _) fun j _ => Fin.zero_le j, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.sum_singleton, Finset.erase_singleton, pairSum_empty, mul_one]

/-- **Every timelike unit vector that points to the future is the direction of time in some Lorentz frame**: the boost that takes `e₀` to `u`. -/
lemma boost_exists {u : Fin 4 → ℝ} (q : lorentzSq u = 1) (u0 : 0 < u 0) : ∃ Λ, Lorentz Λ ∧ ∀ t : ℝ, Λ *ᵥ timeVec t = t • u := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * (1 + u 0) = 1 := ⟨(1 + u 0)⁻¹, inv_mul_cancel₀ (by positivity)⟩
  have h : u 0 ^ 2 = 1 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by unfold lorentzSq at q; linarith
  have k : c ^ 2 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) + 2 * c = 1 := by
    linear_combination (c * u 0 + 1 - c) * hc - c ^ 2 * h
  have k1 : c * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) = u 0 - 1 := by linear_combination (u 0 - 1) * hc - c * h
  refine ⟨!![u 0, u 1, u 2, u 3; u 1, 1 + c * u 1 * u 1, c * u 1 * u 2, c * u 1 * u 3; u 2, c * u 2 * u 1, 1 + c * u 2 * u 2, c * u 2 * u 3; u 3, c * u 3 * u 1, c * u 3 * u 2, 1 + c * u 3 * u 3], ⟨?_, ?_⟩, fun t => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [metric, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply]
    · linear_combination h
    · linear_combination (-u 1) * k1
    · linear_combination (-u 2) * k1
    · linear_combination (-u 3) * k1
    · linear_combination (-u 1) * k1
    · linear_combination (-(u 1 * u 1)) * k
    · linear_combination (-(u 1 * u 2)) * k
    · linear_combination (-(u 1 * u 3)) * k
    · linear_combination (-u 2) * k1
    · linear_combination (-(u 2 * u 1)) * k
    · linear_combination (-(u 2 * u 2)) * k
    · linear_combination (-(u 2 * u 3)) * k
    · linear_combination (-u 3) * k1
    · linear_combination (-(u 3 * u 1)) * k
    · linear_combination (-(u 3 * u 2)) * k
    · linear_combination (-(u 3 * u 3)) * k
  · simpa using u0
  · ext i; fin_cases i <;> simp [timeVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm]

/-! ### The theorem -/

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : OneP → H}

/-- The spectral condition in a Lorentz frame. -/
lemma spec_frame (F : Fock e) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (l : Lorentz Λ) (x y : H) : ∃ G : ℂ → ℂ, ContinuousOn G {z | 0 ≤ z.im} ∧ DifferentiableOn ℂ G {z | 0 < z.im} ∧
    (∀ z, 0 ≤ z.im → ‖G z‖ ≤ ‖x‖ * ‖y‖) ∧ ∀ t : ℝ, G t = inner ℂ x (Gam e (U (Λ *ᵥ timeVec t) 1) y) := by
  have O := free_field F
  have E := O.rec_evol
  have li := Lor.inv l
  have u : Λ * Λ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (Lor.det l)
  have sp : ∀ t : ℝ, Gam e (U (Λ *ᵥ timeVec t) 1) = Gam e (U 0 Λ) * (DSTriviality.Mink.Ev fun ψ => e (Complex.I • ψ)) (Complex.I * ((-t : ℝ) : ℂ)) * Gam e (U 0 Λ⁻¹) := fun t => by
    rw [← O.Γ_time (-t), neg_neg, O.Γ_mul _ _ _ _ l lor_one, O.Γ_mul _ _ _ _ (Lor.mul l lor_one) li, mul_one, zero_add, Matrix.mulVec_zero, add_zero, u]
  set V := DSTriviality.Mink.Ev fun ψ => e (Complex.I • ψ) with hV
  have iso : ∀ x, ‖Gam e (U 0 Λ) x‖ = ‖x‖ := fun x => by rw [@norm_eq_sqrt_re_inner ℂ, Gam_iso F (U_iso l 0), ← @norm_eq_sqrt_re_inner ℂ]
  have iso' : ∀ x, ‖Gam e (U 0 Λ⁻¹) x‖ = ‖x‖ := fun x => by rw [@norm_eq_sqrt_re_inner ℂ, Gam_iso F (U_iso li 0), ← @norm_eq_sqrt_re_inner ℂ]
  have re : ∀ z : ℂ, (-Complex.I * z).re = z.im := fun z => by simp
  refine ⟨fun z => inner ℂ x (Gam e (U 0 Λ) (V (-Complex.I * z) (Gam e (U 0 Λ⁻¹) y))), ?_, ?_, fun z hz => ?_, fun t => ?_⟩
  · have c := (E.cont (Gam e (U 0 Λ⁻¹) y)).comp (f := fun z : ℂ => -Complex.I * z) (s := {z | 0 ≤ z.im}) (Continuous.continuousOn (by fun_prop)) fun z hz => by
      rw [Set.mem_ofPred_eq, re]; exact hz
    exact ((innerSL ℂ x).continuous.comp (Gam e (U 0 Λ)).continuous).comp_continuousOn c
  · have d : DifferentiableOn ℂ (fun z : ℂ => V (-Complex.I * z)) {z | 0 < z.im} := E.holo.comp (by fun_prop) fun z hz => by
      rw [Set.mem_ofPred_eq, re]; exact hz
    have d2 : DifferentiableOn ℂ (fun z : ℂ => V (-Complex.I * z) (Gam e (U 0 Λ⁻¹) y)) {z | 0 < z.im} := d.clm_apply (differentiableOn_const _)
    exact ((innerSL ℂ x).comp (Gam e (U 0 Λ))).differentiable.comp_differentiableOn d2
  · refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [iso]
    refine (E.contr _ (by rw [re]; exact hz) _).trans_eq (iso' y)
  · change inner ℂ x (Gam e (U 0 Λ) (V (-Complex.I * t) (Gam e (U 0 Λ⁻¹) y))) = inner ℂ x (Gam e (U (Λ *ᵥ timeVec t) 1) y)
    rw [sp t, show -Complex.I * (t : ℂ) = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring]; rfl

omit [CompleteSpace H] in
/-- From the frames to all timelike directions. -/
lemma spec_all {Γ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → H →L[ℂ] H}
    (h : ∀ Λ, Lorentz Λ → ∀ x y : H, ∃ G : ℂ → ℂ, ContinuousOn G {z | 0 ≤ z.im} ∧ DifferentiableOn ℂ G {z | 0 < z.im} ∧ (∀ z, 0 ≤ z.im → ‖G z‖ ≤ ‖x‖ * ‖y‖) ∧
      ∀ t : ℝ, G t = inner ℂ x (Γ (Λ *ᵥ timeVec t) 1 y)) {a : Fin 4 → ℝ} (a0 : 0 < a 0) (a1 : 0 < lorentzSq a) (x y : H) :
    ∃ G : ℂ → ℂ, ContinuousOn G {z | 0 ≤ z.im} ∧ DifferentiableOn ℂ G {z | 0 < z.im} ∧ (∀ z, 0 ≤ z.im → ‖G z‖ ≤ ‖x‖ * ‖y‖) ∧ ∀ t : ℝ, G t = inner ℂ x (Γ (t • a) 1 y) := by
  set s := √(lorentzSq a) with hs
  have s0 : 0 < s := Real.sqrt_pos.2 a1
  have s2 : s ^ 2 = lorentzSq a := Real.sq_sqrt a1.le
  obtain ⟨Λ, l, hΛ⟩ := boost_exists (u := s⁻¹ • a) (by
    have : lorentzSq (s⁻¹ • a) = s⁻¹ ^ 2 * lorentzSq a := by simp [lorentzSq]; ring
    rw [this, ← s2]; field_simp) (by simpa using mul_pos (inv_pos.2 s0) a0)
  obtain ⟨G, g1, g2, g3, g4⟩ := h Λ l x y
  have im : ∀ z : ℂ, ((s : ℂ) * z).im = s * z.im := fun z => Complex.im_ofReal_mul s z
  refine ⟨fun z => G (s * z), g1.comp (by fun_prop) fun z hz => ?_, g2.comp (by fun_prop) fun z hz => ?_, fun z hz => g3 _ ?_, fun t => ?_⟩
  · rw [Set.mem_ofPred_eq, im]; exact mul_nonneg s0.le hz
  · rw [Set.mem_ofPred_eq, im]; exact mul_pos s0 hz
  · rw [im]; exact mul_nonneg s0.le hz
  · simp only
    rw [← Complex.ofReal_mul, g4, hΛ, smul_smul, mul_comm s t, mul_assoc, mul_inv_cancel₀ s0.ne', mul_one]

/-- **The field operators on Minkowski space.** -/
theorem mink_field (F : Fock e) : MinkowskiField wv (fun a Λ => Gam e (U a Λ)) (fun h => Wey e (Complex.I • wv h)) (e 0) (dom F wv) (fld F wv) (vcD F wv) := by
  have O := free_field F
  have wa : ∀ h g, wv (h + g) = wv h + wv g := fun h g => wL.map_add h g
  have ws : ∀ (t : ℝ) h, wv (t • h) = (t : ℂ) • wv h := fun t h => (wL.map_smul t h).trans (Complex.coe_smul t _).symm
  have ops := field_ops F wv wa ws (Φ := fun h => Wey e (Complex.I • wv h)) (fun _ => rfl) O.Φ_cyclic
  refine ⟨ops, fun h g => ?_, fun a Λ l x hx => ?_, fun a Λ h h' l m x y hxy => ?_, fun a Λ l l' k h => ?_, fun h g s => ?_, fun h g s => ?_, fun h => fld_zero F (wv_box h), fun x => fld_cont F wv_cont x,
    tempered_of ops LinearMap.id ((wv_cont.comp continuous_fst).inner (wv_cont.comp continuous_snd)), fun n => ?_, fun a k0 k1 x y => ?_, fun ι L a Λ l inf f m m' hm => ?_, fun ι L a Λ l inf x y => ?_⟩
  · have t := one_particle.two_point h g
    have e2 : wightman (fld F wv) (vcD F wv) [h, g] = inner ℂ (wv h) (wv g) := by
      have := ops.wick 2 ![h, g]
      rw [show List.ofFn ![h, g] = [h, g] by simp [List.ofFn_succ]] at this
      rw [this, pairSum_two]; rfl
    rw [e2]; exact t
  · exact Gam_dom F (U_iso l a) (fun f => (exists_moved l a f).imp fun f' c => wv_cov l a c) hx
  · exact Gam_fld F (U_iso l a) (wv_cov l a m) hxy
  · exact wm_inv F (U_iso k a) (h.imp fun f f' c => wv_cov k a c)
  · exact fld_comm F (im_zero s)
  · have i := im_zero s
    have i' : (inner ℂ (wv g) (wv h)).im = 0 := by rw [← inner_conj_symm, Complex.conj_im, i, neg_zero]
    refine (O.Φ_mul h g).trans (Eq.trans ?_ (O.Φ_mul g h).symm)
    have j : ∀ {r r' : ℝ}, r = 0 → r' = 0 → r = r' := fun a b => a.trans b.symm
    rw [add_comm g h]
    exact congrArg (fun r : ℝ => Complex.exp (-Complex.I * (r : ℂ)) • Wey e (Complex.I • wv (h + g))) (j i i')
  · obtain ⟨M, hM⟩ := tempered_of ops LinearMap.id ((wv_cont.comp continuous_fst).inner (wv_cont.comp continuous_snd)) n
    obtain ⟨W, h1, h2⟩ := nuclear_real M
    refine ⟨W, fun h f hf => ?_, fun W' h' => h2 W' fun h => ?_⟩
    · rw [show f = ten fun i => cpx (h i) from SchwartzMap.ext fun x => hf x, h1, hM]; rfl
    · rw [h' h _ fun x => rfl, hM]; rfl
  · exact spec_all (Γ := fun a Λ => Gam e (U a Λ)) (fun Λ l x y => spec_frame F l x y) k0 k1 x y
  · exact wm_cluster F (fun i => U_iso (l i) (a i)) (fun χ φ => poin_mix l inf χ φ) f m fun i => (hm i).imp fun _ _ c => wv_cov (l i) _ c
  · exact cluster F (fun i => U_iso (l i) (a i)) (fun χ φ => poin_mix l inf χ φ) x y

/-- **From the lattice to the field operators.** -/
theorem crit_minkowski {ρ : Measure ℝ} (ok : LatOK ρ) (C : CritFree ρ) : CritMinkowski ρ := by
  obtain ⟨ex, E, d, h⟩ := C
  obtain ⟨H, i1, i2, i3, e, F⟩ := exists_fock OneP
  refine ⟨ex, E, d, fun J hJ L hL hE μ hμ => flat_moments ok hJ hL hμ (h J hJ L hL hE μ hμ), nk, wv, U, mE, one_particle, H, i1, i2, i3, e, _, _, _, free_field F, ⟨_, _, _, mink_field F⟩, fun J hJ L hL hE μ hμ f g hf hg => ?_⟩
  unfold eucVec
  rw [(free_field F).rec_inner f g hf hg]
  exact h J hJ L hL hE μ hμ (g - timeRefl f)

end RealTime.Wick
