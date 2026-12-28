import FixedCoupling.RgStComp
/-!
# Package OWN, part 2: dependence of `K₊` on the counterterm `γ`

* `crO_fp_an`: `fp γ A k X φ` is analytic in `γ`, with no condition on `γ` (only Map 6 contains `γ`).
* `crO_fp_diff`: Cauchy's estimate on a disc of radius `ρ`, integrated along the segment.
* `crO_gam_lvl`: `‖K₊(γ) - K₊(γ')‖ ≤ C g |γ - γ'|`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Rg
open sY_Idx
variable {E : st_Env}

theorem crO_gN_an {L N n : ℕ} {O : Set (Fin n → ℂ)} {γ : (Fin n → ℂ) → ℂ} (h : AnalyticOnNhd ℂ γ O) (x : norm_Site 4 (L ^ N)) (S) :
    AnalyticOnNhd ℂ (fun z => (st_gN (γ z) : st_Pot L N) x S) O := by
  cases S <;> simp only [st_gN] <;> (try split_ifs) <;> first | exact h | exact analyticOnNhd_const

theorem crO_fp_an (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (hE : E.Ok) (A : E.Pot) (k : E.Act) {n : ℕ} {γ : (Fin n → ℂ) → ℂ}
    (hγ : AnalyticOnNhd ℂ γ Set.univ) (X : Finset E.Bp) (φ : E.Fld) : AnalyticOnNhd ℂ (fun z => E.fp (γ z) A k X φ) Set.univ := by
  obtain ⟨hl', hs'⟩ := stH_Wfacts' h1g h2a h2e hE
  have aV : ∀ x S, AnalyticOnNhd ℂ (fun z => E.fV (γ z) A x S) Set.univ := fun x S =>
    (analyticOnNhd_const (v := (E.fU A - st_cst (E.fU A)) x S)).sub (crO_gN_an hγ x S)
  have aD : ∀ (B : E.Bp), AnalyticOnNhd ℂ (fun z => E.fD (γ z) A B φ) Set.univ := fun B =>
    ((stH_VX_An (m := 0) (φ₀ := φ) isOpen_univ aV (st_bl B)).an.neg.cexp).mul
      ((analyticOnNhd_const (v := st_WB (E.w + E.Γ) (E.fU A) B φ)).sub (stH_WB_An (m := 0) (φ₀ := φ) hl' hs' isOpen_univ aV B).an)
  have aK : ∀ X, AnalyticOnNhd ℂ (fun z => E.fKt (γ z) A k X φ) Set.univ := fun X =>
    ((stH_VX_An (m := 0) (φ₀ := φ) (V := fun z => st_cst (E.fU A) + st_gN (γ z)) isOpen_univ
      (fun x S => (analyticOnNhd_const (v := st_cst (E.fU A) x S)).add (crO_gN_an hγ x S)) (st_sites X)).an.cexp).mul
        (analyticOnNhd_const (v := E.f5 A k X φ))
  simp only [st_Env.fp, ← st_circ_eval]
  exact stH_circ_an (fun B => aD B) (fun Y _ => aK Y) X

/-- Cauchy's estimate on a disc, integrated along a segment: for any family of activities that is analytic in one parameter. -/
theorem crO_cauchy (hE : E.Ok) {f : ℂ → E.Actp} {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (H : ∀ γ : ℂ, ‖γ‖ ≤ 2 * ρ → st_Adm (f γ) ∧ st_nK E.q 1 E.gp (f γ) ≤ ENNReal.ofReal M)
    (an : ∀ (c d : ℂ) X φ, AnalyticOnNhd ℂ (fun z : Fin 1 → ℂ => f (c + z 0 * d) X φ) Set.univ) {γ γ' : ℂ} (h : ‖γ‖ ≤ ρ) (h' : ‖γ'‖ ≤ ρ) :
    st_nK E.q 1 E.gp (f γ - f γ') ≤ ENNReal.ofReal (2 * M / ρ * ‖γ - γ'‖) := by
  rcases eq_or_ne γ γ' with rfl | hne
  · rw [sub_self, stH_nK_zero]; exact zero_le
  set d := γ - γ' with hd
  have d0 : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hr : 0 < ρ / ‖d‖ := by positivity
  have hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ' + (t : ℂ) * d‖ ≤ ρ := fun t ht => by
    have e : γ' + (t : ℂ) * d = ((1 - t : ℝ) : ℂ) * γ' + (t : ℂ) * γ := by rw [hd]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (by linarith [ht.2])]
    nlinarith [ht.1, ht.2]
  have key : ∀ t ∈ Set.Icc (0 : ℝ) 1, st_Adm (fun X φ => deriv (fun s : ℂ => f (γ' + (t : ℂ) * d + s * d) X φ) 0) ∧
      st_nK E.q 1 E.gp (fun X φ => deriv (fun s : ℂ => f (γ' + (t : ℂ) * d + s * d) X φ) 0) ≤ ENNReal.ofReal (2 * M * (ρ / ‖d‖)⁻¹) := fun t ht =>
    stH_der1 hE (f := fun s => f (γ' + (t : ℂ) * d + s * d)) hr hM (fun z hz => H _ (by
      refine (norm_add_le _ _).trans ?_
      have : ‖z * d‖ ≤ ρ := by
        rw [norm_mul]; exact ((lt_div_iff₀ d0).1 hz).le
      linarith [hs t ht])) (fun X _ φ => (an _ d X φ).mono (Set.subset_univ _))
  have dH : ∀ X φ (s : ℂ), DifferentiableAt ℂ (fun s : ℂ => f (γ' + s * d) X φ) s := fun X φ s => by
    have h1 := (an γ' d X φ (fun _ => s) trivial).differentiableAt
    have h2 : DifferentiableAt ℂ (fun s : ℂ => fun _ : Fin 1 => s) s := differentiableAt_pi.2 fun _ => differentiableAt_id
    exact DifferentiableAt.comp (g := fun z : Fin 1 → ℂ => f (γ' + z 0 * d) X φ) s h1 h2
  have fin := st_8k E hE (fun t => f (γ' + (t : ℂ) * d)) (fun t X φ => deriv (fun s : ℂ => f (γ' + (t : ℂ) * d + s * d) X φ) 0)
    (2 * M * (ρ / ‖d‖)⁻¹) (by positivity) (fun X _ φ t _ => by
      have h1 : deriv (fun s : ℂ => f (γ' + (t : ℂ) * d + s * d) X φ) 0 = deriv (fun s : ℂ => f (γ' + s * d) X φ) t := by
        have := deriv_comp_const_add (fun s : ℂ => f (γ' + s * d) X φ) (t : ℂ) 0
        rw [add_zero] at this
        rw [← this]; congr 1; funext s; rw [add_mul, add_assoc]
      rw [h1]
      exact (dH X φ t).hasDerivAt.comp_ofReal) (fun X hX t ht => (key t ht).1.smooth X hX)
    (fun t ht => ⟨(H _ ((hs t ht).trans (by linarith))).1, (key t ht).2⟩)
  have e1 : γ' + ((1 : ℝ) : ℂ) * d = γ := by rw [hd]; push_cast; ring
  have e0 : γ' + ((0 : ℝ) : ℂ) * d = γ' := by push_cast; ring
  simp only [e1, e0] at fin
  refine fin.trans (le_of_eq ?_)
  congr 1; rw [inv_div]; ring

theorem crO_fp_diff (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (hE : E.Ok) {A : E.Pot} {k : E.Act} {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (H : ∀ γ : ℂ, ‖γ‖ ≤ 2 * ρ → st_Adm (E.fp γ A k) ∧ st_nK E.q 1 E.gp (E.fp γ A k) ≤ ENNReal.ofReal M) {γ γ' : ℂ} (h : ‖γ‖ ≤ ρ) (h' : ‖γ'‖ ≤ ρ) :
    st_nK E.q 1 E.gp (E.fp γ A k - E.fp γ' A k) ≤ ENNReal.ofReal (2 * M / ρ * ‖γ - γ'‖) :=
  crO_cauchy hE (f := fun γ => E.fp γ A k) hρ hM H (fun c d X φ => crO_fp_an h1g h2a h2e hE A k
    (fun z _ => analyticAt_const.add (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt z).mul analyticAt_const)) X φ) h h'

/-- **`‖K₊(γ) - K₊(γ')‖ ≤ C g |γ - γ'|`**, at fixed input. The input constant `c` is twice that of 4a. -/
theorem crO_gam_lvl (h1g : Spec1g) (h2a : Spec2a) (h2e : Spec2e) (h3g : Spec3g) (h4b : Spec4b) (h6g : Spec6g) (h7a : Spec7a) (h7b : Spec7b) (h7i : Spec7i)
    (h8b : Spec8b) (h8l : Spec8l) : st_lvl3 fun E C => ∀ (l : ℝ) (V : E.Pot) (K : E.Act), E.In l V K → l ≤ E.r * (1 + E.B) ^ 3 * E.g ^ 3 →
    ∀ γ γ' : ℂ, ‖γ‖ ≤ E.c / 2 * E.g ^ 2 → ‖γ'‖ ≤ E.c / 2 * E.g ^ 2 → st_Adm (st_Kp E.w E.Γ γ V K) ∧
      st_nK E.q 1 E.gp (st_Kp E.w E.Γ γ V K - st_Kp E.w E.Γ γ' V K) ≤ ENNReal.ofReal (C * E.g * ‖γ - γ'‖) := by
  refine st_lvl3_mono (fun _ _ _ _ _ r B C => 4 * C * (1 + |r|) * (1 + |B|) ^ 3) (fun _ _ _ _ _ r B C hC => ?_) ?_
    (stH_Fp_lvl h6g h7b h7i h8b (stH_P2_lvl h3g h4b h7a h8l))
  · have a : 1 ≤ 1 + |r| := by linarith [abs_nonneg r]
    have b : 1 ≤ (1 + |B|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg B])
    calc (1:ℝ) ≤ 4 * C := by linarith
      _ ≤ 4 * C * (1 + |r|) := le_mul_of_one_le_right (by linarith) a
      _ ≤ _ := le_mul_of_one_le_right (by positivity) b
  rintro E hE C hC ⟨C₁, c1, c2, ⟨⟨P1, -⟩, P2, -⟩, F⟩ l V K hI hl γ γ' hγ hγ'
  have hB := hE.B1; have hg0 := hE.g0; have hr := hE.r0; have hc := hE.c1
  have hk := P2 l V K hI
  have l0 := hI.l0
  have hM : C * ((1 + E.B) ^ 3 * E.g ^ 3 + l) ≤ C * (1 + E.r) * (1 + E.B) ^ 3 * E.g ^ 3 := by
    calc _ ≤ C * ((1 + E.B) ^ 3 * E.g ^ 3 + E.r * (1 + E.B) ^ 3 * E.g ^ 3) := by gcongr
      _ = _ := by ring
  have H : ∀ γ : ℂ, ‖γ‖ ≤ 2 * (E.c / 2 * E.g ^ 2) → st_Adm (E.fp γ (st_Vh E.w V K) (st_K2 E.w V K)) ∧
      st_nK E.q 1 E.gp (E.fp γ (st_Vh E.w V K) (st_K2 E.w V K)) ≤ ENNReal.ofReal (C * (1 + E.r) * (1 + E.B) ^ 3 * E.g ^ 3) := fun γ h => by
    have ok := (P1 l V K hI γ (h.trans (le_of_eq (by ring)))).1
    exact ⟨((F γ).fam 0 Set.univ l (fun _ => st_Vh E.w V K) (fun _ => st_K2 E.w V K) isOpen_univ (fun _ _ => ⟨ok, hk⟩) (fun _ _ => analyticOnNhd_const)
      fun _ _ _ => analyticOnNhd_const).1 0 trivial, ((F γ).bd l _ _ ok hk).trans (ENNReal.ofReal_le_ofReal hM)⟩
  have hρ : 0 < E.c / 2 * E.g ^ 2 := by positivity
  rw [st_Env.fp_eq, st_Env.fp_eq]
  refine ⟨(H γ (by linarith)).1, (crO_fp_diff h1g h2a h2e hE hρ (by positivity) H hγ hγ').trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))⟩
  rw [abs_of_pos hr, abs_of_pos (by linarith : 0 < E.B)]
  have e : 2 * (C * (1 + E.r) * (1 + E.B) ^ 3 * E.g ^ 3) / (E.c / 2 * E.g ^ 2) = 4 * C * (1 + E.r) * (1 + E.B) ^ 3 * E.g / E.c := by
    field_simp; ring
  rw [e]
  exact div_le_self (by positivity) hc
end Rg
