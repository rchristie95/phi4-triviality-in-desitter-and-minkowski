import FixedCoupling.RgFlB5
import FixedCoupling.RgStH7e
/-!
# Package F2, part 3: the remainder of second order of `K₊`

* `flB_two`: the second derivative of an analytic function is determined by its restriction to a plane.
* `flB_snd`: along the segment, the second derivative of `K₊`, with its norm from `bdD` for `(m,n) = (2,0), (1,1), (0,2)`.
* `flB_Kquad`: `‖K₊(V+v,K+k) - K₊(V,K) - D K₊(V,K)[v,k]‖ ≤ C (g ‖v‖² + g⁻¹ ‖v‖ ‖k‖ + g^{-9/4} ‖k‖²)`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg

section clc
variable {M₁ M₂ : Type*} [NormedAddCommGroup M₁] [NormedSpace ℂ M₁] [NormedAddCommGroup M₂] [NormedSpace ℂ M₂]
theorem flB_two {L₁ : M₁ → ℂ} {L₂ : M₂ → ℂ} (h₁ : AnalyticAt ℂ L₁ 0) (h₂ : AnalyticAt ℂ L₂ 0) {u₁ v₁ : M₁} {u₂ v₂ : M₂}
    (h : ∀ s w : ℂ, L₁ (s • u₁ + w • v₁) = L₂ (s • u₂ + w • v₂)) : fderiv ℂ (fderiv ℂ L₁) 0 u₁ v₁ = fderiv ℂ (fderiv ℂ L₂) 0 u₂ v₂ := by
  have a := stH_ln2 h₁ u₁ v₁ 0
  have b := stH_ln2 h₂ u₂ v₂ 0
  refine a.unique (b.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  dsimp only
  congr 1; funext w; exact h _ _
theorem flB_symm {L : M₁ → ℂ} (h : AnalyticAt ℂ L 0) (u v : M₁) : fderiv ℂ (fderiv ℂ L) 0 u v = fderiv ℂ (fderiv ℂ L) 0 v u :=
  (h.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) u v
end clc

section act
variable {L N j : ℕ} [NeZero L] {q : st_Prm}
variable {g gp B Cp CL CR CB : ℝ} {Mc : ℕ → ℕ → ℝ} {w Γ : st_Cov L N} {γ : ℂ} {Vb V : st_Pot L N} {Kb K : st_Act L N j}

theorem flB_nK_csmul (hρ : 0 < q.ρ) {a g' c M : ℝ} (hc : 0 ≤ c) {k : st_Act L N j} (hk : st_Adm k) (h : st_nK q a g' k ≤ ENNReal.ofReal M) :
    st_nK q a g' ((c : ℂ) • k) ≤ ENNReal.ofReal (c * M) := by
  refine (stH_nK_smul hρ _ hk).trans ((mul_le_mul_right h _).trans_eq ?_)
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc, ← ENNReal.ofReal_mul hc]

/-- The bound of the second derivative in the direction `(a u, b κ)`, `‖u‖, ‖κ‖ ≤ 1`. -/
noncomputable def flB_M (Mc : ℕ → ℕ → ℝ) (B g a b : ℝ) : ℝ :=
  a ^ 2 * (|Mc 2 0| * (1 + B) ^ 3 * g) + 2 * (a * b) * (|Mc 1 1| * g⁻¹) + b ^ 2 * (|Mc 0 2| * g ^ (-9 / 4 : ℝ))
theorem flB_M_nonneg {a b : ℝ} (hg : 0 < g) (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ flB_M Mc B g a b := by unfold flB_M; positivity

theorem flB_snd (hρ : 0 < q.ρ) (hg : 0 < g) (hB : 0 ≤ B) (hc : st_Concl q g gp B Cp CL CR CB Mc w Γ γ Vb Kb V K) {u : st_Pot L N} {κ : st_Act L N j}
    (hu : st_nV j (mom_l q.l₀ L j) u ≤ 1) (hκa : st_Adm κ) (hκ : st_nK q 1 g κ ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    ∃ F2 : st_Act L N (j + 1), st_Adm F2 ∧ st_nK q 1 gp F2 ≤ ENNReal.ofReal (flB_M Mc B g a b) ∧
      ∀ X, Conn (st_G L N (j + 1)) X → ∀ φ, HasDerivAt (fun s : ℝ => deriv (fun z : ℂ => st_oK w Γ γ
        (V + ((s - t : ℝ) : ℂ) • ((a : ℂ) • u) + z • ((a : ℂ) • u)) (K + ((s - t : ℝ) : ℂ) • ((b : ℂ) • κ) + z • ((b : ℂ) • κ)) X φ) 0) (F2 X φ) t := by
  have hκ' : flB_P q g κ := ⟨hκa, ne_top_of_le_ne_top (by simp) hκ⟩
  obtain ⟨-, a1, b1⟩ := hc.bdD 2 0 (fun _ => u) (fun _ => 0) (fun _ => hu) (fun i => i.elim0) (fun i => i.elim0)
  obtain ⟨-, a2, b2⟩ := hc.bdD 1 1 (fun _ => u) (fun _ => κ) (fun _ => hu) (fun _ => hκa) (fun _ => hκ)
  obtain ⟨-, a3, b3⟩ := hc.bdD 0 2 (fun _ => 0) (fun _ => κ) (fun i => i.elim0) (fun _ => hκa) (fun _ => hκ)
  set H20 : st_Act L N (j + 1) := fun X φ => st_der (fun V K => st_oK w Γ γ V K X φ) V K (fun _ : Fin 2 => u) (fun _ : Fin 0 => 0)
  set H11 : st_Act L N (j + 1) := fun X φ => st_der (fun V K => st_oK w Γ γ V K X φ) V K (fun _ : Fin 1 => u) (fun _ : Fin 1 => κ)
  set H02 : st_Act L N (j + 1) := fun X φ => st_der (fun V K => st_oK w Γ γ V K X φ) V K (fun _ : Fin 0 => 0) (fun _ : Fin 2 => κ)
  have b1' : st_nK q 1 gp H20 ≤ ENNReal.ofReal (|Mc 2 0| * (1 + B) ^ 3 * g) := b1.trans (ENNReal.ofReal_le_ofReal (by
    rw [ite_eq_left rfl, show (3 - ((2 : ℕ) : ℝ)) = 1 by norm_num, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hg.le))
  have b2' : st_nK q 1 gp H11 ≤ ENNReal.ofReal (|Mc 1 1| * g⁻¹) := b2.trans (ENNReal.ofReal_le_ofReal (by
    rw [ite_eq_right one_ne_zero, show (-((1 : ℕ) : ℝ) - 9 / 4 * (((1 : ℕ) : ℝ) - 1)) = -1 by norm_num, Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  have b3' : st_nK q 1 gp H02 ≤ ENNReal.ofReal (|Mc 0 2| * g ^ (-9 / 4 : ℝ)) := b3.trans (ENNReal.ofReal_le_ofReal (by
    rw [ite_eq_right two_ne_zero, show (-((0 : ℕ) : ℝ) - 9 / 4 * (((2 : ℕ) : ℝ) - 1)) = -9 / 4 by norm_num]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  have c1 := stH_adm_smul ((a ^ 2 : ℝ) : ℂ) a1
  have c2 := stH_adm_smul ((2 * (a * b) : ℝ) : ℂ) a2
  have c3 := stH_adm_smul ((b ^ 2 : ℝ) : ℂ) a3
  refine ⟨((a ^ 2 : ℝ) : ℂ) • H20 + ((2 * (a * b) : ℝ) : ℂ) • H11 + ((b ^ 2 : ℝ) : ℂ) • H02, stH_adm_add (stH_adm_add c1 c2) c3, ?_, fun X hX φ => ?_⟩
  · refine (stH_nK_add hρ (stH_adm_add c1 c2) c3).trans ((add_le_add ((stH_nK_add hρ c1 c2).trans (add_le_add (flB_nK_csmul hρ (by positivity) a1 b1')
      (flB_nK_csmul hρ (by positivity) a2 b2'))) (flB_nK_csmul hρ (by positivity) a3 b3')).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; rfl
  · have an := flB_An_K hρ hc hX φ
    have h20 := an 2 0 (fun _ => u) (fun _ => 0) fun i => i.elim0
    have h11 := an 1 1 (fun _ => u) (fun _ => κ) fun _ => hκ'
    have h02 := an 0 2 (fun _ => 0) (fun _ => κ) fun _ => hκ'
    set G : st_Pot L N → st_Act L N j → ℂ := fun V K => st_oK w Γ γ V K X φ with hG
    set S := st_line G V K (fun _ : Fin 1 => u) (fun _ : Fin 1 => κ) with hS
    have k := stH_ln2 h11 ((a : ℂ) • Pi.single (.inl 0) 1 + (b : ℂ) • Pi.single (.inr 0) 1) ((a : ℂ) • Pi.single (.inl 0) 1 + (b : ℂ) • Pi.single (.inr 0) 1) t
    have e20 : H20 X φ = fderiv ℂ (fderiv ℂ S) 0 (Pi.single (.inl 0) 1) (Pi.single (.inl 0) 1) := by
      have h1 : H20 X φ = fderiv ℂ (fderiv ℂ (st_line G V K (fun _ : Fin 2 => u) (fun _ : Fin 0 => 0))) 0 (Pi.single (.inl 0) 1) (Pi.single (.inl 1) 1) :=
        iteratedFDeriv_two_apply _ _ _
      rw [h1]
      refine flB_two h20 h11 fun s z => ?_
      simp [hS, st_line, Fin.sum_univ_two, add_smul]
    have e02 : H02 X φ = fderiv ℂ (fderiv ℂ S) 0 (Pi.single (.inr 0) 1) (Pi.single (.inr 0) 1) := by
      have h1 : H02 X φ = fderiv ℂ (fderiv ℂ (st_line G V K (fun _ : Fin 0 => 0) (fun _ : Fin 2 => κ))) 0 (Pi.single (.inr 0) 1) (Pi.single (.inr 1) 1) :=
        iteratedFDeriv_two_apply _ _ _
      rw [h1]
      refine flB_two h02 h11 fun s z => ?_
      simp [hS, st_line, Fin.sum_univ_two, add_smul]
    have e11 : H11 X φ = fderiv ℂ (fderiv ℂ S) 0 (Pi.single (.inl 0) 1) (Pi.single (.inr 0) 1) := iteratedFDeriv_two_apply _ _ _
    have hv : fderiv ℂ (fderiv ℂ S) 0 ((a : ℂ) • Pi.single (.inl 0) 1 + (b : ℂ) • Pi.single (.inr 0) 1) ((a : ℂ) • Pi.single (.inl 0) 1 + (b : ℂ) • Pi.single (.inr 0) 1) =
        (((a ^ 2 : ℝ) : ℂ) • H20 + ((2 * (a * b) : ℝ) : ℂ) • H11 + ((b ^ 2 : ℝ) : ℂ) • H02) X φ := by
      have s := flB_symm h11 (Pi.single (.inr 0) 1) (Pi.single (.inl 0) 1)
      show _ = ((a ^ 2 : ℝ) : ℂ) * H20 X φ + ((2 * (a * b) : ℝ) : ℂ) * H11 X φ + ((b ^ 2 : ℝ) : ℂ) * H02 X φ
      rw [e20, e02, e11]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, s]
      push_cast; ring
    rw [← hv]
    refine k.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    refine congrArg (fun f : ℂ → ℂ => deriv f 0) (funext fun z => ?_)
    have p1 : ((((s - t : ℝ) : ℂ) • ((a : ℂ) • (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 1 → ℂ) + (b : ℂ) • (Pi.single (Sum.inr 0) 1 : Fin 1 ⊕ Fin 1 → ℂ)) +
        z • ((a : ℂ) • (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 1 → ℂ) + (b : ℂ) • (Pi.single (Sum.inr 0) 1 : Fin 1 ⊕ Fin 1 → ℂ))) (Sum.inl 0)) = ((s - t : ℝ) : ℂ) * a + z * a := by simp [Pi.single_apply]
    have p2 : ((((s - t : ℝ) : ℂ) • ((a : ℂ) • (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 1 → ℂ) + (b : ℂ) • (Pi.single (Sum.inr 0) 1 : Fin 1 ⊕ Fin 1 → ℂ)) +
        z • ((a : ℂ) • (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 1 → ℂ) + (b : ℂ) • (Pi.single (Sum.inr 0) 1 : Fin 1 ⊕ Fin 1 → ℂ))) (Sum.inr 0)) = ((s - t : ℝ) : ℂ) * b + z * b := by simp [Pi.single_apply]
    rw [hS]
    simp only [st_line, univ_unique, sum_singleton, Fin.default_eq_zero, p1, p2, hG]
    exact congrArg₂ (fun V K => st_oK w Γ γ V K X φ) (by rw [add_smul, mul_smul, mul_smul, add_assoc]) (by rw [add_smul, mul_smul, mul_smul, add_assoc])

/-- **F2.5.** -/
theorem flB_Kquad (hρ : 0 < q.ρ) (hg : 0 < g) (hgp : 0 < gp) (hB : 0 ≤ B) (v : st_Pot L N) {k : st_Act L N j} (hk : flB_P q g k)
    (H : ∀ t ∈ Set.Icc (0 : ℝ) 1, st_Concl q g gp B Cp CL CR CB Mc w Γ γ Vb Kb (V + (t : ℂ) • v) (K + (t : ℂ) • k)) :
    st_nK q 1 gp (fun X φ => st_oK w Γ γ (V + v) (K + k) X φ - st_oK w Γ γ V K X φ - flB_D (fun V K => st_oK w Γ γ V K X φ) V K v k) ≤
      ENNReal.ofReal (flB_M Mc B g (st_nV j (mom_l q.l₀ L j) v) (st_nK q 1 g k).toReal) := by
  set d := st_nV j (mom_l q.l₀ L j) v
  set n := (st_nK q 1 g k).toReal
  have d0 : 0 ≤ d := stD_nV_nonneg _ _ _
  have n0 : 0 ≤ n := ENNReal.toReal_nonneg
  have key : ∀ δ : ℝ, 0 < δ → st_nK q 1 gp (fun X φ => st_oK w Γ γ (V + v) (K + k) X φ - st_oK w Γ γ V K X φ -
      flB_D (fun V K => st_oK w Γ γ V K X φ) V K v k) ≤ ENNReal.ofReal (flB_M Mc B g (d + δ) (n + δ)) := fun δ hδ => by
    have a0 : 0 < d + δ := by positivity
    have b0 : 0 < n + δ := by positivity
    have ea := stH_unscale (A := st_Pot L N) a0.ne' v
    have eb := stH_unscale (A := st_Act L N j) b0.ne' k
    set u := (((d + δ)⁻¹ : ℝ) : ℂ) • v
    set κ := (((n + δ)⁻¹ : ℝ) : ℂ) • k
    have hu : st_nV j (mom_l q.l₀ L j) u ≤ 1 := flB_nV_scale a0 (by linarith)
    have hκa : st_Adm κ := stH_adm_smul _ hk.1
    have hκ : st_nK q 1 g κ ≤ 1 := flB_nK_scale hρ hk.1 b0 ((ENNReal.ofReal_toReal hk.2).ge.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    set M := flB_M Mc B g (d + δ) (n + δ)
    have M0 : 0 ≤ M := flB_M_nonneg hg hB a0.le b0.le
    let F1 : ℝ → st_Act L N (j + 1) := fun s X φ => deriv (fun z : ℂ => st_oK w Γ γ (V + (s : ℂ) • v + z • v) (K + (s : ℂ) • k + z • k) X φ) 0
    have hF1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ X, Conn (st_G L N (j + 1)) X →
        F1 t X = fun φ => flB_D (fun V K => st_oK w Γ γ V K X φ) (V + (t : ℂ) • v) (K + (t : ℂ) • k) v k := fun t ht X hX => funext fun φ =>
      (flB_dir (flB_An_K hρ (H t ht) hX φ) hk).deriv
    have aF1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, st_Adm (F1 t) := fun t ht => stH_adm_congr (hF1 t ht) (flB_DK hρ (H t ht) v hk).1
    choose! F2 a2 b2 h2 using fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) => flB_snd hρ hg hB (H t ht) hu hκa hκ a0.le b0.le t
    have d2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ X, Conn (st_G L N (j + 1)) X → ∀ φ, HasDerivAt (fun s => F1 s X φ) (F2 t X φ) t := fun t ht X hX φ => by
      refine (h2 t ht X hX φ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      have e1 : ∀ {A : Type} [AddCommGroup A] [Module ℂ A] (u v : A), u + (t : ℂ) • v + ((s - t : ℝ) : ℂ) • v = u + (s : ℂ) • v := fun u v => by
        rw [add_assoc, ← add_smul, ← Complex.ofReal_add, add_sub_cancel]
      dsimp only [F1]
      rw [ea, eb, e1, e1]
    -- the first derivative changes by at most `M`
    have s1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, st_nK q 1 gp (F1 t - F1 0) ≤ ENNReal.ofReal M := fun t ht => by
      have r : ∀ s ∈ Set.Icc (0 : ℝ) 1, t * s ∈ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
      have := stH_seg_nK hρ hgp (a := 1) (F := fun s => F1 (t * s)) (F' := fun s => (t : ℂ) • F2 (t * s)) M0
        (fun X hX φ s hs => by
          have h1 : HasDerivAt (fun s : ℝ => t * s) t s := by simpa using (hasDerivAt_id s).const_mul t
          have := (d2 (t * s) (r s hs) X hX φ).scomp s h1
          exact HasDerivAt.congr_deriv this (Complex.real_smul))
        (fun X hX s hs => (stH_adm_smul _ (a2 _ (r s hs))).smooth X hX)
        (fun s hs => (flB_nK_csmul hρ ht.1 (a2 _ (r s hs)) (b2 _ (r s hs))).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left M0 ht.2)))
      simpa using this
    have z0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have d3 : ∀ X, Conn (st_G L N (j + 1)) X → ∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => st_oK w Γ γ (V + (t : ℂ) • v) (K + (t : ℂ) • k) X φ -
        (t : ℂ) * F1 0 X φ) (F1 t X φ - F1 0 X φ) t := by
        intro X hX φ t ht
        have a := flB_dir (v := v) (flB_An_K hρ (H t ht) hX φ) hk
        have a' : HasDerivAt (fun s : ℝ => st_oK w Γ γ (V + (s : ℂ) • v) (K + (s : ℂ) • k) X φ) (F1 t X φ) t := by
          rw [hF1 t ht X hX]
          have h1 : HasDerivAt (fun s : ℝ => ((s - t : ℝ) : ℂ)) 1 t := by simpa using ((hasDerivAt_id t).sub_const t).ofReal_comp
          have := (a.comp_of_eq t h1 (by simp)).congr_of_eventuallyEq (f₁ := fun s : ℝ => st_oK w Γ γ (V + (s : ℂ) • v) (K + (s : ℂ) • k) X φ)
            (Filter.Eventually.of_forall fun s => by
              have e1 : ∀ {A : Type} [AddCommGroup A] [Module ℂ A] (u v : A), u + (t : ℂ) • v + ((s - t : ℝ) : ℂ) • v = u + (s : ℂ) • v := fun u v => by
                rw [add_assoc, ← add_smul, ← Complex.ofReal_add, add_sub_cancel]
              simp only [Function.comp_apply]; rw [e1, e1])
          simpa using this
        have b' : HasDerivAt (fun s : ℝ => (s : ℂ) * F1 0 X φ) (F1 0 X φ) t := by simpa using ((hasDerivAt_id t).ofReal_comp).mul_const (F1 0 X φ)
        exact a'.sub b'
    have s2 := stH_seg_nK hρ hgp (a := 1) (F := fun t X φ => st_oK w Γ γ (V + (t : ℂ) • v) (K + (t : ℂ) • k) X φ - (t : ℂ) * F1 0 X φ) (F' := fun t => F1 t - F1 0) M0
      d3
      (fun X hX t ht => (stH_adm_sub (aF1 t ht) (aF1 0 z0)).smooth X hX) s1
    refine le_of_eq_of_le (flB_nK_congr (fun X hX => ?_) 1 gp) s2
    funext φ
    have := congrFun (hF1 0 z0 X hX) φ
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at this
    simp [this]; ring
  have hc : Continuous fun δ : ℝ => ENNReal.ofReal (flB_M Mc B g (d + δ) (n + δ)) := by
    refine ENNReal.continuous_ofReal.comp ?_
    unfold flB_M; fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at ht
  exact ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => key δ hδ)
end act
end Rg
