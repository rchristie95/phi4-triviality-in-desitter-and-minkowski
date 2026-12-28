import FixedCoupling.RgFlC1
/-!
# Packages F3, F4, part 2: `K₊` near a point of the domain
`flC_bdD`: the clause `bdD` of the step with a function `Ch` for the constants. From it: analyticity along planes (`flC_anK`), the bound of the first
derivative (`flC_D1`), and **the quadratic remainder of `K₊`** (`flC_quadK`), by integrating the second derivative twice along the segment.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
section
variable {L N j : ℕ} [NeZero L] {q : st_Prm} {g gp h : ℝ} {Ch : ℕ → ℕ → ℝ} {F : st_Pot L N → st_Act L N j → st_Act L N (j + 1)} {V : st_Pot L N} {K : st_Act L N j}

def flC_bdD (q : st_Prm) (g gp h : ℝ) (Ch : ℕ → ℕ → ℝ) (F : st_Pot L N → st_Act L N j → st_Act L N (j + 1)) (V : st_Pot L N) (K : st_Act L N j) : Prop :=
  ∀ (m n : ℕ) (dV : Fin m → st_Pot L N) (dK : Fin n → st_Act L N j), (∀ i, st_nV j h (dV i) ≤ 1) → (∀ i, st_Adm (dK i)) → (∀ i, st_nK q 1 g (dK i) ≤ 1) →
    (∀ X, Conn (st_G L N (j + 1)) X → ∀ φ, AnalyticAt ℂ (st_line (fun V K => F V K X φ) V K dV dK) 0) ∧
    st_Adm (fun X φ => st_der (fun V K => F V K X φ) V K dV dK) ∧ st_nK q 1 gp (fun X φ => st_der (fun V K => F V K X φ) V K dV dK) ≤ ENNReal.ofReal (Ch m n)

theorem flC_scV {a : ℝ} (ha : 0 < a) {v : st_Pot L N} (hv : st_nV j h v ≤ a) : st_nV j h (((a⁻¹ : ℝ) : ℂ) • v) ≤ 1 := by
  rw [stD_nV_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ ha]; linarith
theorem flC_scK (hρ : 0 < q.ρ) {b : ℝ} (hb : 0 < b) {k : st_Act L N j} (hk : st_Adm k) (hn : st_nK q 1 g k ≤ ENNReal.ofReal b) :
    st_nK q 1 g (((b⁻¹ : ℝ) : ℂ) • k) ≤ 1 := by
  refine (stH_nK_smul hρ _ hk).trans ((mul_le_mul_right hn _).trans ?_)
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hb.ne', ENNReal.ofReal_one]
theorem flC_un {A : Type*} [AddCommGroup A] [Module ℂ A] {l : ℝ} (hl : 0 < l) (z : ℂ) (x : A) : (z * l) • (((l⁻¹ : ℝ) : ℂ) • x) = z • x := by
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [smul_smul]; congr 1; push_cast; field_simp

theorem flC_anK (hρ : 0 < q.ρ) (H : flC_bdD q g gp h Ch F V K) {X : Finset (st_Blk L N (j + 1))} (hX : Conn (st_G L N (j + 1)) X) (φ : st_Fld L N) :
    flC_An q g (fun V K => F V K X φ) V K := by
  intro v k hk
  have a0 : ∀ i, 0 < st_nV j h (v i) + 1 := fun i => by have := stD_nV_nonneg j h (v i); linarith
  have b0 : ∀ i, 0 < (st_nK q 1 g (k i)).toReal + 1 := fun i => by have := ENNReal.toReal_nonneg (a := st_nK q 1 g (k i)); linarith
  set a := fun i => st_nV j h (v i) + 1
  set b := fun i => (st_nK q 1 g (k i)).toReal + 1
  obtain ⟨A, -, -⟩ := H 2 2 (fun i => (((a i)⁻¹ : ℝ) : ℂ) • v i) (fun i => (((b i)⁻¹ : ℝ) : ℂ) • k i) (fun i => flC_scV (a0 i) (by simp [a]))
    (fun i => stH_adm_smul _ (hk i).1) fun i => flC_scK hρ (b0 i) (hk i).1 (by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal (hk i).2]; exact le_self_add)
  let T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 ⊕ Fin 2 → ℂ) := ContinuousLinearMap.pi fun s => Sum.elim (fun i => (a i : ℂ) • ContinuousLinearMap.proj i)
    (fun i => (b i : ℂ) • ContinuousLinearMap.proj i) s
  have hA : AnalyticAt ℂ (st_line (fun V K => F V K X φ) V K (fun i => (((a i)⁻¹ : ℝ) : ℂ) • v i) fun i => (((b i)⁻¹ : ℝ) : ℂ) • k i) (T 0) := by
    rw [map_zero]; exact A X hX φ
  refine (hA.comp (T.analyticAt 0)).congr (Filter.Eventually.of_forall fun z => ?_)
  have e1 : ∀ i, T z (.inl i) • (((a i)⁻¹ : ℝ) : ℂ) • v i = z i • v i := fun i => by
    rw [← flC_un (a0 i) (z i) (v i)]; congr 1; exact mul_comm (a i : ℂ) (z i)
  have e2 : ∀ i, T z (.inr i) • (((b i)⁻¹ : ℝ) : ℂ) • k i = z i • k i := fun i => by
    rw [← flC_un (b0 i) (z i) (k i)]; congr 1; exact mul_comm (b i : ℂ) (z i)
  simp only [Function.comp, st_line, e1, e2]

/-- The derivative of `K₊`, as an activity. -/
noncomputable def flC_DK (F : st_Pot L N → st_Act L N j → st_Act L N (j + 1)) (V : st_Pot L N) (K : st_Act L N j) (v : st_Pot L N) (k : st_Act L N j) : st_Act L N (j + 1) :=
  fun X φ => flC_D (fun V K => F V K X φ) V K v k

theorem flC_dirK {b : ℝ} {k : st_Act L N j} (hk : st_Adm k) (hn : st_nK q 1 g k ≤ ENNReal.ofReal b) : flC_Dir q g k := ⟨hk, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn⟩

/-- The first derivative: admissible and bounded. `c` is the constant of the contraction. -/
theorem flC_D1 (hρ : 0 < q.ρ) (H : flC_bdD q g gp h Ch F V K) {c : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ Ch 1 0)
    (Hc : ∀ k : st_Act L N j, st_Adm k → st_nK q 1 g k ≤ 1 →
      st_nK q 1 gp (fun X φ => st_der (m := 0) (n := 1) (fun V K => F V K X φ) V K (fun _ => 0) (fun _ => k)) ≤ ENNReal.ofReal c)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {v : st_Pot L N} {k : st_Act L N j} (hv : st_nV j h v ≤ a) (hk : st_Adm k) (hn : st_nK q 1 g k ≤ ENNReal.ofReal b) :
    st_Adm (flC_DK F V K v k) ∧ st_nK q 1 gp (flC_DK F V K v k) ≤ ENNReal.ofReal (a * Ch 1 0 + b * c) := by
  set v' : st_Pot L N := ((a⁻¹ : ℝ) : ℂ) • v with hv'
  set k' : st_Act L N j := ((b⁻¹ : ℝ) : ℂ) • k with hk'
  have ak' := stH_adm_smul ((b⁻¹ : ℝ) : ℂ) hk
  have nk' := flC_scK hρ hb hk hn
  obtain ⟨-, p2, p3⟩ := H 1 0 (fun _ => v') (fun _ => 0) (fun _ => flC_scV ha hv) (fun i => i.elim0) fun i => i.elim0
  obtain ⟨-, r2, -⟩ := H 0 1 (fun _ => 0) (fun _ => k') (fun i => i.elim0) (fun _ => ak') fun _ => nk'
  have r3 := Hc k' ak' nk'
  set P : st_Act L N (j + 1) := fun X φ => st_der (m := 1) (n := 0) (fun V K => F V K X φ) V K (fun _ => v') (fun _ => 0)
  set R : st_Act L N (j + 1) := fun X φ => st_der (m := 0) (n := 1) (fun V K => F V K X φ) V K (fun _ => 0) (fun _ => k')
  have e : ∀ X, Conn (st_G L N (j + 1)) X → flC_DK F V K v k X = ((a : ℂ) • P + (b : ℂ) • R) X := fun X hX => by
    funext φ
    have An := flC_anK hρ H hX φ
    have dk' : flC_Dir q g k' := flC_dir_smul hρ _ (flC_dirK hk hn)
    have i1 := flC_lin An v' 0 (flC_dir_zero) dk' (a : ℂ) (b : ℂ)
    have j1 := flC_der An v' (flC_dir_zero (q := q) (g := g))
    have j2 := flC_der An 0 dk'
    have z1 : st_der (m := 0) (n := 1) (fun V K => F V K X φ) V K (fun _ => 0) (fun _ => (0 : st_Act L N j)) = 0 := by
      refine flA_der01 ?_; simpa using hasDerivAt_const (0 : ℂ) (F V K X φ)
    have z2 : st_der (m := 1) (n := 0) (fun V K => F V K X φ) V K (fun _ => (0 : st_Pot L N)) (fun _ => 0) = 0 := by
      refine flA_der10 ?_; simpa using hasDerivAt_const (0 : ℂ) (F V K X φ)
    rw [z1, add_zero] at j1; rw [z2, zero_add] at j2
    have ev : (a : ℂ) • v' + (b : ℂ) • (0 : st_Pot L N) = v := by rw [hv', stH_unscale ha.ne', smul_zero, add_zero]
    have ek : (a : ℂ) • (0 : st_Act L N j) + (b : ℂ) • k' = k := by rw [hk', stH_unscale hb.ne', smul_zero, zero_add]
    rw [ev, ek, ← j1, ← j2] at i1
    exact i1
  have ad := stH_adm_add (stH_adm_smul (a : ℂ) p2) (stH_adm_smul (b : ℂ) r2)
  refine ⟨stH_adm_congr e ad, ?_⟩
  rw [stH_nK_congr e]
  refine (stH_nK_add hρ (stH_adm_smul _ p2) (stH_adm_smul _ r2)).trans ((add_le_add ((stH_nK_smul hρ _ p2).trans (mul_le_mul_right p3 _))
    ((stH_nK_smul hρ _ r2).trans (mul_le_mul_right r3 _))).trans (le_of_eq ?_))
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, ← ENNReal.ofReal_mul ha.le,
    ← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]

theorem flC_real {f : ℂ → ℂ} {d : ℂ} (h : HasDerivAt f d 0) (t : ℝ) : HasDerivAt (fun s : ℝ => f ((s - t : ℝ) : ℂ)) d t := by
  have h1 : HasDerivAt (fun s : ℝ => ((s - t : ℝ) : ℂ)) 1 t := by simpa using ((hasDerivAt_id t).sub_const t).ofReal_comp
  have h2 := h.comp_of_eq t h1 (by simp)
  rw [mul_one] at h2; exact h2

set_option maxHeartbeats 1000000 in
/-- **The quadratic remainder of `K₊`.** -/
theorem flC_quadK (hρ : 0 < q.ρ) (hgp : 0 < gp) {dV : st_Pot L N} {dK : st_Act L N j} (H : ∀ t ∈ Set.Icc (0 : ℝ) 1, flC_bdD q g gp h Ch F (V + (t : ℂ) • dV) (K + (t : ℂ) • dK))
    (hC : ∀ m n, 0 ≤ Ch m n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : st_nV j h dV ≤ a) (hk : st_Adm dK) (hn : st_nK q 1 g dK ≤ ENNReal.ofReal b) :
    st_nK q 1 gp (F (V + dV) (K + dK) - F V K - flC_DK F V K dV dK) ≤ ENNReal.ofReal (a ^ 2 * Ch 2 0 + 2 * a * b * Ch 1 1 + b ^ 2 * Ch 0 2) := by
  set M := a ^ 2 * Ch 2 0 + 2 * a * b * Ch 1 1 + b ^ 2 * Ch 0 2 with hM
  have C20 := hC 2 0; have C11 := hC 1 1; have C02 := hC 0 2
  have M0 : 0 ≤ M := by positivity
  set v' : st_Pot L N := ((a⁻¹ : ℝ) : ℂ) • dV with hv'
  set k' : st_Act L N j := ((b⁻¹ : ℝ) : ℂ) • dK with hk'
  have ak' := stH_adm_smul ((b⁻¹ : ℝ) : ℂ) hk
  have nk' := flC_scK hρ hb hk hn
  have nv' := flC_scV (h := h) ha hv
  have ev : (a : ℂ) • v' = dV := stH_unscale ha.ne' dV
  have ek : (b : ℂ) • k' = dK := stH_unscale hb.ne' dK
  let W : ℝ → st_Pot L N := fun t => V + (t : ℂ) • dV
  let Q : ℝ → st_Act L N j := fun t => K + (t : ℂ) • dK
  let F1 : ℝ → st_Act L N (j + 1) := fun t => flC_DK F (W t) (Q t) dV dK
  let G20 : ℝ → st_Act L N (j + 1) := fun t X φ => st_der (fun V K => F V K X φ) (W t) (Q t) (fun _ : Fin 2 => v') (fun _ : Fin 0 => 0)
  let G11 : ℝ → st_Act L N (j + 1) := fun t X φ => st_der (fun V K => F V K X φ) (W t) (Q t) (fun _ : Fin 1 => v') (fun _ : Fin 1 => k')
  let G02 : ℝ → st_Act L N (j + 1) := fun t X φ => st_der (fun V K => F V K X φ) (W t) (Q t) (fun _ : Fin 0 => 0) (fun _ : Fin 2 => k')
  let F2 : ℝ → st_Act L N (j + 1) := fun t => (((a ^ 2 : ℝ) : ℂ) • G20 t + ((2 * a * b : ℝ) : ℂ) • G11 t) + ((b ^ 2 : ℝ) : ℂ) • G02 t
  have T20 := fun t ht => H t ht 2 0 (fun _ => v') (fun _ => 0) (fun _ => nv') (fun i => i.elim0) (fun i => i.elim0)
  have T11 := fun t ht => H t ht 1 1 (fun _ => v') (fun _ => k') (fun _ => nv') (fun _ => ak') (fun _ => nk')
  have T02 := fun t ht => H t ht 0 2 (fun _ => 0) (fun _ => k') (fun i => i.elim0) (fun _ => ak') (fun _ => nk')
  have A2 : ∀ t ∈ Set.Icc (0:ℝ) 1, st_Adm (F2 t) ∧ st_nK q 1 gp (F2 t) ≤ ENNReal.ofReal M := fun t ht => by
    have x := (T20 t ht).2; have y := (T11 t ht).2; have z := (T02 t ht).2
    have xa := stH_adm_smul ((a ^ 2 : ℝ) : ℂ) x.1
    have ya := stH_adm_smul ((2 * a * b : ℝ) : ℂ) y.1
    have za := stH_adm_smul ((b ^ 2 : ℝ) : ℂ) z.1
    have sm : ∀ {c C : ℝ} {A : st_Act L N (j + 1)}, 0 ≤ c → st_Adm A → st_nK q 1 gp A ≤ ENNReal.ofReal C → st_nK q 1 gp ((c : ℂ) • A) ≤ ENNReal.ofReal (c * C) :=
      fun {c C A} hc hA h => by
        refine (stH_nK_smul hρ _ hA).trans ((mul_le_mul_right h _).trans (le_of_eq ?_))
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc, ENNReal.ofReal_mul hc]
    refine ⟨stH_adm_add (stH_adm_add xa ya) za, ?_⟩
    refine (stH_nK_add hρ (stH_adm_add xa ya) za).trans ((add_le_add ((stH_nK_add hρ xa ya).trans (add_le_add (sm (by positivity) x.1 x.2) (sm (by positivity) y.1 y.2)))
      (sm (by positivity) z.1 z.2)).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have An := fun t ht X hX φ => flC_anK hρ (H t ht) (X := X) hX φ
  have dk : flC_Dir q g dK := flC_dirK hk hn
  -- first derivative along the segment
  have d1 : ∀ X, Conn (st_G L N (j + 1)) X → ∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => F (W s) (Q s) X φ) (F1 t X φ) t := fun X hX φ t ht => by
    refine (flC_real (flC_hd (An t ht X hX φ) dV dk) t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    have e1 : V + (t : ℂ) • dV + ((s - t : ℝ) : ℂ) • dV = W s := by simp only [W]; push_cast; module
    have e2 : K + (t : ℂ) • dK + ((s - t : ℝ) : ℂ) • dK = Q s := by simp only [Q]; push_cast; module
    simp only [e1, e2]
  have d2 : ∀ X, Conn (st_G L N (j + 1)) X → ∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => F1 s X φ) (F2 t X φ) t := fun X hX φ t ht => by
    have := flC_sec ((T11 t ht).1 X hX φ) ((T20 t ht).1 X hX φ) ((T02 t ht).1 X hX φ) a b t
    rw [ev, ek] at this
    have e : F2 t X φ = (a : ℂ) ^ 2 * G20 t X φ + 2 * a * b * G11 t X φ + (b : ℂ) ^ 2 * G02 t X φ := by simp [F2]
    rw [e]
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    have e1 : V + (t : ℂ) • dV + ((s - t : ℝ) : ℂ) • dV = W s := by simp only [W]; push_cast; module
    have e2 : K + (t : ℂ) • dK + ((s - t : ℝ) : ℂ) • dK = Q s := by simp only [Q]; push_cast; module
    simp only [F1, flC_DK, flC_D, e1, e2]
  have a1 : ∀ t ∈ Set.Icc (0:ℝ) 1, st_Adm (F1 t) := fun t ht => by
    refine (flC_D1 hρ (H t ht) (c := Ch 0 1) (hC 0 1) (hC 1 0) (fun k hk hk' => ?_) ha hb hv hk hn).1
    exact (H t ht 0 1 (fun _ => 0) (fun _ => k) (fun i => i.elim0) (fun _ => hk) (fun _ => hk')).2.2
  have b1 : ∀ t ∈ Set.Icc (0:ℝ) 1, st_nK q 1 gp (F1 t - F1 0) ≤ ENNReal.ofReal M := fun t ht => by
    have hs : ∀ s ∈ Set.Icc (0:ℝ) 1, s * t ∈ Set.Icc (0:ℝ) 1 := fun s hs => ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩
    have := stH_seg_nK (q := q) (a := 1) hρ hgp (F := fun s => F1 (s * t)) (F' := fun s => (t : ℂ) • F2 (s * t)) M0 (fun X hX φ s hs' => ?_)
      (fun X hX s hs' => (stH_adm_smul (t : ℂ) (A2 _ (hs s hs')).1).smooth X hX) (fun s hs' => ?_)
    · simpa using this
    · have x := (d2 X hX φ _ (hs s hs')).scomp s ((hasDerivAt_id s).mul_const t)
      simpa [Function.comp_def] using x
    · refine (stH_nK_smul hρ _ (A2 _ (hs s hs')).1).trans ((mul_le_mul_right (A2 _ (hs s hs')).2 _).trans ?_)
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ht.1, ← ENNReal.ofReal_mul ht.1]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left M0 ht.2)
  have z0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp
  have fin := stH_seg_nK (q := q) (a := 1) hρ hgp (F := fun s X φ => F (W s) (Q s) X φ - (s : ℂ) * F1 0 X φ) (F' := fun s => F1 s - F1 0) M0
    (fun X hX φ s hs => ?_) (fun X hX s hs => (stH_adm_sub (a1 s hs) (a1 0 z0)).smooth X hX) b1
  · have e : F (V + dV) (K + dK) - F V K - flC_DK F V K dV dK = (fun s X φ => F (W s) (Q s) X φ - (s : ℂ) * F1 0 X φ : ℝ → st_Act L N (j + 1)) 1 -
        (fun s X φ => F (W s) (Q s) X φ - (s : ℂ) * F1 0 X φ : ℝ → st_Act L N (j + 1)) 0 := by
      funext X φ
      simp only [W, Q, F1, Pi.sub_apply, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero]; ring
    rw [e]; exact fin
  · have x : HasDerivAt (fun s : ℝ => F (W s) (Q s) X φ - (s : ℂ) * F1 0 X φ) (F1 s X φ - ((1 : ℝ) : ℂ) * F1 0 X φ) s :=
      (d1 X hX φ s hs).sub (((hasDerivAt_id s).ofReal_comp).mul_const (F1 0 X φ))
    rw [Complex.ofReal_one, one_mul] at x; exact x
end
end Rg
