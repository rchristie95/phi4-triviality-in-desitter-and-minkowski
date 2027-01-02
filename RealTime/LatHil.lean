import RealTime.LatRp
import RealTime.LatEvo
import DSTriviality.BridgeAdS

/-!
# The Hilbert space and the transfer matrix

`Sym μ`: the law `μ` of the field is invariant under the shift and the reflection in time, and reflection positive for the planes `x₀ = 0` and `x₀ = 1/2`.
`exists_theory`: then the quantum theory `Theory μ` exists.  `sym_state`: infinite-volume states have these properties.
-/

open Finset Filter Topology MeasureTheory
open scoped ComplexOrder
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.OS

/-- What is used about the law. -/
structure Sym (μ : ProbabilityMeasure (Site → ℝ)) : Prop where
  shift : ∀ f, chr μ (mv (tr e0) f) = chr μ f
  refl : ∀ f, chr μ (mv th f) = chr μ f
  rp0 : (Matrix.of fun f g : Fut => chr μ (g.1 - mv th f.1)).PosSemidef
  rp1 : (Matrix.of fun f g : Fut => chr μ (mv (tr e0) g.1 - mv th f.1)).PosSemidef

/-! ### Moving functions -/

@[simp] lemma mv_apply (e : Site ≃ Site) (f : Site →₀ ℝ) (x : Site) : mv e f x = f (e.symm x) := rfl
lemma mv_sub (e : Site ≃ Site) (f g : Site →₀ ℝ) : mv e (f - g) = mv e f - mv e g := by ext x; simp
lemma mv_add (e : Site ≃ Site) (f g : Site →₀ ℝ) : mv e (f + g) = mv e f + mv e g := by ext x; simp
lemma mv_mv (e e' : Site ≃ Site) (f : Site →₀ ℝ) : mv e (mv e' f) = mv (e'.trans e) f := by ext x; simp

lemma th_apply (x : Site) : th x = Function.update x 0 (-x 0) := rfl
lemma th_symm (x : Site) : th.symm x = th x := rfl
lemma th0 (x : Site) : th x 0 = -x 0 := by simp [th_apply]
lemma tr_apply (b x : Site) : tr b x = x + b := rfl
lemma tr_symm (b x : Site) : (tr b).symm x = x - b := (sub_eq_add_neg x b).symm

lemma mv_th (f : Site →₀ ℝ) : mv th (mv th f) = f := by
  ext x; change f (th (th x)) = f x; congr 1; simp [th_apply]

lemma th_tr (f : Site →₀ ℝ) : mv (tr e0) (mv th (mv (tr e0) f)) = mv th f := by
  ext x
  simp only [mv_apply, tr_symm, th_symm]
  congr 1
  ext i
  by_cases h : i = 0
  · subst h; simp [th_apply, e0]
  · simp [th_apply, e0, h]

/-- One step of the shift. -/
noncomputable def tau (f : Fut) : Fut := ⟨mv (tr e0) f.1, fun x hx => by
  rw [mv_apply, tr_symm] at hx
  have := f.2 _ hx
  simp [e0] at this; omega⟩

lemma now0 (y : Fin 3 → ℤ) : now y 0 = 0 := rfl

lemma atZero_out (h : (Fin 3 → ℤ) →₀ ℝ) {x : Site} (hx : atZero h x ≠ 0) : x 0 = 0 := by
  by_contra k
  refine hx (Finsupp.mapDomain_of_notMem_range _ _ ?_)
  rintro ⟨y, rfl⟩; exact k (now0 y)

lemma th_fix {x : Site} (hx : x 0 = 0) : th x = x := by rw [th_apply, hx, neg_zero, ← hx, Function.update_eq_self]

lemma atZero_th (h : (Fin 3 → ℤ) →₀ ℝ) : mv th (atZero h) = atZero h := by
  ext x
  rw [mv_apply, th_symm]
  by_cases hx : x 0 = 0
  · rw [th_fix hx]
  · have : ∀ z : Site, z 0 ≠ 0 → atZero h z = 0 := fun z hz => by by_contra k; exact hz (atZero_out h k)
    rw [this x hx, this _ (by rw [th0]; omega)]

/-- Adding a function at time zero. -/
noncomputable def plus (h : (Fin 3 → ℤ) →₀ ℝ) (f : Fut) : Fut := ⟨atZero h + f.1, fun x hx => by
  rw [_root_.add_apply] at hx
  by_cases k : atZero h x = 0
  · rw [k, zero_add] at hx; exact f.2 x hx
  · exact (atZero_out h k).ge⟩

section ex
variable {μ : ProbabilityMeasure (Site → ℝ)}

/-- The kernel. -/
noncomputable def KL (μ : ProbabilityMeasure (Site → ℝ)) : Matrix Fut Fut ℂ := .of fun f g => chr μ (g.1 - mv th f.1)

lemma KL_symm (S : Sym μ) (f g : Fut) : KL μ (tau f) g = KL μ f (tau g) := by
  change chr μ (g.1 - mv th (mv (tr e0) f.1)) = chr μ (mv (tr e0) g.1 - mv th f.1)
  rw [← S.shift, mv_sub, th_tr]

lemma iter_symm (S : Sym μ) (n : ℕ) : ∀ f g, KL μ (tau^[n] f) g = KL μ f (tau^[n] g) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => intro f g; rw [Function.iterate_succ_apply, ih, KL_symm S]; exact congrArg (KL μ f) (Function.iterate_succ_apply' tau n g).symm

/-- The shift is a contraction. -/
lemma contr_tau (S : Sym μ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : Fut → H} (R : Rep (KL μ) H v) : Contr v tau := fun c => by
  set W : ℕ → H := fun s => Finsupp.linearCombination ℂ (v ∘ tau^[s]) c with hW
  have W0 : W 0 = Finsupp.linearCombination ℂ v c := rfl
  have sq : ∀ s, ‖W s‖ ^ 2 ≤ ‖W 0‖ * ‖W (s + s)‖ := fun s => by
    have e : inner ℂ (W s) (W s) = inner ℂ (W 0) (W (s + s)) := by
      simp only [hW]
      rw [R.lc_inner, R.lc_inner]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [iter_symm S, ← Function.iterate_add_apply]; rfl
    have n := norm_inner_le_norm (𝕜 := ℂ) (W 0) (W (s + s))
    rw [← e, inner_self_eq_norm_sq_to_K] at n
    simpa using n
  have n1 : ∀ f, ‖v f‖ ≤ 1 := fun f => by
    have : ‖inner ℂ (v f) (v f)‖ ≤ 1 := by rw [R.ip]; exact chr_norm μ _
    rw [inner_self_eq_norm_sq_to_K] at this
    have : ‖v f‖ ^ 2 ≤ 1 := by simpa using this
    nlinarith [norm_nonneg (v f)]
  have b : ∀ s, ‖W s‖ ≤ ∑ x ∈ c.support, ‖c x‖ := fun s => by
    simp only [hW, Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (n1 _)
  have bd : BddAbove (Set.range fun s => ‖W s‖) := ⟨_, by rintro _ ⟨s, rfl⟩; exact b s⟩
  set N := ⨆ s, ‖W s‖ with hN
  have up : ∀ s, ‖W s‖ ≤ N := fun s => le_ciSup bd s
  have N0 : 0 ≤ N := (norm_nonneg _).trans (up 0)
  have k : N ≤ √(‖W 0‖ * N) := ciSup_le fun s => Real.le_sqrt_of_sq_le ((sq s).trans (mul_le_mul_of_nonneg_left (up _) (norm_nonneg _)))
  have k2 : N ^ 2 ≤ ‖W 0‖ * N := by
    have := pow_le_pow_left₀ N0 k 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have fin : N ≤ ‖W 0‖ := by
    rcases N0.eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg _
    · rw [pow_two] at k2; exact le_of_mul_le_mul_right k2 h
  rw [← W0]
  exact (up 1).trans fin

lemma KL_plus (h : (Fin 3 → ℤ) →₀ ℝ) (f g : Fut) : KL μ (plus h f) (plus h g) = KL μ f g := by
  change chr μ (atZero h + g.1 - mv th (atZero h + f.1)) = chr μ (g.1 - mv th f.1)
  rw [mv_add, atZero_th, add_sub_add_left_eq_sub]

/-- **The quantum theory exists.** -/
theorem exists_theory (S : Sym μ) : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (v : Fut → H) (T : H →L[ℂ] H)
    (W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H) (E : ℂ → H →L[ℂ] H), Theory μ v T W E := by
  obtain ⟨H, i1, i2, i3, v, R⟩ := exists_hilbert (KL μ) S.rp0
  have C := contr_tau S R
  have A0 : 0 ≤ op v tau := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · exact R.sesq (P := op v tau) (Q := 1) (P' := 1) (Q' := op v tau) (fun x y => by
        rw [R.op_v C, R.op_v C]
        change inner ℂ (v (tau x)) (v y) = inner ℂ (v x) (v (tau y))
        rw [R.ip, R.ip, KL_symm S]) x y
    · refine R.dense.induction_on (p := fun x => 0 ≤ (op v tau).reApplyInnerSelf x) x ?_ fun c => ?_
      · exact isClosed_le continuous_const ((op v tau).reApplyInnerSelf_continuous)
      · rw [ContinuousLinearMap.reApplyInnerSelf_apply, R.op_lc C]
        have a := R.lc_inner (σ := tau) (ρ := id) c c
        rw [Function.comp_id] at a
        rw [a]
        have p := (Complex.le_def.1 (S.rp1.2 c)).1
        refine p.trans_eq (congrArg Complex.re ?_)
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
        have : KL μ (tau f) (id g) = chr μ (mv (tr e0) g.1 - mv th f.1) := KL_symm S f g
        rw [this]; change star (c f) * chr μ (mv (tr e0) g.1 - mv th f.1) * c g = _; ring
  have A1 : ‖op v tau‖ ≤ 1 := (op v tau).opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact R.op_norm C x
  obtain ⟨E, hE, hc, -⟩ := exists_evo A0 A1
  refine ⟨H, i1, i2, i3, v, op v tau, fun h => op v (plus h), E, ⟨fun f g => R.ip f g, R.dense, fun f g e => ?_, fun h f g e => ?_, hE, hc⟩⟩
  · rw [R.op_v C]; congr 1; exact Subtype.ext e.symm
  · rw [R.op_v (R.contr_sym (KL_plus h))]; congr 1; exact Subtype.ext e.symm

end ex

/-! ### States -/

open DSTriviality.Dom DSTriviality.Flat in
/-- A state as a limit of laws in finite volume. -/
lemma state_lim {ρ ρ' : Measure ℝ} (G : Good ρ ρ') {J : ℝ} (J0 : 0 ≤ J) {μ : ProbabilityMeasure (Site → ℝ)} (h : State ρ J μ) : IsLim G.nice.law (fl J.toNNReal) (fun _ => True) μ := by
  obtain ⟨m, hm, st⟩ := h
  refine ⟨_, exh_cube hm, (lim_iff G.nice G.same).2 fun F => ?_⟩
  simpa only [flat_K ρ J0] using st F

open DSTriviality.Flat in
lemma fl_perm {J : NNReal} (e : Site ≃ Site) (h : ∀ x y, nbr (e x) (e y) ↔ nbr x y) (x y : Site) : fl J (e x) (e y) = fl J x y := by
  have q : Spin.nn (e x) (e y) ↔ Spin.nn x y := by rw [← nbr_iff, ← nbr_iff]; exact h x y
  unfold fl
  by_cases k : Spin.nn x y
  · rw [ite_eq_left k, ite_eq_left (q.2 k)]
  · rw [ite_eq_right k, ite_eq_right (mt q.1 k)]

lemma nbr_tr (b x y : Site) : nbr (tr b x) (tr b y) ↔ nbr x y := by unfold nbr; simp [tr_apply]

open DSTriviality.Dom DSTriviality.Flat in
/-- **The law of a state is invariant under translations.** -/
theorem state_tr {ρ ρ' : Measure ℝ} (G : Good ρ ρ') {J : ℝ} (J0 : 0 ≤ J) {μ : ProbabilityMeasure (Site → ℝ)} (h : State ρ J μ) (b : Site) (f : Site →₀ ℝ) : chr μ (mv (tr b) f) = chr μ f := by
  obtain ⟨M, hM⟩ := G.bdd J.toNNReal
  exact chr_equiv G.nice (below_fl _) hM le_rfl (fun x _ => by rw [neg_zero]; exact fl_nonneg x x) (state_lim G J0 h) (state_lim G J0 h) (tr b) (fun _ => Iff.rfl) (fl_perm _ (nbr_tr b)) f

open DSTriviality.Dom DSTriviality.Flat in
/-- **Infinite-volume states are invariant and reflection positive.** -/
theorem sym_state {ρ ρ' : Measure ℝ} (G : Good ρ ρ') {J : ℝ} (J0 : 0 ≤ J) {μ : ProbabilityMeasure (Site → ℝ)} (h : State ρ J μ) : Sym μ := by
  obtain ⟨M, hM⟩ := G.bdd J.toNNReal
  have l := state_lim G J0 h
  have U : ∀ x : Site, True → -(0 : ℝ) ≤ fl J.toNNReal x x := fun x _ => by rw [neg_zero]; exact fl_nonneg x x
  let th1 : Site ≃ Site := Function.Involutive.toPerm (Spin.refl (0 : Fin 4) 1) (Spin.refl_refl 0 _)
  have t0 : ∀ x, th x = Spin.refl (0 : Fin 4) 0 x := fun x => by
    ext i; by_cases h : i = 0
    · subst h; rw [th0, Spin.refl_same]; omega
    · rw [Spin.refl_other h, th_apply, Function.update_of_ne h]
  have M0 : Mir (fun _ => True) (fl J.toNNReal) th fun x => ((0 : ℕ) : ℤ) < 2 * x 0 := by
    have m := mir_ax (J := J.toNNReal) 0
    have e : (th : Site → Site) = Spin.refl (0 : Fin 4) 0 := funext t0
    refine ⟨fun x => ?_, fun _ => Iff.rfl, fun x y => ?_, fun x => ?_, fun x => ?_, fun x y => ?_⟩ <;> rw [e]
    exacts [m.inv x, m.Ki x y, m.dis x, m.fix x, m.cross x y]
  have M1 : Mir (fun _ => True) (fl J.toNNReal) th1 fun x => ((1 : ℕ) : ℤ) < 2 * x 0 := by
    have m := mir_ax (J := J.toNNReal) 1
    exact ⟨m.inv, fun _ => Iff.rfl, m.Ki, m.dis, m.fix, m.cross⟩
  refine ⟨state_tr G J0 h e0, chr_equiv G.nice (below_fl _) hM le_rfl U l l th M0.dom M0.cpl, ?_, ?_⟩
  · refine rp_state G.nice (below_fl _) hM le_rfl U M0 l (fun f : Fut => f.1) fun f x hx => ?_
    rcases (f.2 x hx).eq_or_lt with a | a
    · exact Or.inr (th_fix a.symm)
    · left; simpa using a
  · have := rp_state G.nice (below_fl _) hM le_rfl U M1 l (fun f : Fut => (tau f).1) fun f x hx => ?_
    · refine (congrArg Matrix.PosSemidef ?_).mp this
      ext f g
      change chr μ (mv (tr e0) g.1 - mv th1 (mv (tr e0) f.1)) = chr μ (mv (tr e0) g.1 - mv th f.1)
      congr 2
      ext x
      simp only [mv_apply, tr_symm, th_symm]
      congr 1
      change Spin.refl (0 : Fin 4) 1 x - e0 = th x
      ext i
      by_cases h : i = 0
      · subst h; rw [Pi.sub_apply, Spin.refl_same, th0]; simp [e0]
      · rw [Pi.sub_apply, Spin.refl_other h, th_apply, Function.update_of_ne h]; simp [e0, h]
    · left
      change mv (tr e0) f.1 x ≠ 0 at hx
      rw [mv_apply, tr_symm] at hx
      have := f.2 _ hx
      simp [e0] at this
      push_cast; omega

end RealTime.Lat
