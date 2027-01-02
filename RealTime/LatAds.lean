import RealTime.LatLim
import RealTime.AdsTMain
import RealTime.AdsTLat

/-!
# Lattice dynamics in anti-de Sitter space

`sym_half`: the states on the half-space are invariant under translations of time and reflection positive, so they have a transfer matrix.  `ads_lim`: the evolutions converge.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ComplexOrder
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Flat DSTriviality.Dom DSTriviality.OS
open DSTriviality.Phi4 (Cfg)
open RealTime.AdsT (HTest HD SymK GoodK wt site slide trefl tvec PosT)

/-! ### The states -/

lemma nbr_th (x y : Site) : nbr (th x) (th y) ↔ nbr x y := by
  have e : (Spin.refl (0 : Fin 4) 0 : Site → Site) = th := funext fun x => by
    ext i; by_cases h : i = 0
    · subst h; rw [th0, Spin.refl_same]; omega
    · rw [Spin.refl_other h, th_apply, Function.update_of_ne h]
  unfold nbr
  have : ∀ i, (th x i - th y i).natAbs = (x i - y i).natAbs := fun i => by
    by_cases h : i = 0
    · subst h; rw [th0, th0]; omega
    · rw [th_apply, th_apply, Function.update_of_ne h, Function.update_of_ne h]
  simp only [this]

/-- A reflection of time fits with couplings between neighbours. -/
lemma mir_half {k : Site → Site → ℝ} (Ks : SymK k) (ε : ℕ) (θ : Site ≃ Site) (e : ∀ x, θ x = Spin.refl (0 : Fin 4) ε x) : Mir HD k θ fun x => (ε : ℤ) < 2 * x 0 := by
  have m := mir_ax (J := 1) ε
  have e' : (θ : Site → Site) = Spin.refl (0 : Fin 4) ε := funext e
  have e3 : ∀ x, θ x 3 = x 3 := fun x => by rw [e, Spin.refl_other (by decide)]
  have nb : ∀ x y, nbr (θ x) (θ y) ↔ nbr x y := fun x y => by
    unfold nbr
    have : ∀ i, (θ x i - θ y i).natAbs = (x i - y i).natAbs := fun i => by
      rw [e, e]
      by_cases h : i = 0
      · subst h; rw [Spin.refl_same, Spin.refl_same]; omega
      · rw [Spin.refl_other h, Spin.refl_other h]
    simp only [this]
  refine ⟨fun x => by rw [e']; exact m.inv x, fun x => by unfold HD; rw [e3], Ks.sym θ nb e3, fun x => by rw [e']; exact m.dis x, fun x => by rw [e']; exact m.fix x, fun x y hx hy ne => ?_⟩
  have ny : ¬ (ε : ℤ) < 2 * θ y 0 := by have := m.dis y hy; rwa [← e] at this
  refine Ks.off _ _ (fun h => ny (h ▸ hx)) fun h => ?_
  have c := m.cross x y hx hy ne
  rw [← e] at c
  unfold fl at c
  rw [ite_eq_left ((nbr_iff _ _).1 h)] at c
  simp at c

/-- **The states on the half-space are invariant and reflection positive.** -/
theorem sym_half {ρ : Measure ℝ} {J : ℝ≥0} {k : Site → Site → ℝ} (N : Dom.Nice ρ) (H : Below J k HD) {M : ℝ} (hM : Bdd ρ J M) {U : ℝ} (U0 : 0 ≤ U) (hU : ∀ x, HD x → -U ≤ k x x) (Ks : SymK k)
    {σ : ProbabilityMeasure (Site → ℝ)} (l : IsLim N.law k HD σ) : Sym σ := by
  let th1 : Site ≃ Site := Function.Involutive.toPerm (Spin.refl (0 : Fin 4) 1) (Spin.refl_refl 0 _)
  have t0 : ∀ x, th x = Spin.refl (0 : Fin 4) 0 x := fun x => by
    ext i; by_cases h : i = 0
    · subst h; rw [th0, Spin.refl_same]; omega
    · rw [Spin.refl_other h, th_apply, Function.update_of_ne h]
  have M0 := mir_half Ks 0 th t0
  have M1 := mir_half Ks 1 th1 fun _ => rfl
  have e3 : ∀ x, tr e0 x 3 = x 3 := fun x => by rw [tr_apply]; simp [e0]
  refine ⟨chr_equiv N H hM U0 hU l l (tr e0) (fun x => by unfold HD; rw [e3]) (Ks.sym _ (nbr_tr e0) e3), chr_equiv N H hM U0 hU l l th M0.dom M0.cpl, ?_, ?_⟩
  · refine rp_state N H hM U0 hU M0 l (fun f : Fut => f.1) fun f x hx => ?_
    rcases (f.2 x hx).eq_or_lt with a | a
    · exact Or.inr (th_fix a.symm)
    · left; simpa using a
  · have := rp_state N H hM U0 hU M1 l (fun f : Fut => (tau f).1) fun f x hx => ?_
    · refine (congrArg Matrix.PosSemidef ?_).mp this
      ext f g
      change chr σ (mv (tr e0) g.1 - mv th1 (mv (tr e0) f.1)) = chr σ (mv (tr e0) g.1 - mv th f.1)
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

theorem sym_seq {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K) {ρ ρ' : ℕ → Measure ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqH ρ ρ' K J M2 L μ σ) (n : ℕ) : Sym (σ n) := by
  obtain ⟨M, hM⟩ := (s.good n).bdd (J n).toNNReal
  obtain ⟨U, U0, hU⟩ := hK.low (J n) (M2 n) (s.J0 n) (s.mass n)
  exact sym_half (s.good n).nice (hK.le _ _ (s.J0 n) (s.mass n)) hM U0 hU (hK.sym _ _) (AdsT.seq_lim s n)

/-! ### The fields -/

lemma pr_inj {f g : Site →₀ ℝ} (h : ∀ φ, pr f φ = pr g φ) : f = g := by
  classical
  ext x
  have := h (Pi.single x 1)
  have e : ∀ f : Site →₀ ℝ, pr f (Pi.single x 1) = f x := fun f => by
    unfold pr
    rw [Finsupp.sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, mul_zero]) (by simp), Pi.single_eq_same, mul_one]
  rwa [e, e] at this

/-- Test functions of anti-de Sitter space at positive times. -/
abbrev PA := {f : HTest // PosT f}

lemma wt_fut (c : ℝ) {L : ℕ} (hL : 0 < L) {f : HTest} (hf : PosT f) (x : Site) (h : wt c hL f x ≠ 0) : 0 ≤ x 0 := by
  rw [AdsT.wt_apply] at h
  have := hf _ (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  have l : (0 : ℝ) < L := by exact_mod_cast hL
  unfold site at this
  rw [lt_div_iff₀ l, zero_mul] at this
  exact_mod_cast this.le

/-- The smeared fields as elements of `Fut`. -/
noncomputable def wF (c : ℝ) {L : ℕ} (hL : 0 < L) (f : PA) : Fut := ⟨wt c hL f.1, wt_fut c hL f.2⟩

lemma wF_pr (S : ℝ) {L : ℕ} (hL : 0 < L) (f : PA) (φ : Site → ℝ) : pr (wF (1 / √S) hL f).1 φ = TA S L f.1.1 φ := (AdsT.TA_sum S hL f.1 φ).symm

theorem ads_fields (L : ℕ → ℕ) (μ : ℕ → ProbabilityMeasure (Site → ℝ)) : AdsFields L μ := fun f hf => by
  have : ∀ n, ∃ F : Fut, ∀ φ, pr F.1 φ = TA (Sig (μ n) (L n)) (L n) f.1 φ := fun n => by
    rcases Nat.eq_zero_or_pos (L n) with h | h
    · refine ⟨nul, fun φ => ?_⟩
      change pr 0 φ = _
      rw [pr_zero, h]; unfold TA; simp
    · exact ⟨_, wF_pr _ h ⟨f, hf⟩⟩
  choose F hF using this
  exact ⟨F, hF⟩

/-- Steps in time. -/
lemma wt_time (c : ℝ) {L : ℕ} (hL : 0 < L) (f : HTest) (t : ℕ) : wt c hL (slide (tvec ((t : ℝ) / L)) f) = mv (tr (Pi.single 0 (t : ℤ))) (wt c hL f) := by
  have := AdsT.wt_slide c hL (Pi.single 0 (t : ℤ)) f
  have e1 : (fun i => ((Pi.single 0 (t : ℤ) : Fin 3 → ℤ) i : ℝ) / L) = tvec ((t : ℝ) / L) := by
    ext i; by_cases h : i = 0
    · subst h; simp [tvec]
    · simp [tvec, h]
  have e2 : (![(Pi.single 0 (t : ℤ) : Fin 3 → ℤ) 0, (Pi.single 0 (t : ℤ) : Fin 3 → ℤ) 1, (Pi.single 0 (t : ℤ) : Fin 3 → ℤ) 2, 0] : Site) = Pi.single 0 (t : ℤ) := by
    ext i; fin_cases i <;> simp
  rw [e1, e2] at this
  exact this

lemma wt_refl (c : ℝ) {L : ℕ} (hL : 0 < L) (f : HTest) : wt c hL (trefl f) = mv th (wt c hL f) := by
  refine (AdsT.wt_csym c hL _ _ _ _ f).trans ?_
  ext x
  rw [Finsupp.equivMapDomain_apply, mv_apply, th_symm, Equiv.symm_symm]
  congr 1
  ext i
  change ((Function.update (1 : Fin 4 → ℤˣ) 0 (-1)) i : ℤ) * x i = _
  by_cases h : i = 0
  · subst h; rw [th0]; simp
  · rw [th_apply, Function.update_of_ne h, Function.update_of_ne h]; simp

/-! ### The limit -/

/-- Characteristic functions. -/
lemma field_chr {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} {C : HTest → HTest → ℝ} (F : AdsT.FieldLim L μ σ C) (f : HTest) :
    Tendsto (fun n => ∫ φ, Complex.exp ((TA (Sig (μ n) (L n)) (L n) f.1 φ : ℂ) * Complex.I) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(C f f) / 2))) := by
  obtain ⟨ν, h1, h2⟩ := F.law 1 fun _ => f
  obtain ⟨w, hw, hν⟩ := h2 fun _ => 1
  have c : Continuous fun x : Fin 1 → ℝ => Complex.exp ((x 0 : ℂ) * Complex.I) := by fun_prop
  have l := h1 (BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Fin 1 → ℝ => Complex.exp ((x 0 : ℂ) * Complex.I)) c 1 fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  refine l.trans (le_of_eq ?_)
  congr 1
  change ∫ x, Complex.exp ((x 0 : ℂ) * Complex.I) ∂(ν : Measure (Fin 1 → ℝ)) = _
  have e : (fun x : Fin 1 → ℝ => ∑ i, (1 : ℝ) * x i) = fun x => x 0 := by ext x; simp
  rw [e] at hν
  have m : ∫ x, Complex.exp ((x 0 : ℂ) * Complex.I) ∂(ν : Measure (Fin 1 → ℝ)) = ∫ y, Complex.exp ((y : ℂ) * Complex.I) ∂gaussianReal 0 w := by
    rw [← hν, integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop : Continuous fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I)).aestronglyMeasurable]
  have g := charFun_gaussianReal (μ := 0) (v := w) 1
  rw [charFun_apply_real] at g
  have hw : (w : ℝ) = C f f := by rw [hw]; simp
  rw [m]
  refine (integral_congr_ae (ae_of_all _ fun y => by simp)).trans (g.trans ?_)
  rw [← hw]; push_cast; congr 1; simp; ring

/-- The limit for a sequence. -/
theorem ads_lim {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} {C : HTest → HTest → ℝ} (sc : Tendsto L atTop atTop) (FL : AdsT.FieldLim L μ σ C)
    {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] {v : ∀ n, Fut → H n} {T : ∀ n, H n →L[ℂ] H n} {W : ∀ n, ((Fin 3 → ℤ) →₀ ℝ) → H n →L[ℂ] H n}
    {E : ∀ n, ℂ → H n →L[ℂ] H n} (Q : ∀ n, Theory (σ n) (v n) (T n) (W n) (E n))
    {G K : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] {w : HTest → G} {EE : ℂ → G →L[ℂ] G} {P : (Fin 3 → ℝ) → G →L[ℂ] G}
    {k : HTest → K} {E₁ : ℂ → K →L[ℂ] K} {P₁ : (Fin 3 → ℝ) → K →L[ℂ] K} (X : AdsT.Theory C w EE P k E₁ P₁) {f g : HTest} (hf : PosT f) (hg : PosT g) {F F' : ℕ → Fut}
    (hF : ∀ n φ, pr (F n).1 φ = TA (Sig (μ n) (L n)) (L n) f.1 φ) (hF' : ∀ n φ, pr (F' n).1 φ = TA (Sig (μ n) (L n)) (L n) g.1 φ) {z : ℂ} (hz : 0 ≤ z.re) :
    Tendsto (fun n => inner ℂ (v n (F n)) (E n (L n * z) (v n (F' n)))) atTop (𝓝 (inner ℂ (w f) (EE z (w g)))) := by
  set M : ℕ → ℕ := fun n => max 1 (L n) with hM
  have M0 : ∀ n, 0 < M n := fun n => lt_of_lt_of_le one_pos (le_max_left _ _)
  have ML : ∀ᶠ n in atTop, M n = L n := (sc.eventually_ge_atTop 1).mono fun n hn => max_eq_right hn
  set c : ℕ → ℝ := fun n => 1 / √(Sig (μ n) (L n)) with hc
  let V : ∀ n, PA → H n := fun n f => v n (wF (c n) (M0 n) f)
  have Me : ∀ᶠ n in atTop, ∀ (f : PA) (F : Fut), (∀ φ, pr F.1 φ = TA (Sig (μ n) (L n)) (L n) f.1.1 φ) → v n F = V n f := ML.mono fun n hn f F h => by
    refine congrArg (v n) (Subtype.ext (pr_inj fun φ => ?_))
    rw [h, wF_pr, hn]
  -- the frame
  have Fr : Frame V fun f : PA => w f.1 := by
    refine ⟨fun f g => ?_, dense_lc ?_⟩
    · rw [X.inner_field _ _ f.2 g.2]
      refine (field_chr FL (g.1 - trefl f.1)).congr' (ML.mono fun n hn => ?_)
      change _ = inner ℂ (v n _) (v n _)
      rw [(Q n).ip]
      unfold chr
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      dsimp only
      have : (wF (c n) (M0 n) g).1 - mv th (wF (c n) (M0 n) f).1 = wt (c n) (M0 n) (g.1 - trefl f.1) := by
        change wt (c n) (M0 n) g.1 - mv th (wt (c n) (M0 n) f.1) = _
        rw [← wt_refl, sub_eq_add_neg g.1, AdsT.wt_add, ← neg_one_smul ℝ (trefl f.1), AdsT.wt_smul, neg_one_smul, ← sub_eq_add_neg]
      rw [this]
      change _ = Complex.exp (((wt (c n) (M0 n) (g.1 - trefl f.1)).sum fun x a => a * φ x : ℝ) * Complex.I)
      have t := (congrArg (fun m => TA (Sig (μ n) (L n)) m (g.1 - trefl f.1).1 φ) hn).symm.trans (AdsT.TA_sum (Sig (μ n) (L n)) (M0 n) (g.1 - trefl f.1) φ)
      rw [← t]
    · have := X.dyn.dense
      have e : w '' {f | PosT f} = Set.range fun f : PA => w f.1 := by
        ext x; constructor
        · rintro ⟨f, hf, rfl⟩; exact ⟨⟨f, hf⟩, rfl⟩
        · rintro ⟨f, rfl⟩; exact ⟨f.1, f.2, rfl⟩
      rwa [e] at this
  have B : Bare EE := ⟨X.dyn.zero, X.dyn.add, X.dyn.contr, X.dyn.adj, X.dyn.holo, X.dyn.cont⟩
  have Mp : ∀ n, (0 : ℝ) < M n := fun n => by exact_mod_cast M0 n
  have O := conv_evo Fr (fun n => (Q n).evo.toEvo) (evo_of B) (evol_dense B) (a := fun n => 1 / (M n : ℝ)) (fun n => by have := Mp n; positivity) (k := M) (Eventually.of_forall fun n => M0 n)
    (tendsto_const_nhds.congr fun n => by rw [one_div, inv_mul_cancel₀ (Mp n).ne']) (by
      refine OConv.of_v (Eventually.of_forall fun n x => T_le Q n _ x) (X.dyn.contr 1 (by simp)) fun f => ?_
      have hs : PosT (slide (tvec 1) f.1) := fun y hy => by
        have : 0 < (y - AdsT.hvec (tvec 1)) 0 := f.2 _ hy
        have e : AdsT.hvec (tvec 1) 0 = 1 := by simp [AdsT.hvec, tvec]
        rw [Pi.sub_apply, e] at this
        linarith
      have s := X.dyn.euclid 1 zero_le_one f.1 f.2
      rw [Complex.ofReal_one] at s
      rw [s]
      have t := conv_v (V := V) (W := fun f : PA => w f.1) ⟨_, hs⟩
      convert t using 2 with n
      change (T n ^ M n) (v n _) = v n _
      rw [(Q n).iter]
      refine congrArg (v n) (Subtype.ext ?_)
      have h := wt_time (c n) (M0 n) f.1 (M n)
      rw [div_self (Mp n).ne'] at h
      change _ = wt (c n) (M0 n) (slide (tvec 1) f.1)
      rw [h]
      ext x
      rw [tau_iter, mv_apply, tr_symm]; rfl) hz
  refine ((conv_v (V := V) (W := fun f : PA => w f.1) ⟨f, hf⟩).ip Fr (O _ _ (conv_v ⟨g, hg⟩))).congr' ?_
  filter_upwards [Me, ML] with n h1 h2
  rw [h1 ⟨f, hf⟩ _ (hF n), h1 ⟨g, hg⟩ _ (hF' n)]
  have : z / ((1 / (M n : ℝ) : ℝ) : ℂ) = L n * z := by rw [← h2]; push_cast; rw [one_div, div_inv_eq_mul, mul_comm]
  rw [this]

theorem ads_of {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K) {ρ ρ' : ℕ → Measure ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqH ρ ρ' K J M2 L μ σ) :
    (∀ n, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (v : Fut → H) (T : H →L[ℂ] H) (W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H) (E : ℂ → H →L[ℂ] H), Theory (σ n) v T W E) ∧
    AdsFields L μ ∧ AdsLatticeLimit L μ σ := by
  refine ⟨fun n => exists_theory (sym_seq hK s n), ads_fields L μ, ?_⟩
  intro H _ _ _ v T W E Q ns C mono FL G K _ _ _ _ _ w EE P k E₁ P₁ X f g hf hg F F' hF hF' z hz
  exact ads_lim (s.scale.comp mono.tendsto_atTop) FL (fun i => Q (ns i)) X hf hg (F := fun i => F (ns i)) (F' := fun i => F' (ns i)) (fun i => hF (ns i)) (fun i => hF' (ns i)) hz

end RealTime.Lat
