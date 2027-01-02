import RealTime.LatWConc

/-!
# The free theory on anti-de Sitter space is the theory in Poincaré time

`conc_time`: on the Hilbert spaces of `FreeTheory .adS` the covariance `covH g` has the theory `AdsT.Theory`, with the evolution given at real times by the isometries `para (-s, 0, 0)`.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate Matrix ENNReal
open FlatTriviality

namespace RealTime.Lat

open RealTime.AdsT (HTest PosT HalfCov slide tvec hvec trefl PH K1 KF ext0 Eop Wop)
open DSTriviality.Mink (hp quart)
open DSTriviality.OS (Rep)

section dyn
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : HTest → K} {E₁ : ℂ → K →L[ℂ] K} {W₁ W₂ : (Fin 3 → ℝ) → K →L[ℂ] K}

lemma dyn_congr (D : AdsT.Dynamics k E₁ W₁) (h : ∀ a, a 0 = 0 → W₂ a = W₁ a) : AdsT.Dynamics k E₁ W₂ :=
  { D with
    space := fun a ha f hf => by rw [h a ha]; exact D.space a ha f hf
    space_unitary := fun a ha x y => by rw [h a ha]; exact D.space_unitary a ha x y
    space_add := fun a b ha hb => by rw [h a ha, h b hb, h (a + b) (by simp [ha, hb])]; exact D.space_add a b ha hb
    space_comm := fun a ha z hz => by rw [h a ha]; exact D.space_comm a ha z hz
    space_cont := fun x => (D.space_cont x).congr fun a ha => by rw [h a ha] }

end dyn

section part
variable {W : ℂ → ℂ} {Δ : ℤ} {g : ℝ → ℝ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : ((Fin 4 → ℝ) → ℝ) → K}
  (P : Particle .adS W Δ (halfE g) k w U q) (hC : HalfCov fun f h => covH g f.1 h.1)
include P hC

/-- The vectors `q f` for all test functions at positive times. -/
lemma exists_kk : ∃ kk : HTest → K, (∀ f, Str f → kk f = q f.1) ∧ Rep (K1 fun f h => covH g f.1 h.1) K fun f : PH => kk f.1 := by
  obtain ⟨H', i1, i2, i3, K', j1, j2, j3, v', E', W', k', E₁', W₁', X⟩ := AdsT.real_time_half hC
  have d : DenseRange (lc fun f : {f : HTest // Str f} => k' f.1) := by
    refine dense_lc (dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset ?_))
    rw [← X.dyn_one.dense.closure_eq]
    refine closure_minimal ?_ isClosed_closure
    rw [← Submodule.topologicalClosure_coe]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    have l : Tendsto (fun t : ℝ => E₁' t (k' f)) (𝓝[>] 0) (𝓝 (k' f)) := by
      have c := X.dyn_one.cont (k' f) 0 (by simp)
      have m : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[{z | 0 ≤ z.re}] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := Complex.continuous_ofReal.tendsto 0; rw [Complex.ofReal_zero] at this; exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht; exact (ht : (0 : ℝ) < t).le
      have := c.tendsto.comp m
      rw [X.dyn_one.zero] at this; exact this
    rw [Submodule.topologicalClosure_coe]
    refine mem_closure_of_tendsto l ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [X.dyn_one.euclid t (ht : (0 : ℝ) < t).le f hf]
    exact Submodule.subset_span ⟨⟨_, str_slide hf ht⟩, rfl⟩
  have gr : ∀ f h : {f : HTest // Str f}, inner ℂ (k' f.1) (k' h.1) = inner ℂ (q f.1.1) (q h.1.1) := fun f h => by
    rw [X.inner_one _ _ f.2.posT h.2.posT]
    refine Eq.trans ?_ (P.q_cov _ _ f.2.pos h.2.pos).symm
    have : ⇑(trefl f.1).1 = (halfE g).refl ⇑f.1.1 := funext fun y => AdsT.trefl_val f.1 y
    rw [this]; rfl
  obtain ⟨B, b1, b2⟩ := gram_map d gr
  refine ⟨fun f => B (k' f), fun f hf => b1 ⟨f, hf⟩, fun f h => ?_, dense_lc (P.q_dense.mono (Submodule.span_le.2 ?_))⟩
  · rw [b2, X.inner_one _ _ f.2 h.2]; rfl
  · rintro _ ⟨f, hf, rfl⟩
    let F : HTest := ⟨⟨⟨f, hf.1.1⟩, hf.1.2.1⟩, hf.1.2.2⟩
    have hF : Str F := hf.2
    exact Submodule.subset_span ⟨⟨F, hF.posT⟩, b1 ⟨F, hF⟩⟩

variable (KG : KleinGordon .adS W) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : K → H} {Γ : Matrix (Fin 5) (Fin 5) ℝ → H →L[ℂ] H} {Φ : TestFn → H →L[ℂ] H}
  (F : FreeTheory .adS (halfE g) w U q e Γ Φ)
include KG F

/-- **The theory in Poincaré time on the spaces of the free theory.** -/
theorem conc_time : ∃ (kk : HTest → K) (E₁ : ℂ → K →L[ℂ] K) (v : HTest → H) (E : ℂ → H →L[ℂ] H),
    AdsT.Theory (fun f h => covH g f.1 h.1) v E (fun a => Γ (para a)) kk E₁ (fun a => U (para a)) ∧ Coherent (fun f h => covH g f.1 h.1) v E kk E₁ e ∧
    (∀ f, Str f → kk f = q f.1) ∧ (∀ z : ℂ, 0 ≤ z.re → ∀ y ∈ quart, E₁ z (k (hp y)) = k (hpc y (y 0 + z))) ∧
    ∀ s : ℝ, E₁ (Complex.I * s) = U (para (tvec (-s))) ∧ E (Complex.I * s) = Γ (para (tvec (-s))) := by
  set C : HTest → HTest → ℝ := fun f h => covH g f.1 h.1 with hCd
  obtain ⟨kk, hk, Q⟩ := exists_kk P hC
  have Fk : DSTriviality.Mink.Fock e := ⟨F.e_inner, F.e_dense⟩
  let vv : PH → H := fun f => (Real.exp (-(C f.1 f.1) / 2) : ℂ) • e (Complex.I • kk f.1)
  have ipk : ∀ f h : PH, inner ℂ (kk f.1) (kk h.1) = (C (trefl f.1) h.1 : ℂ) := fun f h => Q.ip f h
  have R : Rep (KF C) H vv := by
    refine ⟨fun f h => ?_, dense_lc (F.rec_dense.mono (Submodule.span_le.2 ?_))⟩
    · simp only [vv]
      rw [inner_smul_left, inner_smul_right, F.e_inner, ip_I, ipk, Complex.conj_ofReal, AdsT.KF_eq, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    · rintro _ ⟨f, hf, rfl⟩
      let G : HTest := ⟨⟨⟨f, hf.1.1⟩, hf.1.2.1⟩, hf.1.2.2⟩
      have hG : Str G := hf.2
      refine Submodule.subset_span ⟨⟨G, hG.posT⟩, ?_⟩
      simp only [vv]
      rw [hk G hG]; rfl
  have X := AdsT.theory_rep hC R Q
  have kv : ∀ f, PosT f → ext0 (fun f : PH => kk f.1) f = kk f := fun f hf => AdsT.ext0_pos _ hf
  have D := X.dyn_one
  have hk' : ∀ f, Str f → ext0 (fun f : PH => kk f.1) f = q f.1 := fun f hf => (kv f hf.posT).trans (hk f hf)
  -- translations of space, one particle
  have W1 : ∀ a, a 0 = 0 → U (para a) = Wop (fun f : PH => kk f.1) a := fun a ha => by
    refine ContinuousLinearMap.ext fun x => ?_
    refine congrFun (Continuous.ext_on P.q_dense (U _).continuous (Wop _ a).continuous fun x hx => ?_) x
    induction hx using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | smul c a _ h => rw [map_smul, map_smul, h]
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      let G : HTest := ⟨⟨⟨f, hf.1.1⟩, hf.1.2.1⟩, hf.1.2.2⟩
      have hG : Str G := hf.2
      have := D.space a ha G hG.posT
      rw [hk' G hG, hk' _ (hG.slide ha.ge)] at this
      exact (U_space P hG ha).trans this.symm
  -- the exponential vectors
  obtain ⟨e', Co'⟩ := coherent_exists X hC
  have vec : ∀ f, PosT f → ext0 vv f = (Real.exp (-(C f f) / 2) : ℂ) • e (Complex.I • ext0 (fun f : PH => kk f.1) f) := fun f hf => by rw [AdsT.ext0_pos _ hf, AdsT.ext0_pos _ hf]
  have ee : ∀ φ, e' φ = e φ := by
    obtain ⟨B, b1, b2⟩ := gram_map (v := e') (v' := e) (dense_lc Co'.dense) fun φ ψ => by rw [Co'.ip, F.e_inner]
    have B1 : ∀ x, B x = x := fun x => by
      refine congrFun (Continuous.ext_on X.dyn.dense B.continuous continuous_id fun x hx => ?_) x
      induction hx using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb]; rfl
      | smul c a _ h => rw [map_smul, h]; rfl
      | mem x hx =>
        obtain ⟨f, hf, rfl⟩ := hx
        change B _ = ext0 vv f
        rw [Co'.vec f hf, map_smul, b1, ← vec f hf, Co'.vec f hf]
    exact fun φ => by rw [← b1, B1]
  have evo : ∀ z : ℂ, 0 ≤ z.re → ∀ φ, Eop vv z (e φ) = e (Eop (fun f : PH => kk f.1) z φ) := fun z hz φ => by
    have := Co'.evo z hz φ; rwa [ee, ee] at this
  have Co : Coherent C (ext0 vv) (Eop vv) (ext0 fun f : PH => kk f.1) (Eop fun f : PH => kk f.1) e := ⟨F.e_inner, F.e_dense, vec, evo⟩
  have ext : ∀ A B : H →L[ℂ] H, (∀ φ, A (e φ) = B (e φ)) → A = B := fun A B h => by
    refine ContinuousLinearMap.ext fun x => ?_
    refine congrFun (Continuous.ext_on F.e_dense A.continuous B.continuous fun x hx => ?_) x
    induction hx using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | smul c a _ h => rw [map_smul, map_smul, h]
    | mem x hx => obtain ⟨φ, rfl⟩ := hx; exact h φ
  have W2 : ∀ a, a 0 = 0 → Γ (para a) = Wop vv a := fun a ha => by
    refine ContinuousLinearMap.ext fun x => ?_
    refine congrFun (Continuous.ext_on X.dyn.dense (Γ _).continuous (Wop _ a).continuous fun x hx => ?_) x
    induction hx using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | smul c a _ h => rw [map_smul, map_smul, h]
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      have sl := AdsT.pos_slide (a := a) ha.ge hf
      rw [X.dyn.space a ha f hf, vec _ hf, vec _ sl, map_smul, F.Γ_e _ (para_isom a), map_smul, W1 a ha, D.space a ha f hf, hC.transl]
  refine ⟨ext0 (fun f : PH => kk f.1), Eop (fun f : PH => kk f.1), ext0 vv, Eop vv, ?_, Co, hk', fun z hz y hy => evo_k KG P D hk' hz hy, fun s => ?_⟩
  · exact { X with
      dyn := dyn_congr X.dyn W2
      dyn_one := dyn_congr X.dyn_one W1
      vac_space := fun a ha => by rw [W2 a ha]; exact X.vac_space a ha }
  · have u := evo_U KG P D hk' s
    exact ⟨u, ext _ _ fun φ => by rw [evo _ (by simp), u, F.Γ_e _ (para_isom _)]⟩

end part

end RealTime.Lat
