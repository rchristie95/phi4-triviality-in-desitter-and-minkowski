import RealTime.LatMom

/-!
# Reflection positivity for all local functions

`rp_state`: for a state `σ` and a reflection `θ` of the sites allowed by the couplings, the matrix `chr σ (g_b - θ g_a)` is positive semidefinite, for `g_a` supported on one side of the plane or on it.
-/

open Finset Filter Topology MeasureTheory Real
open scoped ENNReal NNReal ComplexOrder
open DSTriviality DSTriviality.Dom DSTriviality.Flat
open DSTriviality.Current (Z4)
open DSTriviality.Phi4 (Cfg ext ext_in ext_out)
open DSTriviality.Spin
open DSTriviality.PhiFour (pair nsq nsq_nonneg sq_le_nsq)

set_option linter.unusedSectionVars false

namespace RealTime.Lat

section fin
variable {A F : Type*} [Fintype A] [DecidableEq A] [Fintype F] [DecidableEq F] {ρ : Measure ℝ} {J : Matrix ((A ⊕ A) ⊕ F) ((A ⊕ A) ⊕ F) ℝ}

/-- **Reflection positivity** in a finite system. -/
theorem rp_fin (hρ : Law ρ) (R : RefJ J) (g : (A → ℝ) → (F → ℝ) → ℝ) (T1 : Tm nsq fun φ : (A ⊕ A) ⊕ F → ℝ => g (lf φ) (md φ)) (T2 : Tm nsq fun φ : (A ⊕ A) ⊕ F → ℝ => g (rt φ) (md φ)) :
    0 ≤ ev ρ J fun φ => g (lf φ) (md φ) * g (rt φ) (md φ) := by
  have := hρ.fin
  refine div_nonneg ?_ (Z_pos hρ J).le
  set k : A → ℝ := fun x => J (.inl (.inl x)) (.inl (.inr x)) with hk
  set t : ((A ⊕ A) ⊕ F → ℝ) → ℝ := fun φ => ∑ x, k x * lf φ x * rt φ x with ht
  set u : (A → ℝ) → (F → ℝ) → ℝ := fun a f => g a f * exp (hP J a f) with hu
  have N := nsq_nonneg (ι := (A ⊕ A) ⊕ F)
  have mt : Measurable t := by unfold t lf rt; fun_prop
  have bt : ∀ φ, |t φ| ≤ (∑ x, |k x|) * nsq φ := fun φ => by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [mul_assoc, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 := sq_le_nsq φ (.inl (.inl x))
    have h2 := sq_le_nsq φ (.inl (.inr x))
    change |φ (.inl (.inl x)) * φ (.inl (.inr x))| ≤ _
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (φ (.inl (.inl x)) + φ (.inl (.inr x))), sq_nonneg (φ (.inl (.inl x)) - φ (.inl (.inr x)))]
  have K0 : 0 ≤ ∑ x, |k x| := sum_nonneg fun _ _ => abs_nonneg _
  have uu : ∀ φ, u (lf φ) (md φ) * u (rt φ) (md φ) = g (lf φ) (md φ) * g (rt φ) (md φ) * (exp (pair J φ) * exp (-t φ)) := fun φ => by
    rw [← exp_add, pair_half R φ, show ∀ a b c : ℝ, a + b + c + -c = a + b from fun a b c => by ring, exp_add]; simp only [hu]; ring
  have Tu : Tm nsq fun φ : (A ⊕ A) ⊕ F → ℝ => u (lf φ) (md φ) * u (rt φ) (md φ) := by
    simp only [uu]
    exact (T1.mul T2).mul ((tm_exp J).mul (Tm.exp mt.neg K0 fun φ => (neg_le_abs _).trans (bt φ)))
  -- one term of the exponential series
  have term : ∀ n : ℕ, 0 ≤ ∫ φ, u (lf φ) (md φ) * u (rt φ) (md φ) * (t φ ^ n / n.factorial) ∂free _ ρ := fun n => by
    have e : ∀ φ, u (lf φ) (md φ) * u (rt φ) (md φ) * (t φ ^ n / n.factorial)
        = ∑ p : Fin n → A, ((∏ i, k (p i)) / n.factorial) * ((u (lf φ) (md φ) * ∏ i, lf φ (p i)) * (u (rt φ) (md φ) * ∏ i, rt φ (p i))) := fun φ => by
      have : t φ ^ n = ∑ p : Fin n → A, ∏ i, (k (p i) * lf φ (p i) * rt φ (p i)) := by
        rw [ht, Fintype.sum_pow]
      rw [this, sum_div, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [prod_mul_distrib, prod_mul_distrib]; ring
    simp only [e]
    have Ti : ∀ p : Fin n → A, Tm nsq fun φ : (A ⊕ A) ⊕ F → ℝ => ((∏ i, k (p i)) / n.factorial) * ((u (lf φ) (md φ) * ∏ i, lf φ (p i)) * (u (rt φ) (md φ) * ∏ i, rt φ (p i))) := fun p => by
      have := (Tm.const (N := nsq) ((∏ i, k (p i)) / n.factorial)).mul (Tu.mul ((Tm.prod univ fun i => tm_coord (.inl (.inl (p i)))).mul (Tm.prod univ fun i => tm_coord (.inl (.inr (p i))))))
      refine (congrArg (Tm nsq) (funext fun φ => ?_)).mp this
      change _ * (_ * ((∏ i, lf φ (p i)) * ∏ i, rt φ (p i))) = _
      ring
    rw [integral_finsetSum _ fun p _ => Tm.int (nsq_int hρ) (Ti p)]
    refine sum_nonneg fun p _ => ?_
    rw [integral_const_mul]
    exact mul_nonneg (div_nonneg (prod_nonneg fun i _ => R.pos _) (Nat.cast_nonneg _)) (fub fun a f => u a f * ∏ i, a (p i))
  have Ta : Tm nsq fun φ : (A ⊕ A) ⊕ F → ℝ => |u (lf φ) (md φ) * u (rt φ) (md φ)| * exp |t φ| := (Tu.abs).mul (Tm.exp mt.norm K0 bt)
  have L : Tendsto (fun M : ℕ => ∫ φ, u (lf φ) (md φ) * u (rt φ) (md φ) * ∑ n ∈ range M, t φ ^ n / n.factorial ∂free _ ρ) atTop
      (𝓝 (∫ φ, u (lf φ) (md φ) * u (rt φ) (md φ) * exp (t φ) ∂free _ ρ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun M => ?_) (Tm.int (nsq_int hρ) Ta) (fun M => ae_of_all _ fun φ => ?_) (ae_of_all _ fun φ => ?_)
    · exact (Tu.1.mul (measurable_fun_sum _ fun n _ => (mt.pow_const n).div_const _)).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      simp only [abs_div, abs_pow, Nat.abs_cast]
      exact sum_le_exp_of_nonneg (abs_nonneg _) M
    · refine Tendsto.const_mul _ ?_
      have := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (t φ)).tendsto_sum_nat
      rwa [← Real.exp_eq_exp_ℝ] at this
  have pos := ge_of_tendsto' L fun M => by
    simp only [mul_sum]
    rw [integral_finsetSum _ fun n _ => Tm.int (nsq_int hρ) (Tu.mul (?_ : Tm nsq fun φ => t φ ^ n / n.factorial))]
    · exact sum_nonneg fun n _ => term n
    · have Tt : Tm nsq t := Tm.sum N _ fun x => ((Tm.const _).mul (tm_coord _)).mul (tm_coord _)
      simpa only [div_eq_mul_inv] using (Tt.pow n).mul (Tm.const _)
  refine pos.trans_eq (integral_congr_ae (ae_of_all _ fun φ => ?_))
  dsimp only
  rw [uu, mul_assoc, mul_assoc (exp _), ← exp_add, neg_add_cancel, exp_zero, mul_one]

end fin

section vol
variable {ρ : Measure ℝ} {K : Z4 → Z4 → ℝ} {θ : Z4 → Z4} {N : Z4 → Prop}

/-- `G` depends only on the spins on one side of the plane and on it. -/
def Side (θ : Z4 → Z4) (N : Z4 → Prop) (G : Cfg → ℝ) : Prop := ∀ φ ψ : Cfg, (∀ x, N x ∨ θ x = x → φ x = ψ x) → G φ = G ψ

theorem rp_set (hρ : Law ρ) (M : Mirror K θ N) {V : Finset Z4} (hV : ∀ x ∈ V, θ x ∈ V) {G : Cfg → ℝ} (Gs : Side θ N G) (Gc : Continuous G) {B : ℝ} (GB : ∀ φ, |G φ| ≤ B) :
    0 ≤ ev ρ (fun a b : V => K a b) fun φ => G (ext V φ) * G fun x => ext V φ (θ x) := by
  classical
  let A := {v : V // N v}
  let F := {v : V // ¬ N v ∧ θ v = v}
  let f : (A ⊕ A) ⊕ F → V := Sum.elim (Sum.elim (fun a => a.1) fun a => ⟨θ a.1, hV _ a.1.2⟩) fun a => a.1
  have inj : Function.Injective f := by
    rintro ((a | a) | a) ((b | b) | b) h <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at h
    · rw [Subtype.ext h]
    · have h' : (a.1 : Z4) = θ b.1 := congrArg Subtype.val h
      exact absurd a.2 (h' ▸ M.dis _ b.2)
    · exact absurd a.2 (h ▸ b.2.1)
    · have h' : θ a.1 = (b.1 : Z4) := congrArg Subtype.val h
      exact absurd b.2 (h' ▸ M.dis _ a.2)
    · have h' : θ a.1 = θ b.1 := congrArg Subtype.val h
      have : (a.1 : Z4) = b.1 := by rw [← M.inv a.1, h', M.inv]
      rw [Subtype.ext (Subtype.ext this)]
    · have h' : θ a.1 = (b.1 : Z4) := congrArg Subtype.val h
      have : (a.1 : Z4) = b.1 := by rw [← M.inv a.1, h', b.2.2]
      exact absurd a.2 (this ▸ b.2.1)
    · exact absurd b.2 (h ▸ a.2.1)
    · have h' : (a.1 : Z4) = θ b.1 := congrArg Subtype.val h
      have : (b.1 : Z4) = a.1 := by rw [← M.inv b.1, ← h', a.2.2]
      exact absurd b.2 (this ▸ a.2.1)
    · rw [Subtype.ext h]
  have sur : Function.Surjective f := fun v => by
    by_cases h : N v
    · exact ⟨.inl (.inl ⟨v, h⟩), rfl⟩
    · by_cases k : N (θ v)
      · exact ⟨.inl (.inr ⟨⟨θ v, hV _ v.2⟩, k⟩), Subtype.ext (M.inv v)⟩
      · exact ⟨.inr ⟨v, h, M.fix _ h k⟩, rfl⟩
  let e : (A ⊕ A) ⊕ F ≃ V := Equiv.ofBijective f ⟨inj, sur⟩
  have R : RefJ (fun p q => K (e p) (e q)) := by
    refine ⟨fun p q => M.symm _ _, fun a b => M.Ki _ _, fun a b => ?_, fun a b h => ?_, fun a => M.nonneg _ _⟩
    · change K (θ a.1) b.1 = K a.1 b.1
      conv_lhs => rw [← b.2.2]
      exact M.Ki _ _
    · exact M.cross _ _ a.2 b.2 fun k => h (Subtype.ext (Subtype.ext k))
  let co : (A → ℝ) → (F → ℝ) → Cfg := fun a f x => if h : x ∈ V then (if h1 : N x then a ⟨⟨x, h⟩, h1⟩ else if h2 : ¬ N x ∧ θ x = x then f ⟨⟨x, h⟩, h2⟩ else 0) else 0
  have coc : Continuous fun p : (A → ℝ) × (F → ℝ) => co p.1 p.2 := by
    refine continuous_pi fun x => ?_
    simp only [co]
    split_ifs <;> fun_prop
  let g : (A → ℝ) → (F → ℝ) → ℝ := fun a f => G (co a f)
  have e1 : ∀ φ : V → ℝ, g (lf fun p => φ (e p)) (md fun p => φ (e p)) = G (ext V φ) := fun φ => by
    refine Gs _ _ fun x hx => ?_
    simp only [co]
    by_cases h : x ∈ V
    · rw [dite_eq_left h, ext_in φ ⟨x, h⟩]
      by_cases h1 : N x
      · rw [dite_eq_left h1]; rfl
      · rw [dite_eq_right h1, dite_eq_left ⟨h1, hx.resolve_left h1⟩]; rfl
    · rw [dite_eq_right h, ext_out φ h]
  have e2 : ∀ φ : V → ℝ, g (rt fun p => φ (e p)) (md fun p => φ (e p)) = G fun x => ext V φ (θ x) := fun φ => by
    refine Gs _ _ fun x hx => ?_
    simp only [co]
    by_cases h : x ∈ V
    · rw [dite_eq_left h, ext_in φ ⟨θ x, hV x h⟩]
      by_cases h1 : N x
      · rw [dite_eq_left h1]; rfl
      · have q := hx.resolve_left h1
        have : (⟨θ x, hV x h⟩ : V) = ⟨x, h⟩ := Subtype.ext q
        rw [dite_eq_right h1, dite_eq_left ⟨h1, q⟩, this]; rfl
    · have h' : θ x ∉ V := fun k => h (by have := hV _ k; rwa [M.inv] at this)
      rw [dite_eq_right h, ext_out φ h']
  have T : ∀ {u : ((A ⊕ A) ⊕ F → ℝ) → ℝ}, Measurable u → (∀ φ, |u φ| ≤ B) → Tm nsq u := fun {u} m b =>
    ⟨m, B, 0, (abs_nonneg _).trans (GB 0), le_rfl, fun φ => by rw [zero_mul, exp_zero, mul_one]; exact b φ⟩
  have m1 : Measurable fun φ : (A ⊕ A) ⊕ F → ℝ => (lf φ, md φ) := by unfold lf md; fun_prop
  have m2 : Measurable fun φ : (A ⊕ A) ⊕ F → ℝ => (rt φ, md φ) := by unfold rt md; fun_prop
  have key := rp_fin hρ R g (T (Gc.measurable.comp (coc.measurable.comp m1)) fun _ => GB _) (T (Gc.measurable.comp (coc.measurable.comp m2)) fun _ => GB _)
  have eq := ev_equiv hρ e (fun a b : V => K a b) fun φ => g (lf φ) (md φ) * g (rt φ) (md φ)
  rw [← eq] at key
  simpa only [e1, e2] using key

end vol

section state
variable {ρ : Measure ℝ} {J : ℝ≥0} {k : Z4 → Z4 → ℝ} {D : Z4 → Prop}

/-- A reflection of the set `D` of sites that is allowed by the couplings `k`. -/
structure Mir (D : Z4 → Prop) (k : Z4 → Z4 → ℝ) (θ : Z4 ≃ Z4) (N : Z4 → Prop) : Prop where
  inv : ∀ x, θ (θ x) = x
  dom : ∀ x, D (θ x) ↔ D x
  cpl : ∀ x y, k (θ x) (θ y) = k x y
  dis : ∀ x, N x → ¬ N (θ x)
  fix : ∀ x, ¬ N x → ¬ N (θ x) → θ x = x
  cross : ∀ x y, N x → N y → x ≠ y → k x (θ y) = 0

lemma chr_bdd (f : Z4 →₀ ℝ) (φ : Cfg) : ‖Complex.exp ((pr f φ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma cexp_cont (f : Z4 →₀ ℝ) : Continuous fun φ : Cfg => Complex.exp ((pr f φ : ℂ) * Complex.I) := ((Complex.continuous_ofReal.comp (pr_cont f)).mul continuous_const).cexp

lemma cexp_int (μ : ProbabilityMeasure Cfg) (f : Z4 →₀ ℝ) : Integrable (fun φ : Cfg => Complex.exp ((pr f φ : ℂ) * Complex.I)) (μ : Measure Cfg) :=
  Integrable.of_bound (cexp_cont f).aestronglyMeasurable 1 (ae_of_all _ fun φ => (chr_bdd f φ).le)

lemma chr_neg (μ : ProbabilityMeasure Cfg) (f : Z4 →₀ ℝ) : chr μ (-f) = star (chr μ f) := by
  unfold chr
  rw [RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, pr_neg]; push_cast; ring_nf

lemma chr_zero (μ : ProbabilityMeasure Cfg) : chr μ 0 = 1 := by simp [chr, pr_zero]

lemma chr_norm (μ : ProbabilityMeasure Cfg) (f : Z4 →₀ ℝ) : ‖chr μ f‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp

variable (N : Nice ρ) (H : Below J k D) {M : ℝ} (hM : Bdd ρ J M) {U : ℝ} (U0 : 0 ≤ U) (hU : ∀ x, D x → -U ≤ k x x)
include H hM U0 hU

/-- Real functions. -/
lemma rp_real {θ : Z4 ≃ Z4} {N' : Z4 → Prop} (Mi : Mir D k θ N') {σ : ProbabilityMeasure Cfg} (h : IsLim N.law k D σ) :
    ∃ σ' : ProbabilityMeasure Cfg, chr σ' = chr σ ∧ ∀ G : Cfg → ℝ, Side θ N' G → Continuous G → (∃ B : ℝ, ∀ φ, |G φ| ≤ B) → 0 ≤ ∫ φ, G φ * G (fun x => φ (θ x)) ∂(σ' : Measure Cfg) := by
  classical
  obtain ⟨V, hV, l⟩ := id h
  let W : ℕ → Finset Z4 := fun i => V i ∪ (V i).image θ
  have WD : ∀ i, ∀ x ∈ W i, D x := fun i x hx => by
    rcases mem_union.1 hx with h | h
    · exact hV.1 i x h
    · obtain ⟨z, hz, rfl⟩ := mem_image.1 h; exact (Mi.dom _).2 (hV.1 i z hz)
  obtain ⟨σ', n, hn, t⟩ := exists_lim N H hM WD
  have E : Exh D fun i => W (n i) := ⟨fun i => WD _, fun x hx => (hn.tendsto_atTop.eventually (hV.2 x hx)).mono fun i hi => mem_union_left _ hi⟩
  refine ⟨σ', funext fun f => ?_, fun G Gs Gc ⟨B, GB⟩ => ?_⟩
  · have := chr_equiv N H hM U0 hU (σ := σ') (σ' := σ) ⟨_, E, t⟩ h (Equiv.refl _) (fun _ => Iff.rfl) (fun _ _ => rfl) f
    rwa [mv, Finsupp.equivMapDomain_refl] at this
  · obtain ⟨ρ', hρ, sh⟩ := shift_law N (D := D) (k := k) U0
    have K0 := pad_nonneg (U := U) H hU
    have tc : Continuous fun φ : Cfg => G fun x => φ (θ x) := Gc.comp (by fun_prop)
    let F : BoundedContinuousFunction Cfg ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun φ => G φ * G fun x => φ (θ x)) (Gc.mul tc) (B * B) fun φ => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (GB _) (GB _) (abs_nonneg _) ((abs_nonneg _).trans (GB φ))
    refine ge_of_tendsto' ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 t) F) fun i => ?_
    change 0 ≤ ∫ φ, G φ * G (fun x => φ (θ x)) ∂_
    rw [sh _ (WD _) (fun φ => G φ * G fun x => φ (θ x)) (Gc.mul tc).measurable]
    refine rp_set hρ (θ := θ) (N := N') ⟨Mi.inv, Mi.dis, Mi.fix, K0, fun x y => ?_, fun x y => ?_, fun x y a b ne => ?_⟩ (fun y hy => ?_) Gs Gc GB
    · unfold AdsT.pad
      by_cases h : D x ∧ D y
      · rw [ite_eq_left h, ite_eq_left h.symm, H.symm x y h.1 h.2]; simp only [eq_comm]
      · rw [ite_eq_right h, ite_eq_right fun q => h q.symm]
    · unfold AdsT.pad
      by_cases h : D x ∧ D y
      · rw [ite_eq_left h, ite_eq_left ⟨(Mi.dom x).2 h.1, (Mi.dom y).2 h.2⟩, Mi.cpl]; congr 1; exact if_congr θ.injective.eq_iff rfl rfl
      · rw [ite_eq_right h, ite_eq_right fun q => h ⟨(Mi.dom x).1 q.1, (Mi.dom y).1 q.2⟩]
    · unfold AdsT.pad
      have : x ≠ θ y := fun h => Mi.dis y b (h ▸ a)
      rw [Mi.cross x y a b ne, ite_eq_right this, add_zero, ite_self]
    · rcases mem_union.1 hy with h | h
      · exact mem_union_right _ (mem_image_of_mem _ h)
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 h
        rw [Mi.inv]; exact mem_union_left _ hz

/-- **Reflection positivity of a state.** -/
theorem rp_state {θ : Z4 ≃ Z4} {N' : Z4 → Prop} (Mi : Mir D k θ N') {σ : ProbabilityMeasure Cfg} (h : IsLim N.law k D σ) {X : Type*} (g : X → Z4 →₀ ℝ) (hg : ∀ a x, g a x ≠ 0 → N' x ∨ θ x = x) :
    (Matrix.of fun a b => chr σ (g b - mv θ (g a))).PosSemidef := by
  have mm : ∀ f : Z4 →₀ ℝ, mv θ (mv θ f) = f := fun f => by ext x; simp only [Finsupp.equivMapDomain_apply]; congr 1; exact (congrArg θ.symm (θ.symm_apply_eq.2 (Mi.inv x).symm)).trans (θ.symm_apply_apply x)
  have ms : ∀ f g : Z4 →₀ ℝ, mv θ (f - g) = mv θ f - mv θ g := fun f g => by ext x; simp [Finsupp.equivMapDomain_apply]
  have sy : ∀ f, chr σ (mv θ f) = chr σ f := chr_equiv N H hM U0 hU h h θ Mi.dom Mi.cpl
  refine ⟨?_, fun c => ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [← chr_neg, neg_sub, ← sy, ms, mm]
  · obtain ⟨σ', e, P⟩ := rp_real N H hM U0 hU Mi h
    rw [← e]
    let q : Cfg → ℂ := fun φ => ∑ b ∈ c.support, c b * Complex.exp ((pr (g b) φ : ℂ) * Complex.I)
    have qc : Continuous q := continuous_finsetSum _ fun b _ => continuous_const.mul (cexp_cont _)
    have qb : ∀ φ, ‖q φ‖ ≤ ∑ b ∈ c.support, ‖c b‖ := fun φ => (norm_sum_le _ _).trans_eq (sum_congr rfl fun b _ => by rw [norm_mul, chr_bdd, mul_one])
    have qs : ∀ φ ψ : Cfg, (∀ x, N' x ∨ θ x = x → φ x = ψ x) → q φ = q ψ := fun φ ψ h => by
      refine sum_congr rfl fun b _ => ?_
      congr 4
      exact Finsupp.sum_congr fun x hx => by rw [h x (hg b x (Finsupp.mem_support_iff.1 hx))]
    have tc : Continuous fun φ : Cfg => fun x => φ (θ x) := by fun_prop
    have P1 := P (fun φ => (q φ).re) (fun φ ψ h => congrArg Complex.re (qs φ ψ h)) (Complex.continuous_re.comp qc) ⟨_, fun φ => (Complex.abs_re_le_norm _).trans (qb φ)⟩
    have P2 := P (fun φ => (q φ).im) (fun φ ψ h => congrArg Complex.im (qs φ ψ h)) (Complex.continuous_im.comp qc) ⟨_, fun φ => (Complex.abs_im_le_norm _).trans (qb φ)⟩
    have I : Integrable (fun φ : Cfg => star (q fun x => φ (θ x)) * q φ) (σ' : Measure Cfg) :=
      Integrable.of_bound ((qc.comp tc).star.mul qc).aestronglyMeasurable ((∑ b ∈ c.support, ‖c b‖) * ∑ b ∈ c.support, ‖c b‖) (ae_of_all _ fun φ => by
        rw [norm_mul, norm_star]; exact mul_le_mul (qb _) (qb _) (norm_nonneg _) ((norm_nonneg _).trans (qb φ)))
    have v : (c.sum fun a x => c.sum fun b y => star x * (Matrix.of fun a b => chr σ' (g b - mv θ (g a))) a b * y) = ∫ φ, star (q fun x => φ (θ x)) * q φ ∂(σ' : Measure Cfg) := by
      have ex : ∀ φ : Cfg, star (q fun x => φ (θ x)) * q φ = ∑ a ∈ c.support, ∑ b ∈ c.support, star (c a) * c b * Complex.exp ((pr (g b - mv θ (g a)) φ : ℂ) * Complex.I) := fun φ => by
        simp only [q, star_sum, sum_mul_sum, star_mul']
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        have : star (Complex.exp ((pr (g a) (fun x => φ (θ x)) : ℂ) * Complex.I)) = Complex.exp (-((pr (g a) (fun x => φ (θ x)) : ℂ) * Complex.I)) := by
          rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg]
        rw [this, pr_sub, pr_mv, show ∀ x y z w : ℂ, x * y * (z * w) = x * z * (y * w) from fun _ _ _ _ => by ring, ← Complex.exp_add]
        congr 2; push_cast; ring
      simp only [ex]
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (cexp_int σ' _).const_mul _]
      refine sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => (cexp_int σ' _).const_mul _]
      refine sum_congr rfl fun b _ => ?_
      rw [integral_const_mul]; simp only [Matrix.of_apply]; unfold chr; ring
    -- the value is real
    have re : 0 ≤ (∫ φ, star (q fun x => φ (θ x)) * q φ ∂(σ' : Measure Cfg)).re := by
      have a := (Complex.reCLM.integral_comp_comm I).symm
      change (∫ φ, star (q fun x => φ (θ x)) * q φ ∂(σ' : Measure Cfg)).re = ∫ φ, (star (q fun x => φ (θ x)) * q φ).re ∂(σ' : Measure Cfg) at a
      rw [a]
      have i1 : ∀ {u : ℂ → ℝ}, Continuous u → (∀ z, |u z| ≤ ‖z‖) → Integrable (fun φ : Cfg => u (q φ) * u (q fun x => φ (θ x))) (σ' : Measure Cfg) := fun {u} uc ub =>
        Integrable.of_bound ((uc.comp qc).mul (uc.comp (qc.comp tc))).aestronglyMeasurable ((∑ b ∈ c.support, ‖c b‖) * ∑ b ∈ c.support, ‖c b‖) (ae_of_all _ fun φ => by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul ((ub _).trans (qb _)) ((ub _).trans (qb _)) (abs_nonneg _) ((norm_nonneg _).trans (qb φ)))
      have s := add_nonneg P1 P2
      rw [← integral_add (i1 Complex.continuous_re Complex.abs_re_le_norm) (i1 Complex.continuous_im Complex.abs_im_le_norm)] at s
      refine s.trans_eq (integral_congr_ae (ae_of_all _ fun φ => ?_))
      simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [v, Complex.nonneg_iff]
    refine ⟨re, ?_⟩
    rw [← v]
    -- by symmetry
    have sy' : ∀ f, chr σ' (mv θ f) = chr σ' f := by rw [e]; exact sy
    have h : star (c.sum fun a x => c.sum fun b y => star x * (Matrix.of fun a b => chr σ' (g b - mv θ (g a))) a b * y) = c.sum fun a x => c.sum fun b y => star x * (Matrix.of fun a b => chr σ' (g b - mv θ (g a))) a b * y := by
      simp only [Finsupp.sum, star_sum, star_mul', star_star, Matrix.of_apply]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [← chr_neg, neg_sub, ← sy' (mv θ (g b) - g a), ms, mm]; ring
    exact (Complex.conj_eq_iff_im.1 h).symm

end state

end RealTime.Lat
