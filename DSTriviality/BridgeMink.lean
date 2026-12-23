module

public import DSTriviality.Bridge
public import DSTriviality.FlatLim

/-!
# Scaling limits in real time

`real_time_ising`, `real_time_phi`: the statement `RealTimeLimits` of `StatementMink.lean` holds for the Ising model and for all `φ⁴` models with `l > 0`.
Three parts are combined: the characteristic functions of the smeared fields are Gaussian up to an error that tends to zero (`ising_char`, `phi_char`), their
covariances converge along a subsequence to a covariance with `EuclidCov` (`cov_lim`), and such a covariance has a theory in real time (`real_time`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ENNReal CompactlySupported

namespace DSTriviality.Flat

open Current FlatTriviality OS Spin GS

section law
variable {ρ : Measure ℝ} {J : ℝ≥0}

lemma GJ_two (hρ : Law ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (x y : Z4) : (gInf ρ (fl J) x y).toReal = GJ ρ J (x - y) := by rw [gInf_trans hρ]; rfl

/-- The signs. -/
lemma SS_sign (hρ : Law ρ) (s : Fin 4 → ℤˣ) (x : Z4) : SS ρ J (fun i => (s i : ℤ) * x i) = SS ρ J x := by
  let e : Z4 ≃ Z4 := ⟨fun x i => (s i : ℤ) * x i, fun x i => (s i : ℤ) * x i, fun x => by ext i; rcases Int.units_eq_one_or (s i) with h | h <;> simp [h],
    fun x => by ext i; rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]⟩
  have := gInf_sym (J := J) hρ e (fun x y => ?_) x 0
  · have z : e 0 = 0 := by ext i; change (s i : ℤ) * 0 = 0; simp
    rwa [z] at this
  · rw [← nbr_iff, ← nbr_iff]
    unfold nbr
    refine Eq.congr (sum_congr rfl fun i _ => ?_) rfl
    change ((s i : ℤ) * x i - (s i : ℤ) * y i).natAbs = _
    rw [← mul_sub, Int.natAbs_mul, Int.units_natAbs, one_mul]

/-- The two-point functions of the lattice models have the properties `Two`. -/
theorem two_of (hρ : Law ρ) (hL : LiebLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) (gp : ∀ x, 0 < SS ρ J x) (hJ : J ≤ Jc ρ)
    (psd : ∀ (V : Finset Z4) (c : Z4 → ℝ), 0 ≤ ∑ x ∈ V, ∑ y ∈ V, c x * c y * (gInf ρ (fl J) x y).toReal) : Two (GJ ρ J) where
  pos v := ENNReal.toReal_pos (gp v).ne' (fin J v)
  slide := slide_le hρ hL fin bd hJ
  cube σ s x := by
    unfold GJ
    rw [SS_sign hρ s fun i => x (σ i), SS_perm hρ]
  psd V c := by simpa only [GJ_two hρ fin] using psd V c
  rp V c hV := by
    have k := Spin.rp_inf hρ (mir_ax (J := J) 0) (fun x y => by rw [gInf_trans hρ]; exact fin _ _) (fun a : V => (a : Z4)) (fun a => Or.inl (by have := hV a a.2; push_cast; omega)) fun a => c a
    refine k.trans_eq ?_
    rw [← sum_coe_sort V]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_coe_sort V]
    refine sum_congr rfl fun y _ => ?_
    rw [GJ_two hρ fin]
    congr 3
    unfold th Spin.refl
    simp

end law

/-- The variance of a smeared field, computed from the second moments. -/
lemma var_cov {S : Z4 → ℝ} {L : ℕ} (hL : 1 ≤ L) (s0 : 0 < sg S L) (f : Test) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Z4 → ℝ}
    (two : ∀ (V : Finset Z4) (w : Z4 → ℝ), ∫ σ, (∑ x ∈ V, w x * X σ x) ^ 2 ∂P = ∑ x ∈ V, ∑ y ∈ V, w x * w y * S (x - y)) :
    ∫ σ, (∑ x ∈ zb L, X σ x) ^ 2 ∂P = sg S L ∧ ∫ σ, (1 / √(sg S L) * ∑' x : Z4, f (Flat.pt L x) * X σ x) ^ 2 ∂P = cov S L f f := by
  constructor
  · simpa only [one_mul, sg] using two (zb L) fun _ => 1
  · obtain ⟨V, hV⟩ := supp hL f
    have e : ∀ σ, ∑' x : Z4, f (Flat.pt L x) * X σ x = ∑ x ∈ V, f (Flat.pt L x) * X σ x := fun σ => tsum_eq_sum fun x hx => by rw [hV x hx, zero_mul]
    simp only [e, mul_pow]
    rw [integral_const_mul, two, cov_sum hV hV, div_pow, one_pow, Real.sq_sqrt s0.le, one_div, inv_mul_eq_div]

/-! ### Ising -/

section ising
variable {L : ℕ → ℕ} {J : ℕ → ℝ≥0}

lemma isG_toReal (J : ℝ≥0) (x y : Z4) : (isG J 0 1 x y).toReal = GJ (ising 1) J (x - y) := by
  rw [← flat_ising J 1]; exact ENNReal.toReal_ofReal ENNReal.toReal_nonneg

lemma ising_sq {J : ℝ≥0} {μ : ProbabilityMeasure Conf} (h : IsState J 0 1 μ) (V : Finset Z4) (w : Z4 → ℝ) :
    ∫ σ, (∑ x ∈ V, w x * (σ x : ℝ)) ^ 2 ∂(μ : Measure Conf) = ∑ x ∈ V, ∑ y ∈ V, w x * w y * GJ (ising 1) J (x - y) := by
  have := two_fin le_rfl h V w w
  simpa only [← sq, isG_toReal] using this

lemma ising_two {J : ℝ≥0} (J0 : 0 < J) (hJ : J ≤ Jc (ising 1)) {μ : ProbabilityMeasure Conf} (h : IsState J 0 1 μ) : Two (GJ (ising 1) J) := by
  refine two_of (ising_law 1) lieb_ising fin_ising bdd_ising (ising_pos J0) hJ fun V c => ?_
  simp only [GJ_two (ising_law 1) fin_ising, ← ising_sq h]
  exact integral_nonneg fun _ => sq_nonneg _

/-- The characteristic function of a smeared field, up to an error that tends to zero. -/
theorem ising_char (hL : Tendsto L atTop atTop) (J0 : ∀ n, 0 < J n) (hJ : ∀ n, J n ≤ Jc (ising 1)) {μ : ℕ → ProbabilityMeasure Conf}
    (hμ : ∀ n, IsState (J n) 0 1 (μ n)) (f : Test) :
    Tendsto (fun n => ∫ σ, Complex.exp (Complex.I * isT (μ n) (L n) f σ) ∂(μ n : Measure Conf) - (Real.exp (-(cov (GJ (ising 1) (J n)) (L n) f f) / 2) : ℂ)) atTop (𝓝 0) := by
  have cp := cSl_pos
  obtain ⟨H, g, hg, ev⟩ := to_vec (k := 1) (μ := μ) hL J0 (by positivity) (fun n hn => ising_low (J0 n) (hJ n) (hμ n) hn) (f := fun _ => f) (fun _ => f.continuous) fun _ => f.hasCompactSupport
  have G := ising_gauss (ising_near_triv hL J0 hJ) (Eventually.of_forall fun n => is_state (1 / (L n : ℝ)) (hμ n)) (hg 0) 1
  refine G.congr' ?_
  filter_upwards [ev, hL.eventually_ge_atTop 1] with n hn l1
  have e : ∀ σ, Phi (J n) (1 / (L n : ℝ)) (g 0 n) σ / √(Sr (J n) 0 (1 / (L n : ℝ))) = isT (μ n) (L n) f σ := fun σ => (congrFun (hn σ) 0).symm
  have T := ising_two (J0 n) (hJ n) (hμ n)
  have v := var_cov (P := (μ n : Measure Conf)) (X := fun σ x => (σ x : ℝ)) l1 (sg_pos T) f (ising_sq (hμ n))
  have v2 : ∫ σ, isT (μ n) (L n) f σ ^ 2 ∂(μ n : Measure Conf) = cov (GJ (ising 1) (J n)) (L n) f f := by
    rw [← v.2]; unfold isT isSig; rw [v.1]
  have w : (∫ σ, Phi (J n) (1 / (L n : ℝ)) (g 0 n) σ ^ 2 ∂(μ n : Measure Conf)) / Sr (J n) 0 (1 / (L n : ℝ)) = cov (GJ (ising 1) (J n)) (L n) f f := by
    rw [← v2, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change _ / _ = isT (μ n) (L n) f σ ^ 2
    rw [← e σ, div_pow, Real.sq_sqrt (show 0 ≤ Sr (J n) 0 (1 / (L n : ℝ)) from ENNReal.toReal_nonneg)]
  rw [w]
  simp only [e, one_mul, one_pow, mul_one, mul_comm Complex.I]

end ising

/-! ### `φ⁴` -/

section phi
variable {L : ℕ → ℕ} {J : ℕ → ℝ≥0} {l mu : ℝ}

lemma phG_toReal (hl : 0 < l) (J : ℝ≥0) (x y : Z4) : (Phi4.phG l mu J 0 1 x y).toReal = GJ (nphi l mu) J (x - y) := by
  rw [← flat_phi hl J 1]; exact ENNReal.toReal_ofReal ENNReal.toReal_nonneg

lemma phi_sq {J : ℝ≥0} (hl : 0 < l) {μ : ProbabilityMeasure Phi4.Cfg} (h : Phi4.IsState l mu J 0 1 μ) (V : Finset Z4) (w : Z4 → ℝ) :
    ∫ σ, (∑ x ∈ V, w x * σ x) ^ 2 ∂(μ : Measure Phi4.Cfg) = ∑ x ∈ V, ∑ y ∈ V, w x * w y * GJ (nphi l mu) J (x - y) := by
  have := Phi4.two_fin le_rfl h V w w
  simpa only [← sq, phG_toReal hl] using this

lemma phi_two (hl : 0 < l) {J : ℝ≥0} (J0 : 0 < J) (hJ : J ≤ Jc (nphi l mu)) {μ : ProbabilityMeasure Phi4.Cfg} (h : Phi4.IsState l mu J 0 1 μ) : Two (GJ (nphi l mu) J) := by
  refine two_of (nphi_law hl) (lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu) (phi_pos hl mu J0) hJ fun V c => ?_
  simp only [GJ_two (nphi_law hl) (fin_phi hl mu), ← phi_sq hl h]
  exact integral_nonneg fun _ => sq_nonneg _

set_option maxHeartbeats 1000000 in
/-- The characteristic function of a smeared field, up to an error that tends to zero. -/
theorem phi_char (hl : 0 < l) (mu : ℝ) (hL : Tendsto L atTop atTop) (J0 : ∀ n, 0 < J n) (hJ : ∀ n, J n ≤ Jc (nphi l mu)) {μ : ℕ → ProbabilityMeasure Phi4.Cfg}
    (hμ : ∀ n, Phi4.IsState l mu (J n) 0 1 (μ n)) (f : Test) :
    Tendsto (fun n => ∫ σ, Complex.exp (Complex.I * phT (μ n) (L n) f σ) ∂(μ n : Measure Phi4.Cfg) - (Real.exp (-(cov (GJ (nphi l mu) (J n)) (L n) f f) / 2) : ℂ)) atTop (𝓝 0) := by
  have cp := cSl_pos
  obtain ⟨H, g, hg, ev⟩ := phi_to_vec (k := 1) (l := fun _ => l) (mu := fun _ => mu) (μ := μ) hL (fun _ => hl) J0 (by positivity) (fun n hn => phi_low hl (J0 n) (hJ n) (hμ n) hn) hμ
    (f := fun _ => f) (fun _ => f.continuous) fun _ => f.hasCompactSupport
  have G := Phi4.phi_gauss (phi_near_triv hl hL J0 hJ) (Eventually.of_forall fun n => ph_state (1 / (L n : ℝ)) (hμ n)) (hg 0) 1
  refine G.congr' ?_
  filter_upwards [ev, hL.eventually_ge_atTop 1] with n hn l1
  have e : ∀ᵐ σ ∂(μ n : Measure Phi4.Cfg), Phi4.Phi (J n) (1 / (L n : ℝ)) (g 0 n) σ / √(Phi4.Sr l mu (J n) 0 (1 / (L n : ℝ))) = phT (μ n) (L n) f σ :=
    hn.mono fun σ h => (congrFun h 0).symm
  have T := phi_two hl (J0 n) (hJ n) (hμ n)
  have v := var_cov (P := (μ n : Measure Phi4.Cfg)) (X := fun σ x => σ x) l1 (sg_pos T) f (phi_sq hl (hμ n))
  have v2 : ∫ σ, phT (μ n) (L n) f σ ^ 2 ∂(μ n : Measure Phi4.Cfg) = cov (GJ (nphi l mu) (J n)) (L n) f f := by
    rw [← v.2]; unfold phT phSig; rw [v.1]
  have w : (∫ σ, Phi4.Phi (J n) (1 / (L n : ℝ)) (g 0 n) σ ^ 2 ∂(μ n : Measure Phi4.Cfg)) / Phi4.Sr l mu (J n) 0 (1 / (L n : ℝ)) = cov (GJ (nphi l mu) (J n)) (L n) f f := by
    rw [← v2, ← integral_div]
    refine integral_congr_ae (e.mono fun σ h => ?_)
    change _ / _ = phT (μ n) (L n) f σ ^ 2
    rw [← h, div_pow, Real.sq_sqrt (show 0 ≤ Phi4.Sr l mu (J n) 0 (1 / (L n : ℝ)) from ENNReal.toReal_nonneg)]
  rw [w]
  congr 1
  · refine integral_congr_ae (e.mono fun σ h => ?_)
    simp only [h, one_mul, mul_comm Complex.I]
  · simp only [one_pow, mul_one]

end phi

/-- The three parts together. -/
theorem combine {S : ℕ → Z4 → ℝ} (T' : ∀ n, Two (S n)) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {μ : ℕ → ProbabilityMeasure (Site → ℝ)}
    (ch : ∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * FlatTriviality.T (μ n) (L n) f φ) ∂(μ n : Measure (Site → ℝ)) - (Real.exp (-(cov (S n) (L n) f f) / 2) : ℂ)) atTop (𝓝 0)) :
    ∃ (ns : ℕ → ℕ) (C : Test → Test → ℝ), StrictMono ns ∧ EuclidCov C ∧
      (∀ f : Test, Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * FlatTriviality.T (μ (ns n)) (L (ns n)) f φ) ∂(μ (ns n) : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(C f f) / 2)))) ∧
      (∀ f : Test, (∀ y, 0 ≤ f y) → (∀ y, (∀ i, |y i| ≤ 1) → 1 ≤ f y) → 1 ≤ C f f) ∧ RealTime C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually_ge_atTop 2)
  obtain ⟨ns, C, mono, eu, lim, low⟩ := cov_lim (S := fun n => S (n + N)) (fun n => T' _) (L := fun n => L (n + N)) (fun n => hN _ (Nat.le_add_left _ _)) (hL.comp (tendsto_add_atTop_nat N))
  have m : StrictMono fun n => ns n + N := fun a b h => Nat.add_lt_add_right (mono h) N
  refine ⟨fun n => ns n + N, C, m, eu, fun f => ?_, low, real_time eu⟩
  have a := (ch f).comp m.tendsto_atTop
  have b : Tendsto (fun n => (Real.exp (-(cov (S (ns n + N)) (L (ns n + N)) f f) / 2) : ℂ)) atTop (𝓝 (Real.exp (-(C f f) / 2) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((lim f f).neg.div_const 2))
  have c := a.add b
  rw [zero_add] at c
  exact c.congr fun n => by simp only [Function.comp]; ring

end DSTriviality.Flat

namespace FlatTriviality

open DSTriviality DSTriviality.Current DSTriviality.Flat

/-- **Scaling limits of Ising models in real time.** -/
theorem real_time_ising : RealTimeLimits isingSpin := by
  intro J hJ L hL μ hμ
  choose μ' s e using fun n => ising_state (J := (J n).toNNReal) (μ := μ n) (by rw [Real.coe_toNNReal _ (hJ n).1.le]; exact hμ n)
  have J0 : ∀ n, 0 < (J n).toNNReal := fun n => Real.toNNReal_pos.2 (hJ n).1
  have J1 : ∀ n, (J n).toNNReal ≤ Jc (Spin.ising 1) := fun n => le_Jc (Spin.ising_law 1) bdd_ising (hJ n)
  refine combine (fun n => ising_two (J0 n) (J1 n) (s n)) hL fun f => ?_
  refine (ising_char hL J0 J1 s f).congr fun n => ?_
  congr 1
  rw [e n, inc_emb.measurableEmbedding.integral_map]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change Complex.exp _ = Complex.exp _
  congr 3
  unfold isT T isSig Sig Flat.pt
  rw [e n, inc_emb.measurableEmbedding.integral_map, one_div, inv_mul_eq_div]; rfl

/-- **Scaling limits of `φ⁴` models in real time**, for every strength `l > 0` of the interaction. -/
theorem real_time_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : RealTimeLimits (phiSpin l b) := by
  intro J hJ L hL μ hμ
  have g : ∀ J V F, gibbs (GS.nphi l (2 * b)) J V F = gibbs (phiSpin l b) J V F := gibbs_phi hl b
  have cr : ∀ n, AtMostCritical (GS.nphi l (2 * b)) (J n) := fun n => by
    have := hJ n
    unfold AtMostCritical Subcrit at this ⊢
    simpa only [g] using this
  have s : ∀ n, Phi4.IsState l (2 * b) (J n).toNNReal 0 1 (μ n) := fun n => by
    obtain ⟨m, hm, st⟩ := hμ n
    refine ⟨hl, m, hm, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => (st F).congr fun k => ?_⟩
    rw [Phi4.law_ev hl (zb (m k)) (F := F) (f := fun φ => F (fun x => if h : x ∈ zb (m k) then φ ⟨x, h⟩ else 0)) F.continuous.measurable fun φ => rfl,
      gibbs_ev _ _ _ _ (cp_flat _), g, Real.coe_toNNReal _ (hJ n).1.le]
    rfl
  have J0 : ∀ n, 0 < (J n).toNNReal := fun n => Real.toNNReal_pos.2 (hJ n).1
  have J1 : ∀ n, (J n).toNNReal ≤ Jc (GS.nphi l (2 * b)) := fun n => le_Jc (GS.nphi_law hl) (bdd_phi hl _) (cr n)
  refine combine (fun n => phi_two hl (J0 n) (J1 n) (s n)) hL fun f => ?_
  refine (phi_char hl _ hL J0 J1 s f).congr fun n => ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change Complex.exp _ = Complex.exp _
  congr 3
  unfold phT T phSig Sig Flat.pt
  rw [one_div, inv_mul_eq_div]; rfl

end FlatTriviality
