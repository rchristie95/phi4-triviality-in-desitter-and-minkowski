import RealTime.AdsTDecay

/-!
# Below the critical coupling there is no dynamics

If the couplings stay below a fixed `J' < J_c`, every limit covariance vanishes for functions with disjoint supports: the limit field is a white noise.  So `C(θf, f) = 0` for every `f` at positive times, the one-particle
space of every theory in real time is zero, and the Fock space contains only the vacuum.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
open FlatTriviality DSTriviality DSTriviality.Flat DSTriviality.OS
open DSTriviality.Current (Z4 zb nrm nrm_le mem_zb zb_card le_nrm nrm_sub_le nrm_zero chiB)

namespace RealTime.AdsT

/-! ### The estimate on `ℤ⁴` -/

/-- A summable two-point function: pairs at distance at most `δ L`, and the rest. -/
lemma cov_white {S S' : Z4 → ℝ} (S0 : ∀ v, 0 ≤ S v) (le : ∀ v, S v ≤ S' v) (sm : Summable S') {s₀ : ℝ} (s0 : 0 < s₀) (hs : s₀ ≤ S 0) {L R : ℕ} (hL : 0 < L) (hR : 1 ≤ R) {F G : Test} {M N ε δ : ℝ}
    (F0 : ∀ y, 0 ≤ F y) (G0 : ∀ y, 0 ≤ G y) (hM : ∀ y, F y ≤ M) (hN : ∀ y, G y ≤ N) (hF : ∀ y, F y ≠ 0 → ∀ i, |y i| ≤ R) (hG : ∀ y, G y ≠ 0 → ∀ i, |y i| ≤ R)
    (near : ∀ y y', (∀ i, |y i - y' i| ≤ δ) → F y * G y' ≤ ε) (ε0 : 0 ≤ ε) {T : ℝ} (hT : ∀ s : Finset Z4, (∀ v ∈ s, δ * L < nrm v) → ∑ v ∈ s, S' v ≤ T) :
    cov S L F G ≤ (3 * R) ^ 4 * (ε * (∑' v, S' v) + M * N * T) / s₀ := by
  classical
  have M0 := (F0 0).trans (hM 0)
  have N0 := (G0 0).trans (hN 0)
  have T0 : 0 ≤ T := by simpa using hT ∅ (by simp)
  have S'0 : ∀ v, 0 ≤ S' v := fun v => (S0 v).trans (le v)
  have l0 : (0 : ℝ) < L := by exact_mod_cast hL
  have sgl : (L : ℝ) ^ 4 * s₀ ≤ sg S L := (mul_le_mul_of_nonneg_left (hs.trans (single_le_sum (f := S) (fun v _ => S0 v) (mem_zb.2 (by rw [nrm_zero]; omega)))) (by positivity)).trans (sg_low S0 L)
  rw [cov_sum (pt_out (F := F) hF hL) (pt_out (F := G) hG hL)]
  have row : ∀ x ∈ zb (R * L), ∑ y ∈ zb (R * L), F (Flat.pt L x) * G (Flat.pt L y) * S (x - y) ≤ ε * (∑' v, S' v) + M * N * T := fun x hx => by
    have a : ∀ y ∈ zb (R * L), F (Flat.pt L x) * G (Flat.pt L y) * S (x - y) ≤ ε * (if True then S' (x - y) else 0) + M * N * if δ * L < nrm (x - y) then S' (x - y) else 0 := fun y _ => by
      have q := mul_nonneg (F0 (Flat.pt L x)) (G0 (Flat.pt L y))
      rw [ite_eq_left trivial]
      by_cases k : δ * L < nrm (x - y)
      · rw [ite_eq_left k]
        have := mul_le_mul (mul_le_mul (hM (Flat.pt L x)) (hN (Flat.pt L y)) (G0 _) M0) (le (x - y)) (S0 _) (by positivity)
        have := mul_nonneg ε0 (S'0 (x - y))
        linarith
      · rw [ite_eq_right k, mul_zero, add_zero]
        refine mul_le_mul (near _ _ fun i => ?_) (le _) (S0 _) ε0
        unfold Flat.pt
        rw [← sub_div, abs_div, Nat.abs_cast, div_le_iff₀ l0]
        refine le_trans ?_ (not_lt.1 k)
        have b : (((x - y) i).natAbs : ℝ) ≤ nrm (x - y) := by exact_mod_cast le_nrm (x - y) i
        rwa [Nat.cast_natAbs, Pi.sub_apply, Int.cast_abs, Int.cast_sub] at b
    refine (sum_le_sum a).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left ((row_le S'0 hx fun _ => True).trans (sm.sum_le_tsum _ fun v _ => S'0 v)) ε0) (mul_le_mul_of_nonneg_left ((row_le S'0 hx fun v => δ * L < nrm v).trans ?_) (by positivity))
    exact hT _ fun v hv => (mem_filter.1 hv).2
  have t0 : 0 ≤ ∑' v, S' v := tsum_nonneg S'0
  have big : 0 ≤ ε * (∑' v, S' v) + M * N * T := by positivity
  have num := sum_le_card_nsmul _ _ _ row
  rw [zb_card, nsmul_eq_mul] at num
  have R1 : (1 : ℝ) ≤ R * L := by exact_mod_cast Nat.mul_pos hR hL
  have e4 : (((2 * (R * L) + 1) ^ 4 : ℕ) : ℝ) ≤ (3 * R) ^ 4 * L ^ 4 := by
    push_cast
    exact (pow_le_pow_left₀ (by positivity) (show (2 * (R * L) + 1 : ℝ) ≤ 3 * (R * L) by linarith) 4).trans_eq (by ring)
  refine (div_le_div₀ (by positivity) (num.trans (mul_le_mul_of_nonneg_right e4 big)) (by positivity) sgl).trans_eq ?_
  field_simp

/-! ### One site -/

lemma gV_zero {ρ : Measure ℝ} (hρ : Spin.Law ρ) (sq : 0 < ∫ x, x ^ 2 ∂ρ) : 0 < Spin.gV ρ (fl 0) {0} 0 0 := by
  have := hρ.fin
  have e : Spin.gV ρ (fl 0) {0} 0 0 = Spin.ev ρ (0 : Matrix ({0} : Finset Z4) ({0} : Finset Z4) ℝ) fun φ => φ ⟨0, by simp⟩ * φ ⟨0, by simp⟩ := by
    unfold Spin.gV Spin.G
    rw [dite_eq_left ⟨by simp, by simp⟩]
    congr 1; ext a b
    have : (a : Z4) = b := by rw [mem_singleton.1 a.2, mem_singleton.1 b.2]
    unfold fl; simp
  rw [e]
  have z : ∀ φ : ({0} : Finset Z4) → ℝ, PhiFour.pair (0 : Matrix ({0} : Finset Z4) ({0} : Finset Z4) ℝ) φ = 0 := fun φ => by simp [PhiFour.pair]
  unfold Spin.ev
  simp only [z, Real.exp_zero, mul_one]
  have mp := measurePreserving_piUnique fun _ : ({0} : Finset Z4) => ρ
  have i1 : ∫ φ : ({0} : Finset Z4) → ℝ, φ ⟨0, by simp⟩ * φ ⟨0, by simp⟩ ∂Spin.free ({0} : Finset Z4) ρ = ∫ x, x ^ 2 ∂ρ := by
    rw [← mp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only; rw [pow_two]; rfl
  have i2 : ∫ _ : ({0} : Finset Z4) → ℝ, (1 : ℝ) ∂Spin.free ({0} : Finset Z4) ρ = ∫ _, (1 : ℝ) ∂ρ := by
    rw [← mp.integral_comp (MeasurableEquiv.measurableEmbedding _) fun _ => (1 : ℝ)]
  rw [i1, i2]
  refine div_pos sq ?_
  rw [integral_const, smul_eq_mul, mul_one]
  have := NeZero.mk hρ.ne
  exact measureReal_univ_pos

/-- The variance of one spin is bounded below, uniformly in the coupling. -/
lemma GJ_low {ρ : Measure ℝ} (hρ : Spin.Law ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (sq : 0 < ∫ x, x ^ 2 ∂ρ) : 0 < GJ ρ 0 0 ∧ ∀ J, GJ ρ 0 0 ≤ GJ ρ J 0 := by
  refine ⟨(gV_zero hρ sq).trans_le ?_, fun J => ENNReal.toReal_mono (fin _ _) (SS_le hρ zero_le _)⟩
  have := gV_le_lim hρ (fin 0) {0} 0 0
  rwa [sub_zero] at this

/-! ### The limit -/

variable {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : Le K)
include g g2 hK

/-- **Below the critical coupling every limit is a white noise.** -/
theorem white_lim (sq : 0 < ∫ x, x ^ 2 ∂ρ') {J' : ℝ≥0} (hs : J' ∈ Sub ρ') {J M2 L μ σ} (s : Seq ρ K J M2 L μ σ) (hJ : ∀ n, (J n).toNNReal ≤ J') {C : HTest → HTest → ℝ} (h : HalfCov C)
    (two : ∀ f g : HTest, Tendsto (fun n => ∫ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ * TA (Sig (μ n) (L n)) (L n) g.1 φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (C f g))) : White C := by
  have hρ := g.nice.law
  obtain ⟨c, C₀, mk⟩ := fl_one g g2
  have Fl := mk s
  have sm : Summable (GJ ρ' J') := ENNReal.summable_toReal hs
  have S'0 : ∀ v, 0 ≤ GJ ρ' J' v := fun v => ENNReal.toReal_nonneg
  obtain ⟨s0, sl⟩ := GJ_low hρ g2.fin sq
  have key : ∀ f h' : HTest, (∀ y, 0 ≤ f.1 y) → (∀ y, 0 ≤ h'.1 y) → (∀ y, f.1 y * h'.1 y = 0) → C f h' = 0 := fun f h' f0 g0 fg => by
    refine le_antisymm ?_ (h.pos _ _ f0 g0)
    obtain ⟨R₁, hR₁⟩ := Dom.supp_cube (ww_supp (inside f))
    obtain ⟨R₂, hR₂⟩ := Dom.supp_cube (ww_supp (inside h'))
    set R := max (max R₁ R₂) 1
    have R1 : 1 ≤ R := le_max_right _ _
    have r1 : ∀ y, ww f.1 y ≠ 0 → ∀ i, |y i| ≤ R := fun y hy i => (hR₁ y hy i).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _))
    have r2 : ∀ y, ww h'.1 y ≠ 0 → ∀ i, |y i| ≤ R := fun y hy i => (hR₂ y hy i).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _))
    obtain ⟨M, M0, hM⟩ := bdd_abs (WW (inside f))
    obtain ⟨N, N0, hN⟩ := bdd_abs (WW (inside h'))
    set A := (3 * R : ℝ) ^ 4 * (∑' v, GJ ρ' J' v) / GJ ρ' 0 0 with hA
    set B := (3 * R : ℝ) ^ 4 * (M * N) / GJ ρ' 0 0 with hB
    have t0 : 0 ≤ ∑' v, GJ ρ' J' v := tsum_nonneg S'0
    have A0 : 0 ≤ A := by positivity
    have B0 : 0 ≤ B := by positivity
    have small : ∀ ε : ℝ, 0 < ε → C f h' ≤ (A + B) * ε := fun ε ε0 => by
      have uc := (WW (inside h')).1.continuous.uniformContinuous_of_tendsto_cocompact ((WW (inside h')).hasCompactSupport.is_zero_at_infty)
      obtain ⟨δ, d0, hδ⟩ := Metric.uniformContinuous_iff.1 uc (ε / (M + 1)) (by positivity)
      have near : ∀ y y', (∀ i, |y i - y' i| ≤ δ / 2) → WW (inside f) y * WW (inside h') y' ≤ ε := fun y y' k => by
        have d : dist y' y < δ := by
          refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun i => ?_) (half_lt_self d0)
          rw [dist_comm, Real.dist_eq]; exact k i
        have e := (le_abs_self _).trans (hδ d).le
        have z : WW (inside f) y * WW (inside h') y = 0 := by
          simp only [WW_val, ww]
          rw [mul_mul_mul_comm, fg, mul_zero]
        have f1 := (le_abs_self _).trans (hM y)
        have f2 := ww_nn f0 y
        rw [← WW_val] at f2
        calc WW (inside f) y * WW (inside h') y' = WW (inside f) y * (WW (inside h') y' - WW (inside h') y) := by rw [mul_sub, z, sub_zero]
          _ ≤ WW (inside f) y * (ε / (M + 1)) := mul_le_mul_of_nonneg_left e f2
          _ ≤ (M + 1) * (ε / (M + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ε := by field_simp
      obtain ⟨t, ht⟩ := summable_iff_vanishing_norm.1 sm ε ε0
      refine Fl.lim_le hK two f0 g0 ?_
      have big : ∀ᶠ n in atTop, ((t.sup nrm : ℕ) : ℝ) ≤ δ / 2 * L n := ((tendsto_natCast_atTop_atTop.comp s.scale).const_mul_atTop (half_pos d0)).eventually_ge_atTop _
      filter_upwards [big, s.scale.eventually_gt_atTop 0] with n hn l0
      refine (cov_white (S := GJ ρ' (J n).toNNReal) (S' := GJ ρ' J') (fun v => ENNReal.toReal_nonneg) (fun v => ENNReal.toReal_mono (g2.fin _ _) (SS_le hρ (hJ n) v)) sm s0 (sl _) l0 R1 (ww_nn f0) (ww_nn g0)
        (fun y => (le_abs_self _).trans (hM y)) (fun y => (le_abs_self _).trans (hN y)) r1 r2 near ε0.le (T := ε) fun u hu => ?_).trans_eq ?_
      · refine (le_abs_self _).trans (ht u (Finset.disjoint_left.2 fun v hv hv' => ?_)).le
        have a := hu v hv
        have b : (nrm v : ℝ) ≤ (t.sup nrm : ℕ) := by exact_mod_cast Finset.le_sup (f := nrm) hv'
        linarith
      · rw [hA, hB]; field_simp
    by_contra k
    have p := not_le.1 k
    have q := small (C f h' / (2 * (A + B + 1))) (by positivity)
    have : (A + B) * (C f h' / (2 * (A + B + 1))) < C f h' := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  intro f h' fg
  have p : ∀ f h' : HTest, (∀ y, f.1 y * h'.1 y = 0) → C (posH f) (posH h') = 0 := fun f h' e => key _ _ (posH_nn _) (posH_nn _) fun y => by
    rw [posH_val, posH_val]
    rcases mul_eq_zero.1 (e y) with e | e <;> simp [e]
  rw [posH_sub f, posH_sub h', sub_l h, sub_r h, sub_r h, p _ _ fg, p _ _ fun y => by rw [smul_val, mul_left_comm, fg, mul_zero], p _ _ fun y => by rw [smul_val, mul_assoc, fg, mul_zero],
    p _ _ fun y => by rw [smul_val, smul_val, mul_mul_mul_comm, fg, mul_zero]]
  ring

/-! ### The two laws -/

omit g g2 hK in
lemma sq_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) : 0 < ∫ x, x ^ 2 ∂GS.nphi l mu := by
  have hρ := GS.nphi_law (mu := mu) hl
  have i : Integrable (fun x : ℝ => x ^ 2) (GS.nphi l mu) := by
    refine (hρ.gauss 1).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), one_mul]
    linarith [Real.add_one_le_exp (x ^ 2)]
  refine (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg x) i).2 (pos_iff_ne_zero.2 fun z => hρ.ne ?_)
  have e : Function.support (fun x : ℝ => x ^ 2) = {0}ᶜ := by ext x; simp
  rw [e] at z
  have z0 : GS.nphi l mu {0} = 0 := (withDensity_absolutelyContinuous _ _) (by simp)
  refine Measure.measure_univ_eq_zero.1 (le_antisymm ?_ zero_le)
  rw [← Set.union_compl_self {(0 : ℝ)}]
  exact (measure_union_le _ _).trans_eq (by rw [z, z0, add_zero])

omit g g2 hK in
lemma sq_ising : 0 < ∫ x, x ^ 2 ∂Spin.ising 1 := by rw [Spin.ising_int]; norm_num

/-! ### The theories of a white noise -/

omit g g2 hK in
theorem no_dynamics {C : HTest → HTest → ℝ} (w : White C) : NoDynamics C := by
  intro H K _ _ _ _ v E W k E₁ W₁ T
  have z : ∀ f, PosT f → C (trefl f) f = 0 := fun f hf => w _ _ fun y => by
    by_contra k
    obtain ⟨a, b⟩ := mul_ne_zero_iff.1 k
    have p := hf y b
    rw [trefl_val] at a
    have q := hf _ a
    simp at q
    linarith
  have k0 : ∀ f, PosT f → k f = 0 := fun f hf => by
    have := T.inner_one f f hf hf
    rw [z f hf, Complex.ofReal_zero] at this
    exact inner_self_eq_zero.1 this
  have cl : ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (u : HTest → X) (V : Submodule ℂ X), Dense (Submodule.span ℂ (u '' {f | PosT f}) : Set X) → IsClosed (V : Set X) → (∀ f, PosT f → u f ∈ V) → ∀ x, x ∈ V :=
    fun {X} _ _ u V d c h x => by
      have : (Submodule.span ℂ (u '' {f | PosT f}) : Set X) ⊆ (V : Set X) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨f, hf, rfl⟩; exact h f hf
      exact closure_minimal this c (d x)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have := cl k ⊥ T.dyn_one.dense (by simp) (fun f hf => by simp [k0 f hf]) x
    simpa using this
  · have cr : inner ℂ (v 0) (v 0) = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, T.vac_norm]; simp
    have fx : ∀ x ∈ Submodule.span ℂ {v 0}, x = inner ℂ (v 0) x • v 0 := fun x hx => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [inner_smul_right, cr, mul_one]
    refine fx x (cl v _ T.dyn.dense (Submodule.isClosed_of_finiteDimensional _) (fun f hf => ?_) x)
    have a := T.free 0 le_rfl f f hf hf
    have b := T.free 0 le_rfl 0 f posT_zero hf
    rw [T.dyn.zero, k0 f hf, inner_zero_left, Complex.exp_zero, mul_one, show ∀ x : H, (1 : H →L[ℂ] H) x = x from fun _ => rfl] at a
    rw [T.dyn.zero, k0 f hf, map_zero, inner_zero_right, Complex.exp_zero, mul_one, show ∀ x : H, (1 : H →L[ℂ] H) x = x from fun _ => rfl, zero_C w, zero_add] at b
    refine Submodule.mem_span_singleton.2 ⟨inner ℂ (v 0) (v f), ?_⟩
    rw [eq_comm, ← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
    have b' : inner ℂ (v f) (v 0) = ((Real.exp (-(C f f) / 2) : ℝ) : ℂ) := by rw [← inner_conj_symm, b, Complex.conj_ofReal]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, cr, a, b, b', Complex.conj_ofReal]
    norm_cast
    have : Real.exp (-(C f f + C f f) / 2) = Real.exp (-(C f f) / 2) * Real.exp (-(C f f) / 2) := by rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
where
  zero_C {C : HTest → HTest → ℝ} (w : White C) : C 0 0 = 0 := w _ _ fun y => by rw [zero_val, zero_mul]

end RealTime.AdsT
