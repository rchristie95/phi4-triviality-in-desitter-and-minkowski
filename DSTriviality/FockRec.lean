module

public import DSTriviality.Fock
public import DSTriviality.ConeDense

/-!
# The reconstructed space is the Fock space

The vectors `v f = e^{-C(f,f)/2} e(k f)` of the test functions at positive times are total in the Fock space over `L²(d³p/2|p|)` (`vf_rep`), and the time evolution
reconstructed from the Euclidean expectations is the second quantisation of multiplication by `e^{-it|p|}` (`fock_evolution`, `gam_time`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace DSTriviality.Mink

open Flat FlatTriviality OS

section total
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : K → H} (F : Fock e)
include F

omit [CompleteSpace H] in
/-- Matrix elements of the exponential vectors on complex lines are entire. -/
lemma Fock.entire (x : H) (r r' : K) : Differentiable ℂ fun c : ℂ => inner ℂ x (e (r + c • r')) := by
  have s : ∀ y ∈ Submodule.span ℂ (Set.range e), Differentiable ℂ fun c : ℂ => inner ℂ y (e (r + c • r')) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨χ, rfl⟩ := hy
      simp only [F.ip, inner_add_right, inner_smul_right]
      fun_prop
    | zero => simp only [inner_zero_left]; fun_prop
    | add a b _ _ ha hb => simp only [inner_add_left]; exact ha.add hb
    | smul c a _ ha => simp only [inner_smul_left]; exact ha.const_mul _
  choose y hy hd using fun n : ℕ => Metric.dense_iff.1 F.dense x (1 / ((n : ℝ) + 1)) (by positivity)
  have hy : ∀ n, ‖x - y n‖ < 1 / ((n : ℝ) + 1) := fun n => by
    have := hy n
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at this
  have c : Continuous fun c : ℂ => ‖e (r + c • r')‖ := (F.cont.comp (by fun_prop)).norm
  have lim : TendstoLocallyUniformlyOn (fun n (c : ℂ) => inner ℂ (y n) (e (r + c • r'))) (fun c => inner ℂ x (e (r + c • r'))) atTop Set.univ := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε c0 _
    set B := ‖e (r + c0 • r')‖ + 1 with hB
    have B0 : 0 < B := by positivity
    refine ⟨{c | ‖e (r + c • r')‖ < B}, mem_nhdsWithin_of_mem_nhds ((isOpen_lt c continuous_const).mem_nhds (by change ‖e (r + c0 • r')‖ < B; linarith)), ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε B0)
    filter_upwards [eventually_ge_atTop N] with n hn c hc
    have hc : ‖e (r + c • r')‖ < B := hc
    rw [dist_eq_norm, ← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans_lt ?_
    have nn : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have a : ‖x - y n‖ < ε / B := (hy n).trans_le ((one_div_le_one_div_of_le (by positivity) nn).trans hN.le)
    calc _ ≤ ‖x - y n‖ * B := mul_le_mul_of_nonneg_left hc.le (norm_nonneg _)
      _ < ε / B * B := mul_lt_mul_of_pos_right a B0
      _ = ε := div_mul_cancel₀ _ B0.ne'
  exact differentiableOn_univ.1 (lim.differentiableOn (Eventually.of_forall fun n => (s _ (hd n)).differentiableOn) isOpen_univ)

/-- The exponential vectors of a real subspace whose complex span is dense are total. -/
lemma Fock.total (R : Submodule ℝ K) (hR : Dense (Submodule.span ℂ (R : Set K) : Set K)) : Dense (Submodule.span ℂ (e '' R) : Set H) := by
  set S := Submodule.span ℂ (e '' (R : Set K)) with hS
  have one : ∀ r ∈ R, ∀ r' ∈ R, e (r + Complex.I • r') ∈ Sᗮᗮ := fun r hr r' hr' => by
    rw [Submodule.mem_orthogonal]
    intro x hx
    have z : ∀ t : ℝ, inner ℂ x (e (r + (t : ℂ) • r')) = 0 := fun t => by
      have m : r + (t : ℂ) • r' ∈ R := R.add_mem hr (by have := R.smul_mem t hr'; simpa using this)
      rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span ⟨_, m, rfl⟩), map_zero]
    have an := (F.entire x r r').differentiableOn.analyticOnNhd (s := Set.univ) isOpen_univ
    have fr : ∃ᶠ c in 𝓝[≠] (0 : ℂ), inner ℂ x (e (r + c • r')) = 0 := by
      have t : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := Complex.continuous_ofReal.tendsto 0; rw [Complex.ofReal_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs using by simpa using hs
      exact t.frequently (Frequently.of_forall z)
    exact an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0) fr (Set.mem_univ Complex.I)
  have form : ∀ φ ∈ Submodule.span ℂ (R : Set K), ∃ r ∈ R, ∃ r' ∈ R, φ = r + Complex.I • r' := fun φ hφ => by
    induction hφ using Submodule.span_induction with
    | mem φ h => exact ⟨φ, h, 0, R.zero_mem, by simp⟩
    | zero => exact ⟨0, R.zero_mem, 0, R.zero_mem, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨r, hr, r', hr', rfl⟩ := ha
      obtain ⟨q, hq, q', hq', rfl⟩ := hb
      exact ⟨r + q, R.add_mem hr hq, r' + q', R.add_mem hr' hq', by module⟩
    | smul c a _ ha =>
      obtain ⟨r, hr, r', hr', rfl⟩ := ha
      refine ⟨c.re • r - c.im • r', R.sub_mem (R.smul_mem _ hr) (R.smul_mem _ hr'), c.im • r + c.re • r', R.add_mem (R.smul_mem _ hr) (R.smul_mem _ hr'), ?_⟩
      have k : ∀ (t : ℝ) (v : K), t • v = (t : ℂ) • v := fun t v => (Complex.coe_smul t v).symm
      simp only [k]
      nth_rw 1 [← Complex.re_add_im c]
      have I2 : Complex.I • Complex.I • r' = -r' := by rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      have e1 : (((c.re : ℂ) + c.im * Complex.I) • (r + Complex.I • r')) = (c.re : ℂ) • r + (c.im : ℂ) • Complex.I • r + (c.re : ℂ) • Complex.I • r' + (c.im : ℂ) • (Complex.I • Complex.I • r') := by module
      rw [e1, I2]; module
  have all : ∀ φ, e φ ∈ Sᗮᗮ := fun φ => by
    have m := map_mem_closure (t := (Sᗮᗮ : Set H)) F.cont (hR φ) fun ψ h => by
      obtain ⟨r, hr, r', hr', rfl⟩ := form ψ h
      exact one r hr r' hr'
    rwa [(Submodule.isClosed_orthogonal _).closure_eq] at m
  have le : Submodule.span ℂ (Set.range e) ≤ Sᗮᗮ := Submodule.span_le.2 (by rintro _ ⟨φ, rfl⟩; exact all φ)
  rw [Submodule.orthogonal_orthogonal_eq_closure] at le
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have d := (Submodule.dense_iff_topologicalClosure_eq_top).1 F.dense
  exact top_le_iff.1 (d ▸ Submodule.topologicalClosure_minimal _ le S.isClosed_topologicalClosure)

end total

/-! ### The one-particle vectors form a real subspace -/

lemma kk_i {f : Test} (hf : PosTime f) (p : P) : Integrable fun y => (f y : ℂ) * pw y p :=
  (test_int f).abs.mono' ((Complex.continuous_ofReal.comp f.continuous).mul (pw_c1 p)).aestronglyMeasurable (ae_of_all _ fun y => pos_le hf y p)

lemma nk_add {f g : Test} (hf : PosTime f) (hg : PosTime g) : nk (f + g) = nk f + nk g := by
  refine Lp.ext ?_
  filter_upwards [nk_ae (pos_add hf hg), nk_ae hf, nk_ae hg, Lp.coeFn_add (nk f) (nk g)] with p a b c d
  rw [a, d, Pi.add_apply, b, c, ← mul_add]
  congr 1
  unfold kk
  rw [← integral_add (kk_i hf p) (kk_i hg p)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [CompactlySupportedContinuousMap.add_apply]; push_cast; ring

lemma nk_smul (c : ℝ) {f : Test} (hf : PosTime f) : nk (c • f) = c • nk f := by
  refine Lp.ext ?_
  filter_upwards [nk_ae (pos_smul c hf), nk_ae hf, Lp.coeFn_smul c (nk f)] with p a b d
  rw [a, d, Pi.smul_apply, b, Complex.real_smul]
  unfold kk
  rw [← mul_assoc, mul_comm (c : ℂ), mul_assoc, ← integral_const_mul (c : ℂ)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]; push_cast; ring

lemma nk_zero : nk 0 = 0 := by simpa using nk_smul 0 (f := 0) pos_zero

/-- The real subspace. -/
noncomputable def NK : Submodule ℝ OneP where
  carrier := nk '' {f | PosTime f}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f + g, pos_add hf hg, nk_add hf hg⟩
  zero_mem' := ⟨0, pos_zero, nk_zero⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩; exact ⟨c • f, pos_smul c hf, nk_smul c hf⟩

/-! ### The vectors of the Euclidean functionals -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : OneP → H}

/-- The vector of the functional `exp(i φ(f))`. -/
noncomputable def vf (e : OneP → H) (f : Test) : H := (Real.exp (-(freeCov f f) / 2) : ℂ) • e (nk f)

variable (F : Fock e)
include F

omit [CompleteSpace H] in
lemma vf_ip {f g : Test} (hf : PosTime f) (hg : PosTime g) : inner ℂ (vf e f) (vf e g) = KF freeCov ⟨f, hf⟩ ⟨g, hg⟩ := by
  unfold vf
  rw [inner_smul_left, inner_smul_right, F.ip, nk_inner hf hg, Complex.conj_ofReal]
  change _ = (Real.exp _ : ℂ) * Real.exp _ * Complex.exp (freeCov (timeRefl f) g : ℂ)
  ring

lemma vf_rep : Rep (KF freeCov) H fun f : PT => vf e f.1 where
  ip f g := vf_ip F f.2 g.2
  dense := by
    have := F.total NK nk_dense
    refine this.mono ?_
    rw [← LinearMap.coe_range]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨Finsupp.single ⟨f, hf⟩ (Real.exp (-(freeCov f f) / 2) : ℂ)⁻¹, ?_⟩
    rw [Finsupp.linearCombination_single, vf, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne'), one_smul]

omit F in
/-- The reconstructed evolution on the Fock space. -/
noncomputable def Ev (e : OneP → H) : ℂ → H →L[ℂ] H := E fun t => op (fun f : PT => vf e f.1) (tau t)

theorem fock_evolution : Evolution (vf e) (Ev e) := by
  have V := evolution (vf_rep F) (shiftF free_euclid)
  have k : ∀ f, PosTime f → ext0 (fun f : PT => vf e f.1) f = vf e f := fun f hf => ext0_pos _ hf
  refine ⟨?_, fun t ht f hf => ?_, V.zero, V.add, V.contr, V.adj, V.holo, V.cont, V.unitary⟩
  · have := V.dense
    rwa [Set.image_congr fun f hf => k f hf] at this
  · have := V.euclid t ht f hf
    rwa [k f hf, k _ (pos_shift (by rw [timeVec_zero]; exact ht) hf)] at this

/-- The evolution is the second quantisation of the evolution of one particle. -/
lemma ev_e {z : ℂ} (hz : 0 ≤ z.re) {f g : Test} (hf : PosTime f) (hg : PosTime g) :
    inner ℂ (vf e f) (Ev e z (vf e g)) = (Real.exp (-(freeCov f f) / 2) : ℂ) * Real.exp (-(freeCov g g) / 2) * Complex.exp (inner ℂ (nk f) (mE z (nk g))) := by
  have V := fock_evolution F
  have O := one_evolution
  set c : ℂ := (Real.exp (-(freeCov f f) / 2) : ℂ) * Real.exp (-(freeCov g g) / 2) with hc
  refine sub_eq_zero.1 (half_unique (F := fun z => inner ℂ (vf e f) (Ev e z (vf e g)) - c * Complex.exp (inner ℂ (nk f) (mE z (nk g)))) (fun w hw => ?_) ?_ (fun t ht => ?_) hz)
  · have d := (V.holo w hw).clm_apply (differentiableWithinAt_const (vf e g))
    have d' := (O.holo w hw).clm_apply (differentiableWithinAt_const (nk g))
    exact ((innerSL ℂ (vf e f)).differentiableAt.comp_differentiableWithinAt w d).sub (((innerSL ℂ (nk f)).differentiableAt.comp_differentiableWithinAt w d').cexp.const_mul c)
  · exact ((innerSL ℂ (vf e f)).continuous.comp_continuousOn (V.cont _)).sub (((innerSL ℂ (nk f)).continuous.comp_continuousOn (O.cont _)).cexp.const_mul c)
  · have pg : PosTime (shift (timeVec t) g) := pos_shift (by rw [timeVec_zero]; exact ht.le) hg
    rw [V.euclid t ht.le g hg, O.euclid t ht.le g hg, sub_eq_zero]
    unfold vf
    rw [inner_smul_left, inner_smul_right, F.ip, Complex.conj_ofReal, free_euclid.transl]
    rw [hc]; ring

/-- The unitary time evolution is the translation in time. -/
lemma gam_time (t : ℝ) : Gam e (U (timeVec (-t)) 1) = Ev e (Complex.I * t) := by
  have I : 0 ≤ (Complex.I * (t : ℂ)).re := by simp
  have q : ∀ f g : PT, inner ℂ (vf e f.1) (Gam e (U (timeVec (-t)) 1) (vf e g.1)) = inner ℂ (vf e f.1) (Ev e (Complex.I * t) (vf e g.1)) := fun f g => by
    rw [ev_e F I f.2 g.2, ← U_time]
    unfold vf
    rw [map_smul, Gam_e F (U_iso lor_one _), inner_smul_left, inner_smul_right, F.ip, Complex.conj_ofReal]; ring
  refine (vf_rep F).ext fun g => ?_
  refine (vf_rep F).dense.eq_of_inner_right ℂ fun c => ?_
  rw [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.sum_inner]
  refine Finsupp.sum_congr fun f _ => ?_
  simp only [inner_smul_left, q]

end DSTriviality.Mink
