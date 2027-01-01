import RealTime.DsMM0d
import RealTime.DsMM0e
import RealTime.DsMM0f
import RealTime.DsMFree
import RealTime.DsMStatement

/-!
# The limit `M² → 0`: proofs

`light_field`, `light_cov`, `light_div`, `massless_walk`, `slow_relaxation`.
-/

open Set Filter Topology MeasureTheory FlatTriviality
open scoped ComplexConjugate Matrix

namespace RealTime.DsM

theorem light_field : LightField := by
  refine ⟨fun r b hb => ?_, _, _, fun b hb => ⟨W0_der (Cut_iff.2 hb), W0_der2 (Cut_iff.2 hb), W0_ode (Cut_iff.2 hb)⟩⟩
  refine ((FM_zero (Cut_iff.2 hb)).const_mul (r : ℂ)).congr fun m => ?_
  rw [dSW_eq]; ring

lemma light_cov (r : ℝ) (f g : C(S4, ℝ)) : Tendsto (fun M2 : ℝ => (sphereM M2 r).cov f g - 3 * r / (8 * Real.pi ^ 2 * M2) * ((∫ p, f p ∂area) * ∫ p, g p ∂area)) (𝓝[>] 0)
      (𝓝 (r * ∫ z : S4 × S4, f z.1 * g z.2 * (W0 (inner ℝ (z.1 : R5) (z.2 : R5) : ℝ)).re ∂area.prod area)) := by
  refine ((cvM_zero f g).2.const_mul r).congr fun m => ?_
  rw [cov_eq]; ring

lemma light_div {r : ℝ} (r0 : 0 < r) (f : C(S4, ℝ)) (h : ∫ p, f p ∂area ≠ 0) : Tendsto (fun M2 : ℝ => (sphereM M2 r).cov f f) (𝓝[>] 0) atTop := by
  have pi0 := Real.pi_pos
  have c : 0 < 3 * r / (8 * Real.pi ^ 2) * ((∫ p, f p ∂area) * ∫ p, f p ∂area) := mul_pos (by positivity) (mul_self_pos.2 h)
  refine ((tendsto_inv_nhdsGT_zero.const_mul_atTop c).atTop_add (light_cov r f f)).congr fun m => ?_
  rw [show 3 * r / (8 * Real.pi ^ 2 * m) = 3 * r / (8 * Real.pi ^ 2) * m⁻¹ by rw [← div_div, div_eq_mul_inv]]; ring

lemma bar_cut {V Z : Fin 5 → ℂ} (hV : Tube .dS V) (hZ : Tube .dS Z) : formC .dS Z (bar V) ∈ Cut := form_cut hV hZ

section
variable {m r : ℝ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : (Fin 5 → ℂ) → K} {w : TestFn → K} {U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K} {q : C(S4, ℝ) → K}

lemma sum_sq (P : Particle .dS (dSW m 1) 0 (sphereM m 1) k w U q) (n : ℕ) (V : Fin n → Fin 5 → ℂ) (c : Fin n → ℂ) (hV : ∀ i, Tube .dS (V i)) :
    ∑ i, ∑ j, conj (c i) * c j * FM m (formC .dS (V j) (bar (V i))) = ((‖∑ i, c i • k (V i)‖ ^ 2 : ℝ) : ℂ) := by
  have a := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i, c i • k (V i))
  rw [Complex.ofReal_pow]
  refine Eq.trans ?_ a
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right, P.k_inner _ _ (hV i) (hV j), dSW_eq, Complex.ofReal_one, one_mul]; ring

/-- At a fixed mass the change of the field tends to a constant. -/
lemma fix_mass (h0 : 0 < m) (r0 : 0 < r) (P : Particle .dS (dSW m r) 0 (sphereM m r) k w U q) [CompleteSpace K] {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) (V : Fin 5 → ℂ) :
    Tendsto (fun s : ℝ => ‖U (Th.time Λ s) (k V) - k V‖ ^ 2) atTop (𝓝 (2 * ‖k V‖ ^ 2)) := by
  have M : Tendsto (fun s => (inner ℂ (k V) (U (Th.time Λ s) (k V)) : ℂ)) atTop (𝓝 0) := (Th.time_mix (kap_lt h0) r0 P l (k V) (k V)).1
  have t := (((Complex.continuous_re.tendsto _).comp M).const_mul 2).const_sub (2 * ‖k V‖ ^ 2)
  rw [Complex.zero_re, mul_zero, sub_zero] at t
  refine t.congr fun s => ?_
  have n : ‖U (Th.time Λ s) (k V)‖ = ‖k V‖ := by
    have := P.U_unitary _ (Th.time_isom l s) (k V) (k V)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    have : ‖U (Th.time Λ s) (k V)‖ ^ 2 = ‖k V‖ ^ 2 := by exact_mod_cast this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), n]
  simp only [Function.comp, RCLike.re_eq_complex_re]; ring

end

/-- The sum for the differences of points. -/
lemma walk_pos (n : ℕ) (V : Fin n → Fin 5 → ℂ) (c : Fin n → ℂ) (hV : ∀ i, Tube .dS (V i)) (hc : ∑ i, c i = 0) : ∃ x : ℝ, 0 ≤ x ∧ ∑ i, ∑ j, conj (c i) * c j * W0 (formC .dS (V j) (bar (V i))) = x := by
  have T : Tendsto (fun m : ℝ => ∑ i, ∑ j, conj (c i) * c j * (FM m (formC .dS (V j) (bar (V i))) - 3 / (8 * (Real.pi : ℂ) ^ 2 * m))) (𝓝[>] 0) (𝓝 (∑ i, ∑ j, conj (c i) * c j * W0 (formC .dS (V j) (bar (V i))))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (FM_zero (bar_cut (hV i) (hV j))).const_mul _
  have N : ∀ m : ℝ, 0 < m → ∃ x : ℝ, 0 ≤ x ∧ (∑ i, ∑ j, conj (c i) * c j * (FM m (formC .dS (V j) (bar (V i))) - 3 / (8 * (Real.pi : ℂ) ^ 2 * m)) : ℂ) = (x : ℂ) := fun m hm => by
    obtain ⟨-, K, _, _, _, k, w, U, q, P, -⟩ := continuesM (r := 1) hm one_pos
    refine ⟨_, sq_nonneg ‖∑ i, c i • k (V i)‖, Eq.trans ?_ (sum_sq P n V c hV)⟩
    have z : ∑ i, ∑ j, conj (c i) * c j * (3 / (8 * (Real.pi : ℂ) ^ 2 * m)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hc, mul_zero, zero_mul]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [z, sub_zero]
  have cl : IsClosed ((fun x : ℝ => (x : ℂ)) '' Ici 0) := Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
  obtain ⟨x, x0, e⟩ := cl.mem_of_tendsto T (by
    filter_upwards [self_mem_nhdsWithin] with m hm
    obtain ⟨x, x0, e⟩ := N m hm
    exact ⟨x, x0, e.symm⟩)
  exact ⟨x, x0, e.symm⟩

lemma nrm_lim (r : ℝ) {V : Fin 5 → ℂ} (hV : Tube .dS V) : Tendsto (fun m : ℝ => r * (FM m (formC .dS V (bar V))).re - 3 * r / (8 * Real.pi ^ 2 * m)) (𝓝[>] 0) (𝓝 (r * (W0 (formC .dS V (bar V))).re)) := by
  refine (((Complex.continuous_re.tendsto _).comp (FM_zero (bar_cut hV hV))).const_mul r).congr fun m => ?_
  have c : 3 / (8 * (Real.pi : ℂ) ^ 2 * m) = ((3 / (8 * Real.pi ^ 2 * m) : ℝ) : ℂ) := by push_cast; rfl
  simp only [Function.comp]
  rw [c, Complex.sub_re, Complex.ofReal_re]; ring

lemma near {f : ℝ → ℝ} {a : ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 a)) {ε : ℝ} (e0 : 0 < ε) : ∃ δ > 0, ∀ m, 0 < m → m < δ → |f m - a| < ε := by
  obtain ⟨δ, d0, H⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (Metric.tendsto_nhds.1 h ε e0)
  exact ⟨δ, d0, fun m h0 h1 => by have := H ⟨h0, h1⟩; rwa [Real.dist_eq] at this⟩

attribute [local irreducible] Th.spread W0

lemma spread_near (r : ℝ) {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {V : Fin 5 → ℂ} (hV : Tube .dS V) (s : ℝ) {ε : ℝ} (e0 : 0 < ε) :
    ∃ δ > 0, ∀ m : ℝ, 0 < m → m < δ → |2 * r * (FM m (formC .dS V (bar V)) - FM m (formC .dS (mv (Th.time Λ s) V) (bar V))).re - Th.spread r Λ V s| < ε := near (Th.mass_spread r l hV s) e0

lemma walk_near {r : ℝ} {Λ : Matrix (Fin 5) (Fin 5) ℝ} (l : Isom .dS Λ) {V : Fin 5 → ℂ} (hV : Tube .dS V) (s ε : ℝ) (e0 : 0 < ε) :
    ∃ δ > 0, ∀ M2 : ℝ, 0 < M2 → M2 < δ → ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (k : (Fin 5 → ℂ) → K) (w : TestFn → K)
      (U : Matrix (Fin 5) (Fin 5) ℝ → K →L[ℂ] K) (q : C(S4, ℝ) → K), Particle .dS (dSW M2 r) 0 (sphereM M2 r) k w U q →
        |‖k V‖ ^ 2 - 3 * r / (8 * Real.pi ^ 2 * M2) - r * (W0 (formC .dS V (bar V))).re| < ε ∧ |‖U (Th.time Λ s) (k V) - k V‖ ^ 2 - Th.spread r Λ V s| < ε := by
  have n1 := near (nrm_lim r hV) e0
  have n2 := spread_near r l hV s e0
  rcases n1 with ⟨δ, d0, H⟩
  rcases n2 with ⟨δ', d0', H'⟩
  refine ⟨min δ δ', lt_min d0 d0', fun M2 h0 h1 K _ _ _ k w U q P => ⟨?_, ?_⟩⟩
  · rw [Th.nrm_sq P hV]
    exact H M2 h0 (lt_min_iff.1 h1).1
  · rw [Th.dif_sq P l hV s]
    exact H' M2 h0 (lt_min_iff.1 h1).2

/-- **The random walk.** -/
theorem massless_walk : MasslessWalk := by
  refine ⟨?_, walk_pos⟩
  intro r r0 Λ l V hV
  refine ⟨walk_near l hV, Th.spread_late r l hV, ?_⟩
  intro M2 h0 K _ _ _ k w U q P
  exact fix_mass h0 r0 P l V

lemma nearC {f : ℝ → ℂ} {a : ℂ} (h : Tendsto f (𝓝[>] 0) (𝓝 a)) {ε : ℝ} (e0 : 0 < ε) : ∃ δ > 0, ∀ m, 0 < m → m < δ → ‖f m - a‖ < ε := by
  obtain ⟨δ, d0, H⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (Metric.tendsto_nhds.1 h ε e0)
  exact ⟨δ, d0, fun m h0 h1 => by have := H ⟨h0, h1⟩; rwa [dist_eq_norm] at this⟩

/-- **The slow relaxation.** -/
theorem slow_relaxation : SlowRelaxation := by
  intro r r0 Λ l V Z hV hZ τ t0 ε e0
  have n1 := nearC (Th.corr_ou r l hV hZ t0) e0
  have n2 := near (Th.spread_ou r l hV t0) e0
  rcases n1 with ⟨δ, d0, H⟩
  rcases n2 with ⟨δ', d0', H'⟩
  refine ⟨min δ δ', lt_min d0 d0', ?_⟩
  intro M2 h0 h1 K _ _ _ k w U q P
  have b := lt_min_iff.1 h1
  have i := Th.time_isom l (τ / M2)
  constructor
  · rw [(P.U_k _ Z i hZ).2, P.k_inner _ _ hV (P.U_k _ Z i hZ).1, dSW_eq]
    exact H M2 h0 b.1
  · rw [Th.dif_sq P l hV (τ / M2)]
    exact H' M2 h0 b.2

end RealTime.DsM
