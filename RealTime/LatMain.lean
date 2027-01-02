import RealTime.LatWord
import RealTime.LatSpace
import RealTime.ScaleMain

/-!
# Real-time dynamics of the lattice models, and its limit: theorems

Each theorem is a definition of `LatStatement.lean`, for Ising spins or for `φ⁴` spins with any `l > 0` and any real `b`.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Flat

/-! ### The lattice theory -/

/-- **The quantum theory of the Ising model on `ℤ⁴`**, at every coupling `J ≥ 0`. -/
theorem ising_theory : LatticeTheory isingSpin := lattice_theory good_ising
/-- **The quantum theory of the `φ⁴` model on `ℤ⁴`**, at every coupling `J ≥ 0`. -/
theorem phi_theory {l : ℝ} (hl : 0 < l) (b : ℝ) : LatticeTheory (phiSpin l b) := lattice_theory (good_phi hl b)

/-! ### The limit -/

theorem crit_real {ρ ρ' : Measure ℝ} (G : Good ρ ρ') (M : Gap.Mod ρ ρ') : CritRealTime ρ := by
  refine ⟨M.ex, fun J hJ => ⟨?_, ?_⟩⟩
  · obtain rfl := (M.crit J).1 hJ
    exact M.ex2
  · obtain ⟨E, hE, h⟩ := good_scales (Gap.transform_of M) (Gap.critScales_of M) hJ
    exact ⟨E, hE, fun a ap a0 av => lattice_limit G M hJ ap a0 (h a ap a0 av).1 (h a ap a0 av).2⟩

/-- **Real-time correlation functions of the critical Ising model converge to those of the free massless field on Minkowski space**, along most scales. -/
theorem ising_real_time : CritRealTime isingSpin := crit_real good_ising Gap.mod_ising
/-- **Real-time correlation functions of the critical `φ⁴` models converge to those of the free massless field on Minkowski space**, along most scales. -/
theorem phi_real_time {l : ℝ} (hl : 0 < l) (b : ℝ) : CritRealTime (phiSpin l b) := crit_real (good_phi hl b) (Gap.mod_phi hl b)

/-- The two functions `ζ` of the library agree in the limit. -/
theorem zeta_lim {ρ : Measure ℝ} (T : Gap.Transform ρ) (c1 : Critical ρ 1) {r : ℝ} (Z : Scale.ZetaLimit ρ r) : Tendsto (Gap.zeta ρ 1) (𝓝[>] 0) (𝓝 r) := by
  obtain ⟨tp, -, lim, -⟩ := T.2 1 c1
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε ε0 => ?_
  obtain ⟨k₀, k0, H⟩ := Z (ε / 2) (half_pos ε0)
  refine ⟨min k₀ 1, lt_min k0 one_pos, fun {k} hk hd => ?_⟩
  have kp : 0 < k := hk
  rw [Real.dist_eq, sub_zero, abs_of_pos kp] at hd
  obtain ⟨δ, d0, d1, h⟩ := H k kp (hd.le.trans (min_le_left _ _))
  have pi3 := Real.pi_gt_three
  have k1 := hd.trans_le (min_le_right _ _)
  have l := lim ![k, 0, 0, 0] (fun e => kp.ne' (by simpa using congrFun e 0)) fun i => by
    fin_cases i <;> simp <;> [(rw [abs_of_pos kp]; linarith); linarith; linarith; linarith]
  have cs : 4 * Real.sin (k / 2) ^ 2 = 2 * (1 - Real.cos k) := by
    have c := Real.cos_sq (k / 2)
    have d := Real.sin_sq_add_cos_sq (k / 2)
    rw [show 2 * (k / 2) = k by ring] at c; linarith
  have l2 := (((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] (1 : ℝ)) (𝓝 1)).mul_const (2 * (1 - Real.cos k))).mul l)
  have e1 : 1 * (2 * (1 - Real.cos k)) * Gap.critHat ρ 1 ![k, 0, 0, 0] = Gap.zeta ρ 1 k := by unfold Gap.zeta; rw [cs]; ring
  rw [e1] at l2
  have b : ∀ᶠ J' in 𝓝[<] (1 : ℝ), |id J' * (2 * (1 - Real.cos k)) * Gap.transf (Gap.twoPt ρ J') ![k, 0, 0, 0] - r| ≤ ε / 2 := by
    filter_upwards [Ioo_mem_nhdsLT (show 1 - δ < 1 by linarith)] with J' hJ
    obtain ⟨g, hg, -, hz⟩ := h J' hJ.1 hJ.2
    have e : g = Gap.twoPt ρ J' := funext fun x => tendsto_nhds_unique (hg x) (tp J' (by linarith [hJ.1]) x)
    rw [e] at hz
    have tr : Gap.transf (Gap.twoPt ρ J') ![k, 0, 0, 0] = ∑' x : Site, Gap.twoPt ρ J' x * Real.cos (k * x 0) := by
      unfold Gap.transf
      refine tsum_congr fun x => ?_
      rw [show ∑ i, (![k, 0, 0, 0] : Fin 4 → ℝ) i * (x i : ℝ) = k * x 0 by rw [Fin.sum_univ_four]; simp]
    rw [tr]; exact hz
  have := le_of_tendsto (l2.sub_const r).abs b
  rw [Real.dist_eq]; linarith

/-- **No exceptional scales for small fixed `φ⁴` coupling.** -/
theorem small_real_time : SmallRealTime := by
  obtain ⟨l₀, l0, C, h⟩ := Scale.no_exceptional_scales
  refine ⟨l₀, l0, fun l lp ll => ⟨(h l lp ll).1, fun b hb => ?_⟩⟩
  obtain ⟨r, r0, -, r1, A⟩ := (h l lp ll).2 b hb
  have M := Gap.mod_phi lp b
  have z := zeta_lim (Gap.transform_of M) hb A.zeta
  refine ⟨?_, ⟨r, r0, r1, z⟩, fun a ap a0 => ?_⟩
  · have := M.ex2
    rwa [← (M.crit 1).1 hb] at this
  · obtain ⟨s, t⟩ := good_all (Gap.transform_of M) (Gap.critScales_of M) hb r0 z ap a0
    exact lattice_limit (good_phi lp b) M hb ap a0 s t

/-! ### The limit objects exist -/

/-- There are sequences of spacings that avoid a set of scales of density zero. -/
theorem scales_exist {E : Set ℕ} (hE : DensityZero E) : ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ ∀ n, Nat.log 2 ⌊1 / a n⌋₊ ∉ E := by
  choose i hi hi' using fun N => thin_out hE N
  refine ⟨fun n => (1 / 2) ^ i n, fun n => by positivity, ?_, fun n => ?_⟩
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_atTop_mono hi tendsto_id)
  · have : (1 : ℝ) / (1 / 2) ^ i n = ((2 ^ i n : ℕ) : ℝ) := by rw [one_div, one_div, inv_pow, inv_inv]; push_cast; rfl
    dsimp only
    rw [this, Nat.floor_natCast, Nat.log_pow one_lt_two]; exact hi' n

/-- The one-particle vector of the field at time zero exists, for every test function. -/
theorem sharp_exists (h : Test3) : ∃ ψ, IsSharp h ψ := by
  have M := Gap.mod_ising
  obtain ⟨J, hJ⟩ := M.ex
  obtain ⟨E, hE, sc⟩ := good_scales (Gap.transform_of M) (Gap.critScales_of M) hJ
  obtain ⟨a, ap, a0, av⟩ := scales_exist hE
  obtain ⟨s, t⟩ := sc a ap a0 av
  obtain rfl := (M.crit J).1 hJ
  obtain ⟨μ, hμ⟩ := M.ex2
  have L := lseq good_ising M ap a0 s t (fun _ => hμ)
  obtain ⟨ε₀, C, e0, hC⟩ := ten_bdd L h
  exact exists_sharp e0 hC

theorem limit_exists : LimitExists := by
  obtain ⟨k, w, U, E₁, O, G, i1, i2, i3, e, EE, Γ, Φ, F⟩ := minkowski_free
  choose ψ hψ using sharp_exists
  have Fk : Mink.Fock e := ⟨F.e_inner, F.e_dense⟩
  refine ⟨k, w, U, E₁, O, G, i1, i2, i3, e, EE, Γ, Φ, F, ψ, fun h => Mink.Wey e (Complex.I • ψ h), hψ, fun h φ => ?_⟩
  rw [Mink.Wey_e Fk, norm_smul, Complex.norm_I, one_mul]

end RealTime.Lat
