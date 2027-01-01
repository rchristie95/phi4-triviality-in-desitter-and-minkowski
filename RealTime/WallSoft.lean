import RealTime.WallSmall
import RealTime.SoftStatement

/-!
# The hypothesis `Soft.HalfUpper` implies `UpperSmall`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open FlatTriviality RealTime.AdsT DSTriviality DSTriviality.Flat DSTriviality.Dom RealTime.Gap
open DSTriviality.Current (Z4)
open DSTriviality.Phi4 (Cfg)

namespace RealTime.Wall

/-- The Dirichlet Green function and `green2`. -/
lemma form_dir {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) : Soft.form Soft.greenDir (WW hf) (WW hh) = covA green2 f h := by
  unfold Soft.form covA
  refine integral_congr_ae ?_
  filter_upwards [diag_null] with z ne
  change ww f z.1 * ww h z.2 * Soft.greenDir z.1 z.2 = dens green2 f h z
  by_cases k : f z.1 = 0 ∨ h z.2 = 0
  · rcases k with k | k <;> simp [ww, dens, k]
  obtain ⟨k1, k2⟩ := not_or.1 k
  have x0 : 0 < z.1 3 := hf.2.2 (subset_tsupport _ k1)
  have y0 : 0 < z.2 3 := hh.2.2 (subset_tsupport _ k2)
  have s0 : 0 < ∑ i, (z.1 i - z.2 i) ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by have := sub_ne_zero.2 hi; positivity⟩
  have e : ∑ i, (z.1 i - Soft.refl3 z.2 i) ^ 2 = ∑ i, (z.1 i - z.2 i) ^ 2 + 4 * z.1 3 * z.2 3 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [Soft.refl3]; ring
  unfold Soft.greenDir Soft.greenFlat dens green2 coshD ww
  rw [e]
  have pi0 := Real.pi_pos
  generalize ∑ i, (z.1 i - z.2 i) ^ 2 = s at *
  generalize z.1 3 = x at *
  generalize z.2 3 = y at *
  have q : (1 + s / (2 * x * y)) ^ 2 - 1 = s * (s + 4 * x * y) / (4 * x ^ 2 * y ^ 2) := by field_simp; ring
  rw [q]
  have : 0 < s + 4 * x * y := by positivity
  field_simp
  ring

lemma aver_chi (a : ℝ) (f : Test) (φ : Site → ℝ) : Soft.aver a f φ = chi 1 a f φ := by unfold Soft.aver chi; rw [Real.sqrt_one, one_mul]

section main
variable {ρ ρ' : Measure ℝ} (M : Mod ρ ρ') (g : Good ρ ρ') (g2 : Good2 ρ ρ')
include M g g2

/-- The two-point function of the smeared fields on the whole lattice. -/
lemma flat_mom {J : ℝ} (J0 : 0 < J) {μ : ProbabilityMeasure (Site → ℝ)} (hμ : State ρ J μ) {b : ℝ} (b0 : 0 < b) (f h : Test) :
    ∫ φ, chi J b f φ * chi J b h φ ∂(μ : Measure Cfg) = b ^ 8 * ∑' x : Site, ∑' y : Site, f (fun i => b * x i) * h (fun i => b * y i) * (J * twoPt ρ J (x - y) / b ^ 2) := by
  classical
  obtain ⟨B, hB⟩ := g.bdd J.toNNReal
  obtain ⟨s1, h1⟩ := fin_scale b0 f
  obtain ⟨s2, h2⟩ := fin_scale b0 h
  set s := s1 ∪ s2
  have o1 : ∀ x ∉ s, f (fun i => b * x i) = 0 := fun x hx => h1 x fun k => hx (Finset.mem_union_left _ k)
  have o2 : ∀ x ∉ s, h (fun i => b * x i) = 0 := fun x hx => h2 x fun k => hx (Finset.mem_union_right _ k)
  have c : ∀ {q : Test}, (∀ x ∉ s, q (fun i => b * x i) = 0) → chi J b q = lin s fun x => √J * b ^ 3 * q fun i => b * x i := fun {q} o => by
    ext φ
    unfold chi lin
    rw [tsum_eq_sum (s := s) fun x hx => by rw [o x hx, zero_mul], Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [c o1, c o2, flat_two2 g.nice (g2.fin _) hB (lim_flat g J0.le hμ), tsum_eq_sum (s := s) fun x hx => by simp [o1 x hx], Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tsum_eq_sum (s := s) fun y hy => by simp [o2 y hy], Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show twoPt ρ J (x - y) = GJ ρ' J.toNNReal (x - y) from congrFun (M.tp J0.le) _]
  have : √J * √J = J := Real.mul_self_sqrt J0.le
  generalize f _ = u
  generalize h _ = v
  generalize GJ ρ' J.toNNReal (x - y) = S
  field_simp
  linear_combination u * v * S * this

end main

/-- The field strength in `FlatLimit` is the limit of `ζ`. -/
theorem strength {l b : ℝ} (hl : 0 < l) (c1 : Critical (phiSpin l b) 1) {r r' : ℝ} (r0 : 0 < r) (z : Tendsto (Gap.zeta (phiSpin l b) 1) (𝓝[>] 0) (𝓝 r)) (F : Soft.FlatLimit (4 * l) b r') : r' = r := by
  have M := mod_phi hl b
  have e4 : 4 * l / 4 = l := by ring
  set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ap : ∀ n, 0 < a n := fun n => by simp only [a]; positivity
  have a0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have zl : Tendsto (fun n => Gap.zeta (phiSpin l b) 1 (a n)) atTop (𝓝 r) := z.comp (tendsto_nhdsWithin_iff.2 ⟨a0, Eventually.of_forall ap⟩)
  have cr := (phi_critScales hl b 1 c1).2 r r0 z a ap a0
  obtain ⟨μ, hμ⟩ := M.ex2
  rw [← (M.crit 1).1 c1] at hμ
  obtain ⟨f, f0, -, fn⟩ := exists_pos
  obtain ⟨c, c0, hc, -⟩ := lower_of (C := two) (fun _ _ _ _ => le_rfl) f f f0 f0 fn fn
  set h : HTest := slide (tvec 0) f
  have h0 : ∀ y, 0 ≤ h.1 y := fun y => by rw [slide_val]; exact f0 _
  have m0 : massless (WW (inside f)) (WW (inside h)) ≠ 0 := by
    have p1 : 0 < two f h := lt_of_lt_of_le (by positivity) (hc 0)
    have p2 : covA green2 f.1 h.1 = unit * two f h := covA_eq _ _ _
    rw [covA_two (inside f) (inside h)] at p2
    have p3 : 0 ≤ massless (WW (inside f)) ((WW (inside h)).comp thR) := integral_nonneg fun z => mul_nonneg (mul_nonneg ((WW_pos (inside f) f0).1 _) ((WW_pos (inside h) h0).1 _)) (by positivity)
    have := mul_pos unit_pos p1
    exact (by linarith : 0 < massless (WW (inside f)) (WW (inside h))).ne'
  have t1 := F a (fun _ => μ) ap a0 (fun _ => by rw [e4]; exact hμ) (WW (inside f)) (WW (inside h)) (WW (inside f)).continuous (WW (inside f)).hasCompactSupport (WW (inside h)).continuous (WW (inside h)).hasCompactSupport
  have t2 := zl.mul ((critA_of M 1 c1 a ap a0 cr).2.2.1 (WW (inside f)) (WW (inside h)))
  have t3 := tendsto_nhds_unique (t1.congr' ?_) t2
  · exact mul_right_cancel₀ m0 t3
  · filter_upwards [zl.eventually_const_lt r0] with n hn
    simp only [aver_chi]
    rw [flat_mom M (good_phi hl b) (good2_phi hl b) one_pos hμ (ap n), mul_inv_cancel_left₀ hn.ne']

/-- **The upper bound in the form of `SoftStatement.lean` gives the hypothesis used here.** -/
theorem upper_of_soft (H : Soft.HalfUpper) : UpperSmall := by
  obtain ⟨g₀, C, g0, H⟩ := H
  obtain ⟨l₀, l0, C', S⟩ := Scale.no_exceptional_scales
  refine ⟨min l₀ (g₀ / 8), lt_min l0 (by positivity), fun l hl le b c1 r z a ap a0 σ hσ f h hf hh f0 h0 ε ε0 => ?_⟩
  have e4 : 4 * l / 4 = l := by ring
  obtain ⟨r₁, r1, -, -, A⟩ := (S l hl (le.trans (min_le_left _ _))).2 b c1
  have er : r₁ = r := tendsto_nhds_unique (zeta_tend (phi_transform hl b) c1 A.zeta) z
  subst er
  obtain ⟨r', -, -, F, U⟩ := H (4 * l) (by positivity) (by have := le.trans (min_le_right _ _); linarith) b (by rw [e4]; exact c1)
  have := strength hl c1 r1 z F
  subst this
  filter_upwards [U a σ ap a0 (fun n => by rw [e4]; exact hσ n) (WW hf) (WW hh) ⟨(WW hf).continuous, (WW hf).hasCompactSupport, WW_in hf⟩ ⟨(WW hh).continuous, (WW hh).hasCompactSupport, WW_in hh⟩ (WW_pos hf f0).1 (WW_pos hh h0).1 ε ε0] with n hn
  simp only [aver_chi] at hn
  rw [form_dir hf hh] at hn
  rw [inv_one, one_mul]
  simp only [chiH_eq hf (ap n), chiH_eq hh (ap n)]
  exact hn

/-- **The conditional theorem**, with the upper bound of `SoftStatement.lean` as the hypothesis. -/
theorem wall_free_of_soft (H : Soft.HalfUpper) : WallFree := wall_free_of_upper (upper_of_soft H)

end RealTime.Wall
