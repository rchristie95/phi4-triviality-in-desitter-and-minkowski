import RealTime.GapSign

/-!
# The reflection inequality for continuum limits: the theorems
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal CompactlySupported

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Dom FlatTriviality
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm)
open DSTriviality.Phi4 (Cfg)

section main
variable {ρ ρ' : Measure ℝ} (M : Mod ρ ρ') (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (kl : Le K) (hK : ∀ J x y, 0 ≤ J → HS x → HS y → K J (-2) x y = fl J.toNNReal x y)

include g kl in
/-- The covariance converges to that of the limit in law. -/
lemma half_mom {J : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : Seq ρ K J (fun _ => -2) L μ σ) {f h : Test} (hf : In f) (hh : In h) {ν : ProbabilityMeasure (Fin 2 → ℝ)}
    (lim : ∀ F : BoundedContinuousFunction (Fin 2 → ℝ) ℂ, Tendsto (fun n => ∫ φ, F ![T (μ n) (L n) f φ, T (μ n) (L n) h φ] ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂(ν : Measure (Fin 2 → ℝ))))) :
    Integrable (fun x => x 0 * x 1) (ν : Measure (Fin 2 → ℝ)) ∧
    Tendsto (fun n => ∫ φ, T (μ n) (L n) f φ * T (μ n) (L n) h φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (∫ x, x 0 * x 1 ∂(ν : Measure (Fin 2 → ℝ)))) := by
  have s' := seq_fixH g s
  -- the combination `f + e h`
  have one : ∀ e : ℝ, Integrable (fun x => (x 0 + e * x 1) ^ 2) (ν : Measure (Fin 2 → ℝ)) ∧
      Tendsto (fun n => ∫ φ, (T (μ n) (L n) f φ + e * T (μ n) (L n) h φ) ^ 2 ∂(σ n : Measure Cfg)) atTop (𝓝 (∫ x, (x 0 + e * x 1) ^ 2 ∂(ν : Measure (Fin 2 → ℝ)))) := fun e => by
    have Fd : ∀ y, (f + e • h : Test) y ≠ 0 → 0 < y 3 := fun y hy => by
      by_cases k : f y = 0
      · have : h y ≠ 0 := fun k' => hy (by change f y + e * h y = 0; rw [k, k']; ring)
        exact hh (subset_tsupport _ this)
      · exact hf (subset_tsupport _ k)
    obtain ⟨⟨C, hC⟩, b⟩ := near_core kl s' (F := (f + e • h : Test)) (f + e • h : Test).continuous (f + e • h : Test).hasCompactSupport fun L hL x hx => by
      have p := Fd _ hx
      have l : (0 : ℝ) < L := by exact_mod_cast hL
      have : (0 : ℝ) < x 3 := by rwa [lt_div_iff₀ l, zero_mul] at p
      exact_mod_cast this
    have TS : ∀ᶠ n in atTop, ∀ φ : Site → ℝ, TT (Sig (μ n) (L n)) (L n) (f + e • h : Test) φ = T (μ n) (L n) f φ + e * T (μ n) (L n) h φ := by
      filter_upwards [s.scale.eventually_gt_atTop 0] with n hn φ
      have := TT_sum (F := fun i : Fin 2 => ((![f, h] i : Test) : (Fin 4 → ℝ) → ℝ)) (fun i => (![f, h] i).hasCompactSupport) hn (Sig (μ n) (L n)) ![1, e] φ
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at this
      exact this
    have key := mom_lim (X := fun n φ => ![T (μ n) (L n) f φ, T (μ n) (L n) h φ]) lim ![1, e] (V := fun n => ∫ φ, TT (Sig (μ n) (L n)) (L n) (f + e • h : Test) φ ^ 2 ∂(σ n : Measure Cfg)) (C := C)
      (hC.mono fun n h => ⟨integral_nonneg fun _ => sq_nonneg _, h⟩) fun u => (b u).congr' (by
        filter_upwards [TS] with n hn
        simp only [hn, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at key
    exact ⟨key.1, key.2.congr' (by filter_upwards [TS] with n hn; simp only [hn])⟩
  obtain ⟨i1, l1⟩ := one 1
  obtain ⟨i2, l2⟩ := one (-1)
  have e : ∀ a b : ℝ, a * b = 1 / 4 * ((a + 1 * b) ^ 2 - (a + -1 * b) ^ 2) := fun a b => by ring
  refine ⟨((i1.sub i2).const_mul (1 / 4)).congr (ae_of_all _ fun x => (e (x 0) (x 1)).symm), ?_⟩
  have e1 : ∫ x : Fin 2 → ℝ, x 0 * x 1 ∂(ν : Measure (Fin 2 → ℝ)) = 1 / 4 * (∫ x : Fin 2 → ℝ, (x 0 + 1 * x 1) ^ 2 ∂(ν : Measure (Fin 2 → ℝ)) - ∫ x : Fin 2 → ℝ, (x 0 + -1 * x 1) ^ 2 ∂(ν : Measure (Fin 2 → ℝ))) := by
    rw [← integral_sub i1 i2, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => e (x 0) (x 1))
  rw [e1]
  refine ((l1.sub l2).const_mul (1 / 4)).congr' ?_
  filter_upwards [s.scale.eventually_gt_atTop 0] with n hn
  -- integrability in the lattice model
  obtain ⟨B, hB⟩ := g.bdd (J n).toNNReal
  have lσ := lim_half g (s.ads n)
  have I : ∀ e : ℝ, Integrable (fun φ : Cfg => (T (μ n) (L n) f φ + e * T (μ n) (L n) h φ) ^ 2) (σ n : Measure Cfg) := fun e => by
    obtain ⟨t, w, h1⟩ := TT_meas (f + e • h : Test).hasCompactSupport hn (Sig (μ n) (L n))
    have := lim_int g.nice (kl _ _ (s.crit n).1.le (le_refl (-2 : ℝ))) hB lσ ((lin_loc t w).pow 2)
    rw [← h1] at this
    refine this.congr (ae_of_all _ fun φ => ?_)
    have := TT_sum (F := fun i : Fin 2 => ((![f, h] i : Test) : (Fin 4 → ℝ) → ℝ)) (fun i => (![f, h] i).hasCompactSupport) hn (Sig (μ n) (L n)) ![1, e] φ
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at this
    exact congrArg (· ^ 2) this
  rw [← integral_sub (I 1) (I (-1)), ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => (e _ _).symm)

include M g g2 kl hK in
theorem refl_cont : ReflCont ρ K := fun J hJ L hL μ σ hμ hσ => by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually_ge_atTop 2)
  obtain ⟨ns, C, mono, eu, lim, -⟩ := cov_lim (S := fun n => GJ ρ' (J (n + N)).toNNReal) (fun n => M.pd _ (Real.toNNReal_pos.2 (hJ _).1) (M.le _ (hJ _))) (L := fun n => L (n + N))
    (fun n => hN _ (Nat.le_add_left _ _)) (hL.comp (tendsto_add_atTop_nat N))
  have m : StrictMono fun n => ns n + N := fun a b h => Nat.add_lt_add_right (mono h) N
  refine ⟨fun n => ns n + N, C, m, eu, fun O h f g => ?_, fun f => ?_, fun f h hf hh => ⟨?_, fun ms hms ν lν => ?_⟩⟩
  · have a := (cov_asym M hJ hL f g O h).comp m.tendsto_atTop
    exact sub_eq_zero.1 (tendsto_nhds_unique ((lim _ _).sub (lim f g)) a)
  · have a := (M.char J L μ hJ hL hμ f).comp m.tendsto_atTop
    have b : Tendsto (fun n => (Real.exp (-(Flat.cov (GJ ρ' (J (ns n + N)).toNNReal) (L (ns n + N)) f f) / 2) : ℂ)) atTop (𝓝 (Real.exp (-(C f f) / 2) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((lim f f).neg.div_const 2))
    have c := a.add b
    rw [zero_add] at c
    exact c.congr fun n => by simp only [Function.comp]; ring
  · have s : Seq ρ K (fun n => J (ns n + N)) (fun _ => -2) (fun n => L (ns n + N)) (fun n => μ (ns n + N)) fun n => σ (ns n + N) :=
      ⟨fun n => hJ _, fun _ => le_rfl, hL.comp m.tendsto_atTop, fun n => hμ _, fun n => hσ _⟩
    obtain ⟨ms, ν, h1, h2⟩ := (ads_exist g kl).2 _ _ _ _ _ s 2 ![up3 f, up3 h] fun i => by fin_cases i; exacts [up3_in hf, up3_in hh]
    refine ⟨ms, h1, ν, fun F => (h2 F).congr fun n => ?_⟩
    refine congrArg (fun G : Cfg → ℂ => ∫ φ, G φ ∂(σ (ns (ms n) + N) : Measure Cfg)) (funext fun φ => congrArg F (funext fun i => ?_))
    fin_cases i
    · exact TA_up3 hf _ _ _
    · exact TA_up3 hh _ _ _
  · have m' := m.comp hms
    have s : Seq ρ K (fun n => J (ns (ms n) + N)) (fun _ => -2) (fun n => L (ns (ms n) + N)) (fun n => μ (ns (ms n) + N)) fun n => σ (ns (ms n) + N) :=
      ⟨fun n => hJ _, fun _ => le_rfl, hL.comp m'.tendsto_atTop, fun n => hμ _, fun n => hσ _⟩
    obtain ⟨i, l⟩ := half_mom g kl s hf hh lν
    have l1 := (lim f h).comp hms.tendsto_atTop
    have L2 : ∀ n, 1 ≤ L (ns (ms n) + N) := fun n => by have := hN (ns (ms n) + N) (Nat.le_add_left _ _); omega
    refine ⟨i, ?_, fun pf ph => ?_⟩
    · exact le_of_tendsto_of_tendsto' (l.sub l1).abs ((lim (absT f) ((absT h).comp thR)).comp hms.tendsto_atTop) fun n =>
        half_sign M g g2 kl hK (hJ _) (hμ _) (hσ _) (L2 n) hf hh
    · have B := fun n => half_pos g g2 hK (hJ (ns (ms n) + N)) (hμ _) (hσ _) (L2 n) pf ph
      have l2 := (lim f (h.comp thR)).comp hms.tendsto_atTop
      exact ⟨le_of_tendsto_of_tendsto' (l1.sub l2) l fun n => (B n).1, le_of_tendsto_of_tendsto' l l1 fun n => (B n).2⟩

include M g g2 hK in
theorem refl_crit_pos {J : ℝ} (hJ : Critical ρ J) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) (cr : Slow ρ J a) {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hσ : ∀ n, AdsState ρ (K J (-2)) (σ n))
    {f h : Test} (hf : PosIn f) (hh : PosIn h) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ n in atTop,
    massless f h - massless f (h.comp thR) - ε ≤ (zeta ρ J (a n))⁻¹ * ∫ φ, chi J (a n) f φ * chi J (a n) h φ ∂(σ n : Measure (Site → ℝ)) ∧
      (zeta ρ J (a n))⁻¹ * ∫ φ, chi J (a n) f φ * chi J (a n) h φ ∂(σ n : Measure (Site → ℝ)) ≤ massless f h + ε := by
  classical
  have J0 : 0 < J := hJ.1.1
  obtain ⟨-, -, D, -⟩ := critA_of M J hJ a ap a0 cr
  have D1 := D f h
  have D2 := D f (h.comp thR)
  have z0 : ∀ᶠ n in atTop, 0 < zeta ρ J (a n) := by
    have T := (transform_of M).2 J hJ
    filter_upwards [a0.eventually_lt_const Real.pi_pos] with n hn using T.2.2.2.2.2.2.1 _ (ap n) hn
  have N := g.nice
  obtain ⟨B, hB⟩ := g.bdd J.toNNReal
  -- one scale
  have one : ∀ n, a n ^ 8 * ∑' x : Site, ∑' y : Site, f (fun i => a n * x i) * h (fun i => a n * y i) * (J * twoPt ρ J (x - y) / a n ^ 2)
        - a n ^ 8 * ∑' x : Site, ∑' y : Site, f (fun i => a n * x i) * (h.comp thR) (fun i => a n * y i) * (J * twoPt ρ J (x - y) / a n ^ 2) ≤ ∫ φ, chi J (a n) f φ * chi J (a n) h φ ∂(σ n : Measure Cfg) ∧
      ∫ φ, chi J (a n) f φ * chi J (a n) h φ ∂(σ n : Measure Cfg) ≤ a n ^ 8 * ∑' x : Site, ∑' y : Site, f (fun i => a n * x i) * h (fun i => a n * y i) * (J * twoPt ρ J (x - y) / a n ^ 2) := fun n => by
    set b := a n with hb
    have b0 : 0 < b := ap n
    obtain ⟨R1, h1⟩ := supp_cube f.hasCompactSupport
    obtain ⟨R2, h2⟩ := supp_cube h.hasCompactSupport
    set m := ⌈(max R1 R2 : ℕ) / b⌉₊ with hm
    have out : ∀ {R : ℕ} {q : Test}, R ≤ max R1 R2 → (∀ y, q y ≠ 0 → ∀ i, |y i| ≤ R) → ∀ x : Site, x ∉ zb m → q (fun i => b * x i) = 0 := fun {R q} hR hq x hx => by
      by_contra k
      refine hx (mem_zb.2 (nrm_le.2 fun i => ?_))
      have t := (hq _ k i).trans (show (R : ℝ) ≤ (max R1 R2 : ℕ) by exact_mod_cast hR)
      rw [abs_mul, abs_of_pos b0, ← le_div_iff₀' b0] at t
      have t := t.trans (Nat.le_ceil _)
      have t' : |x i| ≤ (m : ℤ) := by exact_mod_cast t
      rw [Int.abs_eq_natAbs] at t'
      exact_mod_cast t'
    have o1 := out (le_max_left _ _) h1
    have o2 := out (le_max_right _ _) h2
    have pos : ∀ {q : Test}, PosIn q → ∀ x : Site, q (fun i => b * x i) ≠ 0 → HS x := fun {q} hq x hx => by
      have : 0 < b * (x 3 : ℝ) := hq.2 (subset_tsupport _ hx)
      have := pos_of_mul_pos_right this b0.le
      exact_mod_cast this
    set s : Finset Z4 := {x ∈ zb m | HS x} with hs
    have sf : ∀ {q : Test}, PosIn q → (∀ x : Site, x ∉ zb m → q (fun i => b * x i) = 0) → ∀ x ∉ s, q (fun i => b * x i) = 0 := fun {q} hq o x hx => by
      by_contra k
      exact hx (Finset.mem_filter.2 ⟨by_contra fun q => k (o x q), pos hq x k⟩)
    have c : ∀ {q : Test}, PosIn q → (∀ x : Site, x ∉ zb m → q (fun i => b * x i) = 0) → chi J b q = lin s fun x => √J * b ^ 3 * q fun i => b * x i := fun {q} hq o => by
      ext φ
      unfold chi lin
      rw [tsum_eq_sum (s := s) fun x hx => by rw [sf hq o x hx, zero_mul], Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have key := half_two2 N (g2.fin _) hB g2.refl (fun x y hx hy => hK J x y J0.le hx hy) (lim_half g (hσ n)) (s := s) (fun x hx => (Finset.mem_filter.1 hx).2)
      (w := fun x => √J * b ^ 3 * f fun i => b * x i) (v := fun x => √J * b ^ 3 * h fun i => b * x i) (fun x => mul_nonneg (by positivity) (hf.1 _)) fun x => mul_nonneg (by positivity) (hh.1 _)
    rw [← c hf o1, ← c hh o2] at key
    have al : ∀ u v S : ℝ, √J * b ^ 3 * u * (√J * b ^ 3 * v) * S = b ^ 8 * (u * v * (J * S / b ^ 2)) := fun u v S => by
      have : √J * √J = J := Real.mul_self_sqrt J0.le
      field_simp
      linear_combination u * v * S * this
    have tp : ∀ v, twoPt ρ J v = GJ ρ' J.toNNReal v := fun v => congrFun (M.tp J0.le) v
    have e1 : b ^ 8 * ∑' x : Site, ∑' y : Site, f (fun i => b * x i) * h (fun i => b * y i) * (J * twoPt ρ J (x - y) / b ^ 2)
        = ∑ x ∈ s, ∑ y ∈ s, √J * b ^ 3 * f (fun i => b * x i) * (√J * b ^ 3 * h fun i => b * y i) * GJ ρ' J.toNNReal (x - y) := by
      rw [tsum_eq_sum (s := s) fun x hx => by simp [sf hf o1 x hx], Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [tsum_eq_sum (s := s) fun y hy => by simp [sf hh o2 y hy], Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [al, tp]
    have tr : ∀ y : Site, (h.comp thR) (fun i => b * y i) = h fun i => b * flp y i := fun y => by
      change h (thR _) = _
      refine congrArg h (funext fun i => ?_)
      change th (fun i => b * (y i : ℝ)) i = _
      rw [th_app]; unfold flp
      by_cases k : i = 3
      · subst k; simp
      · simp [k]
    have e2 : b ^ 8 * ∑' x : Site, ∑' y : Site, f (fun i => b * x i) * (h.comp thR) (fun i => b * y i) * (J * twoPt ρ J (x - y) / b ^ 2)
        = ∑ x ∈ s, ∑ y ∈ s, √J * b ^ 3 * f (fun i => b * x i) * (√J * b ^ 3 * h fun i => b * y i) * GJ ρ' J.toNNReal (x - flp y) := by
      rw [tsum_eq_sum (s := s) fun x hx => by simp [sf hf o1 x hx], Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      let E : Site ≃ Site := ⟨flp, flp, flp_flp, flp_flp⟩
      rw [← E.tsum_eq, tsum_eq_sum (s := s) fun y hy => by
        rw [tr]; change _ * h (fun i => b * flp (flp y) i) * _ = 0
        rw [flp_flp, sf hh o2 y hy, mul_zero, zero_mul], Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [al, tr, tp]
      change b ^ 8 * (f _ * h (fun i => b * flp (flp y) i) * (J * GJ ρ' J.toNNReal (x - flp y) / b ^ 2)) = _
      rw [flp_flp]
    rw [e1, e2]
    exact key
  filter_upwards [z0, D1.eventually_lt_const (show massless f h < massless f h + ε by linarith), (D1.sub D2).eventually_const_lt (show massless f h - massless f (h.comp thR) - ε < massless f h - massless f (h.comp thR) by linarith)] with n zn q1 q2
  obtain ⟨k1, k2⟩ := one n
  have i0 := (inv_pos.2 zn).le
  constructor
  · refine q2.le.trans ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left k1 i0
  · exact (mul_le_mul_of_nonneg_left k2 i0).trans q1.le

include M g g2 kl hK in
theorem refl_crit : ReflCrit ρ K := fun J hJ a ap a0 cr σ hσ f h hf hh ε ε0 => by
  have e0 : 0 < ε / 12 := by linarith
  have P := posT_in hf
  have P' := posT_in (neg_in hf)
  have Q := posT_in hh
  have Q' := posT_in (neg_in hh)
  have pos := fun (pf : PosIn f) (ph : PosIn h) => refl_crit_pos M g g2 hK hJ ap a0 cr hσ pf ph ε0
  have all : ∀ᶠ n in atTop, PosIn f → PosIn h → massless f h - massless f (h.comp thR) - ε ≤ (zeta ρ J (a n))⁻¹ * ∫ φ, chi J (a n) f φ * chi J (a n) h φ ∂(σ n : Measure (Site → ℝ)) ∧
      (zeta ρ J (a n))⁻¹ * ∫ φ, chi J (a n) f φ * chi J (a n) h φ ∂(σ n : Measure (Site → ℝ)) ≤ massless f h + ε := by
    by_cases pf : PosIn f
    · by_cases ph : PosIn h
      · exact (pos pf ph).mono fun n k _ _ => k
      · exact Eventually.of_forall fun n _ k => absurd k ph
    · exact Eventually.of_forall fun n k _ => absurd k pf
  filter_upwards [all, refl_crit_pos M g g2 hK hJ ap a0 cr hσ P Q e0, refl_crit_pos M g g2 hK hJ ap a0 cr hσ P Q' e0, refl_crit_pos M g g2 hK hJ ap a0 cr hσ P' Q e0,
    refl_crit_pos M g g2 hK hJ ap a0 cr hσ P' Q' e0] with n h0 h1 h2 h3 h4
  refine ⟨?_, h0⟩
  have := sign_bound ((chi_bil g kl hJ.1.1.le (ap n) (hσ n)).smul (zeta ρ J (a n))⁻¹) massless_bil massless_bil.refl e0.le f h ⟨h1, h2, h3, h4⟩
  linarith

end main

end RealTime.Gap
