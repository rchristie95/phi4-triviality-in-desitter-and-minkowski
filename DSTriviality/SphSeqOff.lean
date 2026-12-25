module

public import DSTriviality.SphOffset
public import DSTriviality.SphSeq
public import DSTriviality.UnifSmall
public import DSTriviality.CritSeq

/-!
# Critical `φ⁴` models that change with the spacing: Gaussian limits in flat space and on the sphere

`phi_char_seq`: the characteristic functions of the smeared fields at the critical couplings of a sequence of models.  `phi_seq_S0`: (R) and `W/S² → 0` if `t S₀ ≤ τ`, with one `τ` for all models.
`phi_off_seq`: the averages on the sphere, as `phi_off` in `SphOffset.lean`.
-/

@[expose] public section

open MeasureTheory Finset Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Flat

open Current
open FlatTriviality (Test)
open Spin (gInf)
open GS (nphi nphi_law lieb_phi)

lemma nice_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) : Nice (nphi l mu) := ⟨nphi_law hl, lieb_phi hl mu, dcp_phi hl mu, fin_phi hl mu, bdd_phi hl mu⟩

/-- **(R) and `W/S² → 0` if `t S₀ ≤ τ`**, for sequences of critical `φ⁴` models, with one `τ` and one `Σ`. -/
theorem phi_seq_S0 : ∃ τ : ℝ, 0 < τ ∧ ∃ Sig : ℝ≥0, ∀ {l mu a : ℕ → ℝ} {t : ℕ → ℝ × ℝ}, (∀ n, 0 < l n) → Tendsto a atTop (𝓝 0) →
    (∀ᶠ n in atTop, 0 < a n ∧ 0 ≤ t n ∧ ENNReal.ofReal ((t n).1 + (t n).2) * SP (Jc (nphi (l n) (mu n))) (flat (Phi4.phG0 (l n) (mu n) (Jc (nphi (l n) (mu n))))) (a n) ≤ ENNReal.ofReal τ) →
    (∀ᶠ n in atTop, PhiR Sig (l n) (mu n) (a n) (t n)) ∧ Phi4.Triv l mu a t fun n => Jc (nphi (l n) (mu n)) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi_unif
  set M := cR c₄ with hM
  set τ : ℝ := 1 / (41472 * M + 1) with hτ
  have M0 : (0 : ℝ) ≤ M := M.2
  have τ0 : 0 < τ := by positivity
  have τ1 : τ ≤ 1 := by rw [hτ, div_le_one (by positivity)]; linarith
  have τM : 41472 * (M * τ) ≤ 1 := by rw [hτ, ← mul_assoc, mul_one_div, div_le_one (by positivity)]; linarith
  refine ⟨τ, τ0, 2 * M, fun {l mu a t} hl ha h => ?_⟩
  have R : ∀ᶠ n in atTop, PhiR (2 * M) (l n) (mu n) (a n) (t n) := by
    filter_upwards [h, ha.eventually_le_const zero_lt_one] with n hn a1
    obtain ⟨an, tn, hs⟩ := hn
    have G := F (hl n) (mu n)
    refine ⟨an, tn, fun x => ?_⟩
    rw [← Phi4.flat_fun (hl n)]
    refine resp_small (M := M) an a1 (add_nonneg tn.1 tn.2) (phG0_even (hl n) (mu n) _) (gInf_symm' _ _) (Phi4.phG_le (hl n) tn) (phG_added (hl n) (mu n) _ tn _)
      (fun x => resp_flat an a1 (G.pos h2) h4.le G.C3 G.C4 x) ?_ x
    calc _ ≤ 41472 * ((M : ℝ≥0∞) * ENNReal.ofReal τ) := by gcongr
      _ = ENNReal.ofReal (41472 * (M * τ)) := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul M0, ENNReal.ofReal_coe_nnreal]; simp
      _ ≤ 1 := ENNReal.ofReal_le_one.2 τM
  set k := 2000000 / c₂ with hk
  have k0 : 0 < k := by positivity
  have key : ∀ᶠ n in atTop, 0 < a n ∧ 0 ≤ (t n).1 + (t n).2 ∧ ((t n).1 + (t n).2) * a n ≤ k ∧ ((t n).1 + (t n).2) * (SP (Jc (nphi (l n) (mu n))) (flat (Phi4.phG0 (l n) (mu n) (Jc (nphi (l n) (mu n))))) (a n)).toReal ≤ 1 := by
    filter_upwards [h, ha.eventually_le_const zero_lt_one] with n hn a1
    obtain ⟨an, tn, hs⟩ := hn
    have sn : 0 ≤ (t n).1 + (t n).2 := add_nonneg tn.1 tn.2
    have hs := hs.trans (ENNReal.ofReal_le_one.2 τ1)
    have G := F (hl n) (mu n)
    have low := mul_le_mul_right (S0_low (J := Jc (nphi (l n) (mu n))) an a1 (G.pos h2) h2 G.C2) (ENNReal.ofReal ((t n).1 + (t n).2))
    refine ⟨an, sn, ?_, ?_⟩
    · have : ENNReal.ofReal (((t n).1 + (t n).2) * (c₂ * a n)) ≤ ENNReal.ofReal 2000000 := by
        rw [ENNReal.ofReal_mul sn]
        refine low.trans ?_
        rw [mul_left_comm]
        exact (mul_le_mul_right hs _).trans_eq (mul_one _)
      have := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 this
      rw [hk, le_div_iff₀ h2]; linarith
    · have := ENNReal.toReal_mono ENNReal.one_ne_top hs
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal sn, ENNReal.toReal_one] at this
  have lk : Tendsto (fun n => k * a n) atTop (𝓝 0) := by simpa using ha.const_mul k
  refine ⟨R, phi_seq_of h1 h2 h4 h6 F hl ha R ?_ ?_⟩
  · refine squeeze_zero' (key.mono fun n hn => mul_nonneg hn.2.1 (sq_nonneg _)) (key.mono fun n hn => ?_) lk
    calc ((t n).1 + (t n).2) * a n ^ 2 = (((t n).1 + (t n).2) * a n) * a n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hn.2.2.1 hn.1.le
  · refine squeeze_zero' (key.mono fun n _ => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) (key.mono fun n hn => ?_) lk
    obtain ⟨an, sn, e1, e2⟩ := hn
    calc _ = (((t n).1 + (t n).2) * a n) * a n * (((t n).1 + (t n).2) * (SP (Jc (nphi (l n) (mu n))) (flat (Phi4.phG0 (l n) (mu n) (Jc (nphi (l n) (mu n))))) (a n)).toReal) := by ring
      _ ≤ k * a n * 1 := mul_le_mul (mul_le_mul_of_nonneg_right e1 an.le) e2 (mul_nonneg sn ENNReal.toReal_nonneg) (by positivity)
      _ = _ := mul_one _

set_option maxHeartbeats 1000000 in
/-- The characteristic function of a smeared field at the critical couplings of a sequence of models, up to an error that tends to zero. -/
theorem phi_char_seq {l mu : ℕ → ℝ} (hl : ∀ n, 0 < l n) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {μ : ℕ → ProbabilityMeasure Phi4.Cfg}
    (hμ : ∀ n, Phi4.IsState (l n) (mu n) (Jc (nphi (l n) (mu n))) 0 1 (μ n)) (f : Test) :
    Tendsto (fun n => ∫ σ, Complex.exp (Complex.I * phT (μ n) (L n) f σ) ∂(μ n : Measure Phi4.Cfg) - (Real.exp (-(cov (GJ (nphi (l n) (mu n)) (Jc (nphi (l n) (mu n)))) (L n) f f) / 2) : ℂ)) atTop (𝓝 0) := by
  have cp := cSl_pos
  set J : ℕ → ℝ≥0 := fun n => Jc (nphi (l n) (mu n)) with hJ
  have J0 : ∀ n, 0 < J n := fun n => Jc_pos (nphi_law (hl n)) (lieb_phi (hl n) (mu n)) (fin_phi (hl n) (mu n)) (bdd_phi (hl n) (mu n))
  obtain ⟨t₀, p, Sig, Tr⟩ := phi_seq_small
  have la : Tendsto (fun n => 1 / (L n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL)
  have TT := (Tr (l := l) (mu := mu) (t := fun _ => 0) hl la ((hL.eventually_ge_atTop 1).mono fun n hn => ⟨one_div_pos.2 (by exact_mod_cast hn), le_rfl, by simpa using p.le⟩)).2
  obtain ⟨H, g, hg, ev⟩ := phi_to_vec (k := 1) (l := l) (mu := mu) (μ := μ) (J := J) hL hl J0 (by positivity) (fun n hn => phi_low (hl n) (J0 n) le_rfl (hμ n) hn) hμ
    (f := fun _ => f) (fun _ => f.continuous) fun _ => f.hasCompactSupport
  have G := Phi4.phi_gauss TT (Eventually.of_forall fun n => ph_state (1 / (L n : ℝ)) (hμ n)) (hg 0) 1
  refine G.congr' ?_
  filter_upwards [ev, hL.eventually_ge_atTop 1] with n hn l1
  have e : ∀ᵐ σ ∂(μ n : Measure Phi4.Cfg), Phi4.Phi (J n) (1 / (L n : ℝ)) (g 0 n) σ / √(Phi4.Sr (l n) (mu n) (J n) 0 (1 / (L n : ℝ))) = phT (μ n) (L n) f σ :=
    hn.mono fun σ h => (congrFun h 0).symm
  have T := phi_two (hl n) (J0 n) le_rfl (hμ n)
  have v := var_cov (P := (μ n : Measure Phi4.Cfg)) (X := fun σ x => σ x) l1 (sg_pos T) f (phi_sq (hl n) (hμ n))
  have v2 : ∫ σ, phT (μ n) (L n) f σ ^ 2 ∂(μ n : Measure Phi4.Cfg) = cov (GJ (nphi (l n) (mu n)) (J n)) (L n) f f := by
    rw [← v.2]; unfold phT phSig; rw [v.1]
  have w : (∫ σ, Phi4.Phi (J n) (1 / (L n : ℝ)) (g 0 n) σ ^ 2 ∂(μ n : Measure Phi4.Cfg)) / Phi4.Sr (l n) (mu n) (J n) 0 (1 / (L n : ℝ)) = cov (GJ (nphi (l n) (mu n)) (J n)) (L n) f f := by
    rw [← v2, ← integral_div]
    refine integral_congr_ae (e.mono fun σ h => ?_)
    change _ / _ = phT (μ n) (L n) f σ ^ 2
    rw [← h, div_pow, Real.sq_sqrt (show 0 ≤ Phi4.Sr (l n) (mu n) (J n) 0 (1 / (L n : ℝ)) from ENNReal.toReal_nonneg)]
  rw [w]
  congr 1
  · refine integral_congr_ae (e.mono fun σ h => ?_)
    simp only [one_mul, mul_comm Complex.I]
    exact congrArg (fun x : ℝ => Complex.exp (x * Complex.I)) h
  · simp only [one_pow, mul_one]; rfl

end DSTriviality.Flat

namespace DSTriviality.S4

open FlatTriviality Flat Current
open Spin (Om Om_pos)
open GS (nphi nphi_law lieb_phi cp)

set_option maxHeartbeats 1000000 in
/-- **The averages of the `φ⁴` field on the sphere with an offset `t_n`, `t_n S₀ → 0`.** -/
theorem phi_off_seq {l mu : ℕ → ℝ} (hl : ∀ n, 0 < l n) {a : ℕ → ℝ} {t : ℕ → ℝ × ℝ} (ha : Tendsto a atTop (𝓝 0)) (a0 : ∀ n, 0 < a n) (t0 : ∀ n, 0 ≤ t n)
    (H : ∀ f g : Test, Tendsto (fun n => cov (GJ (nphi (l n) (mu n)) (Jc (nphi (l n) (mu n)))) ⌊1 / a n⌋₊ f g) atTop (𝓝 (free f g))) {μ σ : ℕ → ProbabilityMeasure Phi4.Cfg}
    (hμ : ∀ n, Phi4.IsState (l n) (mu n) (Jc (nphi (l n) (mu n))) 0 1 (μ n)) (hσ : ∀ n, Phi4.IsState (l n) (mu n) (Jc (nphi (l n) (mu n))) (t n) (a n) (σ n))
    (ts : Tendsto (fun n => ((t n).1 + (t n).2) * (Jc (nphi (l n) (mu n)) * a n ^ 6 * ∫ τ, sphField (a n) 1 τ ^ 2 ∂(μ n : Measure Phi4.Cfg))) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ τ, sphField (a n) 1 τ ^ 2 ∂(σ n : Measure Phi4.Cfg)) / ∫ τ, sphField (a n) 1 τ ^ 2 ∂(μ n : Measure Phi4.Cfg)) atTop (𝓝 1) ∧ ∀ f : C(S4, ℝ),
    Tendsto (fun n => ∫ s, Complex.exp (Complex.I * ((sphField (a n) f s / √(∫ τ, sphField (a n) 1 τ ^ 2 ∂(σ n : Measure Phi4.Cfg)) : ℝ) : ℂ)) ∂(σ n : Measure Phi4.Cfg)) atTop
      (𝓝 (Real.exp (-(sphCov f f) / 2))) := by
  set J : ℕ → ℝ≥0 := fun n => Jc (nphi (l n) (mu n)) with hJ
  have J0 : ∀ n, 0 < J n := fun n => Jc_pos (nphi_law (hl n)) (lieb_phi (hl n) (mu n)) (fin_phi (hl n) (mu n)) (bdd_phi (hl n) (mu n))
  have Tw := fun n => phi_two (hl n) (J0 n) le_rfl (hμ n)
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F'⟩ := facts_unif
  have C3 : ∀ n, Mono4 (GJ (nphi (l n) (mu n)) (J n)) := fun n => (F' (nphi_law (hl n)) (lieb_phi (hl n) (mu n)) (fin_phi (hl n) (mu n)) (bdd_phi (hl n) (mu n))).C3
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, FF⟩ := facts_phi_unif
  have F := fun n => FF (hl n) (mu n)
  obtain ⟨τ, τ0, Sig, Tr⟩ := phi_seq_S0
  have a1 := ha.eventually_le_const one_pos
  have fl : ∀ n b, flat (Phi4.phG0 (l n) (mu n) (J n)) = Phi4.phG (l n) (mu n) (J n) 0 b := fun n b => by rw [Phi4.flat_fun (hl n), Phi4.phG_zero b]
  have fin : ∀ᶠ n in atTop, SP (J n) (flat (Phi4.phG0 (l n) (mu n) (J n))) (a n) ≠ ∞ := a1.mono fun n h => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (S0_le (J := J n) (a0 n) h ((F n).pos h2) h1.le (F n).C1 (F n).C1')
  have e0 : ∀ n, (SP (J n) (flat (Phi4.phG0 (l n) (mu n) (J n))) (a n)).toReal = Phi4.Sr (l n) (mu n) (J n) 0 (a n) := fun n => by rw [fl n (a n)]; rfl
  have u0 : ∀ᶠ n in atTop, Phi4.Sr (l n) (mu n) (J n) 0 (a n) = J n * a n ^ 6 * ∫ τ, sphField (a n) 1 τ ^ 2 ∂(μ n : Measure Phi4.Cfg) := a1.mono fun n h => by rw [phi_S (hl n) (mu n) (a0 n) h le_rfl (ph_state (a n) (hμ n)), sq_unit]
  have ts' : Tendsto (fun n => ((t n).1 + (t n).2) * Phi4.Sr (l n) (mu n) (J n) 0 (a n)) atTop (𝓝 0) := ts.congr' (u0.mono fun n h => by dsimp only; rw [h])
  obtain ⟨R, T⟩ := Tr (l := l) (mu := mu) hl ha (t := t) (by
    filter_upwards [ts'.eventually_le_const τ0, fin] with n h f
    refine ⟨a0 n, t0 n, ?_⟩
    change ENNReal.ofReal _ * SP (J n) (flat (Phi4.phG0 (l n) (mu n) (J n))) (a n) ≤ _
    rw [← ENNReal.ofReal_toReal f, ← ENNReal.ofReal_mul (add_nonneg (t0 n).1 (t0 n).2), e0]
    exact ENNReal.ofReal_le_ofReal h)
  set M := cR c₄ + Sig
  have lo : ∀ᶠ n in atTop, Phi4.Sr (l n) (mu n) (J n) 0 (a n) ≤ Phi4.Sr (l n) (mu n) (J n) (t n) (a n) ∧ Phi4.Sr (l n) (mu n) (J n) (t n) (a n) ≤ Phi4.Sr (l n) (mu n) (J n) 0 (a n) * (1 + ((3317760000 : ℝ).toNNReal * M ^ 2 : ℝ≥0) * (((t n).1 + (t n).2) * Phi4.Sr (l n) (mu n) (J n) 0 (a n))) := by
    filter_upwards [a1, fin, R] with n h f r
    have k := SP_close (a0 n) h (add_nonneg (t0 n).1 (t0 n).2) (phG0_even (hl n) (mu n) (J n)) (phG_added (hl n) (mu n) (J n) (t0 n) (a n)) (M := M)
      (fun x => (resp_flat (a0 n) h ((F n).pos h2) h4.le (F n).C3 (F n).C4 x).trans (by gcongr; exact le_self_add))
      (fun x => (r.2.2 x).trans (by
        rw [← Phi4.flat_fun (hl n)]; gcongr
        exact le_trans le_add_self (le_mul_of_one_le_left (zero_le (a := M)) one_le_two)))
    have k' := SP_real (K := (3317760000 : ℝ).toNNReal * M ^ 2) (add_nonneg (t0 n).1 (t0 n).2) f (Phi4.bond_griff (hl n) (t0 n)) (by push_cast; exact k)
    rw [e0] at k'; exact k'
  have pos : ∀ᶠ n in atTop, 0 < Phi4.Sr (l n) (mu n) (J n) 0 (a n) := a1.mono fun n h => Phi4.S_pos (hl n) (a0 n) h le_rfl (J0 n)
  have key : ∀ f : C(S4, ℝ), Tendsto (fun n => Phi4.Sr (l n) (mu n) (J n) (t n) (a n) / Phi4.Sr (l n) (mu n) (J n) 0 (a n)) atTop (𝓝 1) ∧ Tendsto (fun n => (∫ s, Phi4.Phi (J n) (a n) (lat (a n) f) s ^ 2 ∂(σ n : Measure Phi4.Cfg)) / Phi4.Sr (l n) (mu n) (J n) (t n) (a n)) atTop (𝓝 (sphCov f f)) := fun f => by
    obtain ⟨M', hM⟩ := lat_bd f
    refine ratio_lim (V₀ := fun n => ∫ s, Phi4.Phi (J n) (a n) (lat (a n) f) s ^ 2 ∂(μ n : Measure Phi4.Cfg)) (M := M') pos ?_ lo (by have := ts'.const_mul (((3317760000 : ℝ).toNNReal * M ^ 2 : ℝ≥0) : ℝ); rwa [mul_zero] at this) ?_
    · filter_upwards [a1] with n h
      have s0 := ph_state (a n) (hμ n)
      have b1 := phi_box (hl n) (mu n) (a0 n) h le_rfl s0 (hM (a n))
      have b2 := phi_box (hl n) (mu n) (a0 n) h (t0 n) (hσ n) (hM (a n))
      have b3 := phi_box (hl n) (mu n) (a0 n) h le_rfl s0 (h := 1) (M := 1) fun x => by simp
      have b4 := phi_box (hl n) (mu n) (a0 n) h (t0 n) (hσ n) (h := 1) (M := 1) fun x => by simp
      rw [Phi4.S_eq (a0 n) h le_rfl s0] at b3
      rw [Phi4.S_eq (a0 n) h (t0 n) (hσ n)] at b4
      exact var_diff (fun x y => ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Phi4.phG_le (hl n) (t0 n) x y)) (by rw [← fl n (a n)]; exact Phi4.bond_griff (hl n) (t0 n) x y)) (hM (a n)) b1 b2 b3 b4 (a0 n)
    · refine (sph_limS Tw C3 (fun n => mono_top (C3 n)) ha a0 H f).congr' ?_
      filter_upwards [a1] with n h
      have v1 := phi_var (hl n) (mu n) (C3 n) (a0 n) h (hμ n) (h := 1) (M := 1) fun x => by simp
      have c : 0 < a n ^ 6 * (J n : ℝ) := by have := a0 n; have : (0 : ℝ) < J n := J0 n; positivity
      rw [phi_var (hl n) (mu n) (C3 n) (a0 n) h (hμ n) (hM (a n)), ← Phi4.S_eq (a0 n) h le_rfl (ph_state (a n) (hμ n)), v1, mul_div_mul_left _ _ c.ne']; rfl
  constructor
  · refine (key 1).1.congr' ?_
    filter_upwards [a1] with n h
    have : 0 < (a n ^ 3 * √(J n : ℝ)) ^ 2 := by have := a0 n; have : 0 < √(J n : ℝ) := Real.sqrt_pos.2 (J0 n); positivity
    rw [phi_S (hl n) (mu n) (a0 n) h le_rfl (ph_state (a n) (hμ n)), phi_S (hl n) (mu n) (a0 n) h (t0 n) (hσ n), mul_div_mul_left _ _ this.ne']
  · intro f
    obtain ⟨M', hM⟩ := lat_bd f
    refine finish (key f).2 ((Phi4.phi_gauss T (Eventually.of_forall hσ) (h := fun n => lat (a n) f) (fun n => hM (a n)) 1).congr' ?_)
    filter_upwards [a1] with n h
    congr 1
    · refine integral_congr_ae ((phi_field' (a0 n) h (t0 n) (hσ n) f).mono fun s k => ?_)
      simp only [k, phi_S (hl n) (mu n) (a0 n) h (t0 n) (hσ n), one_mul, mul_comm Complex.I]
      exact congrArg (fun x : ℝ => Complex.exp (x * Complex.I)) (cancel (J0 n) (a0 n) (sphField (a n) f s) _)
    · rw [one_pow, mul_one]

end DSTriviality.S4
