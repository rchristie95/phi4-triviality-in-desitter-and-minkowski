import FixedCoupling.RgBxS11
import FixedCoupling.RgShCl
import FixedCoupling.RgBxLim
/-!
# Package B-b, part 12: states: `S` increases with `t`; limits in law from subsequences
-/
open MeasureTheory ProbabilityTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)

section
variable {l b a t t' : ℝ} {σ σ' : ProbabilityMeasure (Site → ℝ)}

lemma bxS_gV (hl : 0 < l) {N : ℕ} (x y : zb N) :
    Spin.gV (GS.nphi (l / 4) (2 * b)) (GS.cp 1 (0, t) a) (zb N) x y = S2 (fun _ => l) (fun _ => 2 * b) (bx_KL a t (zb N)) x y := by
  have hl4 : 0 < l / 4 := by positivity
  unfold Spin.gV
  rw [dite_eq_left ⟨x.2, y.2⟩]
  have q := GS.ev_avg (mu := 2 * b) hl4 (Matrix.of fun x y : zb N => GS.cp 1 (0, t) a x y) fun φ => φ x * φ y
  rw [show 4 * (l / 4) = l by ring] at q
  refine q.trans ?_
  unfold S2
  congr 1
  ext x y
  rw [bx_KL_apply, Matrix.of_apply]
  have := siteK_cp 1 t a x y
  simpa using this.symm

lemma bxS_phG_mono (hl : 0 < l) (t0 : 0 ≤ t) (tt : t ≤ t') (x y : Z4) :
    (Phi4.phG (l / 4) (2 * b) 1 (0, t) a x y).toReal ≤ (Phi4.phG (l / 4) (2 * b) 1 (0, t') a x y).toReal := by
  have hl4 : 0 < l / 4 := by positivity
  have h0 : (0 : ℝ × ℝ) ≤ (0, t) := ⟨le_rfl, t0⟩
  have h0' : (0 : ℝ × ℝ) ≤ (0, t') := ⟨le_rfl, t0.trans tt⟩
  refine ENNReal.toReal_mono (Phi4.phG_top hl4 h0' x y) ?_
  refine le_of_tendsto_of_tendsto (Phi4.phG_lim hl4 h0 x y) (Phi4.phG_lim hl4 h0' x y) ?_
  filter_upwards [eventually_ge_atTop (nrm x), eventually_ge_atTop (nrm y)] with N hx hy
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 := bxS_gV (b := b) (a := a) (t := t) hl (N := N) ⟨x, mem_zb.2 hx⟩ ⟨y, mem_zb.2 hy⟩
  have e2 := bxS_gV (b := b) (a := a) (t := t') hl (N := N) ⟨x, mem_zb.2 hx⟩ ⟨y, mem_zb.2 hy⟩
  dsimp only at e1 e2
  rw [e1, e2]
  refine S2_mono (fun _ => hl) (bxS_KL_nn t0) (fun u v => ?_) _ _
  rw [bxS_KL, bxS_KL, Matrix.add_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs
  · gcongr
  · exact le_rfl

/-- **`S` increases with `t`**, for any choice of the states. -/
theorem bxS_S_mono (hl : 0 < l) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : 0 ≤ t) (tt : t ≤ t') (h : bx_IsSt l b a t σ) (h' : bx_IsSt l b a t' σ') : (bx_latSys a σ).S ≤ (bx_latSys a σ').S := by
  have aw : ∀ x, |bxS_w a x| ≤ bxS_w a x := fun x => (abs_of_nonneg (bxS_w_nn a0 x)).le
  have e : ∀ σ : ProbabilityMeasure (Site → ℝ), (bx_latSys a σ).S = ∫ φ : Site → ℝ, ∏ _i : Fin 2, ∑' x, bxS_w a x * φ x ∂(σ : Measure (Site → ℝ)) := fun σ => by
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine congrArg (· ^ 2) ((bxS_fld a σ 1 φ).trans ?_)
    exact tsum_congr fun x => by simp
  rw [e, e]
  refine le_of_tendsto_of_tendsto' (bxS_R_lim hl a0 a1 t0 h (g := fun _ : Fin 2 => bxS_w a) fun _ => aw) (bxS_R_lim hl a0 a1 (t0.trans tt) h' (g := fun _ : Fin 2 => bxS_w a) fun _ => aw) fun R => ?_
  have two : ∀ φ : Site → ℝ, ∏ _i : Fin 2, ∑ x ∈ zb R, bxS_w a x * φ x = (∑ x ∈ zb R, bxS_w a x * φ x) * ∑ x ∈ zb R, bxS_w a x * φ x := fun φ => by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sq]
  simp only [two]
  rw [Phi4.two_fin (show (0 : ℝ × ℝ) ≤ (0, t) from ⟨le_rfl, t0⟩) (bxS_isSt hl h), Phi4.two_fin (show (0 : ℝ × ℝ) ≤ (0, t') from ⟨le_rfl, t0.trans tt⟩) (bxS_isSt hl h')]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (bxS_phG_mono hl t0 tt x y) (mul_nonneg (bxS_w_nn a0 x) (bxS_w_nn a0 y))
end

lemma bxS_lat_meas (a : ℝ) (σ : ProbabilityMeasure (Site → ℝ)) (h : C(S4, ℝ)) : Measurable ((bx_latSys a σ).fld h) := by
  change Measurable fun φ : Site → ℝ => a ^ 3 * sphField a h φ
  unfold sphField
  exact (Measurable.tsum fun x => (measurable_const.mul (measurable_pi_apply x))).const_mul _

lemma bxS_lat_am {l b a t : ℝ} {σ : ProbabilityMeasure (Site → ℝ)} (hl : 0 < l) (hb : Critical (phiSpin (l / 4) b) 1) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : 0 ≤ t) (hσ : bx_IsSt l b a t σ) (h : C(S4, ℝ)) (m : ℕ) :
    Integrable (fun o => |(bx_latSys a σ).fld h o| ^ m) (bx_latSys a σ).P := by
  have := (((sh_st_exist hl hb a t a0 a1 t0).2 σ hσ).2 h m).const_mul (|a ^ 3| ^ m)
  refine this.congr (ae_of_all _ fun φ => ?_)
  change _ = |a ^ 3 * sphField a h φ| ^ m
  rw [abs_mul, mul_pow]

/-- Finitely many terms do not matter. -/
lemma bxS_jl_shift {s : ℕ → bx_Sys} {d : ℕ → ℝ} {π : Measure ℝ} {r M2 : ℝ} {k : ℕ} {h : Fin k → C(S4, ℝ)} (N : ℕ) (H : bx_JLim (fun n => s (n + N)) (fun n => d (n + N)) π r M2 h) : bx_JLim s d π r M2 h := by
  obtain ⟨ν, hν, H⟩ := H
  refine ⟨ν, hν, fun F cF hF => ⟨?_, ?_⟩⟩
  · obtain ⟨M, hM⟩ := eventually_atTop.1 (H F cF hF).1
    refine eventually_atTop.2 ⟨M + N, fun n hn => ?_⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + N := ⟨n - N, by omega⟩
    exact hM n' (by omega)
  · exact (tendsto_add_atTop_iff_nat (f := fun n => ∫ o, F (d n * (s n).fld 1 o, fun i => (s n).fld (h i) o) ∂(s n).P) N).1 (H F cF hF).2

/-- **From moments along subsequences to laws.**  For every order `M` and every subsequence there is a further one, along which the moments up to the order `M` are close to those
of a sequence that converges. -/
theorem bxS_core {s : ℕ → bx_Sys} {d : ℕ → ℝ} {π : Measure ℝ} {r M2 : ℝ} {k : ℕ} {h : Fin k → C(S4, ℝ)} (hπ : IsProbabilityMeasure π) (eπ : ∀ u : ℝ, Integrable (fun y => Real.exp (u * y)) π)
    (Ps : ∀ n, IsProbabilityMeasure (s n).P) (mf : ∀ n g, Measurable ((s n).fld g)) (im : ∀ n (g : C(S4, ℝ)) (m : ℕ), Integrable (fun o => |(s n).fld g o| ^ m) (s n).P)
    (H : ∀ M : ℕ, ∀ i : ℕ → ℕ, StrictMono i → ∃ (j : ℕ → ℕ) (s' : ℕ → bx_Sys), bx_JLim s' (fun n => d (i (j n))) π r M2 h ∧ Tendsto j atTop atTop ∧
      ∀ (m e : ℕ) (p : Fin m → Fin k), m + e ≤ M → Tendsto (fun n => ∫ o, (d (i (j n)) * (s (i (j n))).fld 1 o) ^ e * ∏ q, (s (i (j n))).fld (h (p q)) o ∂(s (i (j n))).P
        - ∫ o, (d (i (j n)) * (s' n).fld 1 o) ^ e * ∏ q, (s' n).fld (h (p q)) o ∂(s' n).P) atTop (𝓝 0)) : bx_JLim s d π r M2 h := by
  obtain ⟨_, _, ⟨ν, hν, _⟩, _⟩ := H 0 id strictMono_id
  refine bx_jlim_core hπ eπ Ps mf im ν hν fun m e p => ?_
  refine tendsto_of_subseq_tendsto fun i hi => ?_
  obtain ⟨i₁, hi₁, hi₂⟩ := strictMono_subseq_of_tendsto_atTop hi
  obtain ⟨j, s', ⟨ν', hν', L⟩, hj, D⟩ := H (m + e) _ hi₂
  have e1 : ν' = ν := bx_wold fun e => by rw [hν, hν']
  subst e1
  refine ⟨i₁ ∘ j, ?_⟩
  have t := (D m e p le_rfl).add ((L _ (bx_mono_cont e p) ⟨1, e + m, bx_mono_le e p⟩).2)
  rw [zero_add] at t
  exact t.congr fun n => by simp only [Function.comp_apply]; ring
end Rg
