module

public import DSTriviality.StatementCritSeq
public import DSTriviality.SphSeqOff
public import DSTriviality.BridgePoint

/-!
# The critical limits for `φ⁴` models that change with the scale: the statement of `StatementCritSeq.lean`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace FlatTriviality

open DSTriviality DSTriviality.Current DSTriviality.Flat DSTriviality.GS

/-- The critical coupling of the statement. -/
lemma crit_Jc {l : ℝ} (hl : 0 < l) (b J : ℝ) : Critical (phiSpin l b) J ↔ J = Jc (nphi l (2 * b)) := by
  have g : ∀ J V F, gibbs (nphi l (2 * b)) J V F = gibbs (phiSpin l b) J V F := gibbs_phi hl b
  rw [← crit_iff (nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)]
  unfold Critical AtMostCritical Subcrit
  simp only [g]

/-- The flat states of the statement. -/
lemma state_nphi {l b : ℝ} (hl : 0 < l) {J : ℝ≥0} {μ : ProbabilityMeasure (Site → ℝ)} (hμ : State (phiSpin l b) J μ) : Phi4.IsState l (2 * b) J 0 1 μ := by
  have g : ∀ J V F, gibbs (nphi l (2 * b)) J V F = gibbs (phiSpin l b) J V F := gibbs_phi hl b
  obtain ⟨m, hm, st⟩ := hμ
  refine ⟨hl, m, hm, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => (st F).congr fun k => ?_⟩
  rw [Phi4.law_ev hl (zb (m k)) (F := F) (f := fun φ => F (fun x => if h : x ∈ zb (m k) then φ ⟨x, h⟩ else 0)) F.continuous.measurable fun φ => rfl,
    gibbs_ev _ _ _ _ (cp_flat _), g]
  rfl

/-- A good spacing close to a given one. -/
lemma near_spacing {K : ℝ} (K0 : 0 ≤ K) : ∃ C : ℝ, K ≤ C ∧ ∀ E : Set ℕ, (∀ N : ℕ, 1 ≤ N → ((E ∩ Set.Iio N).ncard : ℝ) ≤ K * (1 + Real.log N) ^ 3) →
    ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ a' : ℝ, 0 < a' ∧ a' ≤ a ∧ Nat.log 2 ⌊1 / a'⌋₊ ∉ E ∧ Real.log (a / a') ≤ C * (1 + Real.log (1 + Real.log (1 / a))) ^ 3 := by
  obtain ⟨K', K1, H⟩ := near_out K0
  refine ⟨K + 8 * K', by linarith, fun E hE a a0 a1 => ?_⟩
  set j := Nat.log 2 ⌊1 / a⌋₊ with hj
  obtain ⟨i, ji, iE, hi⟩ := H E hE j
  have o1 : 1 ≤ 1 / a := by rwa [le_div_iff₀ a0, one_mul]
  have f1 : 1 ≤ ⌊1 / a⌋₊ := Nat.le_floor (by exact_mod_cast o1)
  have p2 : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k => by positivity
  have lo : (2 : ℝ) ^ j ≤ 1 / a := le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (by omega)) (Nat.floor_le (by positivity))
  have up : 1 / a < 2 ^ i := by
    have h1 : ⌊1 / a⌋₊ + 1 ≤ 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have h2 : (⌊1 / a⌋₊ : ℝ) + 1 ≤ 2 ^ (j + 1) := by exact_mod_cast h1
    exact (Nat.lt_floor_add_one _).trans_le (h2.trans (pow_le_pow_right₀ one_le_two ji))
  have l20 := Real.log_pos one_lt_two
  have l2 := Real.log_two_lt_d9
  have l3 := Real.log_two_gt_d9
  refine ⟨(2 ^ i)⁻¹, inv_pos.2 (p2 i), ?_, ?_, ?_⟩
  · rw [inv_le_comm₀ (p2 i) a0, ← one_div]; exact up.le
  · have : (1 : ℝ) / (2 ^ i)⁻¹ = ((2 ^ i : ℕ) : ℝ) := by push_cast; rw [one_div, inv_inv]
    rw [this, Nat.floor_natCast, Nat.log_pow one_lt_two]; exact iE
  · set q := Real.log (1 / a) with hq
    have q1 : (j : ℝ) * Real.log 2 ≤ q := by
      have := Real.log_le_log (p2 j) lo
      rwa [Real.log_pow] at this
    have q0 : 0 ≤ q := Real.log_nonneg o1
    have e : Real.log (a / (2 ^ i)⁻¹) = i * Real.log 2 - q := by
      rw [div_inv_eq_mul, Real.log_mul a0.ne' (p2 i).ne', Real.log_pow, hq, one_div, Real.log_inv]; ring
    have ij : ((i - j : ℕ) : ℝ) = i - j := by rw [Nat.cast_sub ji.le]
    have ij0 : (0 : ℝ) ≤ (i : ℝ) - j := by rw [← ij]; exact Nat.cast_nonneg _
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have a2 : Real.log (a / (2 ^ i)⁻¹) ≤ i - j := by rw [e]; nlinarith
    have jq : (j : ℝ) ≤ 2 * q := by nlinarith
    have b1 : Real.log (1 + j) ≤ Real.log 2 + Real.log (1 + q) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    have b0 : 0 ≤ Real.log (1 + q) := Real.log_nonneg (by linarith)
    have b2 : 0 ≤ Real.log (1 + j) := Real.log_nonneg (by linarith)
    have b3 : (1 + Real.log (1 + j)) ^ 3 ≤ (2 * (1 + Real.log (1 + q))) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    rw [ij] at hi
    have b4 := mul_le_mul_of_nonneg_left b3 K1.le
    have b5 : 0 ≤ K * (1 + Real.log (1 + q)) ^ 3 := by positivity
    rw [mul_pow] at b4
    linarith

/-- The sphere, for both forms of the mass. -/
lemma sphere_seq {E : Measure ℝ → Set ℕ}
    (H : ∀ ρ : ℕ → Measure ℝ, (∀ n, Nice (ρ n)) → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E (ρ n)) → ∀ f g : Test, Tendsto (fun n => cov (GJ (ρ n) (Jc (ρ n))) (L n) f g) atTop (𝓝 (free f g)))
    {K : ℝ → ℝ → ℝ → Site → Site → ℝ} {i : ℝ → ℝ × ℝ} (hi : ∀ t, 0 ≤ t → 0 ≤ i t ∧ (i t).1 + (i t).2 = t)
    (hK : ∀ (J : ℝ≥0) t a x y, 0 ≤ t → K J a (2 - t) x y = cp J (i t) a x y) : CritSphere (fun l b => E (nphi l (2 * b))) K := by
  intro l b J s a a0 ha hE t t0 μ σ hμ hσ ts
  have hl := s.quartic
  obtain rfl : J = fun n => (Jc (nphi (l n) (2 * b n)) : ℝ) := funext fun n => (crit_Jc (hl n) _ _).1 (s.crit n)
  exact S4.phi_off_seq (l := l) (mu := fun n => 2 * b n) hl (t := fun n => i (t n)) ha a0 (fun n => (hi _ (t0 n)).1)
    (H (fun n => nphi (l n) (2 * b n)) (fun n => nice_phi (hl n) _) _ (S4.fl_top ha a0) hE) (fun n => state_nphi (hl n) (hμ n))
    (fun n => (phi_stateK (hl n) fun x y => hK _ (t n) (a n) x y (t0 n)).1 (hσ n)) (ts.congr fun n => by rw [(hi _ (t0 n)).2]; rfl)

/-- **The critical limits for `φ⁴` models that change with the scale.** -/
theorem crit_free_seq : CritFreeSeq := by
  obtain ⟨K, E, K0, card, H⟩ := Flat.crit_free_seq
  obtain ⟨C, KC, near⟩ := near_spacing K0
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi_unif
  have HH := fun ρ G L hL hE => (H ρ G L hL hE).1
  refine ⟨C + 2400000000 * C₁, fun l b => E (nphi l (2 * b)), fun l b hl N hN => ?_, fun l b hl a a0 a1 => ?_, fun l b J a μ hl hJ a0 a1 hμ => ?_, fun l b J s L hL hE => ⟨fun μ hμ f => ?_, fun g hg => ?_⟩,
    sphere_seq HH (i := fun t => (0, t)) (fun t ht => ⟨⟨le_rfl, ht⟩, zero_add t⟩) fun J t a x y _ => siteK_cp J t a x y,
    sphere_seq HH (i := fun t => (t, 0)) (fun _ ht => ⟨⟨ht, le_rfl⟩, add_zero _⟩) fun J _ a x y ht => bondK_cp J ht a x y⟩
  · refine (card _ (nice_phi hl _) N hN).trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    have := Real.log_natCast_nonneg N
    positivity
  · obtain ⟨a', x1, x2, x3, x4⟩ := near _ (card _ (nice_phi hl (2 * b))) a a0 a1
    refine ⟨a', x1, x2, x3, x4.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)⟩
    have q0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rwa [le_div_iff₀ a0, one_mul])
    have := Real.log_nonneg (show 1 ≤ 1 + Real.log (1 / a) by linarith)
    positivity
  · obtain rfl := (crit_Jc hl b J).1 hJ
    have G := F hl (2 * b)
    have u : unitS (Jc (nphi l (2 * b))) a μ = Phi4.Sr l (2 * b) (Jc (nphi l (2 * b))) 0 a := by
      unfold unitS
      rw [S4.phi_S hl (2 * b) a0 a1 le_rfl (ph_state a (state_nphi hl hμ)), S4.sq_unit]
    rw [u]
    refine ⟨Phi4.S_pos hl a0 a1 le_rfl (Jc_pos (nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)), ?_⟩
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (S0_le (J := Jc (nphi l (2 * b))) a0 a1 (G.pos h2) h1.le G.C1 G.C1')
    rw [ENNReal.toReal_ofReal (by positivity), Phi4.flat_fun hl, ← Phi4.phG_zero a] at this
    exact le_trans this (by linarith)
  · have hl := s.quartic
    obtain rfl : J = fun n => (Jc (nphi (l n) (2 * b n)) : ℝ) := funext fun n => (crit_Jc (hl n) _ _).1 (s.crit n)
    have c := HH (fun n => nphi (l n) (2 * b n)) (fun n => nice_phi (hl n) _) L hL hE f f
    rw [free_eq] at c
    have b' : Tendsto (fun n => (Real.exp (-(cov (GJ (nphi (l n) (2 * b n)) (Jc (nphi (l n) (2 * b n)))) (L n) f f) / 2) : ℂ)) atTop (𝓝 (Real.exp (-(freeCov f f) / 2) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (c.neg.div_const 2))
    have := (phi_char_seq (l := l) (mu := fun n => 2 * b n) hl hL (fun n => state_nphi (hl n) (hμ n)) f).add b'
    rw [zero_add] at this
    refine this.congr fun n => ?_
    rw [sub_add_cancel]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change Complex.exp _ = Complex.exp _
    congr 3
    unfold phT T phSig Sig Flat.pt
    rw [one_div, inv_mul_eq_div]; rfl
  · have hl := s.quartic
    obtain rfl : J = fun n => (Jc (nphi (l n) (2 * b n)) : ℝ) := funext fun n => (crit_Jc (hl n) _ _).1 (s.crit n)
    have N := fun n => nice_phi (hl n) (2 * b n)
    have e : ∀ n, g n = GJ (nphi (l n) (2 * b n)) (Jc (nphi (l n) (2 * b n))) := fun n => funext fun x => by
      refine tendsto_nhds_unique (hg n x) ((two_point (N n).law (N n).fin (Jc (nphi (l n) (2 * b n))) x).congr fun k => ?_)
      exact gibbs_phi (hl n) (b n) _ _ _
    obtain ⟨M, M0, h⟩ := (H (fun n => nphi (l n) (2 * b n)) N L hL hE).2
    simp only [e]
    refine ⟨fun n => GJ_pos (N n).law (N n).lieb (N n).fin (N n).bd _, fun x u u0 hx => ?_⟩
    have a := h x u u0 hx
    have b' := h (fun n => onAxis (L n)) (fun j => if j = 0 then 1 else 0) (fun h => by simpa using congrFun h 0) fun j => by
      by_cases h : j = 0
      · subst h
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hL.eventually_gt_atTop 0] with n hn
        have : (L n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        simp [onAxis, this]
      · simp [onAxis, h]
    have s1 : ∑ j : Fin 4, (if j = 0 then (1 : ℝ) else 0) ^ 2 = 1 := by simp
    rw [s1] at b'
    have pi0 := Real.pi_pos
    have c := a.div b' (by positivity)
    have v : 1 / (4 * Real.pi ^ 2 * ∑ j, u j ^ 2) / (1 / (4 * Real.pi ^ 2 * 1)) = 1 / ∑ j, u j ^ 2 := by
      rw [mul_one, div_div_eq_mul_div, div_one, one_div_mul_eq_div, div_mul_cancel_left₀ (by positivity), one_div]
    rw [v] at c
    refine c.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    have L0 : (L n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have p := (GJ_pos (N n).law (N n).lieb (N n).fin (N n).bd (onAxis (L n))).ne'
    have M1 := (M0 n).ne'
    simp only [Pi.div_apply]
    field_simp

end FlatTriviality
