import RealTime.AdsTFar
import RealTime.AdsTClu

/-!
# Limits for all couplings: decay in time, and thin slices

`Fl`: a sequence of models with the bounds on the flat two-point function that hold uniformly up to the critical couplings.
`lim_decay`: every limit covariance satisfies `|C(f, g shifted by t)| ≤ K / t²`.
`slices_le`: the sum of the variances of thin slices of a test function in the flat model.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
open FlatTriviality DSTriviality DSTriviality.Flat DSTriviality.OS
open DSTriviality.Current (Z4 zb nrm nrm_le mem_zb zb_card le_nrm nrm_sub_le nrm_zero chiB)

namespace RealTime.AdsT

/-! ### Slices -/

section low
variable {S : Z4 → ℝ} {J c C : ℝ} (H : Low S J c C) (c0 : 0 ≤ c)
include H c0

/-- **Thin slices**: `m⁴ Σ(L/m)/Σ(L)` is small if the two-point function is not concentrated at distances much smaller than `L`. -/
theorem slices_le {m R : ℕ} (hm : 1 ≤ m) (hR : 1 ≤ R) {θ : ℝ} (θ0 : 0 < θ) (θ1 : θ * (6000 * R ^ 3 * m ^ 4) ≤ 1) {L : ℕ} (hL : 8 * m ≤ L) (hθ : 1 ≤ θ * L) (s0 : 0 < sg S L)
    {ι : Type*} (I : Finset ι) (P : ι → Test) {M : ℝ} (hP : ∀ i y, P i y ≠ 0 → ∀ j, |y j| ≤ R)
    (ov : ∀ y y' : Fin 4 → ℝ, ∑ i ∈ I, P i y * P i y' ≤ if |y 0 - y' 0| ≤ θ then M ^ 2 else 0) :
    ∑ i ∈ I, cov S L (P i) (P i) ≤ 1296 * M ^ 2 * R ^ 4 * (16 * c + 1) * ((m : ℝ) ^ 4 * sg S (L / m) / sg S L) := by
  classical
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have R1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have mL : (8 * m : ℝ) ≤ L := by exact_mod_cast hL
  have L0 : (0 : ℝ) < L := by linarith
  have L1 : 1 ≤ L := by exact_mod_cast (by linarith : (1 : ℝ) ≤ L)
  have RL : (1 : ℝ) ≤ R * L := by nlinarith
  set L' := L / m with hL'
  set h := L' / 2 with hh
  have a1 : (L : ℝ) / m < L' + 1 := by
    rw [div_lt_iff₀ (by linarith)]
    have := Nat.lt_div_mul_add (a := L) (b := m) hm
    have : L < (L / m + 1) * m := by linarith
    exact_mod_cast this
  have a2 : (8 : ℝ) ≤ L / m := by rw [le_div_iff₀ (by linarith)]; exact mL
  have a3 : (L' : ℝ) ≤ 2 * h + 1 := by exact_mod_cast (by omega : L' ≤ 2 * h + 1)
  set q : ℝ := L / m with hq
  have L'q : q / 2 ≤ L' := by linarith
  have hq2 : q / 4 ≤ h := by linarith
  have h1 : 1 ≤ h := by
    have : (0 : ℝ) < h := by linarith
    exact_mod_cast this
  have χ0 := H.chi0 h
  -- the sum over a row
  set a := ⌊θ * L⌋₊ with ha
  have a4 : (a : ℝ) ≤ θ * L := Nat.floor_le (by positivity)
  set B := ∑ v ∈ zb (2 * (R * L)) with (v 0).natAbs ≤ a, S v with hB
  have Bb : B ≤ chiB S h * (16 * c + 1) := by
    refine (slab_le H h1 _ a).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) χ0)
    have e1 : (2 * a + 1 : ℝ) ≤ 3 * (θ * L) := by linarith
    have e2 : (2 * ((2 * (R * L) : ℕ) : ℝ) + 1) ≤ 5 * (R * L) := by push_cast; linarith
    have e3 : (q / 2) ^ 4 ≤ (2 * h : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    have q0 : 0 < q := by linarith
    refine (div_le_div₀ (by positivity) (mul_le_mul e1 (pow_le_pow_left₀ (by positivity) e2 3) (by positivity) (by positivity)) (by positivity) e3).trans ?_
    rw [div_le_one (by positivity), hq, div_div, div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right θ1 (show (0 : ℝ) ≤ L ^ 4 by positivity)
    nlinarith
  have B0 : 0 ≤ B := sum_nonneg fun _ _ => H.nonneg _
  -- the covariances
  have out : ∀ i, ∀ x ∉ zb (R * L), P i (Flat.pt L x) = 0 := fun i => pt_out (F := P i) (hP i) (by omega)
  have step : ∑ i ∈ I, cov S L (P i) (P i) ≤ (∑ x ∈ zb (R * L), M ^ 2 * B) / sg S L := by
    simp only [fun i => cov_sum (S := S) (L := L) (out i) (out i)]
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ s0.le
    rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (row_le H.nonneg hx fun v => (v 0).natAbs ≤ a) (sq_nonneg M))
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [← sum_mul]
    have S0 := H.nonneg (x - y)
    refine (mul_le_mul_of_nonneg_right (ov _ _) S0).trans ?_
    by_cases k : |Flat.pt L x 0 - Flat.pt L y 0| ≤ θ
    · rw [ite_eq_left k, ite_eq_left]
      unfold Flat.pt at k
      rw [← sub_div, abs_div, Nat.abs_cast, div_le_iff₀ L0] at k
      refine Nat.le_floor ?_
      have : (((x - y) 0).natAbs : ℝ) = |(x 0 : ℝ) - y 0| := by rw [Nat.cast_natAbs, Pi.sub_apply, Int.cast_abs, Int.cast_sub]
      rw [this]; exact k
    · rw [ite_eq_right k, zero_mul]; split_ifs <;> positivity
  refine step.trans ?_
  rw [sum_const, zb_card, nsmul_eq_mul, div_le_iff₀ s0]
  have low := sg_low H.nonneg L'
  rw [← hh] at low
  have low' : chiB S h * (L : ℝ) ^ 4 ≤ 16 * (m ^ 4 * sg S L') := by
    have q0 : 0 < q := by linarith
    have k := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) L'q 4) χ0).trans low
    have e : (L : ℝ) = q * m := by rw [hq, div_mul_cancel₀]; positivity
    calc chiB S h * (L : ℝ) ^ 4 = 16 * m ^ 4 * ((q / 2) ^ 4 * chiB S h) := by rw [e]; ring
      _ ≤ 16 * m ^ 4 * sg S L' := by gcongr
      _ = _ := by ring
  have e4 : (((2 * (R * L) + 1) ^ 4 : ℕ) : ℝ) ≤ 81 * R ^ 4 * L ^ 4 := by
    push_cast
    refine (pow_le_pow_left₀ (by positivity) (show (2 * (R * L) + 1 : ℝ) ≤ 3 * (R * L) by linarith) 4).trans_eq (by ring)
  calc _ ≤ 81 * (R : ℝ) ^ 4 * L ^ 4 * (M ^ 2 * (chiB S h * (16 * c + 1))) := by gcongr
    _ = 81 * (R : ℝ) ^ 4 * M ^ 2 * (16 * c + 1) * (chiB S h * L ^ 4) := by ring
    _ ≤ 81 * (R : ℝ) ^ 4 * M ^ 2 * (16 * c + 1) * (16 * (m ^ 4 * sg S L')) := by gcongr
    _ = _ := by field_simp; ring

end low

/-! ### Sequences of models -/

/-- Sequences of models with bounds on the flat two-point functions that are uniform in the coupling and in the law. -/
structure Fl (ρ ρ' : ℕ → Measure ℝ) (K : ℝ → ℝ → Site → Site → ℝ) (J M2 : ℕ → ℝ) (L : ℕ → ℕ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) (c C : ℝ) : Prop where
  s : SeqH ρ ρ' K J M2 L μ σ
  g2 : ∀ n, Good2 (ρ n) (ρ' n)
  c1 : 1 ≤ c
  low : ∀ n, Low (GJ (ρ' n) (J n).toNNReal) (J n).toNNReal c C
  pos : ∀ n, 8 ≤ L n → 0 < Sig (μ n) (L n)

lemma fl_one {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (g2 : Good2 ρ ρ') : ∃ c C : ℝ, ∀ {K J M2 L μ σ}, Seq ρ K J M2 L μ σ → Fl (fun _ => ρ) (fun _ => ρ') K J M2 L μ σ c C := by
  obtain ⟨c, C, c1, low⟩ := g2.low
  exact ⟨c, C, fun s => ⟨seq_fixH g s, fun _ => g2, c1, fun n => low _ (s.crit n), fun n h => g2.pos _ _ _ (s.crit n) (s.flat n) h⟩⟩

lemma fl_seq : ∃ c C : ℝ, ∀ {K l b J M2 L μ σ}, SeqB K l b J M2 L μ σ → Fl (fun n => phiSpin (l n) (b n)) (fun n => GS.nphi (l n) (2 * b n)) K J M2 L μ σ c C := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_unif
  refine ⟨cSl, cSl * (81 * C₁), fun {K l b J M2 L μ σ} s => ⟨seq_allH s, fun n => good2_phi (s.quartic n) (b n), one_cSl, fun n => ?_, fun n h => (good2_phi (s.quartic n) (b n)).pos _ _ _ (s.crit n) (s.flat n) h⟩⟩
  have hl := s.quartic n
  have fa := F (GS.nphi_law (mu := 2 * b n) hl) (GS.lieb_phi hl _) (fin_phi hl _) (Flat.bdd_phi hl _)
  exact low_from (C₁ := C₁) (GS.nphi_law hl) (GS.lieb_phi hl _) (fin_phi hl _) (Flat.bdd_phi hl _) fa.C1' (crit_phi_le hl (b n) (s.crit n))

section fl
variable {ρ ρ' : ℕ → Measure ℝ} {K : ℝ → ℝ → Site → Site → ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} {c C₀ : ℝ} (F : Fl ρ ρ' K J M2 L μ σ c C₀)
include F

lemma Fl.sub {ns : ℕ → ℕ} (h : Tendsto ns atTop atTop) : Fl (ρ ∘ ns) (ρ' ∘ ns) K (J ∘ ns) (M2 ∘ ns) (L ∘ ns) (μ ∘ ns) (σ ∘ ns) c C₀ :=
  ⟨seq_sub F.s h, fun _ => F.g2 _, F.c1, fun _ => F.low _, fun _ => F.pos _⟩

lemma Fl.size (n : ℕ) (k : ℕ) : Sig (μ n) k = sg (GJ (ρ' n) (J n).toNNReal) k := sig_sg (F.s.good n) (F.g2 n) (F.s.J0 n) (F.s.flat n) k

variable (hK : Le K) {C : HTest → HTest → ℝ} (two : ∀ f g : HTest, Tendsto (fun n => ∫ φ, TA (Sig (μ n) (L n)) (L n) f.1 φ * TA (Sig (μ n) (L n)) (L n) g.1 φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (C f g)))
include hK two

/-- The limit covariance is at most any eventual bound of the flat covariances. -/
lemma Fl.lim_le {f h : HTest} (f0 : ∀ y, 0 ≤ f.1 y) (h0 : ∀ y, 0 ≤ h.1 y) {B : ℝ} (hB : ∀ᶠ n in atTop, cov (GJ (ρ' n) (J n).toNNReal) (L n) (WW (inside f)) (WW (inside h)) ≤ B) : C f h ≤ B := by
  refine le_of_tendsto (two f h) ?_
  filter_upwards [hB, F.s.scale.eventually_gt_atTop 0] with n hn l0
  exact (cov_up (F.s.good n) (F.g2 n) hK (F.s.J0 n) (F.s.mass n) (F.s.flat n) (F.s.ads n) l0 f0 h0).trans hn

end fl

end RealTime.AdsT
