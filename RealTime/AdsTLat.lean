import RealTime.AdsTTwo
import RealTime.AdsTReal
import DSTriviality.BridgeAdS

/-!
# Limits of the lattice fields on the half-space

`ads_limit`: along a subsequence the covariances of the normalised lattice fields converge, and the limit satisfies `HalfCov`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
open FlatTriviality DSTriviality DSTriviality.Dom DSTriviality.Flat
open DSTriviality.Current (Z4)
open DSTriviality.Phi4 (Cfg loc_lin)

namespace RealTime.AdsT

/-- What is used about the couplings `K J M2` on the half-space. -/
structure GoodK (K : ℝ → ℝ → Site → Site → ℝ) : Prop where
  le : Le K
  low : ∀ J M2, 0 ≤ J → -2 ≤ M2 → ∃ U : ℝ, 0 ≤ U ∧ ∀ x, HD x → -U ≤ K J M2 x x
  sym : ∀ J M2, SymK (K J M2)

lemma goodK_phi : GoodK phiK where
  le := le_phi
  low J M2 J0 hM := by
    have p : 0 ≤ J * (M2 + 2) := mul_nonneg J0 (by linarith)
    refine ⟨J * (M2 + 2), p, fun x hx => ?_⟩
    have x1 : (1 : ℝ) ≤ x 3 := by exact_mod_cast (show 1 ≤ x 3 from hx)
    unfold phiK
    rw [ite_eq_right fun h => nbr_ne h rfl, ite_eq_left rfl, neg_le_neg_iff]
    exact div_le_self p (one_le_pow₀ x1)
  sym := sym_phi

lemma goodK_ising : GoodK isingK where
  le := le_ising
  low J M2 J0 hM := ⟨0, le_rfl, fun x _ => by unfold isingK; rw [ite_eq_right fun h => nbr_ne h rfl, neg_zero]⟩
  sym := sym_ising

/-- The smeared field as a finite sum. -/
lemma TA_sum (S : ℝ) {L : ℕ} (hL : 0 < L) (f : HTest) (φ : Site → ℝ) : TA S L f.1 φ = (wt (1 / √S) hL f).sum fun x a => a * φ x := by
  have h : Inside f.1 := ⟨f.1.continuous, f.1.hasCompactSupport, f.2⟩
  rw [TA_TT h]
  unfold TT Finsupp.sum
  by_cases s : √S = 0
  · rw [s, div_zero, sum_eq_zero fun x _ => by rw [wt_apply]; simp]
  rw [tsum_eq_sum (s := (wt (1 / √S) hL f).support) fun x hx => ?_, sum_div]
  · exact sum_congr rfl fun x _ => by rw [wt_apply]; unfold ww site; ring
  · have := Finsupp.notMem_support_iff.1 hx
    rw [wt_apply] at this
    have := (mul_eq_zero.1 this).resolve_left (one_div_ne_zero s)
    change (site L x 3 ^ 3)⁻¹ * f.1 (site L x) * φ x = 0
    rw [this, zero_mul]

section one
variable {ρ' : Measure ℝ} (N : Nice ρ') {J : ℝ≥0} {k : Z4 → Z4 → ℝ} (H : Below J k HD) {M : ℝ} (hM : Bdd ρ' J M) {σ : ProbabilityMeasure Cfg} (hσ : IsLim N.law k HD σ)
include N H hM hσ

/-- The covariance of two finite sums. -/
lemma two_Bf (u v : Site →₀ ℝ) : ∫ φ, (u.sum fun x a => a * φ x) * (v.sum fun x a => a * φ x) ∂(σ : Measure Cfg) = Bf (fun x y => ∫ φ, φ x * φ y ∂(σ : Measure Cfg)) u v := by
  have I : ∀ x y : Site, Integrable (fun φ : Cfg => φ x * φ y) (σ : Measure Cfg) := fun x y => by
    have a := loc_lin {x, y} fun z => if z = x then 1 else 0
    have b := loc_lin {x, y} fun z => if z = y then 1 else 0
    have := lim_int N H hM hσ (a.mul b)
    simpa using this
  unfold Bf Finsupp.sum
  have e : ∀ φ : Cfg, (∑ x ∈ u.support, u x * φ x) * ∑ y ∈ v.support, v y * φ y = ∑ x ∈ u.support, ∑ y ∈ v.support, u x * v y * (φ x * φ y) := fun φ => by
    rw [sum_mul_sum]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (I x y).const_mul _]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (I x y).const_mul _]
  exact sum_congr rfl fun y _ => integral_const_mul _ _

/-- The covariance of the smeared field. -/
theorem lat_one (Ks : SymK k) {U : ℝ} (U0 : 0 ≤ U) (hU : ∀ x, HD x → -U ≤ k x x) (S : ℝ) {L : ℕ} (hL : 0 < L) : LatCov L fun f g => ∫ φ, TA S L f.1 φ * TA S L g.1 φ ∂(σ : Measure Cfg) := by
  have T := two_pt N H hM U0 hU hσ
  have := lat_cov T Ks (fun x y => by simp only [mul_comm]) (fun u => by rw [← two_Bf N H hM hσ]; exact integral_nonneg fun φ => mul_self_nonneg _) (c := 1 / √S) (by positivity) hL
  convert this using 3 with f g
  simp only [TA_sum S hL]
  exact two_Bf N H hM hσ _ _

end one

section seq
variable {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K) {ρ ρ' : ℕ → Measure ℝ} {J M2 : ℕ → ℝ} {L : ℕ → ℕ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (s : SeqH ρ ρ' K J M2 L μ σ)
include s

/-- The states as limits of finite-volume laws. -/
lemma seq_lim (n : ℕ) : IsLim (s.good n).nice.law (K (J n) (M2 n)) HD (σ n) := by
  obtain ⟨m, hm, st⟩ := s.ads n
  exact ⟨_, exh_half hm, (lim_iff (s.good n).nice (s.good n).same).2 st⟩

include hK in
lemma seq_cov (n : ℕ) (hL : 0 < L n) (S : ℝ) : LatCov (L n) fun f g => ∫ φ, TA S (L n) f.1 φ * TA S (L n) g.1 φ ∂(σ n : Measure Cfg) := by
  obtain ⟨M, hM⟩ := (s.good n).bdd (J n).toNNReal
  obtain ⟨U, U0, hU⟩ := hK.low (J n) (M2 n) (s.J0 n) (s.mass n)
  exact lat_one (s.good n).nice (hK.le _ _ (s.J0 n) (s.mass n)) hM (seq_lim s n) (hK.sym _ _) U0 hU S hL

include hK in
/-- **The covariances of the lattice fields converge along a subsequence**, and the limit is the covariance of a field on the half-space with all symmetries of `HalfCov`. -/
theorem ads_limit : ∃ (ns : ℕ → ℕ) (C : HTest → HTest → ℝ), StrictMono ns ∧ HalfCov C ∧
    ∀ f g : HTest, Tendsto (fun i => ∫ φ, TA (Sig (μ (ns i)) (L (ns i))) (L (ns i)) f.1 φ * TA (Sig (μ (ns i)) (L (ns i))) (L (ns i)) g.1 φ ∂(σ (ns i) : Measure Cfg)) atTop (𝓝 (C f g)) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (s.scale.eventually_gt_atTop 0)
  have sh : Tendsto (fun n => n + n₀) atTop atTop := tendsto_add_atTop_nat n₀
  obtain ⟨ns, C, mono, hC, lim⟩ := half_lim (s.scale.comp sh) (fun n => seq_cov hK s (n + n₀) (hn₀ _ (Nat.le_add_left _ _)) (Sig (μ (n + n₀)) (L (n + n₀)))) fun f => by
    obtain ⟨⟨c, hc⟩, -⟩ := near_allH hK.le s (f := f.1) ⟨f.1.continuous, f.1.hasCompactSupport, f.2⟩
    exact ⟨c, (sh.eventually hc).mono fun n h => by simpa only [sq] using h⟩
  exact ⟨fun i => ns i + n₀, C, fun i j h => Nat.add_lt_add_right (mono h) n₀, hC, lim⟩

end seq

end RealTime.AdsT
