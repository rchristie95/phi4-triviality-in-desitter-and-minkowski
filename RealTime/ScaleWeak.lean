import RealTime.ScaleRG
import DSTriviality.MassCont
import DSTriviality.UnifFacts

/-!
# Critical models whose bare coupling tends to zero

`weak_blocks`: for critical `φ⁴` models at the coupling `1` with `l_n → 0` the block averages converge to those of the massless propagator, with the constant `1`, along every sequence of scales.
`scale_GJ`: the critical model `(l, m)` is, up to the size of the field, the model `(l/J², m/J)` with critical coupling `1`.
`weak_coupling_of`: the statement `WeakCoupling`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Scale

open DSTriviality DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm)
open DSTriviality.GS (nphi nphi_law lieb_phi cp)
open FlatTriviality

/-- The input from the renormalisation group: the profile, with a field strength close to one. -/
def RGProf : Prop := ∃ l₀ : ℝ, 0 < l₀ ∧ ∃ C : ℝ, ∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ mu : ℝ, Jc (nphi l mu) = 1 → ∃ r : ℝ, 0 < r ∧ 1 - C * l ≤ r ∧ r ≤ 1 ∧ Prof (GJ (nphi l mu) 1) r

theorem rg_prof (H : Rg.sh_MainClaimV) : RGProf := by
  obtain ⟨ls, ls0, Cr, H⟩ := H
  refine ⟨ls / 4, by positivity, 4 * Cr, fun l l0 hl mu hJ => ?_⟩
  have e : l = 4 * l / 4 := by ring
  have e2 : 2 * (mu / 2) = mu := by ring
  have hc : Critical (phiSpin (4 * l / 4) (mu / 2)) 1 := by
    rw [← e]; exact (crit_Jc l0 (mu / 2) 1).2 (by rw [e2, hJ]; rfl)
  obtain ⟨-, H⟩ := H (4 * l) (by positivity) (by linarith)
  obtain ⟨r, r0, r1, -, h⟩ := H (mu / 2) hc
  obtain ⟨-, rle, P⟩ := prof_rg (l := 4 * l) (by positivity) r0 hc h
  rw [← e, e2] at P
  refine ⟨r, r0, ?_, rle, P⟩
  have := (abs_le.1 r1).1
  linarith

/-- **Block averages for couplings that tend to zero.** -/
theorem weak_blocks (H : RGProf) {l mu : ℕ → ℝ} (hl : ∀ n, 0 < l n) (l0 : Tendsto l atTop (𝓝 0)) (hJ : ∀ n, Jc (nphi (l n) (mu n)) = 1)
    {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {m : ℕ} (hm : 1 ≤ m) (k : Z4) :
    Tendsto (fun n => BB (GJ (nphi (l n) (mu n)) 1) (L n / m) k / (L n : ℝ) ^ 6) atTop (𝓝 (1 * (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j))) := by
  obtain ⟨l₀, l₀0, C, H⟩ := H
  obtain ⟨N, hN⟩ := eventually_atTop.1 (l0.eventually_le_const l₀0)
  rw [← tendsto_add_atTop_iff_nat N]
  have hl' : ∀ n, 0 < l (n + N) := fun n => hl _
  choose r r0 r1 r2 P using fun n => H (l (n + N)) (hl _) (hN _ (Nat.le_add_left _ _)) (mu (n + N)) (hJ _)
  have hρ := fun n => nphi_law (mu := mu (n + N)) (hl' n)
  have hLi : ∀ n, DSTriviality.GS.LiebLaw (nphi (l (n + N)) (mu (n + N))) := fun n => lieb_phi (hl' n) (mu (n + N))
  have fin := fun n => fin_phi (hl' n) (mu (n + N))
  have bd := fun n => bdd_phi (hl' n) (mu (n + N))
  have nb : ∀ n, (𝓝[<] (Jc (nphi (l (n + N)) (mu (n + N))))).NeBot := fun n => nhdsLT_neBot_of_exists_lt ⟨0, Jc_pos (hρ n) (hLi n) (fin n) (bd n)⟩
  have hU := fun n => Ultrafilter.of_le (𝓝[<] (Jc (nphi (l (n + N)) (mu (n + N)))))
  choose Tc hT anti lim using fun n => ultra_Z (hρ n) (hLi n) (fin n) (bd n) (r0 n) (by rw [hJ]; exact (P n).dec) (hU n)
  have lo : ∀ n j, r n ≤ Tc n j := fun n j => (anti n).le_of_tendsto (lim n) j
  have up : ∀ n j, Tc n j ≤ 2 - Real.cos ((2 : ℝ) ^ j)⁻¹ := fun n j => by
    have := theta_up (hρ n) (hLi n) (fin n) (bd n) (hU n) (hT n) j
    rwa [hJ, NNReal.coe_one, one_mul] at this
  have rt : Tendsto r atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => 1 - C * l (n + N)) (h := fun _ => 1) ?_ tendsto_const_nhds r1 r2
    have := ((l0.comp (tendsto_add_atTop_nat N)).const_mul C).const_sub 1
    simpa using this
  have B := blocks_seq (ρ := fun n => nphi (l (n + N)) (mu (n + N))) hρ hLi fin bd (Tc := Tc) (c := r) (T := 1) (B := cIR) hU hT r0
    (fun n j => (div_le_self (r0 n).le (by linarith [Nat.cast_nonneg (α := ℝ) j])).trans (lo n j)) one_pos
    (fun i it => tendsto_of_tendsto_of_tendsto_of_le_of_le rt (cos_lim.comp it) (fun n => lo n _) fun n => up n _)
    (fun n => by
      have := Jc_S0 (hρ n) (hLi n) (fin n) (bd n)
      rw [hJ, NNReal.coe_one, one_mul] at this
      change (SS _ (Jc _) 0).toReal ≤ _
      rwa [hJ])
    (hL.comp (tendsto_add_atTop_nat N)) hm k
  refine B.congr fun n => ?_
  simp only [hJ, Function.comp_apply]

/-- **Scaling**: the critical model in units where the critical coupling is one. -/
lemma scale_GJ {l m : ℝ} (hl : 0 < l) {J : ℝ≥0} (hJ : J = Jc (nphi l m)) : Jc (nphi (l / (J : ℝ) ^ 2) (m / J)) = 1 ∧
    ∀ x, GJ (nphi l m) J x = (J : ℝ)⁻¹ * GJ (nphi (l / (J : ℝ) ^ 2) (m / J)) 1 x := by
  have J0 : (0 : ℝ) < J := by rw [hJ]; exact_mod_cast Jc_pos (nphi_law hl) (lieb_phi hl m) (fin_phi hl m) (bdd_phi hl m)
  set c := √(J : ℝ)⁻¹ with hc
  have c0 : 0 < c := Real.sqrt_pos.2 (inv_pos.2 J0)
  have c2 : c ^ 2 = (J : ℝ)⁻¹ := Real.sq_sqrt (inv_pos.2 J0).le
  have c4 : c ^ 4 * l = l / (J : ℝ) ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, c2]; field_simp
  have cm : c ^ 2 * m = m / J := by rw [c2]; field_simp
  constructor
  · have := Jc_dil hl c0 m
    rw [c4, cm, c2, ← hJ, inv_mul_cancel₀ J0.ne'] at this
    exact_mod_cast this
  · intro x
    have := SS_dil hl c0 m (J := J) (J' := 1) (by rw [c2, inv_mul_cancel₀ J0.ne']; rfl) x
    rw [c4, cm, c2] at this
    unfold GJ
    rw [this, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.2 J0).le]

lemma sg_smul (c : ℝ) (S : Z4 → ℝ) (L : ℕ) : sg (fun x => c * S x) L = c * sg S L := by
  unfold sg; rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [mul_sum]

lemma cov_smul {c : ℝ} (c0 : c ≠ 0) (S : Z4 → ℝ) (L : ℕ) (f g : Test) : cov (fun x => c * S x) L f g = cov S L f g := by
  unfold cov
  rw [sg_smul]
  have e : ∑' x : Z4, ∑' y : Z4, f (Flat.pt L x) * g (Flat.pt L y) * (c * S (x - y)) = c * ∑' x : Z4, ∑' y : Z4, f (Flat.pt L x) * g (Flat.pt L y) * S (x - y) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun y => by ring
  rw [e, mul_div_mul_left _ _ c0]

lemma qa_smul (c : ℝ) (S : Z4 → ℝ) (a : ℝ) (h : Z4 → ℝ) : S4.qa (fun x => c * S x) a h = c * S4.qa S a h := by
  unfold S4.qa S4.ph
  rw [← tsum_mul_left]
  exact tsum_congr fun q => by ring

section seq
variable {l b J : ℕ → ℝ} (s : CritSeq l b J) (q0 : Tendsto (fun n => l n / J n ^ 2) atTop (𝓝 0))

/-- The two-point function in units where the critical coupling is one. -/
noncomputable def G1 (l b J : ℕ → ℝ) (n : ℕ) : Z4 → ℝ := GJ (nphi (l n / J n ^ 2) (2 * b n / J n)) 1

include s in
lemma seq_J (n : ℕ) : J n = Jc (nphi (l n) (2 * b n)) := (crit_Jc (s.quartic n) _ _).1 (s.crit n)

include s in
lemma seq_pos (n : ℕ) : 0 < J n := by
  have hl := s.quartic n
  rw [seq_J s n]; exact_mod_cast Jc_pos (nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)

include s in
lemma seq_one (n : ℕ) : Jc (nphi (l n / J n ^ 2) (2 * b n / J n)) = 1 := by
  have := (scale_GJ (s.quartic n) (m := 2 * b n) rfl).1
  rwa [← seq_J s n] at this

include s in
lemma seq_G (n : ℕ) : GJ (nphi (l n) (2 * b n)) (Jc (nphi (l n) (2 * b n))) = fun x => (J n)⁻¹ * G1 l b J n x := by
  funext x
  have := (scale_GJ (s.quartic n) (m := 2 * b n) rfl).2 x
  rwa [← seq_J s n] at this

include s in
lemma seq_l (n : ℕ) : 0 < l n / J n ^ 2 := by have := s.quartic n; have := seq_pos s n; positivity

include s q0 in
/-- The block averages, also along subsequences of the models. -/
lemma seq_blocks {ns L : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (hL : Tendsto L atTop atTop) (H : RGProf) {m : ℕ} (hm : 1 ≤ m) (k : Z4) :
    Tendsto (fun n => BB (G1 l b J (ns n)) (L n / m) k / (L n : ℝ) ^ 6) atTop (𝓝 (1 * (((m : ℝ) ^ 6)⁻¹ * IK fun j => k j))) :=
  weak_blocks H (l := fun n => l (ns n) / J (ns n) ^ 2) (mu := fun n => 2 * b (ns n) / J (ns n)) (fun n => seq_l s (ns n)) (q0.comp hns) (fun n => seq_one s (ns n)) hL hm k

include s in
lemma seq_mono (n : ℕ) : DSTriviality.Current.Mono4 (G1 l b J n) := by
  have hl := seq_l s n
  have := mono_crit (nphi_law (mu := 2 * b n / J n) hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)
  rwa [seq_one s n] at this

include s in
lemma seq_two (n : ℕ) : Two (G1 l b J n) := by
  have hl := seq_l s n
  obtain ⟨μ, hμ⟩ := Phi4.exists_state (l := l n / J n ^ 2) (mu := 2 * b n / J n) (J := 1) (t := 0) (a := 1) hl le_rfl
  exact phi_two hl one_pos (seq_one s n).ge hμ

include s q0 in
lemma seq_cov (H : RGProf) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (f g : Test) :
    Tendsto (fun n => cov (GJ (nphi (l n) (2 * b n)) (Jc (nphi (l n) (2 * b n)))) (L n) f g) atTop (𝓝 (free f g)) := by
  refine ((S4.sg_Z (S := G1 l b J) (fun n x => ((seq_two s n).pos x).le) one_pos hL fun m hm k => seq_blocks s q0 tendsto_id hL H hm k).2 f g).congr fun n => ?_
  rw [seq_G s n, cov_smul (inv_pos.2 (seq_pos s n)).ne']

include s q0 in
/-- The sphere, for both forms of the mass. -/
lemma seq_sphere (H : RGProf) {K : ℝ → ℝ → ℝ → Site → Site → ℝ} {i : ℝ → ℝ × ℝ} (hi : ∀ t, 0 ≤ t → 0 ≤ i t ∧ (i t).1 + (i t).2 = t)
    (hK : ∀ (J : ℝ≥0) t a x y, 0 ≤ t → K J a (2 - t) x y = cp J (i t) a x y) {a t : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop (𝓝 0))
    {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hσ : ∀ n, StateK (phiSpin (l n) (b n)) (K (J n) (a n) (2 - t n)) (σ n)) :
      Tendsto (fun n => J n * a n ^ 6 * ∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (greenCov 1 1)) ∧
      ∀ h : C(S4, ℝ), Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * sphT (σ n) (a n) h φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(sphCov h h) / 2))) := by
  have hl := s.quartic
  choose μ hμ using fun n => Phi4.exists_state (l := l n) (mu := 2 * b n) (J := Jc (nphi (l n) (2 * b n))) (t := 0) (a := 1) (hl n) le_rfl
  have q := S4.qa_Z (S := G1 l b J) (seq_two s) (seq_mono s) one_pos ha a0 (fun m hm k => seq_blocks s q0 tendsto_id (S4.fl_top ha a0) H hm k) 1
  rw [one_mul] at q
  have U : Tendsto (fun n => J n * a n ^ 6 * ∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 (greenCov 1 1)) := by
    refine q.congr' ?_
    filter_upwards [ha.eventually_le_const one_pos] with n a1
    have C3 := mono_crit (nphi_law (mu := 2 * b n) (hl n)) (lieb_phi (hl n) _) (fin_phi (hl n) _) (bdd_phi (hl n) _)
    have k := S4.phi_var (hl n) (2 * b n) C3 (a0 n) a1 (hμ n) (h := 1) (M := 1) fun x => by simp
    have k2 := S4.phi_S (hl n) (2 * b n) (a0 n) a1 le_rfl (ph_state (a n) (hμ n))
    rw [← Phi4.S_eq (a0 n) a1 le_rfl (ph_state (a n) (hμ n)), k, S4.sq_unit, seq_G s n, qa_smul, ← seq_J s n] at k2
    rw [← k2]
    have := (seq_pos s n).ne'
    change a n ^ 6 * S4.qa (G1 l b J n) (a n) 1 = _
    field_simp
  have g0 : greenCov 1 1 ≠ 0 := by
    have := S4.green_pos
    unfold greenCov
    simpa using this.ne'
  obtain ⟨A, B⟩ := S4.phi_off_seq (l := l) (mu := fun n => 2 * b n) hl (t := fun n => i (t n)) ha a0 (fun n => (hi _ (t0 n)).1)
    (seq_cov s q0 H (S4.fl_top ha a0)) (μ := μ) (σ := σ) hμ
    (fun n => by
      have h := hσ n
      rw [seq_J s n] at h
      exact (phi_stateK (hl n) fun x y => hK _ (t n) (a n) x y (t0 n)).1 h)
    (by
      have := ht.mul U
      rw [zero_mul] at this
      refine this.congr fun n => ?_
      rw [(hi _ (t0 n)).2, seq_J s n])
  refine ⟨?_, B⟩
  have := A.mul U
  rw [one_mul] at this
  refine this.congr' ?_
  filter_upwards [U.eventually_ne g0] with n hn
  have h := right_ne_zero_of_mul hn
  field_simp

end seq

/-- **Weakly coupled critical models that change with the spacing.** -/
theorem weak_coupling_of (H : RGProf) : WeakCoupling := by
  intro l b J s q0
  have hl := s.quartic
  refine ⟨fun L hL μ hμ f => ?_, fun g hg x hx => ?_, fun K hK a t a0 ha t0 ht σ hσ => ?_⟩
  · have c := seq_cov s q0 H hL f f
    rw [free_eq] at c
    have b' : Tendsto (fun n => (Real.exp (-(cov (GJ (nphi (l n) (2 * b n)) (Jc (nphi (l n) (2 * b n)))) (L n) f f) / 2) : ℂ)) atTop (𝓝 (Real.exp (-(freeCov f f) / 2) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (c.neg.div_const 2))
    have := (phi_char_seq (l := l) (mu := fun n => 2 * b n) hl hL (fun n => state_nphi (hl n) (by have h := hμ n; rwa [seq_J s n] at h)) f).add b'
    rw [zero_add] at this
    refine this.congr fun n => ?_
    rw [sub_add_cancel]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change Complex.exp _ = Complex.exp _
    congr 3
    unfold phT T phSig Sig Flat.pt
    rw [one_div, inv_mul_eq_div]; rfl
  · have e : ∀ n y, J n * g n y = G1 l b J n y := fun n y => by
      have h := hg n y
      rw [seq_J s n] at h
      have := tendsto_nhds_unique h ((two_point (nphi_law (mu := 2 * b n) (hl n)) (fin_phi (hl n) _) (Jc (nphi (l n) (2 * b n))) y).congr fun k => gibbs_phi (hl n) (b n) _ _ _)
      have k := congrFun (seq_G s n) y
      rw [this]
      change J n * GJ (nphi (l n) (2 * b n)) (Jc (nphi (l n) (2 * b n))) y = _
      rw [k, mul_inv_cancel_left₀ (seq_pos s n).ne']
    simp only [e]
    exact decay_seq (G := G1 l b J) (fun n => mon_of (nphi_law (seq_l s n)) (fin_phi (seq_l s n) _ 1)) one_pos (fun ns L hns hL m hm k => seq_blocks s q0 hns hL H hm k) hx
  · rcases hK with rfl | hK
    · exact seq_sphere s q0 H (i := fun t => (0, t)) (fun t ht => ⟨⟨le_rfl, ht⟩, zero_add t⟩) (fun J t a x y _ => siteK_cp J t a x y) a0 ha t0 ht hσ
    · rw [Set.mem_singleton_iff] at hK
      subst hK
      exact seq_sphere s q0 H (i := fun t => (t, 0)) (fun _ ht => ⟨⟨ht, le_rfl⟩, add_zero _⟩) (fun J _ a x y ht => bondK_cp J ht a x y) a0 ha t0 ht hσ

end RealTime.Scale
