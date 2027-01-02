import RealTime.LatWSeq
import RealTime.LatWStatement

/-!
# Real-time correlation functions on anti-de Sitter space: theorems

`words_small : WordsSmall`; `phi_words`, `phi_words_bond`, `ising_words : WordsCrit _ _`.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Dom DSTriviality.Flat
open DSTriviality.Phi4 (Cfg)
open RealTime.AdsT (HTest PosT HalfCov GoodK SymK HD FieldLim)

section lim
variable {S : Site → ℝ} {J : ℝ} {ζ : ℝ → ℝ} {a q : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} {C : HTest → HTest → ℝ} (L : HLim S J ζ a q σ C)
include L

theorem words_of : AdsWords a q σ C := by
  intro H _ _ _ v T W E Q G K _ _ _ _ _ w EE P k E₁ P₁ X
  have Fr := wframe L Q X
  have e1 : ∀ (f : PA) (F : ℕ → Fut), (∀ n, (F n).1 = smearA (q n) (a n) f.1) → ∀ n, v n (F n) = VA L.c.ap q v n f := fun f F hF n => congrArg (v n) (Subtype.ext (hF n))
  refine ⟨fun f g hf hg F F' hF hF' z hz => ?_, fun e Co ψ A hψ hA => ?_⟩
  · refine ((conv_v (V := VA L.c.ap q v) (W := fun f : PA => w f.1) ⟨f, hf⟩).ip Fr (wevo L Q X hz _ _ (conv_v ⟨g, hg⟩))).congr fun n => ?_
    rw [e1 ⟨f, hf⟩ F hF n, e1 ⟨g, hg⟩ F' hF' n]
  · have main : ∀ (f g : PA) (F F' : ℕ → Fut), (∀ n, (F n).1 = smearA (q n) (a n) f.1) → (∀ n, (F' n).1 = smearA (q n) (a n) g.1) → ∀ l : List (ℂ × SpaceTest), (∀ p ∈ l, 0 ≤ p.1.re) →
        Tendsto (fun n => inner ℂ (v n (F n)) (word (fun h => W n (sharpA (q n) (a n) h)) (fun z => E n (z / a n)) l (v n (F' n)))) atTop (𝓝 (inner ℂ (w f.1) (word A EE l (w g.1)))) := fun f g F F' hF hF' l hl => by
      refine ((conv_v (V := VA L.c.ap q v) (W := fun f : PA => w f.1) f).ip Fr (wwords L Q X Co hψ hA l hl _ _ (conv_v g))).congr fun n => ?_
      rw [e1 f F hF n, e1 g F' hF' n]
    refine ⟨fun f g hf hg F F' hF hF' l hl => main ⟨f, hf⟩ ⟨g, hg⟩ F F' hF hF' l hl, fun l hl => ?_⟩
    have z : ∀ n, nul.1 = smearA (q n) (a n) 0 := fun n => by
      have := smearA_sub (q := q n) (L.c.ap n) 0 0
      rw [sub_self] at this; rw [← sub_self (0 : HTest)]; exact this.symm
    have t := main ⟨0, AdsT.posT_zero⟩ ⟨0, AdsT.posT_zero⟩ (fun _ => nul) (fun _ => nul) z z l hl
    have w0 : w 0 = e 0 := by
      have k0 : k 0 = 0 := by
        have := k_smul X L.hC 0 AdsT.posT_zero; rwa [zero_smul, Complex.ofReal_zero, zero_smul] at this
      have c0 : C 0 0 = 0 := by have := L.hC.smul 0 0 0; rwa [zero_smul, zero_mul] at this
      rw [Co.vec 0 AdsT.posT_zero, k0, c0]; simp
    dsimp only at t
    rw [w0, word_vac Co hA l hl, inner_smul_right, Co.ip, inner_zero_left, Complex.exp_zero, mul_one] at t
    exact t

theorem objects_of : AdsObjects a q σ C := by
  refine ⟨fun n => exists_theory (L.sym n), fun f hf n an => ⟨wA an (q n) ⟨f, hf⟩, rfl⟩, AdsT.real_time_half L.hC, ?_⟩
  intro G K _ _ _ _ _ _ w EE P k E₁ P₁ X
  obtain ⟨e, Co⟩ := coherent_exists X L.hC
  choose ψ hψ using wsharp_exists L X
  choose A hA using fun h => weylOp_exists Co (ψ h)
  exact ⟨e, Co, ψ, A, hψ, hA⟩

end lim

/-! ### Small coupling, real spacings -/

theorem hlim_two {l b r : ℝ} (hl : 0 < l) (hb : Critical (phiSpin l b) 1) (r0 : 0 < r) (z : Tendsto (Gap.zeta (phiSpin l b) 1) (𝓝[>] 0) (𝓝 r)) (hC : HalfCov Wall.two) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0))
    {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hσ : ∀ n, AdsState (phiSpin l b) (phiK 1 (-2)) (σ n)) (T : Wall.TwoLim 1 a (fun _ => 1) σ r) :
    ∃ S J ζ, HLim S J ζ a (fun _ => √(1 / (r * unit))) σ Wall.two := by
  have M := Gap.mod_phi hl b
  have G := good_phi hl b
  obtain ⟨s, t⟩ := good_all (Gap.transform_of M) (Gap.critScales_of M) hb r0 z ap a0
  have u0 := Gap.unit_pos
  have zl : Tendsto (fun n => Gap.zeta (phiSpin l b) 1 (a n)) atTop (𝓝 r) := z.comp (tendsto_nhdsWithin_iff.2 ⟨a0, Eventually.of_forall ap⟩)
  have j1 := (M.crit 1).1 hb
  have ps : ∀ n f φ, pr (smearA √(1 / (r * unit)) (a n) f) φ = (√(r * unit))⁻¹ * Gap.chiH 1 (a n) f.1 φ := fun n f φ => by rw [pr_chiH zero_le_one (ap n), div_eq_inv_mul]
  have cov : ∀ f : HTest, Wall.two f f = (r * unit)⁻¹ * (r * Gap.covA green2 f.1 f.1) := fun f => by
    unfold Wall.two; rw [Gap.covA_eq]; field_simp
  have key := hlim_of G M (K := phiK) AdsT.goodK_phi ap a0 (by rwa [← j1]) (by rwa [← j1]) (M2 := fun _ => -2) (fun _ => le_rfl) (σ := σ) (by rwa [← j1]) (q := fun _ => √(1 / (r * unit))) (fun _ => by positivity) ?_ hC (fun f => ?_) fun f => ?_
  · exact ⟨_, _, _, key⟩
  · refine ⟨2 * r / (r * unit), by positivity, ?_⟩
    rw [← j1]
    filter_upwards [zl.eventually_lt_const (show r < 2 * r by linarith), zl.eventually_const_lt r0] with n h1 h2
    rw [Real.sq_sqrt (by positivity), div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith [mul_pos r0 u0]
  · have t := T.2 1 (fun _ => f.1) (fun _ => ins f) fun _ => (√(r * unit))⁻¹
    refine (t.congr fun n => ?_).trans (le_of_eq ?_)
    · unfold chr
      refine integral_congr_ae (ae_of_all _ fun φ => ?_)
      dsimp only
      rw [ps]; simp
    · congr 3
      simp only [Finset.univ_unique, Finset.sum_singleton]
      rw [cov, ← mul_inv, Real.mul_self_sqrt (by positivity)]; ring
  · rw [cov]
    refine ((T.1 f.1 f.1 (ins f) (ins f)).const_mul (r * unit)⁻¹).congr fun n => ?_
    simp only [ps]
    rw [inv_one, one_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    have : (√(r * unit))⁻¹ * (√(r * unit))⁻¹ = (r * unit)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    dsimp only
    rw [← this]; ring

/-! ### The normalisation of the library -/

/-- The variance of the sum over a cube from below. -/
lemma sig_low {ρ ρ' : Measure ℝ} (G : Good ρ ρ') (M : Gap.Mod ρ ρ') {L : ℕ → ℕ} (L0 : ∀ n, 0 < L n) (sc : Tendsto L atTop atTop) (cr : Gap.Slow ρ (Jc ρ') fun n => 1 / L n) (tm : Tame ρ (Jc ρ') fun n => 1 / L n)
    {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (hμ : ∀ n, State ρ (Jc ρ') (μ n)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, 0 < Sig (μ n) (L n) ∧ (L n : ℝ) ^ 6 / Sig (μ n) (L n) ≤ B * (Jc ρ' / Gap.zeta ρ (Jc ρ') (1 / L n)) := by
  have ap : ∀ n, (0 : ℝ) < 1 / L n := fun n => by have := L0 n; positivity
  have a0 : Tendsto (fun n => 1 / (L n : ℝ)) atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat 1).comp sc
  have Ls := lseq G M ap a0 cr tm hμ
  set f := Gap.cub 0 with hf
  have fn : ∀ y, 0 ≤ f y := Gap.cub_nonneg 0
  have f1 : ∀ y, f y ≤ 1 := fun y => by
    change max (0 : ℝ) (min 1 _) ≤ 1
    exact max_le zero_le_one (min_le_left _ _)
  have fs : ∀ y, 1 < ‖y‖ → f y = 0 := fun y hy => by
    rw [hf, Gap.cub_eq]; exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have m0 : 0 < Gap.massless f f := by
    rw [Gap.massless_eq]
    refine mul_pos Gap.unit_pos (free_pos fn fn ?_ ?_) <;> exact ⟨0, by rw [hf, Gap.cub_one (by simp)]; exact one_ne_zero⟩
  set m := Gap.massless f f with hm
  refine ⟨2 / m, by positivity, ?_⟩
  filter_upwards [(Ls.dist f f).eventually_const_lt (show m / 2 < m by linarith), Ls.c.za] with n h1 zn
  have Jp := M.Jpos
  have l0 : (0 : ℝ) < L n := by exact_mod_cast L0 n
  set qq := qn (Jc ρ') (Gap.zeta ρ (Jc ρ')) (1 / L n) with hq
  have q2 : qq ^ 2 = Jc ρ' / Gap.zeta ρ (Jc ρ') (1 / L n) := Real.sq_sqrt (by positivity)
  have q0 : 0 ≤ qq := Real.sqrt_nonneg _
  have out : ∀ x ∉ cube (L n), sm qq (1 / L n) f x = 0 := fun x hx => by
    rw [sm_apply (ap n), fs, mul_zero]
    by_contra k
    refine hx (Fintype.mem_piFinset.2 fun i => mem_Icc.2 ?_)
    have := (norm_le_pi_norm (Gap.ptr (1 / (L n : ℝ)) x) i).trans (not_lt.1 k)
    unfold Gap.ptr at this
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ap n), one_div, inv_mul_le_iff₀ l0, mul_one] at this
    have := abs_le.1 this
    constructor <;> [exact_mod_cast this.1; exact_mod_cast this.2]
  have sg : Sig (μ n) (L n) = ∑ x ∈ cube (L n), ∑ y ∈ cube (L n), GJ ρ' (Jc ρ') (x - y) := by
    unfold Sig
    have I : ∀ x y : Site, Integrable (fun φ : Site → ℝ => φ x * φ y) (μ n : Measure (Site → ℝ)) := fun x y => (coord_mem (Ls.l2 n) x).integrable_mul (coord_mem (Ls.l2 n) y)
    simp only [sq, sum_mul_sum]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => I x y]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => I x y]
    exact sum_congr rfl fun y _ => Ls.two n x y
  have up : m / 2 < qq ^ 2 / (L n : ℝ) ^ 6 * Sig (μ n) (L n) := by
    refine h1.trans_le ?_
    rw [cv_sum _ out out, sg, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (Ls.c.S0 _)
    rw [sm_apply (ap n), sm_apply (ap n)]
    calc _ = qq ^ 2 / (L n : ℝ) ^ 6 * (f (Gap.ptr (1 / (L n : ℝ)) x) * f (Gap.ptr (1 / (L n : ℝ)) y)) := by field_simp
      _ ≤ qq ^ 2 / (L n : ℝ) ^ 6 * 1 := by gcongr; exact (mul_le_mul (f1 _) (f1 _) (fn _) zero_le_one).trans_eq (one_mul 1)
      _ = _ := mul_one _
  have c0 : 0 ≤ qq ^ 2 / (L n : ℝ) ^ 6 := by positivity
  have Sp : 0 < Sig (μ n) (L n) := by
    by_contra k
    have := mul_nonpos_of_nonneg_of_nonpos c0 (not_lt.1 k)
    linarith
  refine ⟨Sp, ?_⟩
  rw [← q2, div_le_iff₀ Sp]
  have e : 2 / m * qq ^ 2 * Sig (μ n) (L n) = 2 / m * (L n : ℝ) ^ 6 * (qq ^ 2 / (L n : ℝ) ^ 6 * Sig (μ n) (L n)) := by field_simp
  rw [e]
  calc (L n : ℝ) ^ 6 = 2 / m * (L n : ℝ) ^ 6 * (m / 2) := by field_simp
    _ ≤ _ := by gcongr

/-- **Limits of `FieldLim` at the critical coupling** satisfy the hypotheses of `HLim`, from some `n` on. -/
theorem field_hlim {ρ ρ' : Measure ℝ} (G : Good ρ ρ') (M : Gap.Mod ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K) {L : ℕ → ℕ}
    (sl : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∃ n₀, ∀ n, a n = 1 / L (n + n₀)) → Gap.Slow ρ (Jc ρ') a ∧ Tame ρ (Jc ρ') a) {M2 : ℕ → ℝ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)}
    (s : Seq ρ K (fun _ => Jc ρ') M2 L μ σ) {C : HTest → HTest → ℝ} (hC : HalfCov C) (F : FieldLim L μ σ C) : ∃ N, HLim (GJ ρ' (Jc ρ')) (Jc ρ') (Gap.zeta ρ (Jc ρ')) (fun n => 1 / L (n + N)) (fun n => qL L μ (n + N)) (fun n => σ (n + N)) C := by
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 (s.scale.eventually_gt_atTop 0)
  have sh : ∀ m, Tendsto (fun n => n + m) atTop atTop := tendsto_add_atTop_nat
  have a0 : ∀ m, Tendsto (fun n => 1 / (L (n + m) : ℝ)) atTop (𝓝 0) := fun m => (tendsto_const_div_atTop_nhds_zero_nat 1).comp (s.scale.comp (sh m))
  have ap : ∀ m, n₁ ≤ m → ∀ n, (0 : ℝ) < 1 / L (n + m) := fun m hm n => by have := h1 (n + m) (by omega); positivity
  have cr := fun m hm => sl _ (ap m hm) (a0 m) ⟨m, fun _ => rfl⟩
  obtain ⟨B, B0, hB⟩ := sig_low G M (L := fun n => L (n + n₁)) (fun n => h1 _ (by omega)) (s.scale.comp (sh n₁)) (cr n₁ le_rfl).1 (cr n₁ le_rfl).2 (μ := fun n => μ (n + n₁)) fun n => s.flat _
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 hB
  set N := n₁ + n₂ with hN
  refine ⟨N, ?_⟩
  have hh : ∀ n, 0 < Sig (μ (n + N)) (L (n + N)) ∧ (L (n + N) : ℝ) ^ 6 / Sig (μ (n + N)) (L (n + N)) ≤ B * (Jc ρ' / Gap.zeta ρ (Jc ρ') (1 / L (n + N))) := fun n => by
    have := h2 (n + n₂) (by omega); rwa [show n + n₂ + n₁ = n + N by omega] at this
  have Lp : ∀ n, 0 < L (n + N) := fun n => h1 _ (by omega)
  have ps : ∀ n f φ, pr (smearA (qL L μ (n + N)) (1 / L (n + N)) f) φ = TA (Sig (μ (n + N)) (L (n + N))) (L (n + N)) f.1 φ := fun n f φ => pr_TA (Lp n) _ f φ
  refine hlim_of G M hK (ap N (by omega)) (a0 N) (cr N (by omega)).1 (cr N (by omega)).2 (M2 := fun n => M2 (n + N)) (fun n => s.mass _) (fun n => s.ads _) (fun n => ?_) ⟨B, B0, Eventually.of_forall fun n => ?_⟩ hC (fun f => ?_) fun f => ?_
  · have := (hh n).1; have := Lp n; unfold qL; positivity
  · unfold qL; rw [div_pow, Real.sq_sqrt (hh n).1.le, ← pow_mul]; exact (hh n).2
  · refine ((field_chr F f).comp (sh N)).congr fun n => ?_
    unfold chr
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [ps]
  · refine ((F.two f f).comp (sh N)).congr fun n => ?_
    simp only [ps]; rfl

/-- The words converge along limits of `FieldLim`. -/
theorem field_words {ρ ρ' : Measure ℝ} (G : Good ρ ρ') (M : Gap.Mod ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K) {L : ℕ → ℕ}
    (sl : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∃ n₀, ∀ n, a n = 1 / L (n + n₀)) → Gap.Slow ρ (Jc ρ') a ∧ Tame ρ (Jc ρ') a) {M2 : ℕ → ℝ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)}
    (s : Seq ρ K (fun _ => Jc ρ') M2 L μ σ) {C : HTest → HTest → ℝ} (hC : HalfCov C) (F : FieldLim L μ σ C) : AdsWords (fun n => 1 / L n) (qL L μ) σ C ∧ AdsObjects (fun n => 1 / L n) (qL L μ) σ C := by
  obtain ⟨N, key⟩ := field_hlim G M hK sl s hC F
  refine ⟨?_, ?_⟩
  · intro H _ _ _ v T W E Q G' K' _ _ _ _ _ w EE P k E₁ P₁ X
    obtain ⟨t1, t2⟩ := words_of key (fun n => H (n + N)) (fun n => v (n + N)) (fun n => T (n + N)) (fun n => W (n + N)) (fun n => E (n + N)) (fun n => Q (n + N)) G' K' w EE P k E₁ P₁ X
    refine ⟨fun f g hf hg F F' hF hF' z hz => ?_, fun e Co ψ A hψ hA => ?_⟩
    · exact (tendsto_add_atTop_iff_nat N).1 (t1 f g hf hg (fun n => F (n + N)) (fun n => F' (n + N)) (fun n => hF _) (fun n => hF' _) z hz)
    · obtain ⟨t3, t4⟩ := t2 e Co ψ A hψ hA
      exact ⟨fun f g hf hg F F' hF hF' l hl => (tendsto_add_atTop_iff_nat N).1 (t3 f g hf hg (fun n => F (n + N)) (fun n => F' (n + N)) (fun n => hF _) (fun n => hF' _) l hl),
        fun l hl => (tendsto_add_atTop_iff_nat N).1 (t4 l hl)⟩
  · obtain ⟨-, -, o3, o4⟩ := objects_of key
    refine ⟨fun n => ?_, fun f hf n an => ⟨wA an _ ⟨f, hf⟩, rfl⟩, o3, o4⟩
    obtain ⟨Mb, hMb⟩ := G.bdd (Jc ρ' : ℝ).toNNReal
    have Jp := M.Jpos
    obtain ⟨U, U0, hU⟩ := hK.low (Jc ρ') (M2 n) Jp.le (s.mass n)
    exact exists_theory (sym_half G.nice (hK.le _ _ Jp.le (s.mass n)) hMb U0 hU (hK.sym _ _) (ads_lim' G (s.ads n)))

/-! ### The theorems -/

/-- **Small fixed `φ⁴` coupling**: real-time correlation functions on anti-de Sitter space converge along every sequence of spacings. -/
theorem words_small : WordsSmall := by
  obtain ⟨TT, l₀, C, l0, h⟩ := Soft.wall_free
  have hC : HalfCov Wall.two := TT.2.1.1
  refine ⟨l₀, l0, fun l lp ll => ⟨(h l lp ll).1, fun b hb => ?_⟩⟩
  obtain ⟨ex, ⟨r, r0, -, r1, z, T⟩, FL⟩ := (h l lp ll).2 b hb
  refine ⟨ex, ⟨r, r0, r1, z, fun a ap a0 σ hσ => ?_⟩, fun L μ σ s => ?_⟩
  · obtain ⟨_, _, _, H⟩ := hlim_two lp hb r0 z hC ap a0 hσ (T a ap a0 σ hσ)
    exact ⟨words_of H, objects_of H⟩
  · have M := Gap.mod_phi lp b
    have j1 := (M.crit 1).1 hb
    refine field_words (good_phi lp b) M AdsT.goodK_phi (fun a ap a0 _ => ?_) (M2 := fun _ => -2) (by rwa [← j1]) hC (FL L μ σ s)
    rw [← j1]
    exact good_all (Gap.transform_of M) (Gap.critScales_of M) hb r0 z ap a0

theorem words_crit {ρ ρ' : Measure ℝ} (G : Good ρ ρ') (M : Gap.Mod ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K) (A : AdsT.AdsTime ρ K) : WordsCrit ρ K := by
  refine ⟨M.ex, fun J hJ => ?_⟩
  obtain ⟨E, hE, sc⟩ := good_scales (Gap.transform_of M) (Gap.critScales_of M) hJ
  obtain rfl := (M.crit J).1 hJ
  refine ⟨E, hE, fun M2 L μ σ s av => ⟨(A _ M2 L μ σ s).1, fun ns C mono FL => ?_⟩⟩
  have hC := ((A _ M2 L μ σ s).2 ns C mono FL).1.1
  refine field_words G M hK (L := L ∘ ns) (fun a ap a0 ⟨n₀, hn⟩ => sc a ap a0 fun n => ?_) (M2 := M2 ∘ ns) ⟨fun n => s.crit (ns n), fun n => s.mass _, s.scale.comp mono.tendsto_atTop, fun n => s.flat _, fun n => s.ads _⟩ hC FL
  rw [hn, one_div_one_div, Nat.floor_natCast]; exact av (ns (n + n₀))

/-- **The critical `φ⁴` models on the half-space**, on most scales; mass in the site term. -/
theorem phi_words {l : ℝ} (hl : 0 < l) (b : ℝ) : WordsCrit (phiSpin l b) phiK := words_crit (good_phi hl b) (Gap.mod_phi hl b) AdsT.goodK_phi (AdsT.time_phi hl b)
/-- The same with the mass in the couplings. -/
theorem phi_words_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : WordsCrit (phiSpin l b) isingK := words_crit (good_phi hl b) (Gap.mod_phi hl b) AdsT.goodK_ising (AdsT.time_phi_bond hl b)
/-- **The critical Ising model on the half-space**, on most scales. -/
theorem ising_words : WordsCrit isingSpin isingK := words_crit good_ising Gap.mod_ising AdsT.goodK_ising AdsT.time_ising

end RealTime.Lat
