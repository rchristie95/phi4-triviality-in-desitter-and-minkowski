import RealTime.LatWMain
import RealTime.LatWFour
import RealTime.LatWStatement3

/-!
# Two-point functions of the field itself at real times: theorems

`small_two_point : SmallTwoPoint`, `phi_two_point`, `ising_two_point : CritTwoPoint _`; `small_ads_two : SmallAdsTwo`, `phi_ads_two`, `phi_ads_two_bond`, `ising_ads_two : CritAdsTwo _ _`.
-/

open Finset Filter Topology MeasureTheory
open scoped ComplexConjugate
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Dom DSTriviality.Flat
open RealTime.AdsT (HTest PosT HalfCov GoodK HD FieldLim)

/-! ### Minkowski space -/

lemma is_sharp_smul {h : Test3} {ψ : OnePart} (H : IsSharp h ψ) (c : ℝ) : IsSharp (c • h) ((c : ℂ) • ψ) := by
  unfold IsSharp at *
  filter_upwards [H, Lp.coeFn_smul (c : ℂ) ψ] with p h1 h2
  rw [h2, Pi.smul_apply, h1, smul_eq_mul, mul_left_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]; push_cast; ring

lemma is_sharp_unique {h : Test3} {ψ ψ' : OnePart} (H : IsSharp h ψ) (H' : IsSharp h ψ') : ψ = ψ' := Lp.ext (H.trans H'.symm)

/-- The evolution of the free massless field at real times in momentum space. -/
lemma evo_ip {k : Test → OnePart} {w : Schw → OnePart} {U : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ → OnePart →L[ℂ] OnePart} {E₁ : ℂ → OnePart →L[ℂ] OnePart} (O : OneParticle k w U E₁) (ψ ψ' : OnePart) (s : ℝ) :
    inner ℂ ψ (E₁ (Complex.I * s) ψ') = ∫ p, conj (ψ p) * (Complex.exp (-(Complex.I * (s * ‖p‖ : ℝ))) * ψ' p) ∂cone := by
  rw [ip_eq, ← O.U_time]
  have L1 : Lorentz (1 : Matrix (Fin 4) (Fin 4) ℝ) := by constructor <;> simp
  refine integral_congr_ae ?_
  filter_upwards [O.U_eq (timeVec (-s)) 1 L1 ψ'] with p hp
  rw [hp]
  have a : act (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ p = p := by
    rw [inv_one, act, Matrix.one_mulVec]; ext i; fin_cases i <;> rfl
  have b : spatial (timeVec (-s)) = 0 := by ext i; fin_cases i <;> rfl
  rw [a, wave, b, inner_zero_left, sub_zero, timeVec, Pi.single_eq_same]
  congr 3; push_cast; ring

theorem two_point_mink {ρ ρ' : Measure ℝ} (Gd : Good ρ ρ') (M : Gap.Mod ρ ρ') {J : ℝ} (hJ : Critical ρ J) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0)) (cr : Gap.Slow ρ J a) (tm : Tame ρ J a) : TwoPointMink ρ J a := by
  intro μ hμ H _ _ _ v T W E Q
  have LL := lattice_limit Gd M hJ ap a0 cr tm
  obtain rfl := (M.crit J).1 hJ
  have L := lseq Gd M ap a0 cr tm hμ
  have Jp := M.Jpos
  obtain ⟨Mb, hMb⟩ := Gd.bdd (Jc ρ' : ℝ).toNNReal
  have F : ∀ n, Four (fun _ => True) (μ n) := fun n => by
    have l := state_lim Gd Jp.le (hμ n)
    exact four_lim Gd.nice (below_fl _) hMb l l
  refine ⟨fun n u => field_ex (F n) (Q n) u, fun h h' ψ ψ' hψ hψ' x x' hx hx' s => ?_⟩
  obtain ⟨k, w, U, E₁, O, G, i1, i2, i3, e, EE, Γ, Φ, FF, χ, A, hχ, hA⟩ := limit_exists
  rw [← evo_ip O]
  have bd : ∀ h : Test3, ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∫ φ, pr (atZero (sharp (Jc ρ') (Gap.zeta ρ (Jc ρ') (a n)) (a n) h)) φ ^ 4 ∂(μ n : Measure (Site → ℝ)) ≤ B ^ 2 := fun h =>
    four_bdd F L.l2 ap (J := fun _ => Jc ρ') (z := fun n => Gap.zeta ρ (Jc ρ') (a n)) (fun _ _ _ => trivial) (L.sharp_bdd _) (L.sharp_bdd _)
  refine two_of_words F Q (ζ := fun n => Complex.I * s / a n) (fun n => by rw [Complex.div_ofReal_re]; simp) (bd h) (bd h') hx hx' (a := (‖ψ‖ : ℂ) ^ 2) (b := (‖ψ'‖ : ℂ) ^ 2) fun t r => ?_
  have l := (LL μ hμ H v T W E Q k w U E₁ O G e EE Γ Φ FF χ A hχ hA).2 [(s, (-t) • h), (0, r • h')]
  have e1 : χ ((-t) • h) = ((-t : ℝ) : ℂ) • ψ := is_sharp_unique (hχ _) (is_sharp_smul hψ _)
  have e2 : χ (r • h') = (r : ℂ) • ψ' := is_sharp_unique (hχ _) (is_sharp_smul hψ' _)
  refine (l.congr fun n => ?_).trans (le_of_eq ?_)
  · simp only [List.map_cons, List.map_nil, word, List.prod_cons, List.prod_nil, sharp_smul (ap n), Complex.ofReal_zero, mul_zero, zero_div]
  · congr 2
    simp only [wick, created, e1, e2, map_zero, add_zero, inner_zero_right, norm_smul, inner_smul_left, inner_smul_right, map_smul, Complex.norm_real, Real.norm_eq_abs, Complex.conj_ofReal]
    have h1 : ((|-t| : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by rw [abs_neg]; norm_cast; exact sq_abs t
    have h2 : ((|r| : ℝ) : ℂ) ^ 2 = (r : ℂ) ^ 2 := by norm_cast; exact sq_abs r
    push_cast
    rw [mul_pow, mul_pow, h1, h2]; ring

theorem crit_two_point {ρ ρ' : Measure ℝ} (G : Good ρ ρ') (M : Gap.Mod ρ ρ') : CritTwoPoint ρ := by
  refine ⟨M.ex, fun J hJ => ⟨?_, ?_⟩⟩
  · obtain rfl := (M.crit J).1 hJ; exact M.ex2
  · obtain ⟨E, hE, sc⟩ := good_scales (Gap.transform_of M) (Gap.critScales_of M) hJ
    exact ⟨E, hE, fun a ap a0 av => two_point_mink G M hJ ap a0 (sc a ap a0 av).1 (sc a ap a0 av).2⟩

/-- **The critical `φ⁴` models**: the two-point function at real times on most scales. -/
theorem phi_two_point {l : ℝ} (hl : 0 < l) (b : ℝ) : CritTwoPoint (phiSpin l b) := crit_two_point (good_phi hl b) (Gap.mod_phi hl b)
/-- **The critical Ising model.** -/
theorem ising_two_point : CritTwoPoint isingSpin := crit_two_point good_ising Gap.mod_ising

/-- **Small fixed coupling**: the two-point function at real times converges along every sequence of spacings. -/
theorem small_two_point : SmallTwoPoint := by
  obtain ⟨l₀, l0, h⟩ := small_real_time
  refine ⟨l₀, l0, fun l lp ll => ⟨(h l lp ll).1, fun b hb => ?_⟩⟩
  obtain ⟨ex, ⟨r, r0, r1, z⟩, -⟩ := (h l lp ll).2 b hb
  have M := Gap.mod_phi lp b
  refine ⟨ex, fun a ap a0 => ?_⟩
  obtain ⟨s, t⟩ := good_all (Gap.transform_of M) (Gap.critScales_of M) hb r0 z ap a0
  exact two_point_mink (good_phi lp b) M hb ap a0 s t

/-! ### Anti-de Sitter space -/

lemma four_half {ρ ρ' : Measure ℝ} (G : Good ρ ρ') (M : Gap.Mod ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K) {M2 : ℝ} (hM : -2 ≤ M2) {σ : ProbabilityMeasure (Site → ℝ)} (hσ : AdsState ρ (K (Jc ρ') M2) σ) : Four HD σ := by
  have Jp := M.Jpos
  obtain ⟨Mb, hMb⟩ := G.bdd (Jc ρ' : ℝ).toNNReal
  obtain ⟨μ, hμ⟩ := M.ex2
  exact four_lim G.nice (hK.le _ _ Jp.le hM) hMb (ads_lim' G hσ) (state_lim G Jp.le hμ)

lemma ads_sharp_smul {C : HTest → HTest → ℝ} {G K : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] {w : HTest → G} {EE : ℂ → G →L[ℂ] G} {P : (Fin 3 → ℝ) → G →L[ℂ] G}
    {k : HTest → K} {E₁ : ℂ → K →L[ℂ] K} {P₁ : (Fin 3 → ℝ) → K →L[ℂ] K} (X : AdsT.Theory C w EE P k E₁ P₁) (hC : HalfCov C) {h h' : SpaceTest} {ψ : K} (H : IsAdsSharp k h ψ) (c : ℝ) (e : h'.1 = c • h.1) : IsAdsSharp k h' ((c : ℂ) • ψ) := by
  refine (H.const_smul (c : ℂ)).congr fun ε => ?_
  rw [← k_smul X hC c (tenA_pos ε h)]
  congr 1
  refine AdsT.ext_val fun y => ?_
  change c * (bump ε (y 0) * h.1 (Fin.tail y)) = bump ε (y 0) * h'.1 (Fin.tail y)
  rw [e, CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]; ring

/-- A multiple of a test function on space. -/
def stm (c : ℝ) (h : SpaceTest) : SpaceTest := ⟨c • h.1, (tsupport_smul_subset_right (fun _ : Fin 3 → ℝ => c) h.1).trans h.2⟩

lemma lo_stm (c : ℝ) (h : SpaceTest) : lo (stm c h) = c • lo h := by
  ext y
  change (y 2 ^ 3)⁻¹ * (c • h.1) y = c * ((y 2 ^ 3)⁻¹ * h.1 y)
  rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]; ring

theorem two_of_hlim {S : Site → ℝ} {J : ℝ} {ζ : ℝ → ℝ} {a q : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} {C : HTest → HTest → ℝ} (L : HLim S J ζ a q σ C) (F : ∀ n, Four HD (σ n)) : AdsTwo a q σ C := by
  intro H _ _ _ v T W E Q
  refine ⟨fun n u => field_ex (F n) (Q n) u, ?_⟩
  intro G K _ _ _ _ _ _ w EE P k E₁ P₁ X h h' ψ ψ' hψ hψ' x x' hx hx' z hz
  have ap := L.c.ap
  obtain ⟨e, Co, χ, A, hχ, hA⟩ := (objects_of L).2.2.2 G K w EE P k E₁ P₁ X
  have bd : ∀ h : SpaceTest, ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∫ φ, pr (atZero (sharpA (q n) (a n) h)) φ ^ 4 ∂(σ n : Measure (Site → ℝ)) ≤ B ^ 2 := fun h => by
    simp only [fun n => sharpA_eq (L.q0 n).le (a n) h]
    have h1 : Half3 (pp (lo h)) := fun y hy => lo_half h y fun e => hy (by rw [pp_apply, e, max_self])
    have h2 : Half3 (pp (-lo h)) := fun y hy => lo_half h y fun e => hy (by rw [pp_apply, show (-lo h) y = -lo h y from rfl, e, neg_zero, max_self])
    refine four_bdd F L.l2 ap (J := fun n => q n ^ 2) (z := fun _ => 1) (fun n p hp => ?_) (L.toHSeq.sharp_bdd h1) (L.toHSeq.sharp_bdd h2)
    have := lo_half h _ hp
    have : (0 : ℝ) < p 2 := by have a := ap n; exact pos_of_mul_pos_right this a.le
    change 0 < p 2
    exact_mod_cast this
  refine two_of_words F Q (ζ := fun n => z / a n) (fun n => ?_) (bd h) (bd h') hx hx' (a := (‖ψ‖ : ℂ) ^ 2) (b := (‖ψ'‖ : ℂ) ^ 2) fun t r => ?_
  · rw [Complex.div_ofReal_re]; exact div_nonneg hz (ap n).le
  have l := ((words_of L H v T W E Q G K w EE P k E₁ P₁ X).2 e Co χ A hχ hA).2 [(z, stm (-t) h), (0, stm r h')] (by simp [hz])
  have e1 : χ (stm (-t) h) = ((-t : ℝ) : ℂ) • ψ := tendsto_nhds_unique (hχ _) (ads_sharp_smul X L.hC hψ _ rfl)
  have e2 : χ (stm r h') = (r : ℂ) • ψ' := tendsto_nhds_unique (hχ _) (ads_sharp_smul X L.hC hψ' _ rfl)
  have s1 : ∀ n c (h : SpaceTest), sharpA (q n) (a n) (stm c h) = c • sharpA (q n) (a n) h := fun n c h => by rw [sharpA_eq (L.q0 n).le, sharpA_eq (L.q0 n).le, lo_stm, sharp_smul (ap n)]
  refine (l.congr fun n => ?_).trans (le_of_eq ?_)
  · simp only [List.map_cons, List.map_nil, word, List.prod_cons, List.prod_nil, s1, zero_div]
  · congr 2
    simp only [wickA, createdA, e1, e2, map_zero, add_zero, inner_zero_right, norm_smul, inner_smul_left, inner_smul_right, map_smul, Complex.norm_real, Real.norm_eq_abs, Complex.conj_ofReal]
    have h1 : ((|-t| : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by rw [abs_neg]; norm_cast; exact sq_abs t
    have h2 : ((|r| : ℝ) : ℂ) ^ 2 = (r : ℂ) ^ 2 := by norm_cast; exact sq_abs r
    push_cast
    rw [mul_pow, mul_pow, h1, h2]; ring

lemma two_shift {a q : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} {C : HTest → HTest → ℝ} (F : ∀ n, Four HD (σ n)) (N : ℕ) (h : AdsTwo (fun n => a (n + N)) (fun n => q (n + N)) (fun n => σ (n + N)) C) : AdsTwo a q σ C := by
  intro H _ _ _ v T W E Q
  refine ⟨fun n u => field_ex (F n) (Q n) u, ?_⟩
  intro G K _ _ _ _ _ _ w EE P k E₁ P₁ X h1 h2 ψ ψ' hψ hψ' x x' hx hx' z hz
  exact (tendsto_add_atTop_iff_nat N).1 ((h (fun n => H (n + N)) (fun n => v (n + N)) (fun n => T (n + N)) (fun n => W (n + N)) (fun n => E (n + N)) (fun n => Q (n + N))).2 G K w EE P k E₁ P₁ X h1 h2 ψ ψ' hψ hψ'
    (fun n => x (n + N)) (fun n => x' (n + N)) (fun n => hx _) (fun n => hx' _) z hz)

/-- **Small fixed `φ⁴` coupling on anti-de Sitter space**: the two-point function at real times converges along every sequence of spacings. -/
theorem small_ads_two : SmallAdsTwo := by
  obtain ⟨TT, l₀, C, l0, h⟩ := Soft.wall_free
  have hC : HalfCov Wall.two := TT.2.1.1
  refine ⟨l₀, l0, fun l lp ll => ⟨(h l lp ll).1, fun b hb => ?_⟩⟩
  obtain ⟨-, ⟨r, r0, -, r1, z, T⟩, FL⟩ := (h l lp ll).2 b hb
  have M := Gap.mod_phi lp b
  have G := good_phi lp b
  have j1 := (M.crit 1).1 hb
  have F : ∀ σ, AdsState (phiSpin l b) (phiK 1 (-2)) σ → Four HD σ := fun σ hσ => four_half G M (K := phiK) AdsT.goodK_phi (M2 := -2) le_rfl (by rwa [← j1])
  refine ⟨⟨r, r0, r1, z, fun a ap a0 σ hσ => ?_⟩, fun L μ σ s => ?_⟩
  · obtain ⟨_, _, _, H⟩ := hlim_two lp hb r0 z hC ap a0 hσ (T a ap a0 σ hσ)
    exact two_of_hlim H fun n => F _ (hσ n)
  · obtain ⟨N, H⟩ := field_hlim G M AdsT.goodK_phi (L := L) (fun a ap a0 _ => by rw [← j1]; exact good_all (Gap.transform_of M) (Gap.critScales_of M) hb r0 z ap a0) (M2 := fun _ => -2) (μ := μ) (σ := σ) (by rwa [← j1]) hC (FL L μ σ s)
    exact two_shift (fun n => F _ (s.ads n)) N (two_of_hlim H fun n => F _ (s.ads _))

theorem crit_ads_two {ρ ρ' : Measure ℝ} (G : Good ρ ρ') (M : Gap.Mod ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K) (A : AdsT.AdsTime ρ K) : CritAdsTwo ρ K := by
  refine ⟨M.ex, fun J hJ => ?_⟩
  obtain ⟨E, hE, sc⟩ := good_scales (Gap.transform_of M) (Gap.critScales_of M) hJ
  obtain rfl := (M.crit J).1 hJ
  refine ⟨E, hE, fun M2 L μ σ s av ns C mono FL => ?_⟩
  have hC := ((A _ M2 L μ σ s).2 ns C mono FL).1.1
  have F : ∀ n, Four HD (σ n) := fun n => four_half G M hK (s.mass n) (s.ads n)
  obtain ⟨N, H⟩ := field_hlim G M hK (L := L ∘ ns) (fun a ap a0 ⟨n₀, hn⟩ => sc a ap a0 fun n => by rw [hn, one_div_one_div, Nat.floor_natCast]; exact av (ns (n + n₀))) (M2 := M2 ∘ ns) (μ := μ ∘ ns) (σ := σ ∘ ns)
    ⟨fun n => s.crit (ns n), fun n => s.mass _, s.scale.comp mono.tendsto_atTop, fun n => s.flat _, fun n => s.ads _⟩ hC FL
  exact two_shift (fun n => F _) N (two_of_hlim H fun n => F _)

theorem phi_ads_two {l : ℝ} (hl : 0 < l) (b : ℝ) : CritAdsTwo (phiSpin l b) phiK := crit_ads_two (good_phi hl b) (Gap.mod_phi hl b) AdsT.goodK_phi (AdsT.time_phi hl b)
theorem phi_ads_two_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : CritAdsTwo (phiSpin l b) isingK := crit_ads_two (good_phi hl b) (Gap.mod_phi hl b) AdsT.goodK_ising (AdsT.time_phi_bond hl b)
theorem ising_ads_two : CritAdsTwo isingSpin isingK := crit_ads_two good_ising Gap.mod_ising AdsT.goodK_ising AdsT.time_ising

end RealTime.Lat
