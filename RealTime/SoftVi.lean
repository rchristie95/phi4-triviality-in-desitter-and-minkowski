import RealTime.SoftVh
import RealTime.SoftStatement
import RealTime.GapHalf
/-!
# The half-space model is below the torus with a potential behind the wall
-/
set_option linter.unusedVariables false
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace RealTime.Soft.V
open Rg RealTime.Mass DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm)

open Classical in
/-- The couplings with the potential. -/
noncomputable def kV (Pv : Prof) (a t : ℝ) (x y : Z4) : ℝ := fl 1 x y + if x = y then -γV Pv a t x else 0

lemma kV_below (Pv : Prof) {a t : ℝ} (t0 : t ≤ 0) : Dom.Below 1 (kV Pv a t) fun _ => True := by
  refine ⟨fun x y _ _ h => ?_, fun x y _ _ => ?_, fun x y _ _ => ?_⟩
  · unfold kV; rw [ite_eq_right h, add_zero]; exact fl_nonneg _ _
  · unfold kV; split_ifs with h
    · linarith [γV_nn Pv t0 (a := a) x]
    · rw [add_zero]
  · unfold kV; rw [fl_symm x y]
    by_cases h : x = y
    · rw [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma gV_box {l b : ℝ} (hl : 0 < l) (Pv : Prof) (a t : ℝ) {N : ℕ} {x y : Z4} (hx : x ∈ zb N) (hy : y ∈ zb N) :
    Spin.gV (GS.nphi (l / 4) (2 * b)) (kV Pv a t) (zb N) x y = boxS l b Pv a t N x y := by
  have hl4 : 0 < l / 4 := by positivity
  unfold Spin.gV boxS
  rw [dite_eq_left ⟨hx, hy⟩, dite_eq_left ⟨hx, hy⟩]
  have q := GS.ev_avg (mu := 2 * b) hl4 (Matrix.of fun x y : zb N => kV Pv a t x y) fun φ => φ ⟨x, hx⟩ * φ ⟨y, hy⟩
  rw [show 4 * (l / 4) = l by ring] at q
  refine q.trans ?_
  have e : (Matrix.of fun x y : zb N => kV Pv a t x y) = bxS_nK (zb N) + Matrix.diagonal fun x : zb N => -γV Pv a t x := by
    ext x y
    rw [Matrix.add_apply, Matrix.diagonal_apply]
    unfold kV bxS_nK
    simp only [Matrix.of_apply, Subtype.ext_iff]
  have k := bxS_S2_diag (fun _ : zb N => l) (fun _ => 2 * b) (fun x : zb N => -γV Pv a t x) (bxS_nK (zb N)) ⟨x, hx⟩ ⟨y, hy⟩
  rw [e]
  refine k.trans ?_
  simp only [sub_neg_eq_add]

/-- **The half-space is below the whole space with a potential behind the wall** (Griffiths). -/
lemma half_box {l b : ℝ} (hl : 0 < l) (Pv : Prof) (wall : ∀ y : Fin 4 → ℝ, 0 < y 3 → Pv.f (stereo y) = 0) {a t : ℝ} (a0 : 0 < a) (t0 : t ≤ 0) {m N : ℕ} (h : m ≤ N) {x y : Z4} (hx : x ∈ half m) (hy : y ∈ half m) :
    Spin.gV (GS.nphi (l / 4) (2 * b)) (fl 1) (half m) x y ≤ boxS l b Pv a t N x y := by
  have hl4 : 0 < l / 4 := by positivity
  have sub : half m ⊆ zb N := fun z hz => mem_zb.2 ((mem_zb.1 (mem_half.1 hz).1).trans h)
  rw [← gV_box hl Pv a t (sub hx) (sub hy)]
  refine le_trans (le_of_eq ?_) (Dom.vol_mono (Dom.nadd_phi hl4 (2 * b)) (kV_below Pv t0) sub (fun _ _ => trivial) hx hy)
  unfold Spin.gV
  have : (fun a' b' : half m => fl 1 (a' : Z4) b') = fun a' b' : half m => kV Pv a t a' b' := by
    ext u v
    have hu : (0 : ℝ) < a * (u : Z4) 3 := mul_pos a0 (by exact_mod_cast (mem_half.1 u.2).2)
    unfold kV γV; rw [wall _ hu]; simp
  rw [this]

lemma scale_fin {a : ℝ} (a0 : 0 < a) {f : (Fin 4 → ℝ) → ℝ} (hf : HasCompactSupport f) : ∃ s : Finset Z4, ∀ x ∉ s, f (fun i => a * x i) = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.exists_norm_le
  refine ⟨zb ⌈R / a⌉₊, fun x hx => ?_⟩
  by_contra k
  refine hx (mem_zb.2 ?_)
  have h1 := hR _ (subset_tsupport _ k)
  refine Finset.sup_le fun i _ => ?_
  have h2 : |a * (x i : ℝ)| ≤ R := (norm_le_pi_norm (fun i => a * (x i : ℝ)) i).trans h1
  rw [abs_mul, abs_of_pos a0] at h2
  have h3 : ((x i).natAbs : ℝ) ≤ R / a := by rw [le_div_iff₀ a0, Nat.cast_natAbs, Int.cast_abs]; linarith
  exact_mod_cast h3.trans (Nat.le_ceil _)

/-- The sum over the torus is the two-point function of the torus. -/
lemma tor_sum {F : sm_Fam} (B : sm_Base F) (Pv : Prof) (a t : ℝ) (A A' : R5 → ℝ) :
    ∑ z : F.Site a, ∑ z' : F.Site a, A (stereo (bx_torY a z)) * A' (stereo (bx_torY a z')) * (bxS_w a (bxS_c z) * bxS_w a (bxS_c z') * sma_cg F Pv a t z z')
      = ∫ ω, F.lin a (smc_w3 F A a) ω * F.lin a (smc_w3 F A' a) ω ∂muV F Pv a t := by
  have i2 : ∀ z z' : F.Site a, Integrable (fun ω : F.Fld a => ω z * ω z') (muV F Pv a t) := fun z z' =>
    Rg.sh1_tame_int B.l0 _ ((Tame.coord z).mul (.coord z'))
  have e : ∀ ω : F.Fld a, F.lin a (smc_w3 F A a) ω * F.lin a (smc_w3 F A' a) ω
      = ∑ z, ∑ z', (A (stereo (bx_torY a z)) * A' (stereo (bx_torY a z')) * (bxS_w a (bxS_c z) * bxS_w a (bxS_c z'))) * (ω z * ω z') := fun ω => by
    rw [smc_linE, smc_linE, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
    have h : ∀ z : F.Site a, a ^ 3 * smc_w3 F A a z = bxS_w a (bxS_c z) * A (stereo (bx_torY a z)) := fun z => by
      unfold smc_w3 bxS_w sm_Fam.O3; show a ^ 3 * (F.Om a z ^ 3 * _) = a ^ 3 * F.Om a z ^ 3 * _; ring
    have h' : a ^ 3 * smc_w3 F A' a z' = bxS_w a (bxS_c z') * A' (stereo (bx_torY a z')) := by
      unfold smc_w3 bxS_w sm_Fam.O3; show a ^ 3 * (F.Om a z' ^ 3 * _) = a ^ 3 * F.Om a z' ^ 3 * _; ring
    rw [h, h']; ring
  simp only [e]
  rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun z' _ => (i2 z z').const_mul _]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ fun z' _ => (i2 z z').const_mul _]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [integral_const_mul]
  have : sma_cg F Pv a t z z' = ∫ ω, ω z * ω z' ∂muV F Pv a t := rfl
  rw [this]; ring

set_option maxHeartbeats 1000000 in
/-- **The half-space from above by the torus**: `f ≤ Ω³ A∘st` and `h ≤ Ω³ A'∘st`, and a potential behind the wall. -/
theorem half_le0 {F : sm_Fam} {Pv : Prof} (B : sm_Base F) {b : ℝ} (hb : Critical (phiSpin (F.l / 4) b) 1) (eν : F.νc = 2 * b - 8) (hq : 12 ≤ F.pw)
    (wall : ∀ y : Fin 4 → ℝ, 0 < y 3 → Pv.f (stereo y) = 0) {A A' : R5 → ℝ} (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hA' : ContDiff ℝ (⊤ : ℕ∞) A')
    (A0 : ∀ p : S4, 0 ≤ A p) (A0' : ∀ p : S4, 0 ≤ A' p)
    {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) (f0 : ∀ x, 0 ≤ f x) (h0 : ∀ x, 0 ≤ h x) (fA : ∀ y, f y ≤ conf y ^ 3 * A (stereo y)) (hA2 : ∀ y, h y ≤ conf y ^ 3 * A' (stereo y))
    {a t : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (hσ : ∀ n, AdsState (phiSpin (F.l / 4) b) (phiK 1 (-2)) (σ n)) (ht : ∀ᶠ n in atTop, t n ≤ 0)
    {X : ℝ} (hX : ∀ᶠ n in atTop, ∫ ω, F.lin (a n) (smc_w3 F A (a n)) ω * F.lin (a n) (smc_w3 F A' (a n)) ω ∂muV F Pv (a n) (t n) ≤ X) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ n in atTop, ∫ φ, aver (a n) f φ * aver (a n) h φ ∂(σ n : Measure (Site → ℝ)) ≤ X + ε := by
  classical
  have hl := B.l0
  have hl4 : 0 < F.l / 4 := by positivity
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  obtain ⟨M1, hM1⟩ := (isCompact_univ (X := S4)).exists_bound_of_continuousOn (f := fun p : S4 => A p) (hA.continuous.comp continuous_subtypeVal).continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_univ (X := S4)).exists_bound_of_continuousOn (f := fun p : S4 => A' p) (hA'.continuous.comp continuous_subtypeVal).continuousOn
  set M := max M1 M2 with hM
  have δ0 : 0 < ε / 2 / (1 + M ^ 2) := by positivity
  filter_upwards [hX, ha'.eventually (box_torus B Pv hb eν hq δ0), ht] with n hL hB t0
  have an := a0 n
  -- the finite sums
  obtain ⟨s1, h1⟩ := scale_fin an hf.2.1
  obtain ⟨s2, h2⟩ := scale_fin an hh.2.1
  set s := (s1 ∪ s2).filter HS with hs
  have ins : ∀ {g : (Fin 4 → ℝ) → ℝ}, Inside g → ∀ x : Z4, ¬HS x → g (fun i => a n * x i) = 0 := fun {g} hg x hx => by
    by_contra k
    have h : 0 < a n * (x 3 : ℝ) := hg.2.2 (subset_tsupport _ k)
    exact hx (by have := (mul_pos_iff_of_pos_left an).1 h; exact_mod_cast this)
  have o1 : ∀ x ∉ s, f (fun i => a n * x i) = 0 := fun x hx => by
    by_cases k : HS x
    · exact h1 x fun q => hx (Finset.mem_filter.2 ⟨Finset.mem_union_left _ q, k⟩)
    · exact ins hf x k
  have o2 : ∀ x ∉ s, h (fun i => a n * x i) = 0 := fun x hx => by
    by_cases k : HS x
    · exact h2 x fun q => hx (Finset.mem_filter.2 ⟨Finset.mem_union_right _ q, k⟩)
    · exact ins hh x k
  have c : ∀ {q : (Fin 4 → ℝ) → ℝ}, (∀ x ∉ s, q (fun i => a n * x i) = 0) → aver (a n) q = Dom.lin s fun x => a n ^ 3 * q fun i => a n * x i := fun {q} o => by
    ext φ
    unfold aver Dom.lin
    rw [tsum_eq_sum (s := s) fun x hx => by rw [o x hx, zero_mul], Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [c o1, c o2]
  have N := (good_phi hl4 b).nice
  obtain ⟨MM, hMM⟩ := (good_phi hl4 b).bdd 1
  have pk : ∀ x y, HS x → HS y → phiK 1 (-2) x y = fl 1 x y := fun x y hx hy => by
    unfold phiK fl
    simp only [nbr_iff]
    split_ifs <;> simp
  have H : Dom.Below 1 (phiK 1 (-2)) HS := ⟨fun x y hx hy _ => by rw [pk x y hx hy]; exact fl_nonneg _ _, fun x y hx hy => (pk x y hx hy).le, fun x y hx hy => by rw [pk x y hx hy, pk y x hy hx]; exact fl_symm _ _⟩
  obtain ⟨m, hm, st⟩ := hσ n
  have hV : Dom.Exh HS fun i => half (m i) := exh_half hm
  have l : Tendsto (fun i => Dom.law N.law (phiK 1 (-2)) (half (m i))) atTop (𝓝 (σ n)) := (lim_iff N (good_phi hl4 b).same).2 st
  refine le_of_tendsto (Dom.lim_loc N H hMM hV l ((Dom.lin_loc s _).mul (Dom.lin_loc s _))).2 ?_
  filter_upwards [hV.sub (s := s) fun x hx => (Finset.mem_filter.1 hx).2] with i hi
  rw [law_two2 N.law _ _ hi]
  set Nn := max (m i) (F.L ^ F.N (a n)) with hNn
  have W0 : ∀ x : Z4, 0 < cf (a n) x := fun x => bx_cf_pos _ x
  set u : Z4 → ℝ := fun x => A (stereo fun i => a n * x i) with hu
  set u' : Z4 → ℝ := fun x => A' (stereo fun i => a n * x i) with hu'
  have bu : ∀ x, 0 ≤ u x ∧ u x ≤ M := fun x => ⟨A0 _, (le_abs_self _).trans ((hM1 (stereo fun i => a n * x i) trivial).trans (le_max_left _ _))⟩
  have bu' : ∀ x, 0 ≤ u' x ∧ u' x ≤ M := fun x => ⟨A0' _, (le_abs_self _).trans ((hM2 (stereo fun i => a n * x i) trivial).trans (le_max_right _ _))⟩
  have T := hB (t n) t0 Nn (le_max_right _ _) u u' M bu bu'
  have hg : ∀ x ∈ s, ∀ y ∈ s, Spin.gV (GS.nphi (F.l / 4) (2 * b)) (phiK 1 (-2)) (half (m i)) x y ≤ boxS F.l b Pv (a n) (t n) Nn x y := fun x hx y hy => by
    have ek : Spin.gV (GS.nphi (F.l / 4) (2 * b)) (phiK 1 (-2)) (half (m i)) x y = Spin.gV (GS.nphi (F.l / 4) (2 * b)) (fl 1) (half (m i)) x y := by
      unfold Spin.gV
      have : (fun a b : half (m i) => phiK 1 (-2) a b) = fun a b : half (m i) => fl 1 a b := by ext a b; exact pk _ _ (hV.1 i a a.2) (hV.1 i b b.2)
      rw [this]
    rw [ek]; exact half_box hl Pv wall an t0 (le_max_left _ _) (hi hx) (hi hy)
  have gn : ∀ x y, 0 ≤ boxS F.l b Pv (a n) (t n) Nn x y := fun x y => by unfold boxS; split_ifs; exacts [S2_nonneg (fun _ => hl) bxS_nK_nn _ _, le_rfl]
  have sub : s ⊆ zb Nn := fun z hz => mem_zb.2 ((mem_zb.1 (mem_half.1 (hi hz)).1).trans (le_max_left _ _))
  have w1 : ∀ x : Z4, a n ^ 3 * f (fun i => a n * x i) ≤ u x * bxS_w (a n) x := fun x => by
    have := mul_le_mul_of_nonneg_left (fA fun i => a n * x i) (show 0 ≤ a n ^ 3 by positivity)
    refine this.trans (le_of_eq ?_)
    show a n ^ 3 * (cf (a n) x ^ 3 * u x) = u x * (a n ^ 3 * cf (a n) x ^ 3); ring
  have w2 : ∀ x : Z4, a n ^ 3 * h (fun i => a n * x i) ≤ u' x * bxS_w (a n) x := fun x => by
    have := mul_le_mul_of_nonneg_left (hA2 fun i => a n * x i) (show 0 ≤ a n ^ 3 by positivity)
    refine this.trans (le_of_eq ?_)
    show a n ^ 3 * (cf (a n) x ^ 3 * u' x) = u' x * (a n ^ 3 * cf (a n) x ^ 3); ring
  have f1 : ∀ x : Z4, 0 ≤ a n ^ 3 * f (fun i => a n * x i) := fun x => mul_nonneg (by positivity) (f0 _)
  have f2 : ∀ x : Z4, 0 ≤ a n ^ 3 * h (fun i => a n * x i) := fun x => mul_nonneg (by positivity) (h0 _)
  have p1 : ∀ x y : Z4, 0 ≤ u x * u' y * (bxS_w (a n) x * bxS_w (a n) y * boxS F.l b Pv (a n) (t n) Nn x y) := fun x y =>
    mul_nonneg (mul_nonneg (bu x).1 (bu' y).1) (mul_nonneg (mul_nonneg (bxS_w_nn an x) (bxS_w_nn an y)) (gn x y))
  have k1 : ∑ x ∈ s, ∑ y ∈ s, a n ^ 3 * f (fun i => a n * x i) * (a n ^ 3 * h (fun i => a n * y i)) * Spin.gV (GS.nphi (F.l / 4) (2 * b)) (phiK 1 (-2)) (half (m i)) x y
      ≤ ∑ x ∈ zb Nn, ∑ y ∈ zb Nn, u x * u' y * (bxS_w (a n) x * bxS_w (a n) y * boxS F.l b Pv (a n) (t n) Nn x y) := by
    calc _ ≤ ∑ x ∈ s, ∑ y ∈ s, u x * u' y * (bxS_w (a n) x * bxS_w (a n) y * boxS F.l b Pv (a n) (t n) Nn x y) := by
          refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
          calc _ ≤ a n ^ 3 * f (fun i => a n * x i) * (a n ^ 3 * h (fun i => a n * y i)) * boxS F.l b Pv (a n) (t n) Nn x y := mul_le_mul_of_nonneg_left (hg x hx y hy) (mul_nonneg (f1 x) (f2 y))
            _ ≤ u x * bxS_w (a n) x * (u' y * bxS_w (a n) y) * boxS F.l b Pv (a n) (t n) Nn x y :=
              mul_le_mul_of_nonneg_right (mul_le_mul (w1 x) (w2 y) (f2 y) ((f1 x).trans (w1 x))) (gn x y)
            _ = _ := by ring
      _ ≤ ∑ x ∈ s, ∑ y ∈ zb Nn, u x * u' y * (bxS_w (a n) x * bxS_w (a n) y * boxS F.l b Pv (a n) (t n) Nn x y) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg sub fun y _ _ => p1 x y
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun x _ _ => Finset.sum_nonneg fun y _ => p1 x y
  refine k1.trans (T.trans ?_)
  have ts : ∑ z : F.Site (a n), ∑ z' : F.Site (a n), u (bxS_c z) * u' (bxS_c z') * (bxS_w (a n) (bxS_c z) * bxS_w (a n) (bxS_c z') * sma_cg F Pv (a n) (t n) z z') = _ := tor_sum B Pv (a n) (t n) A A'
  rw [ts]
  have sm : ε / 2 / (1 + M ^ 2) * M ^ 2 ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg M]
  linarith

/-- **The same with the limit**: `A = -Δ_S G + 2G - 2τ v G + E` and `A' = -Δ_S G' + 2G'`; then `limsup ⟨Φ(f)Φ(h)⟩ ≤ r (∫ A' G + ∫ E G')`. -/
theorem half_le {F : sm_Fam} {Pv : Prof} (B : sm_Base F) (BN : BaseV F Pv) {b : ℝ} (hb : Critical (phiSpin (F.l / 4) b) 1) (eν : F.νc = 2 * b - 8) (hq : 12 ≤ F.pw)
    (wall : ∀ y : Fin 4 → ℝ, 0 < y 3 → Pv.f (stereo y) = 0) {G G' A A' E : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hG' : ContDiff ℝ (⊤ : ℕ∞) G') (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hA' : ContDiff ℝ (⊤ : ℕ∞) A')
    (hE : ContDiff ℝ (⊤ : ℕ∞) E) {τ : ℝ} (e : ∀ p : S4, A p = -sphLap G p + 2 * G p - 2 * τ * (Pv.f p * G p) + E p) (e' : ∀ p : S4, A' p = -sphLap G' p + 2 * G' p)
    (τ0 : τ ≤ 0) (τ1 : -Pv.Λ ≤ 2 * τ) (A0 : ∀ p : S4, 0 ≤ A p) (A0' : ∀ p : S4, 0 ≤ A' p) (E0 : ∀ p : S4, 0 ≤ E p)
    {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) (f0 : ∀ x, 0 ≤ f x) (h0 : ∀ x, 0 ≤ h x) (fA : ∀ y, f y ≤ conf y ^ 3 * A (stereo y)) (hA2 : ∀ y, h y ≤ conf y ^ 3 * A' (stereo y))
    {a : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (hσ : ∀ n, AdsState (phiSpin (F.l / 4) b) (phiK 1 (-2)) (σ n)) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ n in atTop, ∫ φ, aver (a n) f φ * aver (a n) h φ ∂(σ n : Measure (Site → ℝ)) ≤ F.r * (∫ p : S4, A' p * G p ∂area + ∫ p : S4, E p * G' p ∂area) + ε := by
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩
  set t : ℕ → ℝ := fun n => 2 * τ * F.zs (a n) / F.ra (a n) with ht
  have ev := ha'.eventually (sm_ev B)
  have hτ : ∀ᶠ n in atTop, F.tau (a n) (t n) = τ := by
    filter_upwards [ev] with n ev
    have r0 : 0 < F.ra (a n) := by linarith [ev.2.2.1]
    have z0 := ev.2.2.2.2.1
    simp only [ht]; unfold sm_Fam.tau; field_simp
  have ht0 : ∀ᶠ n in atTop, t n ≤ 0 := by
    filter_upwards [ev] with n ev
    have r0 : 0 < F.ra (a n) := by linarith [ev.2.2.1]
    have z0 := ev.2.2.2.2.1
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) z0.le) r0.le
  have hA1 : ContDiff ℝ (⊤ : ℕ∞) fun p => A p - E p := hA.sub hE
  have L1 := tor_bil B BN hG hA1 hA' (τ := τ) (fun p => by rw [e p]; ring) a0 ha τ0 τ1 hτ
  have L2 := tor_bil B BN hG' hA' hE (τ := 0) (fun p => by rw [e' p]; ring) (t := fun _ => 0) a0 ha le_rfl (by linarith [Pv.Λ1]) (Eventually.of_forall fun n => by unfold sm_Fam.tau; simp)
  have L := L1.add L2
  rw [← mul_add] at L
  have hX : ∀ᶠ n in atTop, ∫ ω, F.lin (a n) (smc_w3 F A (a n)) ω * F.lin (a n) (smc_w3 F A' (a n)) ω ∂muV F Pv (a n) (t n) ≤ F.r * (∫ p : S4, A' p * G p ∂area + ∫ p : S4, E p * G' p ∂area) + ε / 2 := by
    filter_upwards [L.eventually (Iic_mem_nhds (show _ < F.r * (∫ p : S4, A' p * G p ∂area + ∫ p : S4, E p * G' p ∂area) + ε / 2 by linarith)), ht0] with n hn t0
    refine le_trans ?_ hn
    have an := a0 n
    rw [← tor_sum B Pv (a n) (t n) A A', ← tor_sum B Pv (a n) (t n) (fun p => A p - E p) A', ← tor_sum B Pv (a n) 0 A' E, Finset.sum_comm (f := fun z z' => A' (stereo (bx_torY (a n) z)) * E (stereo (bx_torY (a n) z')) * _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z' _ => ?_
    have c0 := cg_le (Pv := Pv) B t0 z z'
    have c1 : Rg.sma_cg F (a n) 0 z z' = sma_cg F Pv (a n) 0 z' z := by
      unfold Rg.sma_cg sma_cg smb_G
      have : (F.T 0).mass F.νc (a n) 0 = massV F Pv (a n) 0 := by ext x; show F.νc - 0 * a n ^ 2 * F.Om (a n) x ^ 2 * 1 + a n ^ 2 * F.w (a n) x = F.νc - 0 * a n ^ 2 * Wq F Pv (a n) x + a n ^ 2 * F.w (a n) x; ring
      rw [this]; simp only [mul_comm]
    rw [c1] at c0
    have w := mul_nonneg (bxS_w_nn an (bxS_c z)) (bxS_w_nn an (bxS_c z'))
    have k := mul_le_mul_of_nonneg_left c0 (mul_nonneg (mul_nonneg (E0 (stereo (bx_torY (a n) z))) (A0' (stereo (bx_torY (a n) z')))) w)
    nlinarith [k]
  filter_upwards [half_le0 B hb eν hq wall hA hA' A0 A0' hf hh f0 h0 fA hA2 a0 ha hσ ht0 hX (half_pos ε0)] with n hn
  linarith
end RealTime.Soft.V
