import RealTime.LatWLim
import RealTime.LatScale
import RealTime.SoftUpper

/-!
# The critical models on the half-space

`hseq`: the states of the critical models on the half-space satisfy `HSeq`.  `hlim_two`: the small-coupling limit at real spacings.  `hlim_field`: the limits of `FieldLim` in the normalisation of the library.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Dom DSTriviality.Flat
open DSTriviality.Phi4 (Cfg)
open RealTime.AdsT (HTest PosT HalfCov GoodK SymK HD)

/-- The states as limits of finite-volume laws. -/
lemma ads_lim' {ρ ρ' : Measure ℝ} (G : Good ρ ρ') {k : Site → Site → ℝ} {σ : ProbabilityMeasure (Site → ℝ)} (h : AdsState ρ k σ) : IsLim G.nice.law k HD σ := by
  obtain ⟨m, hm, st⟩ := h
  exact ⟨_, exh_half hm, (lim_iff G.nice G.same).2 st⟩

section crit
variable {ρ ρ' : Measure ℝ} (G : Good ρ ρ') (M : Gap.Mod ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : GoodK K) {a : ℕ → ℝ} (ap : ∀ n, 0 < a n) (a0 : Tendsto a atTop (𝓝 0))
  (cr : Gap.Slow ρ (Jc ρ') a) (tm : Tame ρ (Jc ρ') a) {M2 : ℕ → ℝ} (hM : ∀ n, -2 ≤ M2 n) {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (hσ : ∀ n, AdsState ρ (K (Jc ρ') (M2 n)) (σ n))
  {q : ℕ → ℝ} (q0 : ∀ n, 0 < q n) (qb : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, q n ^ 2 ≤ B * (Jc ρ' / Gap.zeta ρ (Jc ρ') (a n)))
include G M hK ap a0 cr tm hM hσ q0 qb

theorem hseq : HSeq (GJ ρ' (Jc ρ')) (Jc ρ') (Gap.zeta ρ (Jc ρ')) a q σ := by
  have Jp := M.Jpos
  have c := crit_mod M ap a0 cr tm
  obtain ⟨μ, hμ⟩ := M.ex2
  have tp := ((Gap.transform_of M).2 _ ((M.crit _).2 rfl)).1 _ Jp.le
  rw [M.tpc] at tp
  have two := state_two G Jp.le hμ tp
  obtain ⟨Mb, hMb⟩ := G.bdd (Jc ρ' : ℝ).toNNReal
  have be := fun n => hK.le _ _ Jp.le (hM n)
  have sl := fun n => ads_lim' G (hσ n)
  have TP : ∀ n, AdsT.TwoPt HD (K (Jc ρ') (M2 n)) (Gm (σ n)) := fun n => by
    obtain ⟨U, U0, hU⟩ := hK.low (Jc ρ') (M2 n) Jp.le (hM n)
    exact AdsT.two_pt G.nice (be n) hMb U0 hU (sl n)
  refine ⟨c, fun n f => ?_, fun n => ?_, fun n x y hx hy => (TP n).nonneg x y hx hy, fun n x y hx hy => ?_, fun n m i j p p' hp hp' => ?_, fun n s p p' hp hp' j d => ?_, q0, qb⟩
  · refine (memLp_two_iff_integrable_sq (pr_cont f).aestronglyMeasurable).2 ?_
    exact sub_loc (lim_sub G.nice (be n) hMb (sl n)) hMb.1 ((loc_pr f).pow 2)
  · obtain ⟨U, U0, hU⟩ := hK.low (Jc ρ') (M2 n) Jp.le (hM n)
    exact sym_half G.nice (be n) hMb U0 hU (hK.sym _ _) (sl n)
  · obtain ⟨U, U0, hU⟩ := hK.low (Jc ρ') (M2 n) Jp.le (hM n)
    exact (half_le G.nice (be n) hMb U0 hU (sl n) (state_lim G Jp.le hμ) hx hy).trans_eq (two x y)
  · have e3 : ∀ x, tr (Pi.single 0 m) x 3 = x 3 := fun x => by rw [tr_apply]; simp
    have e : ∀ (i : ℤ) (p : Fin 3 → ℤ), tr (Pi.single 0 m) (Fin.cons i p) = (Fin.cons (i + m) p : Site) := fun i p => by
      ext j; rw [tr_apply]; refine Fin.cases ?_ (fun j => ?_) j <;> simp
    have t := (TP n).equiv (tr (Pi.single 0 m)) (fun x => by unfold HD; rw [e3]) ((hK.sym _ _).sym _ (nbr_tr _) e3) (Fin.cons i p) (Fin.cons j p') hp hp'
    rwa [e, e] at t
  · obtain ⟨U, U0, hU⟩ := hK.low (Jc ρ') (M2 n) Jp.le (hM n)
    rw [Gm_symm, Gm_symm (σ n) (Fin.cons 0 p)]
    exact half_diag G.nice (be n) hMb U0 hU (hK.sym _ _) (sl n) s hp hp' d

theorem hsmall (l2 : ∀ n, HasL2 (σ n)) (R : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ δ : ℝ, 0 ≤ δ → ∀ u : Site →₀ ℝ, (∀ x, |u x| ≤ δ * (q n * a n ^ 3)) → (∀ x, R < ‖Gap.ptr (a n) x‖ → u x = 0) → (∀ x, u x ≠ 0 → 0 < x 3) → ‖fld (l2 n) u‖ ≤ B * δ := by
  have hs := hseq G M hK ap a0 cr tm hM hσ q0 qb
  obtain ⟨μ, hμ⟩ := M.ex2
  have L := lseq G M ap a0 cr tm (fun _ => hμ)
  obtain ⟨B, B0, hB⟩ := qb
  obtain ⟨C, C0, hC⟩ := L.small R
  refine ⟨C * √B, by positivity, ?_⟩
  filter_upwards [hB, hC, L.c.za] with n h1 h2 zn δ d0 u hu hR h3
  have apn := ap n
  have Jp := M.Jpos
  have q' : q n ≤ √B * qn (Jc ρ') (Gap.zeta ρ (Jc ρ')) (a n) := by
    unfold qn; rw [← Real.sqrt_mul B0.le]; exact Real.le_sqrt_of_sq_le h1
  set w : Site →₀ ℝ := u.mapRange (fun t => |t|) abs_zero with hw
  have wa : ∀ x, w x = |u x| := fun x => Finsupp.mapRange_apply ..
  have b := h2 (√B * δ) (by positivity) w (fun x => by
    rw [wa, abs_abs]; refine (hu x).trans ?_
    calc δ * (q n * a n ^ 3) ≤ δ * (√B * qn (Jc ρ') (Gap.zeta ρ (Jc ρ')) (a n) * a n ^ 3) := by gcongr
      _ = _ := by ring) fun x hx => by rw [wa, hR x hx, abs_zero]
  refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) (b.trans_eq (by ring))
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, fld_gm, fld_cv (L.l2 n) (L.two n)]
  unfold cv Finsupp.sum
  have sw : w.support = u.support := by ext x; rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, wa, abs_ne_zero]
  rw [sw]
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  have px := h3 x (Finsupp.mem_support_iff.1 hx)
  have py := h3 y (Finsupp.mem_support_iff.1 hy)
  dsimp only
  rw [wa x, wa y, ← abs_mul]
  exact mul_le_mul (le_abs_self _) (hs.le n x y px py) (hs.G0 n x y px py) (abs_nonneg _)

theorem hlim_of {C : HTest → HTest → ℝ} (hC : HalfCov C) (law : ∀ f : HTest, Tendsto (fun n => chr (σ n) (smearA (q n) (a n) f)) atTop (𝓝 (Real.exp (-(C f f) / 2))))
    (two : ∀ f : HTest, Tendsto (fun n => ∫ φ, pr (smearA (q n) (a n) f) φ * pr (smearA (q n) (a n) f) φ ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (C f f))) :
    HLim (GJ ρ' (Jc ρ')) (Jc ρ') (Gap.zeta ρ (Jc ρ')) a q σ C :=
  have hs := hseq G M hK ap a0 cr tm hM hσ q0 qb
  { hs with
    small := hsmall G M hK ap a0 cr tm hM hσ q0 qb hs.l2
    hC := hC
    law := law
    dist := fun f => (two f).congr fun n => by rw [← fld_ip (hs.l2 n), real_inner_self_eq_norm_sq] }

end crit

/-! ### The two normalisations -/

lemma ins (f : HTest) : Inside f.1 := ⟨f.1.continuous, f.1.hasCompactSupport, f.2⟩

/-- The smeared field for the normalisation by a number `s`. -/
lemma pr_chiH {J s a : ℝ} (J0 : 0 ≤ J) (ap : 0 < a) (f : HTest) (φ : Site → ℝ) : pr (smearA √(J / s) a f) φ = Gap.chiH J a f.1 φ / √s := by
  rw [smearA_sm, pr_sm ap J0, Gap.chiH_eq (ins f) ap]; rfl

/-- The smeared field in the normalisation of the library. -/
lemma pr_TA {L : ℕ} (hL : 0 < L) (S : ℝ) (f : HTest) (φ : Site → ℝ) : pr (smearA ((L : ℝ) ^ 3 / √S) (1 / L) f) φ = TA S L f.1 φ := by
  rw [AdsT.TA_sum S hL]
  have l : (L : ℝ) ≠ 0 := by positivity
  have : smearA ((L : ℝ) ^ 3 / √S) (1 / L) f = AdsT.wt (1 / √S) hL f := by
    ext x
    rw [smearA_apply (by positivity), fl4_apply, AdsT.wt_apply]
    have e : Gap.ptr (1 / (L : ℝ)) x = AdsT.site L x := funext fun i => by unfold Gap.ptr AdsT.site; ring
    rw [e]
    field_simp
  rw [this]; rfl

end RealTime.Lat
