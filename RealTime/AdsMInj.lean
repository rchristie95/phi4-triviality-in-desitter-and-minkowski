import RealTime.AdsMLim
import RealTime.WallSmall
/-!
# The limit determines the mass

`TG_inj`: the form `TG α` determines `α ≥ 1`.  `inf_law`: no field is left if `m_n/scl → ∞`.  `any_limit`: if the two-point functions converge at all, then `m_n/scl` converges, or it tends to infinity and the limit is zero.
-/
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.AdsM
open Rg RealTime.Mass RealTime.Soft DSTriviality DSTriviality.Flat

lemma TG_ne {α : ℝ} (α1 : 1 ≤ α) (z : ∀ f h, ContDiff ℝ (⊤ : ℕ∞) f → Inside f → Inside h → TG α f h = 0) : False := by
  have iχ := chI_in one_pos 4
  have s := src_A α1 (chI_smooth 1 4) iχ iχ
  obtain ⟨a, b⟩ := Lo_in (chI_smooth 1 4) iχ (α * (α - 1))
  rw [z _ _ a b iχ] at s
  have c : Continuous fun y => chI 1 4 y * chI 1 4 y := iχ.1.mul iχ.1
  have p : 0 < ∫ y, chI 1 4 y * chI 1 4 y := by
    refine c.integral_pos_of_hasCompactSupport_nonneg_nonzero iχ.2.1.mul_right (fun y => mul_self_nonneg _) (x := fun _ => 1) ?_
    rw [chI_one one_pos (by norm_num) (by simp)]; norm_num
  exact p.ne s

lemma TG_inj {α β : ℝ} (α1 : 1 ≤ α) (β1 : 1 ≤ β) (e : ∀ f h, Inside f → Inside h → TG α f h = TG β f h) : α = β := by
  by_contra ne
  have M : α * (α - 1) - β * (β - 1) ≠ 0 := by
    rw [show α * (α - 1) - β * (β - 1) = (α - β) * (α + β - 1) by ring]
    exact mul_ne_zero (sub_ne_zero.2 ne) (by linarith)
  refine TG_ne α1 fun f h sf hf hh => ?_
  have iF : Inside fun y => y 3 ^ 2 * f y := ⟨(by fun_prop : Continuous fun y : E4 => y 3 ^ 2).mul hf.1, hf.2.1.mul_left, (tsupport_mul_subset_right (f := fun y : E4 => y 3 ^ 2)).trans hf.2.2⟩
  have sF : ContDiff ℝ (⊤ : ℕ∞) fun y => y 3 ^ 2 * f y := (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun y : E4 => y 3 ^ 2).mul sf
  have a := src_A α1 sF iF hh
  have b := src_A β1 sF iF hh
  obtain ⟨-, l1⟩ := Lo_in sF iF (α * (α - 1))
  obtain ⟨-, l2⟩ := Lo_in sF iF (β * (β - 1))
  rw [← e _ _ l2 hh] at b
  have l := TG_add α1 l1 l2 hh 1 (-1)
  rw [a, b] at l
  have f' : (fun y => 1 * Lo (α * (α - 1)) (fun y => y 3 ^ 2 * f y) y + -1 * Lo (β * (β - 1)) (fun y => y 3 ^ 2 * f y) y) = fun y => (α * (α - 1) - β * (β - 1)) * f y + 0 * f y := funext fun y => by
    unfold Lo
    by_cases k : f y = 0
    · simp only [k]; ring
    · have : y 3 ≠ 0 := (show 0 < y 3 from hf.2.2 (subset_tsupport _ k)).ne'
      field_simp; ring
  rw [f', TG_add α1 hf hf hh] at l
  have : (α * (α - 1) - β * (β - 1)) * TG α f h = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left M

/-- The exponent of a mass. -/
noncomputable def al (M : ℝ) : ℝ := 1 / 2 + √(1 / 4 + M)
lemma al_one {M : ℝ} (M0 : 0 ≤ M) : 1 ≤ al M := by
  have : 1 / 2 ≤ √(1 / 4 + M) := Real.le_sqrt_of_sq_le (by linarith)
  unfold al; linarith
lemma al_eq {M : ℝ} (M0 : 0 ≤ M) : al M * (al M - 1) = M := by
  have := Real.mul_self_sqrt (show 0 ≤ 1 / 4 + M by linarith)
  unfold al; linarith
lemma al_inj {M M' : ℝ} (M0 : 0 ≤ M) (M0' : 0 ≤ M') (h : al M = al M') : M = M' := by rw [← al_eq M0, ← al_eq M0', h]

lemma ads_ex {l b : ℝ} (hl : 0 < l) (c1 : Critical (phiSpin l b) 1) {m : ℝ} (m0 : 0 ≤ m) : ∃ σ, AdsState (phiSpin l b) (phiK 1 (-2 + m)) σ := ((ads_exist (good_phi hl b) le_phi).1 1 (-2 + m) c1.1 (by linarith)).2

section main
variable {F : sm_Fam} {b : ℝ} (C : Ctx F b) (HS' : FamS F)
include C HS'

lemma TG_mono {M M' : ℝ} (M0 : 0 ≤ M) (le : M ≤ M') {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) (f0 : ∀ y, 0 ≤ f y) (h0 : ∀ y, 0 ≤ h y) : TG (al M') f h ≤ TG (al M) f h := by
  have M0' := M0.trans le
  obtain ⟨a, ap, a0, zp⟩ : ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ ∀ n, 0 < scl F (a n) := by
    have t : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (t.eventually (scl_pos C))
    exact ⟨fun n => 1 / (((n + N : ℕ) : ℝ) + 1), fun n => by positivity, (tendsto_add_atTop_iff_nat N).2 tendsto_one_div_add_atTop_nhds_zero_nat, fun n => hN _ (Nat.le_add_left _ _)⟩
  have st : ∀ {M : ℝ}, 0 ≤ M → ∃ σ : ℕ → ProbabilityMeasure (Site → ℝ), ∀ n, AdsState (phiSpin (F.l / 4) b) (phiK 1 (-2 + M * scl F (a n))) (σ n) := fun h => ⟨_, fun n => (ads_ex C.l0 C.hb (mul_nonneg h (zp n).le)).choose_spec⟩
  have lim : ∀ {M : ℝ}, 0 ≤ M → Tendsto (fun n => M * scl F (a n) / scl F (a n)) atTop (𝓝 (al M * (al M - 1))) := fun {M} h => by
    rw [al_eq h]; exact tendsto_const_nhds.congr fun n => (mul_div_cancel_right₀ _ (zp n).ne').symm
  obtain ⟨σ, hσ⟩ := st M0
  obtain ⟨σ', hσ'⟩ := st M0'
  have L := two_law C ap a0 (fun n => mul_nonneg M0 (zp n).le) hσ HS' (al_one M0) (lim M0) hf hh
  have L' := two_law C ap a0 (fun n => mul_nonneg M0' (zp n).le) hσ' HS' (al_one M0') (lim M0') hf hh
  have := le_of_tendsto_of_tendsto' L' L fun n => mono_law C.l0 (ap n) (hσ' n) (hσ n) (mul_nonneg M0 (zp n).le) (mul_le_mul_of_nonneg_right le (zp n).le) hf hh f0 h0
  exact le_of_mul_le_mul_left this C.r0

/-- For large masses the form is small. -/
lemma TG_small {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) (h0 : ∀ y, 0 ≤ h y) : ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℝ, 0 < M → TG (al M) f h ≤ K / M := by
  obtain ⟨c, w, c0, w0, hc⟩ := bar_f hf
  obtain ⟨-, -, -, -, -, sB, iB⟩ := Fb_in (half_pos w0)
  obtain ⟨sr, ir⟩ := rb_in (half_pos w0)
  obtain ⟨sd, id⟩ := dJ_in (half_pos w0)
  set B := Fb (w / 2) with hB
  have B0 : ∀ y, 0 ≤ B y := fun y => Ph_nn (half_pos w0) _
  have cf : Continuous fun y : E4 => y 3 ^ 2 * f y := by have := hf.1; fun_prop
  have kf : HasCompactSupport fun y : E4 => y 3 ^ 2 * f y := hf.2.1.mul_left
  obtain ⟨Q, hQ⟩ := kf.exists_bound_of_continuous cf
  have Q0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0)
  have T1 : 0 ≤ TG 1 (rb (w / 2)) h := TG_nn le_rfl ir hh (rb_nn (half_pos w0)) h0
  have I0 : 0 ≤ ∫ y, B y * h y := integral_nonneg fun y => mul_nonneg (B0 y) (h0 y)
  refine ⟨Q / w * ((∫ y, B y * h y) + TG 1 (rb (w / 2)) h), by positivity, fun M M0 => ?_⟩
  have α1 := al_one M0.le
  have S := src_A α1 sB iB hh
  rw [al_eq M0.le] at S
  obtain ⟨-, i2⟩ := div_in sB iB 1
  have e : Lo M B = fun y => 1 * (1 * (dPh (w / 2) (uW y) * Jg y) + (-1) * rb (w / 2) y) + M * (1 / y 3 ^ 2 * B y) := by
    funext y; unfold Lo rb; ring
  rw [e, TG_add α1 (lin_in id ir 1 (-1)) i2 hh, TG_add α1 id ir hh] at S
  have d0 : 0 ≤ TG (al M) (fun y => dPh (w / 2) (uW y) * Jg y) h := TG_nn α1 id hh (fun y => by
    by_cases y0 : 0 < y 3
    · exact mul_nonneg (dPh_nn _ _) (by unfold Jg; have := (S4.W_pos y).le; positivity)
    · rw [dPh_zero (half_pos w0) (by rw [uW_out (not_lt.1 y0)]; exact (half_pos w0).le), zero_mul]) h0
  have r1 : TG (al M) (rb (w / 2)) h ≤ TG 1 (rb (w / 2)) h := by
    have := TG_mono C HS' le_rfl M0.le ir hh (rb_nn (half_pos w0)) h0
    rwa [show al 0 = 1 by unfold al; rw [add_zero, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num] at this
  have key : TG (al M) (fun y => 1 / y 3 ^ 2 * B y) h ≤ ((∫ y, B y * h y) + TG 1 (rb (w / 2)) h) / M := by
    rw [le_div_iff₀ M0]; linarith
  have n : 0 ≤ TG (al M) (fun y => Q / w * (1 / y 3 ^ 2 * B y) + (-1) * f y) h := by
    refine TG_nn α1 (lin_in i2 hf _ _) hh (fun y => ?_) h0
    by_cases k : f y = 0
    · rw [k]; have := B0 y; have : 0 ≤ Q / w * (1 / y 3 ^ 2 * B y) := by positivity
      linarith
    · have y0 : 0 < y 3 := hf.2.2 (subset_tsupport _ k)
      have b1 : w ≤ B y := by
        have := Ph_low (half_pos w0) (uW y)
        have := (hc y k).1
        have : B y = Ph (w / 2) (uW y) := rfl
        linarith
      have q := (le_abs_self _).trans (hQ y)
      have : f y ≤ Q / w * (1 / y 3 ^ 2 * B y) := by
        calc f y = y 3 ^ 2 * f y / y 3 ^ 2 := by field_simp
          _ ≤ Q / y 3 ^ 2 := by gcongr
          _ = Q / w * (1 / y 3 ^ 2 * w) := by field_simp
          _ ≤ _ := by gcongr
      linarith
  rw [TG_add α1 i2 hf hh] at n
  have := mul_le_mul_of_nonneg_left key (show 0 ≤ Q / w by positivity)
  rw [mul_div_assoc]; linarith

variable {a m : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (m0 : ∀ n, 0 ≤ m n) (hσ : ∀ n, AdsState (phiSpin (F.l / 4) b) (phiK 1 (-2 + m n)) (σ n))
include a0 ha m0 hσ

/-- **Very large masses**: the field is zero. -/
theorem inf_law (hM : Tendsto (fun n => m n / scl F (a n)) atTop atTop) {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) : Tendsto (fun n => A2 (σ n) (a n) f h) atTop (𝓝 0) := by
  refine PF.lim (B' := fun _ _ => 0) (fun n => PF_A2 C.l0 (a0 n) (m0 n) (hσ n)) ⟨fun _ _ _ _ _ => by simp, fun _ _ => rfl, fun _ _ _ _ => le_rfl⟩ (fun f h _ hf f0 _ hh h0 => ?_) hf hh
  obtain ⟨K, K0, hK⟩ := TG_small C HS' hf hh h0
  have r0 := C.r0
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  set M := 2 * (F.r * K + 1) / ε with hMd
  have M0 : 0 < M := by positivity
  have sm : F.r * TG (al M) f h < ε := by
    calc F.r * TG (al M) f h ≤ F.r * (K / M) := by gcongr; exact hK M M0
      _ = F.r * K / (F.r * K + 1) * (ε / 2) := by rw [hMd]; field_simp
      _ ≤ 1 * (ε / 2) := by gcongr; exact div_le_one_of_le₀ (by linarith) (by positivity)
      _ < ε := by linarith
  -- the comparison model
  have zp := (tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩).eventually (scl_pos C)
  have mp : ∀ n, 0 ≤ M * max (scl F (a n)) 0 := fun n => mul_nonneg M0.le (le_max_right _ _)
  choose σ' hσ' using fun n => ads_ex C.l0 C.hb (mp n)
  have L := two_law C a0 ha mp hσ' HS' (al_one M0.le) (by
    rw [al_eq M0.le]
    refine tendsto_const_nhds.congr' (zp.mono fun n hn => ?_)
    dsimp only
    rw [max_eq_left hn.le, mul_div_cancel_right₀ _ hn.ne']) hf hh
  filter_upwards [L.eventually (gt_mem_nhds sm), zp, hM.eventually_ge_atTop M] with n h1 h2 h3
  have nn := (PF_A2 C.l0 (a0 n) (m0 n) (hσ n)).nn hf hh f0 h0
  have := mono_law C.l0 (a0 n) (hσ n) (hσ' n) (mp n) (by rw [max_eq_left h2.le]; exact (le_div_iff₀ h2).1 h3) hf hh f0 h0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg nn]; linarith

/-- **Every convergent sequence**: the masses converge in units of `scl`, or the limit is zero. -/
theorem any_limit {T : (E4 → ℝ) → (E4 → ℝ) → ℝ} (H : ∀ f h, Inside f → Inside h → Tendsto (fun n => A2 (σ n) (a n) f h) atTop (𝓝 (T f h))) :
    (Tendsto (fun n => m n / scl F (a n)) atTop atTop ∧ ∀ f h, Inside f → Inside h → T f h = 0) ∨
    ∃ M : ℝ, 0 ≤ M ∧ Tendsto (fun n => m n / scl F (a n)) atTop (𝓝 M) ∧ ∀ f h, Inside f → Inside h → T f h = F.r * TG (al M) f h := by
  have zp := (tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩).eventually (scl_pos C)
  set ρ : ℕ → ℝ := fun n => m n / scl F (a n) with hρ
  have ρ0 : ∀ᶠ n in atTop, 0 ≤ ρ n := zp.mono fun n h => div_nonneg (m0 n) h.le
  -- along subsequences
  have fin : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∀ M, Tendsto (ρ ∘ ns) atTop (𝓝 M) → 0 ≤ M ∧ ∀ f h, Inside f → Inside h → T f h = F.r * TG (al M) f h := fun ns t M hM => by
    have M0 : 0 ≤ M := ge_of_tendsto hM (t.eventually ρ0)
    exact ⟨M0, fun f h hf hh => tendsto_nhds_unique ((H f h hf hh).comp t) (two_law C (fun n => a0 (ns n)) (ha.comp t) (fun n => m0 (ns n)) (fun n => hσ (ns n)) HS' (al_one M0) (by rw [al_eq M0]; exact hM) hf hh)⟩
  have inf : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → Tendsto (ρ ∘ ns) atTop atTop → ∀ f h, Inside f → Inside h → T f h = 0 := fun ns t hM f h hf hh =>
    tendsto_nhds_unique ((H f h hf hh).comp t) (inf_law C HS' (fun n => a0 (ns n)) (ha.comp t) (fun n => m0 (ns n)) (fun n => hσ (ns n)) hM hf hh)
  have cpt : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ¬ Tendsto (ρ ∘ ns) atTop atTop → ∃ (M : ℝ) (ms : ℕ → ℕ), StrictMono ms ∧ Tendsto (ρ ∘ ns ∘ ms) atTop (𝓝 M) := fun ns t k => by
    rw [tendsto_atTop] at k
    push Not at k
    obtain ⟨K, hK⟩ := k
    have fr : ∃ᶠ n in atTop, (ρ ∘ ns) n ∈ Set.Icc 0 K := (hK.and_eventually (t.eventually ρ0)).mono fun n h => ⟨h.2, h.1.le⟩
    obtain ⟨M, -, ms, mono, L⟩ := isCompact_Icc.tendsto_subseq' fr
    exact ⟨M, ms, mono, L⟩
  by_cases k : Tendsto ρ atTop atTop
  · exact Or.inl ⟨k, inf id tendsto_id k⟩
  · obtain ⟨M, ms, mono, L⟩ := cpt id tendsto_id k
    obtain ⟨M0, e⟩ := fin ms mono.tendsto_atTop M L
    refine Or.inr ⟨M, M0, tendsto_of_subseq_tendsto fun ns t => ?_, e⟩
    have k' : ¬ Tendsto (ρ ∘ ns) atTop atTop := fun h => TG_ne (al_one M0) fun f h' _ hf hh => by
      have := inf ns t h f h' hf hh
      rw [e f h' hf hh] at this
      exact (mul_eq_zero.1 this).resolve_left C.r0.ne'
    obtain ⟨M', ms', mono', L'⟩ := cpt ns t k'
    obtain ⟨M0', e'⟩ := fin (ns ∘ ms') (t.comp mono'.tendsto_atTop) M' L'
    have : M = M' := al_inj M0 M0' (TG_inj (al_one M0) (al_one M0') fun f h hf hh => mul_left_cancel₀ C.r0.ne' ((e f h hf hh).symm.trans (e' f h hf hh)))
    exact ⟨ms', by rw [this]; exact L'⟩

end main
end RealTime.AdsM
