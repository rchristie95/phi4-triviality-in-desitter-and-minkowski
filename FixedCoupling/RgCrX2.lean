import DSTriviality.CritPhi
import DSTriviality.UnifFacts
import FixedCoupling.RgCrX1
/-!
# The susceptibility of `φ⁴` above the critical mass, with one logarithm

`crX_grow`: `(s - s') X(s) ≤ 1 + 48 l ∑ G_{s'}²` in infinite volume, from `phi_grow` and `riccati` on tori.
`crX_Xi`: `X(s) ≤ C s⁻¹ (1 + |log s|)` at the mass `μ + s`, if the mass `μ` has the critical coupling one; `C` is common to all `l ≤ 1`, `μ`.
-/
open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Src DSTriviality.GS
open DSTriviality.Spin (G gV Law gInf)
variable {l : ℝ}

/-- The inequality on tori. -/
lemma crX_grow_tor (hl : 0 < l) (mu : ℝ) (J : ℝ≥0) {s' s : ℝ} (hss : s' < s) (n : ℕ) [NeZero n] :
    (s - s') * ∑ y, gT (nphi l (mu + s)) J n 0 y ≤ 1 + 12 * l * ∑ y, gT (nphi l (mu + s')) J n 0 y ^ 2 := by
  have I : ∀ m, Law (nphi l m) := fun m => nphi_law hl
  have H := hom_one (n := n) J s
  have B0 : ∀ r, 0 ≤ ∑ y, G (nphi l mu) (Ks (mJ (tJ (n := n) J)) 1 r) 0 y ^ 2 := fun r => sum_nonneg fun y _ => sq_nonneg _
  have XD0 : ∀ r ∈ Set.Icc s' s, 0 ≤ XD (nphi l mu) (mJ (tJ (n := n) J)) 1 0 r := fun r hr => by
    have g := phi_grow (o := (0 : To n)) hl mu (tJ_symm J) H r
    have b := B0 r
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans g) (by positivity)
  have w := riccati (W := fun r => ∑ y, G (nphi l mu) (Ks (mJ (tJ (n := n) J)) 1 r) 0 y) (D := fun r => XD (nphi l mu) (mJ (tJ (n := n) J)) 1 0 r)
    (c := 1 + 12 * l * ∑ y, G (nphi l mu) (Ks (mJ (tJ (n := n) J)) 1 s') 0 y ^ 2) hss (by have := B0 s'; positivity) (fun r _ => X_ds (I mu) _ 1 0 r)
    (fun r hr => sum_nonneg fun y _ => by rw [gT_mass hl]; exact gT_nonneg (I _) _ _ _) fun r hr => by
      refine (phi_grow (o := (0 : To n)) hl mu (tJ_symm J) H r).trans (mul_le_mul_of_nonneg_right ?_ (XD0 r hr))
      have := sq_anti (I mu) H hr.2 hr.1
      gcongr
  simp only [gT_mass hl] at w
  exact w

/-- **The inequality in infinite volume.** -/
theorem crX_grow (hl : 0 < l) (mu : ℝ) (J : ℝ≥0) {s' s : ℝ} (hss : s' < s) (h' : ∑' x, SS (nphi l (mu + s')) J x ≠ ∞) :
    ∃ F : Finset Z4, (s - s') * Xi (nphi l (mu + s)) J ≤ 1 + 48 * l * ∑ x ∈ F, (SS (nphi l (mu + s')) J x).toReal ^ 2 := by
  have I : ∀ m, Law (nphi l m) := fun m => nphi_law hl
  have fin' : ∀ x, SS (nphi l (mu + s')) J x ≠ ∞ := fun x => ne_top_of_le_ne_top h' (ENNReal.le_tsum x)
  obtain ⟨r, hr⟩ := Y_zero (I (mu + s')) h' (ε := 1 / 2) (by norm_num)
  refine ⟨zb r, ?_⟩
  set B := ∑ x ∈ zb r, (SS (nphi l (mu + s')) J x).toReal ^ 2 with hB
  have B0 : 0 ≤ B := sum_nonneg fun x _ => sq_nonneg _
  have d : 0 < s - s' := sub_pos.2 hss
  rw [mul_comm, ← le_div_iff₀ d]
  refine (Xi_box (I (mu + s)) (div_nonneg (by positivity) d.le) fun R => ?_).2
  rw [le_div_iff₀ d, mul_comm]
  set n := 2 * max r R + 2 with hn
  have : NeZero n := ⟨by omega⟩
  have g := crX_grow_tor hl mu J hss n
  have g1 : ∑ x ∈ zb R, gV (nphi l (mu + s)) (fl J) (zb R) 0 x ≤ ∑ y, gT (nphi l (mu + s)) J n 0 y := by
    have hn' : 2 * R + 1 < n := by omega
    have z : (0 : Z4) ∈ zb R := mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)
    refine (sum_le_sum fun x hx => box_torus (I (mu + s)) J hn' z hx).trans ?_
    rw [pr_zero, ← sum_image (f := fun y => gT (nphi l (mu + s)) J n 0 y) fun x hx y hy h => pr_inj hn' ((mem_zb.1 hx).trans (Nat.le_succ _)) (mem_zb.1 hy) h]
    exact sum_le_univ_sum_of_nonneg fun y => gT_nonneg (I (mu + s)) _ _ _
  have g2 := sq_torus (I (mu + s')) J (add_law_phi hl _) (lieb_phi hl _) (n := n) (r := r) (by omega) hr
  have g3 : ∑ x ∈ zb r, gV (nphi l (mu + s')) (fl J) (zb r) 0 x ^ 2 ≤ B :=
    sum_le_sum fun x _ => pow_le_pow_left₀ (Spin.gV_nonneg (I (mu + s')) fl_nonneg _ _ _) (gV_SS fin' _ x) 2
  calc _ ≤ (s - s') * ∑ y, gT (nphi l (mu + s)) J n 0 y := mul_le_mul_of_nonneg_left g1 d.le
    _ ≤ _ := g
    _ ≤ 1 + 12 * l * (4 * B) := by gcongr; exact g2.trans (by linarith)
    _ = _ := by ring

/-- The infrared bound at coupling one, above the critical mass, with a constant common to all `l`, `μ`. -/
theorem crX_ir1 : ∃ K : ℝ, 0 < K ∧ ∀ {l : ℝ}, 0 < l → ∀ mu : ℝ, Jc (nphi l mu) = 1 → ∀ s : ℝ, 0 ≤ s →
    (SS (nphi l (mu + s)) 1 0).toReal ≤ K ∧ ∀ v, v ≠ 0 → (SS (nphi l (mu + s)) 1 v).toReal ≤ K / (nrm v : ℝ) ^ 2 := by
  obtain ⟨C₁, _, _, _, _, _, _, h1, -, -, -, F⟩ := facts_phi_unif
  refine ⟨C₁, h1, fun {l} hl mu hJ s hs => ?_⟩
  have f := F hl mu
  rw [hJ] at f
  have up : ∀ v, (SS (nphi l (mu + s)) 1 v).toReal ≤ Phi4.phG0 l mu 1 v := fun v => by
    have e : Phi4.phG0 l mu 1 v = (SS (nphi l mu) 1 v).toReal := by unfold Phi4.phG0; rw [phG_SS]
    rw [e]; exact ENNReal.toReal_mono (fin_phi hl mu 1 v) (SS_mass hl (by linarith) 1 v)
  have a := f.C1'
  rw [NNReal.coe_one, one_mul] at a
  refine ⟨(up 0).trans a, fun v hv => (up v).trans ?_⟩
  have b := f.C1 v hv
  rwa [NNReal.coe_one, one_mul] at b

/-- **The susceptibility above the critical mass, with one logarithm.** -/
theorem crX_Xi : ∃ C : ℝ, 0 < C ∧ ∀ {l : ℝ}, 0 < l → l ≤ 1 → ∀ mu : ℝ, Jc (nphi l mu) = 1 → ∀ s ∈ Set.Ioc (0 : ℝ) 1,
    ∑' x, SS (nphi l (mu + s)) 1 x ≠ ∞ ∧ Xi (nphi l (mu + s)) 1 ≤ C / s * (1 + |Real.log s|) := by
  obtain ⟨K, K0, hK⟩ := crX_ir1
  set b := 433 * K ^ 2 + K with hb
  have b0 : 0 < b := by positivity
  obtain ⟨C, C0, hC⟩ := crX_iter (c := 2 * (1 + 48 * b)) (by positivity)
  refine ⟨C, C0, fun {l} hl l1 mu hJ s hs => ?_⟩
  obtain ⟨_, A, _, A0, F0, FA⟩ := phi_fam hl mu
  have su : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∑' x, SS (nphi l (mu + s)) 1 x ≠ ∞ := fun s hs => by have := F0.sum s hs; rwa [hJ] at this
  rw [hJ] at FA
  refine ⟨su s hs, hC (fun s => Xi (nphi l (mu + s)) 1) (fun s _ => ENNReal.toReal_nonneg) ⟨1 + A, fun s hs => ?_⟩ (fun s hs => ?_) s hs⟩
  · have s0 := hs.1
    refine le_of_pow_le_pow_left₀ (n := 49) (by norm_num) (by positivity) ?_
    rw [div_pow, le_div_iff₀ (by positivity)]
    have X0 : 0 ≤ Xi (nphi l (mu + s)) 1 := ENNReal.toReal_nonneg
    calc Xi (nphi l (mu + s)) 1 ^ 49 * (s ^ 2) ^ 49 ≤ Xi (nphi l (mu + s)) 1 ^ 49 * s ^ 50 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one s0.le hs.2 (by norm_num)) (by positivity)
      _ ≤ 1 + A := by linarith [FA s hs]
      _ ≤ (1 + A) ^ 49 := le_self_pow₀ (by linarith) (by norm_num)
  · have s0 := hs.1
    have h2 : s / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
    obtain ⟨F, hF⟩ := crX_grow hl mu 1 (s' := s / 2) (s := s) (by linarith) (su _ h2)
    obtain ⟨k0, k1⟩ := hK hl mu hJ (s / 2) h2.1.le
    have B := crX_bub (G := fun x => (SS (nphi l (mu + s / 2)) 1 x).toReal) (fun _ => ENNReal.toReal_nonneg) k0 k1 (Xi_sum (su _ h2)) F
    have L0 : 0 ≤ Real.log (2 + Xi (nphi l (mu + s / 2)) 1) := Real.log_nonneg (by linarith [show 0 ≤ Xi (nphi l (mu + s / 2)) 1 from ENNReal.toReal_nonneg])
    set L := Real.log (2 + Xi (nphi l (mu + s / 2)) 1) with hL
    have B' : 48 * l * ∑ x ∈ F, (SS (nphi l (mu + s / 2)) 1 x).toReal ^ 2 ≤ 48 * (b * (1 + L)) := by
      refine mul_le_mul (by linarith) B (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    change s * Xi (nphi l (mu + s)) 1 ≤ 2 * (1 + 48 * b) * (1 + L)
    nlinarith

end Rg
