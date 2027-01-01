import RealTime.DsMField
import DSTriviality.CurvPart

/-!
# The two-point function at spacelike separation

`wd_apart`: if the supports of `f` and `g` are spacelike to each other, `⟨φ(f)Ω, φ(g)Ω⟩ = ∬ f(X) g(Y) FM m (X·Y) dX dY`, which is real.  So the smeared fields commute.
-/

open MeasureTheory Filter Topology DSTriviality.Mink FlatTriviality
open scoped RealInnerProductSpace ComplexConjugate ContDiff Matrix

namespace RealTime.DsM

variable {m : ℝ}

/-- The points of the supports are spacelike to each other. -/
def Sl (f g : (Fin 5 → ℝ) → ℝ) : Prop := ∀ X ∈ tsupport f, ∀ Y ∈ tsupport g, Pt .dS X → Pt .dS Y → form .dS X Y < 1

lemma FM_real (m : ℝ) {b : ℝ} (h : b < 1) : ((FM m b).re : ℂ) = FM m b := by
  unfold FM; rw [Ia_real m _ h, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma tpt_hc {ε : ℝ} {x : Fin 4 → ℝ} (h : x 0 ≠ 0) : ContinuousAt (hc .dS) (tpt (Complex.I * ε) x) := hc_contAt (neg_ne_zero.2 (tpt_ne h))

/-- The integrand on the way to real points. -/
noncomputable def Hk (m ε : ℝ) (z : (Fin 4 → ℝ) × (Fin 5 → ℝ)) : ℂ := conj (wk m (hc .dS (tpt (Complex.I * ε) z.1)) z.2)

lemma Hk_zero (m : ℝ) (z : (Fin 4 → ℝ) × (Fin 5 → ℝ)) (h : form .dS z.2 (rhc .dS z.1) < 1) : Hk m 0 z = FM m (form .dS z.2 (rhc .dS z.1) : ℝ) := by
  have a : cj (cx (rhc .dS z.1)) = cx (rhc .dS z.1) := by funext j; simp [cj, cx]
  unfold Hk wk
  rw [Complex.ofReal_zero, mul_zero, tpt_zero, hc_cx, a, formC_cx, FM_conj m (real_Cut h), Complex.conj_ofReal]

lemma Hk_cont (km : kap m < 3 / 2) {S : Set (ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ))} (hS : ∀ z ∈ S, 0 ≤ z.1 ∧ z.2.1 0 ≠ 0 ∧ Pt .dS z.2.2 ∧ form .dS z.2.2 (rhc .dS z.2.1) < 1) :
    ContinuousOn (fun z : ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ) => Hk m z.1 z.2) S := by
  have c1 : ContinuousOn (fun z : ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ) => hc .dS (tpt (Complex.I * z.1) z.2.1)) S := fun z hz =>
    (ContinuousAt.comp (g := hc .dS) (f := fun z : ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ) => tpt (Complex.I * z.1) z.2.1) (tpt_hc (hS z hz).2.1)
      (tpt_cont.comp (by fun_prop : Continuous fun z : ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ) => (z.1, z.2.1))).continuousAt).continuousWithinAt
  have c2 : ContinuousOn (fun z : ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ) => cx z.2.2) S := (by unfold cx; fun_prop : Continuous fun z : ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ) => cx z.2.2).continuousOn
  have c3 := (formC_cont (S := .dS)).comp_continuousOn (c2.prodMk c1)
  refine Complex.continuous_conj.comp_continuousOn ((FM_holo km).continuousOn.comp c3 fun z hz => ?_)
  obtain ⟨e0, x0, hY, s⟩ := hS z hz
  rcases e0.eq_or_lt with k | k
  · have a : cj (cx (rhc .dS z.2.1)) = cx (rhc .dS z.2.1) := by funext j; simp [cj, cx]
    rw [← k, Complex.ofReal_zero, mul_zero, tpt_zero, hc_cx, a, formC_cx]; exact real_Cut s
  · exact real_cut (hc_tube (tptI_tb k _) (neg_ne_zero.2 (tpt_ne x0))) hY

lemma ff_int (km : kap m < 3 / 2) {f g : (Fin 5 → ℝ) → ℝ} (hf : f ∈ TestFn) (hg : g ∈ TestFn) (s : Sl f g) :
    Integrable (fun z : (Fin 5 → ℝ) × (Fin 5 → ℝ) => ((f z.1 * g z.2 : ℝ) : ℂ) * FM m (form .dS z.1 z.2 : ℝ)) ((vol .dS).prod (vol .dS)) := by
  refine (lim_int (G := fun z : (Fin 5 → ℝ) × (Fin 5 → ℝ) => f z.1 * g z.2) (H := fun _ z => FM m (form .dS z.1 z.2 : ℝ)) ((hf.1.continuous.comp continuous_fst).mul (hg.1.continuous.comp continuous_snd))
    ((DSTriviality.Mink.Ks_comp (S := .dS) hf).prod (DSTriviality.Mink.Ks_comp (S := .dS) hg)) ?_ ((test_vint hf).mul_prod (test_vint hg)) ?_).2 0 (by simp)
  · filter_upwards [ae_pt2 (S := .dS)] with z hz n using ⟨⟨subset_tsupport _ (left_ne_zero_of_mul n), hz.1⟩, ⟨subset_tsupport _ (right_ne_zero_of_mul n), hz.2⟩⟩
  · exact (FM_holo km).continuousOn.comp ((Complex.continuous_ofReal.comp (form_cont2 .dS)).comp continuous_snd).continuousOn fun z hz => real_Cut (s _ hz.2.1.1 _ hz.2.2.1 hz.2.1.2 hz.2.2.2)

lemma in_chart {g : (Fin 5 → ℝ) → ℝ} (hg : InCh .dS g) (x : Fin 4 → ℝ) (hx : gch g x ≠ 0) : x 0 ≠ 0 ∧ Pt .dS (rhc .dS x) ∧ rhc .dS x ∈ tsupport g := by
  have x0 := (gch_tf hg).2 x (subset_tsupport _ hx)
  rw [gch_val] at hx
  exact ⟨x0, (real_pt x0).1, subset_tsupport _ (right_ne_zero_of_mul hx)⟩

/-- The second test function in the chart: the limit from the tube. -/
lemma chart_lim (km : kap m < 3 / 2) {f g : TestFn} (hg : InCh .dS g.1) (s : Sl f.1 g.1) :
    Integrable (fun z : (Fin 4 → ℝ) × (Fin 5 → ℝ) => ((gch g.1 z.1 * f.1 z.2 : ℝ) : ℂ) * Hk m 0 z) ((volume : Measure (Fin 4 → ℝ)).prod (vol .dS)) ∧
    inner ℂ (wd m f) (wd m g) = ∫ z : (Fin 4 → ℝ) × (Fin 5 → ℝ), ((gch g.1 z.1 * f.1 z.2 : ℝ) : ℂ) * Hk m 0 z ∂(volume : Measure (Fin 4 → ℝ)).prod (vol .dS) := by
  obtain ⟨t, n⟩ := gch_tf hg
  have inS := in_chart hg
  set G : (Fin 4 → ℝ) × (Fin 5 → ℝ) → ℝ := fun z => gch g.1 z.1 * f.1 z.2 with hG
  set K : Set ((Fin 4 → ℝ) × (Fin 5 → ℝ)) := (rch .dS '' DSTriviality.Mink.Ks .dS g.1) ×ˢ DSTriviality.Mink.Ks .dS f.1 with hK
  have Kc : IsCompact K := ((DSTriviality.Mink.Ks_comp hg.1).image_of_continuousOn fun X hX => (rch_smooth (hg.2 X hX.1)).continuousAt.continuousWithinAt).prod (DSTriviality.Mink.Ks_comp f.2)
  have Kp : ∀ z ∈ K, z.1 0 ≠ 0 ∧ Pt .dS z.2 ∧ form .dS z.2 (rhc .dS z.1) < 1 := by
    rintro ⟨x, Y⟩ ⟨⟨X, hX, rfl⟩, hY⟩
    have r : rel .dS (rch .dS X) ≠ 0 := by rw [rel_rch]; exact inv_ne_zero (hg.2 X hX.1)
    exact ⟨by simpa [rel] using r, hY.2, by simp only; rw [rhc_rch hX.2 (hg.2 X hX.1)]; exact s _ hY.1 _ hX.1 hY.2 hX.2⟩
  have inK : ∀ᵐ z ∂(volume : Measure (Fin 4 → ℝ)).prod (vol .dS), G z ≠ 0 → z ∈ K := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Fin 4 → ℝ))) (ν := vol .dS)).ae (vol_pt .dS)] with z hz k
    obtain ⟨x0, p, q⟩ := inS _ (left_ne_zero_of_mul k)
    exact ⟨⟨rhc .dS z.1, ⟨q, p⟩, rch_rhc (by simpa [rel] using x0)⟩, ⟨subset_tsupport _ (right_ne_zero_of_mul k), hz⟩⟩
  have Gi : Integrable G ((volume : Measure (Fin 4 → ℝ)).prod (vol .dS)) := t.int.mul_prod (test_vint f.2)
  have l := lim_int (G := G) (H := Hk m) ((t.1.continuous.comp continuous_fst).mul (f.2.1.continuous.comp continuous_snd)) Kc inK Gi (Hk_cont km fun z hz => ⟨hz.1.1, Kp _ hz.2⟩)
  have left := wM_lim km t n (wd m f : OneP)
  refine ⟨l.2 0 (by simp), ?_⟩
  rw [wd_eq km (isVm_chart km hg), Submodule.coe_inner]
  refine tendsto_nhds_unique (left.congr' ?_) l.1
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε he
  rw [integral_prod _ (l.2 ε ⟨he.1.le, he.2.le⟩)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  by_cases k : gch g.1 x = 0
  · simp [hG, k]
  have x0 := (inS x k).1
  have tb := tptI_tb he.1 x
  have i := wd_ip km f _ (hc_tube tb (el_ne tb))
  rw [kd_hc tb, Submodule.coe_inner, kv_val tb] at i
  rw [← inner_conj_symm, i, ← integral_conj, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  simp only [hG, Hk]; rw [map_mul, Complex.conj_ofReal]; push_cast; ring

lemma ff_meas (m : ℝ) {f g : (Fin 5 → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) : Measurable fun X => ∫ Y, ((f Y * g X : ℝ) : ℂ) * FM m (form .dS Y X : ℝ) ∂vol .dS := by
  have h1 : Measurable fun z : (Fin 5 → ℝ) × (Fin 5 → ℝ) => ((form .dS z.2 z.1 : ℝ) : ℂ) := (Complex.continuous_ofReal.comp ((form_cont2 .dS).comp continuous_swap)).measurable
  have h4 : Measurable fun z : (Fin 5 → ℝ) × (Fin 5 → ℝ) => ((f z.2 * g z.1 : ℝ) : ℂ) := (Complex.continuous_ofReal.comp ((hf.comp continuous_snd).mul (hg.comp continuous_fst))).measurable
  have h5 : Measurable fun z : (Fin 5 → ℝ) × (Fin 5 → ℝ) => ((f z.2 * g z.1 : ℝ) : ℂ) * FM m (form .dS z.2 z.1 : ℝ) := h4.mul ((FM_meas m).comp h1)
  exact (StronglyMeasurable.integral_prod_right (ν := vol .dS) (f := fun X Y => ((f Y * g X : ℝ) : ℂ) * FM m (form .dS Y X : ℝ)) h5.stronglyMeasurable).measurable

/-- The integrand in the chart. -/
lemma chart_pt {f g : (Fin 5 → ℝ) → ℝ} (hg : InCh .dS g) (s : Sl f g) (x : Fin 4 → ℝ) {Y : Fin 5 → ℝ} (hY : Pt .dS Y) :
    ((gch g x * f Y : ℝ) : ℂ) * Hk m 0 (x, Y) = (((|rel .dS x| ^ 4)⁻¹ : ℝ) : ℂ) * (((f Y * g (rhc .dS x) : ℝ) : ℂ) * FM m (form .dS Y (rhc .dS x) : ℝ)) := by
  have e : ((gch g x * f Y : ℝ) : ℂ) = (((|rel .dS x| ^ 4)⁻¹ : ℝ) : ℂ) * ((f Y * g (rhc .dS x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; rw [gch_val]; ring
  by_cases k : gch g x * f Y = 0
  · rw [k, Complex.ofReal_zero] at e
    rw [← mul_assoc, ← e, k, Complex.ofReal_zero, zero_mul, zero_mul]
  · obtain ⟨x0, p, q⟩ := in_chart hg x (left_ne_zero_of_mul k)
    rw [Hk_zero m (x, Y) (s _ (subset_tsupport _ (right_ne_zero_of_mul k)) _ q hY p), e, mul_assoc]

/-- The second test function in the chart. -/
lemma chart_apart (km : kap m < 3 / 2) {f g : TestFn} (hg : InCh .dS g.1) (s : Sl f.1 g.1) :
    inner ℂ (wd m f) (wd m g) = ∫ z : (Fin 5 → ℝ) × (Fin 5 → ℝ), ((f.1 z.1 * g.1 z.2 : ℝ) : ℂ) * FM m (form .dS z.1 z.2 : ℝ) ∂(vol .dS).prod (vol .dS) := by
  obtain ⟨li, eq⟩ := chart_lim km hg s
  have mF := ff_meas m f.2.1.continuous g.2.1.continuous
  rw [eq, integral_prod _ li, integral_prod_symm _ (ff_int km f.2 g.2 s), vol_int mF]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  refine Eq.trans (integral_congr_ae ?_) (integral_const_mul _ _)
  filter_upwards [vol_pt .dS] with Y hY using chart_pt hg s x hY

/-- **The two-point function at spacelike separated supports.** -/
theorem wd_apart (km : kap m < 3 / 2) {f g : TestFn} (s : Sl f.1 g.1) :
    inner ℂ (wd m f) (wd m g) = ∫ z : (Fin 5 → ℝ) × (Fin 5 → ℝ), ((f.1 z.1 * g.1 z.2 : ℝ) : ℂ) * FM m (form .dS z.1 z.2 : ℝ) ∂(vol .dS).prod (vol .dS) := by
  obtain ⟨F, h, hh, e⟩ := split (S := .dS) g.2
  have sep : ∀ i, Sl f.1 (h i) := fun i X hX Y hY => s X hX Y ((hh i).2.1 hY)
  have a : wd m g = ∑ i ∈ F, wd m ⟨h i, (hh i).1⟩ := wd_eq km (isVm_congr (isVm_sum km F (fun i _ => (hh i).1) fun i _ => wd_ip km ⟨h i, (hh i).1⟩) fun X hX => (e X hX).symm)
  have b : ∀ i, inner ℂ (wd m f) (wd m ⟨h i, (hh i).1⟩) = ∫ z : (Fin 5 → ℝ) × (Fin 5 → ℝ), ((f.1 z.1 * h i z.2 : ℝ) : ℂ) * FM m (form .dS z.1 z.2 : ℝ) ∂(vol .dS).prod (vol .dS) := fun i => by
    obtain ⟨M, n, p, q⟩ := isom_inv i.2
    have tf := test_comp i.1 p q f.2
    have th := test_comp i.1 p q (hh i).1
    have k1 : IsVm m (fun X => h i (i.1 *ᵥ X)) (wd m ⟨_, th.1⟩) := wd_ip km ⟨_, th.1⟩
    have k2 : IsVm m (fun X => f.1 (i.1 *ᵥ X)) (wd m ⟨_, tf.1⟩) := wd_ip km ⟨_, tf.1⟩
    have s' : Sl (fun X => f.1 (i.1 *ᵥ X)) (fun X => h i (i.1 *ᵥ X)) := fun X hX Y hY pX pY => by
      have := sep i _ (tf.2 X hX) _ (th.2 Y hY) (isom_pt i.2 pX) (isom_pt i.2 pY)
      rwa [iso_form i.2] at this
    have c := chart_apart km (f := ⟨_, tf.1⟩) (g := ⟨_, th.1⟩) (hh i).2.2 s'
    rw [wd_eq (f := ⟨h i, (hh i).1⟩) km (isVm_move km i.2 k1), wd_eq (f := f) km (isVm_move km i.2 k2), UM_iso km i.2, c]
    have mp := (vol_inv i.2).prod (vol_inv i.2)
    have em : MeasurableEmbedding (Prod.map (fun X => i.1 *ᵥ X) (fun X => i.1 *ᵥ X)) := (mulVec_emb q).prodMap (mulVec_emb q)
    refine Eq.trans ?_ (mp.integral_comp em fun z => ((f.1 z.1 * h i z.2 : ℝ) : ℂ) * FM m (form .dS z.1 z.2 : ℝ))
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Prod.map, iso_form i.2]
  rw [a, inner_sum, Finset.sum_congr rfl fun i _ => b i, ← integral_finsetSum _ fun i _ => ff_int km f.2 (hh i).1 (sep i)]
  refine integral_congr_ae ?_
  filter_upwards [ae_pt2 (S := .dS)] with z hz
  rw [e z.2 hz.2, Finset.sum_apply, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]

/-- **Locality**: the inner product is real. -/
theorem wd_im (km : kap m < 3 / 2) {f g : TestFn} (s : Sl f.1 g.1) : (inner ℂ (wd m f) (wd m g)).im = 0 := by
  have e : ∫ z : (Fin 5 → ℝ) × (Fin 5 → ℝ), ((f.1 z.1 * g.1 z.2 : ℝ) : ℂ) * FM m (form .dS z.1 z.2 : ℝ) ∂(vol .dS).prod (vol .dS)
      = ∫ z : (Fin 5 → ℝ) × (Fin 5 → ℝ), ((f.1 z.1 * g.1 z.2 * (FM m (form .dS z.1 z.2 : ℝ)).re : ℝ) : ℂ) ∂(vol .dS).prod (vol .dS) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_pt2 (S := .dS)] with z hz
    by_cases k : f.1 z.1 * g.1 z.2 = 0
    · simp [k]
    rw [Complex.ofReal_mul (f.1 z.1 * g.1 z.2), FM_real m (s _ (subset_tsupport _ (left_ne_zero_of_mul k)) _ (subset_tsupport _ (right_ne_zero_of_mul k)) hz.1 hz.2)]
  rw [wd_apart km s, e, integral_complex_ofReal, Complex.ofReal_im]

end RealTime.DsM
