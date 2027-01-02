import RealTime.AdsTTwo
import RealTime.LatStatement

/-!
# All moments of a state, and the symmetries of its law

For limits `σ` of finite-volume Gibbs states with couplings `k` on a set `D` of sites all moments increase with the volume (Griffiths' second inequality).
So they do not depend on the sequence of volumes, and have the symmetries of `k`.  Since the spins have Gaussian tails, the same holds for the characteristic functional
`chr σ f = ∫ exp(i ∑ f_x φ_x) dσ`, `f` with finite support: `chr_unique`, `chr_equiv`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal
open DSTriviality DSTriviality.Dom DSTriviality.Flat
open DSTriviality.Current (Z4)
open DSTriviality.Phi4 (Cfg ext ext_in ext_out SubG Loc loc_lin loc_coord loc_lexp)
open DSTriviality.Spin (Law Tm ev ev_ext0 ev_equiv ext0 sd compare_gen same_moments)
open DSTriviality.PhiFour (Pos pair nsq nsq_nonneg)

namespace RealTime.Lat

/-- The product of the spins in a list of sites. -/
def mon {ι : Type*} (l : List ι) (φ : ι → ℝ) : ℝ := (l.map φ).prod

lemma mon_nil {ι : Type*} : mon ([] : List ι) = fun _ => 1 := by ext; simp [mon]
lemma mon_cons {ι : Type*} (x : ι) (l : List ι) : mon (x :: l) = fun φ => φ x * mon l φ := by ext; simp [mon]

section gks
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Measure ℝ}

lemma tm_mon (l : List ι) : Tm (nsq (ι := ι)) (mon l) := by
  induction l with
  | nil => rw [mon_nil]; exact Tm.const 1
  | cons x l ih => rw [mon_cons]; exact (Spin.tm_coord x).mul ih

omit [Fintype ι] [DecidableEq ι] in
lemma pos_mon (l : List ι) : Pos (mon l) := by
  induction l with
  | nil => rw [mon_nil]; exact Pos.const zero_le_one
  | cons x l ih => rw [mon_cons]; exact (Pos.coord x).mul ih

omit [Fintype ι] [DecidableEq ι] in
/-- Sums and differences of a product are polynomials in sums and differences. -/
lemma sd_mon (l : List ι) : ∃ p q : (ι × Fin 2 → ℝ) → ℝ, Pos p ∧ Pos q ∧ ∀ e : (ι → ℝ) × (ι → ℝ), p (fun k => sd k e) = mon l e.1 + mon l e.2 ∧ q (fun k => sd k e) = mon l e.1 - mon l e.2 := by
  induction l with
  | nil => exact ⟨fun _ => 2, fun _ => 0, Pos.const (by norm_num), Pos.const le_rfl, fun e => by simp [mon]; norm_num⟩
  | cons x l ih =>
    obtain ⟨p, q, hp, hq, h⟩ := ih
    have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    refine ⟨fun X => 1 / 2 * (p X * X (x, 0) + q X * X (x, 1)), fun X => 1 / 2 * (p X * X (x, 1) + q X * X (x, 0)),
      (Pos.const h2).mul ((hp.mul (Pos.coord _)).add (hq.mul (Pos.coord _))), (Pos.const h2).mul ((hp.mul (Pos.coord _)).add (hq.mul (Pos.coord _))), fun e => ?_⟩
    have a := (h e).1
    have b := (h e).2
    dsimp only at a b ⊢
    rw [a, b]
    simp only [mon, List.map_cons, List.prod_cons, sd, ite_true, one_ne_zero, ite_false]
    constructor <;> ring

theorem gks_mono (hρ : Law ρ) {J J' : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ J' x y) (hJ : ∀ x y, J' x y ≤ J x y) (l : List ι) : ev ρ J' (mon l) ≤ ev ρ J (mon l) := by
  obtain ⟨p, q, -, hq, h⟩ := sd_mon l
  exact compare_gen hρ hρ (same_moments hρ) h0 hJ (tm_mon l) hq fun e => (h e).2

theorem gks_nonneg (hρ : Law ρ) {J : Matrix ι ι ℝ} (h0 : ∀ x y, 0 ≤ J x y) (l : List ι) : 0 ≤ ev ρ J (mon l) := by
  have := hρ.fin
  refine div_nonneg ?_ (Spin.Z_pos hρ J).le
  have hN := nsq_nonneg (ι := ι)
  refine Spin.moments_exp_nonneg hN (Spin.nsq_int hρ) Spin.tm_coord (fun a => ?_) (q := mon l) (p := pair J) (pos_mon l) (PhiFour.pos_pair h0) (c := ∑ i, ∑ j, |J i j|) (by positivity) (PhiFour.pair_bound J)
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : ι => ρ) (f := fun i (e : ℝ) => e ^ a i)
  rw [h]
  refine Finset.prod_nonneg fun i _ => ?_
  rcases Nat.even_or_odd (a i) with k | k
  · exact integral_nonneg fun e => k.pow_nonneg _
  · have m := hρ.even.integral_comp' (f := MeasurableEquiv.neg ℝ) (fun e : ℝ => e ^ a i)
    change ∫ e : ℝ, (-e) ^ a i ∂ρ = _ at m
    simp only [k.neg_pow, integral_neg] at m
    linarith

end gks

lemma mon_map {α β : Type*} (e : α → β) (l : List α) (φ : β → ℝ) : mon (l.map e) φ = mon l fun x => φ (e x) := by unfold mon; rw [List.map_map]; rfl

lemma mon_ext {V : Finset Z4} {l : List Z4} (h : ¬ ∀ x ∈ l, x ∈ V) (φ : V → ℝ) : mon l (ext V φ) = 0 := by
  push Not at h
  obtain ⟨x, hx, hV⟩ := h
  exact List.prod_eq_zero (List.mem_map.2 ⟨x, hx, ext_out φ hV⟩)

lemma mon_ext' {V : Finset Z4} (l : List V) (φ : V → ℝ) : mon (l.map Subtype.val) (ext V φ) = mon l φ := by
  rw [mon_map]; congr 1; ext x; exact ext_in φ x

/-- Moments in the volume `V`. -/
noncomputable def mV (ρ : Measure ℝ) (K : Z4 → Z4 → ℝ) (V : Finset Z4) (l : List Z4) : ℝ := ev ρ (fun a b : V => K a b) fun φ => mon l (ext V φ)

section vol
variable {ρ : Measure ℝ} {K : Z4 → Z4 → ℝ}

theorem mV_mono (hρ : Law ρ) (h0 : ∀ x y, 0 ≤ K x y) {V W : Finset Z4} (h : V ⊆ W) (l : List Z4) : mV ρ K V l ≤ mV ρ K W l := by
  by_cases hV : ∀ x ∈ l, x ∈ V
  · lift l to List V using hV
    set e : V ↪ W := Function.Embedding.mk (fun a : V => (⟨a, h a.2⟩ : W)) fun a b h => Subtype.ext (by simpa using h) with he
    have a : mV ρ K V (l.map Subtype.val) = ev ρ (fun a b : V => (fun a b : W => K a b) (e a) (e b)) (mon l) := by
      unfold mV; congr 1; ext φ; exact mon_ext' l φ
    have b : mV ρ K W (l.map Subtype.val) = ev ρ (fun a b : W => K a b) (mon (l.map e)) := by
      unfold mV; congr 1; ext φ
      rw [← mon_ext', List.map_map]; rfl
    have c : ev ρ (ext0 e fun a b : W => K a b) (mon (l.map e)) = ev ρ (fun a b : V => (fun a b : W => K a b) (e a) (e b)) (mon l) := by
      rw [← ev_ext0 hρ e (fun a b : W => K a b) (mon l)]; congr 1; ext φ; exact mon_map e l φ
    rw [a, b, ← c]
    refine gks_mono hρ (fun a b => ?_) (fun a b => ?_) _ <;> unfold ext0 <;> split_ifs
    · exact h0 _ _
    · exact le_rfl
    · exact le_rfl
    · exact h0 _ _
  · have z : mV ρ K V l = 0 := by unfold mV; simp [mon_ext hV, ev]
    rw [z]
    by_cases hW : ∀ x ∈ l, x ∈ W
    · lift l to List W using hW
      unfold mV; simp only [mon_ext']; exact gks_nonneg hρ (fun _ _ => h0 _ _) _
    · unfold mV; simp [mon_ext hW, ev]

lemma mV_perm (hρ : Law ρ) (σ : Z4 ≃ Z4) (h : ∀ x y, K (σ x) (σ y) = K x y) (V : Finset Z4) (l : List Z4) : mV ρ K (V.map σ.toEmbedding) (l.map σ) = mV ρ K V l := by
  have m : ∀ x, σ x ∈ V.map σ.toEmbedding ↔ x ∈ V := fun x => by simp
  let e : V ≃ V.map σ.toEmbedding := ⟨fun z => ⟨σ z, (m z).2 z.2⟩, fun z => ⟨σ.symm z, (m _).1 (by rw [σ.apply_symm_apply]; exact z.2)⟩, fun z => by simp, fun z => by simp⟩
  have := ev_equiv hρ e (fun a b => K a b) fun φ => mon l (ext V φ)
  have k : (fun x y : V => K (e x) (e y)) = fun x y : V => K x y := by ext a b; exact h a b
  rw [k] at this
  unfold mV
  rw [← this]; congr 1; ext φ
  rw [mon_map]; congr 1; ext x
  by_cases hx : x ∈ V
  · rw [ext_in _ ⟨x, hx⟩]; exact ext_in φ ⟨σ x, (m x).2 hx⟩
  · rw [ext_out _ hx, ext_out _ (mt (m x).1 hx)]

end vol

/-! ### The characteristic functional -/

lemma pr_add (f g : Z4 →₀ ℝ) (φ : Z4 → ℝ) : pr (f + g) φ = pr f φ + pr g φ := Finsupp.sum_add_index' (by simp) fun _ _ _ => add_mul _ _ _
lemma pr_smul (c : ℝ) (f : Z4 →₀ ℝ) (φ : Z4 → ℝ) : pr (c • f) φ = c * pr f φ := by
  unfold pr; rw [Finsupp.sum_smul_index' (by simp), Finsupp.mul_sum]; simp only [smul_eq_mul, mul_assoc]
lemma pr_neg (f : Z4 →₀ ℝ) (φ : Z4 → ℝ) : pr (-f) φ = -pr f φ := by have := pr_smul (-1) f φ; rwa [neg_one_smul, neg_one_mul] at this
lemma pr_sub (f g : Z4 →₀ ℝ) (φ : Z4 → ℝ) : pr (f - g) φ = pr f φ - pr g φ := by rw [sub_eq_add_neg, pr_add, pr_neg]; ring
lemma pr_zero (φ : Z4 → ℝ) : pr 0 φ = 0 := Finsupp.sum_zero_index

lemma pr_mv (e : Z4 ≃ Z4) (f : Z4 →₀ ℝ) (φ : Z4 → ℝ) : pr (mv e f) φ = pr f fun x => φ (e x) := Finsupp.sum_equivMapDomain _ _ _

lemma pr_eq (f : Z4 →₀ ℝ) (φ : Z4 → ℝ) : pr f φ = ∑ x ∈ f.support, f x * φ x := rfl

lemma pr_cont (f : Z4 →₀ ℝ) : Continuous (pr f) := by
  have : pr f = fun φ => ∑ x ∈ f.support, f x * φ x := funext (pr_eq f)
  rw [this]; fun_prop

section sub
variable {M : ℝ} {μ μ' : ProbabilityMeasure Cfg}

lemma sub_loc (h : SubG M (μ : Measure Cfg)) (M0 : 0 ≤ M) {s : Finset Z4} {F : Cfg → ℝ} (hF : Loc s F) : Integrable F (μ : Measure Cfg) :=
  (Phi4.loc_int M0 (fun _ => h) tendsto_const_nhds hF).1

lemma loc_pr (f : Z4 →₀ ℝ) : Loc f.support (pr f) := loc_lin f.support f

lemma chr_sum (h : SubG M (μ : Measure Cfg)) (M0 : 0 ≤ M) (f : Z4 →₀ ℝ) : chr μ f = ∑' n : ℕ, Complex.I ^ n / n.factorial * ((∫ φ, pr f φ ^ n ∂(μ : Measure Cfg) : ℝ) : ℂ) := by
  have e1 := sub_loc h M0 (loc_lexp f.support f)
  have e2 := sub_loc h M0 (loc_lexp f.support fun x => -f x)
  have B : Integrable (fun φ => Real.exp |pr f φ|) (μ : Measure Cfg) := by
    refine (e1.add e2).mono' ((pr_cont f).abs.rexp).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine (Phi4.exp_abs_le (pr f φ)).trans_eq ?_
    simp only [Pi.add_apply, pr_eq, neg_mul, sum_neg_distrib]
  have se : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := fun x => by
    have := NormedSpace.expSeries_div_hasSum_exp x
    rwa [← Real.exp_eq_exp_ℝ] at this
  have H := hasSum_integral_of_dominated_convergence (μ := (μ : Measure Cfg)) (F := fun (n : ℕ) φ => Complex.I ^ n / n.factorial * ((pr f φ ^ n : ℝ) : ℂ))
    (f := fun φ => Complex.exp ((pr f φ : ℂ) * Complex.I)) (fun n φ => |pr f φ| ^ n / (n.factorial : ℝ))
    (fun n => (continuous_const.mul (Complex.continuous_ofReal.comp ((pr_cont f).pow n))).aestronglyMeasurable)
    (fun n => ae_of_all _ fun φ => by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast, Complex.norm_real, norm_pow, Real.norm_eq_abs, one_div, inv_mul_eq_div])
    (ae_of_all _ fun φ => (se _).summable) (by simpa only [(se _).tsum_eq] using B) (ae_of_all _ fun φ => by
      have := NormedSpace.expSeries_div_hasSum_exp ((pr f φ : ℂ) * Complex.I)
      rw [← Complex.exp_eq_exp_ℂ] at this
      refine this.congr_fun fun n => ?_
      rw [mul_pow]; push_cast; ring)
  unfold chr
  rw [← H.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [integral_const_mul]; congr 1; exact integral_ofReal

lemma pow_mon (f : Z4 →₀ ℝ) (n : ℕ) (φ : Cfg) : pr f φ ^ n = ∑ p : Fin n → f.support, (∏ i, f (p i)) * mon (List.ofFn fun i => (p i : Z4)) φ := by
  rw [pr_eq, ← sum_coe_sort, Fintype.sum_pow]
  refine sum_congr rfl fun p _ => ?_
  rw [prod_mul_distrib]; congr 1
  unfold mon; rw [List.map_ofFn, List.prod_ofFn]; rfl

lemma loc_mon (l : List Z4) : Loc l.toFinset (mon l) := by
  induction l with
  | nil => rw [mon_nil]; exact ⟨continuous_const, 1, 0, zero_le_one, le_rfl, fun σ => by simp⟩
  | cons x l ih => rw [mon_cons]; exact ((loc_coord x).mono (by simp)).mul (ih.mono (by simp))

/-- The characteristic functional is determined by the moments. -/
theorem chr_eq (h : SubG M (μ : Measure Cfg)) (h' : SubG M (μ' : Measure Cfg)) (M0 : 0 ≤ M) (e : Z4 ≃ Z4) (k : ∀ l, ∫ φ, mon (l.map e) φ ∂(μ : Measure Cfg) = ∫ φ, mon l φ ∂(μ' : Measure Cfg)) (f : Z4 →₀ ℝ) :
    chr μ (mv e f) = chr μ' f := by
  rw [chr_sum h M0, chr_sum h' M0]
  refine tsum_congr fun n => ?_
  congr 2
  have i : ∀ l, Integrable (mon l) (μ : Measure Cfg) := fun l => sub_loc h M0 (loc_mon l)
  have i' : ∀ l, Integrable (mon l) (μ' : Measure Cfg) := fun l => sub_loc h' M0 (loc_mon l)
  have j : ∀ l, Integrable (fun φ : Cfg => mon l fun x => φ (e x)) (μ : Measure Cfg) := fun l => (i (l.map e)).congr (ae_of_all _ fun φ => mon_map e l φ)
  simp only [pr_mv, pow_mon]
  rw [integral_finsetSum _ fun p _ => (j _).const_mul _, integral_finsetSum _ fun p _ => (i' _).const_mul _]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_const_mul, integral_const_mul]
  congr 1
  rw [← k]; simp only [mon_map]

end sub

/-! ### States -/

section lim
variable {ρ : Measure ℝ} {J : ℝ≥0} {k : Z4 → Z4 → ℝ} {D : Z4 → Prop} (N : Nice ρ) (H : Below J k D) {M : ℝ} (hM : Bdd ρ J M) {U : ℝ} (U0 : 0 ≤ U) (hU : ∀ x, D x → -U ≤ k x x)

include H hU in
lemma pad_nonneg (x y : Z4) : 0 ≤ AdsT.pad k D U x y := by
  unfold AdsT.pad
  split_ifs with h e
  · subst e; linarith [hU x h.1]
  · rw [add_zero]; exact H.off x y h.1 h.2 e
  · exact le_rfl

include U0 in
/-- The diagonal is moved into the single-spin law. -/
lemma shift_law : ∃ ρ', Law ρ' ∧ ∀ W : Finset Z4, (∀ x ∈ W, D x) → ∀ F : Cfg → ℝ, Measurable F →
    ∫ φ, F φ ∂(law N.law k W : Measure Cfg) = ev ρ' (fun a b : W => AdsT.pad k D U a b) fun φ => F (ext W φ) := by
  obtain ⟨ρ', hρ, -, -, sh⟩ := N.shift U U0
  refine ⟨ρ', hρ, fun W hW F hF => ?_⟩
  rw [law_ev N.law W hF]
  refine (sh _ (f := fun φ => F (ext W φ)) (hF.comp (Phi4.ext_meas W))).trans ?_
  congr 1
  ext a b
  change k a b + U * (1 : Matrix W W ℝ) a b = AdsT.pad k D U a b
  unfold AdsT.pad
  rw [ite_eq_left ⟨hW a a.2, hW b b.2⟩, Matrix.one_apply]
  simp only [Subtype.ext_iff]; split_ifs <;> simp

include H hM in
lemma lim_sub {σ : ProbabilityMeasure Cfg} (h : IsLim N.law k D σ) : SubG M (σ : Measure Cfg) := by
  obtain ⟨V, hV, l⟩ := h
  exact fun x h => ⟨(lim_loc N H hM hV l (Phi4.loc_exp x h)).1, le_of_tendsto' (lim_loc N H hM hV l (Phi4.loc_exp x h)).2 fun i => (law_sub N H hM (hV.1 i) x h).2⟩

include H hM U0 hU in
/-- Moments with respect to two limits. -/
lemma mom_le {σ σ' : ProbabilityMeasure Cfg} (h : IsLim N.law k D σ) (h' : IsLim N.law k D σ') (e : Z4 ≃ Z4) (eD : ∀ x, D (e x) ↔ D x) (ek : ∀ x y, k (e x) (e y) = k x y) (l : List Z4) :
    ∫ φ, mon l φ ∂(σ : Measure Cfg) ≤ ∫ φ, mon (l.map e) φ ∂(σ' : Measure Cfg) := by
  obtain ⟨ρ', hρ, sh⟩ := shift_law N (D := D) (k := k) U0
  have K0 := pad_nonneg (U := U) H hU
  obtain ⟨V, hV, c⟩ := h
  obtain ⟨V', hV', c'⟩ := h'
  have m : ∀ l, Measurable fun φ : Cfg => mon l φ := fun l => (loc_mon l).1.measurable
  refine le_of_tendsto' (lim_loc N H hM hV c (loc_mon l)).2 fun i => ?_
  rw [sh _ (hV.1 i) _ (m l)]
  change mV ρ' (AdsT.pad k D U) (V i) l ≤ _
  rw [← mV_perm hρ e (fun a b => by
    unfold AdsT.pad
    by_cases h : D a ∧ D b
    · rw [ite_eq_left h, ite_eq_left ⟨(eD a).2 h.1, (eD b).2 h.2⟩, ek]; congr 1; exact if_congr e.injective.eq_iff rfl rfl
    · rw [ite_eq_right h, ite_eq_right fun q => h ⟨(eD a).1 q.1, (eD b).1 q.2⟩]) (V i) l]
  refine ge_of_tendsto (lim_loc N H hM hV' c' (loc_mon (l.map e))).2 ?_
  filter_upwards [hV'.sub (s := (V i).map e.toEmbedding) fun z hz => by
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
    exact (eD w).2 (hV.1 i w hw)] with j hj
  rw [sh _ (hV'.1 j) _ (m _)]
  exact mV_mono hρ K0 hj _

include H hM U0 hU in
/-- Moments have the symmetries of the couplings. -/
lemma mom_eq {σ σ' : ProbabilityMeasure Cfg} (h : IsLim N.law k D σ) (h' : IsLim N.law k D σ') (e : Z4 ≃ Z4) (eD : ∀ x, D (e x) ↔ D x) (ek : ∀ x y, k (e x) (e y) = k x y) (l : List Z4) :
    ∫ φ, mon (l.map e) φ ∂(σ : Measure Cfg) = ∫ φ, mon l φ ∂(σ' : Measure Cfg) := by
  refine le_antisymm ?_ (mom_le N H hM U0 hU h' h e eD ek l)
  have := mom_le N H hM U0 hU h h' e.symm (fun z => by rw [← eD, e.apply_symm_apply]) (fun a b => by rw [← ek, e.apply_symm_apply, e.apply_symm_apply]) (l.map e)
  simpa [List.map_map, Function.comp_def] using this

include H hM U0 hU in
/-- **The law of a state has the symmetries of the couplings, and does not depend on the sequence of volumes.** -/
theorem chr_equiv {σ σ' : ProbabilityMeasure Cfg} (h : IsLim N.law k D σ) (h' : IsLim N.law k D σ') (e : Z4 ≃ Z4) (eD : ∀ x, D (e x) ↔ D x) (ek : ∀ x y, k (e x) (e y) = k x y) (f : Z4 →₀ ℝ) :
    chr σ (mv e f) = chr σ' f := by
  exact chr_eq (lim_sub N H hM h) (lim_sub N H hM h') hM.1 e (mom_eq N H hM U0 hU h h' e eD ek) f

end lim

end RealTime.Lat
