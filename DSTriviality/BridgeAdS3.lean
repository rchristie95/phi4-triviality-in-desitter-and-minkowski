module

public import DSTriviality.AdSGreen
public import DSTriviality.BridgeAdS2

/-!
# Anti-de Sitter space at bare mass `M² = -2`

`conf_phi`, `conf_ising`: the statement `AdsConf` of `StatementAdS3.lean` holds for all `φ⁴` models with `l > 0` and for the Ising model.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal CompactlySupported
open DSTriviality DSTriviality.Flat DSTriviality.Dom
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm)
open DSTriviality.Phi4 (Cfg)

namespace FlatTriviality

/-! ### Second moments of two sums -/

section two
variable {ρ : Measure ℝ}

lemma ev_two2 {ι : Type} [Fintype ι] [DecidableEq ι] (hρ : Spin.Law ρ) (A : Matrix ι ι ℝ) (c d : ι → ℝ) :
    Spin.ev ρ A (fun φ => (∑ x, c x * φ x) * ∑ x, d x * φ x) = ∑ x, ∑ y, c x * d y * Spin.G ρ A x y := by
  have e : ∀ φ : ι → ℝ, (∑ x, c x * φ x) * ∑ x, d x * φ x = ∑ x, ∑ y, c x * d y * (φ x * φ y) := fun φ => by
    rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have t : ∀ x y, Spin.Tm (PhiFour.nsq (ι := ι)) fun φ => c x * d y * (φ x * φ y) := fun x y => (Spin.Tm.const _).mul ((Spin.tm_coord _).mul (Spin.tm_coord _))
  simp only [e]
  rw [Spin.ev_sum hρ _ _ fun x => Spin.Tm.sum PhiFour.nsq_nonneg _ fun y => t x y]
  simp only [Spin.ev_sum hρ _ _ fun y => t _ y, Spin.ev_mul]
  rfl

lemma law_two2 (L : Spin.Law ρ) {k : Z4 → Z4 → ℝ} (V s : Finset Z4) (hs : s ⊆ V) (w v : Z4 → ℝ) :
    ∫ σ, lin s w σ * lin s v σ ∂(law L k V : Measure Cfg) = ∑ x ∈ s, ∑ y ∈ s, w x * v y * Spin.gV ρ k V x y := by
  have me : Measurable fun σ : Cfg => lin s w σ * lin s v σ := by unfold lin; fun_prop
  rw [law_ev L V me]
  unfold lin
  simp only [lin_ext]
  rw [ev_two2 L]
  have c : ∀ F : Z4 → ℝ, ∑ x : V, (if (x : Z4) ∈ s then F x else 0) = ∑ x ∈ s, F x := fun F => by
    rw [Finset.sum_coe_sort V fun x => if x ∈ s then F x else 0, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hs]
  rw [← c]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rw [← c]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rw [gV_in x.2 y.2]
    · simp
  · simp

variable (N : Nice ρ) {J : ℝ≥0} (fin : ∀ x, SS ρ J x ≠ ∞) {M : ℝ} (hM : Bdd ρ J M)
include fin hM

/-- The flat model. -/
lemma flat_two2 {μ : ProbabilityMeasure Cfg} (h : IsLim N.law (fl J) (fun _ => True) μ) (s : Finset Z4) (w v : Z4 → ℝ) :
    ∫ σ, lin s w σ * lin s v σ ∂(μ : Measure Cfg) = ∑ x ∈ s, ∑ y ∈ s, w x * v y * GJ ρ J (x - y) := by
  obtain ⟨V, hV, l⟩ := h
  have t := (lim_loc N (below_fl J) hM hV l ((lin_loc s w).mul (lin_loc s v))).2
  refine tendsto_nhds_unique t ?_
  have st := hV.sub (s := s) fun _ _ => trivial
  have g : ∀ x ∈ s, ∀ y ∈ s, Tendsto (fun i => Spin.gV ρ (fl J) (V i) x y) atTop (𝓝 (GJ ρ J (x - y))) := fun x _ y _ => by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun i => (gV_le_lim N.law fin _ x y).trans_lt ha⟩
    have k := gV_lim N.law fin (V := zb) (fun _ => subset_rfl) x y
    obtain ⟨m, hm⟩ := (k.eventually_const_lt ha).exists
    filter_upwards [hV.sub (s := zb m) fun _ _ => trivial] with i hi
    exact hm.trans_le (Spin.gV_mono N.law fl_nonneg hi x y)
  refine (tendsto_finsetSum _ fun x hx => tendsto_finsetSum _ fun y hy => (g x hx y hy).const_mul (w x * v y)).congr' ?_
  filter_upwards [st] with i hi
  exact (law_two2 N.law _ _ hi w v).symm

/-- The model on the half-space with the flat couplings: between the flat two-point function minus its image, and the flat two-point function. -/
lemma half_two2 (R : ReflLaw ρ) {k : Z4 → Z4 → ℝ} (hk : ∀ x y, HS x → HS y → k x y = fl J x y) {ν : ProbabilityMeasure Cfg} (h : IsLim N.law k HS ν) {s : Finset Z4} (hs : ∀ x ∈ s, HS x)
    {w v : Z4 → ℝ} (w0 : ∀ x, 0 ≤ w x) (v0 : ∀ x, 0 ≤ v x) :
    ∑ x ∈ s, ∑ y ∈ s, w x * v y * GJ ρ J (x - y) - ∑ x ∈ s, ∑ y ∈ s, w x * v y * GJ ρ J (x - flp y) ≤ ∫ σ, lin s w σ * lin s v σ ∂(ν : Measure Cfg) ∧
    ∫ σ, lin s w σ * lin s v σ ∂(ν : Measure Cfg) ≤ ∑ x ∈ s, ∑ y ∈ s, w x * v y * GJ ρ J (x - y) := by
  classical
  have H : Below J k HS := ⟨fun x y hx hy _ => by rw [hk x y hx hy]; exact fl_nonneg _ _, fun x y hx hy => (hk x y hx hy).le, fun x y hx hy => by rw [hk x y hx hy, hk y x hy hx]; exact fl_symm _ _⟩
  obtain ⟨V, hV, l⟩ := h
  have t := (lim_loc N H hM hV l ((lin_loc s w).mul (lin_loc s v))).2
  have st := hV.sub hs
  have ek : ∀ i x y, Spin.gV ρ k (V i) x y = Spin.gV ρ (fl J) (V i) x y := fun i x y => by
    unfold Spin.gV
    have : (fun a b : V i => k a b) = fun a b : V i => fl J a b := by ext a b; exact hk _ _ (hV.1 i a a.2) (hV.1 i b b.2)
    rw [this]
  have fe : ∀ z : Z4, rth 0 (3, false) z = flp z := fun z => by unfold rth sgq Spin.refl flp; simp
  have hp : ∀ z : Z4, 0 < ht 0 (3, false) z ↔ HS z := fun z => by simp [ht, sgq, HS]
  constructor
  · -- a symmetric box
    have step : ∀ m, s ⊆ zb m → ∑ x ∈ s, ∑ y ∈ s, w x * v y * Spin.gV ρ (fl J) (sbox 0 (3, false) m) x y - ∑ x ∈ s, ∑ y ∈ s, w x * v y * GJ ρ J (x - flp y) ≤ ∫ σ, lin s w σ * lin s v σ ∂(ν : Measure Cfg) := fun m hm => by
      refine ge_of_tendsto t ?_
      filter_upwards [st, hV.sub (s := side 0 (3, false) (sbox 0 (3, false) m)) fun x hx => (hp x).1 (Finset.mem_filter.1 hx).2] with i h1 h2
      rw [law_two2 N.law _ _ h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun y hy => ?_
      have sW : ∀ z ∈ s, z ∈ side 0 (3, false) (sbox 0 (3, false) m) := fun z hz => Finset.mem_filter.2 ⟨Finset.mem_union_left _ (hm hz), (hp z).2 (hs z hz)⟩
      have a := R 0 (3, false) J (sbox 0 (3, false) m) (fun x hx => sbox_sym hx) x (sW x hx) y (sW y hy)
      have b := gV_le_lim N.law fin (sbox 0 (3, false) m) x (rth 0 (3, false) y)
      rw [fe] at a b
      have c := Spin.gV_mono N.law (fl_nonneg (J := J)) h2 x y
      rw [ek, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (w0 x) (v0 y))
      change _ ≤ GJ ρ J (x - flp y) at b
      linarith
    have T : Tendsto (fun m => ∑ x ∈ s, ∑ y ∈ s, w x * v y * Spin.gV ρ (fl J) (sbox 0 (3, false) m) x y - ∑ x ∈ s, ∑ y ∈ s, w x * v y * GJ ρ J (x - flp y)) atTop
        (𝓝 (∑ x ∈ s, ∑ y ∈ s, w x * v y * GJ ρ J (x - y) - ∑ x ∈ s, ∑ y ∈ s, w x * v y * GJ ρ J (x - flp y))) :=
      (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => (gV_lim N.law fin (fun m => Finset.subset_union_left) x y).const_mul _).sub_const _
    refine le_of_tendsto T ?_
    filter_upwards [eventually_ge_atTop (s.sup nrm)] with m hm
    exact step m fun x hx => mem_zb.2 ((Finset.le_sup (f := nrm) hx).trans hm)
  · refine le_of_tendsto t ?_
    filter_upwards [st] with i h1
    rw [law_two2 N.law _ _ h1]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    rw [ek]
    exact mul_le_mul_of_nonneg_left (gV_le_lim N.law fin _ x y) (mul_nonneg (w0 x) (v0 y))

end two

/-! ### The reflection on the lattice -/

lemma flp_flp (x : Site) : flp (flp x) = x := by unfold flp; ext i; by_cases h : i = 3 <;> simp [h]

lemma th_pt (L : ℕ) (x : Site) : th (Flat.pt L x) = Flat.pt L (flp x) := by
  ext i; rw [th_app]; unfold Flat.pt flp
  by_cases h : i = 3
  · subst h; simp [neg_div]
  · simp [h]

lemma flp_zb {n : ℕ} {x : Site} (h : x ∈ zb n) : flp x ∈ zb n := by
  rw [mem_zb, nrm_le] at h ⊢
  intro i; unfold flp
  by_cases k : i = 3
  · subst k; simpa using h 3
  · simpa [k] using h i

lemma sum_flp (n : ℕ) (F : Site → ℝ) : ∑ x ∈ zb n, F (flp x) = ∑ x ∈ zb n, F x :=
  Finset.sum_nbij' flp flp (fun _ h => flp_zb h) (fun _ h => flp_zb h) (fun x _ => flp_flp x) (fun x _ => flp_flp x) fun _ _ => rfl

/-- Outside a cube the test function is zero. -/
lemma pt_out {F : Test} {R : ℕ} (hR : ∀ y, F y ≠ 0 → ∀ i, |y i| ≤ R) {L : ℕ} (hL : 0 < L) (x : Site) (hx : x ∉ zb (R * L)) : F (Flat.pt L x) = 0 := by
  by_contra k
  have l : (0 : ℝ) < L := by exact_mod_cast hL
  refine hx (mem_zb.2 (nrm_le.2 fun i => ?_))
  have := hR _ k i
  unfold Flat.pt at this
  rw [abs_div, abs_of_pos l, div_le_iff₀ l] at this
  have t : |(x i : ℝ)| ≤ ((R * L : ℕ) : ℝ) := by rw [Nat.cast_mul]; exact this
  have t' : |x i| ≤ ((R * L : ℕ) : ℤ) := by exact_mod_cast t
  rw [Int.abs_eq_natAbs] at t'
  exact_mod_cast t'

/-! ### The free covariance of the two combinations -/

/-- The test function on `ℝ⁴` that gives the two combinations. -/
noncomputable def HH (F G : Test) : Test := (1 / √2 : ℝ) • ((F + G) + (F.comp th + (-1 : ℝ) • G.comp th))

lemma HH_app (F G : Test) (y : Fin 4 → ℝ) : HH F G y = 1 / √2 * (F y + G y + (F (th y) - G (th y))) := by
  change 1 / √2 * (F y + G y + (F (th y) + -1 * G (th y))) = _; ring

lemma HH_cov {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) : freeCov (HH (WW hf) (WW hh)) (HH (WW hf) (WW hh)) = covH green1 f f + covH green2 h h := by
  have E := free_euclid
  set C := freeCov with hC
  obtain ⟨-, a1, a2, a3⟩ := fc_image hf hf
  obtain ⟨-, b1, b2, b3⟩ := fc_image hh hh
  rw [← hC] at a1 a2 b1 b2
  set F := WW hf
  set G := WW hh
  have ar : ∀ f g h, C f (g + h) = C f g + C f h := fun f g h => by rw [E.symm, E.add, E.symm g, E.symm h]
  have sr : ∀ (c : ℝ) f g, C f (c • g) = c * C f g := fun c f g => by rw [E.symm, E.smul, E.symm g]
  have cc : ∀ f : Test, (f.comp th).comp th = f := fun f => by ext y; change f (th (th y)) = f y; rw [th_th']
  have cu : ∀ f g : Test, C (f.comp th) (g.comp th) = C f g := fun f g => E.cube 1 _ f g
  have cv : ∀ f g : Test, C (f.comp th) g = C f (g.comp th) := fun f g => by rw [← cu f (g.comp th), cc]
  have s2 : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by rw [div_mul_div_comm, Real.mul_self_sqrt zero_le_two, one_mul]
  unfold HH
  rw [E.smul, sr, ← mul_assoc, s2]
  simp only [E.add, ar, E.smul, sr, cu, cv]
  rw [E.symm G F, E.symm G (F.comp th), cv F G, a1, a2, b1, b2, a3, b3]
  ring

lemma T_HH {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) (μ : ProbabilityMeasure (Site → ℝ)) {L : ℕ} (hL : 0 < L) (φ : Site → ℝ) :
    T μ L (HH (WW hf) (WW hh)) φ = TA (Sig μ L) L f (fun x => (φ x + φ (flp x)) / √2) + TA (Sig μ L) L h (fun x => (φ x - φ (flp x)) / √2) := by
  rw [TA_TT hf, TA_TT hh]
  unfold T TT
  rw [← add_div]
  congr 1
  obtain ⟨R1, h1⟩ := test_box (WW hf)
  obtain ⟨R2, h2⟩ := test_box (WW hh)
  set R := max R1 R2
  have o1 := pt_out (F := WW hf) (R := R) (fun y hy i => (h1 y hy i).trans (by exact_mod_cast le_max_left _ _)) hL
  have o2 := pt_out (F := WW hh) (R := R) (fun y hy i => (h2 y hy i).trans (by exact_mod_cast le_max_right _ _)) hL
  have fo : ∀ x, x ∉ zb (R * L) → flp x ∉ zb (R * L) := fun x hx k => hx (by rw [← flp_flp x]; exact flp_zb k)
  change ∑' x : Site, HH (WW hf) (WW hh) (Flat.pt L x) * φ x = ∑' x : Site, WW hf (Flat.pt L x) * ((φ x + φ (flp x)) / √2) + ∑' x : Site, WW hh (Flat.pt L x) * ((φ x - φ (flp x)) / √2)
  rw [tsum_eq_sum (s := zb (R * L)) fun x hx => ?_, tsum_eq_sum (s := zb (R * L)) fun x hx => ?_, tsum_eq_sum (s := zb (R * L)) fun x hx => ?_]
  · have a : ∀ x, HH (WW hf) (WW hh) (Flat.pt L x) * φ x = 1 / √2 * ((WW hf (Flat.pt L x) + WW hh (Flat.pt L x)) * φ x) + 1 / √2 * ((WW hf (Flat.pt L (flp x)) - WW hh (Flat.pt L (flp x))) * φ (flp (flp x))) := fun x => by
      rw [HH_app, th_pt, flp_flp]; ring
    simp only [a, Finset.sum_add_distrib]
    rw [sum_flp (R * L) fun x => 1 / √2 * ((WW hf (Flat.pt L x) - WW hh (Flat.pt L x)) * φ (flp x)), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  · rw [o2 x hx, zero_mul]
  · rw [o1 x hx, zero_mul]
  · rw [HH_app, th_pt, o1 x hx, o2 x hx, o1 _ (fo x hx), o2 _ (fo x hx)]; ring

/-! ### The theorem -/

lemma density_union {E F : Set ℕ} (hE : DensityZero E) (hF : DensityZero F) : DensityZero (E ∪ F) := by
  have := hE.add hF
  rw [add_zero] at this
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) this
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  rw [Set.union_inter_distrib_right]
  exact_mod_cast Set.ncard_union_le _ _

/-- The covariances of the flat model converge. -/
def CovLim (ρ ρ' : Measure ℝ) : Prop := ∃ E : Set ℕ, DensityZero E ∧ ∀ J, Critical ρ J → ∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Nat.log 2 (L n) ∉ E) →
  ∀ f g : Test, Tendsto (fun n => cov (GJ ρ' J.toNNReal) (L n) f g) atTop (𝓝 (freeCov f g))

section main
variable {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : ∀ J x y, 0 ≤ J → HS x → HS y → K J (-2) x y = fl J.toNNReal x y)
include g g2 hK

/-- The bounds in finite volume, for one scale. -/
lemma between {J : ℝ} (hJ : AtMostCritical ρ J) {μ σ : ProbabilityMeasure (Site → ℝ)} (hμ : State ρ J μ) (hσ : AdsState ρ (K J (-2)) σ) {L : ℕ} (hL : 0 < L)
    {f h : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hh : Inside h) (f0 : ∀ y, 0 ≤ f y) (h0 : ∀ y, 0 ≤ h y) :
    cov (GJ ρ' J.toNNReal) L (WW hf) (WW hh) - cov (GJ ρ' J.toNNReal) L (WW hf) ((WW hh).comp th) ≤ ∫ φ, TA (Sig μ L) L f φ * TA (Sig μ L) L h φ ∂(σ : Measure (Site → ℝ)) ∧
    ∫ φ, TA (Sig μ L) L f φ * TA (Sig μ L) L h φ ∂(σ : Measure (Site → ℝ)) ≤ cov (GJ ρ' J.toNNReal) L (WW hf) (WW hh) := by
  classical
  have N := g.nice
  obtain ⟨M, hM⟩ := g.bdd J.toNNReal
  set S := GJ ρ' J.toNNReal with hS
  have lμ : IsLim N.law (fl J.toNNReal) (fun _ => True) μ := by
    obtain ⟨m, hm, st⟩ := hμ
    refine ⟨_, exh_cube hm, (lim_iff N g.same).2 fun F => ?_⟩
    simpa only [flat_K ρ hJ.1.le] using st F
  have lσ : IsLim N.law (K J (-2)) HS σ := by
    obtain ⟨m, hm, st⟩ := hσ
    exact ⟨_, exh_half hm, (lim_iff N g.same).2 st⟩
  -- the normalisation
  have nm : Sig μ L = sg S L := by
    have := flat_two2 N (g2.fin _) hM lμ (zb L) (fun _ => 1) fun _ => 1
    simp only [one_mul] at this
    rw [sg, hS, ← this]
    unfold Sig lin
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [one_mul, sq]; rfl
  have Sn : 0 ≤ Sig μ L := integral_nonneg fun _ => sq_nonneg _
  have w0 : ∀ {u : (Fin 4 → ℝ) → ℝ}, Inside u → (∀ y, 0 ≤ u y) → ∀ y, 0 ≤ ww u y := fun {u} hu u0 y => by
    by_cases k : u y = 0
    · simp [ww, k]
    · have : 0 < y 3 := hu.2.2 (subset_tsupport u k)
      unfold ww; have := u0 y; positivity
  obtain ⟨R1, h1⟩ := supp_cube (ww_supp hf)
  obtain ⟨R2, h2⟩ := supp_cube (ww_supp hh)
  set R := max R1 R2
  have h1' : ∀ y, ww f y ≠ 0 → ∀ i, |y i| ≤ R := fun y hy i => (h1 y hy i).trans (by exact_mod_cast le_max_left _ _)
  have h2' : ∀ y, ww h y ≠ 0 → ∀ i, |y i| ≤ R := fun y hy i => (h2 y hy i).trans (by exact_mod_cast le_max_right _ _)
  have o1 := pt_out (F := WW hf) h1' hL
  have o2 := pt_out (F := WW hh) h2' hL
  set V := zb (R * L) with hV
  set s : Finset Z4 := {x ∈ V | HS x} with hs
  have l1 := TT_lin h1' hL (ww_dom hf hL) (Sig μ L)
  have l2 := TT_lin h2' hL (ww_dom hh hL) (Sig μ L)
  have key := half_two2 N (g2.fin _) hM g2.refl (fun x y hx hy => hK J x y hJ.1.le hx hy) lσ (s := s) (fun x hx => (Finset.mem_filter.1 hx).2)
    (w := fun x => 1 / √(Sig μ L) * ww f fun i => x i / L) (v := fun x => 1 / √(Sig μ L) * ww h fun i => x i / L) (fun x => mul_nonneg (by positivity) (w0 hf f0 _)) fun x => mul_nonneg (by positivity) (w0 hh h0 _)
  rw [← l1, ← l2] at key
  simp only [TA_TT hf, TA_TT hh]
  -- the sums
  have sq : ∀ a b : ℝ, 1 / √(Sig μ L) * a * (1 / √(Sig μ L) * b) = a * b / sg S L := fun a b => by
    rw [← nm]
    have : 1 / √(Sig μ L) * a * (1 / √(Sig μ L) * b) = a * b / (√(Sig μ L) * √(Sig μ L)) := by ring
    rw [this, Real.mul_self_sqrt Sn]
  have sum : ∀ P : Z4 → Z4 → ℝ, ∑ x ∈ s, ∑ y ∈ s, 1 / √(Sig μ L) * ww f (fun i => x i / L) * (1 / √(Sig μ L) * ww h fun i => y i / L) * P x y = (∑ x ∈ V, ∑ y ∈ V, WW hf (Flat.pt L x) * WW hh (Flat.pt L y) * P x y) / sg S L := fun P => by
    rw [Finset.sum_div, hs, Finset.sum_filter_of_ne]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div, Finset.sum_filter_of_ne]
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [sq, div_mul_eq_mul_div]; rfl
      · intro y _ hy
        exact ww_dom hh hL y (right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul hy)))
    · intro x _ hx
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact ww_dom hf hL x (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))
  rw [sum fun x y => GJ ρ' J.toNNReal (x - y), sum fun x y => GJ ρ' J.toNNReal (x - flp y)] at key
  have c1 : cov S L (WW hf) (WW hh) = (∑ x ∈ V, ∑ y ∈ V, WW hf (Flat.pt L x) * WW hh (Flat.pt L y) * S (x - y)) / sg S L := cov_sum o1 o2
  have c2 : cov S L (WW hf) ((WW hh).comp th) = (∑ x ∈ V, ∑ y ∈ V, WW hf (Flat.pt L x) * WW hh (Flat.pt L y) * S (x - flp y)) / sg S L := by
    have ap : ∀ y, ((WW hh).comp th) (Flat.pt L y) = WW hh (Flat.pt L (flp y)) := fun y => by change WW hh (th (Flat.pt L y)) = _; rw [th_pt]
    rw [cov_sum (V := V) o1 fun x hx => by rw [ap]; exact o2 _ fun k => hx (by rw [← flp_flp x]; exact flp_zb k)]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sum_flp (R * L) fun y => WW hf (Flat.pt L x) * WW hh (Flat.pt L y) * S (x - flp y)]
    exact Finset.sum_congr rfl fun y _ => by rw [ap, flp_flp]
  rw [c1, c2]
  exact key

theorem conf_all (C : CritFree ρ) (D : CovLim ρ ρ') : AdsConf ρ K := by
  obtain ⟨ex, E1, d1, F⟩ := C
  obtain ⟨E2, d2, G⟩ := D
  refine ⟨ex, E1 ∪ E2, density_union d1 d2, fun J hJ L hL hE μ hμ => ⟨fun f hf => ?_, fun f h hf hh => ?_, fun σ hσ f h hf hh f0 h0 ε ε0 => ?_⟩⟩
  · have := F J hJ L hL (fun n k => hE n (Or.inl k)) μ hμ (WW hf)
    rw [(fc_image hf hf).2.1] at this
    refine this.congr fun n => ?_
    simp only [TA_TT hf]; rfl
  · have := F J hJ L hL (fun n k => hE n (Or.inl k)) μ hμ (HH (WW hf) (WW hh))
    rw [HH_cov hf hh, neg_add, add_div, Real.exp_add] at this
    refine (Tendsto.congr' ?_ this).trans (by push_cast; exact le_rfl)
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    simp only [T_HH hf hh (μ n) hn]
  · have a := G J hJ L hL (fun n k => hE n (Or.inr k)) (WW hf) (WW hh)
    have b := G J hJ L hL (fun n k => hE n (Or.inr k)) (WW hf) ((WW hh).comp th)
    obtain ⟨-, e1, e2, e3⟩ := fc_image hf hh
    have c := a.sub b
    rw [e1] at a
    rw [e1, e2, e3, show (covH green1 f h + covH green2 f h) / 2 - (covH green1 f h - covH green2 f h) / 2 = covH green2 f h by ring] at c
    filter_upwards [hL.eventually_gt_atTop 0, a.eventually_lt_const (show covH greenHalf f h < covH greenHalf f h + ε by linarith), c.eventually_const_lt (show covH green2 f h - ε < covH green2 f h by linarith)] with n hn h1 h2
    obtain ⟨k1, k2⟩ := between g g2 hK hJ.1 (hμ n) (hσ n) hn hf hh f0 h0
    exact ⟨h2.le.trans k1, k2.trans h1.le⟩

end main

/-! ### The two models -/

lemma flat_phiK (J : ℝ) (x y : Z4) (hJ : 0 ≤ J) (_ : HS x) (_ : HS y) : phiK J (-2) x y = fl J.toNNReal x y := by
  unfold phiK fl
  rw [Real.coe_toNNReal _ hJ]
  by_cases k : nbr x y
  · rw [ite_eq_left k, ite_eq_left ((nbr_iff x y).1 k)]
  · rw [ite_eq_right k, ite_eq_right fun h => k ((nbr_iff x y).2 h)]; simp

lemma flat_isingK (J : ℝ) (x y : Z4) (hJ : 0 ≤ J) (_ : HS x) (_ : HS y) : isingK J (-2) x y = fl J.toNNReal x y := by
  unfold isingK fl
  rw [Real.coe_toNNReal _ hJ]
  by_cases k : nbr x y
  · rw [ite_eq_left k, ite_eq_left ((nbr_iff x y).1 k)]; norm_num
  · rw [ite_eq_right k, ite_eq_right fun h => k ((nbr_iff x y).2 h)]

lemma cov_ising : CovLim isingSpin (Spin.ising 1) := by
  obtain ⟨E, thin, H⟩ := crit_free (Spin.ising_law 1) GS.lieb_ising fin_ising Flat.bdd_ising dcp_ising
  refine ⟨E, thin, fun J hJ L hL hE f h => ?_⟩
  obtain rfl := (crit_iff (Spin.ising_law 1) GS.lieb_ising fin_ising Flat.bdd_ising J).1 hJ
  rw [Real.toNNReal_coe, ← free_eq]
  exact H L hL hE f h

lemma cov_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : CovLim (phiSpin l b) (GS.nphi l (2 * b)) := by
  obtain ⟨E, thin, H⟩ := crit_free (GS.nphi_law hl) (GS.lieb_phi hl (2 * b)) (fin_phi hl _) (Flat.bdd_phi hl _) (dcp_phi hl _)
  refine ⟨E, thin, fun J hJ L hL hE f h => ?_⟩
  have g : ∀ J V F, gibbs (GS.nphi l (2 * b)) J V F = gibbs (phiSpin l b) J V F := gibbs_phi hl b
  have hJ' : Critical (GS.nphi l (2 * b)) J := by
    unfold Critical AtMostCritical Subcrit at hJ ⊢
    simpa only [g] using hJ
  obtain rfl := (crit_iff (GS.nphi_law hl) (GS.lieb_phi hl (2 * b)) (fin_phi hl _) (Flat.bdd_phi hl _) J).1 hJ'
  rw [Real.toNNReal_coe, ← free_eq]
  exact H L hL hE f h

/-- **Anti-de Sitter space at `M² = -2`, `φ⁴` spins.** -/
theorem conf_phi {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsConf (phiSpin l b) phiK := conf_all (good_phi hl b) (good2_phi hl b) flat_phiK (crit_free_phi hl b) (cov_phi hl b)

/-- **Anti-de Sitter space at `M² = -2`, `φ⁴` spins, with the mass in the couplings.** -/
theorem conf_phi_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : AdsConf (phiSpin l b) isingK := conf_all (good_phi hl b) (good2_phi hl b) flat_isingK (crit_free_phi hl b) (cov_phi hl b)

/-- **Anti-de Sitter space at `M² = -2`, Ising spins.** -/
theorem conf_ising : AdsConf isingSpin isingK := conf_all good_ising good2_ising flat_isingK crit_free_ising cov_ising

end FlatTriviality
