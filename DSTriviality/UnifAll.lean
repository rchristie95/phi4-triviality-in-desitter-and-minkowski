module

public import DSTriviality.UnifCrit
public import DSTriviality.UnifTa
public import DSTriviality.Weak

/-!
# The sphere for all critical `φ⁴` laws at once, from (R) alone

`bond_all`, `site_all`: let `a_n → 0`, let `l_n > 0` and `mu_n` be arbitrary, take the critical coupling of the law, and any offsets `t_n ≥ 0`.  If (R) holds with one `Σ`, then `W/S² → 0`.
`bond_unif`, `site_unif`: the same as a bound for all laws and all offsets with (R).
-/

@[expose] public section

open Finset MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current GS Phi4
open Spin (Law gInf gV Om Om_pos)

/-- Scaling to `λ = 1`. -/
lemma to_one {l : ℝ} (hl : 0 < l) (mu : ℝ) : (Jc (nphi l mu) : ℝ) = √l * Jc (N1 (mu / √l)) ∧
    ∀ (J : ℝ≥0) v, J * GJ (nphi l mu) J v = (J / (√l).toNNReal : ℝ≥0) * GJ (N1 (mu / √l)) (J / (√l).toNNReal) v := by
  have s0 : 0 < √l := Real.sqrt_pos.2 hl
  have c0 : 0 < √√l := Real.sqrt_pos.2 s0
  have c2 : √√l ^ 2 = √l := Real.sq_sqrt s0.le
  have c4 : √√l ^ 4 = l := by rw [show √√l ^ 4 = (√√l ^ 2) ^ 2 by ring, c2, Real.sq_sqrt hl.le]
  have e : nphi (√√l ^ 4 * 1) (√√l ^ 2 * (mu / √l)) = nphi l mu := by rw [c4, c2, mul_one, mul_div_cancel₀ _ s0.ne']
  have q : (((√l).toNNReal : ℝ≥0) : ℝ) = √l := Real.coe_toNNReal _ (Real.sqrt_nonneg l)
  constructor
  · have := Jc_dil one_pos c0 (mu / √l)
    rwa [e, c2] at this
  · intro J v
    have := SS_dil one_pos c0 (mu / √l) (J := J / (√l).toNNReal) (J' := J) (by push_cast; rw [c2, q]; field_simp) v
    rw [e, c2] at this
    unfold GJ
    rw [this, ENNReal.toReal_mul, ENNReal.toReal_ofReal s0.le]
    push_cast
    rw [q]; field_simp

/-- A bare coupling bounded below bounds the scaled mass. -/
lemma mass_sc {l κ₀ : ℝ} (hl : 0 < l) (k0 : 0 < κ₀) {mu : ℝ} (h : κ₀ ≤ l / (Jc (nphi l mu) : ℝ) ^ 2) : mu / √l ≤ 8 / √κ₀ := by
  have s0 : 0 < √l := Real.sqrt_pos.2 hl
  have k1 : 0 < √κ₀ := Real.sqrt_pos.2 k0
  have j0 : (0 : ℝ) < Jc (N1 (mu / √l)) := NNReal.coe_pos.2 (Jc0 _)
  refine (Jc_large one_pos _).trans ?_
  rw [(to_one hl mu).1, mul_pow, Real.sq_sqrt hl.le, ← div_div, div_self hl.ne', le_div_iff₀ (by positivity)] at h
  have : √κ₀ * Jc (N1 (mu / √l)) ≤ 1 := by
    refine (sq_le_one_iff₀ (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt k0.le]; exact h
  rw [le_div_iff₀ k1]
  linarith

lemma phG0_GJ (l mu : ℝ) (J : ℝ≥0) (v : Z4) : phG0 l mu J v = GJ (nphi l mu) J v := by unfold phG0 GJ; rw [phG_SS]

/-- **Two-point functions near criticality, for all `φ⁴` laws with bare coupling at least `κ₀`.** -/
theorem crit_near {κ₀ : ℝ} (k0 : 0 < κ₀) (v : Z4) {δ : ℝ} (δ0 : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ {l mu mu' : ℝ} {J : ℝ≥0}, 0 < l → κ₀ ≤ l / (Jc (nphi l mu) : ℝ) ^ 2 → mu' ≤ mu →
    Jc (nphi l mu) ≤ J → (J : ℝ) ≤ (1 + ε) * Jc (nphi l mu') → phG0 l mu' J v ≤ (1 + δ) * phG0 l mu (Jc (nphi l mu)) v := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, -, h2, -, -, F⟩ := facts_phi_unif
  -- a lower bound at the critical point
  obtain ⟨b, b0, hb⟩ : ∃ b : ℝ, 0 < b ∧ ∀ {l : ℝ}, 0 < l → ∀ mu, b ≤ Jc (nphi l mu) * phG0 l mu (Jc (nphi l mu)) v := by
    by_cases hv : v = 0
    · obtain ⟨w, hw⟩ := exists_ne (0 : Z4)
      have n0 : 0 < nrm w := nrm_pos hw
      refine ⟨c₂ / (nrm w : ℝ) ^ 3, by positivity, fun {l} hl mu => ((F hl mu).C2 w hw).trans (mul_le_mul_of_nonneg_left ((F hl mu).C3 v w ?_) (NNReal.coe_nonneg _))⟩
      subst hv
      have z : nrm (0 : Z4) = 0 := Nat.le_zero.1 (by simp [nrm])
      rw [z]; exact Nat.zero_le _
    · have n0 : 0 < nrm v := nrm_pos hv
      exact ⟨c₂ / (nrm v : ℝ) ^ 3, by positivity, fun {l} hl mu => (F hl mu).C2 v hv⟩
  obtain ⟨ε, ε0, H⟩ := crit_one (8 / √κ₀) v (δ := δ * b) (by positivity)
  refine ⟨ε, ε0, fun {l mu mu' J} hl hk hm h1 h3 => ?_⟩
  have s0 : 0 < √l := Real.sqrt_pos.2 hl
  have q : (((√l).toNNReal : ℝ≥0) : ℝ) = √l := Real.coe_toNNReal _ (Real.sqrt_nonneg l)
  have q0 : (√l).toNNReal ≠ 0 := fun h => by rw [h] at q; exact s0.ne q
  have J0 : (0 : ℝ) < Jc (nphi l mu) := NNReal.coe_pos.2 (Jc_pos (nphi_law hl) (lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu))
  have e : Jc (nphi l mu) / (√l).toNNReal = Jc (N1 (mu / √l)) := by
    refine NNReal.coe_injective ?_
    push_cast
    rw [q, (to_one hl mu).1]; field_simp
  have k := H (mu' / √l) (mu / √l) (J / (√l).toNNReal) (by gcongr) (mass_sc hl k0 hk) (by rw [← e]; gcongr) (by
    push_cast
    rw [q, div_le_iff₀ s0]
    rw [(to_one hl mu').1] at h3
    linarith)
  rw [← (to_one hl mu').2, ← e, ← (to_one hl mu).2, ← phG0_GJ, ← phG0_GJ] at k
  have g : 0 ≤ phG0 l mu' J v := ENNReal.toReal_nonneg
  have w := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h1) g
  have := hb hl mu
  refine le_of_mul_le_mul_left ?_ J0
  nlinarith [mul_le_mul_of_nonneg_left this δ0.le]

/-- The same for all `v` in a box. -/
theorem crit_near_box {κ₀ : ℝ} (k0 : 0 < κ₀) (ℓ : ℕ) {δ : ℝ} (δ0 : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ {l mu mu' : ℝ} {J : ℝ≥0}, 0 < l → κ₀ ≤ l / (Jc (nphi l mu) : ℝ) ^ 2 → mu' ≤ mu →
    Jc (nphi l mu) ≤ J → (J : ℝ) ≤ (1 + ε) * Jc (nphi l mu') → ∀ v ∈ zb ℓ, phG0 l mu' J v ≤ (1 + δ) * phG0 l mu (Jc (nphi l mu)) v := by
  choose ε ε0 H using fun v => crit_near k0 v δ0
  have ne : (zb ℓ).Nonempty := ⟨0, mem_zb.2 (by simp [nrm])⟩
  refine ⟨(zb ℓ).inf' ne ε, (Finset.lt_inf'_iff ne).2 fun v _ => ε0 v, fun {l mu mu' J} hl hk hm h1 h2 v hv => H v hl hk hm h1 (h2.trans ?_)⟩
  have := Finset.inf'_le ε hv
  gcongr

/-- From an upper bound to the ratio. -/
lemma ratio {l mu a δ : ℝ} {J : ℝ≥0} {t : ℝ × ℝ} (hl : 0 < l) (ht : 0 ≤ t) {x y : Z4} (g : 0 < phG0 l mu J (x - y)) (h : (phG l mu J t a x y).toReal ≤ (1 + δ) * phG0 l mu J (x - y)) :
    |(phG l mu J t a x y).toReal / phG0 l mu J (x - y) - 1| ≤ δ := by
  have lo : phG0 l mu J (x - y) ≤ (phG l mu J t a x y).toReal := by
    have k := ENNReal.toReal_mono (phG_top hl ht _ _) (bond_griff (mu := mu) (J := J) (a := a) hl ht x y)
    unfold flat at k
    rwa [ENNReal.toReal_ofReal g.le] at k
  have h1 := (one_le_div g).2 lo
  have h2 := (div_le_iff₀ g).2 h
  rw [abs_of_nonneg (by linarith)]; linarith

/-- **The couplings are locally those of the critical flat model**, bond model. -/
theorem flt_bond {κ₀ : ℝ} (k0 : 0 < κ₀) (Sig : ℝ≥0) (ℓ : ℕ) {δ : ℝ} (δ0 : 0 < δ) : ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ {l mu a t : ℝ}, 0 < l → κ₀ ≤ l / (Jc (nphi l mu) : ℝ) ^ 2 → a ≤ a₁ → PhiR Sig l mu a (t, 0) →
    ∀ x y, nrm (x - y) ≤ ℓ → |(phG l mu (Jc (nphi l mu)) (t, 0) a x y).toReal / phG0 l mu (Jc (nphi l mu)) (x - y) - 1| ≤ δ := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, -, h2, -, -, F⟩ := facts_phi_unif
  obtain ⟨ε, ε0, H⟩ := crit_near_box k0 ℓ δ0
  obtain ⟨a₁, a0, -, T⟩ := ta_bond Sig (ε := 2 * ε) (by positivity)
  refine ⟨a₁, a0, fun {l mu a t} hl hk ha h x y hxy => ratio hl h.2.1 (phG0_pos h2 (F hl mu).C2 (F hl mu).crit _) ?_⟩
  set J := Jc (nphi l mu) with hJ
  have ta : t * a ^ 2 ≤ 2 * ε := T hl ha h
  have t0 : 0 ≤ t := h.2.1.1
  have s0 : 0 ≤ t * a ^ 2 / 2 := by positivity
  set J' : ℝ≥0 := J * (1 + (t * a ^ 2 / 2).toNNReal) with hJ'
  have e : (J' : ℝ) = J * (1 + t * a ^ 2 / 2) := by rw [hJ']; push_cast; rw [Real.coe_toNNReal _ s0]
  have b := ENNReal.toReal_mono (phG_top hl le_rfl _ _) (bond_upper (mu := mu) (J := J) (J' := J') (a := a) hl t0 e.symm.le x y)
  rw [← phG_shift hl] at b
  refine b.trans (H hl hk le_rfl ?_ ?_ _ (mem_zb.2 hxy))
  · exact le_mul_of_one_le_right zero_le (le_add_of_nonneg_right zero_le)
  · rw [e, mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) J.2

/-- **The couplings are locally those of the critical flat model**, site model. -/
theorem flt_site {κ₀ : ℝ} (k0 : 0 < κ₀) (Sig : ℝ≥0) (ℓ : ℕ) {δ : ℝ} (δ0 : 0 < δ) : ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ {l mu a t : ℝ}, 0 < l → κ₀ ≤ l / (Jc (nphi l mu) : ℝ) ^ 2 → a ≤ a₁ → PhiR Sig l mu a (0, t) →
    ∀ x y, nrm (x - y) ≤ ℓ → |(phG l mu (Jc (nphi l mu)) (0, t) a x y).toReal / phG0 l mu (Jc (nphi l mu)) (x - y) - 1| ≤ δ := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, -, h2, -, -, F⟩ := facts_phi_unif
  obtain ⟨ε, ε0, H⟩ := crit_near_box k0 ℓ δ0
  obtain ⟨ε', ε0', E⟩ := four_one (8 / √κ₀) ε0
  obtain ⟨a₁, a0, -, T⟩ := ta_site Sig (ε := ε'.toNNReal) (Real.toNNReal_pos.2 ε0')
  refine ⟨a₁, a0, fun {l mu a t} hl hk ha h x y hxy => ratio hl h.2.1 (phG0_pos h2 (F hl mu).C2 (F hl mu).crit _) ?_⟩
  have T := T hl ha h
  set J := Jc (nphi l mu) with hJ
  have t0 : 0 ≤ t := h.2.1.2
  have s0 : 0 < √l := Real.sqrt_pos.2 hl
  set c := t * J * a ^ 2 with hc
  have c0 : 0 ≤ c := by positivity
  have b := ENNReal.toReal_mono (phG_top hl le_rfl _ _) (site_upper (mu := mu) (J := J) (a := a) hl t0 x y)
  rw [← phG_shift hl] at b
  refine b.trans (H hl hk (by linarith) le_rfl ?_ _ (mem_zb.2 hxy))
  have T' : (J : ℝ) ≤ (1 + ε') * Jc (nphi l (mu - c)) := by
    have := NNReal.coe_le_coe.2 T
    push_cast at this
    rwa [Real.coe_toNNReal _ ε0'.le] at this
  rw [hJ, (to_one hl mu).1, (to_one hl (mu - c)).1, sub_div] at T'
  have := E (mu / √l) (c / √l) (by positivity) (mass_sc hl k0 hk) (le_of_mul_le_mul_left (by linarith) s0)
  rw [← hJ, ← hc, hJ, (to_one hl mu).1, (to_one hl (mu - 4 * c)).1, sub_div, mul_div_assoc]
  calc _ ≤ √l * ((1 + ε) * (Jc (N1 (mu / √l - 4 * (c / √l))) : ℝ)) := mul_le_mul_of_nonneg_left this s0.le
    _ = _ := by ring

/-! ### The theorems for all laws -/

open Classical in
/-- The critical mass. -/
noncomputable def mc (l : ℝ) (J : ℝ≥0) : ℝ := if h : 0 < l ∧ 0 < J then (mass_ex h.1 (NNReal.coe_pos.2 h.2)).choose else 0

lemma mc_crit {l : ℝ} {J : ℝ≥0} (hl : 0 < l) (hJ : 0 < J) : Jc (nphi l (mc l J)) = J := by
  unfold mc
  rw [dite_eq_left ⟨hl, hJ⟩]
  exact NNReal.coe_injective (mass_ex hl (NNReal.coe_pos.2 hJ)).choose_spec.1

lemma mc_eq {l : ℝ} (hl : 0 < l) (mu : ℝ) : mc l (Jc (nphi l mu)) = mu :=
  (Jc_strict hl).injective (mc_crit hl (Jc_pos (nphi_law hl) (lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)))

variable {Sig : ℝ≥0}

lemma adm_R {l mu a : ℝ} {t : ℝ × ℝ} : PhiR Sig l mu a t ↔ 0 < a ∧ 0 ≤ t ∧ Resp Sig l mu (Jc (nphi l mu)) t a := Iff.rfl

/-- What the theorems of `Weak.lean` need. -/
lemma all_inp : ∃ C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ 0 < c₄ ∧ 0 ≤ c₆ ∧ ∀ l (J : ℝ≥0), 0 < l → 0 < J → Facts C₁ c₂ c₄ P c₀ c₅ c₆ J (phG0 l (mc l J) J) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi_unif
  refine ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, fun l J hl hJ => ?_⟩
  have := F hl (mc l J)
  rwa [mc_crit hl hJ] at this

lemma flt_site' {κ₀ : ℝ} (k0 : 0 < κ₀) (ℓ : ℕ) (δ : ℝ) (δ0 : 0 < δ) : ∃ a₁ > 0, ∀ l J t a, SiteAdm κ₀ Sig mc l J t a → a ≤ a₁ → ∀ x y, nrm (x - y) ≤ ℓ →
    |(phG l (mc l J) J (0, t) a x y).toReal / phG0 l (mc l J) J (x - y) - 1| ≤ δ := by
  obtain ⟨a₁, a0, H⟩ := flt_site k0 Sig ℓ δ0
  refine ⟨a₁, a0, fun l J t a ⟨p, hl, hJ, hk, ht, hR⟩ ha => ?_⟩
  have := H (l := l) (mu := mc l J) (a := a) (t := t) hl
  rw [adm_R, mc_crit hl hJ] at this
  exact this hk ha ⟨p, ⟨le_rfl, ht⟩, hR⟩

lemma flt_bond' {κ₀ : ℝ} (k0 : 0 < κ₀) (ℓ : ℕ) (δ : ℝ) (δ0 : 0 < δ) : ∃ a₁ > 0, ∀ l J t a, BondAdm κ₀ Sig mc l J t a → a ≤ a₁ → ∀ x y, nrm (x - y) ≤ ℓ →
    |(phG l (mc l J) J (t, 0) a x y).toReal / phG0 l (mc l J) J (x - y) - 1| ≤ δ := by
  obtain ⟨a₁, a0, H⟩ := flt_bond k0 Sig ℓ δ0
  refine ⟨a₁, a0, fun l J t a ⟨p, hl, hJ, hk, ht, hR⟩ ha => ?_⟩
  have := H (l := l) (mu := mc l J) (a := a) (t := t) hl
  rw [adm_R, mc_crit hl hJ] at this
  exact this hk ha ⟨p, ⟨ht, le_rfl⟩, hR⟩

lemma t2_bond (κ₀ : ℝ) : ∃ a₁ > 0, ∀ l J t a, BondAdm κ₀ Sig mc l J t a → a ≤ a₁ → t * a ^ 2 ≤ 2 := by
  obtain ⟨a₁, a0, -, H⟩ := ta_bond Sig (ε := 2) two_pos
  refine ⟨a₁, a0, fun l J t a ⟨p, hl, hJ, hk, ht, hR⟩ ha => ?_⟩
  have := H (l := l) (mu := mc l J) (a := a) (t := (t, 0)) hl ha
  rw [adm_R, mc_crit hl hJ] at this
  exact this ⟨p, ⟨ht, le_rfl⟩, hR⟩

/-- **The supremum over all critical `φ⁴` laws and all offsets with (R)**, both models. -/
theorem all_unif (Sig : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {l mu a t : ℝ}, 0 < l → a ≤ a₀ → ∀ s ∈ ({(t, 0), (0, t)} : Set (ℝ × ℝ)), PhiR Sig l mu a s →
    WP (Jc (nphi l mu)) (phU l mu (Jc (nphi l mu)) s a) a / SP (Jc (nphi l mu)) (phG l mu (Jc (nphi l mu)) s a) a ^ 2 ≤ ε := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := all_inp
  obtain ⟨a₁, p1, A⟩ := site_sup_all (Sig := Sig) h1 h2 h4 h6 (fun l J hl hJ => (F l J hl hJ).C1) (fun l J hl hJ => (F l J hl hJ).C1') (fun l J hl hJ => (F l J hl hJ).C2) (fun l J hl hJ => (F l J hl hJ).C3)
    (fun l J hl hJ => (F l J hl hJ).C4) (fun l J hl hJ => (F l J hl hJ).crit) (fun κ₀ k0 => flt_site' k0) hε
  obtain ⟨a₂, p2, B⟩ := bond_sup_all (Sig := Sig) h1 h2 h4 h6 (fun l J hl hJ => (F l J hl hJ).C1) (fun l J hl hJ => (F l J hl hJ).C1') (fun l J hl hJ => (F l J hl hJ).C2) (fun l J hl hJ => (F l J hl hJ).C3)
    (fun l J hl hJ => (F l J hl hJ).C4) (fun l J hl hJ => (F l J hl hJ).crit) (fun κ₀ _ => t2_bond κ₀) (fun κ₀ k0 => flt_bond' k0) hε
  refine ⟨min a₁ a₂, lt_min p1 p2, fun {l mu a t} hl ha s hs h => ?_⟩
  have J0 : 0 < Jc (nphi l mu) := Jc_pos (nphi_law hl) (lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have k : (0 : ℝ) ≤ l / (Jc (nphi l mu) : ℝ) ^ 2 := by positivity
  rcases hs with rfl | rfl
  · have := B l (Jc (nphi l mu)) t a
    unfold BondAdm at this
    rw [mc_eq hl] at this
    exact this ⟨h.1, hl, J0, k, h.2.1.1, h.2.2⟩ (ha.trans (min_le_right _ _))
  · have := A l (Jc (nphi l mu)) t a
    unfold SiteAdm at this
    rw [mc_eq hl] at this
    exact this ⟨h.1, hl, J0, k, h.2.1.2, h.2.2⟩ (ha.trans (min_le_left _ _))

section seq
variable {l mu a t : ℕ → ℝ} (hl : ∀ n, 0 < l n) (ha : Tendsto a atTop (𝓝 0))
include hl ha

/-- `W/S² → 0` along any sequence of critical laws, for both models. -/
theorem all_triv (b : Bool) (hR : ∀ᶠ n in atTop, PhiR Sig (l n) (mu n) (a n) (if b then (t n, 0) else (0, t n))) :
    Triv l mu a (fun n => if b then (t n, 0) else (0, t n)) fun n => Jc (nphi (l n) (mu n)) := by
  refine triv_of ha (hR.mono fun n h => ⟨hl n, h.1, h.2.1, Jc_pos (nphi_law (hl n)) (lieb_phi (hl n) _) (fin_phi (hl n) _) (bdd_phi (hl n) _)⟩) (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨a₀, h0, H⟩ := all_unif Sig hε
  filter_upwards [hR, ha.eventually (ge_mem_nhds h0)] with n h k
  exact H (t := t n) (hl n) k _ (by cases b <;> simp) h

theorem bond_all (hR : ∀ᶠ n in atTop, PhiR Sig (l n) (mu n) (a n) (t n, 0)) : Triv l mu a (fun n => (t n, 0)) fun n => Jc (nphi (l n) (mu n)) := all_triv hl ha true hR
theorem site_all (hR : ∀ᶠ n in atTop, PhiR Sig (l n) (mu n) (a n) (0, t n)) : Triv l mu a (fun n => (0, t n)) fun n => Jc (nphi (l n) (mu n)) := all_triv hl ha false hR

end seq

end DSTriviality.Flat
