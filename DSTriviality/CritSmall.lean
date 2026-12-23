module

public import DSTriviality.CritSphere
public import DSTriviality.SmallShift

/-!
# The sphere at the critical coupling: small offsets, and no continuity assumption

`J = J_c` and the parameters `l`, `μ` are fixed; (C1) to (C6) are proved (`facts_ising`, `facts_phi`).

* `ising_small`, `phi_small`: there is `t₀ > 0` such that for `0 ≤ t ≤ t₀` the condition (R) holds and `W/S² → 0`.  *Nothing* is assumed about the models.
  `ising_small_b`, `phi_small_b`: the field against a test function, divided by its standard deviation, converges in law to a standard Gaussian.
* `ising_small'`, `phi_small'`: the same for `t S₀ ≤ τ`.
* `ising_loc_triv`, `phi_loc_triv`: for larger `t`, `W/S² → 0` from (R) and `t a → 0`.  No continuity of the flat model in its parameters is assumed.

The offset `t` is a bare parameter, `t₀` is small and is not computed.  Classically `M² = 2 - t` in units of the radius, so this covers the conformally coupled field `M² = 2`
and at most a small, unspecified range of masses just below it.  It says nothing about light fields or the broken phase.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (ising ising_law Om Om_pos gInf cpl)
open GS (nphi nphi_law cp MB)

/-! ### The added couplings -/

lemma nn_near {u w : Z4} (h : Spin.nn u w) : nrm (u - w) ≤ 1 := by
  obtain ⟨j, h, k⟩ := h
  refine nrm_le.2 fun l => ?_
  rw [Pi.sub_apply]
  by_cases e : l = j
  · subst e; omega
  · rw [k l e]; simp

open Classical in
lemma cp_sub {J : ℝ≥0} {t : ℝ × ℝ} {a : ℝ} (ht : 0 ≤ t) (u w : Z4) :
    0 ≤ cp J t a u w - cp J 0 a u w ∧ ENNReal.ofReal (cp J t a u w - cp J 0 a u w) ≤ vv J (t.1 + t.2) a u w := by
  have h1 : 0 ≤ t.1 := ht.1
  have h2 : 0 ≤ t.2 := ht.2
  have J0 : (0 : ℝ) ≤ J := J.2
  have pu := Om_pos a u
  have pw := Om_pos a w
  have e : cp J t a u w - cp J 0 a u w = (if Spin.nn u w then t.1 / 8 * (a ^ 2 * J) * (Om a u * Om a w) else 0) + if u = w then t.2 * (a ^ 2 * J) * (Om a u * Om a u) else 0 := by
    simp only [cp, cpl, Prod.fst_zero, Prod.snd_zero]
    split_ifs <;> ring
  rw [e]
  refine ⟨by split_ifs <;> positivity, ?_⟩
  unfold vv
  by_cases n : Spin.nn u w
  · have ne : u ≠ w := fun h => Spin.nn_ne (h ▸ n)
    rw [ite_eq_left n, ite_eq_right ne, ite_eq_left (nn_near n), add_zero]
    exact ENNReal.ofReal_le_ofReal (by gcongr; linarith)
  · by_cases k : u = w
    · subst k
      rw [ite_eq_right n, ite_eq_left rfl, ite_eq_left (by rw [sub_self, nrm_zero]; omega), zero_add]
      exact ENNReal.ofReal_le_ofReal (by gcongr; linarith)
    · rw [ite_eq_right n, ite_eq_right k]; simp

/-- `G ≤ G₀ + G₀ v G` for the `φ⁴` models. -/
lemma phG_added {l : ℝ} (hl : 0 < l) (mu : ℝ) (J : ℝ≥0) {t : ℝ × ℝ} (ht : 0 ≤ t) (a : ℝ) : Added (Phi4.phG0 l mu J) J (t.1 + t.2) a (Phi4.phG l mu J t a) := fun x y => by
  have c0 := fun x y => GS.cp_nonneg (J := J) (a := a) (le_refl (0 : ℝ × ℝ)) x y
  obtain ⟨A, hA⟩ : ∃ A : Z4 → Z4 → ℝ≥0, ∀ u w, (A u w : ℝ) = cp J 0 a u w := ⟨fun u w => ⟨_, c0 u w⟩, fun u w => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Z4 → Z4 → ℝ≥0, ∀ u w, (D u w : ℝ) = cp J t a u w - cp J 0 a u w := ⟨fun u w => ⟨_, (cp_sub ht u w).1⟩, fun u w => rfl⟩
  have sA : ∀ u w, A u w = A w u := fun u w => NNReal.eq (by rw [hA, hA, GS.cp_symm])
  have sD : ∀ u w, D u w = D w u := fun u w => NNReal.eq (by rw [hD, hD, GS.cp_symm, GS.cp_symm (t := 0)])
  have h := GS.add_inf (K₀ := cp J 0 a) (K := cp J t a) (nphi_law (mu := mu) hl) c0 (fun u w => sub_nonneg.1 (cp_sub ht u w).1) (fun V x y => by
    have k := GS.add_phi hl mu (fun u v : V => A u v) (fun u v : V => D u v) (fun u v => sA _ _) (fun u v => sD _ _) x y
    simpa only [NNReal.coe_add, hA, hD, add_sub_cancel] using k) x y
  have e : ∀ x y, gInf (nphi l mu) (cp J 0 a) x y = flat (Phi4.phG0 l mu J) x y := fun x y => by
    rw [Phi4.flat_is hl]; exact congrFun (congrFun (Phi4.phG_zero (l := l) (mu := mu) (J := J) a) x) y
  simp only [e] at h
  exact h.trans (add_le_add le_rfl (_root_.tsum_le_tsum fun u => _root_.tsum_le_tsum fun w => mul_le_mul_left (mul_le_mul_right (cp_sub ht u w).2 _) _))

lemma isG_added (J : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) : Added (isG0 J) J t a (isG J t a) := fun x y => by
  have ht' : (0 : ℝ × ℝ) ≤ (t, 0) := ⟨ht, le_rfl⟩
  have b0 : bond J 0 a = cp J 0 a := (GS.cp_bond 0).symm
  have bt : bond J t a = cp J (t, 0) a := (GS.cp_bond t).symm
  have c0 := fun x y => bond_nonneg (J := J) (a := a) (le_refl (0 : ℝ)) x y
  have sb : ∀ u w, 0 ≤ bond J t a u w - bond J 0 a u w ∧ ENNReal.ofReal (bond J t a u w - bond J 0 a u w) ≤ vv J t a u w := fun u w => by
    have := cp_sub (J := J) (a := a) ht' u w
    rw [b0, bt]; simpa only [add_zero] using this
  obtain ⟨A, hA⟩ : ∃ A : Z4 → Z4 → ℝ≥0, ∀ u w, (A u w : ℝ) = bond J 0 a u w := ⟨fun u w => ⟨_, c0 u w⟩, fun u w => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Z4 → Z4 → ℝ≥0, ∀ u w, (D u w : ℝ) = bond J t a u w - bond J 0 a u w := ⟨fun u w => ⟨_, (sb u w).1⟩, fun u w => rfl⟩
  have sA : ∀ u w, A u w = A w u := fun u w => NNReal.eq (by rw [hA, hA, bond_symm])
  have sD : ∀ u w, D u w = D w u := fun u w => NNReal.eq (by rw [hD, hD, bond_symm, bond_symm (t := 0)])
  have h := GS.add_inf (K₀ := bond J 0 a) (K := bond J t a) (ising_law 1) c0 (fun u w => sub_nonneg.1 (sb u w).1) (fun V x y => by
    have k := GS.add_ising (Sym2.lift ⟨fun u v : V => A u v, fun u v => sA _ _⟩) (Sym2.lift ⟨fun u v : V => D u v, fun u v => sD _ _⟩)
      (fun p => NNReal.eq (by rw [Sym2.lift_mk, hA, bond_diag]; rfl)) (fun p => NNReal.eq (by rw [Sym2.lift_mk, hD, bond_diag, bond_diag, sub_zero]; rfl)) x y
    simpa only [Sym2.lift_mk, hA, hD, add_sub_cancel] using k) x y
  have e : ∀ x y, gInf (ising 1) (bond J 0 a) x y = flat (isG0 J) x y := fun x y => by
    rw [flat_is]; exact congrFun (congrFun (isG_zero (J := J) a) x) y
  simp only [e] at h
  exact h.trans (add_le_add le_rfl (_root_.tsum_le_tsum fun u => _root_.tsum_le_tsum fun w => mul_le_mul_left (mul_le_mul_right (sb u w).2 _) _))

/-! ### Symmetry -/

lemma gInf_symm' (ρ : Measure ℝ) (K : Z4 → Z4 → ℝ) (x y : Z4) : gInf ρ K x y = gInf ρ K y x :=
  iSup_congr fun V => by rw [gV_symm]

lemma isG0_even (J : ℝ≥0) (v : Z4) : isG0 J (-v) = isG0 J v := by
  unfold isG0
  rw [← zero_sub, isG_shift]
  exact congrArg _ (gInf_symm' _ _ _ _)

lemma phG0_even {l : ℝ} (hl : 0 < l) (mu : ℝ) (J : ℝ≥0) (v : Z4) : Phi4.phG0 l mu J (-v) = Phi4.phG0 l mu J v := by
  unfold Phi4.phG0
  rw [← zero_sub, Phi4.phG_shift hl]
  exact congrArg _ (gInf_symm' _ _ _ _)

/-- A bound for the two-point function that does not depend on the spacing. -/
lemma phG_unif {l : ℝ} (hl : 0 < l) (mu : ℝ) (J : ℝ≥0) {t : ℝ × ℝ} {a : ℝ} (ht : 0 ≤ t) (h : (t.1 + t.2) * a ^ 2 ≤ 2) (x y : Z4) :
    Phi4.phG l mu J t a x y ≤ ENNReal.ofReal (MB l mu J (2, 2) 1) := by
  have h1 : 0 ≤ t.1 := ht.1
  have h2 : 0 ≤ t.2 := ht.2
  have J0 : (0 : ℝ) ≤ J := J.2
  refine (Phi4.phG_le hl ht x y).trans (ENNReal.ofReal_le_ofReal ?_)
  have k1 : t.1 * a ^ 2 ≤ 2 := le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a)) h
  have k2 : t.2 * a ^ 2 ≤ 2 := le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a)) h
  have b : GS.BB J t a ≤ GS.BB J (2, 2) 1 := by
    unfold GS.BB
    have := mul_le_mul_of_nonneg_left k1 J0
    have := mul_le_mul_of_nonneg_left k2 J0
    nlinarith
  unfold MB
  gcongr

variable {a : ℕ → ℝ}

/-! ### Ising spins -/

lemma ising_pos_Jc {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ} {J : ℝ≥0} {G₀ : Z4 → ℝ} (F : Facts C₁ c₂ c₄ P c₀ c₅ c₆ J G₀) : 0 < J :=
  pos_iff_ne_zero.2 fun e => by have := F.crit.C10; rw [e] at this; norm_num at this

/-- **`W/S² → 0` for the critical Ising bond model from (R) and `t a → 0`**, without a continuity assumption. -/
theorem ising_loc_triv {Sig : ℝ≥0} {t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hR : ∀ᶠ n in atTop, IsingR Sig (a n) (t n))
    (ta : Tendsto (fun n => t n * a n) atTop (𝓝 0)) : Triv a t fun _ => Jc (ising 1) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_ising
  obtain ⟨L1, L2⟩ := cond_lim (J := Jc (ising 1)) ha (F.pos h2) h1.le F.C1 F.C1' (hR.mono fun n h => h.1) ta
  refine ising_triv h1 h2 h4 h6 ha ((hR.and (small_t L1)).mono fun n h => ⟨h.1.1, h.1.2.1, h.2, F.C1, F.C1', F.C2, F.C3, F.C4, F.crit, h.1.2.2⟩) fun ℓ δ hδ => ?_
  exact loc_lim (B := 1) ha (ising_pos_Jc F) (F.pos h2) zero_le_one h1.le F.C1 F.C1' (hR.mono fun n h => ⟨h.1, h.2.1, gInf_symm' _ _, fun x y => by
    rw [ENNReal.ofReal_one]; exact isG_le_one h.2.1 x y, isG_added _ h.2.1 _, bond_griff h.2.1, by rw [flat_fun]; exact h.2.2⟩) L1 L2 ℓ hδ

/-- **Small offsets**: (R) holds and `W/S² → 0` if `t S₀ ≤ τ`. -/
theorem ising_small' : ∃ τ : ℝ, 0 < τ ∧ ∃ Sig : ℝ≥0, ∀ {a t : ℕ → ℝ}, Tendsto a atTop (𝓝 0) →
    (∀ᶠ n in atTop, 0 < a n ∧ 0 ≤ t n ∧ ENNReal.ofReal (t n) * SP (Jc (ising 1)) (isG (Jc (ising 1)) 0 1) (a n) ≤ ENNReal.ofReal τ) →
    (∀ᶠ n in atTop, IsingR Sig (a n) (t n)) ∧ Triv a t fun _ => Jc (ising 1) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_ising
  set M := cR c₄ with hM
  set τ : ℝ := 1 / (41472 * M + 1) with hτ
  have M0 : (0 : ℝ) ≤ M := M.2
  have τ0 : 0 < τ := by positivity
  have τ1 : τ ≤ 1 := by rw [hτ, div_le_one (by positivity)]; linarith
  have τM : 41472 * (M * τ) ≤ 1 := by rw [hτ, ← mul_assoc, mul_one_div, div_le_one (by positivity)]; linarith
  refine ⟨τ, τ0, 2 * M, fun {a t} ha h => ?_⟩
  have R : ∀ᶠ n in atTop, IsingR (2 * M) (a n) (t n) := by
    filter_upwards [h, ha.eventually_le_const zero_lt_one] with n hn a1
    obtain ⟨an, tn, hs⟩ := hn
    refine ⟨an, tn, fun x => ?_⟩
    rw [← flat_fun] at hs ⊢
    refine resp_small (M := M) (B := 1) an a1 tn (isG0_even _) (gInf_symm' _ _) (fun x y => by rw [ENNReal.ofReal_one]; exact isG_le_one tn x y) (isG_added _ tn _)
      (fun x => resp_flat an a1 (F.pos h2) h4.le F.C3 F.C4 x) ?_ x
    calc _ ≤ 41472 * ((M : ℝ≥0∞) * ENNReal.ofReal τ) := by gcongr
      _ = ENNReal.ofReal (41472 * (M * τ)) := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul M0, ENNReal.ofReal_coe_nnreal]; simp
      _ ≤ 1 := ENNReal.ofReal_le_one.2 τM
  refine ⟨R, ?_⟩
  obtain ⟨L1, L2⟩ := cond_small (J := Jc (ising 1)) (s := t) ha (F.pos h2) h2 F.C2 (h.mono fun n hn => ⟨hn.1, hn.2.1, by
    rw [flat_fun]; exact hn.2.2.trans (ENNReal.ofReal_le_one.2 τ1)⟩)
  refine ising_triv h1 h2 h4 h6 ha ((R.and (small_t L1)).mono fun n h => ⟨h.1.1, h.1.2.1, h.2, F.C1, F.C1', F.C2, F.C3, F.C4, F.crit, h.1.2.2⟩) fun ℓ δ hδ => ?_
  exact loc_lim (B := 1) ha (ising_pos_Jc F) (F.pos h2) zero_le_one h1.le F.C1 F.C1' (R.mono fun n h => ⟨h.1, h.2.1, gInf_symm' _ _, fun x y => by
    rw [ENNReal.ofReal_one]; exact isG_le_one h.2.1 x y, isG_added _ h.2.1 _, bond_griff h.2.1, by rw [flat_fun]; exact h.2.2⟩) L1 L2 ℓ hδ

/-- **The critical Ising bond model on the sphere with a small offset**: (R) holds and `W/S² → 0`, with nothing assumed about the model. -/
theorem ising_small : ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ Sig : ℝ≥0, ∀ {a t : ℕ → ℝ}, Tendsto a atTop (𝓝 0) → (∀ᶠ n in atTop, 0 < a n ∧ 0 ≤ t n ∧ t n ≤ t₀) →
    (∀ᶠ n in atTop, IsingR Sig (a n) (t n)) ∧ Triv a t fun _ => Jc (ising 1) := by
  obtain ⟨τ, τ0, Sig, T⟩ := ising_small'
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_ising
  refine ⟨τ / (2400000000 * C₁), by positivity, Sig, fun {a t} ha h => T ha ?_⟩
  filter_upwards [h, ha.eventually_le_const zero_lt_one] with n hn a1
  refine ⟨hn.1, hn.2.1, ?_⟩
  rw [← flat_fun]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hn.2.2) (S0_le (J := Jc (ising 1)) hn.1 a1 (F.pos h2) h1.le F.C1 F.C1')).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]

/-- **Its fields are Gaussian in the limit** (consequence (b)), with nothing assumed about the model. -/
theorem ising_small_b : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ {a t : ℕ → ℝ}, Tendsto a atTop (𝓝 0) → (∀ᶠ n in atTop, 0 < a n ∧ 0 ≤ t n ∧ t n ≤ t₀) →
    ∀ {μ : ℕ → ProbabilityMeasure Conf}, (∀ᶠ n in atTop, IsState (Jc (ising 1)) (t n) (a n) (μ n)) →
    ∀ {h : ℕ → Z4 → ℝ} {H δ ρ : ℝ} {z : Fin 4 → ℝ}, (∀ n x, 0 ≤ h n x) → (∀ n x, h n x ≤ H) → 0 < δ → 0 < ρ →
    (∀ n (x : Z4), (∀ i, |a n * x i - z i| ≤ ρ) → δ ≤ h n x) → ∀ F : BoundedContinuousFunction ℝ ℝ,
    Tendsto (fun n => ∫ σ, F (Current.Phi (Jc (ising 1)) (a n) (h n) σ / √(∫ τ, Current.Phi (Jc (ising 1)) (a n) (h n) τ ^ 2 ∂(μ n : Measure Conf))) ∂(μ n : Measure Conf)) atTop
      (𝓝 (∫ x, F x ∂gaussianReal 0 1)) := by
  obtain ⟨t₀, p, Sig, T⟩ := ising_small
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, G⟩ := ising_inp
  refine ⟨t₀, p, fun {a t} ha hh μ hμ h H δ ρ z k0 k1 k2 k3 low F => ?_⟩
  obtain ⟨R, W⟩ := T ha hh
  have L1 : Tendsto (fun n => t n * a n ^ 2) atTop (𝓝 0) := by
    have := (ha.pow 2).const_mul t₀
    refine squeeze_zero' (hh.mono fun n hn => mul_nonneg hn.2.1 (sq_nonneg _)) (hh.mono fun n hn => mul_le_mul_of_nonneg_right hn.2.2 (sq_nonneg _)) (by simpa using this)
  exact ising_b (J := fun _ => Jc (ising 1)) h2 h4 ha W ((R.and (small_t L1)).mono fun n h => G h.1 h.2) hμ k0 k1 k2 k3 low F

/-! ### `φ⁴` -/

section phi
variable {l : ℝ} (hl : 0 < l) (mu : ℝ)
include hl

/-- What `phi_triv` needs, from (R) and the two conditions on `t`. -/
lemma phi_triv_of {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ} (h1 : 0 < C₁) (h2 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) (F : Facts C₁ c₂ c₄ P c₀ c₅ c₆ (Jc (nphi l mu)) (Phi4.phG0 l mu (Jc (nphi l mu))))
    {Sig : ℝ≥0} {t : ℕ → ℝ × ℝ} (ha : Tendsto a atTop (𝓝 0)) (hR : ∀ᶠ n in atTop, PhiR Sig l mu (a n) (t n)) (L1 : Tendsto (fun n => ((t n).1 + (t n).2) * a n ^ 2) atTop (𝓝 0))
    (L2 : Tendsto (fun n => (((t n).1 + (t n).2) * a n) ^ 2 * (SP (Jc (nphi l mu)) (flat (Phi4.phG0 l mu (Jc (nphi l mu)))) (a n)).toReal) atTop (𝓝 0)) :
    Phi4.Triv (fun _ => l) (fun _ => mu) a t fun _ => Jc (nphi l mu) := by
  have sm := hR.and (small_t L1)
  refine Phi4.phi_triv h1 h2 h4 h6 ha (sm.mono fun n h => ⟨⟨hl, h.1.1, h.1.2.1, F.C1, F.C1', F.C2, F.C3, F.C4, F.crit, h.1.2.2⟩,
    le_trans (mul_le_mul_of_nonneg_right (by have : 0 ≤ (t n).2 := h.1.2.1.2; linarith) (sq_nonneg _)) h.2⟩) fun ℓ δ hδ => ?_
  exact loc_lim (s := fun n => (t n).1 + (t n).2) ha (ising_pos_Jc F) (F.pos h2) (zero_le_one.trans (GS.MB_pos (mu := mu) (J := Jc (nphi l mu)) (a := 1) (t := (2, 2)) hl ⟨by norm_num, by norm_num⟩)) h1.le F.C1 F.C1'
    (sm.mono fun n h => ⟨h.1.1, add_nonneg h.1.2.1.1 h.1.2.1.2, gInf_symm' _ _, phG_unif hl mu _ h.1.2.1 h.2, phG_added hl mu _ h.1.2.1 _, Phi4.bond_griff hl h.1.2.1,
      by rw [Phi4.flat_fun hl]; exact h.1.2.2⟩) L1 L2 ℓ hδ

/-- **`W/S² → 0` for the critical `φ⁴` models from (R) and `t a → 0`**, without a continuity assumption.  `t = (t, 0)` is the bond model, `t = (0, t)` the site model. -/
theorem phi_loc_triv {Sig : ℝ≥0} {t : ℕ → ℝ × ℝ} (ha : Tendsto a atTop (𝓝 0)) (hR : ∀ᶠ n in atTop, PhiR Sig l mu (a n) (t n))
    (ta : Tendsto (fun n => ((t n).1 + (t n).2) * a n) atTop (𝓝 0)) : Phi4.Triv (fun _ => l) (fun _ => mu) a t fun _ => Jc (nphi l mu) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi hl mu
  obtain ⟨L1, L2⟩ := cond_lim (J := Jc (nphi l mu)) ha (F.pos h2) h1.le F.C1 F.C1' (hR.mono fun n h => h.1) ta
  exact phi_triv_of hl mu h1 h2 h4 h6 F ha hR L1 L2

/-- **Small offsets**: (R) holds and `W/S² → 0` if `t S₀ ≤ τ`. -/
theorem phi_small' : ∃ τ : ℝ, 0 < τ ∧ ∃ Sig : ℝ≥0, ∀ {a : ℕ → ℝ} {t : ℕ → ℝ × ℝ}, Tendsto a atTop (𝓝 0) →
    (∀ᶠ n in atTop, 0 < a n ∧ 0 ≤ t n ∧ ENNReal.ofReal ((t n).1 + (t n).2) * SP (Jc (nphi l mu)) (Phi4.phG l mu (Jc (nphi l mu)) 0 1) (a n) ≤ ENNReal.ofReal τ) →
    (∀ᶠ n in atTop, PhiR Sig l mu (a n) (t n)) ∧ Phi4.Triv (fun _ => l) (fun _ => mu) a t fun _ => Jc (nphi l mu) := by
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi hl mu
  set M := cR c₄ with hM
  set τ : ℝ := 1 / (41472 * M + 1) with hτ
  have M0 : (0 : ℝ) ≤ M := M.2
  have τ0 : 0 < τ := by positivity
  have τ1 : τ ≤ 1 := by rw [hτ, div_le_one (by positivity)]; linarith
  have τM : 41472 * (M * τ) ≤ 1 := by rw [hτ, ← mul_assoc, mul_one_div, div_le_one (by positivity)]; linarith
  refine ⟨τ, τ0, 2 * M, fun {a t} ha h => ?_⟩
  have R : ∀ᶠ n in atTop, PhiR (2 * M) l mu (a n) (t n) := by
    filter_upwards [h, ha.eventually_le_const zero_lt_one] with n hn a1
    obtain ⟨an, tn, hs⟩ := hn
    refine ⟨an, tn, fun x => ?_⟩
    rw [← Phi4.flat_fun hl] at hs ⊢
    refine resp_small (M := M) an a1 (add_nonneg tn.1 tn.2) (phG0_even hl mu _) (gInf_symm' _ _) (Phi4.phG_le hl tn) (phG_added hl mu _ tn _)
      (fun x => resp_flat an a1 (F.pos h2) h4.le F.C3 F.C4 x) ?_ x
    calc _ ≤ 41472 * ((M : ℝ≥0∞) * ENNReal.ofReal τ) := by gcongr
      _ = ENNReal.ofReal (41472 * (M * τ)) := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul M0, ENNReal.ofReal_coe_nnreal]; simp
      _ ≤ 1 := ENNReal.ofReal_le_one.2 τM
  obtain ⟨L1, L2⟩ := cond_small (J := Jc (nphi l mu)) (s := fun n => (t n).1 + (t n).2) ha (F.pos h2) h2 F.C2 (h.mono fun n hn => ⟨hn.1, add_nonneg hn.2.1.1 hn.2.1.2, by
    rw [Phi4.flat_fun hl]; exact hn.2.2.trans (ENNReal.ofReal_le_one.2 τ1)⟩)
  exact ⟨R, phi_triv_of hl mu h1 h2 h4 h6 F ha R L1 L2⟩

/-- **The critical `φ⁴` models on the sphere with a small offset**: (R) holds and `W/S² → 0`, with nothing assumed about the model. -/
theorem phi_small : ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ Sig : ℝ≥0, ∀ {a : ℕ → ℝ} {t : ℕ → ℝ × ℝ}, Tendsto a atTop (𝓝 0) → (∀ᶠ n in atTop, 0 < a n ∧ 0 ≤ t n ∧ (t n).1 + (t n).2 ≤ t₀) →
    (∀ᶠ n in atTop, PhiR Sig l mu (a n) (t n)) ∧ Phi4.Triv (fun _ => l) (fun _ => mu) a t fun _ => Jc (nphi l mu) := by
  obtain ⟨τ, τ0, Sig, T⟩ := phi_small' hl mu
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, F⟩ := facts_phi hl mu
  refine ⟨τ / (2400000000 * C₁), by positivity, Sig, fun {a t} ha h => T ha ?_⟩
  filter_upwards [h, ha.eventually_le_const zero_lt_one] with n hn a1
  refine ⟨hn.1, hn.2.1, ?_⟩
  rw [← Phi4.flat_fun hl]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hn.2.2) (S0_le (J := Jc (nphi l mu)) hn.1 a1 (F.pos h2) h1.le F.C1 F.C1')).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]

/-- **Their fields are Gaussian in the limit** (consequence (b)), with nothing assumed about the model. -/
theorem phi_small_b : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ {a : ℕ → ℝ} {t : ℕ → ℝ × ℝ}, Tendsto a atTop (𝓝 0) → (∀ᶠ n in atTop, 0 < a n ∧ 0 ≤ t n ∧ (t n).1 + (t n).2 ≤ t₀) →
    ∀ {μ : ℕ → ProbabilityMeasure Phi4.Cfg}, (∀ᶠ n in atTop, Phi4.IsState l mu (Jc (nphi l mu)) (t n) (a n) (μ n)) →
    ∀ {h : ℕ → Z4 → ℝ} {H δ ρ : ℝ} {z : Fin 4 → ℝ}, (∀ n x, 0 ≤ h n x) → (∀ n x, h n x ≤ H) → 0 < δ → 0 < ρ →
    (∀ n (x : Z4), (∀ i, |a n * x i - z i| ≤ ρ) → δ ≤ h n x) → ∀ F : BoundedContinuousFunction ℝ ℝ,
    Tendsto (fun n => ∫ σ, F (Phi4.Phi (Jc (nphi l mu)) (a n) (h n) σ / √(∫ τ, Phi4.Phi (Jc (nphi l mu)) (a n) (h n) τ ^ 2 ∂(μ n : Measure Phi4.Cfg))) ∂(μ n : Measure Phi4.Cfg)) atTop
      (𝓝 (∫ x, F x ∂gaussianReal 0 1)) := by
  obtain ⟨t₀, p, Sig, T⟩ := phi_small hl mu
  refine ⟨t₀, p, fun {a t} ha hh μ hμ h H δ ρ z k0 k1 k2 k3 low F => ?_⟩
  obtain ⟨R, W⟩ := T ha hh
  exact phi_sphere_b hl ha R W hμ k0 k1 k2 k3 low F

end phi

end DSTriviality.Flat
