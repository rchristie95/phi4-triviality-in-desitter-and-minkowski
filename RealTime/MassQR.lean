import FixedCoupling.RgSmcC39
import FixedCoupling.BridgeSphereLaw
/-!
# The equation `(-Δ + M²) G = f` on the sphere for every `M² > 0`

`max_pr`: at a maximum on the sphere `Δ F ≤ 0`.  `reso_step`: from the resolvent at `M`, of norm at most `1/M`, one gets the one at every `M' < 2M`.  `reso_all`: smooth solutions for all `M² > 0`.
-/
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.Mass
open Rg DSTriviality.S4

lemma c2_of {f : R5 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ 2 f := h.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))

/-- The second derivative at a maximum. -/
lemma sec_le {g g1 : ℝ → ℝ} {g2 : ℝ} (m : IsLocalMax g 0) (h1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt g (g1 s) s) (h2 : HasDerivAt g1 g2 0) : g2 ≤ 0 := by
  by_contra h
  push Not at h
  have e1 : deriv g =ᶠ[𝓝 0] g1 := h1.mono fun s hs => hs.deriv
  have d2 : deriv (deriv g) 0 = g2 := by rw [e1.deriv_eq, h2.deriv]
  have mi : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos (by rw [d2]; exact h) m.deriv_eq_zero h1.self_of_nhds.continuousAt
  have c : g =ᶠ[𝓝 0] fun _ => g 0 := by filter_upwards [m, mi] with s a b using le_antisymm a b
  have c1 : deriv g =ᶠ[𝓝 0] fun _ => 0 := by
    have := c.eventuallyEq_nhds
    filter_upwards [this] with s hs
    rw [hs.deriv_eq]; simp
  have : deriv (deriv g) 0 = 0 := by rw [c1.deriv_eq]; simp
  linarith

/-- **The Laplacian at a local maximum.** -/
lemma lap_le {f : E5 → ℝ} {p : E5} (hf : ContDiffAt ℝ 2 f p) (m : IsLocalMax f p) : Laplacian.laplacian f p ≤ 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_nonpos fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  set v := stdOrthonormalBasis ℝ E5 i
  have l : ContinuousAt (fun s : ℝ => p + s • v) 0 := by fun_prop
  have l0 : p + (0 : ℝ) • v = p := by simp
  have dl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => p + s • v) v s := fun s => by simpa using ((hasDerivAt_id s).smul_const v).const_add p
  have tl : Tendsto (fun s : ℝ => p + s • v) (𝓝 0) (𝓝 p) := by have := l.tendsto; rwa [l0] at this
  refine sec_le (g := fun s => f (p + s • v)) (g1 := fun s => fderiv ℝ f (p + s • v) v) ?_ ?_ ?_
  · have := tl.eventually m
    change ∀ᶠ s in 𝓝 (0 : ℝ), f (p + s • v) ≤ f (p + (0 : ℝ) • v)
    rw [l0]; exact this
  · have : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 f x := hf.eventually (by simp)
    filter_upwards [tl.eventually this] with s hs
    exact (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (dl s)
  · have d : DifferentiableAt ℝ (fderiv ℝ f) p := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h := d.hasFDerivAt
    rw [← l0] at h
    have h' := h.comp_hasDerivAt (0 : ℝ) (dl 0)
    have := h'.clm_apply (hasDerivAt_const (0 : ℝ) v)
    simpa using this

/-- **The maximum principle.** -/
lemma max_pr {F : R5 → ℝ} (hF : ContDiff ℝ 2 F) {p : S4} (m : ∀ q : S4, F q ≤ F p) : sphLap F p ≤ 0 := by
  have p1 : ‖(p : R5)‖ = 1 := sph_norm p
  have p0 : (p : R5) ≠ 0 := fun h => by rw [h] at p1; simp at p1
  refine lap_le (ext_smooth hF p0) ?_
  filter_upwards [isOpen_ne.mem_nhds p0] with x hx
  have a := m (nr x hx)
  change F (‖x‖⁻¹ • x) ≤ F (‖(p : R5)‖⁻¹ • (p : R5))
  rw [p1, inv_one, one_smul]; exact a

/-- The Laplacian of the sphere depends on the values on the sphere only. -/
lemma sph_congr {F G : R5 → ℝ} (h : ∀ q : S4, F q = G q) (p : S4) : sphLap F p = sphLap G p := by
  have p0 : (p : R5) ≠ 0 := fun h => by have := sph_norm p; rw [h] at this; simp at this
  refine InnerProductSpace.laplacian_congr_nhds ?_ |>.eq_of_nhds
  filter_upwards [isOpen_ne.mem_nhds p0] with x hx
  exact h (nr x hx)

/-- The bound of the solution. -/
lemma sol_bd {M : ℝ} (M0 : 0 < M) {f G : R5 → ℝ} (hG : ContDiff ℝ 2 G) {c : ℝ} (hf : ∀ p : S4, |f p| ≤ c) (e : ∀ p : S4, f p = -sphLap G p + M * G p) (p : S4) : |G p| ≤ c / M := by
  have up : ∀ {f G : R5 → ℝ}, ContDiff ℝ 2 G → (∀ p : S4, |f p| ≤ c) → (∀ p : S4, f p = -sphLap G p + M * G p) → ∀ p : S4, G p ≤ c / M := fun {f G} hG hf e p => by
    obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn ⟨p, Set.mem_univ p⟩ (f := fun p : S4 => G p) (hG.continuous.comp continuous_subtypeVal).continuousOn
    have hq' : ∀ r : S4, G r ≤ G q := fun r => hq (Set.mem_univ r)
    have := max_pr hG hq'
    refine (hq' p).trans ?_
    rw [le_div_iff₀ M0]
    linarith [e q, (abs_le.1 (hf q)).2]
  refine abs_le.2 ⟨?_, up hG hf e p⟩
  have := up (f := fun x => (-1) * f x) (G := fun x => (-1) * G x) (contDiff_const.mul hG) (fun p => by rw [abs_mul]; simpa using hf p) (fun p => by rw [lap_smul hG, e p]; ring) p
  linarith

/-- Smooth functions on the sphere. -/
def smA : Subalgebra ℝ C(S4, ℝ) where
  carrier := {g | ∃ f : R5 → ℝ, ∃ h : ContDiff ℝ (⊤ : ℕ∞) f, g = res f h.continuous}
  mul_mem' := by rintro _ _ ⟨f, h, rfl⟩ ⟨f', h', rfl⟩; exact ⟨_, h.mul h', rfl⟩
  add_mem' := by rintro _ _ ⟨f, h, rfl⟩ ⟨f', h', rfl⟩; exact ⟨_, h.add h', rfl⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, contDiff_const, rfl⟩

lemma smA_top : smA.topologicalClosure = ⊤ := by
  refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ fun p q n => ?_
  have : ∃ i, (p : R5) i ≠ (q : R5) i := by
    by_contra h; push Not at h
    exact n (Subtype.ext (PiLp.ext h))
  obtain ⟨i, hi⟩ := this
  have s : ContDiff ℝ (⊤ : ℕ∞) fun x : R5 => x i := by fun_prop
  exact ⟨_, ⟨res _ s.continuous, ⟨_, s, rfl⟩, rfl⟩, hi⟩

/-- The resolvent at `M`. -/
structure Reso (M : ℝ) (Λ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)) : Prop where
  tu : ∀ (R : E5 ≃ₗᵢ[ℝ] E5) g, Λ (turn R g) = turn R (Λ g)
  eq : ∀ (f : R5 → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) f) (p : S4), f p = -sphLap (hc (Λ (res f h.continuous))) p + M * hc (Λ (res f h.continuous)) p

lemma Reso.sm {M : ℝ} {Λ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)} (H : Reso M Λ) {f : R5 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (hc (Λ (res f h.continuous))) :=
  contDiff_iff_forall_nat_le.2 fun _ hm => smc_hc_smooth H.tu (h.of_le (by exact_mod_cast hm))

lemma Reso.norm {M : ℝ} (M0 : 0 < M) {Λ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)} (H : Reso M Λ) : ‖Λ‖ ≤ M⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  have cl : IsClosed {g : C(S4, ℝ) | ‖Λ g‖ ≤ M⁻¹ * ‖g‖} := isClosed_le Λ.continuous.norm (continuous_const.mul continuous_norm)
  have g1 : g ∈ smA.topologicalClosure := by rw [smA_top]; trivial
  refine cl.closure_subset_iff.2 ?_ g1
  rintro _ ⟨f, h, rfl⟩
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun p => ?_
  have := sol_bd M0 (c2_of (H.sm h)) (c := ‖res f h.continuous‖) (fun p => (res f h.continuous).norm_coe_le_norm p) (H.eq f h) p
  rw [hc_sph] at this
  rw [Real.norm_eq_abs]; exact this.trans (le_of_eq (by rw [div_eq_inv_mul]))

/-- **One step**: the resolvent at `M + s`, `0 ≤ s < M`. -/
lemma Reso.step {M s : ℝ} (M0 : 0 < M) (s0 : 0 ≤ s) (sM : s < M) {Λ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)} (H : Reso M Λ) : ∃ Λ', Reso (M + s) Λ' := by
  have n1 : ‖(-s) • Λ‖ < 1 := by
    refine (ContinuousLinearMap.opNorm_smul_le (-s) Λ).trans_lt ?_
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg s0]
    calc s * ‖Λ‖ ≤ s * M⁻¹ := mul_le_mul_of_nonneg_left (H.norm M0) s0
      _ < 1 := by rw [← div_eq_mul_inv, div_lt_one M0]; exact sM
  set U := Units.oneSub ((-s) • Λ) n1 with hU
  set Λ' : C(S4, ℝ) →L[ℝ] C(S4, ℝ) := (↑U⁻¹ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)) * Λ with hΛ
  have eq : ∀ g, Λ' g + s • Λ (Λ' g) = Λ g := fun g => by
    have : (1 - (-s) • Λ) * Λ' = Λ := U.mul_inv_cancel_left Λ
    have h := congrArg (fun T : C(S4, ℝ) →L[ℝ] C(S4, ℝ) => T g) this
    have e : ((1 - (-s) • Λ) * Λ') g = Λ' g - (-s) • Λ (Λ' g) := rfl
    rw [← h]; change _ = ((1 - (-s) • Λ) * Λ') g; rw [e, neg_smul, sub_neg_eq_add]
  have inj : ∀ g g', g + s • Λ g = g' + s • Λ g' → g = g' := fun g g' h => by
    have i : (↑U⁻¹ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)) * (1 - (-s) • Λ) = 1 := U.inv_mul
    have e : ∀ g, (1 - (-s) • Λ) g = g + s • Λ g := fun g => by
      have : (1 - (-s) • Λ) g = g - (-s) • Λ g := rfl
      rw [this, neg_smul, sub_neg_eq_add]
    have a := fun f => congrArg (fun T : C(S4, ℝ) →L[ℝ] C(S4, ℝ) => T f) i
    have b := congrArg (↑U⁻¹ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)) ((e g).trans (h.trans (e g').symm))
    exact (a g).symm.trans (b.trans (a g'))
  have tu : ∀ (R : E5 ≃ₗᵢ[ℝ] E5) g, Λ' (turn R g) = turn R (Λ' g) := fun R g => by
    apply inj
    rw [eq, H.tu, H.tu]
    have : turn R (Λ' g) + s • turn R (Λ (Λ' g)) = turn R (Λ' g + s • Λ (Λ' g)) := rfl
    rw [this, eq]
  refine ⟨Λ', tu, fun f h p => ?_⟩
  set g := Λ' (res f h.continuous) with hg
  have sg : ContDiff ℝ (⊤ : ℕ∞) (hc g) := contDiff_iff_forall_nat_le.2 fun _ hm => smc_hc_smooth tu (h.of_le (by exact_mod_cast hm))
  have s1 : ContDiff ℝ (⊤ : ℕ∞) fun x => f x + (-s) * hc g x := h.add (contDiff_const.mul sg)
  have e1 : res _ s1.continuous = res f h.continuous + (-s) • g := by
    ext q; change f q + (-s) * hc g q = f q + (-s) * g q; rw [hc_sph]
  have e2 : Λ (res _ s1.continuous) = g := by
    have h2 : Λ ((-s) • g) = (-s) • Λ g := map_smul Λ (-s) g
    have h3 : Λ (res f h.continuous + (-s) • g) = Λ (res f h.continuous) + Λ ((-s) • g) := map_add Λ _ _
    rw [e1, h3, h2, ← eq, ← hg, neg_smul, add_neg_cancel_right]
  have := H.eq _ s1 p
  rw [e2] at this
  linarith

/-- The resolvent at `2`. -/
lemma reso_two : Reso 2 grC := by
  refine ⟨smc_gr_turn, fun f h p => ?_⟩
  obtain ⟨G, sG, hG⟩ := smc_reso (M2 := 2) (by norm_num) le_rfl h
  have sG2 := c2_of sG
  have e : ∀ q : S4, hc (grC (res f h.continuous)) q = G q := fun q => by
    rw [hc_sph, ← (green_all sG2 q).2]
    change gr (res f h.continuous) q = _
    unfold gr
    exact integral_congr_ae (ae_of_all _ fun p => by change green p q * f p = _; rw [hG p])
  rw [sph_congr e, e]; exact hG p

lemma reso_pow (n : ℕ) : ∀ M : ℝ, 2 ≤ M → M ≤ 2 * (3 / 2) ^ n → ∃ Λ, Reso M Λ := by
  induction n with
  | zero => intro M h1 h2; rw [pow_zero, mul_one] at h2; rw [le_antisymm h2 h1]; exact ⟨_, reso_two⟩
  | succ n ih =>
    intro M h1 h2
    have m2 : 2 ≤ max 2 (2 / 3 * M) := le_max_left _ _
    obtain ⟨Λ, H⟩ := ih (max 2 (2 / 3 * M)) m2 (max_le (by nlinarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 3 / 2 by norm_num)]) (by rw [pow_succ] at h2; linarith))
    obtain ⟨Λ', H'⟩ := H.step (s := M - max 2 (2 / 3 * M)) (by linarith) (by rw [sub_nonneg]; exact max_le h1 (by linarith)) (by linarith [le_max_right 2 (2 / 3 * M)])
    rw [add_sub_cancel] at H'
    exact ⟨Λ', H'⟩

/-- **Smooth solutions for every `M² > 0`.** -/
theorem reso_all {M2 : ℝ} (M0 : 0 < M2) {f : R5 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ∃ G : R5 → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ ∀ p : S4, f p = -sphLap G p + M2 * G p := by
  rcases le_total M2 2 with h | h
  · exact smc_reso M0 h hf
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M2 (show (1 : ℝ) < 3 / 2 by norm_num)
    obtain ⟨Λ, H⟩ := reso_pow n M2 h (by nlinarith)
    exact ⟨_, H.sm hf, H.eq f hf⟩
end RealTime.Mass
