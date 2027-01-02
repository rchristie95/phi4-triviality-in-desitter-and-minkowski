import RealTime.SoftBa
import RealTime.DsMZon
/-!
# The barrier on the sphere

For a smooth `u ≥ 0` with support in `{s ≥ c₀}`, `s` the coordinate that vanishes on the image of the wall, `P` is the odd solution of `(-Δ + 2) P = u - θu`, which is nonnegative on `s ≥ 0`.  `barrier`: for every `κ > 0` a smooth `G ≤ P + κ s + 4κc₀` on `s ≥ 0` and a
smooth `W ≥ 0` that vanishes on `s > 0`, with `(-Δ + 2 + W) G ≥ u` everywhere.
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ContDiff
namespace RealTime.Soft
open RealTime.Mass Rg DSTriviality.S4

/-- The reflection of the last coordinate. -/
noncomputable def th5 : R5 ≃ₗᵢ[ℝ] R5 := LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 5 => if i = 4 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

lemma th5_app (x : R5) (i : Fin 5) : th5 x i = if i = 4 then -x 4 else x i := by
  unfold th5
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs with h
  · subst h; simp
  · simp [h]

lemma th5_th5 (x : R5) : th5 (th5 x) = x := by
  ext i
  rw [th5_app, th5_app, th5_app]
  by_cases h : i = 4
  · subst h; simp
  · simp [h]

lemma th5_fix {x : R5} (h : x 4 = 0) : th5 x = x := by
  ext i
  rw [th5_app]
  split_ifs with k
  · subst k; rw [h, neg_zero]
  · rfl

/-- The coordinate function and its Laplacian. -/
lemma lap_s (p : S4) : sphLap (fun x : R5 => x 4) p = -4 * (p : R5) 4 := by
  set q : S4 := ⟨EuclideanSpace.single (4 : Fin 5) (1 : ℝ), by simp⟩
  have e : ∀ p : S4, inner ℝ (p : R5) (q : R5) = (p : R5) 4 := fun p => by
    change inner ℝ (p : R5) (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) = _
    rw [EuclideanSpace.inner_single_right]; simp
  have := _root_.RealTime.DsM.zonal (F := fun x : R5 => x 4) (by fun_prop) q (h := fun c => c) (h' := fun _ => 1) (h'' := fun _ => 0) (fun p => (e p).symm) (fun c _ => ⟨hasDerivAt_id c, hasDerivAt_const _ _⟩) p
  rw [this, e]; ring

/-- `-Δ + 2`. -/
noncomputable def L2 (F : R5 → ℝ) (p : S4) : ℝ := -sphLap F p + 2 * F p

variable {u : R5 → ℝ} {c₀ : ℝ}

/-- **The odd solution.** -/
theorem odd_sol (su : ContDiff ℝ (⊤ : ℕ∞) u) (u0 : ∀ p : S4, 0 ≤ u p) (us : ∀ p : S4, (p : R5) 4 ≤ c₀ → u p = 0) (c0 : 0 < c₀) :
    ∃ P : R5 → ℝ, ContDiff ℝ (⊤ : ℕ∞) P ∧ (∀ p : S4, L2 P p = u p - u (th5 p)) ∧ (∀ p : S4, P (th5 p) = -P p) ∧ ∀ p : S4, 0 ≤ (p : R5) 4 → 0 ≤ P p := by
  have sθ : ContDiff ℝ (⊤ : ℕ∞) fun x => th5 x := th5.contDiff
  obtain ⟨P, sP, hP⟩ := reso_all (M2 := 2) (by norm_num) (f := fun x => u x - u (th5 x)) (su.sub (su.comp sθ))
  have sPθ : ContDiff ℝ (⊤ : ℕ∞) fun x => P (th5 x) := sP.comp sθ
  have odd : ∀ p : S4, P (th5 p) = -P p := fun p => by
    have := sol_bd (M := 2) (by norm_num) (f := fun _ => 0) (G := fun x => P x + P (th5 x)) (c := 0) (c2_of (sP.add sPθ)) (fun _ => by simp) (fun p => by
      rw [lap_add (c2_of sP) (c2_of sPθ), lap_turn th5 (c2_of sP)]
      have a := hP p
      have b := hP (tm th5 p)
      have c : ((tm th5 p : S4) : R5) = th5 p := rfl
      rw [c, th5_th5] at b
      linarith) p
    rw [zero_div] at this
    have := abs_nonpos_iff.1 this
    linarith
  refine ⟨P, sP, fun p => (hP p).symm, odd, fun p hp => ?_⟩
  by_contra hn
  push Not at hn
  have cP : Continuous fun p : S4 => P p := sP.continuous.comp continuous_subtypeVal
  have c4 : Continuous fun p : S4 => (p : R5) 4 := by fun_prop
  have K : IsCompact {q : S4 | 0 ≤ (q : R5) 4} := (isClosed_le continuous_const c4).isCompact
  obtain ⟨q, hq, mq⟩ := K.exists_isMinOn ⟨p, hp⟩ cP.continuousOn
  have hq0 : P q < 0 := lt_of_le_of_lt (mq hp) hn
  have q4 : 0 < (q : R5) 4 := by
    rcases lt_or_eq_of_le (show 0 ≤ (q : R5) 4 from hq) with h | h
    · exact h
    · have := odd q
      rw [th5_fix h.symm] at this
      linarith
  have lm : IsLocalMax (fun x => -DSTriviality.S4.ext P x) (q : R5) := by
    have nq := sph_norm q
    have ev : ∀ᶠ x : R5 in 𝓝 (q : R5), 0 < (‖x‖⁻¹ • x) 4 := by
      have c : ContinuousAt (fun x : R5 => (‖x‖⁻¹ • x) 4) (q : R5) := by
        have : ContinuousAt (fun x : R5 => ‖x‖⁻¹ * x 4) (q : R5) := (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 (p_ne q))).mul (by fun_prop)
        simpa using this
      refine c.eventually_const_lt ?_
      dsimp only; rw [nq, inv_one, one_smul]; exact q4
    filter_upwards [ev, isOpen_ne.mem_nhds (p_ne q)] with x hx x0
    have m : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 x0)]
    have := mq (show (⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 m⟩ : S4) ∈ {q : S4 | 0 ≤ (q : R5) 4} from le_of_lt hx)
    have e : DSTriviality.S4.ext P (q : R5) = P q := by unfold DSTriviality.S4.ext; rw [nq, inv_one, one_smul]
    rw [e]
    exact neg_le_neg this
  have sN : ContDiff ℝ 2 fun x => -1 * P x := contDiff_const.mul (c2_of sP)
  have l := lap_le (f := DSTriviality.S4.ext fun x => -1 * P x) (ext_smooth sN (p_ne q)) (lm.congr (Eventually.of_forall fun x => by simp [DSTriviality.S4.ext]))
  have l : sphLap (fun x => -1 * P x) q ≤ 0 := l
  rw [lap_smul (c2_of sP)] at l
  have a := hP q
  have b : u (th5 q) = 0 := us (tm th5 q) (by change th5 (q : R5) 4 ≤ c₀; rw [th5_app, if_pos rfl]; linarith)
  rw [b] at a
  have := u0 q
  linarith

/-- **The barrier.** -/
theorem barrier (su : ContDiff ℝ (⊤ : ℕ∞) u) (u0 : ∀ p : S4, 0 ≤ u p) (us : ∀ p : S4, (p : R5) 4 ≤ c₀ → u p = 0) (c0 : 0 < c₀) {P : R5 → ℝ} (sP : ContDiff ℝ (⊤ : ℕ∞) P) (eP : ∀ p : S4, L2 P p = u p - u (th5 p))
    (odd : ∀ p : S4, P (th5 p) = -P p) (pos : ∀ p : S4, 0 ≤ (p : R5) 4 → 0 ≤ P p) {κ : ℝ} (κ0 : 0 < κ) :
    ∃ G W : R5 → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ ContDiff ℝ (⊤ : ℕ∞) W ∧ (∀ p : S4, 0 ≤ W p) ∧ (∀ p : S4, 0 < (p : R5) 4 → W p = 0) ∧ (∀ p : S4, 0 < G p) ∧
      (∀ p : S4, 0 ≤ (p : R5) 4 → G p ≤ P p + κ * (p : R5) 4 + 4 * (κ * c₀)) ∧ ∀ p : S4, u p ≤ L2 G p + W p * G p := by
  obtain ⟨φ, φ1, φ2, s0, s1, s2, h1, h2, b1, z1, o1, n2, z2, lo, le, up⟩ := ramp (show 0 < κ * c₀ by positivity)
  set P' : R5 → ℝ := fun x => P x + κ * x 4 with hP'
  have s4 : ContDiff ℝ (⊤ : ℕ∞) fun x : R5 => x 4 := by fun_prop
  have sP' : ContDiff ℝ (⊤ : ℕ∞) P' := sP.add (contDiff_const.mul s4)
  have L' : ∀ p : S4, -sphLap P' p = u p - u (th5 p) + 6 * κ * (p : R5) 4 - 2 * P' p := fun p => by
    have := eP p
    unfold L2 at this
    rw [hP', lap_add (c2_of sP) (c2_of (contDiff_const.mul s4)), lap_smul (c2_of s4), lap_s]
    dsimp only; linarith
  have pos' : ∀ p : S4, 0 ≤ (p : R5) 4 → κ * (p : R5) 4 ≤ P' p := fun p hp => by have := pos p hp; simp only [hP']; linarith
  have neg' : ∀ p : S4, (p : R5) 4 ≤ 0 → P' p ≤ κ * (p : R5) 4 := fun p hp => by
    have := pos (tm th5 p) (by change 0 ≤ th5 (p : R5) 4; rw [th5_app, if_pos rfl]; linarith)
    change 0 ≤ P (th5 p) at this
    rw [odd] at this
    simp only [hP']; linarith
  obtain ⟨D, sD, eD⟩ := lap_ext sP'
  obtain ⟨D2, sD2, eD2⟩ := lap_ext (sP'.pow 2)
  set Γ : R5 → ℝ := fun x => D2 x / 2 - P' x * D x with hΓ
  have eΓ : ∀ p : S4, Γ p = grS P' p := fun p => by rw [grS_eq (c2_of sP'), hΓ]; dsimp only; rw [eD, eD2]
  have φ0 : ∀ s, 0 < φ s := fun s => lt_of_lt_of_le (by positivity) (lo s)
  refine ⟨fun x => φ (P' x), fun x => φ2 (P' x) * Γ x / φ (P' x), s0.comp sP', ?_, fun p => ?_, fun p hp => ?_, fun p => φ0 _, fun p hp => ?_, fun p => ?_⟩
  · exact ((s2.comp sP').mul (((sD2.div_const 2)).sub (sP'.mul sD))).div (s0.comp sP') fun x => (φ0 _).ne'
  · dsimp only; rw [eΓ]; exact div_nonneg (mul_nonneg (n2 _) (grS_nn _ _)) (φ0 _).le
  · have : 0 < P' p := lt_of_lt_of_le (by positivity) (pos' p hp.le)
    dsimp only; rw [z2 _ this]; simp
  · have h := up (P' p)
    have : 0 ≤ P' p := le_trans (by positivity) (pos' p hp)
    rw [max_eq_left this] at h
    exact h
  · have e : L2 (fun x => φ (P' x)) p + φ2 (P' p) * Γ p / φ (P' p) * φ (P' p) = φ1 (P' p) * (u p - u (th5 p) + 6 * κ * (p : R5) 4 - 2 * P' p) + 2 * φ (P' p) := by
      unfold L2
      rw [lap_comp (c2_of sP') h1 h2, div_mul_cancel₀ _ (φ0 _).ne', eΓ, ← L']; ring
    dsimp only
    rw [e]
    have t4 : ((tm th5 p : S4) : R5) 4 = -(p : R5) 4 := by change th5 (p : R5) 4 = _; rw [th5_app, if_pos rfl]
    have tu : ∀ h : -(p : R5) 4 ≤ c₀, u (th5 p) = 0 := fun h => us (tm th5 p) (by rw [t4]; exact h)
    rcases le_total 0 ((p : R5) 4) with h | h
    · have a := pos' p h
      have a0 : 0 ≤ P' p := le_trans (by positivity) a
      rw [o1 _ a0, tu (by linarith)]
      have := le _ a0
      nlinarith [mul_nonneg κ0.le h]
    · rw [us p (by linarith)]
      have a := neg' p h
      rcases le_total ((p : R5) 4) (-c₀) with k | k
      · rw [z1 _ (by nlinarith)]
        have := φ0 (P' p); linarith
      · rw [tu (by linarith)]
        have := lo (P' p)
        obtain ⟨x0, x1⟩ := b1 (P' p)
        have y : -(6 * (κ * c₀)) ≤ 6 * κ * (p : R5) 4 - 2 * P' p := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left y x0, mul_pos κ0 c0]

end RealTime.Soft
