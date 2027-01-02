import RealTime.SoftBd
/-!
# The equation `G = (−Δ+2)⁻¹(J − v G)` on the sphere

For continuous `v ≥ 0` and `J` there is exactly one continuous solution (`sph_sol`), and it is a uniform limit of smooth functions `G_n` for which `(−Δ+2+v) G_n → J` uniformly (`sph_app`).
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped ContDiff
namespace RealTime.Soft
open RealTime.Mass Rg DSTriviality.S4

lemma dens_ind {P : C(S4, ℝ) → Prop} (cl : IsClosed {g | P g}) (h : ∀ (f : R5 → ℝ) (sf : ContDiff ℝ (⊤ : ℕ∞) f), P (res f sf.continuous)) (g : C(S4, ℝ)) : P g := by
  have g1 : g ∈ smA.topologicalClosure := by rw [smA_top]; trivial
  refine closure_minimal (s := (smA : Set C(S4, ℝ))) (t := {g | P g}) ?_ cl g1
  rintro _ ⟨f, sf, rfl⟩
  exact h f sf

lemma grC_L {G : R5 → ℝ} (sG : ContDiff ℝ (⊤ : ℕ∞) G) {q : C(S4, ℝ)} (e : ∀ p : S4, q p = -sphLap G p + 2 * G p) (p : S4) : grC q p = G p := by
  rw [← (green_all (c2_of sG) p).2]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [e])

lemma grC_norm (g : C(S4, ℝ)) : ‖grC g‖ ≤ 1 / 2 * ‖g‖ := LinearMap.mkContinuous_norm_le' _ _ |>.trans (by norm_num) |> fun h => (grC.le_opNorm g).trans (mul_le_mul_of_nonneg_right h (norm_nonneg g))

/-- The two resolvent identities. -/
lemma reso_id {M : ℝ} (M0 : 0 ≤ M) {Λ : C(S4, ℝ) →L[ℝ] C(S4, ℝ)} (H : Reso (2 + M) Λ) (q : C(S4, ℝ)) : grC (q - M • Λ q) = Λ q ∧ Λ (q + M • grC q) = grC q := by
  constructor
  · refine dens_ind (P := fun q => grC (q - M • Λ q) = Λ q) (isClosed_eq (by fun_prop) (by fun_prop)) (fun f sf => ?_) q
    ext p
    have sG := H.sm sf
    rw [grC_L sG (q := res f sf.continuous - M • Λ (res f sf.continuous)) (fun p => ?_), hc_sph]
    have := H.eq f sf p
    change f p - M * Λ (res f sf.continuous) p = _
    rw [← hc_sph (Λ (res f sf.continuous)) p]
    rw [hc_sph] at this ⊢; linarith
  · refine dens_ind (P := fun q => Λ (q + M • grC q) = grC q) (isClosed_eq (by fun_prop) (by fun_prop)) (fun f sf => ?_) q
    obtain ⟨G, sG, hG⟩ := reso_all (M2 := 2) (by norm_num) sf
    have e1 : ∀ p : S4, grC (res f sf.continuous) p = G p := grC_L sG hG
    have sq : ContDiff ℝ (⊤ : ℕ∞) fun x => f x + M * G x := sf.add (contDiff_const.mul sG)
    have e2 : res f sf.continuous + M • grC (res f sf.continuous) = res _ sq.continuous := by
      ext p; change f p + M * grC (res f sf.continuous) p = f p + M * G p; rw [e1]
    rw [e2]
    ext p
    rw [e1]
    have sE := H.sm sq
    have := sol_bd (M := 2 + M) (by linarith) (f := fun _ => 0) (c := 0) (G := fun x => hc (Λ (res _ sq.continuous)) x + -1 * G x) (c2_of (sE.add (contDiff_const.mul sG))) (fun _ => by simp) (fun p => by
      rw [lap_add (c2_of sE) (c2_of (contDiff_const.mul sG)), lap_smul (c2_of sG)]
      have a := H.eq _ sq p
      have b := hG p
      linarith) p
    rw [zero_div] at this
    have := abs_nonpos_iff.1 this
    rw [hc_sph] at this; linarith

/-- **Existence and uniqueness.** -/
theorem sph_sol {v : C(S4, ℝ)} (v0 : ∀ p, 0 ≤ v p) (J : C(S4, ℝ)) : ∃! G : C(S4, ℝ), G = grC (J - v * G) := by
  set M := ‖v‖ with hM
  have M0 : 0 ≤ M := norm_nonneg v
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 + M) (show (1 : ℝ) < 3 / 2 by norm_num)
  obtain ⟨Λ, H⟩ := reso_pow n (2 + M) (by linarith) (by linarith [show (0:ℝ) ≤ (3 / 2) ^ n by positivity])
  set d : C(S4, ℝ) := M • (1 : C(S4, ℝ)) - v with hd
  have dn : ‖d‖ ≤ M := (ContinuousMap.norm_le _ M0).2 fun p => by
    change ‖M * 1 - v p‖ ≤ M
    have := (le_abs_self _).trans (v.norm_coe_le_norm p)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [v0 p]
  have dm : ∀ G : C(S4, ℝ), d * G = M • G - v * G := fun G => by ext p; change (M * 1 - v p) * G p = M * G p - v p * G p; ring
  have nΛ := H.norm (by linarith)
  have ct : ∀ X : C(S4, ℝ), ‖Λ (d * X)‖ ≤ M / (2 + M) * ‖X‖ := fun X => by
    calc _ ≤ ‖Λ‖ * ‖d * X‖ := Λ.le_opNorm _
      _ ≤ (2 + M)⁻¹ * (M * ‖X‖) := mul_le_mul nΛ ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right dn (norm_nonneg _))) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have q1 : M / (2 + M) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have q0 : 0 ≤ M / (2 + M) := by positivity
  -- the two forms of the equation
  have eqv : ∀ {J G : C(S4, ℝ)}, G = Λ (J + d * G) ↔ G = grC (J - v * G) := fun {J G} => by
    have s : J - v * G = (J + d * G) - M • G := by rw [dm]; abel
    constructor
    · intro h
      have := (reso_id M0 H (J + d * G)).1
      rw [← h] at this
      rw [s]; exact this.symm
    · intro h
      rw [s] at h
      set q := J + d * G
      -- `E = Λ q` solves `E = gr (q - M E)`
      have e1 := (reso_id M0 H q).1
      set X := G - Λ q with hX
      have e2 : X = -(M • grC X) := by
        have : X = grC (q - M • G) - grC (q - M • Λ q) := by rw [← h, e1]
        have e0 : q - M • G - (q - M • Λ q) = -(M • X) := by rw [hX, smul_sub]; abel
        rw [← map_sub, e0, map_neg, map_smul] at this
        exact this
      have e3 := (reso_id M0 H X).2
      have e4 : X + M • grC X = 0 := by nth_rw 1 [e2]; abel
      rw [e4, map_zero] at e3
      rw [← e3, smul_zero, neg_zero] at e2
      exact sub_eq_zero.1 e2
  have con : ContractingWith ⟨M / (2 + M), q0⟩ fun G : C(S4, ℝ) => Λ (J + d * G) := ⟨by exact_mod_cast q1, LipschitzWith.of_dist_le_mul fun G G' => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, add_sub_add_left_eq_sub, ← mul_sub]; exact ct _⟩
  refine ⟨con.fixedPoint, eqv.1 con.fixedPoint_isFixedPt.symm, fun G hG => ?_⟩
  exact con.fixedPoint_unique (eqv.2 hG).symm

/-- **Smooth approximations.** -/
theorem sph_app {v : R5 → ℝ} (sv : ContDiff ℝ (⊤ : ℕ∞) v) {J G : C(S4, ℝ)} (e : G = grC (J - res v sv.continuous * G)) {η : ℝ} (η0 : 0 < η) :
    ∃ G' H' : R5 → ℝ, ContDiff ℝ (⊤ : ℕ∞) G' ∧ ContDiff ℝ (⊤ : ℕ∞) H' ∧ (∀ p : S4, H' p = -sphLap G' p + 2 * G' p + v p * G' p) ∧ (∀ p : S4, |G' p - G p| ≤ η) ∧ ∀ p : S4, |H' p - J p| ≤ η := by
  set vv := res v sv.continuous
  set N := ‖vv‖
  have N0 : 0 ≤ N := norm_nonneg _
  have δ0 : 0 < η / (1 + N) := by positivity
  have m : J - vv * G ∈ smA.topologicalClosure := by rw [smA_top]; trivial
  obtain ⟨_, ⟨w, sw, rfl⟩, dw⟩ := Metric.mem_closure_iff.1 m _ δ0
  obtain ⟨G', sG, hG⟩ := reso_all (M2 := 2) (by norm_num) sw
  have e1 : ∀ p : S4, grC (res w sw.continuous) p = G' p := grC_L sG hG
  rw [dist_eq_norm] at dw
  have g1 : ∀ p : S4, |G' p - G p| ≤ 1 / 2 * (η / (1 + N)) := fun p => by
    have a := (grC (J - vv * G - res w sw.continuous)).norm_coe_le_norm p
    have b : grC (J - vv * G - res w sw.continuous) p = G p - G' p := by
      rw [map_sub, ← e]; change G p - grC (res w sw.continuous) p = _; rw [e1]
    rw [b, Real.norm_eq_abs, abs_sub_comm] at a
    exact a.trans ((grC_norm _).trans (by linarith))
  have le1 : η / (1 + N) ≤ η := div_le_self η0.le (by linarith)
  refine ⟨G', fun x => w x + v x * G' x, sG, sw.add (sv.mul sG), fun p => by dsimp only; rw [hG], fun p => (g1 p).trans (by linarith), fun p => ?_⟩
  have a := ((J - vv * G - res w sw.continuous).norm_coe_le_norm p).trans dw.le
  have a : |J p - v p * G p - w p| ≤ η / (1 + N) := a
  have b : |v p| ≤ N := vv.norm_coe_le_norm p
  have c : |v p * (G' p - G p)| ≤ N * (1 / 2 * (η / (1 + N))) := by rw [abs_mul]; exact mul_le_mul b (g1 p) (abs_nonneg _) N0
  have s : w p + v p * G' p - J p = -(J p - v p * G p - w p) + v p * (G' p - G p) := by ring
  have t : η / (1 + N) + N * (1 / 2 * (η / (1 + N))) ≤ η := by
    have : η / (1 + N) + N * (η / (1 + N)) = η := by field_simp
    have : 0 ≤ N * (η / (1 + N)) := by positivity
    linarith
  dsimp only
  rw [s]
  exact (abs_add_le _ _).trans ((add_le_add (by rw [abs_neg]; exact a) c).trans t)
end RealTime.Soft
