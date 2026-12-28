import FixedCoupling.RgSmcC62
/-!
# The other modes, part C63: the modes of mean zero have bounded moments
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

lemma smc_yo1 {η x : ℝ} (η0 : 0 < η) (i : ℕ) : x ^ (2 * i) ≤ η * x ^ (2 * (i + 1)) + (1 / η) ^ i := by
  have e1 : x ^ (2 * i) = (x ^ 2) ^ i := pow_mul _ _ _
  have e2 : x ^ (2 * (i + 1)) = (x ^ 2) ^ i * x ^ 2 := by rw [pow_mul, pow_succ]
  have x0 := sq_nonneg x
  rw [e1, e2]
  have p := pow_nonneg x0 i
  rcases le_total (1 / η) (x ^ 2) with h | h
  · rw [div_le_iff₀ η0] at h
    have : 0 ≤ (1 / η) ^ i := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h p]
  · have := pow_le_pow_left₀ x0 h i
    have : 0 ≤ η * ((x ^ 2) ^ i * x ^ 2) := by positivity
    linarith
lemma smc_yo2 {η x w : ℝ} (η0 : 0 < η) (i : ℕ) : |x ^ (2 * i + 1) * w| ≤ η * x ^ (2 * (i + 1)) + (1 / η) ^ (2 * i + 1) * w ^ (2 * (i + 1)) := by
  have ev : ∀ y : ℝ, y ^ (2 * (i + 1)) = |y| ^ (2 * i + 1) * |y| := fun y => by rw [← pow_succ, show 2 * i + 1 + 1 = 2 * (i + 1) by ring]; exact (Even.pow_abs ⟨i + 1, two_mul _⟩ _).symm
  rw [ev x, ev w, abs_mul, abs_pow]
  have x0 := abs_nonneg x; have w0 := abs_nonneg w
  rcases le_total |w| (η * |x|) with h | h
  · have : 0 ≤ (1 / η) ^ (2 * i + 1) * (|w| ^ (2 * i + 1) * |w|) := by positivity
    calc _ ≤ |x| ^ (2 * i + 1) * (η * |x|) := by gcongr
      _ = η * (|x| ^ (2 * i + 1) * |x|) := by ring
      _ ≤ _ := by linarith
  · have h1 : |x| ≤ 1 / η * |w| := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ η0]; linarith
    have : 0 ≤ η * (|x| ^ (2 * i + 1) * |x|) := by positivity
    calc _ ≤ (1 / η * |w|) ^ (2 * i + 1) * |w| := by gcongr
      _ = (1 / η) ^ (2 * i + 1) * (|w| ^ (2 * i + 1) * |w|) := by rw [mul_pow]; ring
      _ ≤ _ := by linarith

theorem smc_boot (B : sm_Base F) (D : sm_Dict F) (HLP : sm_LPex F) {K : ℝ} (K0 : 0 < K) (H : smc_HK F K) {G h0 : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (e : ∀ p : S4, h0 p = -sphLap G p) (hh : ContDiff ℝ (⊤ : ℕ∞) h0) (i : ℕ) :
    ∃ M : ℝ, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → 1 ≤ F.S a t → smc_E F a t i (fun z => a ^ 3 * smc_w3 F h0 a z) ≤ M := by
  obtain ⟨Ch, Ch0, hh0⟩ := smc_w3b (F := F) hh.continuous
  obtain ⟨Cg, Cg0, hg0⟩ := smc_w3b (F := F) hG.continuous
  obtain ⟨CI, CI0, hI⟩ := smc_Ibd B hG.continuous Ch0
  obtain ⟨⟨Cm, hm⟩, _⟩ := smc_mss B D K0 H.2.2.2.2.2.2.2.2
  obtain ⟨k, hA⟩ := smb_at_ev B D
  obtain ⟨W, hW⟩ := smc_ES B D i Cg (4 * Cm)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (2 * i + 1) * CI + 1 := ⟨_, rfl⟩
  have q1 : 0 < q := by rw [hq]; positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (8 * q) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  refine ⟨1 + 2 * (q * (1 / η) ^ i + (1 / η) ^ (2 * i + 1) * W + 1), ?_⟩
  filter_upwards [hm, hA, hI, hW, smc_mas B D HLP K0 H hG (κ := 2) (h0 := h0) (fun p => by rw [e p]; ring) hh.continuous Ch0 i (2 * i + 1) le_rfl (show (0 : ℝ) < 1 / 8 by norm_num)] with a hm hA hI hW hM t ht S1
  have A := hA t ht.1
  have := A.pr
  have h := hM t ht (smc_w3 F h0 a) fun y => (hh0 a y).1
  have m := hm t ht S1
  have hII := hI (smc_w3 F h0 a) fun y => (hh0 a y).1
  set θ := 2 * F.tau a t - 2 with hθ
  have w1 := hW t ht.1 |θ| (fun y => θ * smc_w3 F G a y) (abs_nonneg _) (fun y => by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hg0 a y).1 (abs_nonneg _)) (by
    rw [sq_abs, hθ]; calc _ = 4 * ((1 - F.tau a t) ^ 2 * (1 + F.S a t)) := by ring
      _ ≤ _ := by linarith)
  set X := F.lin a (smc_w3 F h0 a) with hX
  set Y := F.lin a (smc_w3 F G a) with hY
  have pX : smc_Po X := smc_PoL _
  have pY : smc_Po Y := smc_PoL _
  have eE : smc_E F a t i (fun z => a ^ 3 * smc_w3 F h0 a z) = 1 + ∫ χ, X χ ^ (2 * (i + 1)) ∂F.law a t := by unfold smc_E; simp only [← smc_linE]; rfl
  have eW : smc_E F a t i (fun z => a ^ 3 * (θ * smc_w3 F G a z)) = 1 + ∫ χ, (θ * Y χ) ^ (2 * (i + 1)) ∂F.law a t := by
    unfold smc_E; congr 1
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    dsimp only; congr 1
    rw [hY, smc_linE, mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [eW] at w1
  rw [eE] at h ⊢
  rw [show 2 * i + 1 - 1 = 2 * i by omega] at h
  have e1 : ∫ χ, X χ ^ (2 * i + 1) * X χ ∂F.law a t = ∫ χ, X χ ^ (2 * (i + 1)) ∂F.law a t := integral_congr_ae (Eventually.of_forall fun χ => by dsimp only; rw [← pow_succ]; congr 1)
  rw [e1] at h
  set U := ∫ χ, X χ ^ (2 * (i + 1)) ∂F.law a t with hU
  have U0 : 0 ≤ U := integral_nonneg fun χ => Even.pow_nonneg ⟨i + 1, two_mul _⟩ _
  have iU := (pX.pow (2 * (i + 1))).int A
  have iV := ((pY.cmul θ).pow (2 * (i + 1))).int A
  have h2 : ∫ χ, X χ ^ (2 * i) ∂F.law a t ≤ η * U + (1 / η) ^ i := by
    refine (integral_mono ((pX.pow _).int A) ((iU.const_mul η).add (integrable_const ((1 / η) ^ i))) fun χ => smc_yo1 η0 i).trans (le_of_eq ?_)
    have : ∫ χ, (η * X χ ^ (2 * (i + 1)) + (1 / η) ^ i) ∂F.law a t = η * U + (1 / η) ^ i := by
      rw [integral_add (iU.const_mul η) (integrable_const _), integral_const_mul]; simp only [integral_const, probReal_univ, one_smul]; rw [hU]
    exact this
  have h20 : 0 ≤ ∫ χ, X χ ^ (2 * i) ∂F.law a t := integral_nonneg fun χ => Even.pow_nonneg ⟨i, two_mul _⟩ _
  have h3 : |θ * ∫ χ, X χ ^ (2 * i + 1) * Y χ ∂F.law a t| ≤ η * U + (1 / η) ^ (2 * i + 1) * W := by
    rw [← integral_const_mul]
    have e3 : ∀ χ, θ * (X χ ^ (2 * i + 1) * Y χ) = X χ ^ (2 * i + 1) * (θ * Y χ) := fun χ => by ring
    simp only [e3]
    refine abs_integral_le_integral_abs.trans ((integral_mono (((pX.pow _).mul (pY.cmul θ)).abs.int A) ((iU.const_mul η).add (iV.const_mul ((1 / η) ^ (2 * i + 1)))) fun χ => smc_yo2 η0 i).trans ?_)
    have : ∫ χ, (η * X χ ^ (2 * (i + 1)) + (1 / η) ^ (2 * i + 1) * (θ * Y χ) ^ (2 * (i + 1))) ∂F.law a t = η * U + (1 / η) ^ (2 * i + 1) * ∫ χ, (θ * Y χ) ^ (2 * (i + 1)) ∂F.law a t := by
      rw [integral_add (iU.const_mul η) (iV.const_mul _), integral_const_mul, integral_const_mul]
    refine (le_of_eq this).trans ?_
    have : 0 ≤ (1 / η) ^ (2 * i + 1) := by positivity
    have := mul_le_mul_of_nonneg_left (by linarith : ∫ χ, (θ * Y χ) ^ (2 * (i + 1)) ∂F.law a t ≤ W) this
    linarith
  set I0 := F.I a fun y => smc_w3 F h0 a y * (F.Om a y * G (stereo (bx_torY a y)))
  have h4 : |((2 * i + 1 : ℕ) : ℝ) * I0 * ∫ χ, X χ ^ (2 * i) ∂F.law a t| ≤ q * (η * U + (1 / η) ^ i) := by
    rw [abs_mul, abs_mul, abs_of_nonneg h20, Nat.abs_cast]
    refine mul_le_mul ?_ h2 h20 q1.le
    push_cast; rw [hq]; nlinarith [mul_le_mul_of_nonneg_left hII (by positivity : (0 : ℝ) ≤ 2 * i + 1)]
  have qη : q * η = 1 / 8 := by rw [hη]; field_simp
  have ηs : η ≤ 1 / 8 := by rw [← qη]; have : 1 ≤ q := by rw [hq]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * i + 1) CI0]
                            nlinarith
  have h5 : q * (η * U + (1 / η) ^ i) = 1 / 8 * U + q * (1 / η) ^ i := by rw [mul_add, ← mul_assoc, qη]
  rw [h5] at h4
  have h6 : η * U ≤ 1 / 8 * U := mul_le_mul_of_nonneg_right ηs U0
  rw [abs_le] at h h3 h4
  have W1 : 0 ≤ W := by
    have : 0 ≤ ∫ χ, (θ * Y χ) ^ (2 * (i + 1)) ∂F.law a t := integral_nonneg fun χ => Even.pow_nonneg ⟨i + 1, two_mul _⟩ _
    linarith
  have p1 : 0 ≤ q * (1 / η) ^ i := by positivity
  have p2 : 0 ≤ (1 / η) ^ (2 * i + 1) * W := by positivity
  linarith [h.1, h.2, h3.1, h3.2, h4.1, h4.2]
end Rg
