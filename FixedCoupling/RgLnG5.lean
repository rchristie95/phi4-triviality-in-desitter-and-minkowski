import FixedCoupling.RgLnG4
/-!
Package S4a, **Lemma 8** of `laststep.md`, conclusion: the cluster functions `F_Y` of the gas as functions with values in `C(K, ℂ)`, `‖F_Y‖ ≤ 4^{|Y|}`.
-/
open Finset Filter Topology
open scoped ContDiff
local notation "ℝ≥0∞" => ENNReal
namespace Rg

lemma ln_Xi_map {α R R' : Type*} [CommRing R] [CommRing R'] (G : SimpleGraph α) [DecidableEq α] (f : R →+* R') (w : Finset α → R) (V : Finset α) :
    f (ln_Xi G w V) = ln_Xi G (fun Y => f (w Y)) V := by
  simp only [ln_Xi_eq, map_sum, ext, map_prod]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
variable {α : Type*} [LinearOrder α] {G : SimpleGraph α}
variable {D : ℕ} {p : Seminorm ℝ E} {U : Set E} {κ : ℝ} {m : Finset α → E → C(K, ℂ)}

omit [FiniteDimensional ℝ E] [Nonempty K] in
lemma ln_XiE_apply (m : Finset α → E → C(K, ℂ)) (V : Finset α) (χ : E) (k : K) :
    ln_XiE G m V χ k = ln_Xi G (fun Y => m Y χ k) V :=
  ln_Xi_map G (ContinuousMap.evalAlgHom ℂ ℂ k : C(K, ℂ) →ₐ[ℂ] ℂ).toRingHom (fun Y => m Y χ) V

/-- The partition functions do not vanish. -/
theorem ln_Xi_ne (H : ln_Act G D p U κ m) {χ : E} (hχ : χ ∈ U) (k : K) : ∀ (V : Finset α), ln_Xi G (fun Y => m Y χ k) V ≠ 0 := by
  intro V
  induction h : V.card generalizing V with
  | zero => rw [card_eq_zero.1 h, ln_Xi_empty]; exact one_ne_zero
  | succ n ih =>
    obtain ⟨b, hb⟩ : V.Nonempty := card_pos.1 (by omega)
    obtain ⟨a, c, -, -, h1⟩ := ln_ratio H V.card V rfl b hb
    obtain ⟨e1, e2, -, -⟩ := h1 χ hχ
    have h2 := ih (V.erase b) (by rw [card_erase_of_mem hb, h]; rfl)
    have e3 := congrArg (fun f : C(K, ℂ) => f k) e1
    have e4 := congrArg (fun f : C(K, ℂ) => f k) e2
    simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply, ln_XiE_apply] at e3 e4
    rw [e3]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one e4) h2

/-- One logarithm. -/
lemma ln_log_one (H : ln_Act G D p U κ m) {V : Finset α} {b : α} (hb : b ∈ V) : ∃ l : E → C(K, ℂ), ContDiffOn ℝ ∞ l U ∧ ∀ χ ∈ U,
    (∀ k, l χ k = Complex.log (ln_Xi G (fun Y => m Y χ k) V / ln_Xi G (fun Y => m Y χ k) (V.erase b))) ∧ norm_T p l χ ≤ 1 := by
  obtain ⟨a, c, ha, hc, h1⟩ := ln_ratio H V.card V rfl b hb
  have hκ := H.k1; have hκ0 := H.k0
  have hn : ∀ ψ ∈ U, ‖a ψ - 1‖ ≤ κ := fun ψ hψ => by
    have h3 := (norm_enorm_le_T p (fun x => a x - 1) ψ).trans (h1 ψ hψ).2.2.1
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hκ0] at h3
  obtain ⟨h2, h3⟩ := ln_log_comp H.op ha (fun ψ hψ => (h1 ψ hψ).2.1) fun ψ hψ => (hn ψ hψ).trans hκ
  refine ⟨fun x => ln_lg (a x), h2, fun χ hχ => ⟨fun k => ?_, ?_⟩⟩
  · rw [ln_lg_apply ((hn χ hχ).trans_lt (by linarith))]
    congr 1
    have e3 := congrArg (fun f : C(K, ℂ) => f k) (h1 χ hχ).1
    simp only [ContinuousMap.mul_apply, ln_XiE_apply] at e3
    rw [e3, mul_div_cancel_right₀ _ (ln_Xi_ne H hχ k _)]
  · refine (ln_T_log H.op p hχ h2 hc ha (fun ψ hψ => (h1 ψ hψ).2.1) h3 hκ0 (by linarith) (h1 χ hχ).2.2.1
      (ln_lg_norm (by linarith) (hn χ hχ))).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one (by linarith)).2 (by linarith))

lemma ln_T_smul_le {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {χ : E} (hU : IsOpen U) (hχ : χ ∈ U) (T : A →L[ℝ] A) (hT : ∀ f, ‖T f‖ ≤ 1 * ‖f‖)
    {F : E → A} (hF : ContDiffOn ℝ ∞ F U) : norm_T p (fun x => T (F x)) χ ≤ norm_T p F χ := by
  have := ln_T_lin hU p hχ ⊤ (by simp) T zero_le_one (fun f _ => hT f) hF fun _ _ => trivial
  simpa using this

/-- **Lemma 8** of `laststep.md`: the logarithm of the gas and its clusters. -/
theorem ln_gas (H : ln_Act G D p U κ m) : ∃ Φ : Finset α → E → C(K, ℂ), ∀ Y, ContDiffOn ℝ ∞ (Φ Y) U ∧ ∀ χ ∈ U,
    (∀ k, Φ Y χ k = ln_F G (fun Z => m Z χ k) Y) ∧ norm_T p (Φ Y) χ ≤ 4 ^ Y.card := by
  have h1 : ∀ V : Finset α, ∃ l : E → C(K, ℂ), ContDiffOn ℝ ∞ l U ∧ ∀ χ ∈ U, (∀ k, l χ k = ln_L G (fun Z => m Z χ k) V) ∧ norm_T p l χ ≤ V.card := by
    intro V
    have h2 : ∀ b ∈ V, ∃ l : E → C(K, ℂ), ContDiffOn ℝ ∞ l U ∧ ∀ χ ∈ U,
        (∀ k, l χ k = Complex.log (ln_Xi G (fun Y => m Y χ k) (V.filter (· ≤ b)) / ln_Xi G (fun Y => m Y χ k) (V.filter (· < b)))) ∧ norm_T p l χ ≤ 1 := by
      intro b hb
      have e : V.filter (· < b) = (V.filter (· ≤ b)).erase b := by
        ext x; simp only [mem_filter, mem_erase]
        exact ⟨fun h => ⟨h.2.ne, h.1, h.2.le⟩, fun h => ⟨h.2.1, lt_of_le_of_ne h.2.2 h.1⟩⟩
      rw [e]
      exact ln_log_one H (mem_filter.2 ⟨hb, le_rfl⟩)
    choose! l l1 l2 using h2
    refine ⟨fun x => ∑ b ∈ V, l b x, ContDiffOn.sum fun b hb => l1 b hb, fun χ hχ => ⟨fun k => ?_, ?_⟩⟩
    · rw [ContinuousMap.sum_apply, ln_L]
      exact sum_congr rfl fun b hb => (l2 b hb χ hχ).1 k
    · refine (ln_T_sum H.op p hχ V fun b hb => l1 b hb).trans ((sum_le_card_nsmul _ _ 1 fun b hb => (l2 b hb χ hχ).2).trans ?_)
      simp
  choose l l1 l2 using h1
  have hsg : ∀ (V Y : Finset α), ∃ T : C(K, ℂ) →L[ℝ] C(K, ℂ), (∀ f k, T f k = (-1 : ℂ) ^ (Y \ V).card * f k) ∧ ∀ f, ‖T f‖ ≤ 1 * ‖f‖ := by
    intro V Y
    refine ⟨((-1 : ℝ) ^ (Y \ V).card) • ContinuousLinearMap.id ℝ _, fun f k => ?_, fun f => ?_⟩
    · change ((-1 : ℝ) ^ (Y \ V).card) • f k = _
      rw [Complex.real_smul]; push_cast; rfl
    · change ‖((-1 : ℝ) ^ (Y \ V).card) • f‖ ≤ _
      rw [norm_smul]; simp
  choose T T1 T2 using hsg
  refine ⟨fun Y x => ∑ V ∈ Y.powerset, T V Y (l V x), fun Y => ⟨ContDiffOn.sum fun V _ => (T V Y).contDiff.comp_contDiffOn (l1 V), fun χ hχ => ⟨fun k => ?_, ?_⟩⟩⟩
  · rw [ContinuousMap.sum_apply, ln_F]
    exact sum_congr rfl fun V _ => by rw [T1, (l2 V χ hχ).1 k]
  · refine (ln_T_sum H.op p hχ _ fun V _ => (T V Y).contDiff.comp_contDiffOn (l1 V)).trans ?_
    refine (sum_le_card_nsmul _ _ (Y.card : ℝ≥0∞) fun V hV => (ln_T_smul_le H.op hχ (T V Y) (T2 V Y) (l1 V)).trans ((l2 V χ hχ).2.trans ?_)).trans ?_
    · exact_mod_cast card_le_card (mem_powerset.1 hV)
    · rw [card_powerset, nsmul_eq_mul]
      have h3 : 2 ^ Y.card * Y.card ≤ 4 ^ Y.card := by
        rw [show 4 = 2 * 2 from rfl, mul_pow]
        exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      exact_mod_cast h3
end Rg
