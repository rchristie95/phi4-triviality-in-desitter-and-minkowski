import FixedCoupling.RgLsB15
/-!
Package S4b (second half), part 22: the polymer parts `QW`, `Q3`, `EY` of `sh_LastStep'` with the density `u⁶ (g²/r² + …)`; monotonicity of `sh_LastStep'` in its constant.
-/
open Finset MeasureTheory
open scoped NNReal
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
namespace Rg

/-- The statement of `lsB_famJ` for one constant. -/
def lsB_FJ (P L : ℕ) [NeZero L] (A : ℝ) : Prop := ∀ (N j : ℕ), j ≤ N → ∀ (U : Set (norm_Site 4 (L ^ N) → ℝ)), IsOpen U → 0 ∈ U →
    ∀ (F : Finset (st_Blk L N j) → (norm_Site 4 (L ^ N) → ℝ) → ℝ) (h b : ℝ), 0 < h → 0 ≤ b → 1 ≤ h * (L:ℝ) ^ j → (∀ Y, ¬ Conn (st_G L N j) Y → F Y = 0) →
    (∀ Y, norm_Dep (F Y) (norm_nbU (st_nb 1) Y)) → (∀ Y, mom_pol 67 (F Y)) → (∀ Y χ, F Y (-χ) = F Y χ) →
    (∀ Y, ∀ χ ∈ U, norm_T (norm_Phi h.toNNReal ((L ^ j : ℕ) : ℝ≥0) P) (F Y) χ ≤ ENNReal.ofReal (b * (1 / 10) ^ (5 * Y.card))) →
    ∀ ω0 : norm_Site 4 (L ^ N) → ℝ, (∀ x, b / (((L:ℝ) ^ j) ^ 4 * h ^ 2) ≤ ω0 x) →
    ∃ k, lsB_Rp P ((L:ℝ) ^ j) ω0 A U (fun χ => ∑ Y, F Y χ) k
/-- The statement of `lsB_fam2` for one constant. -/
def lsB_F2 (P : ℕ) (A : ℝ) : Prop := ∀ (L N j : ℕ) [NeZero L], j ≤ N → ∀ (U : Set (norm_Site 4 (L ^ N) → ℝ)), IsOpen U →
    ∀ (F : Finset (st_Blk L N j) → (norm_Site 4 (L ^ N) → ℝ) → ℝ) (h b : ℝ), 0 < h → 0 ≤ b → (∀ Y, ¬ Conn (st_G L N j) Y → F Y = 0) →
    (∀ Y, norm_Dep (F Y) (norm_nbU (st_nb 1) Y)) → (∀ Y, ContDiffOn ℝ ∞ (F Y) U) →
    (∀ Y, ∀ χ ∈ U, norm_T (norm_Phi h.toNNReal ((L ^ j : ℕ) : ℝ≥0) P) (F Y) χ ≤ ENNReal.ofReal (b * (1 / 10) ^ (5 * Y.card))) →
    ∀ χ ∈ U, ∀ f H, lsB_Sd P ((L:ℝ) ^ j) f H →
      |fderiv ℝ (fun χ => ∑ Y, F Y χ) χ f| ≤ A * (b / (((L:ℝ) ^ j) ^ 4 * h)) * ∑ x, H x ∧
      ∀ f' H', lsB_Sd P ((L:ℝ) ^ j) f' H' → |iteratedFDeriv ℝ 2 (fun χ => ∑ Y, F Y χ) χ ![f, f']| ≤ A * (b / (((L:ℝ) ^ j) ^ 4 * h ^ 2)) * ∑ x, H x * H' x
lemma lsB_FJ_ex (P : ℕ) {L : ℕ} [NeZero L] (hL : 2 ≤ L) : ∃ A : ℝ, 0 < A ∧ lsB_FJ P L A := lsB_famJ P hL
lemma lsB_F2_ex (P : ℕ) : ∃ A : ℝ, 0 < A ∧ lsB_F2 P A := lsB_fam2 P

variable {E : fl_Par} {m : ℕ} {C M g : ℝ} {V₀ V : E.Pot} {K : E.Act E.J} {QW Q3 EY : Finset (E.Blk (E.J + m)) → E.Fld → ℝ}

theorem lsB_LS_mono (H : sh_LastStep' E m C M g V₀ V K QW Q3 EY) {C' : ℝ} (hC : C ≤ C') (g0 : 0 ≤ g) : sh_LastStep' E m C' M g V₀ V K QW Q3 EY :=
  { H with
    bdW := fun Y χ hχ => (H.bdW Y χ hχ).trans (ENNReal.ofReal_le_ofReal (by gcongr))
    bd3 := fun Y χ hχ => (H.bd3 Y χ hχ).trans (ENNReal.ofReal_le_ofReal (by have : 0 ≤ sh_u M g := Real.sqrt_nonneg _; gcongr))
    bdE := fun Y χ hχ => (H.bdE Y χ hχ).trans (ENNReal.ofReal_le_ofReal (by have : 0 ≤ sh_u M g := Real.sqrt_nonneg _; gcongr)) }

section
variable (H : sh_LastStep' E m C M g V₀ V K QW Q3 EY) (C0 : 0 ≤ C) (g0 : 0 < g) (hu : 1 ≤ sh_u M g) (hN : E.J + m ≤ E.N)
include H C0 g0 hu hN

theorem lsB_poly {AJ C3 : ℝ} (hJ : lsB_FJ E.q.P E.L AJ) (C31 : 1 ≤ C3) (hC3 : g * (E.L : ℝ) ^ (4 * m) ≤ C3) {OM : E.Site → ℝ}
    (hOM : ∀ x, sh_u M g ^ 6 * (g ^ 2 / ((E.L : ℝ) ^ E.J) ^ 2) ≤ OM x) :
    (∃ k, lsB_Rp E.q.P (sh_S E m) OM (C * C3 * AJ) (sh_Typ E m M g) (fun χ => ∑ Y, QW Y χ) k) ∧
    ∃ k, lsB_Rp E.q.P (sh_S E m) OM (C * C3 * AJ) (sh_Typ E m M g) (fun χ => ∑ Y, Q3 Y χ) k := by
  have L1 : (1 : ℝ) ≤ E.L := by exact_mod_cast NeZero.pos E.L
  have L0 : (0 : ℝ) < E.L := by linarith
  have hT := sh_Typ_ok E m M g
  set u := sh_u M g with hudef
  set r := (E.L : ℝ) ^ E.J with hr
  have r0 : 0 < r := by positivity
  have hS : (E.L : ℝ) ^ (E.J + m) = r * (E.L : ℝ) ^ m := pow_add _ _ _
  have hSS : sh_S E m = r * (E.L : ℝ) ^ m := hS
  set l := (E.L : ℝ) ^ m with hl
  have l0 : 0 < l := by positivity
  have l1 : 1 ≤ l := one_le_pow₀ L1
  have e4 : (E.L : ℝ) ^ (4 * m) = l ^ 4 := by rw [hl, ← pow_mul, mul_comm]
  have e6 : (E.L : ℝ) ^ (6 * m) = l ^ 6 := by rw [hl, ← pow_mul, mul_comm]
  have u0 : 0 < u := by linarith
  have q0 : 0 ≤ g ^ 2 / r ^ 2 := by positivity
  constructor
  · obtain ⟨k, hk⟩ := hJ E.N (E.J + m) hN _ hT.1 hT.2.2.2 QW (r⁻¹) (C * g ^ 2 * (E.L : ℝ) ^ (4 * m)) (by positivity) (by positivity)
      (by rw [hS, inv_mul_cancel_left₀ r0.ne']; exact l1) (fun Y hY => (H.supp Y hY).1) (fun Y => (H.dep Y).1) (fun Y => (H.poly Y).1) (fun Y χ => ((H.poly Y).2.2 χ).1)
      (fun Y χ hχ => H.bdW Y χ hχ) (fun x => C * C3 * OM x) (fun x => by
        have : C * g ^ 2 * (E.L : ℝ) ^ (4 * m) / (((E.L : ℝ) ^ (E.J + m)) ^ 4 * r⁻¹ ^ 2) = C * 1 * (1 * (g ^ 2 / r ^ 2)) := by rw [hS, e4]; field_simp
        rw [this]
        have h6 : 1 ≤ u ^ 6 := one_le_pow₀ hu
        calc _ ≤ C * C3 * (u ^ 6 * (g ^ 2 / r ^ 2)) := by gcongr
          _ ≤ _ := by gcongr; exact hOM x)
    exact ⟨_, hk.scale (by positivity)⟩
  · obtain ⟨k, hk⟩ := hJ E.N (E.J + m) hN _ hT.1 hT.2.2.2 Q3 (u / sh_S E m) (C * g ^ 3 * (E.L : ℝ) ^ (6 * m) * u ^ 6) (by rw [hSS]; positivity) (by positivity)
      (by rw [hS, hSS, div_mul_cancel₀ _ (by positivity)]; exact hu) (fun Y hY => (H.supp Y hY).2.1) (fun Y => (H.dep Y).2.1) (fun Y => (H.poly Y).2.1) (fun Y χ => ((H.poly Y).2.2 χ).2)
      (fun Y χ hχ => H.bd3 Y χ hχ) (fun x => C * C3 * OM x) (fun x => by
        have : C * g ^ 3 * (E.L : ℝ) ^ (6 * m) * u ^ 6 / (((E.L : ℝ) ^ (E.J + m)) ^ 4 * (u / sh_S E m) ^ 2) = C * (g * l ^ 4) * (u ^ 4 * (g ^ 2 / r ^ 2)) := by rw [hS, hSS, e6]; field_simp
        rw [this, ← e4]
        have h6 : u ^ 4 ≤ u ^ 6 := pow_le_pow_right₀ hu (by norm_num)
        calc _ ≤ C * C3 * (u ^ 6 * (g ^ 2 / r ^ 2)) := by gcongr
          _ ≤ _ := by gcongr; exact hOM x)
    exact ⟨_, hk.scale (by positivity)⟩

theorem lsB_EYb {A2 C' : ℝ} (h2 : lsB_F2 E.q.P A2) (hC' : A2 * C ≤ C') :
    (∀ χ ∈ sh_Typ E m M g, ∀ f H, sh_SmDir E m f H → |fderiv ℝ (sh_EE E m EY) χ f| ≤ C' * sh_u M g ^ 9 * g ^ 3 / (E.L : ℝ) ^ (3 * E.J) * ∑ x, H x) ∧
    (∀ χ ∈ sh_Typ E m M g, ∀ f H f' H', sh_SmDir E m f H → sh_SmDir E m f' H' →
      |iteratedFDeriv ℝ 2 (sh_EE E m EY) χ ![f, f']| ≤ C' * sh_u M g ^ 9 * g ^ 3 / (E.L : ℝ) ^ (2 * E.J) * ∑ x, H x * H' x) := by
  have L1 : (1 : ℝ) ≤ E.L := by exact_mod_cast NeZero.pos E.L
  have L0 : (0 : ℝ) < E.L := by linarith
  have hT := sh_Typ_ok E m M g
  have hB := h2 E.L E.N (E.J + m) hN _ hT.1 EY (((E.L : ℝ) ^ E.J)⁻¹) (C * g ^ 3 * (E.L : ℝ) ^ (4 * m) * sh_u M g ^ 9) (by positivity) (by have := lt_of_lt_of_le one_pos hu; positivity)
    (fun Y hY => (H.supp Y hY).2.2) (fun Y => (H.dep Y).2.2) H.smE (fun Y χ hχ => H.bdE Y χ hχ)
  set u := sh_u M g with hudef
  have u0 : 0 < u := by linarith
  set r := (E.L : ℝ) ^ E.J with hr
  have r0 : 0 < r := by positivity
  have hS : (E.L : ℝ) ^ (E.J + m) = r * (E.L : ℝ) ^ m := pow_add _ _ _
  set l := (E.L : ℝ) ^ m with hl
  have l0 : 0 < l := by positivity
  have e4 : (E.L : ℝ) ^ (4 * m) = l ^ 4 := by rw [hl, ← pow_mul, mul_comm]
  have e2 : (E.L : ℝ) ^ (2 * E.J) = r ^ 2 := by rw [hr, ← pow_mul, mul_comm]
  have e3 : (E.L : ℝ) ^ (3 * E.J) = r ^ 3 := by rw [hr, ← pow_mul, mul_comm]
  constructor
  · intro χ hχ f F hf
    have h := (hB χ hχ f F (lsB_Sd_iff hf)).1
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun x _ => (lsB_Sd_iff hf).nonneg x))
    have : A2 * (C * g ^ 3 * (E.L : ℝ) ^ (4 * m) * u ^ 9 / (((E.L : ℝ) ^ (E.J + m)) ^ 4 * r⁻¹)) = A2 * C * (u ^ 9 * g ^ 3 / r ^ 3) := by rw [hS, e4]; field_simp
    rw [this, e3]
    calc _ ≤ C' * (u ^ 9 * g ^ 3 / r ^ 3) := by gcongr
      _ = _ := by ring
  · intro χ hχ f F f' F' hf hf'
    have h := (hB χ hχ f F (lsB_Sd_iff hf)).2 f' F' (lsB_Sd_iff hf')
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun x _ => mul_nonneg ((lsB_Sd_iff hf).nonneg x) ((lsB_Sd_iff hf').nonneg x)))
    have : A2 * (C * g ^ 3 * (E.L : ℝ) ^ (4 * m) * u ^ 9 / (((E.L : ℝ) ^ (E.J + m)) ^ 4 * r⁻¹ ^ 2)) = A2 * C * (u ^ 9 * g ^ 3 / r ^ 2) := by rw [hS, e4]; field_simp
    rw [this, e2]
    calc _ ≤ C' * (u ^ 9 * g ^ 3 / r ^ 2) := by gcongr
      _ = _ := by ring
end
end Rg
