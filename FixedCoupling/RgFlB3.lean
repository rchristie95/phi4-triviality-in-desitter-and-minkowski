import FixedCoupling.RgFlB1
import FixedCoupling.RgFlB2
/-!
# Package F8, end: `fl_Lump` for the actual lump

`flB_lump`, `flB_lump_size`, `flB_radial`, `flB_ex`. See `RgFlB2`.
-/
open Finset
namespace Rg

/-- The data of the lump: the cut `U` near the faces, the added mass `m`, the constant `d₀`. `P` is the side of the torus, `ρ` the radius outside of
which the mass is added. `C` bounds everything. -/
structure flB_Data {n : ℕ} (s ρ P C q d₀ : ℝ) (U m : (Fin 4 → ZMod n) → ℝ) : Prop where
  q0 : 0 ≤ q
  q1 : q ≤ C
  U0 : ∀ x, 0 ≤ U x
  U1 : ∀ x, U x ≤ 1
  Ul : ∀ x y, |U y - U x| ≤ C * (s * cov_len (y - x))
  m0 : ∀ x, 0 ≤ m x
  m1 : ∀ x, m x ≤ C * (ρ ^ 2)⁻¹
  mr : ∀ x, flB_r s x < ρ → m x = 0
  ml : ∀ x y, |m y - m x| ≤ C * (ρ ^ 3)⁻¹ * (s * cov_len (y - x))
  d1 : |d₀| ≤ C * (P ^ 2)⁻¹

/-- The lump in lattice units, `z` stands for `z_*` times the factor of the field normalisation. -/
noncomputable def flB_t {n : ℕ} (s z τ q d₀ : ℝ) (U m : (Fin 4 → ZMod n) → ℝ) (x : Fin 4 → ZMod n) : ℝ :=
  s ^ 2 * z * (-(τ * (q * flB_Om (flB_r s x) * U x)) + m x + d₀)
/-- Its majorant. -/
noncomputable def flB_w {n : ℕ} (s z τ ρ P C : ℝ) (x : Fin 4 → ZMod n) : ℝ := C * (s ^ 2 * z) * flB_om τ ρ P (flB_r s x)

/-- **Package F8: the lump satisfies `fl_Lump`.** `C_ω` depends on `C` and `C_P` only. -/
theorem flB_lump (E : fl_Par) {s z τ ρ P C CP q d₀ : ℝ} {U m : E.Site → ℝ} (hs : 0 < s) (hz : 0 < z) (hτ : 0 ≤ τ) (hρ : 1 ≤ ρ) (hP : 1 ≤ P)
    (hC : 1 ≤ C) (hPρ : P ≤ CP * ρ ^ 3) (hJ : s * (E.L : ℝ) ^ E.J ≤ 1) (D : flB_Data s ρ P C q d₀ U m) :
    fl_Lump E s (21 + C + 16 * CP ^ 2) (flB_t s z τ q d₀ U m) (flB_w s z τ ρ P C) := by
  have hsz : 0 < s ^ 2 * z := by positivity
  have c0 : 0 ≤ CP ^ 2 := sq_nonneg _
  refine ⟨hs, hJ, fun x => mul_pos (by positivity) (flB_om_pos hτ (by linarith) _), fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · have r0 := flB_r_nonneg s x
    have p := (flB_Om_pos (flB_r s x)).le
    have p2 : 0 ≤ (P ^ 2)⁻¹ := by positivity
    rw [flB_t, flB_w, abs_mul, abs_of_pos hsz, mul_comm C, mul_assoc (s ^ 2 * z)]
    refine mul_le_mul_of_nonneg_left ?_ hsz.le
    have a1 : |τ * (q * flB_Om (flB_r s x) * U x)| ≤ C * (τ * flB_Om (flB_r s x)) := by
      rw [abs_of_nonneg (mul_nonneg hτ (mul_nonneg (mul_nonneg D.q0 p) (D.U0 x)))]
      calc _ ≤ τ * (C * flB_Om (flB_r s x) * 1) := by gcongr <;> first | exact D.U0 x | exact D.q1 | exact D.U1 x
        _ = _ := by ring
    have a2 : m x ≤ C * ((ρ ^ 2)⁻¹ * min 1 (flB_r s x / ρ) ^ 4) := by
      rcases lt_or_ge (flB_r s x) ρ with h | h
      · rw [D.mr x h]
        exact mul_nonneg (by linarith) (mul_nonneg (by positivity) (Even.pow_nonneg ⟨2, rfl⟩ _))
      · rw [min_eq_left ((one_le_div (by linarith)).2 h), one_pow, mul_one]; exact D.m1 x
    have a3 := D.d1
    have a4 := abs_add_le (-(τ * (q * flB_Om (flB_r s x) * U x)) + m x) d₀
    have a5 := abs_add_le (-(τ * (q * flB_Om (flB_r s x) * U x))) (m x)
    rw [abs_neg, abs_of_nonneg (D.m0 x)] at a5
    unfold flB_om
    linarith
  · have r0 := flB_r_nonneg s x
    have r0' := flB_r_nonneg s y
    have hd := flB_r_lip hs.le x y
    have hU := D.Ul x y
    have h2 := flB_m_lip hρ hP hPρ (by linarith : 0 ≤ C) r0 hd (D.mr x) (D.mr y) (D.ml x y)
    have h1 := flB_Om_lip r0 r0' hd
    set d := s * (cov_len (y - x) : ℝ)
    have d0 : 0 ≤ d := (abs_nonneg _).trans hd
    set A := flB_Om (flB_r s x)
    set A' := flB_Om (flB_r s y)
    have p : 0 < A := flB_Om_pos _
    set F := (1 + d) ^ 4
    have F1 : 1 ≤ F := one_le_pow₀ (by linarith)
    set B := (ρ ^ 2)⁻¹ * min 1 (flB_r s x / ρ) ^ 4 + (P ^ 2)⁻¹ with hB
    have B0 : 0 ≤ B := add_nonneg (mul_nonneg (by positivity) (Even.pow_nonneg ⟨2, rfl⟩ _)) (by positivity)
    have h3 : |A' * U y - A * U x| ≤ (5 + C) * d * F * A := by
      have e : A' * U y - A * U x = (A' - A) * U y + A * (U y - U x) := by ring
      have q1 : |(A' - A) * U y| ≤ 5 * d * F * A := by
        rw [abs_mul, abs_of_nonneg (D.U0 y)]
        calc _ ≤ 5 * d * F * A * 1 := by gcongr <;> first | exact D.U0 y | exact D.U1 y
          _ = _ := mul_one _
      have q2 : |A * (U y - U x)| ≤ C * d * F * A := by
        rw [abs_mul, abs_of_pos p]
        calc _ ≤ A * (C * d) := by gcongr
          _ = C * d * 1 * A := by ring
          _ ≤ _ := by gcongr
      rw [e]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ 5 * d * F * A + C * d * F * A := add_le_add q1 q2
        _ = _ := by ring
    have e : flB_t s z τ q d₀ U m y - flB_t s z τ q d₀ U m x = s ^ 2 * z * (-(τ * (q * (A' * U y - A * U x))) + (m y - m x)) := by
      simp only [flB_t]; ring
    rw [e, abs_mul, abs_of_pos hsz, flB_w]
    obtain ⟨N, hN⟩ : ∃ N, N = 21 + C + 16 * CP ^ 2 := ⟨_, rfl⟩
    rw [← hN]
    have h4 : |-(τ * (q * (A' * U y - A * U x))) + (m y - m x)| ≤ C * (N * d * F * (τ * A + B)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hτ, abs_of_nonneg D.q0]
      have q1 : τ * (q * |A' * U y - A * U x|) ≤ C * (N * d * F * (τ * A)) := by
        calc _ ≤ τ * (C * ((5 + C) * d * F * A)) := by gcongr; exact D.q1
          _ = C * ((5 + C) * d * F * (τ * A)) := by ring
          _ ≤ _ := by gcongr; linarith
      have q2 : |m y - m x| ≤ C * (N * d * F * B) := by
        calc _ ≤ _ := h2
          _ = C * ((16 + 16 * CP ^ 2) * d * F * B) := by ring
          _ ≤ _ := by gcongr; linarith
      linarith
    calc _ ≤ s ^ 2 * z * (C * (N * d * F * (τ * A + B))) := by gcongr
      _ = _ := by rw [hB]; unfold flB_om; ring
  · have h := flB_om_slow hτ hρ hP hPρ (flB_r_nonneg s x) (flB_r_nonneg s y) (flB_r_lip hs.le x y)
    have p := (flB_om_pos (ρ := ρ) hτ (by linarith : 0 < P) (flB_r s x)).le
    have d0 : 0 ≤ s * (cov_len (y - x) : ℝ) := by positivity
    unfold flB_w
    calc _ ≤ C * (s ^ 2 * z) * ((8 + 8 * CP ^ 2) * (1 + s * (cov_len (y - x) : ℝ)) ^ 4 * flB_om τ ρ P (flB_r s x)) := by gcongr
      _ ≤ C * (s ^ 2 * z) * ((21 + C + 16 * CP ^ 2) * (1 + s * (cov_len (y - x) : ℝ)) ^ 4 * flB_om τ ρ P (flB_r s x)) := by gcongr <;> linarith
      _ = _ := by ring

/-- **The size at the last scale**, in the form of the hypothesis of `fl_FlowThm`: `z = 1/p_J` up to a bounded factor `k`, the window of `flB_stop`. -/
theorem flB_lump_size (E : fl_Par) (hL : 2 ≤ E.L) {g s z τ ρ P C η p k Tτ : ℝ} (hs : 0 < s) (hη : 0 < η) (hp : 0 < p) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hz : z ≤ k * p⁻¹) (hτ : 0 ≤ τ) (hT : τ ≤ Tτ) (hρ : 1 ≤ ρ) (hP : 1 ≤ P)
    (h1 : g / (s * (E.L : ℝ) ^ E.J) ^ 2 ≤ η) (h2 : η / (2 * (E.L : ℝ) ^ 2) ≤ g / (s * (E.L : ℝ) ^ E.J) ^ 2) (x : E.Site) :
    p * (E.L : ℝ) ^ (2 * E.J) * flB_w s z τ ρ P C x ≤ 2 * (E.L : ℝ) ^ 2 * (C * k * (4 * Tτ + 2)) / η * g := by
  refine flB_size hL hs hη hp (by have := hτ.trans hT; positivity) h1 h2 ?_
  have a := flB_om_le hτ hρ hP (flB_r_nonneg s x)
  have a0 := (flB_om_pos (ρ := ρ) hτ (by linarith : 0 < P) (flB_r s x)).le
  have b : 0 ≤ 4 * Tτ + 2 := by linarith
  unfold flB_w
  calc _ ≤ C * (s ^ 2 * (k * p⁻¹)) * (4 * Tτ + 2) := by gcongr; linarith
    _ = _ := by ring

/-- Functions of `r` that are Lipschitz on `[0,∞)` are Lipschitz on the torus. -/
theorem flB_radial {n : ℕ} [NeZero n] {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) {F : ℝ → ℝ} (hF : ∀ r r', 0 ≤ r → 0 ≤ r' → |F r' - F r| ≤ K * |r' - r|)
    (x y : Fin 4 → ZMod n) : |F (flB_r s y) - F (flB_r s x)| ≤ K * (s * cov_len (y - x)) :=
  (hF _ _ (flB_r_nonneg s x) (flB_r_nonneg s y)).trans (mul_le_mul_of_nonneg_left (flB_r_lip hs x y) hK)

/-- Such data exist: `U = 1` for `r ≤ P/4` and `0` for `r ≥ P/2`; `m = 0` for `r ≤ ρ`, `m ≥ k ρ⁻²/2` for `r ≥ 3ρ/2`, `m = k ρ⁻²` for `r ≥ 2ρ`. -/
theorem flB_ex {n : ℕ} [NeZero n] {s ρ P C q d₀ k : ℝ} (hs : 0 ≤ s) (hρ : 1 ≤ ρ) (hP : 1 ≤ P) (hC : 4 ≤ C) (hq : 0 ≤ q) (hq' : q ≤ C) (hk : 0 ≤ k) (hk' : k ≤ C)
    (hd : |d₀| ≤ C * (P ^ 2)⁻¹) : ∃ U m : (Fin 4 → ZMod n) → ℝ, flB_Data s ρ P C q d₀ U m ∧
      (∀ x, flB_r s x ≤ P / 4 → U x = 1) ∧ (∀ x, P / 2 ≤ flB_r s x → U x = 0) ∧
      (∀ x, 3 / 2 * ρ ≤ flB_r s x → k / 2 * (ρ ^ 2)⁻¹ ≤ m x) ∧ ∀ x, 2 * ρ ≤ flB_r s x → m x = k * (ρ ^ 2)⁻¹ := by
  have ρ0 : 0 < ρ := by linarith
  have P0 : 0 < P := by linarith
  have cl : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  have c0 : ∀ a : ℝ, 0 ≤ max 0 (min 1 a) := fun a => le_max_left _ _
  have c1 : ∀ a : ℝ, max 0 (min 1 a) ≤ 1 := fun a => max_le zero_le_one (min_le_left _ _)
  have cc : ∀ a : ℝ, 1 ≤ a → max 0 (min 1 a) = 1 := fun a h => by rw [min_eq_left h, max_eq_right zero_le_one]
  have cz : ∀ a : ℝ, a ≤ 0 → max 0 (min 1 a) = 0 := fun a h => by rw [min_eq_right (by linarith), max_eq_left h]
  refine ⟨fun x => max 0 (min 1 (2 - 4 * flB_r s x / P)), fun x => k * (ρ ^ 2)⁻¹ * max 0 (min 1 (flB_r s x / ρ - 1)),
    ⟨hq, hq', fun x => c0 _, fun x => c1 _, ?_, fun x => mul_nonneg (by positivity) (c0 _), fun x => ?_, fun x hx => ?_, ?_, hd⟩, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · refine flB_radial hs (by linarith) (F := fun r => max 0 (min 1 (2 - 4 * r / P))) fun r r' _ _ => (cl _ _).trans ?_
    rw [show 2 - 4 * r' / P - (2 - 4 * r / P) = -(4 / P * (r' - r)) by ring, abs_neg, abs_mul, abs_of_pos (by positivity)]
    gcongr
    exact (div_le_self (by norm_num) hP).trans hC
  · calc _ ≤ C * (ρ ^ 2)⁻¹ * 1 := by gcongr; exact c1 _
      _ = _ := mul_one _
  · show k * (ρ ^ 2)⁻¹ * max 0 (min 1 (flB_r s x / ρ - 1)) = 0
    rw [cz _ (by rw [sub_nonpos, div_le_one ρ0]; exact hx.le), mul_zero]
  · refine flB_radial hs (by positivity) (F := fun r => k * (ρ ^ 2)⁻¹ * max 0 (min 1 (r / ρ - 1))) fun r r' _ _ => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ k * (ρ ^ 2)⁻¹)]
    have hcl := cl (r' / ρ - 1) (r / ρ - 1)
    calc _ ≤ k * (ρ ^ 2)⁻¹ * |r' / ρ - 1 - (r / ρ - 1)| := by gcongr
      _ = k * (ρ ^ 3)⁻¹ * |r' - r| := by
        rw [show r' / ρ - 1 - (r / ρ - 1) = ρ⁻¹ * (r' - r) by ring, abs_mul, abs_of_pos (by positivity)]; field_simp
      _ ≤ _ := by gcongr
  · exact cc _ (by rw [le_sub_comm, div_le_iff₀ P0]; linarith)
  · exact cz _ (by rw [sub_nonpos, le_div_iff₀ P0]; linarith)
  · have : 1 / 2 ≤ max 0 (min 1 (flB_r s x / ρ - 1)) := le_max_of_le_right (le_min (by norm_num) (by rw [le_sub_iff_add_le, le_div_iff₀ ρ0]; linarith))
    show _ ≤ k * (ρ ^ 2)⁻¹ * max 0 (min 1 (flB_r s x / ρ - 1))
    calc _ = k * (ρ ^ 2)⁻¹ * (1 / 2) := by ring
      _ ≤ _ := by gcongr
  · show k * (ρ ^ 2)⁻¹ * max 0 (min 1 (flB_r s x / ρ - 1)) = _
    rw [cc _ (by rw [le_sub_iff_add_le, le_div_iff₀ ρ0]; linarith), mul_one]
end Rg
