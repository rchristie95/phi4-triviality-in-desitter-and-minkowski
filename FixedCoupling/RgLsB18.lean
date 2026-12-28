import FixedCoupling.RgLsB17
/-!
Package S4b (second half), part 18: the inequalities between numbers behind Lemma 14 (`lsB_ScOK`). `r ≤ S` are the two scales, `w = pω(x)`,
`D(w) = g²/r² + g w + S² w²`; a quadratic term with `n` differences has a coefficient at most `β_n`: `β₀ = g/S² + g²/r² + w`, `β₁ = g r w`, `β₂ = g`.
-/
open Finset
namespace Rg
noncomputable def lsB_lam (u S r : ℝ) (e : ℕ) : ℝ := u ^ 2 * if e ≤ 4 then S ^ (4 - e) else (r ^ (e - 4))⁻¹
noncomputable def lsB_DD (g S r w : ℝ) : ℝ := g ^ 2 / r ^ 2 + g * w + S ^ 2 * w ^ 2
noncomputable def lsB_be (g S r : ℝ) (n : ℕ) (w : ℝ) : ℝ := if n = 0 then g / S ^ 2 + g ^ 2 / r ^ 2 + w else if n = 1 then g * r * w else g

section
variable {g S r Q w : ℝ} (g0 : 0 < g) (g1 : g ≤ 1) (r1 : 1 ≤ r) (hrS : r ≤ S) (Q1 : 1 ≤ Q) (hQ : g ^ 2 * S ^ 2 ≤ Q * r ^ 2) (w0 : 0 ≤ w)
include g0 r1 hrS w0
lemma lsB_DD_nn : 0 ≤ lsB_DD g S r w := by unfold lsB_DD; positivity
lemma lsB_DD_ge : g ^ 2 / r ^ 2 ≤ lsB_DD g S r w ∧ g * w ≤ lsB_DD g S r w ∧ S ^ 2 * w ^ 2 ≤ lsB_DD g S r w := by
  have h1 : 0 ≤ g ^ 2 / r ^ 2 := by positivity
  have h2 : 0 ≤ g * w := by positivity
  have h3 : 0 ≤ S ^ 2 * w ^ 2 := by positivity
  unfold lsB_DD; exact ⟨by linarith, by linarith, by linarith⟩
lemma lsB_be_nn (n : ℕ) : 0 ≤ lsB_be g S r n w := by
  have : 0 < r := by linarith
  have : 0 < S := by linarith
  unfold lsB_be; split_ifs <;> positivity
lemma lsB_g2 : g ^ 2 ≤ r ^ 2 * lsB_DD g S r w := by
  have h := (lsB_DD_ge g0 r1 hrS w0).1
  have : 0 < r := by linarith
  rw [div_le_iff₀ (by positivity)] at h; linarith
include g1
/-- One quartic coefficient. -/
lemma lsB_sB {n : ℕ} (hn : n ≤ 2) : g * lsB_be g S r n w ≤ 2 * (r ^ n * lsB_DD g S r w) := by
  obtain ⟨d1, d2, d3⟩ := lsB_DD_ge g0 r1 hrS w0
  have r0 : 0 < r := by linarith
  have S0 : 0 < S := by linarith
  have D0 := lsB_DD_nn g0 r1 hrS w0
  have a1 : g * (g / S ^ 2) ≤ g ^ 2 / r ^ 2 := by
    rw [← mul_div_assoc, ← pow_two]; gcongr
  have a2 : g * (g ^ 2 / r ^ 2) ≤ g ^ 2 / r ^ 2 := mul_le_of_le_one_left (by positivity) g1
  have h2 := lsB_g2 g0 r1 hrS w0
  unfold lsB_be
  interval_cases n
  · simp only [ite_true, pow_zero, one_mul]
    have : g * (g / S ^ 2 + g ^ 2 / r ^ 2 + w) = g * (g / S ^ 2) + g * (g ^ 2 / r ^ 2) + g * w := by ring
    have h : lsB_DD g S r w = g ^ 2 / r ^ 2 + g * w + S ^ 2 * w ^ 2 := rfl
    have : 0 ≤ g * w := by positivity
    have : 0 ≤ S ^ 2 * w ^ 2 := by positivity
    linarith
  · simp only [one_ne_zero, ite_false, ite_true, pow_one]
    have : g * (g * r * w) ≤ r * (g * w) := by
      have : g * (g * r * w) = g * (r * (g * w)) := by ring
      rw [this]; exact mul_le_of_le_one_left (by positivity) g1
    have := mul_le_mul_of_nonneg_left d2 r0.le
    nlinarith [mul_nonneg r0.le D0]
  · norm_num; nlinarith [mul_nonneg (sq_nonneg r) D0]
include Q1 hQ
/-- Two quadratic coefficients. -/
lemma lsB_sC {n n' : ℕ} (hn : n ≤ 2) (hn' : n' ≤ n) : lsB_be g S r n w * lsB_be g S r n' w * S ^ 2 ≤ 9 * Q * (S ^ (n + n') * lsB_DD g S r w) := by
  obtain ⟨d1, d2, d3⟩ := lsB_DD_ge g0 r1 hrS w0
  have r0 : 0 < r := by linarith
  have S0 : 0 < S := by linarith
  have S1 : 1 ≤ S := by linarith
  have D0 := lsB_DD_nn g0 r1 hrS w0
  have h2 := lsB_g2 g0 r1 hrS w0
  set D := lsB_DD g S r w with hD
  have QD : D ≤ Q * D := le_mul_of_one_le_left D0 Q1
  have hrS2 : r ^ 2 ≤ S ^ 2 := by gcongr
  have p1 : g ^ 2 / S ^ 2 ≤ D := le_trans (by gcongr) d1
  have p2 : (g ^ 2 / r ^ 2) ^ 2 * S ^ 2 ≤ Q * D := by
    have e : (g ^ 2 / r ^ 2) ^ 2 * S ^ 2 = (g ^ 2 * S ^ 2) / r ^ 2 * (g ^ 2 / r ^ 2) := by field_simp
    rw [e]
    have : (g ^ 2 * S ^ 2) / r ^ 2 ≤ Q := (div_le_iff₀ (by positivity)).2 hQ
    exact mul_le_mul this d1 (by positivity) (by linarith)
  have h22 : g * g * S ^ 2 ≤ 9 * Q * (S ^ 4 * D) := by
    have : g * g ≤ S ^ 2 * D := by nlinarith
    calc g * g * S ^ 2 ≤ S ^ 2 * D * S ^ 2 := by gcongr
      _ = S ^ 4 * D := by ring
      _ ≤ S ^ 4 * (Q * D) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg S0.le 4) (mul_nonneg (by linarith : 0 ≤ Q) D0)]
  have h21 : g * (g * r * w) * S ^ 2 ≤ 9 * Q * (S ^ 3 * D) := by
    have a : g * (g * r * w) ≤ S * D := by
      calc g * (g * r * w) = g * r * (g * w) := by ring
        _ ≤ 1 * S * D := by gcongr
        _ = _ := by ring
    calc _ ≤ S * D * S ^ 2 := by gcongr
      _ = S ^ 3 * D := by ring
      _ ≤ S ^ 3 * (Q * D) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg S0.le 3) (mul_nonneg (by linarith : 0 ≤ Q) D0)]
  have h11 : (g * r * w) * (g * r * w) * S ^ 2 ≤ 9 * Q * (S ^ 2 * D) := by
    have a : (g * r * w) * (g * r * w) ≤ D := by
      calc (g * r * w) * (g * r * w) = g ^ 2 * (r ^ 2 * w ^ 2) := by ring
        _ ≤ 1 ^ 2 * (S ^ 2 * w ^ 2) := by gcongr
        _ ≤ D := by linarith
    calc _ ≤ Q * D * S ^ 2 := mul_le_mul_of_nonneg_right (a.trans QD) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg S0.le 2) (mul_nonneg (by linarith : 0 ≤ Q) D0)]
  have h20 : g * (g / S ^ 2 + g ^ 2 / r ^ 2 + w) * S ^ 2 ≤ 9 * Q * (S ^ 2 * D) := by
    have a := lsB_sB g0 g1 r1 hrS w0 (n := 0) (by omega)
    simp only [lsB_be, ite_true, pow_zero, one_mul] at a
    rw [← hD] at a
    calc _ ≤ 2 * D * S ^ 2 := by gcongr
      _ ≤ 2 * (Q * D) * S ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg S0.le 2) (mul_nonneg (by linarith : 0 ≤ Q) D0)]
  have h10 : (g * r * w) * (g / S ^ 2 + g ^ 2 / r ^ 2 + w) * S ^ 2 ≤ 9 * Q * (S * D) := by
    have a1 : (g * r * w) * (g / S ^ 2) * S ^ 2 ≤ S * (Q * D) := by
      calc _ = g * r * (g * w) := by field_simp
        _ ≤ 1 * S * D := by gcongr
        _ ≤ _ := by rw [one_mul]; gcongr
    have a2 : (g * r * w) * (g ^ 2 / r ^ 2) * S ^ 2 ≤ S * (Q * D) := by
      calc _ = r * ((g ^ 2 * S ^ 2) / r ^ 2) * (g * w) := by ring
        _ ≤ S * Q * D := by
          gcongr
          exact (div_le_iff₀ (by positivity)).2 hQ
        _ = _ := by ring
    have a3 : (g * r * w) * w * S ^ 2 ≤ S * (Q * D) := by
      calc _ = g * r * (S ^ 2 * w ^ 2) := by ring
        _ ≤ 1 * S * D := by gcongr
        _ ≤ _ := by rw [one_mul]; gcongr
    nlinarith
  have h00 : (g / S ^ 2 + g ^ 2 / r ^ 2 + w) * (g / S ^ 2 + g ^ 2 / r ^ 2 + w) * S ^ 2 ≤ 9 * Q * D := by
    have a1 : (g / S ^ 2) ^ 2 * S ^ 2 ≤ Q * D := le_trans (le_of_eq (by field_simp)) (p1.trans QD)
    have a3 : w ^ 2 * S ^ 2 ≤ Q * D := by linarith
    have c : ∀ a b c : ℝ, (a + b + c) * (a + b + c) ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
    refine (mul_le_mul_of_nonneg_right (c _ _ _) (by positivity)).trans ?_
    have p2' := p2; nlinarith
  unfold lsB_be
  interval_cases n <;> interval_cases n' <;> norm_num <;> first | exact h22 | exact h21 | exact h20 | exact h11 | exact h10 | exact h00
lemma lsB_sC2 {n n' : ℕ} (hn : n ≤ 2) (hn' : n' ≤ 2) (h3 : 3 ≤ n + n') : lsB_be g S r n w * lsB_be g S r n' w ≤ r ^ (n + n' - 2) * lsB_DD g S r w := by
  obtain ⟨d1, d2, d3⟩ := lsB_DD_ge g0 r1 hrS w0
  have r0 : 0 < r := by linarith
  have D0 := lsB_DD_nn g0 r1 hrS w0
  have h2 := lsB_g2 g0 r1 hrS w0
  have h21 : g * (g * r * w) ≤ r * lsB_DD g S r w := by
    calc g * (g * r * w) = g * r * (g * w) := by ring
      _ ≤ 1 * r * lsB_DD g S r w := by gcongr
      _ = _ := by ring
  unfold lsB_be
  have h22 : g * g ≤ r ^ 2 * lsB_DD g S r w := by rw [← pow_two]; exact h2
  have h : (n = 1 ∧ n' = 2) ∨ (n = 2 ∧ n' = 1) ∨ (n = 2 ∧ n' = 2) := by omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · norm_num; linarith
  · norm_num; linarith
  · norm_num; linarith

lemma lsB_sL {u : ℝ} {i i' j j' : ℕ} (h : i + j ≤ 2) (h' : i' + j' ≤ 2) :
    lsB_be g S r (i + j) w * lsB_be g S r (i' + j') w * lsB_lam u S r (i + i' + 2) ≤ 9 * Q * (u ^ 2 * (S ^ (j + j') * lsB_DD g S r w)) := by
  have r0 : 0 < r := by linarith
  have S0 : 0 < S := by linarith
  have D0 := lsB_DD_nn g0 r1 hrS w0
  have b0 := lsB_be_nn g0 r1 hrS w0
  set D := lsB_DD g S r w
  set X := lsB_be g S r (i + j) w * lsB_be g S r (i' + j') w with hX
  have X0 : 0 ≤ X := mul_nonneg (b0 _) (b0 _)
  have hsC : X * S ^ 2 ≤ 9 * Q * (S ^ (i + j + (i' + j')) * D) := by
    rcases le_total (i' + j') (i + j) with c | c
    · exact lsB_sC g0 g1 r1 hrS Q1 hQ w0 h c
    · have := lsB_sC g0 g1 r1 hrS Q1 hQ w0 h' c
      rw [hX, mul_comm (lsB_be g S r (i + j) w), add_comm (i + j)]; exact this
  suffices key : X * (if i + i' + 2 ≤ 4 then S ^ (4 - (i + i' + 2)) else (r ^ (i + i' + 2 - 4))⁻¹) ≤ 9 * Q * (S ^ (j + j') * D) by
    unfold lsB_lam
    calc _ = u ^ 2 * (X * (if i + i' + 2 ≤ 4 then S ^ (4 - (i + i' + 2)) else (r ^ (i + i' + 2 - 4))⁻¹)) := by ring
      _ ≤ u ^ 2 * (9 * Q * (S ^ (j + j') * D)) := mul_le_mul_of_nonneg_left key (sq_nonneg u)
      _ = _ := by ring
  split_ifs with c
  · have e1 : S ^ 2 = S ^ (4 - (i + i' + 2)) * S ^ (i + i') := by rw [← pow_add]; congr 1; omega
    have e2 : S ^ (i + j + (i' + j')) = S ^ (j + j') * S ^ (i + i') := by rw [← pow_add]; congr 1; omega
    rw [e1, e2] at hsC
    have : 0 < S ^ (i + i') := by positivity
    refine le_of_mul_le_mul_right ?_ this
    linarith
  · have h3 := lsB_sC2 g0 g1 r1 hrS Q1 hQ w0 h h' (by omega)
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have e : r ^ (i + j + (i' + j') - 2) = r ^ (j + j') * r ^ (i + i' + 2 - 4) := by rw [← pow_add]; congr 1; omega
    rw [e] at h3
    calc X ≤ r ^ (j + j') * r ^ (i + i' + 2 - 4) * D := h3
      _ ≤ S ^ (j + j') * r ^ (i + i' + 2 - 4) * D := by gcongr
      _ = 1 * (S ^ (j + j') * D * r ^ (i + i' + 2 - 4)) := by ring
      _ ≤ 9 * Q * (S ^ (j + j') * D * r ^ (i + i' + 2 - 4)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
end

theorem lsB_ScOK {M : ℕ} [NeZero M] {ι : Type*} {g S r Q u R Kc : ℝ} (g0 : 0 < g) (g1 : g ≤ 1) (r1 : 1 ≤ r) (hrS : r ≤ S) (Q1 : 1 ≤ Q) (hQ : g ^ 2 * S ^ 2 ≤ Q * r ^ 2) (hu : 1 ≤ u)
    (K0 : 0 ≤ Kc) {wt : norm_Site 4 M → ℝ} (w0 : ∀ x, 0 ≤ wt x) {U4 : norm_Site 4 M → ℝ} {q : ι → norm_Site 4 M → ℝ} {a b : ι → List (Fin 4 × Bool)}
    (hab : ∀ τ, (a τ).length + (b τ).length ≤ 2) (h4 : ∀ x, |U4 x| ≤ Kc * g)
    (hq : ∀ τ x y, (cov_len (y - x) : ℝ) ≤ R * S → ∀ z, z = x ∨ z = y → |q τ x| ≤ Kc * lsB_be g S r ((a τ).length + (b τ).length) (wt z) ∧
      |q τ y| ≤ Kc * lsB_be g S r ((a τ).length + (b τ).length) (wt z)) :
    lsB_Sc S u R (9 * Q * Kc ^ 2) (lsB_lam u S r) (fun x => u ^ 6 * lsB_DD g S r (wt x)) U4 q a b := by
  have r0 : 0 < r := by linarith
  have S0 : 0 < S := by linarith
  have u0 : 0 < u := by linarith
  have K2 : Kc ^ 2 ≤ 9 * Q * Kc ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith)
  have hh : ∀ x y, |U4 x * U4 y| ≤ Kc ^ 2 * g ^ 2 := fun x y => by
    rw [abs_mul]
    exact (mul_le_mul (h4 x) (h4 y) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have u26 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ hu (by norm_num)
  have u46 : u ^ 4 ≤ u ^ 6 := pow_le_pow_right₀ hu (by norm_num)
  have D0 := fun z => lsB_DD_nn g0 r1 hrS (w0 z)
  have L2 : lsB_lam u S r 2 = u ^ 2 * S ^ 2 := by simp [lsB_lam]
  have L4 : lsB_lam u S r 4 = u ^ 2 := by simp [lsB_lam]
  have L6 : lsB_lam u S r 6 = u ^ 2 * (r ^ 2)⁻¹ := by simp [lsB_lam]
  have g2 := fun z => (lsB_g2 g0 r1 hrS (w0 z)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0.le hrS 2) (D0 z))
  constructor
  · intro x y _ z _
    rw [L2]
    calc _ ≤ Kc ^ 2 * g ^ 2 * (u ^ 2 * S ^ 2) * u ^ 4 := by gcongr; exact hh x y
      _ ≤ Kc ^ 2 * (S ^ 2 * lsB_DD g S r (wt z)) * (u ^ 2 * S ^ 2) * u ^ 4 := by gcongr; exact g2 z
      _ = Kc ^ 2 * (S ^ 4 * (u ^ 6 * lsB_DD g S r (wt z))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right K2 (by have := D0 z; positivity)
  · intro x y _ z _
    rw [L4]
    calc _ ≤ Kc ^ 2 * g ^ 2 * u ^ 2 * u ^ 2 := by gcongr; exact hh x y
      _ ≤ Kc ^ 2 * (S ^ 2 * lsB_DD g S r (wt z)) * u ^ 2 * u ^ 2 := by gcongr; exact g2 z
      _ = Kc ^ 2 * (S ^ 2 * (u ^ 4 * lsB_DD g S r (wt z))) := by ring
      _ ≤ Kc ^ 2 * (S ^ 2 * (u ^ 6 * lsB_DD g S r (wt z))) := by have := D0 z; gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right K2 (by have := D0 z; positivity)
  · intro x y _ z _
    rw [L6]
    calc _ ≤ Kc ^ 2 * g ^ 2 * (u ^ 2 * (r ^ 2)⁻¹) := by gcongr; exact hh x y
      _ = Kc ^ 2 * (u ^ 2 * (g ^ 2 / r ^ 2)) := by ring
      _ ≤ Kc ^ 2 * (u ^ 6 * lsB_DD g S r (wt z)) := by gcongr; exact (lsB_DD_ge g0 r1 hrS (w0 z)).1
      _ ≤ _ := mul_le_mul_of_nonneg_right K2 (by have := D0 z; positivity)
  · intro τ x y hxy z hz X hX
    set n := (a τ).length + (b τ).length with hn
    have hn2 := hab τ
    have b0 := lsB_be_nn g0 r1 hrS (w0 z) n
    have hXb : |X| ≤ Kc ^ 2 * (g * lsB_be g S r n (wt z)) := by
      obtain ⟨q1, q2⟩ := hq τ x y hxy z hz
      rcases hX with rfl | rfl <;> rw [abs_mul]
      · exact (mul_le_mul (h4 x) q2 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
      · exact (mul_le_mul (h4 y) q1 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have hB := lsB_sB g0 g1 r1 hrS (w0 z) hn2
    have hlow : ∀ i j, i + j = n → |X| * lsB_lam u S r (i + 2) * u ^ 2 ≤ 9 * Q * Kc ^ 2 * (S ^ 2 * S ^ j * (u ^ 6 * lsB_DD g S r (wt z))) := fun i j hij => by
      have e : lsB_lam u S r (i + 2) = u ^ 2 * S ^ (2 - i) := by unfold lsB_lam; rw [ite_eq_left (by omega)]; congr 2; omega
      have e1 : S ^ (2 - i) * S ^ n = S ^ 2 * S ^ j := by rw [← pow_add, ← pow_add]; congr 1; omega
      have hDz := D0 z
      rw [e]
      calc _ ≤ Kc ^ 2 * (2 * (r ^ n * lsB_DD g S r (wt z))) * (u ^ 2 * S ^ (2 - i)) * u ^ 2 := by gcongr; exact hXb.trans (by gcongr)
        _ ≤ Kc ^ 2 * (2 * (S ^ n * lsB_DD g S r (wt z))) * (u ^ 2 * S ^ (2 - i)) * u ^ 2 := by gcongr
        _ = 2 * Kc ^ 2 * ((S ^ (2 - i) * S ^ n) * (u ^ 4 * lsB_DD g S r (wt z))) := by ring
        _ ≤ 2 * Kc ^ 2 * (S ^ 2 * S ^ j * (u ^ 6 * lsB_DD g S r (wt z))) := by rw [e1]; gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    refine ⟨hlow _ _ rfl, hlow _ _ (by omega), ?_⟩
    have e : lsB_lam u S r ((a τ).length + 2 + ((b τ).length + 2)) = u ^ 2 * (r ^ n)⁻¹ := by
      have : (a τ).length + 2 + ((b τ).length + 2) = n + 4 := by omega
      rw [this]; unfold lsB_lam
      split_ifs with c
      · have : n = 0 := by omega
        simp [this]
      · simp
    have hDz := D0 z
    rw [e]
    calc _ ≤ Kc ^ 2 * (2 * (r ^ n * lsB_DD g S r (wt z))) * (u ^ 2 * (r ^ n)⁻¹) := by gcongr; exact hXb.trans (by gcongr)
      _ = 2 * Kc ^ 2 * (u ^ 2 * lsB_DD g S r (wt z)) := by field_simp
      _ ≤ 2 * Kc ^ 2 * (u ^ 6 * lsB_DD g S r (wt z)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  · intro τ τ' x y hxy z hz
    have q1 := (hq τ x y hxy z hz).1
    have q2 := (hq τ' x y hxy z hz).2
    have hn := hab τ
    have hn' := hab τ'
    have b0 := lsB_be_nn g0 r1 hrS (w0 z)
    have hDz := D0 z
    have hX : |q τ x * q τ' y| ≤ Kc ^ 2 * (lsB_be g S r ((a τ).length + (b τ).length) (wt z) * lsB_be g S r ((a τ').length + (b τ').length) (wt z)) := by
      rw [abs_mul]; exact (mul_le_mul q1 q2 (abs_nonneg _) (mul_nonneg K0 (b0 _))).trans (le_of_eq (by ring))
    have main : ∀ i j i' j', i + j = (a τ).length + (b τ).length → i' + j' = (a τ').length + (b τ').length →
        |q τ x * q τ' y| * lsB_lam u S r (i + i' + 2) ≤ 9 * Q * Kc ^ 2 * (S ^ (j + j') * (u ^ 6 * lsB_DD g S r (wt z))) := fun i j i' j' e e' => by
      have hl : 0 ≤ lsB_lam u S r (i + i' + 2) := by unfold lsB_lam; split_ifs <;> positivity
      have h := lsB_sL (u := u) g0 g1 r1 hrS Q1 hQ (w0 z) (i := i) (j := j) (i' := i') (j' := j') (by omega) (by omega)
      rw [e, e'] at h
      calc _ ≤ Kc ^ 2 * (lsB_be g S r ((a τ).length + (b τ).length) (wt z) * lsB_be g S r ((a τ').length + (b τ').length) (wt z)) * lsB_lam u S r (i + i' + 2) := mul_le_mul_of_nonneg_right hX hl
        _ = Kc ^ 2 * (lsB_be g S r ((a τ).length + (b τ).length) (wt z) * lsB_be g S r ((a τ').length + (b τ').length) (wt z) * lsB_lam u S r (i + i' + 2)) := by ring
        _ ≤ Kc ^ 2 * (9 * Q * (u ^ 2 * (S ^ (j + j') * lsB_DD g S r (wt z)))) := by gcongr
        _ ≤ Kc ^ 2 * (9 * Q * (u ^ 6 * (S ^ (j + j') * lsB_DD g S r (wt z)))) := by gcongr
        _ = _ := by ring
    exact ⟨main _ _ _ _ rfl rfl, main _ _ _ _ rfl (add_comm _ _), main _ _ _ _ (add_comm _ _) rfl, main _ _ _ _ (add_comm _ _) (add_comm _ _)⟩
end Rg
