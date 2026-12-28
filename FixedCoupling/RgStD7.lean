import FixedCoupling.RgStD6
/-!
# Package 4, part 15: 4g, the difference `V(φ+ζ) - U(φ)`: one inequality for all field scales
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

section
variable {L N : ℕ} [NeZero L]
local notation "Fd" => st_Fld L N

/-- The difference of a monomial with two fields. -/
theorem stD_dmon2 {h l R : ℝ≥0} (hh : h ≠ 0) (hl : l ≠ 0) (hR : R ≠ 0) (hlh : l ≤ h) {P : ℕ} (hP : 2 ≤ P) {Y : Set (norm_Site 4 (L ^ N))} {x : norm_Site 4 (L ^ N)}
    (hY : stD_near x ⊆ Y) (S : sY_Idx 4) (h1 : S ≠ one) (h4 : S ≠ four) (φ ζ : Fd) {Z : ℝ} (hZ : norm_PhiY l R P Y ζ ≤ Z) :
    ContDiff ℝ ∞ (fun ψ : Fd => (st_mon S (ψ + ζ) x : ℂ) - (st_mon S ψ x : ℂ)) ∧
    norm_T (norm_Phi h R P) (fun ψ : Fd => (st_mon S (ψ + ζ) x : ℂ) - (st_mon S ψ x : ℂ)) φ ≤
      ENNReal.ofReal (2 * ((h : ℝ) * l / R ^ sY_dif S) * ((1 + Z) ^ 2 * (1 + norm_PhiY h R P Y φ))) := by
  have hR' : (0:ℝ) < R := by positivity
  have hh' : (0:ℝ) < h := by positivity
  have hl' : (0:ℝ) < l := by positivity
  have hlh' : (l:ℝ) ≤ h := by exact_mod_cast hlh
  have v0 : 0 ≤ norm_PhiY h R P Y φ := apply_nonneg _ _
  have Z0 : 0 ≤ Z := (apply_nonneg _ _).trans hZ
  set v := norm_PhiY h R P Y φ
  set q1 := stD_q1 S with hq1
  set q2 := stD_q2 S with hq2
  have z1 : ∀ k, |stD_l1 S k x ζ| ≤ l / R ^ q1 * Z := fun k => ((stD_l_Y hl hR hP hY S k ζ).1).trans (mul_le_mul_of_nonneg_left hZ (by positivity))
  have z2 : ∀ k, |stD_l2 S k x ζ| ≤ l / R ^ q2 * Z := fun k => ((stD_l_Y hl hR hP hY S k ζ).2).trans (mul_le_mul_of_nonneg_left hZ (by positivity))
  have e : (fun ψ : Fd => (st_mon S (ψ + ζ) x : ℂ) - (st_mon S ψ x : ℂ)) = fun ψ => ((1/2 : ℝ) : ℂ) *
      ((((stD_l1 S true x ζ : ℝ) : ℂ) * ((stD_l2 S true x ψ + stD_l2 S true x ζ : ℝ) : ℂ) + ((stD_l2 S true x ζ : ℝ) : ℂ) * ((stD_l1 S true x ψ + 0 : ℝ) : ℂ)) +
      (((stD_l1 S false x ζ : ℝ) : ℂ) * ((stD_l2 S false x ψ + stD_l2 S false x ζ : ℝ) : ℂ) + ((stD_l2 S false x ζ : ℝ) : ℂ) * ((stD_l1 S false x ψ + 0 : ℝ) : ℂ))) := by
    funext ψ; rw [stD_mon S h1 h4, stD_mon S h1 h4]; simp only [map_add]; push_cast; ring
  have k1 := fun k => stD_T_lin (norm_Phi h R P) (stD_l1 S k x) (by positivity) (stD_l1_le hh hR hP S k x) 0 φ
  have k2 := fun k => stD_T_lin (norm_Phi h R P) (stD_l2 S k x) (by positivity) (stD_l2_le hh hR hP S k x) (stD_l2 S k x ζ) φ
  set D := (h : ℝ) * l / R ^ sY_dif S with hD
  have hDq : D = (l / R ^ q1) * (h / R ^ q2) ∧ D = (l / R ^ q2) * (h / R ^ q1) := by
    have : (R:ℝ) ^ sY_dif S = R ^ q1 * R ^ q2 := by rw [← pow_add, stD_q]
    rw [hD, this]; constructor <;> field_simp
  have one : ∀ k, ContDiff ℝ ∞ (fun ψ : Fd => ((stD_l1 S k x ζ : ℝ) : ℂ) * ((stD_l2 S k x ψ + stD_l2 S k x ζ : ℝ) : ℂ) + ((stD_l2 S k x ζ : ℝ) : ℂ) * ((stD_l1 S k x ψ + 0 : ℝ) : ℂ)) ∧
      norm_T (norm_Phi h R P) (fun ψ : Fd => ((stD_l1 S k x ζ : ℝ) : ℂ) * ((stD_l2 S k x ψ + stD_l2 S k x ζ : ℝ) : ℂ) + ((stD_l2 S k x ζ : ℝ) : ℂ) * ((stD_l1 S k x ψ + 0 : ℝ) : ℂ)) φ ≤
        ENNReal.ofReal (2 * D * ((1 + Z) ^ 2 * (1 + v))) := fun k => by
    have f1 := (stD_l_Y hh hR hP hY S k φ).1
    have f2 := (stD_l_Y hh hR hP hY S k φ).2
    have b1 : |stD_l1 S k x φ + 0| + h / R ^ q1 ≤ h / R ^ q1 * (1 + v) := by rw [add_zero]; linarith
    have b2 : |stD_l2 S k x φ + stD_l2 S k x ζ| + h / R ^ q2 ≤ h / R ^ q2 * (1 + v + Z) := by
      have a1 := abs_add_le (stD_l2 S k x φ) (stD_l2 S k x ζ)
      have a2 : (l:ℝ) / R ^ q2 * Z ≤ h / R ^ q2 * Z := by gcongr
      linarith [z2 k]
    refine ⟨(contDiff_const.mul (k2 k).1).add (contDiff_const.mul (k1 k).1), ?_⟩
    refine (stD_T_add _ (contDiff_const.mul (k2 k).1) (contDiff_const.mul (k1 k).1) (by positivity) (by positivity)
      (stD_T_cmul _ (k2 k).1 _ ((k2 k).2.trans (ENNReal.ofReal_le_ofReal b2))) (stD_T_cmul _ (k1 k).1 _ ((k1 k).2.trans (ENNReal.ofReal_le_ofReal b1)))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ l / R ^ q1 * Z * (h / R ^ q2 * (1 + v + Z)) + l / R ^ q2 * Z * (h / R ^ q1 * (1 + v)) := by gcongr; exacts [z1 k, z2 k]
      _ = D * (Z * (1 + v + Z)) + D * (Z * (1 + v)) := by nth_rewrite 1 [hDq.1]; rw [hDq.2]; ring
      _ = D * (Z * (2 * (1 + v) + Z)) := by ring
      _ ≤ D * (2 * ((1 + Z) ^ 2 * (1 + v))) := by
        have : 0 ≤ D := by positivity
        refine mul_le_mul_of_nonneg_left ?_ this
        nlinarith [mul_nonneg Z0 v0, mul_nonneg (mul_nonneg Z0 Z0) v0, mul_nonneg Z0 Z0]
      _ = _ := by ring
  rw [e]
  refine ⟨contDiff_const.mul ((one true).1.add (one false).1), ?_⟩
  have D0 : 0 ≤ D := by positivity
  refine (stD_T_cmul _ ((one true).1.add (one false).1) _ (stD_T_add _ (one true).1 (one false).1 (by positivity) (by positivity) (one true).2 (one false).2)).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [Complex.norm_real]; norm_num; ring

/-- The difference of the quartic monomial. -/
theorem stD_dmon4 {h R : ℝ≥0} (hh : h ≠ 0) (P : ℕ) (x : norm_Site 4 (L ^ N)) (φ ζ : Fd) :
    ContDiff ℝ ∞ (fun ψ : Fd => (st_mon four (ψ + ζ) x : ℂ) - (st_mon four ψ x : ℂ)) ∧
    norm_T (norm_Phi h R P) (fun ψ : Fd => (st_mon four (ψ + ζ) x : ℂ) - (st_mon four ψ x : ℂ)) φ ≤
      ENNReal.ofReal (|ζ x| * (4 * (|φ x| + |ζ x| + h) ^ 3)) := by
  set a := |φ x| + |ζ x| + h with ha
  have a0 : 0 ≤ a := by positivity
  have k : ∀ s, |s| ≤ |ζ x| → ContDiff ℝ ∞ (fun ψ : Fd => ((ψ x + s : ℝ) : ℂ)) ∧
      norm_T (norm_Phi h R P) (fun ψ : Fd => ((ψ x + s : ℝ) : ℂ)) φ ≤ ENNReal.ofReal a := fun s hs => by
    have := stD_T_lin (norm_Phi h R P) (stD_P x) (by positivity) (stD_P_le hh P x) s φ
    refine ⟨this.1, this.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have e : stD_P x φ = φ x := rfl
    rw [e, ha]; linarith [abs_add_le (φ x) s]
  obtain ⟨x1, x2⟩ := k 0 (by simp)
  obtain ⟨y1, y2⟩ := k (ζ x) le_rfl
  set X : Fd → ℂ := fun ψ => ((ψ x + 0 : ℝ) : ℂ) with hX
  set W : Fd → ℂ := fun ψ => ((ψ x + ζ x : ℝ) : ℂ) with hW
  have e : (fun ψ : Fd => (st_mon four (ψ + ζ) x : ℂ) - (st_mon four ψ x : ℂ)) =
      fun ψ => (ζ x : ℂ) * (W ψ * W ψ * W ψ + W ψ * W ψ * X ψ + W ψ * X ψ * X ψ + X ψ * X ψ * X ψ) := by
    funext ψ; simp only [hX, hW, st_mon, Pi.add_apply]; push_cast; ring
  have p : ∀ A B C : Fd → ℂ, (ContDiff ℝ ∞ A ∧ norm_T (norm_Phi h R P) A φ ≤ ENNReal.ofReal a) → (ContDiff ℝ ∞ B ∧ norm_T (norm_Phi h R P) B φ ≤ ENNReal.ofReal a) →
      (ContDiff ℝ ∞ C ∧ norm_T (norm_Phi h R P) C φ ≤ ENNReal.ofReal a) →
      ContDiff ℝ ∞ (fun ψ => A ψ * B ψ * C ψ) ∧ norm_T (norm_Phi h R P) (fun ψ => A ψ * B ψ * C ψ) φ ≤ ENNReal.ofReal (a ^ 3) := fun A B C hA hB hC =>
    ⟨(hA.1.mul hB.1).mul hC.1, (stD_T_mul _ (hA.1.mul hB.1) hC.1 (by positivity) (stD_T_mul _ hA.1 hB.1 a0 hA.2 hB.2) hC.2).trans (le_of_eq (by ring_nf))⟩
  have r1 := p W W W ⟨y1, y2⟩ ⟨y1, y2⟩ ⟨y1, y2⟩
  have r2 := p W W X ⟨y1, y2⟩ ⟨y1, y2⟩ ⟨x1, x2⟩
  have r3 := p W X X ⟨y1, y2⟩ ⟨x1, x2⟩ ⟨x1, x2⟩
  have r4 := p X X X ⟨x1, x2⟩ ⟨x1, x2⟩ ⟨x1, x2⟩
  have a3 : 0 ≤ a ^ 3 := by positivity
  have s := stD_T_add _ ((r1.1.add r2.1).add r3.1) r4.1 (by positivity) a3
    (stD_T_add _ (r1.1.add r2.1) r3.1 (by positivity) a3 (stD_T_add _ r1.1 r2.1 a3 a3 r1.2 r2.2) r3.2) r4.2
  have sm := ((r1.1.add r2.1).add r3.1).add r4.1
  rw [e]
  refine ⟨contDiff_const.mul sm, (stD_T_cmul _ sm _ s).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))⟩
  rw [Complex.norm_real, Real.norm_eq_abs]; ring

set_option maxHeartbeats 1000000 in
/-- **The difference `A(φ+ζ) - U(φ)`** on a set of sites, `D = A - U`. -/
theorem stD_dV {h l R : ℝ≥0} (hh : h ≠ 0) (hl : l ≠ 0) (hR : R ≠ 0) (hlh : l ≤ h) {P : ℕ} (hP : 2 ≤ P) {Y : Set (norm_Site 4 (L ^ N))} {s : Finset (norm_Site 4 (L ^ N))}
    (hY : ∀ x ∈ s, stD_near x ⊆ Y) {n : ℝ} (hn : 0 < n) (hs : (s.card : ℝ) ≤ n) {A U : st_Pot L N} {m₄ m₂ d d' : ℝ} (d0 : 0 ≤ d) (d0' : 0 ≤ d') (m0 : 0 ≤ m₄) (m0' : 0 ≤ m₂)
    (hA4 : ∀ x ∈ s, ‖A x four‖ * (n * (h ^ 3 * l)) ≤ m₄) (hA2 : ∀ x ∈ s, ∀ S, S ≠ one → S ≠ four → ‖A x S‖ * (n * (h * l / R ^ sY_dif S)) ≤ m₂)
    (hD1 : ∀ x ∈ s, ‖(A - U) x one‖ * n ≤ d) (hD2 : ∀ x ∈ s, ‖(A - U) x two‖ * (n * h ^ 2) ≤ d) (hD4 : ∀ x ∈ s, ‖(A - U) x four‖ * (n * h ^ 4) ≤ d)
    (hD : ∀ x ∈ s, ∀ S, S ≠ one → S ≠ two → S ≠ four → ‖(A - U) x S‖ * (n * ((h : ℝ) ^ 2 / R ^ sY_dif S)) ≤ d')
    (φ ζ : Fd) {Z : ℝ} (hZ : norm_PhiY l R P Y ζ ≤ Z) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {p : ℝ} (hp : n + ∑ x ∈ s, ((φ + t • ζ) x / h) ^ 4 ≤ n * p) :
    norm_T (norm_Phi h R P) (fun ψ => st_VX A s (ψ + ζ) - st_VX U s ψ) φ ≤
      ENNReal.ofReal ((1 + Z) ^ 4 * p * (256 * m₄ + 24 * d) + 54 * m₂ * ((1 + Z) ^ 2 * (1 + norm_PhiY h R P Y φ)) + 24 * d' * (1 + norm_PhiY h R P Y φ) ^ 2) := by
  have hR' : (0:ℝ) < R := by positivity
  have hh' : (0:ℝ) < h := by positivity
  have hl' : (0:ℝ) < l := by positivity
  have hlh' : (l:ℝ) ≤ h := by exact_mod_cast hlh
  have v0 : 0 ≤ norm_PhiY h R P Y φ := apply_nonneg _ _
  have Z0 : 0 ≤ Z := (apply_nonneg _ _).trans hZ
  set v := norm_PhiY h R P Y φ with hv
  set u : norm_Site 4 (L ^ N) → ℝ := fun x => |(φ + t • ζ) x / h| with hu
  have u0 : ∀ x, 0 ≤ u x := fun x => abs_nonneg _
  have z : ∀ x ∈ s, |ζ x| ≤ l * Z := fun x hx => by
    have := (stD_l_Y hl hR hP (hY x hx) two true ζ).1
    simp only [stD_l1, stD_q1, pow_zero, div_one] at this
    exact this.trans (mul_le_mul_of_nonneg_left hZ hl'.le)
  have f : ∀ x ∈ s, |φ x| + |ζ x| + h ≤ 2 * h * ((1 + Z) * (1 + u x)) ∧ |φ x| + h ≤ h * ((1 + Z) * (1 + u x)) := fun x hx => by
    have a1 : φ x = (φ + t • ζ) x - t * ζ x := by simp
    have a2 : |φ x| ≤ h * u x + |ζ x| := by
      have b1 : h * u x = |(φ + t • ζ) x| := by simp only [hu]; rw [abs_div, abs_of_pos hh']; field_simp
      rw [b1]
      calc |φ x| ≤ |(φ + t • ζ) x| + |t * ζ x| := by rw [a1]; exact abs_sub _ _
        _ ≤ _ := by rw [abs_mul, abs_of_nonneg t0]; gcongr; exact mul_le_of_le_one_left (abs_nonneg _) t1
    have a3 : |ζ x| ≤ h * Z := (z x hx).trans (by gcongr)
    have a4 : 0 ≤ h * (Z * u x) := by have := u0 x; positivity
    have a5 : 0 ≤ h * u x := by have := u0 x; positivity
    constructor <;> nlinarith
  -- the sum of the fourth powers
  set w : norm_Site 4 (L ^ N) → ℝ := fun x => (1 + Z) ^ 4 * (1 + u x) ^ 4 with hw
  have w0 : ∀ x, 0 ≤ w x := fun x => by have := u0 x; positivity
  have sw : ∑ x ∈ s, w x ≤ 8 * n * ((1 + Z) ^ 4 * p) := by
    have : ∀ x, (1 + u x) ^ 4 ≤ 8 * (1 + ((φ + t • ζ) x / h) ^ 4) := fun x => by
      have e : ((φ + t • ζ) x / h) ^ 4 = u x ^ 4 := by simp only [hu]; rw [← abs_pow, abs_of_nonneg (by positivity)]
      rw [e]
      have h1 : (1 + u x) ^ 2 ≤ 2 * (1 + u x ^ 2) := by nlinarith [sq_nonneg (1 - u x)]
      have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      nlinarith [sq_nonneg (1 - u x ^ 2)]
    calc _ = (1 + Z) ^ 4 * ∑ x ∈ s, (1 + u x) ^ 4 := by rw [mul_sum]
      _ ≤ (1 + Z) ^ 4 * ∑ x ∈ s, 8 * (1 + ((φ + t • ζ) x / h) ^ 4) := by gcongr with x; exact this x
      _ = (1 + Z) ^ 4 * (8 * (s.card + ∑ x ∈ s, ((φ + t • ζ) x / h) ^ 4)) := by rw [← mul_sum, sum_add_distrib]; simp
      _ ≤ (1 + Z) ^ 4 * (8 * (n * p)) := by gcongr; linarith
      _ = _ := by ring
  -- the differences
  set q : norm_Site 4 (L ^ N) → ℝ := fun x => 32 * (m₄ / n) * w x with hq
  set r : ℝ := 2 * (m₂ / n) * ((1 + Z) ^ 2 * (1 + v)) with hr
  have q0 : ∀ x, 0 ≤ q x := fun x => by have := w0 x; positivity
  have r0 : 0 ≤ r := by positivity
  have TS : ∀ x ∈ s, ∀ S, ContDiff ℝ ∞ (fun ψ : Fd => A x S * ((st_mon S (ψ + ζ) x : ℂ) - (st_mon S ψ x : ℂ))) ∧
      norm_T (norm_Phi h R P) (fun ψ : Fd => A x S * ((st_mon S (ψ + ζ) x : ℂ) - (st_mon S ψ x : ℂ))) φ ≤ ENNReal.ofReal ((if S = four then q x else 0) + r) := by
    intro x hx S
    by_cases h1 : S = one
    · subst h1
      have : (fun ψ : Fd => A x one * ((st_mon one (ψ + ζ) x : ℂ) - (st_mon one ψ x : ℂ))) = fun _ => 0 := by funext ψ; simp [st_mon]
      rw [this]; exact ⟨contDiff_const, by rw [norm_T_const]; simp⟩
    by_cases h4 : S = four
    · subst h4
      obtain ⟨k1, k2⟩ := stD_dmon4 (R := R) hh P x φ ζ
      refine ⟨contDiff_const.mul k1, (stD_T_cmul _ k1 _ k2).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      rw [ite_eq_left rfl]
      have b1 : ‖A x four‖ * (h ^ 3 * l) ≤ m₄ / n := by rw [le_div_iff₀ hn]; have := hA4 x hx; linarith
      have u1 := u0 x
      set y := (1 + Z) * (1 + u x) with hy
      have y1 : Z ≤ y := by rw [hy]; nlinarith [mul_nonneg Z0 u1]
      have y0 : 0 ≤ y := by positivity
      calc _ ≤ ‖A x four‖ * (l * Z * (4 * (2 * h * y) ^ 3)) := by gcongr; exacts [z x hx, (f x hx).1]
        _ = 32 * (‖A x four‖ * (h ^ 3 * l)) * (Z * y ^ 3) := by ring
        _ ≤ 32 * (m₄ / n) * (y * y ^ 3) := by gcongr
        _ = q x := by simp only [hq, hw, hy]; ring
        _ ≤ _ := by linarith
    · rw [ite_eq_right h4, zero_add]
      obtain ⟨k1, k2⟩ := stD_dmon2 hh hl hR hlh hP (hY x hx) S h1 h4 φ ζ hZ
      refine ⟨contDiff_const.mul k1, (stD_T_cmul _ k1 _ k2).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have b1 : ‖A x S‖ * (h * l / R ^ sY_dif S) ≤ m₂ / n := by rw [le_div_iff₀ hn]; have := hA2 x hx S h1 h4; linarith
      calc _ = 2 * (‖A x S‖ * (h * l / R ^ sY_dif S)) * ((1 + Z) ^ 2 * (1 + v)) := by ring
        _ ≤ _ := by rw [hr]; gcongr
  have T1x : ∀ x ∈ s, ContDiff ℝ ∞ (fun ψ : Fd => ∑ S, A x S * ((st_mon S (ψ + ζ) x : ℂ) - (st_mon S ψ x : ℂ))) ∧
      norm_T (norm_Phi h R P) (fun ψ : Fd => ∑ S, A x S * ((st_mon S (ψ + ζ) x : ℂ) - (st_mon S ψ x : ℂ))) φ ≤ ENNReal.ofReal (q x + 27 * r) := fun x hx => by
    obtain ⟨k1, k2⟩ := stD_T_sum (norm_Phi h R P) univ (fun S _ => (TS x hx S).1) φ
    refine ⟨k1, (k2.trans (sum_le_sum fun S _ => (TS x hx S).2)).trans (le_of_eq ?_)⟩
    rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => by have := q0 x; positivity), sum_add_distrib, sum_ite_eq']
    have : (univ : Finset (sY_Idx 4)).card = 27 := by decide
    simp [this]
  obtain ⟨S1, T1⟩ := stD_T_sum (norm_Phi h R P) s (fun x hx => (T1x x hx).1) φ
  have T1' := T1.trans (sum_le_sum fun x hx => (T1x x hx).2)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => by have := q0 x; positivity)] at T1'
  -- the potential `D`
  set D := A - U with hDd
  have sV : ∀ x, ContDiff ℝ ∞ (lat_V (D x one) (4 * D x four) (2 * D x two) x 0) := fun x => by
    unfold lat_V
    exact (contDiff_const.add (contDiff_const.mul ((lat_coord_smooth x 0).pow 4))).add (contDiff_const.mul ((lat_coord_smooth x 0).pow 2))
  obtain ⟨S2, T2⟩ := stD_T_sum (norm_Phi h R P) s (fun x _ => sV x) φ
  have T2' : ∑ x ∈ s, norm_T (norm_Phi h R P) (lat_V (D x one) (4 * D x four) (2 * D x two) x 0) φ ≤ ENNReal.ofReal (∑ x ∈ s, 3 * (d / n) * w x) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => by have := w0 x; positivity)]
    refine sum_le_sum fun x hx => (lat_V_norm hh P _ _ _ x 0 φ).trans (ENNReal.ofReal_le_ofReal ?_)
    have u1 := u0 x
    rw [add_zero, norm_mul, norm_mul]
    set y := (1 + Z) * (1 + u x) with hy
    have y1 : 1 ≤ y := by rw [hy]; nlinarith [mul_nonneg Z0 u1]
    have b1 : ‖D x one‖ ≤ d / n := by rw [le_div_iff₀ hn]; exact hD1 x hx
    have b2 : ‖D x two‖ * h ^ 2 ≤ d / n := by rw [le_div_iff₀ hn]; have := hD2 x hx; linarith
    have b4 : ‖D x four‖ * h ^ 4 ≤ d / n := by rw [le_div_iff₀ hn]; have := hD4 x hx; linarith
    have dn : 0 ≤ d / n := by positivity
    have f2 := (f x hx).2
    have n4 : ‖(4:ℂ)‖ = 4 := by norm_num
    have n2 : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [n4, n2]
    calc _ ≤ ‖D x one‖ + 4 * ‖D x four‖ / 4 * (h * y) ^ 4 + 2 * ‖D x two‖ / 2 * (h * y) ^ 2 := by gcongr
      _ = ‖D x one‖ * 1 + (‖D x four‖ * h ^ 4) * y ^ 4 + (‖D x two‖ * h ^ 2) * y ^ 2 := by ring
      _ ≤ d / n * y ^ 4 + d / n * y ^ 4 + d / n * y ^ 4 := by
        gcongr
        · exact one_le_pow₀ y1
        · norm_num
      _ = _ := by simp only [hw, hy]; ring
  obtain ⟨S3, T3⟩ := stD_T_Gr (A := D) hh hR hP hY hn hs d0' hD
  have eq : (fun ψ => st_VX A s (ψ + ζ) - st_VX U s ψ) = fun ψ => (∑ x ∈ s, ∑ S, A x S * ((st_mon S (ψ + ζ) x : ℂ) - (st_mon S ψ x : ℂ))) +
      ((∑ x ∈ s, lat_V (D x one) (4 * D x four) (2 * D x two) x 0 ψ) + stD_Gr D s ψ) := by
    funext ψ
    have e1 : (∑ x ∈ s, lat_V (D x one) (4 * D x four) (2 * D x two) x 0 ψ) + stD_Gr D s ψ = st_VX A s ψ - st_VX U s ψ := by
      have : st_VX D s = st_VX A s - st_VX U s := by rw [hDd, st_VX_sub]
      rw [← Pi.sub_apply, ← this, stD_VX_eq]
      simp only [lat_U, lat_V, add_zero]
    rw [e1]
    have e2 : ∀ χ, st_VX A s χ = ∑ x ∈ s, ∑ S, A x S * (st_mon S χ x : ℂ) := fun χ => by simp only [st_VX, Finset.sum_apply]; rfl
    simp only [mul_sub, sum_sub_distrib]
    rw [← e2, ← e2]; ring
  rw [eq]
  have B1 : ∑ x ∈ s, (q x + 27 * r) ≤ (1 + Z) ^ 4 * p * (256 * m₄) + 54 * m₂ * ((1 + Z) ^ 2 * (1 + v)) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    calc _ ≤ 32 * (m₄ / n) * (8 * n * ((1 + Z) ^ 4 * p)) + n * (27 * r) := by gcongr
      _ = _ := by rw [hr]; field_simp; ring
  have B2 : ∑ x ∈ s, 3 * (d / n) * w x ≤ (1 + Z) ^ 4 * p * (24 * d) := by
    rw [← mul_sum]
    calc _ ≤ 3 * (d / n) * (8 * n * ((1 + Z) ^ 4 * p)) := by gcongr
      _ = _ := by field_simp; ring
  have p0 : 0 ≤ n * p := le_trans (add_nonneg hn.le (sum_nonneg fun x _ => by positivity)) hp
  have p0' : 0 ≤ p := nonneg_of_mul_nonneg_right p0 hn
  have c1 : 0 ≤ (1 + Z) ^ 4 * p * (256 * m₄) + 54 * m₂ * ((1 + Z) ^ 2 * (1 + v)) := by positivity
  have c2 : 0 ≤ (1 + Z) ^ 4 * p * (24 * d) := by positivity
  have c3 : 0 ≤ 24 * d' * (1 + v) ^ 2 := by positivity
  refine (stD_T_add _ S1 (S2.add S3) c1 (add_nonneg c2 c3) (T1'.trans (ENNReal.ofReal_le_ofReal B1))
    (stD_T_add _ S2 S3 c2 c3 ((T2.trans T2').trans (ENNReal.ofReal_le_ofReal B2)) (T3 φ))).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring
end
end Rg
