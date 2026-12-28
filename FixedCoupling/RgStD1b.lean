import FixedCoupling.RgStD1
/-!
# Package 4, part 2: the exponential of a potential on a set of sites, with an explicit exponent (the core of 4c, 4d, 4e, 4i, 4n)
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

section raw
variable {M : ℕ} [NeZero M]
local notation "Fd" => norm_Site 4 M → ℝ

/-- Conditions on the coefficients: `n` is the number of sites of the block. -/
structure stD_Co (b : Finset (norm_Site 4 M)) (h R : ℝ≥0) (P : ℕ) (Y : Set (norm_Site 4 M)) (n c₁ c₂ m γ : ℝ)
    (u g ν : norm_Site 4 M → ℂ) (G : Fd → ℂ) : Prop where
  re : ∀ x ∈ b, c₁ ≤ (g x).re
  im : ∀ x ∈ b, ‖g x‖ ≤ 6 / 5 * (g x).re
  up : ∀ x ∈ b, ‖g x‖ ≤ c₂
  const : ∀ x ∈ b, ‖u x‖ * n ≤ 1
  mass : ∀ x ∈ b, ‖ν x‖ * (n * (h : ℝ) ^ 2) ≤ m
  smooth : ContDiff ℝ ∞ G
  grad : ∀ χ, norm_T (norm_Phi h R P) G χ ≤ ENNReal.ofReal (γ * (1 + norm_PhiY h R P Y χ) ^ 2)

set_option maxHeartbeats 800000 in
/-- **The core lemma**: `‖e^{-((1-t) A(φ) + t A'(φ+ζ))}‖_{T(φ)}` with an explicit exponent. -/
theorem stD_raw {b : Finset (norm_Site 4 M)} {h R : ℝ≥0} {P : ℕ} {Y : Set (norm_Site 4 M)} {n c₁ c₂ m γ : ℝ}
    (hbY : (b : Set (norm_Site 4 M)) ⊆ Y) (hh : h ≠ 0) (hn : 0 < n) (hbn : (b.card : ℝ) ≤ n) (hm0 : 0 ≤ m) (hm : m ≤ 1) (hγ : 0 ≤ γ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {u g ν u' g' ν' : norm_Site 4 M → ℂ} {G G' : Fd → ℂ}
    (hU : stD_Co b h R P Y n c₁ c₂ m γ u g ν G) (hU' : stD_Co b h R P Y n c₁ c₂ m γ u' g' ν' G') (φ ζ : Fd) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    norm_T (norm_Phi h R P) (fun ψ => Complex.exp (-((1 - t : ℝ) * lat_U b u g ν G ψ + (t : ℝ) * lat_U b u' g' ν' G' (ψ + ζ)))) φ
      ≤ ENNReal.ofReal (Real.exp (4 + 1250 * c₂ * n * (h : ℝ) ^ 4 - c₁ / 8 * ∑ x ∈ b, (φ + t • ζ) x ^ 4
        + 2 * m * ((n * (h : ℝ) ^ 2)⁻¹ * ∑ x ∈ b, (φ + t • ζ) x ^ 2) + (2 * m + 6 * γ) * norm_PhiY h R P Y ζ ^ 2
        + 6 * γ * (1 + norm_PhiY h R P Y φ) ^ 2)) := by
  have hh' : (0 : ℝ) < h := by positivity
  set Z := norm_PhiY h R P Y ζ with hZ
  have hZ0 : 0 ≤ Z := apply_nonneg _ _
  have hPB0 : 0 ≤ norm_PhiY h R P Y φ := apply_nonneg _ _
  set PB := 1 + norm_PhiY h R P Y φ with hPB
  set y : Fd := φ + t • ζ with hy
  have hyx : ∀ x, y x = φ x + t * ζ x := fun x => by simp [hy]
  have hsite : ∀ x ∈ b, lat_Ex (norm_Phi h R P) φ
      (fun ψ => ((1 - t : ℝ) : ℂ) * lat_V (u x) (g x) (ν x) x 0 ψ + (t : ℂ) * lat_V (u' x) (g' x) (ν' x) x (ζ x) ψ)
      ((3 / n + 1250 * c₂ * (h : ℝ) ^ 4 + m / n * (2 * Z ^ 2 + 1)) + (- (c₁ / 8 * y x ^ 4) + 2 * m * ((n * (h : ℝ) ^ 2)⁻¹ * y x ^ 2))) := by
    intro x hx
    have E1 : lat_Ex (norm_Phi h R P) φ (lat_V (u x) (g x) (ν x) x 0) _ :=
      ⟨lat_V_smooth _ _ _ _ _, _, by positivity, lat_V_norm hh P _ _ _ x 0 φ, lat_V_exponent _ _ _ (hU.im x hx) x 0 φ⟩
    have E2 : lat_Ex (norm_Phi h R P) φ (lat_V (u' x) (g' x) (ν' x) x (ζ x)) _ :=
      ⟨lat_V_smooth _ _ _ _ _, _, by positivity, lat_V_norm hh P _ _ _ x (ζ x) φ, lat_V_exponent _ _ _ (hU'.im x hx) x (ζ x) φ⟩
    refine ((E1.smul (by linarith : 0 ≤ 1 - t)).add (E2.smul ht0)).mono ?_
    rw [add_zero]
    have hζ : ζ x ^ 2 ≤ (h : ℝ) ^ 2 * Z ^ 2 := by
      have h1 := norm_abs_le_PhiY (R := R) hh P ζ (hbY hx)
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have q2 : (1 - t) * φ x ^ 2 + t * (φ x + ζ x) ^ 2 ≤ y x ^ 2 + (h : ℝ) ^ 2 * Z ^ 2 := by
      have e : (1 - t) * φ x ^ 2 + t * (φ x + ζ x) ^ 2 = y x ^ 2 + t * (1 - t) * ζ x ^ 2 := by rw [hyx]; ring
      have : t * (1 - t) ≤ 1 := by nlinarith
      rw [e]; nlinarith [sq_nonneg (ζ x)]
    have q4 : y x ^ 4 ≤ (1 - t) * φ x ^ 4 + t * (φ x + ζ x) ^ 4 := by
      have := (even_two_mul 2).convexOn_pow (𝕜 := ℝ)
      have h1 := this.2 (Set.mem_univ (φ x)) (Set.mem_univ (φ x + ζ x)) (by linarith : 0 ≤ 1 - t) ht0 (by ring)
      simp only [smul_eq_mul] at h1
      rw [hyx]; norm_num at h1
      convert h1 using 2; ring
    have w0 : 0 ≤ m / (n * (h : ℝ) ^ 2) := by positivity
    have w3 : m / n = m / (n * (h : ℝ) ^ 2) * (h : ℝ) ^ 2 := by field_simp
    have w4 : 2 * m * ((n * (h : ℝ) ^ 2)⁻¹ * y x ^ 2) = m / (n * (h : ℝ) ^ 2) * (2 * y x ^ 2) := by rw [div_eq_mul_inv]; ring
    rw [w4, w3]
    · have key : ∀ (u g ν : norm_Site 4 M → ℂ) (G : Fd → ℂ) (s : ℝ), stD_Co b h R P Y n c₁ c₂ m γ u g ν G →
          3 * ‖u x‖ - 1 / 8 * (g x).re * s ^ 4 + 1250 * ‖g x‖ * (h : ℝ) ^ 4 + ‖ν x‖ * (2 * s ^ 2 + (h : ℝ) ^ 2) ≤
          3 / n - c₁ / 8 * s ^ 4 + 1250 * c₂ * (h : ℝ) ^ 4 + m / (n * (h : ℝ) ^ 2) * (2 * s ^ 2 + (h : ℝ) ^ 2) := by
        intro u g ν G s H
        have a1 : ‖u x‖ ≤ 1 / n := by rw [le_div_iff₀ hn]; exact H.const x hx
        have a2 : ‖ν x‖ ≤ m / (n * (h : ℝ) ^ 2) := by rw [le_div_iff₀ (by positivity)]; exact H.mass x hx
        have a3 := mul_le_mul_of_nonneg_right (H.re x hx) (by positivity : 0 ≤ s ^ 4)
        have a4 := mul_le_mul_of_nonneg_right (H.up x hx) (by positivity : 0 ≤ (h : ℝ) ^ 4)
        have a5 := mul_le_mul_of_nonneg_right a2 (by positivity : 0 ≤ 2 * s ^ 2 + (h : ℝ) ^ 2)
        have a6 : (3 : ℝ) / n = 3 * (1 / n) := by ring
        rw [a6]; linarith
      have k1 := mul_le_mul_of_nonneg_left (key u g ν G (φ x) hU) (by linarith : 0 ≤ 1 - t)
      have k2 := mul_le_mul_of_nonneg_left (key u' g' ν' G' (φ x + ζ x) hU') ht0
      have w1 := mul_le_mul_of_nonneg_left q2 w0
      have w2 := mul_le_mul_of_nonneg_left q4 (by positivity : 0 ≤ c₁ / 8)
      refine (add_le_add k1 k2).trans ?_
      nlinarith
  have hgrad : lat_Ex (norm_Phi h R P) φ (fun ψ => ((1 - t : ℝ) : ℂ) * G ψ + (t : ℂ) * G' (ψ + ζ)) (6 * γ * PB ^ 2 + 6 * γ * Z ^ 2) := by
    have E1 := lat_Ex_of_norm hU.smooth (by positivity) (hU.grad φ)
    have hsh : norm_T (norm_Phi h R P) (fun ψ => G' (ψ + ζ)) φ = norm_T (norm_Phi h R P) G' (φ + ζ) :=
      tsum_congr fun n => by simp only [norm_A, norm_D, iteratedFDeriv_comp_add_right]
    have E2 := lat_Ex_of_norm (F := fun ψ => G' (ψ + ζ)) (by have := hU'.smooth; fun_prop)
      (by have : 0 ≤ norm_PhiY h R P Y (φ + ζ) := apply_nonneg _ _
          positivity) (hsh ▸ hU'.grad (φ + ζ))
    refine ((E1.smul (by linarith : 0 ≤ 1 - t)).add (E2.smul ht0)).mono ?_
    have h1 : norm_PhiY h R P Y (φ + ζ) ≤ norm_PhiY h R P Y φ + Z := map_add_le_add _ _ _
    have h2 : 0 ≤ norm_PhiY h R P Y (φ + ζ) := apply_nonneg _ _
    have h3 : (1 + norm_PhiY h R P Y (φ + ζ)) ^ 2 ≤ 2 * PB ^ 2 + 2 * Z ^ 2 := by
      have : (1 + norm_PhiY h R P Y (φ + ζ)) ^ 2 ≤ (PB + Z) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith [sq_nonneg (PB - Z)]
    have h4 : (1 + norm_PhiY h R P Y φ) ^ 2 ≤ 2 * PB ^ 2 + 2 * Z ^ 2 := by nlinarith [sq_nonneg PB, sq_nonneg Z]
    have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hγ) ht0
    have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hγ) (by linarith : 0 ≤ 1 - t)
    nlinarith
  have hall := ((lat_Ex.sum b hsite).add hgrad).exp
  have hF : (fun ψ : Fd => Complex.exp (-((1 - t : ℝ) * lat_U b u g ν G ψ + (t : ℝ) * lat_U b u' g' ν' G' (ψ + ζ)))) =
      fun ψ => Complex.exp (-(∑ x ∈ b, (((1 - t : ℝ) : ℂ) * lat_V (u x) (g x) (ν x) x 0 ψ + (t : ℂ) * lat_V (u' x) (g' x) (ν' x) x (ζ x) ψ)
        + (((1 - t : ℝ) : ℂ) * G ψ + (t : ℂ) * G' (ψ + ζ)))) := by
    funext ψ
    congr 2
    simp only [lat_U, lat_V, sum_add_distrib, ← mul_sum, add_zero, Pi.add_apply]
    ring
  rw [hF]
  refine hall.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have c1 : (b.card : ℝ) * (3 / n + 1250 * c₂ * (h : ℝ) ^ 4 + m / n * (2 * Z ^ 2 + 1)) ≤ n * (3 / n + 1250 * c₂ * (h : ℝ) ^ 4 + m / n * (2 * Z ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_right hbn (by positivity)
  have c2 : n * (3 / n + 1250 * c₂ * (h : ℝ) ^ 4 + m / n * (2 * Z ^ 2 + 1)) = 3 + 1250 * c₂ * n * (h : ℝ) ^ 4 + m * (2 * Z ^ 2 + 1) := by field_simp
  nlinarith

/-! ### Potentials on a set of sites -/
/-- The part with differences. -/
noncomputable def stD_Gr {L N : ℕ} (A : st_Pot L N) (s : Finset (norm_Site 4 (L ^ N))) : st_Fn L N :=
  fun ψ => ∑ x ∈ s, ∑ S ∈ univ.filter (fun S : sY_Idx 4 => S ≠ one ∧ S ≠ two ∧ S ≠ four), A x S * (st_mon S ψ x : ℂ)

theorem stD_VX_eq {L N : ℕ} (A : st_Pot L N) (s : Finset (norm_Site 4 (L ^ N))) :
    st_VX A s = lat_U s (fun x => A x one) (fun x => 4 * A x four) (fun x => 2 * A x two) (stD_Gr A s) := by
  funext ψ
  simp only [st_VX, Finset.sum_apply, st_Vx, lat_U, stD_Gr, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h : (univ : Finset (sY_Idx 4)) = {one, two, four} ∪ univ.filter (fun S : sY_Idx 4 => S ≠ one ∧ S ≠ two ∧ S ≠ four) := by
    ext S; cases S <;> simp
  have hd : Disjoint ({one, two, four} : Finset (sY_Idx 4)) (univ.filter (fun S : sY_Idx 4 => S ≠ one ∧ S ≠ two ∧ S ≠ four)) := by
    rw [Finset.disjoint_left]; intro S; cases S <;> simp
  conv_lhs => rw [h, sum_union hd]
  congr 1
  rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
  simp only [st_mon]; push_cast; ring
theorem stD_T_sum (p : Seminorm ℝ Fd) {ι : Type*} (s : Finset ι) {F : ι → Fd → ℂ} (h : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) (φ : Fd) :
    ContDiff ℝ ∞ (fun ψ => ∑ i ∈ s, F i ψ) ∧ norm_T p (fun ψ => ∑ i ∈ s, F i ψ) φ ≤ ∑ i ∈ s, norm_T p (F i) φ := by
  classical
  refine ⟨ContDiff.sum h, ?_⟩
  induction s using Finset.induction_on with
  | empty => simp [norm_T_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (norm_T_add_le p (h a (by simp)) (ContDiff.sum fun i hi => h i (by simp [hi])) φ).trans (add_le_add le_rfl (ih fun i hi => h i (by simp [hi])))

theorem stD_T_cmul (p : Seminorm ℝ Fd) {F : Fd → ℂ} (hF : ContDiff ℝ ∞ F) (c : ℂ) {φ : Fd} {a : ℝ} (h : norm_T p F φ ≤ ENNReal.ofReal a) :
    norm_T p (fun ψ => c * F ψ) φ ≤ ENNReal.ofReal (‖c‖ * a) := by
  refine (norm_T_mul_le p contDiff_const hF φ).trans ?_
  rw [norm_T_const, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  exact mul_le_mul_right h _
theorem stD_T_mul (p : Seminorm ℝ Fd) {F G : Fd → ℂ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) {φ : Fd} {a b : ℝ} (ha : 0 ≤ a)
    (h : norm_T p F φ ≤ ENNReal.ofReal a) (h' : norm_T p G φ ≤ ENNReal.ofReal b) :
    norm_T p (fun ψ => F ψ * G ψ) φ ≤ ENNReal.ofReal (a * b) := by
  refine (norm_T_mul_le p hF hG φ).trans ?_
  rw [ENNReal.ofReal_mul ha]; exact mul_le_mul' h h'
theorem stD_T_add (p : Seminorm ℝ Fd) {F G : Fd → ℂ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) {φ : Fd} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : norm_T p F φ ≤ ENNReal.ofReal a) (h' : norm_T p G φ ≤ ENNReal.ofReal b) :
    norm_T p (fun ψ => F ψ + G ψ) φ ≤ ENNReal.ofReal (a + b) := by
  refine (norm_T_add_le p hF hG φ).trans ?_
  rw [ENNReal.ofReal_add ha hb]; exact add_le_add h h'

/-- The monomials with two fields. -/
theorem stD_T_mon {h R : ℝ≥0} (hh : h ≠ 0) (hR : R ≠ 0) {P : ℕ} (hP : 2 ≤ P) {Y : Set (norm_Site 4 M)} {x : norm_Site 4 M} (hY : stD_near x ⊆ Y)
    (S : sY_Idx 4) (h1 : S ≠ one) (h4 : S ≠ four) (φ : Fd) : ContDiff ℝ ∞ (fun ψ : Fd => (st_mon S ψ x : ℂ)) ∧
    norm_T (norm_Phi h R P) (fun ψ : Fd => (st_mon S ψ x : ℂ)) φ ≤ ENNReal.ofReal ((h : ℝ) ^ 2 / R ^ sY_dif S * (1 + norm_PhiY h R P Y φ) ^ 2) := by
  have hR' : (0:ℝ) < R := by positivity
  have hv : 0 ≤ norm_PhiY h R P Y φ := apply_nonneg _ _
  set v := norm_PhiY h R P Y φ
  have e : (fun ψ : Fd => (st_mon S ψ x : ℂ)) = fun ψ => ((1/2 : ℝ) : ℂ) * (((stD_l1 S true x ψ + 0 : ℝ) : ℂ) * ((stD_l2 S true x ψ + 0 : ℝ) : ℂ) +
      ((stD_l1 S false x ψ + 0 : ℝ) : ℂ) * ((stD_l2 S false x ψ + 0 : ℝ) : ℂ)) := by
    funext ψ; rw [stD_mon S h1 h4]; push_cast; ring
  have k1 := fun k => stD_T_lin (norm_Phi h R P) (stD_l1 S k x) (by positivity) (stD_l1_le hh hR hP S k x) 0 φ
  have k2 := fun k => stD_T_lin (norm_Phi h R P) (stD_l2 S k x) (by positivity) (stD_l2_le hh hR hP S k x) 0 φ
  have b1 : ∀ k, norm_T (norm_Phi h R P) (fun ψ : Fd => ((stD_l1 S k x ψ + 0 : ℝ) : ℂ)) φ ≤ ENNReal.ofReal (h / R ^ stD_q1 S * (1 + v)) := fun k => by
    refine (k1 k).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have := (stD_l_Y (P := P) hh hR hP hY S k φ).1
    rw [add_zero]; linarith
  have b2 : ∀ k, norm_T (norm_Phi h R P) (fun ψ : Fd => ((stD_l2 S k x ψ + 0 : ℝ) : ℂ)) φ ≤ ENNReal.ofReal (h / R ^ stD_q2 S * (1 + v)) := fun k => by
    refine (k2 k).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have := (stD_l_Y (P := P) hh hR hP hY S k φ).2
    rw [add_zero]; linarith
  rw [e]
  have s1 := fun k => (k1 k).1.mul (k2 k).1
  refine ⟨contDiff_const.mul ((s1 true).add (s1 false)), ?_⟩
  refine (stD_T_cmul _ ((s1 true).add (s1 false)) _ (stD_T_add _ (s1 true) (s1 false) (by positivity) (by positivity)
    (stD_T_mul _ (k1 true).1 (k2 true).1 (by positivity) (b1 true) (b2 true)) (stD_T_mul _ (k1 false).1 (k2 false).1 (by positivity) (b1 false) (b2 false)))).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [Complex.norm_real, ← stD_q S, pow_add]; norm_num; field_simp; ring

theorem stD_T_Gr {L N : ℕ} [NeZero (L ^ N)] {h R : ℝ≥0} (hh : h ≠ 0) (hR : R ≠ 0) {P : ℕ} (hP : 2 ≤ P) {Y : Set (norm_Site 4 (L ^ N))}
    {s : Finset (norm_Site 4 (L ^ N))} (hY : ∀ x ∈ s, stD_near x ⊆ Y) {A : st_Pot L N} {n m : ℝ} (hn : 0 < n) (hs : (s.card : ℝ) ≤ n) (hm : 0 ≤ m)
    (hA : ∀ x ∈ s, ∀ S, S ≠ one → S ≠ two → S ≠ four → ‖A x S‖ * (n * ((h : ℝ) ^ 2 / R ^ sY_dif S)) ≤ m) :
    ContDiff ℝ ∞ (stD_Gr A s) ∧ ∀ χ, norm_T (norm_Phi h R P) (stD_Gr A s) χ ≤ ENNReal.ofReal (24 * m * (1 + norm_PhiY h R P Y χ) ^ 2) := by
  have hR' : (0:ℝ) < R := by positivity
  have hS : ∀ x ∈ s, ∀ S ∈ univ.filter (fun S : sY_Idx 4 => S ≠ one ∧ S ≠ two ∧ S ≠ four), ContDiff ℝ ∞ (fun ψ : st_Fld L N => A x S * (st_mon S ψ x : ℂ)) := by
    intro x hx S hS; simp only [mem_filter, mem_univ, true_and] at hS
    exact contDiff_const.mul (stD_T_mon hh hR hP (hY x hx) S hS.1 hS.2.2 0).1
  have hx' : ∀ x ∈ s, ContDiff ℝ ∞ (fun ψ : st_Fld L N => ∑ S ∈ univ.filter (fun S : sY_Idx 4 => S ≠ one ∧ S ≠ two ∧ S ≠ four), A x S * (st_mon S ψ x : ℂ)) :=
    fun x hx => ContDiff.sum (hS x hx)
  refine ⟨(stD_T_sum (norm_Phi h R P) s hx' 0).1, fun χ => ?_⟩
  set v := norm_PhiY h R P Y χ
  have hc : (univ.filter (fun S : sY_Idx 4 => S ≠ one ∧ S ≠ two ∧ S ≠ four)).card = 24 := by
    have h : (univ.filter (fun S : sY_Idx 4 => S ≠ one ∧ S ≠ two ∧ S ≠ four)) = univ \ {one, two, four} := by ext S; cases S <;> simp
    rw [h, card_sdiff_of_subset (subset_univ _), card_univ, sY_card]; rfl
  have b1 : ∀ x ∈ s, norm_T (norm_Phi h R P) (fun ψ : st_Fld L N => ∑ S ∈ univ.filter (fun S : sY_Idx 4 => S ≠ one ∧ S ≠ two ∧ S ≠ four),
      A x S * (st_mon S ψ x : ℂ)) χ ≤ ENNReal.ofReal (24 * (m / n * (1 + v) ^ 2)) := by
    intro x hx
    refine (stD_T_sum _ _ (hS x hx) χ).2.trans ((sum_le_card_nsmul _ _ (ENNReal.ofReal (m / n * (1 + v) ^ 2)) fun S hS => ?_).trans ?_)
    · simp only [mem_filter, mem_univ, true_and] at hS
      obtain ⟨u1, u2⟩ := stD_T_mon hh hR hP (hY x hx) S hS.1 hS.2.2 χ
      refine (stD_T_cmul _ u1 _ u2).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [le_div_iff₀ hn]
      have := hA x hx S hS.1 hS.2.1 hS.2.2
      linarith
    · rw [hc, nsmul_eq_mul, ENNReal.ofReal_mul (p := (24:ℝ)) (by norm_num)]; simp
  refine (stD_T_sum _ _ hx' χ).2.trans ((sum_le_card_nsmul _ _ _ b1).trans ?_)
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hs (by positivity)).trans (le_of_eq ?_))
  field_simp
end raw
end Rg
