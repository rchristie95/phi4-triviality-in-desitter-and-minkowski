import FixedCoupling.RgStComp
/-!
# Package OWN, part 4: the potential `U(V,K)`: Lipschitz bounds

* `crO_alg`, `crO_abs`: the algebra, for a linear map `Ev` and a bilinear map `P` on any space with a size function.
* `crO_U_lvl`: `‖U - U' - E(V-V')‖ ≤ C (‖ΔK‖ + g ‖ΔV‖)`, and for `R = U(V,K) - U(V,0)`: `‖R - R'‖ ≤ C (‖ΔK‖ + g² ‖ΔV‖)`.
* `crO_W`: the map `U ↦ U - (constant) - γ(U) N`, `γ(U)` the coefficient of `(∇φ)²` at the site 0; its norm is at most 3.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

section abs
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {Ev : M → M} {P : M → M → M}
theorem crO_alg (hE : ∀ (a : ℂ) A B, Ev (a • A + B) = a • Ev A + Ev B) (h1 : ∀ (a : ℂ) A B D, P (a • A + B) D = a • P A D + P B D)
    (h2 : ∀ (a : ℂ) A B D, P D (a • A + B) = a • P D A + P D B) (V V' Q Q' : M) :
    ((Ev (V - Q) - P (V - Q) (V - Q)) - (Ev (V' - Q') - P (V' - Q') (V' - Q')) - Ev (V - V') =
      -(Ev (Q - Q') + (P ((V - V') + -(Q - Q')) (V + -Q) + P (V' + -Q') ((V - V') + -(Q - Q'))))) ∧
    ((Ev (V - Q) - P (V - Q) (V - Q)) - (Ev V - P V V)) - ((Ev (V' - Q') - P (V' - Q') (V' - Q')) - (Ev V' - P V' V')) =
      -Ev (Q - Q') + ((P (V - V') Q + P Q' (V - V')) + ((P V' (Q - Q') + P (Q - Q') V) + (-P (Q - Q') Q + -P Q' (Q - Q')))) := by
  have z0 : Ev 0 = 0 := by have := hE (-1) 0 0; simpa using this
  have z1 : ∀ D, P 0 D = 0 := fun D => by have := h1 (-1) 0 0 D; simpa using this
  have z2 : ∀ D, P D 0 = 0 := fun D => by have := h2 (-1) 0 0 D; simpa using this
  have n0 : ∀ A, Ev (-A) = -Ev A := fun A => by have := hE (-1) A 0; simpa [z0] using this
  have n1 : ∀ A D, P (-A) D = -P A D := fun A D => by have := h1 (-1) A 0 D; simpa [z1] using this
  have n2 : ∀ A D, P D (-A) = -P D A := fun A D => by have := h2 (-1) A 0 D; simpa [z2] using this
  have a0 : ∀ A B, Ev (A + B) = Ev A + Ev B := fun A B => by have := hE 1 A B; simpa using this
  have a1 : ∀ A B D, P (A + B) D = P A D + P B D := fun A B D => by have := h1 1 A B D; simpa using this
  have a2 : ∀ A B D, P D (A + B) = P D A + P D B := fun A B D => by have := h2 1 A B D; simpa using this
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg, n0, n1, n2, a0, a1, a2]
  constructor <;> abel

theorem crO_abs (hE : ∀ (a : ℂ) A B, Ev (a • A + B) = a • Ev A + Ev B) (h1 : ∀ (a : ℂ) A B D, P (a • A + B) D = a • P A D + P B D)
    (h2 : ∀ (a : ℂ) A B D, P D (a • A + B) = a • P D A + P D B) {n : M → ℝ} (n0 : ∀ A, 0 ≤ n A) (na : ∀ A B, n (A + B) ≤ n A + n B)
    (nn : ∀ A, n (-A) = n A) {C : ℝ} (hC : 0 ≤ C) (e : ∀ A, n (Ev A) ≤ C * n A) (p : ∀ A B, n (P A B) ≤ C * n A * n B) {V V' Q Q' : M} {v q d dq : ℝ}
    (b1 : n V ≤ v) (b1' : n V' ≤ v) (b2 : n Q ≤ q) (b2' : n Q' ≤ q) (b3 : n (V - V') ≤ d) (b4 : n (Q - Q') ≤ dq) :
    n ((Ev (V - Q) - P (V - Q) (V - Q)) - (Ev (V' - Q') - P (V' - Q') (V' - Q')) - Ev (V - V')) ≤ C * dq + 2 * C * (d + dq) * (v + q) ∧
    n (((Ev (V - Q) - P (V - Q) (V - Q)) - (Ev V - P V V)) - ((Ev (V' - Q') - P (V' - Q') (V' - Q')) - (Ev V' - P V' V'))) ≤
      C * dq + 2 * C * d * q + 2 * C * v * dq + 2 * C * dq * q := by
  obtain ⟨u1, u2⟩ := crO_alg hE h1 h2 V V' Q Q'
  rw [u1, u2]
  have v0 := (n0 _).trans b1
  have q0 := (n0 _).trans b2
  have d0 := (n0 _).trans b3
  have dq0 := (n0 _).trans b4
  have pp : ∀ A B x y, n A ≤ x → n B ≤ y → n (P A B) ≤ C * x * y := fun A B x y hx hy => (p A B).trans (by
    have := n0 A; have := n0 B; have : 0 ≤ x := by linarith
    gcongr)
  have ee : n (Ev (Q - Q')) ≤ C * dq := (e _).trans (by gcongr)
  have hA : n ((V - V') + -(Q - Q')) ≤ d + dq := (na _ _).trans (by rw [nn]; linarith)
  have hB : n (V + -Q) ≤ v + q := (na _ _).trans (by rw [nn]; linarith)
  have hB' : n (V' + -Q') ≤ v + q := (na _ _).trans (by rw [nn]; linarith)
  constructor
  · rw [nn]
    have := na (Ev (Q - Q')) (P ((V - V') + -(Q - Q')) (V + -Q) + P (V' + -Q') ((V - V') + -(Q - Q')))
    have := na (P ((V - V') + -(Q - Q')) (V + -Q)) (P (V' + -Q') ((V - V') + -(Q - Q')))
    have := pp _ _ _ _ hA hB
    have := pp _ _ _ _ hB' hA
    nlinarith
  · refine (na _ _).trans ?_
    have := na (P (V - V') Q + P Q' (V - V')) ((P V' (Q - Q') + P (Q - Q') V) + (-P (Q - Q') Q + -P Q' (Q - Q')))
    have := na (P V' (Q - Q') + P (Q - Q') V) (-P (Q - Q') Q + -P Q' (Q - Q'))
    have := na (P (V - V') Q) (P Q' (V - V'))
    have := na (P V' (Q - Q')) (P (Q - Q') V)
    have := na (-P (Q - Q') Q) (-P Q' (Q - Q'))
    have := pp _ _ _ _ b3 b2
    have := pp _ _ _ _ b2' b3
    have := pp _ _ _ _ b1' b4
    have := pp _ _ _ _ b4 b1
    have := pp _ _ _ _ b4 b2
    have := pp _ _ _ _ b2' b4
    simp only [nn] at *
    linarith
end abs

/-! ### Removing the constant and `N` -/
section W
variable {L N : ℕ} [NeZero L]
/-- `U ↦ V₊` for the pair's own `γ`. -/
noncomputable def crO_W (U : st_Pot L N) : st_Pot L N := U - st_cst U - st_gN (U 0 (gg ⟨(0, 0), le_rfl⟩))
theorem crO_W_sub (U U' : st_Pot L N) : crO_W (U - U') = crO_W U - crO_W U' := by
  funext x S
  simp only [crO_W, Pi.sub_apply, st_cst, st_gN]
  cases S <;> simp <;> (try split_ifs) <;> ring
theorem crO_nV_W {i : ℕ} {h : ℝ} (hh : 0 ≤ h) (U : st_Pot L N) : st_nV i h (crO_W U) ≤ 3 * st_nV i h U := by
  have h1 : st_nV i h (st_gN (U 0 (gg ⟨(0, 0), le_rfl⟩)) : st_Pot L N) ≤ st_nV i h U := by
    have h0 := stD_nV_nonneg i h U
    have hc := stD_coef i hh U 0 (gg ⟨(0, 0), le_rfl⟩)
    refine stD_nV_le hh h0 fun x S => ?_
    cases S with
    | dd p => simp only [st_gN]; split_ifs
              · exact hc
              · simpa using h0
    | gg p => simp only [st_gN]; split_ifs
              · exact hc
              · simpa using h0
    | one => simpa [st_gN] using h0
    | two => simpa [st_gN] using h0
    | four => simpa [st_gN] using h0
    | d1 μ => simpa [st_gN] using h0
  have h2 := stD_nV_cst (i := i) hh U
  have h3 := stD_nV_sub i h (U - st_cst U) (st_gN (U 0 (gg ⟨(0, 0), le_rfl⟩)))
  have h4 := stD_nV_sub i h U (st_cst U)
  unfold crO_W; linarith
end W

section env
variable {E : st_Env}
/-- The domain of the inputs. -/
structure crO_In (E : st_Env) (V : E.Pot) (K : E.Act) : Prop where
  V : st_DB E.j E.g E.B E.Cp V
  adm : st_Adm K
  bd : st_nK E.q 1 E.g K ≤ ENNReal.ofReal (E.r * (1 + E.B) ^ 3 * E.g ^ 3)
theorem crO_In.zero (hE : E.Ok) {V : E.Pot} {K : E.Act} (h : crO_In E V K) : crO_In E V 0 :=
  ⟨h.V, stH_adm_zero, by rw [stH_nK_zero]; exact zero_le⟩
theorem crO_In.fin {V V' : E.Pot} {K K' : E.Act} (h : crO_In E V K) (h' : crO_In E V' K') : st_nK E.q 1 E.g (K - K') ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.bd, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h'.bd⟩)
    (stD_nK_sub h.adm h'.adm _ _ _)
/-- `U(V,K)`, with `K` replaced by `0` at scale `0`. -/
noncomputable abbrev crO_U (E : st_Env) (V : E.Pot) (K : E.Act) : E.Pot := st_U E.w E.Γ V (st_K0 K)

noncomputable def crO_c (l₀ : ℝ≥0) (Cp r B C : ℝ) : ℝ :=
  let R := |r| * (1 + |B|) ^ 3; let b := stD_a1 l₀ Cp * (1 + |B|)
  1 + C * (C * (R + 1)) * (1 + 2 * b + 2 * (C * R)) + 2 * C * (1 + C * (R + 1)) * (b + C * R) + 2 * C * (C * R)

theorem crO_U_lvl (h1f : Spec1f) (h1g : Spec1g) (h2a : Spec2a) (h2g : Spec2g) (h3g : Spec3g) : st_lvl3 fun E C =>
    ∀ (V : E.Pot) (K : E.Act) (V' : E.Pot) (K' : E.Act), crO_In E V K → crO_In E V' K' →
      E.nv false (crO_U E V K - crO_U E V' K' - st_EV E.Γ (V - V')) ≤ C * ((st_nK E.q 1 E.g (K - K')).toReal + E.g * E.nv false (V - V')) ∧
      E.nv false ((crO_U E V K - crO_U E V 0) - (crO_U E V' K' - crO_U E V' 0)) ≤
        C * ((st_nK E.q 1 E.g (K - K')).toReal + E.g ^ 2 * E.nv false (V - V')) := by
  refine st_lvl3_mono (fun q _ Cp _ _ r B C => crO_c q.l₀ Cp r B (2 * C)) (fun q _ Cp _ _ r B C hC => ?_) ?_ (st_lvl23 (st_lvl12 (st_lvl1_and h2g h3g)))
  · have : 0 ≤ stD_a1 q.l₀ Cp := by linarith [stD_a1_one q.l₀ Cp]
    have : 0 ≤ C := by linarith
    simp only [crO_c]
    have : 0 ≤ 2 * C * (2 * C * (|r| * (1 + |B|) ^ 3 + 1)) * (1 + 2 * (stD_a1 q.l₀ Cp * (1 + |B|)) + 2 * (2 * C * (|r| * (1 + |B|) ^ 3))) := by positivity
    have : 0 ≤ 2 * (2 * C) * (1 + 2 * C * (|r| * (1 + |B|) ^ 3 + 1)) * (stD_a1 q.l₀ Cp * (1 + |B|) + 2 * C * (|r| * (1 + |B|) ^ 3)) := by positivity
    have : 0 ≤ 2 * (2 * C) * (2 * C * (|r| * (1 + |B|) ^ 3)) := by positivity
    linarith
  rintro E hE C₀ hC₀ ⟨⟨D, d1, d2, G1, G2⟩, D', d1', d2', G3⟩ V K V' K' H H'
  have hB := hE.B1; have hg0 := hE.g0; have hg1 := hE.g1; have hr := hE.r0
  have l2 := (stD_l0 hE).2.1
  set C := 2 * C₀ with hCd
  have hC : 1 ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  set R := E.r * (1 + E.B) ^ 3 with hR
  have R0 : 0 ≤ R := by positivity
  set b := stD_a1 E.q.l₀ E.Cp * (1 + E.B) with hb
  have b0 : 0 ≤ b := by have := stD_a1_one E.q.l₀ E.Cp; positivity
  obtain ⟨p1, p2, -⟩ := h2a E hE
  have L := fun (a : ℂ) (A B D : E.Pot) => h1g E hE E.w E.Γ p2 p1 a A B D
  have nn := fun A : E.Pot => stD_nV_nonneg E.j (E.H false) A
  have hEV : ∀ A : E.Pot, E.nv false (st_EV E.Γ A) ≤ C * E.nv false A := fun A => by
    have h := G2 false A
    rw [stB_ra_false hE, mul_one] at h
    have h3 := stD_nV_add E.j (E.H false) (st_EV E.Γ A - A) A
    rw [sub_add_cancel] at h3
    have := nn A
    have h4 : D * E.nv false A ≤ C₀ * E.nv false A := by gcongr
    have h5 : E.nv false A ≤ C₀ * E.nv false A := le_mul_of_one_le_left (nn A) hC₀
    calc _ ≤ _ := h3
      _ ≤ C₀ * E.nv false A + C₀ * E.nv false A := by linarith
      _ = _ := by rw [hCd]; ring
  have hPP : ∀ A A' : E.Pot, E.nv false (st_PPb E.w E.Γ A A') ≤ C * E.nv false A * E.nv false A' := fun A A' => (G1 A A').trans (by
    have := nn A; have := nn A'; have : D ≤ C := by linarith
    gcongr)
  have hDC : D' ≤ C := by linarith
  set d := E.nv false (V - V') with hd
  have hd0 : 0 ≤ d := nn _
  set n := (st_nK E.q 1 E.g (K - K')).toReal with hn
  have hn0 : 0 ≤ n := ENNReal.toReal_nonneg
  have hfin := H.fin H'
  have l0 : 0 ≤ R * E.g ^ 3 := by positivity
  have hV := stD_DBc_self hE H.V
  have hV' := stD_DBc_self hE H'.V
  have q1 := (G3 V hV _ (st_K0_adm H.adm) _ l0 ((st_nK_K0 _ _ _ _).trans H.bd)).1
  have q1' := (G3 V' hV' _ (st_K0_adm H'.adm) _ l0 ((st_nK_K0 _ _ _ _).trans H'.bd))
  have aK : (-1 : ℂ) • st_K0 K + st_K0 K' = st_K0 (K' - K) := by rw [← stD_K0_sub]; module
  have aK' : (-1 : ℂ) • st_K0 K' + st_K0 K = st_K0 (K - K') := by rw [← stD_K0_sub]; module
  have q2 := (G3 V hV _ (st_K0_adm H'.adm) _ l0 ((st_nK_K0 _ _ _ _).trans H'.bd))
  have q3 := q2.2.2 (-1) _ (st_K0_adm H.adm)
  rw [aK'] at q3
  have q4 := (G3 V hV _ (st_K0_adm (stH_adm_sub H.adm H'.adm)) n hn0 ((st_nK_K0 _ _ _ _).trans (ENNReal.ofReal_toReal hfin).ge)).1
  have hdq : E.nv false (st_Q E.w V (st_K0 K) - st_Q E.w V' (st_K0 K')) ≤ C * (R * E.g ^ 3 * d + n) := by
    have e : st_Q E.w V (st_K0 K) - st_Q E.w V' (st_K0 K') = st_Q E.w V (st_K0 (K - K')) + (st_Q E.w V (st_K0 K') - st_Q E.w V' (st_K0 K')) := by rw [q3]; module
    rw [e]
    refine (stD_nV_add _ _ _ _).trans ((add_le_add q4 (q2.2.1 V' hV')).trans ?_)
    calc D' * n + D' * (R * E.g ^ 3) * d ≤ C * n + C * (R * E.g ^ 3) * d := by gcongr
      _ = _ := by ring
  have bV : ∀ {V : E.Pot}, st_DB E.j E.g E.B E.Cp V → E.nv false V ≤ b * E.g := fun h => (stD_nV_DB hE h).trans (le_of_eq (by rw [hb]; ring))
  have bQ : D' * (R * E.g ^ 3) ≤ C * (R * E.g ^ 3) := by gcongr
  have key := crO_abs (Ev := st_EV E.Γ) (P := st_PPb E.w E.Γ) (fun a A B => (L a A B B).2.2.2.2) (fun a A B D => (L a A B D).2.2.1) (fun a A B D => (L a A B D).2.2.2.1)
    (n := E.nv false) nn (stD_nV_add _ _) (stD_nV_neg _ _) hC0 hEV hPP (bV H.V) (bV H'.V) (q1.trans bQ) (q1'.1.trans bQ) (le_refl d) hdq
  have hz : ∀ W : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) W → st_Q E.w W (st_K0 (0 : E.Act)) = 0 := fun W hW => by
    have z : st_K0 (0 : E.Act) = 0 := by unfold st_K0; simp
    have h := (G3 W hW 0 stH_adm_zero 0 le_rfl (by rw [stH_nK_zero]; exact zero_le)).2.2 (-1) 0 stH_adm_zero
    rw [z]; simpa using h
  have hU0 : ∀ W : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) W → crO_U E W 0 = st_EV E.Γ W - st_PPb E.w E.Γ W W := fun W hW => by
    unfold crO_U st_U st_Vh; rw [hz W hW, sub_zero]; rfl
  rw [hU0 V hV, hU0 V' hV']
  have hg2 : E.g ^ 3 ≤ E.g := by
    calc E.g ^ 3 = E.g * E.g ^ 2 := by ring
      _ ≤ E.g * 1 := by gcongr; exact pow_le_one₀ hg0.le hg1
      _ = _ := mul_one _
  have hg3 : E.g ^ 3 ≤ E.g ^ 2 := by
    calc E.g ^ 3 = E.g ^ 2 * E.g := by ring
      _ ≤ E.g ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  have hc : crO_c E.q.l₀ E.Cp E.r E.B (2 * C₀) =
      1 + C * (C * (R + 1)) * (1 + 2 * b + 2 * (C * R)) + 2 * C * (1 + C * (R + 1)) * (b + C * R) + 2 * C * (C * R) := by
    rw [crO_c, abs_of_pos hr, abs_of_pos (by linarith : 0 < E.B)]
  rw [hc]
  clear_value R b C n d
  constructor
  · refine key.1.trans ?_
    set y := n + E.g * d with hy
    have y0 : 0 ≤ y := by positivity
    have i1 : R * E.g ^ 3 * d + n ≤ (R + 1) * y := by
      have : R * E.g ^ 3 * d ≤ R * (E.g * d) := by rw [mul_assoc]; gcongr
      have : 0 ≤ E.g * d := by positivity
      have : 0 ≤ R * n := by positivity
      nlinarith
    have i2 : (d + C * (R * E.g ^ 3 * d + n)) * (b * E.g + C * (R * E.g ^ 3)) ≤ (1 + C * (R + 1)) * (b + C * R) * y := by
      have j1 : b * E.g + C * (R * E.g ^ 3) ≤ (b + C * R) * E.g := by
        have : C * (R * E.g ^ 3) ≤ C * (R * E.g) := by gcongr
        linarith
      have j2 : E.g * (d + C * (R * E.g ^ 3 * d + n)) ≤ (1 + C * (R + 1)) * y := by
        have : E.g * (C * (R * E.g ^ 3 * d + n)) ≤ 1 * (C * ((R + 1) * y)) := by gcongr
        have : E.g * d ≤ y := by linarith
        linarith
      calc _ ≤ (d + C * (R * E.g ^ 3 * d + n)) * ((b + C * R) * E.g) := by gcongr
        _ = (b + C * R) * (E.g * (d + C * (R * E.g ^ 3 * d + n))) := by ring
        _ ≤ (b + C * R) * ((1 + C * (R + 1)) * y) := by gcongr
        _ = _ := by ring
    have i3 : C * (C * (R * E.g ^ 3 * d + n)) ≤ C * (C * ((R + 1) * y)) := by gcongr
    have i4 : 0 ≤ C * (C * (R + 1)) * (2 * b + 2 * (C * R)) * y := by positivity
    have i5 : 0 ≤ 2 * C * (C * R) * y := by positivity
    have i6 : 2 * C * ((d + C * (R * E.g ^ 3 * d + n)) * (b * E.g + C * (R * E.g ^ 3))) ≤ 2 * C * ((1 + C * (R + 1)) * (b + C * R) * y) := by gcongr
    linarith
  · refine key.2.trans ?_
    set y := n + E.g ^ 2 * d with hy
    have y0 : 0 ≤ y := by positivity
    have i1 : R * E.g ^ 3 * d + n ≤ (R + 1) * y := by
      have : R * E.g ^ 3 * d ≤ R * (E.g ^ 2 * d) := by rw [mul_assoc]; gcongr
      have : 0 ≤ E.g ^ 2 * d := by positivity
      have : 0 ≤ R * n := by positivity
      nlinarith
    have i0 : 0 ≤ C * (R * E.g ^ 3 * d + n) := by positivity
    have i2 : C * (R * E.g ^ 3 * d + n) ≤ C * ((R + 1) * y) := by gcongr
    have k1 : C * (C * (R * E.g ^ 3 * d + n)) ≤ C * (C * ((R + 1) * y)) := by gcongr
    have k2 : 2 * C * d * (C * (R * E.g ^ 3)) ≤ 2 * C * (C * R) * y := by
      calc _ ≤ 2 * C * d * (C * (R * E.g ^ 2)) := by gcongr
        _ = 2 * C * (C * R) * (E.g ^ 2 * d) := by ring
        _ ≤ _ := by gcongr; linarith
    have k3 : 2 * C * (b * E.g) * (C * (R * E.g ^ 3 * d + n)) ≤ 2 * C * (b * 1) * (C * ((R + 1) * y)) := by gcongr
    have k4 : 2 * C * (C * (R * E.g ^ 3 * d + n)) * (C * (R * E.g ^ 3)) ≤ 2 * C * (C * ((R + 1) * y)) * (C * (R * 1)) := by
      have : E.g ^ 3 ≤ 1 := hg2.trans hg1
      gcongr
    have k5 : 0 ≤ 2 * C * (1 + C * (R + 1)) * (b + C * R) * y := by positivity
    linarith
end env
end Rg
