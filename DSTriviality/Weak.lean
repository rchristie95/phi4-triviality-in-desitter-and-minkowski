import DSTriviality.Uniform
import DSTriviality.SphereTree
import DSTriviality.PhiVar

/-!
# Weak bare coupling, and the supremum over all bare couplings

`phU_tree`: the tree bound `-U₄ ≤ 24 λ₀ ∑_u G G G G` in infinite volume, for both `φ⁴` models on the sphere.
`weak`: with (R) and (C1), `W/S² ≤ C (λ₀/J²) Σ⁴`; no condition on `t` is used.
`site_sup_all`, `bond_sup_all`: the supremum statement for all bare couplings `λ₀/J² > 0`.  Small couplings are covered by `weak`, the others by `site_sup`, `bond_sup`.
`site_triv_all`, `bond_triv_all`: `W/S² → 0` along any sequence of bare couplings, in the form from which (a) and (b) follow.
-/

open Finset Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Phi4

open Current GS
open Spin (Om Om_pos gV g4V)

section one
variable {l mu : ℝ} {J : ℝ≥0} {t : ℝ × ℝ} {a : ℝ}

lemma gV_out {ρ : MeasureTheory.Measure ℝ} {K : Z4 → Z4 → ℝ} {V : Finset Z4} {x y : Z4} (h : x ∉ V ∨ y ∉ V) : gV ρ K V x y = 0 := by
  unfold Spin.gV; exact dite_eq_right (by tauto)

/-- The tree bound in a finite set, with the infinite-volume two-point function on the right. -/
lemma UV_tree (hl : 0 < l) (ht : 0 ≤ t) (V : Finset Z4) (x y z w : Z4) : UV (nphi l mu) J t a V x y z w ≤
    ENNReal.ofReal (24 * l) * ∑' u, phG l mu J t a x u * phG l mu J t a y u * phG l mu J t a z u * phG l mu J t a w u := by
  by_cases h : (x ∈ V ∧ y ∈ V) ∧ z ∈ V ∧ w ∈ V
  · set K : Matrix V V ℝ := fun x y => cp J t a x y with hK
    have L := nphi_law (mu := mu) hl
    have K0 : ∀ x y, 0 ≤ K x y := fun x y => cp_nonneg ht _ _
    have g0 : ∀ x y : V, 0 ≤ Sphere.G2 l (fun _ => mu) K x y := fun x y => by
      unfold Sphere.G2; rw [Sphere.ex_eq, ← ev_avg hl]; exact Spin.G_nonneg L K0 x y
    have e : ∀ x y : V, gV (nphi l mu) (cp J t a) V x y = Sphere.G2 l (fun _ => mu) K x y := fun x y => by
      unfold Sphere.G2 Spin.gV; rw [dite_eq_left ⟨x.2, y.2⟩, Sphere.ex_eq, ← ev_avg hl]; rfl
    obtain ⟨⟨hx, hy⟩, hz, hw⟩ := h
    have e4 : g4V (nphi l mu) (cp J t a) V x y z w = Sphere.ex l (fun _ => mu) K fun φ => φ ⟨x, hx⟩ * φ ⟨y, hy⟩ * φ ⟨z, hz⟩ * φ ⟨w, hw⟩ := by
      unfold Spin.g4V; rw [dite_eq_left ⟨⟨hx, hy⟩, hz, hw⟩, Sphere.ex_eq, ← ev_avg hl]
      unfold Spin.G4
      exact congrArg _ (funext fun φ => by ring)
    have T := (Sphere.tree24 hl K0 (Matrix.IsSymm.ext fun x y => cp_symm _ _) (fun _ => mu) ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨w, hw⟩).2
    have n : ∀ x y : V, 0 ≤ gV (nphi l mu) (cp J t a) V x y := fun x y => by rw [e]; exact g0 x y
    have p4 : 0 ≤ g4V (nphi l mu) (cp J t a) V x y z w := by
      unfold Spin.g4V; rw [dite_eq_left ⟨⟨hx, hy⟩, hz, hw⟩]; exact Spin.G4_nonneg L K0 _ _ _ _
    unfold UV
    have a1 := n ⟨x, hx⟩ ⟨y, hy⟩
    have a2 := n ⟨z, hz⟩ ⟨w, hw⟩
    have a3 := n ⟨x, hx⟩ ⟨z, hz⟩
    have a4 := n ⟨y, hy⟩ ⟨w, hw⟩
    have a5 := n ⟨x, hx⟩ ⟨w, hw⟩
    have a6 := n ⟨y, hy⟩ ⟨z, hz⟩
    dsimp only at a1 a2 a3 a4 a5 a6
    rw [← ENNReal.ofReal_mul a1, ← ENNReal.ofReal_mul a3, ← ENNReal.ofReal_mul a5, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_sub _ p4]
    refine (ENNReal.ofReal_le_ofReal (q := 24 * l * ∑ u : V, Sphere.G2 l (fun _ => mu) K ⟨x, hx⟩ u * Sphere.G2 l (fun _ => mu) K ⟨y, hy⟩ u
      * Sphere.G2 l (fun _ => mu) K ⟨z, hz⟩ u * Sphere.G2 l (fun _ => mu) K ⟨w, hw⟩ u) (le_trans (le_of_eq ?_) T)).trans ?_
    · rw [e4, e ⟨x, hx⟩ ⟨y, hy⟩, e ⟨z, hz⟩ ⟨w, hw⟩, e ⟨x, hx⟩ ⟨z, hz⟩, e ⟨y, hy⟩ ⟨w, hw⟩, e ⟨x, hx⟩ ⟨w, hw⟩, e ⟨y, hy⟩ ⟨z, hz⟩]
      unfold Sphere.C4; ring
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun u _ => by have := g0 ⟨x, hx⟩ u; have := g0 ⟨y, hy⟩ u; have := g0 ⟨z, hz⟩ u; have := g0 ⟨w, hw⟩ u; positivity]
      refine mul_le_mul_right ?_ _
      have b : ∀ x u : V, ENNReal.ofReal (Sphere.G2 l (fun _ => mu) K x u) ≤ phG l mu J t a x u := fun x u => by
        rw [← e]; exact le_iSup (fun V => ENNReal.ofReal (gV (nphi l mu) (cp J t a) V x u)) V
      calc _ ≤ ∑ u : V, phG l mu J t a x u * phG l mu J t a y u * phG l mu J t a z u * phG l mu J t a w u := sum_le_sum fun u _ => by
              have := g0 ⟨x, hx⟩ u; have := g0 ⟨y, hy⟩ u; have := g0 ⟨z, hz⟩ u; have := g0 ⟨w, hw⟩ u
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
              exact mul_le_mul' (mul_le_mul' (mul_le_mul' (b ⟨x, hx⟩ u) (b ⟨y, hy⟩ u)) (b ⟨z, hz⟩ u)) (b ⟨w, hw⟩ u)
        _ = ∑ u ∈ V, phG l mu J t a x u * phG l mu J t a y u * phG l mu J t a z u * phG l mu J t a w u :=
            sum_coe_sort V fun u => phG l mu J t a x u * phG l mu J t a y u * phG l mu J t a z u * phG l mu J t a w u
        _ ≤ _ := _root_.sum_le_tsum V
  · refine le_trans (le_trans tsub_le_self (le_of_eq ?_)) zero_le
    have o : x ∉ V ∨ y ∉ V ∨ z ∉ V ∨ w ∉ V := by tauto
    rcases o with o | o | o | o <;> simp [gV_out (Or.inl o), gV_out (Or.inr o)]

/-- **The tree bound in infinite volume** (`lem:tree`), for both models on the sphere. -/
theorem phU_tree (hl : 0 < l) (ht : 0 ≤ t) (x y z w : Z4) : phU l mu J t a x y z w ≤
    ENNReal.ofReal (24 * l) * ∑' u, phG l mu J t a x u * phG l mu J t a y u * phG l mu J t a z u * phG l mu J t a w u :=
  le_of_tendsto' (phU_lim hl ht x y z w) fun _ => UV_tree hl ht _ x y z w

lemma phG_symm (x y : Z4) : phG l mu J t a x y = phG l mu J t a y x := by
  unfold phG Spin.gInf
  refine iSup_congr fun V => congrArg ENNReal.ofReal ?_
  unfold Spin.gV
  by_cases h : x ∈ V ∧ y ∈ V
  · rw [dite_eq_left h, dite_eq_left h.symm]
    unfold Spin.G
    exact congrArg _ (funext fun φ => mul_comm _ _)
  · rw [dite_eq_right h, dite_eq_right fun k => h k.symm]

/-- The four-fold sum of the tree diagram. -/
lemma WI_tree (hl : 0 < l) (ht : 0 ≤ t) : WI (phU l mu J t a) a ≤ ENNReal.ofReal (24 * l) * ∑' u, HI (phG l mu J t a) a u ^ 4 := by
  set g := phG l mu J t a with hg
  have f : ∀ u, ∑' q : Z4 × Z4 × Z4 × Z4, (omw a q.1 * g q.1 u) * ((omw a q.2.1 * g q.2.1 u) * ((omw a q.2.2.1 * g q.2.2.1 u) * (omw a q.2.2.2 * g q.2.2.2 u)))
      = HI g a u ^ 4 := fun u => by
    have h : ∑' x, (omw a x : ℝ≥0∞) * g x u = HI g a u := tsum_congr fun x => by rw [hg, phG_symm x u, mul_comm]
    have p : ∀ {β : Type} (F : β → ℝ≥0∞), ∑' q : Z4 × β, (omw a q.1 * g q.1 u) * F q.2 = HI g a u * ∑' b, F b := fun F => by
      rw [_root_.tsum_prod (f := fun x b => ((omw a x : ℝ≥0∞) * g x u) * F b)]
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, h]
    rw [p fun q : Z4 × Z4 × Z4 => (omw a q.1 * g q.1 u) * ((omw a q.2.1 * g q.2.1 u) * (omw a q.2.2 * g q.2.2 u)),
      p fun q : Z4 × Z4 => (omw a q.1 * g q.1 u) * (omw a q.2 * g q.2 u), p fun x : Z4 => omw a x * g x u, h]
    ring
  calc WI (phU l mu J t a) a ≤ ∑' q : Z4 × Z4 × Z4 × Z4, ENNReal.ofReal (24 * l) * ∑' u,
        (omw a q.1 * g q.1 u) * ((omw a q.2.1 * g q.2.1 u) * ((omw a q.2.2.1 * g q.2.2.1 u) * (omw a q.2.2.2 * g q.2.2.2 u))) := by
        refine _root_.tsum_le_tsum fun q => (mul_le_mul_right (phU_tree hl ht _ _ _ _) _).trans (le_of_eq ?_)
        rw [mul_left_comm, ← ENNReal.tsum_mul_left]
        exact congrArg _ (tsum_congr fun u => by rw [hg]; ring)
    _ = _ := by rw [ENNReal.tsum_mul_left, _root_.tsum_comm]; simp only [f]

/-- `a⁴ ∑ Ω⁴ ≤ 80000`. -/
lemma sum_Om4 (ha : 0 < a) (h1 : a ≤ 1) : ∑' x : Z4, ENNReal.ofReal (a ^ 4 * Om a x ^ 4) ≤ ENNReal.ofReal 80000 := by
  rw [_root_.tsum_eq_iSup_sum]
  refine iSup_le fun V => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => by have := Om_pos a x; positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have k := sum_Om ha h1 V
  calc _ ≤ ∑ x ∈ V, a ^ 4 * Om a x ^ 3 * 2 := sum_le_sum fun x _ => by
          have := Om_pos a x
          calc a ^ 4 * Om a x ^ 4 = a ^ 4 * Om a x ^ 3 * Om a x := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (Om_two a x) (by positivity)
    _ = 2 * (a ^ 4 * ∑ x ∈ V, Om a x ^ 3) := by rw [mul_sum, mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ ≤ _ := by linarith

/-- The constant in `weak`. -/
noncomputable def Kw (C₁ : ℝ) (Sig : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal 24 * ENNReal.ofReal 80000 * (Sig : ℝ≥0∞) ^ 4 * ENNReal.ofReal (2400000000 * C₁) ^ 2

lemma Kw_top (C₁ : ℝ) (Sig : ℝ≥0) : Kw C₁ Sig ≠ ∞ := by unfold Kw; finiteness

/-- **Weak bare coupling**: `W/S² ≤ C (λ₀/J²) Σ⁴`, from (R) and (C1).  There is no condition on `t`. -/
theorem weak {C₁ : ℝ} {Sig : ℝ≥0} (C0 : 0 ≤ C₁) (hl : 0 < l) (hJ : 0 < J) (ht : 0 ≤ t) (ha : 0 < a) (h1 : a ≤ 1) (G0 : ∀ v, 0 < phG0 l mu J v)
    (C1 : ∀ v, v ≠ 0 → J * phG0 l mu J v ≤ C₁ / (nrm v : ℝ) ^ 2) (C1' : J * phG0 l mu J 0 ≤ C₁) (R : Resp Sig l mu J t a) :
    WP J (phU l mu J t a) a / SP J (phG l mu J t a) a ^ 2 ≤ ENNReal.ofReal (l / (J : ℝ) ^ 2) * Kw C₁ Sig := by
  have J0 : (0 : ℝ) < J := hJ
  set S₀ := SP J (phG l mu J 0 1) a with hS
  have s1 : S₀ ≤ ENNReal.ofReal (2400000000 * C₁) := by rw [hS, ← flat_fun hl]; exact S0_le ha h1 G0 C0 C1 C1'
  have s2 : S₀ ≤ SP J (phG l mu J t a) a := by
    rw [hS, ← flat_fun hl]
    exact mul_le_mul_right (_root_.tsum_le_tsum fun q => mul_le_mul_right (bond_griff hl ht _ _) _) _
  refine ENNReal.div_le_of_le_mul ?_
  have k : ∀ u, ENNReal.ofReal (a ^ 12 * J ^ 2) * (ENNReal.ofReal (24 * l) * HI (phG l mu J t a) a u ^ 4)
      ≤ ENNReal.ofReal (l / (J : ℝ) ^ 2) * ENNReal.ofReal 24 * (Sig * S₀) ^ 4 * ENNReal.ofReal (a ^ 4 * Om a u ^ 4) := fun u => by
    have q := Om_pos a u
    have e : ENNReal.ofReal (a ^ 12 * J ^ 2) * ENNReal.ofReal (24 * l) = ENNReal.ofReal (l / (J : ℝ) ^ 2) * ENNReal.ofReal 24 * ENNReal.ofReal (a ^ 4) * ENNReal.ofReal (a ^ 2 * J) ^ 4 := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    calc _ = ENNReal.ofReal (l / (J : ℝ) ^ 2) * ENNReal.ofReal 24 * ENNReal.ofReal (a ^ 4) * (ENNReal.ofReal (a ^ 2 * J) * HI (phG l mu J t a) a u) ^ 4 := by
            rw [← mul_assoc, e, mul_pow]; ring
      _ ≤ ENNReal.ofReal (l / (J : ℝ) ^ 2) * ENNReal.ofReal 24 * ENNReal.ofReal (a ^ 4) * (Sig * S₀ * ENNReal.ofReal (Om a u)) ^ 4 :=
            mul_le_mul_right (pow_le_pow_left (R u) 4) _
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow q.le]; ring
  calc WP J (phU l mu J t a) a ≤ ENNReal.ofReal (a ^ 12 * J ^ 2) * (ENNReal.ofReal (24 * l) * ∑' u, HI (phG l mu J t a) a u ^ 4) := mul_le_mul_right (WI_tree hl ht) _
    _ = ∑' u, ENNReal.ofReal (a ^ 12 * J ^ 2) * (ENNReal.ofReal (24 * l) * HI (phG l mu J t a) a u ^ 4) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ ∑' u, ENNReal.ofReal (l / (J : ℝ) ^ 2) * ENNReal.ofReal 24 * (Sig * S₀) ^ 4 * ENNReal.ofReal (a ^ 4 * Om a u ^ 4) := _root_.tsum_le_tsum k
    _ ≤ ENNReal.ofReal (l / (J : ℝ) ^ 2) * ENNReal.ofReal 24 * (Sig * S₀) ^ 4 * ENNReal.ofReal 80000 := by
          rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (sum_Om4 ha h1) _
    _ = ENNReal.ofReal (l / (J : ℝ) ^ 2) * (ENNReal.ofReal 24 * ENNReal.ofReal 80000 * (Sig : ℝ≥0∞) ^ 4 * S₀ ^ 2) * S₀ ^ 2 := by ring
    _ ≤ _ := by
          unfold Kw
          exact mul_le_mul' (mul_le_mul_right (mul_le_mul_right (pow_le_pow_left s1 2) _) _) (pow_le_pow_left s2 2)

end one

variable {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ} {Sig : ℝ≥0}

/-- A bare coupling below which `weak` gives `ε`. -/
lemma small_coupling {K ε : ℝ≥0∞} (hK : K ≠ ∞) (hε : 0 < ε) : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ k ≤ κ₀, ENNReal.ofReal k * K ≤ ε := by
  have e0 : 0 < (min ε 1).toReal := ENNReal.toReal_pos (lt_min hε one_pos).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  have K0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  refine ⟨(min ε 1).toReal / (K.toReal + 1), by positivity, fun k hk => ?_⟩
  calc ENNReal.ofReal k * K ≤ ENNReal.ofReal ((min ε 1).toReal / (K.toReal + 1)) * ENNReal.ofReal K.toReal := by
          rw [ENNReal.ofReal_toReal hK]; gcongr
    _ = ENNReal.ofReal ((min ε 1).toReal / (K.toReal + 1) * K.toReal) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (min ε 1).toReal := ENNReal.ofReal_le_ofReal (by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith)
    _ ≤ ε := ENNReal.ofReal_toReal_le.trans (min_le_left _ _)

/-- **The supremum statement for the site model, for all bare couplings `λ₀/J² > 0`.**  `SiteAdm 0` contains no condition on the coupling besides `λ₀, J > 0`.
`prop:flat` is assumed uniformly on `λ₀/J² ≥ κ₀`, for each `κ₀ > 0`. -/
theorem site_sup_all (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) {m : ℝ → ℝ≥0 → ℝ}
    (C1 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → ∀ v, v ≠ 0 → J * phG0 l (m l J) J v ≤ C₁ / (nrm v : ℝ) ^ 2)
    (C1' : ∀ l (J : ℝ≥0), 0 < l → 0 < J → J * phG0 l (m l J) J 0 ≤ C₁)
    (C2 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * phG0 l (m l J) J v)
    (C3 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → Mono4 (phG0 l (m l J) J))
    (C4 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → Slide (phG0 l (m l J) J) c₄)
    (crit : ∀ l (J : ℝ≥0), 0 < l → 0 < J → Crit (phG0 l (m l J) J) J P c₀ c₅ c₆)
    (flt : ∀ κ₀ : ℝ, 0 < κ₀ → ∀ (ℓ : ℕ) (δ : ℝ), 0 < δ → ∃ a₁ > 0, ∀ l J t a, SiteAdm κ₀ Sig m l J t a → a ≤ a₁ → ∀ x y, nrm (x - y) ≤ ℓ →
      |(phG l (m l J) J (0, t) a x y).toReal / phG0 l (m l J) J (x - y) - 1| ≤ δ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ a₀ > 0, ∀ l J t a, SiteAdm 0 Sig m l J t a → a ≤ a₀ →
      WP J (phU l (m l J) J (0, t) a) a / SP J (phG l (m l J) J (0, t) a) a ^ 2 ≤ ε := by
  obtain ⟨κ₀, k0, hk⟩ := small_coupling (Kw_top C₁ Sig) hε
  obtain ⟨a₀, h0, H⟩ := site_sup (κ₀ := κ₀) (m := m) C0 c0 h4 h6 (fun l J hl hJ _ => C1 l J hl hJ) (fun l J hl hJ _ => C1' l J hl hJ) (fun l J hl hJ _ => C2 l J hl hJ)
    (fun l J hl hJ _ => C3 l J hl hJ) (fun l J hl hJ _ => C4 l J hl hJ) (fun l J hl hJ _ => crit l J hl hJ) (flt κ₀ k0) hε
  refine ⟨min a₀ 1, lt_min h0 one_pos, fun l J t a hA h => ?_⟩
  obtain ⟨ha, hl, hJ, -, ht, hR⟩ := hA
  rcases le_total κ₀ (l / (J : ℝ) ^ 2) with c | c
  · exact H l J t a ⟨ha, hl, hJ, c, ht, hR⟩ (h.trans (min_le_left _ _))
  · have g := phG0_pos (mu := m l J) c0 (C2 l J hl hJ) (crit l J hl hJ)
    have tp : (0 : ℝ × ℝ) ≤ (0, t) := ⟨le_rfl, ht⟩
    have w := weak (mu := m l J) (t := (0, t)) C0.le hl hJ tp ha (h.trans (min_le_right _ _)) g (C1 l J hl hJ) (C1' l J hl hJ) hR
    exact w.trans (hk _ c)

/-- **The supremum statement for the `φ⁴` bond model, for all bare couplings `λ₀/J² > 0`.** -/
theorem bond_sup_all (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) {m : ℝ → ℝ≥0 → ℝ}
    (C1 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → ∀ v, v ≠ 0 → J * phG0 l (m l J) J v ≤ C₁ / (nrm v : ℝ) ^ 2)
    (C1' : ∀ l (J : ℝ≥0), 0 < l → 0 < J → J * phG0 l (m l J) J 0 ≤ C₁)
    (C2 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * phG0 l (m l J) J v)
    (C3 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → Mono4 (phG0 l (m l J) J))
    (C4 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → Slide (phG0 l (m l J) J) c₄)
    (crit : ∀ l (J : ℝ≥0), 0 < l → 0 < J → Crit (phG0 l (m l J) J) J P c₀ c₅ c₆)
    (t2 : ∀ κ₀ : ℝ, 0 < κ₀ → ∃ a₁ > 0, ∀ l J t a, BondAdm κ₀ Sig m l J t a → a ≤ a₁ → t * a ^ 2 ≤ 2)
    (flt : ∀ κ₀ : ℝ, 0 < κ₀ → ∀ (ℓ : ℕ) (δ : ℝ), 0 < δ → ∃ a₁ > 0, ∀ l J t a, BondAdm κ₀ Sig m l J t a → a ≤ a₁ → ∀ x y, nrm (x - y) ≤ ℓ →
      |(phG l (m l J) J (t, 0) a x y).toReal / phG0 l (m l J) J (x - y) - 1| ≤ δ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ a₀ > 0, ∀ l J t a, BondAdm 0 Sig m l J t a → a ≤ a₀ →
      WP J (phU l (m l J) J (t, 0) a) a / SP J (phG l (m l J) J (t, 0) a) a ^ 2 ≤ ε := by
  obtain ⟨κ₀, k0, hk⟩ := small_coupling (Kw_top C₁ Sig) hε
  obtain ⟨a₀, h0, H⟩ := bond_sup (κ₀ := κ₀) (m := m) C0 c0 h4 h6 (fun l J hl hJ _ => C1 l J hl hJ) (fun l J hl hJ _ => C1' l J hl hJ) (fun l J hl hJ _ => C2 l J hl hJ)
    (fun l J hl hJ _ => C3 l J hl hJ) (fun l J hl hJ _ => C4 l J hl hJ) (fun l J hl hJ _ => crit l J hl hJ) (t2 κ₀ k0) (flt κ₀ k0) hε
  refine ⟨min a₀ 1, lt_min h0 one_pos, fun l J t a hA h => ?_⟩
  obtain ⟨ha, hl, hJ, -, ht, hR⟩ := hA
  rcases le_total κ₀ (l / (J : ℝ) ^ 2) with c | c
  · exact H l J t a ⟨ha, hl, hJ, c, ht, hR⟩ (h.trans (min_le_left _ _))
  · have g := phG0_pos (mu := m l J) c0 (C2 l J hl hJ) (crit l J hl hJ)
    have tp : (0 : ℝ × ℝ) ≤ (t, 0) := ⟨ht, le_rfl⟩
    have w := weak (mu := m l J) (t := (t, 0)) C0.le hl hJ tp ha (h.trans (min_le_right _ _)) g (C1 l J hl hJ) (C1' l J hl hJ) hR
    exact w.trans (hk _ c)

/-- **The main theorem along any sequence, for the site model.**  Let `a_n → 0`, and let `l_n, J_n > 0` and `t_n ≥ 0` be any sequences that satisfy (R) with one `Σ`.
Then `W/S² → 0`, in the form `Triv` that `phi_total_law`, `phi_vec` and `phi_tight` use, and `PhiInp0` holds, which `phi_b` uses.  So (a) and (b) follow. -/
theorem site_triv_all (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) {m : ℝ → ℝ≥0 → ℝ}
    (C1 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → ∀ v, v ≠ 0 → J * phG0 l (m l J) J v ≤ C₁ / (nrm v : ℝ) ^ 2)
    (C1' : ∀ l (J : ℝ≥0), 0 < l → 0 < J → J * phG0 l (m l J) J 0 ≤ C₁)
    (C2 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * phG0 l (m l J) J v)
    (C3 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → Mono4 (phG0 l (m l J) J))
    (C4 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → Slide (phG0 l (m l J) J) c₄)
    (crit : ∀ l (J : ℝ≥0), 0 < l → 0 < J → Crit (phG0 l (m l J) J) J P c₀ c₅ c₆)
    (flt : ∀ κ₀ : ℝ, 0 < κ₀ → ∀ (ℓ : ℕ) (δ : ℝ), 0 < δ → ∃ a₁ > 0, ∀ l J t a, SiteAdm κ₀ Sig m l J t a → a ≤ a₁ → ∀ x y, nrm (x - y) ≤ ℓ →
      |(phG l (m l J) J (0, t) a x y).toReal / phG0 l (m l J) J (x - y) - 1| ≤ δ)
    {l a t : ℕ → ℝ} {J : ℕ → ℝ≥0} (ha : Tendsto a atTop (𝓝 0)) (hA : ∀ᶠ n in atTop, SiteAdm 0 Sig m (l n) (J n) (t n) (a n)) :
    Triv l (fun n => m (l n) (J n)) a (fun n => (0, t n)) J ∧
      ∀ᶠ n in atTop, PhiInp0 C₁ c₂ c₄ P c₀ c₅ c₆ Sig (l n) (m (l n) (J n)) (a n) (J n) (0, t n) := by
  refine ⟨triv_of ha (hA.mono fun n h => ⟨h.2.1, h.1, ⟨le_rfl, h.2.2.2.2.1⟩, h.2.2.1⟩) (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_), hA.mono fun n h => ?_⟩
  · obtain ⟨a₀, h0, H⟩ := site_sup_all C0 c0 h4 h6 C1 C1' C2 C3 C4 crit flt hε
    filter_upwards [hA, ha.eventually (ge_mem_nhds h0)] with n h k using H _ _ _ _ h k
  · obtain ⟨ha, hl, hJ, -, ht, hR⟩ := h
    exact ⟨hl, ha, ⟨le_rfl, ht⟩, C1 _ _ hl hJ, C1' _ _ hl hJ, C2 _ _ hl hJ, C3 _ _ hl hJ, C4 _ _ hl hJ, crit _ _ hl hJ, hR⟩

/-- **The main theorem along any sequence, for the `φ⁴` bond model.**  Let `a_n → 0`, and let `l_n, J_n > 0` and `t_n ≥ 0` be any sequences that satisfy (R) with one `Σ`.
Then `W/S² → 0`, in the form `Triv` that `phi_total_law`, `phi_vec` and `phi_tight` use, and `PhiInp0` holds, which `phi_b` uses.  So (a) and (b) follow. -/
theorem bond_triv_all (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) {m : ℝ → ℝ≥0 → ℝ}
    (C1 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → ∀ v, v ≠ 0 → J * phG0 l (m l J) J v ≤ C₁ / (nrm v : ℝ) ^ 2)
    (C1' : ∀ l (J : ℝ≥0), 0 < l → 0 < J → J * phG0 l (m l J) J 0 ≤ C₁)
    (C2 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * phG0 l (m l J) J v)
    (C3 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → Mono4 (phG0 l (m l J) J))
    (C4 : ∀ l (J : ℝ≥0), 0 < l → 0 < J → Slide (phG0 l (m l J) J) c₄)
    (crit : ∀ l (J : ℝ≥0), 0 < l → 0 < J → Crit (phG0 l (m l J) J) J P c₀ c₅ c₆)
    (t2 : ∀ κ₀ : ℝ, 0 < κ₀ → ∃ a₁ > 0, ∀ l J t a, BondAdm κ₀ Sig m l J t a → a ≤ a₁ → t * a ^ 2 ≤ 2)
    (flt : ∀ κ₀ : ℝ, 0 < κ₀ → ∀ (ℓ : ℕ) (δ : ℝ), 0 < δ → ∃ a₁ > 0, ∀ l J t a, BondAdm κ₀ Sig m l J t a → a ≤ a₁ → ∀ x y, nrm (x - y) ≤ ℓ →
      |(phG l (m l J) J (t, 0) a x y).toReal / phG0 l (m l J) J (x - y) - 1| ≤ δ)
    {l a t : ℕ → ℝ} {J : ℕ → ℝ≥0} (ha : Tendsto a atTop (𝓝 0)) (hA : ∀ᶠ n in atTop, BondAdm 0 Sig m (l n) (J n) (t n) (a n)) :
    Triv l (fun n => m (l n) (J n)) a (fun n => (t n, 0)) J ∧
      ∀ᶠ n in atTop, PhiInp0 C₁ c₂ c₄ P c₀ c₅ c₆ Sig (l n) (m (l n) (J n)) (a n) (J n) (t n, 0) := by
  refine ⟨triv_of ha (hA.mono fun n h => ⟨h.2.1, h.1, ⟨h.2.2.2.2.1, le_rfl⟩, h.2.2.1⟩) (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_), hA.mono fun n h => ?_⟩
  · obtain ⟨a₀, h0, H⟩ := bond_sup_all C0 c0 h4 h6 C1 C1' C2 C3 C4 crit t2 flt hε
    filter_upwards [hA, ha.eventually (ge_mem_nhds h0)] with n h k using H _ _ _ _ h k
  · obtain ⟨ha, hl, hJ, -, ht, hR⟩ := h
    exact ⟨hl, ha, ⟨ht, le_rfl⟩, C1 _ _ hl hJ, C1' _ _ hl hJ, C2 _ _ hl hJ, C3 _ _ hl hJ, C4 _ _ hl hJ, crit _ _ hl hJ, hR⟩

end DSTriviality.Phi4
