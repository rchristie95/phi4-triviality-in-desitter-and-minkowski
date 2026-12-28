import FixedCoupling.RgStH7e
import FixedCoupling.RgStH2e
/-!
# Package 8, file 8: 8i, and the quotient `K⁽²⁾(V, t k)/t`
* `stH_Fp`: the maps 3 to 6 for one environment (analytic families, bound). `stH_Fp_lvl`: it holds after any level 1 statement.
* `stH_der1`: Cauchy for one parameter, with `deriv`. * `stH_Hq`: `H(t) = K⁽²⁾(V,t k)/t`, `H(0) = Lin V k`, with bounds.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
variable {E : st_Env}
structure stH_Fp (E : st_Env) (C C' : ℝ) (γ : ℂ) : Prop where
  fam : ∀ (n : ℕ) (O : Set (Fin n → ℂ)) (l : ℝ) (A : (Fin n → ℂ) → E.Pot) (k : (Fin n → ℂ) → E.Act), IsOpen O →
    (∀ z ∈ O, E.Vok C γ (A z) ∧ ({ E with c := C } : st_Env).K2ok l (k z)) → (∀ x S, AnalyticOnNhd ℂ (fun z => A z x S) O) →
    (∀ X, Conn E.G X → ∀ φ, AnalyticOnNhd ℂ (fun z => k z X φ) O) → (∀ z ∈ O, st_Adm (E.fp γ (A z) (k z))) ∧
    ∀ X, Conn E.Gp X → ∀ φ, AnalyticOnNhd ℂ (fun z => E.fp γ (A z) (k z) X φ) O
  bd : ∀ (l : ℝ) (A : E.Pot) (k : E.Act), E.Vok C γ A → ({ E with c := C } : st_Env).K2ok l k →
    st_nK E.q 1 E.gp (E.fp γ A k) ≤ ENNReal.ofReal (C' * ((1 + E.B) ^ 3 * E.g ^ 3 + l))
private theorem st_Is_c {E : st_Env} {P Nc : ℕ} {k₀ κ : ℝ} {L : ℕ} {l₀ : ℝ≥0} {Cp c ρ e r B gs C : ℝ} (hC : 1 ≤ C)
    (H : E.Is P Nc k₀ κ L l₀ Cp c ρ e r B gs) : ({ E with c := C } : st_Env).Is P Nc k₀ κ L l₀ Cp C ρ e r B gs := by
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, _, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩, a2, a3, a4, a5, _, a7, a8, a9, a10⟩ := H
  exact ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, hC, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩, a2, a3, a4, a5, rfl, a7, a8, a9, a10⟩
/-- Chaining 1 → 3, with the comparison of the constants. -/
theorem stH_lvl13_chain {Φ Ψ : st_Env → ℝ → Prop} (h : st_lvl1 Φ) (h' : st_lvl3 Ψ) :
    st_lvl3 fun E C => ∃ C₁ C₂, 1 ≤ C₁ ∧ C₁ ≤ C ∧ 1 ≤ C₂ ∧ C₂ ≤ C ∧ Φ E C₁ ∧ Ψ { E with c := C₁ } C₂ := fun P Nc k₀ => by
  obtain ⟨κs, h1, h⟩ := h P Nc k₀
  obtain ⟨κs', h1', h'⟩ := h' P Nc k₀
  refine ⟨min κs κs', lt_min h1 h1', fun κ hκ => ?_⟩
  obtain ⟨Ls, h⟩ := h κ (hκ.trans (min_le_left _ _))
  obtain ⟨Ls', h'⟩ := h' κ (hκ.trans (min_le_right _ _))
  refine ⟨max Ls Ls', fun L hL l₀ Cp c => ?_⟩
  obtain ⟨C, hC, ρs, h2, h⟩ := h L ((le_max_left _ _).trans hL) l₀ Cp c
  obtain ⟨ρs', h2', h'⟩ := h' L ((le_max_right _ _).trans hL) l₀ Cp C
  refine ⟨min ρs ρs', lt_min h2 h2', fun ρ hρ => ?_⟩
  obtain ⟨es, h3, h⟩ := h ρ (hρ.trans (min_le_left _ _))
  obtain ⟨es', h3', h'⟩ := h' ρ (hρ.trans (min_le_right _ _))
  refine ⟨min es es', lt_min h3 h3', fun e he r B => ?_⟩
  obtain ⟨gs, h4, h⟩ := h e (he.trans (min_le_left _ _)) r B
  obtain ⟨C', hC', gs', h4', h'⟩ := h' e (he.trans (min_le_right _ _)) r B
  exact ⟨max C C', hC.trans (le_max_left _ _), min gs gs', lt_min h4 h4', fun E hE =>
    ⟨C, C', hC, le_max_left _ _, hC', le_max_right _ _, h E (st_Is_g (min_le_left _ _) hE), h' _ (st_Is_c hC (st_Is_g (min_le_right _ _) hE))⟩⟩
theorem stH_Fp_lvl (h6g : Spec6g) (h7b : Spec7b) (h7i : Spec7i) (h8b : Spec8b) {P : st_Env → ℝ → Prop} (h : st_lvl1 P) :
    st_lvl3 fun E C => ∃ C₁, 1 ≤ C₁ ∧ C₁ ≤ C ∧ P E C₁ ∧ ∀ γ, stH_Fp E C₁ C γ := by
  refine st_lvl3_imp ?_ (stH_lvl13_chain h (st_lvl3_and h7b (st_lvl3_and h8b (st_lvl23 (st_lvlR2 h7i)))))
  rintro E hE C hC ⟨C₁, C₀, c1, c2, c3, m0, F1, ⟨_, _, _, F2⟩, _, _, m1, ⟨_, _, _, F3⟩, D, d1, d2, F4⟩
  have hB := hE.B1; have hg0 := hE.g0
  refine ⟨C₁, c1, c2, F1, fun γ => ⟨fun n O l A k hO hz hA hk => ⟨fun z hzO => ?_, fun X hX φ => (F3 n O l γ A k hO (fun z hzO => ⟨(st_Vok_c _).2 (hz z hzO).1, (hz z hzO).2⟩) hA hk X hX φ).2⟩,
    fun l A k hA hk => (stH_nK_a hE (F4 l γ A k ((st_Vok_c _).2 hA) hk)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (d2.trans (m1.trans m0)) ?_))⟩⟩
  · obtain ⟨u, v⟩ := hz z hzO
    exact (h6g E hE γ (A z) (k z) ⟨v.adm.smooth, v.adm.even, v.adm.dep⟩ fun X Y W _ hY hW => F2 l γ (A z) (k z) ((st_Vok_c _).2 u) v X Y W hY hW).2.2.2.2
  · have := hk.l0; positivity
/-- Cauchy for one parameter. -/
theorem stH_der1 (hE : E.Ok) {f : ℂ → E.Actp} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (h : ∀ z : ℂ, ‖z‖ < r → st_Adm (f z) ∧ st_nK E.q 1 E.gp (f z) ≤ ENNReal.ofReal M)
    (ha : ∀ X, Conn E.Gp X → ∀ φ, AnalyticOnNhd ℂ (fun z : Fin 1 → ℂ => f (z 0) X φ) {z | ∀ i, ‖z i‖ < r}) :
    st_Adm (fun X φ => deriv (fun t => f t X φ) 0) ∧ st_nK E.q 1 E.gp (fun X φ => deriv (fun t => f t X φ) 0) ≤ ENNReal.ofReal (2 * M * r⁻¹) := by
  have key := st_8m E hE 1 (fun _ => r) (fun z => f (z 0)) M hM (fun _ => hr) (fun z hz => h _ (hz 0)) ha
  have e : ∀ X, Conn E.Gp X → (fun φ => deriv (fun t => f t X φ) 0) = fun φ => iteratedFDeriv ℂ 1 (fun z : Fin 1 → ℂ => f (z 0) X φ) 0 fun i => Pi.single i 1 := fun X hX => funext fun φ => by
    have h0 := (ha X hX φ 0 (show ∀ i, _ by intro i; simpa using hr)).differentiableAt
    rw [iteratedFDeriv_one_apply, ← (stH_ln h0 _).deriv]
    congr 1; funext w; simp
  refine ⟨stH_adm_congr e key.1, ?_⟩
  rw [stH_nK_congr e]; simpa using key.2
theorem stH_K2ok_zero (hE : E.Ok) {C : ℝ} (hC : 0 ≤ C) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ E.e * E.g ^ (9 / 4 : ℝ)) : ({ E with c := C } : st_Env).K2ok l (0 : E.Act) := by
  refine ⟨stH_adm_zero, hl, hl', fun X _ s φ => ?_, fun _ _ _ => rfl⟩
  exact ((norm_T_const _ (0 : ℂ) φ).trans (by simp)).trans_le zero_le

noncomputable def stH_di (C : ℝ) (_ : st_Prm) (L : ℕ) (_ _ e _ B : ℝ) : ℝ :=
  if 0 < e then e / (2 * (1 + C ^ 2) * (1 + |B|) ^ 3 * (1 + (L:ℝ))) else 1
theorem stH_di_pos : ∀ (C : ℝ) (q : st_Prm) (L : ℕ) (Cp c e r B : ℝ), 0 < stH_di C q L Cp c e r B := fun C _ L _ _ e _ B => by
  unfold stH_di; split_ifs <;> positivity
theorem stH_di_use (hE : E.Ok) {C C₁ : ℝ} (h1 : 1 ≤ C₁) (h2 : C₁ ≤ C) (hg : E.g ≤ stH_di C E.q E.L E.Cp E.c E.e E.r E.B) :
    2 * (C * ((1 + E.B) ^ 3 * E.g ^ 3 + 0)) * (E.e * E.g / C₁)⁻¹ ≤ (E.L : ℝ)⁻¹ := by
  have hB := hE.B1; have hg0 := hE.g0; have he := hE.e0; have hg1 := hE.g1
  have hL : (0:ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  rw [stH_di, ite_eq_left he, abs_of_pos (by linarith : 0 < E.B), le_div_iff₀ (by positivity)] at hg
  have hC : 0 < C := by linarith
  rw [inv_div, add_zero]
  have h3 : 2 * (C * ((1 + E.B) ^ 3 * E.g ^ 3)) * (C₁ / (E.e * E.g)) = 2 * C * C₁ * (1 + E.B) ^ 3 * (E.g * E.g) / E.e := by field_simp
  rw [h3, div_le_iff₀ he, inv_mul_eq_div, le_div_iff₀ hL]
  calc 2 * C * C₁ * (1 + E.B) ^ 3 * (E.g * E.g) * E.L ≤ 2 * C * C * (1 + E.B) ^ 3 * (E.g * 1) * E.L := by gcongr
    _ = E.g * (2 * C ^ 2 * (1 + E.B) ^ 3 * E.L) := by ring
    _ ≤ E.g * (2 * (1 + C ^ 2) * (1 + E.B) ^ 3 * (1 + E.L)) := by gcongr <;> linarith
    _ ≤ _ := hg
/-- What 8i and 8j need at level 1. -/
def stH_P (E : st_Env) (C : ℝ) : Prop := (∀ (l : ℝ) (V : E.Pot) (K : E.Act), E.In l V K → ∀ γ : ℂ, ‖γ‖ ≤ E.c * E.g ^ 2 → E.Vok C γ (st_Vh E.w V K) ∧ E.Vok C γ V) ∧
      ∀ V : E.Pot, st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V → ∀ K : E.Act, st_Adm K → st_nK E.q 1 E.g K ≤ 1 → E.nv false (st_Q E.w V K) ≤ C
theorem stH_P_lvl (h3g : Spec3g) (h4b : Spec4b) : st_lvl1 stH_P := by
  refine st_lvl1_imp ?_ (st_lvl1_and h4b h3g)
  rintro E hE C hC ⟨⟨D, d1, d2, F1⟩, D', d1', d2', F2⟩
  refine ⟨fun l V K h γ hγ => ⟨st_Vok_mono hE d2 (F1 l V K h γ hγ).1, st_Vok_mono hE d2 (F1 l V K h γ hγ).2⟩, fun V hV K hK hn => ?_⟩
  have := (F2 V hV K hK 1 zero_le_one (by rwa [ENNReal.ofReal_one])).1
  linarith
theorem stH_DBc_line (hE : E.Ok) {V Q : E.Pot} (hV : st_DB E.j E.g E.B E.Cp V) {C : ℝ} (hC : 1 ≤ C) (hQ : E.nv false Q ≤ C) {t : ℂ} (ht : ‖t‖ ≤ E.e * E.g / C) :
    st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) (V - t • Q) := by
  refine ⟨V, hV, ?_⟩
  rw [sub_sub_cancel_left, stD_nV_neg, stD_nV_smul]
  change ‖t‖ * E.nv false Q ≤ _
  have he := hE.e0; have hg0 := hE.g0
  have q0 : 0 ≤ E.nv false Q := norm_nonneg _
  calc ‖t‖ * E.nv false Q ≤ E.e * E.g / C * C := by gcongr
    _ = _ := by field_simp
theorem stH_In0 (hE : E.Ok) {V : E.Pot} (h : st_DBc E.j (E.H false) E.g E.B E.Cp (E.e * E.g) V) : E.In 0 V (0 : E.Act) :=
  ⟨h, stH_adm_zero, le_rfl, by have := hE.e0; have := hE.g0; positivity, by rw [stH_nK_zero]; exact zero_le, fun _ => rfl⟩

/-- 8i. -/
theorem st_8i (h3g : Spec3g) (h4b : Spec4b) (h6g : Spec6g) (h7b : Spec7b) (h7i : Spec7i) (h8b : Spec8b) : Spec8i := by
  refine st_lvl3_imp ?_ (st_lvl3_g stH_di stH_di_pos (stH_Fp_lvl h6g h7b h7i h8b (stH_P_lvl h3g h4b)))
  rintro E hE C hC ⟨⟨C₁, c1, c2, ⟨F1, F2⟩, F3⟩, hg⟩ - γ V hγ hV k hk hkn
  have hB := hE.B1; have hg0 := hE.g0; have he := hE.e0
  have hQ := F2 V (stH_DBc_self hE hV) k hk hkn
  have ok : ∀ t : ℂ, ‖t‖ < E.e * E.g / C₁ → E.Vok C₁ γ (V - t • st_Q E.w V k) := fun t ht =>
    (F1 0 _ _ (stH_In0 hE (stH_DBc_line hE hV c1 hQ ht.le)) γ hγ).2
  have k0 : ({ E with c := C₁ } : st_Env).K2ok 0 (0 : E.Act) := stH_K2ok_zero hE (by linarith) le_rfl (by positivity)
  have fam := (F3 γ).fam 1 {z | ∀ i, ‖z i‖ < E.e * E.g / C₁} 0 (fun z => V - z 0 • st_Q E.w V k) (fun _ => 0) (stH_poly_open _)
    (fun z hz => ⟨ok _ (hz 0), k0⟩) (fun x S z _ => by
      change AnalyticAt ℂ (fun z : Fin 1 → ℂ => V x S - z 0 * st_Q E.w V k x S) z
      exact analyticAt_const.sub (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt z).mul analyticAt_const)) (fun X _ φ z _ => analyticAt_const)
  have key := stH_der1 hE (f := fun t => E.fp γ (V - t • st_Q E.w V k) 0) (r := E.e * E.g / C₁) (M := C * ((1 + E.B) ^ 3 * E.g ^ 3 + 0)) (by positivity) (by positivity)
    (fun z hz => ⟨fam.1 (fun _ => z) (fun _ => hz), (F3 γ).bd 0 _ _ (ok z hz) k0⟩) fam.2
  exact ⟨key.1, key.2.trans (ENNReal.ofReal_le_ofReal (stH_di_use hE c1 c2 hg))⟩
end Rg
