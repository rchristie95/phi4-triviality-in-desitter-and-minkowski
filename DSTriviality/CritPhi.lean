module

public import DSTriviality.CritTor

/-!
# The magnetization of `φ⁴` at the critical point

`phi_fam`: at the critical coupling of the mass `μ`, the masses `μ + s` are subcritical, with the bound `s^50 X^49 ≤ A` for the susceptibility.
`phi_mag`: the magnetization on tori at the critical point is small in a small field.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Src

open Spin (Law)

/-- The property `Four` does not depend on the normalisation. -/
lemma four_smul {ρ : Measure ℝ} (hρ : Law ρ) {c : ℝ≥0∞} (hc : c ≠ ∞) (h : Four ρ) : Four (c • ρ) := fun C a => by
  have := (sh_law hρ C).fin
  have e : sh C (c • ρ) = c • sh C ρ := by unfold sh; exact withDensity_smul_measure _ _
  rw [e]
  have : IsFiniteMeasure (c • sh C ρ) := Measure.smul_finite _ hc
  have e2 : ((c • sh C ρ).prod (c • sh C ρ)).prod ((c • sh C ρ).prod (c • sh C ρ)) = (c * c * (c * c)) • ((sh C ρ).prod (sh C ρ)).prod ((sh C ρ).prod (sh C ρ)) := by
    simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rw [e2, integral_smul_measure]
  exact smul_nonneg ENNReal.toReal_nonneg (h C a)

lemma four_nphi {l : ℝ} (hl : 0 < l) (mu : ℝ) : Four (GS.nphi l mu) := by
  rw [GS.nphi_smul hl]; exact four_smul (Spin.phi4_law hl mu) ENNReal.ofReal_ne_top (four_phi4 hl mu)

end DSTriviality.Src

namespace DSTriviality.Flat

open Current Src GS
open Spin (G gV Law gInf)

variable {l : ℝ}

/-- The state with the parameter `s` is the state with another mass. -/
lemma us_mass (hl : 0 < l) (mu : ℝ) {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (s h : ℝ) (f : (V → ℝ) → ℝ) :
    ∫ φ, f φ ∂us (nphi l mu) M 1 s h = ∫ φ, f φ ∂us (nphi l (mu + s)) M 1 0 h := by
  unfold us
  rw [st_evl (nphi_law hl), st_evl (nphi_law hl), ev_Ks hl, ev_Ks hl, ev_Ks hl, ev_Ks hl, add_zero]

section mass
variable (hl : 0 < l) (mu : ℝ) {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (o : V) (s h : ℝ)
include hl

lemma mg_mass : mg (nphi l mu) M 1 o s h = mg (nphi l (mu + s)) M 1 o 0 h := us_mass hl mu M s h _
lemma mg1_mass : mg1 (nphi l mu) M 1 o s h = mg1 (nphi l (mu + s)) M 1 o 0 h := by
  unfold mg1 cv; simp only [us_mass hl mu M s h]
lemma mg2_mass : mg2 (nphi l mu) M 1 o s h = mg2 (nphi l (mu + s)) M 1 o 0 h := by
  unfold mg2 k3; simp only [us_mass hl mu M s h]
lemma mgD_mass : mgD (nphi l mu) M 1 o s h = mgD (nphi l (mu + s)) M 1 o 0 h := by
  unfold mgD ct3; simp only [us_mass hl mu M s h]
lemma G_mass (x y : V) : G (nphi l mu) (Ks M 1 s) x y = G (nphi l (mu + s)) M x y := ev_Ks hl mu M s _
end mass

lemma gT_mass (hl : 0 < l) (mu : ℝ) (J : ℝ≥0) {n : ℕ} [NeZero n] (s : ℝ) (x y : To n) : G (nphi l mu) (Ks (mJ (tJ J)) 1 s) x y = gT (nphi l (mu + s)) J n x y := G_mass hl mu _ s x y

/-- The two-point function decreases in the mass. -/
lemma gV_mass (hl : 0 < l) {m m' : ℝ} (h : m ≤ m') (J : ℝ≥0) (V : Finset Z4) (x y : Z4) : gV (nphi l m') (fl J) V x y ≤ gV (nphi l m) (fl J) V x y := by
  unfold gV
  split_ifs with k
  · have e := G_mass (V := V) hl m' (fun a b : V => fl J a b) (m - m') ⟨x, k.1⟩ ⟨y, k.2⟩
    rw [add_sub_cancel] at e
    rw [← e]
    refine Spin.griffiths2 (nphi_law hl) (fun a b => fl_nonneg _ _) (fun a b => ?_) _ _
    change fl J a b ≤ fl J a b + -(m - m') * (1 : Matrix V V ℝ) a b
    rw [Matrix.one_apply]
    split_ifs <;> linarith
  · exact le_rfl

lemma SS_mass (hl : 0 < l) {m m' : ℝ} (h : m ≤ m') (J : ℝ≥0) (x : Z4) : SS (nphi l m') J x ≤ SS (nphi l m) J x :=
  iSup_mono fun V => ENNReal.ofReal_le_ofReal (gV_mass hl h J V x 0)

/-- The limit of a bound for the susceptibility. -/
lemma lim_Xi {ρ : Measure ℝ} (hρ : Law ρ) {J : ℝ≥0} (J0 : 0 < J) {s A : ℝ} (s0 : 0 < s) (A0 : 0 ≤ A) (h : ∀ J' < J, ∑' x, SS ρ J' x ≠ ∞ ∧ s ^ 50 * Xi ρ J' ^ 49 ≤ A) :
    ∑' x, SS ρ J x ≠ ∞ ∧ s ^ 50 * Xi ρ J ^ 49 ≤ A := by
  have p : 0 < s ^ 50 := pow_pos s0 _
  have nn : ∀ J' r, 0 ≤ ∑ x ∈ zb r, gV ρ (fl J') (zb r) 0 x := fun J' r => sum_nonneg fun x _ => Spin.gV_nonneg hρ fl_nonneg _ _ _
  have b : ∀ r, (∑ x ∈ zb r, gV ρ (fl J) (zb r) 0 x) ^ 49 ≤ A / s ^ 50 := fun r => by
    have c : Continuous fun J' => (∑ x ∈ zb r, gV ρ (fl J') (zb r) 0 x) ^ 49 := (continuous_finsetSum _ fun x _ => gV_cont hρ _ _ _).pow 49
    have : (𝓝[<] J).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, J0⟩
    refine le_of_tendsto (c.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio J))) ?_
    filter_upwards [self_mem_nhdsWithin] with J' hJ'
    obtain ⟨h1, h2⟩ := h J' hJ'
    rw [le_div_iff₀ p, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn _ _) ?_ 49) p.le) h2
    exact (sum_le_sum fun x _ => gV_SS (fun x => ne_top_of_le_ne_top h1 (ENNReal.le_tsum x)) _ x).trans (Xi_sum h1 _)
  have q0 : 0 ≤ A / s ^ 50 := by positivity
  set X := (A / s ^ 50) ^ (((49 : ℕ) : ℝ)⁻¹) with hX
  have X0 : 0 ≤ X := Real.rpow_nonneg q0 _
  have eX : X ^ 49 = A / s ^ 50 := Real.rpow_inv_natCast_pow q0 (by norm_num)
  obtain ⟨a1, a2⟩ := Xi_box hρ X0 fun r => le_of_pow_le_pow_left₀ (n := 49) (by norm_num) X0 ((b r).trans_eq eX.symm)
  refine ⟨a1, ?_⟩
  have := pow_le_pow_left₀ ENNReal.toReal_nonneg a2 49
  rw [eX, le_div_iff₀ p, mul_comm] at this
  exact this

/-- **`φ⁴` with a larger mass at the critical coupling.** -/
theorem phi_fam (hl : 0 < l) (mu : ℝ) : ∃ K A : ℝ, 0 < K ∧ 0 < A ∧ Fam0 (fun s => nphi l (mu + s)) (fun _ => Jc (nphi l mu)) 1 K ∧
    ∀ s ∈ Set.Ioc (0 : ℝ) 1, s ^ 50 * Xi (nphi l (mu + s)) (Jc (nphi l mu)) ^ 49 ≤ A := by
  obtain ⟨C, _, _, _, _, _, _, C0, -, -, -, F⟩ := facts_phi hl mu
  have I : ∀ m, Law (nphi l m) := fun m => nphi_law hl
  set J := Jc (nphi l mu) with hJ
  have J0 : (0 : ℝ) < J := by exact_mod_cast F.J_pos
  have up : ∀ J' ≤ J, ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ v, (SS (nphi l (mu + s)) J' v).toReal ≤ Phi4.phG0 l mu J v := fun J' hJ' s hs v => by
    have e : Phi4.phG0 l mu J v = (SS (nphi l mu) J v).toReal := by unfold Phi4.phG0; rw [phG_SS]
    rw [e]; exact ENNReal.toReal_mono (fin_phi hl mu J v) ((SS_mass hl (by linarith [hs.1]) J' v).trans (SS_le (I mu) hJ' v))
  have fam0 : ∀ J' ≤ J, (∀ s ∈ Set.Ioc (0 : ℝ) 1, ∑' x, SS (nphi l (mu + s)) J' x ≠ ∞) → Fam0 (fun s => nphi l (mu + s)) (fun _ => J') 1 (C / J) := fun J' hJ' hs =>
    ⟨fun _ _ => I _, fun _ _ => add_law_phi hl _, fun _ _ => lieb_phi hl _, hs, fun s hs => (up J' hJ' s hs 0).trans (by rw [le_div_iff₀ J0, mul_comm]; exact F.C1'),
      fun s hs v hv => (up J' hJ' s hs v).trans (by rw [div_div, mul_comm (J : ℝ), ← div_div, le_div_iff₀ J0, mul_comm]; exact F.C1 v hv)⟩
  have c0 : 0 < (SS (nphi l (mu + 1)) 0 0).toReal := by rw [← phG_SS]; exact Phi4.G_pos hl le_rfl 0
  have fam : ∀ J' < J, Fam (fun s => nphi l (mu + s)) (fun _ => J') 1 (C / J) (SS (nphi l (mu + 1)) 0 0).toReal 1 (12 * l) := fun J' hJ' => by
    have su : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∑' x, SS (nphi l (mu + s)) J' x ≠ ∞ := fun s hs =>
      ne_top_of_le_ne_top (lt_Jc (I mu) (lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu) hJ') (_root_.tsum_le_tsum fun x => SS_mass hl (by linarith [hs.1]) J' x)
    refine ⟨fam0 J' hJ'.le su, fun s hs => ?_, ?_⟩
    · exact ENNReal.toReal_mono (fin_phi hl _ _ 0) ((SS_le (I _) zero_le 0).trans (SS_mass hl (by linarith [hs.2]) J' 0))
    · intro s hs s' hs' hss n n1 _
      have H := hom_one (n := n) J' 1
      have B0 : ∀ r, 0 ≤ ∑ y, G (nphi l mu) (Ks (mJ (tJ (n := n) J')) 1 r) 0 y ^ 2 := fun r => sum_nonneg fun y _ => sq_nonneg _
      have m : ∀ r ∈ Set.Icc s' s, r ≤ 1 := fun r hr => hr.2.trans hs.2
      have XD0 : ∀ r ∈ Set.Icc s' s, 0 ≤ XD (nphi l mu) (mJ (tJ (n := n) J')) 1 0 r := fun r hr => by
        have g := phi_grow (o := (0 : To n)) hl mu (tJ_symm J') H r
        have b := B0 r
        exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans g) (by positivity)
      have w := riccati (W := fun r => ∑ y, G (nphi l mu) (Ks (mJ (tJ (n := n) J')) 1 r) 0 y) (D := fun r => XD (nphi l mu) (mJ (tJ (n := n) J')) 1 0 r)
        (c := 1 + 12 * l * ∑ y, G (nphi l mu) (Ks (mJ (tJ (n := n) J')) 1 s') 0 y ^ 2) hss (by have := B0 s'; positivity) (fun r _ => X_ds (I mu) _ 1 0 r)
        (fun r hr => sum_nonneg fun y _ => by rw [gT_mass hl]; exact gT_nonneg (I _) _ _ _) fun r hr => by
          refine (phi_grow (o := (0 : To n)) hl mu (tJ_symm J') H r).trans (mul_le_mul_of_nonneg_right ?_ (XD0 r hr))
          have := sq_anti (I mu) H (m r hr) hr.1
          gcongr
      simp only [gT_mass hl] at w
      exact w
  obtain ⟨A, A0, hA⟩ := susc (S := 1) one_pos (show 0 < C / J by positivity) c0 one_pos (show 0 ≤ 12 * l by positivity)
  have L : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∑' x, SS (nphi l (mu + s)) J x ≠ ∞ ∧ s ^ 50 * Xi (nphi l (mu + s)) J ^ 49 ≤ A := fun s hs =>
    lim_Xi (I _) (by exact_mod_cast J0) hs.1 A0.le fun J' hJ' => ⟨(fam J' hJ').sum s hs, hA _ _ (fam J' hJ') s hs⟩
  exact ⟨C / J, A, by positivity, A0, fam0 J le_rfl fun s hs => (L s hs).1, fun s hs => (L s hs).2⟩

/-- **The magnetization of `φ⁴` at the critical point.** -/
theorem phi_mag (hl : 0 < l) (mu : ℝ) {m : ℝ} (m0 : 0 < m) : ∃ h, 0 < h ∧ ∃ᶠ n : ℕ in atTop, mg (nphi l mu) (mJ (tJ (n := n + 3) (Jc (nphi l mu)))) 1 0 0 h < m := by
  obtain ⟨K, A, K0, A0, F, xi⟩ := phi_fam hl mu
  refine mag_zero (nphi_law hl) (four_nphi hl mu) (q := 1) (S := 1) (c := 24 * l) (C := 2 * (7 * (12 * l) ^ 2 + 12 * l)) one_pos one_pos (by positivity) (by positivity) K0.le A0
    (fun n => hom_one _ 1) (fun s hs n x y => gT_mass hl mu _ s x y) F xi (fun n s hs h h0 δ d0 d1 => ?_) m0
  have i := phi_hom (o := (0 : To (n + 3))) hl (mu + s) (tJ_symm (Jc (nphi l mu))) (hom_one _ 0) h0 d0.le d1
  rw [mg_mass hl, mg1_mass hl mu _ 0 s h, mg1_mass hl mu _ 0 s 0, mg2_mass hl, mgD_mass hl]
  have B0 : 0 ≤ ∑ y, G (nphi l (mu + s)) (mJ (tJ (n := n + 3) (Jc (nphi l mu)))) 0 y ^ 2 := sum_nonneg fun y _ => sq_nonneg _
  simp only [G_mass hl]
  generalize (∑ y, G (nphi l (mu + s)) (mJ (tJ (n := n + 3) (Jc (nphi l mu)))) 0 y ^ 2) = B at i B0 ⊢
  generalize mg1 (nphi l (mu + s)) (mJ (tJ (n := n + 3) (Jc (nphi l mu)))) 1 0 0 h = x1 at i ⊢
  generalize mg1 (nphi l (mu + s)) (mJ (tJ (n := n + 3) (Jc (nphi l mu)))) 1 0 0 0 = x at i ⊢
  generalize mg2 (nphi l (mu + s)) (mJ (tJ (n := n + 3) (Jc (nphi l mu)))) 1 0 0 h = x2 at i ⊢
  generalize mgD (nphi l (mu + s)) (mJ (tJ (n := n + 3) (Jc (nphi l mu)))) 1 0 0 h = D at i ⊢
  generalize mg (nphi l (mu + s)) (mJ (tJ (n := n + 3) (Jc (nphi l mu)))) 1 0 0 h = M at i ⊢
  calc _ = h * (x2 + 2 * δ * (12 * l) * (x1 ^ 2 * D)) := by ring
    _ ≤ _ := i
    _ ≤ 2 * δ ^ 2 * ((7 * (12 * l) ^ 2 + 12 * l) * (1 + B)) * x ^ 2 * M ^ 2 := by
        have : 7 * (12 * l) ^ 2 * B + 12 * l ≤ (7 * (12 * l) ^ 2 + 12 * l) * (1 + B) := by nlinarith [mul_nonneg hl.le B0, sq_nonneg l]
        gcongr
    _ = _ := by ring

end DSTriviality.Flat
