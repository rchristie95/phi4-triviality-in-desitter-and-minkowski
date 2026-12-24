module

public import DSTriviality.Susc
public import DSTriviality.HomGrow
public import DSTriviality.MagCore
public import DSTriviality.BridgeMink

/-!
# The magnetization at the critical point

`ising_mag`, `phi_mag`: on large tori at the critical coupling of the infinite lattice, the magnetization in the field `h` is less than any given `m > 0` if `h` is small.
More exactly, for every `m > 0` there is an `h > 0` such that it is less than `m` for infinitely many sizes of the torus.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current Src GS
open Spin (G gV ising ising_law Law gInf)

/-! ### The bounds that `crit_zero` needs -/

section bounds
variable {ρ : ℝ → Measure ℝ} {j : ℝ → ℝ≥0} {S K A : ℝ}

lemma small_q {S : ℝ} (S0 : 0 < S) {N : ℕ} (hN : N ≠ 0) : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q ∧ q ≤ 1 ∧ q ^ N ∈ Set.Ioc 0 S := by
  have t : Tendsto (fun q : ℝ => q ^ N) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_pow N).tendsto (0 : ℝ)
    rw [zero_pow hN] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ge_mem_nhds (zero_lt_one' ℝ)), t.eventually (ge_mem_nhds S0)] with q h1 h2 h3
  exact ⟨h1, h2, pow_pos h1 _, h3⟩

lemma xi_use (A0 : 0 < A) (xi : ∀ s ∈ Set.Ioc 0 S, s ^ 50 * Xi (ρ s) (j s) ^ 49 ≤ A) {q : ℝ} (q0 : 0 < q) (q1 : q ≤ 1) {N R : ℕ} (hN : N * 50 ≤ R * 49) (hq : q ^ N ∈ Set.Ioc 0 S) :
    Xi (ρ (q ^ N)) (j (q ^ N)) ≤ (A + 1) / q ^ R := pow_use A0 ENNReal.toReal_nonneg q0 q1 hN (xi _ hq)

lemma gV_sum_Xi (F : Fam0 ρ j S K) {s : ℝ} (hs : s ∈ Set.Ioc 0 S) (r : ℕ) : ∑ x ∈ zb r, gV (ρ s) (fl (j s)) (zb r) 0 x ≤ Xi (ρ s) (j s) :=
  (sum_le_sum fun x _ => gV_SS (fun x => ne_top_of_le_ne_top (F.sum s hs) (ENNReal.le_tsum x)) _ x).trans (Xi_sum (F.sum s hs) _)

lemma tor_X (F : Fam0 ρ j S K) (S0 : 0 < S) (A0 : 0 < A) (xi : ∀ s ∈ Set.Ioc 0 S, s ^ 50 * Xi (ρ s) (j s) ^ 49 ≤ A) {N R : ℕ} (N0 : N ≠ 0) (hN : N * 50 ≤ R * 49)
    {a : ℝ} (ha : 2 * (A + 1) ≤ a) : ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∑ y, gT (ρ (q ^ N)) (j (q ^ N)) (n + 3) 0 y ≤ a / q ^ R := by
  filter_upwards [small_q S0 N0] with q ⟨q0, q1, hq⟩
  obtain ⟨r, hr⟩ := Y_zero (F.law _ hq) (F.sum _ hq) (ε := 1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop (2 * r)] with n hn
  refine (sum_torus (F.law _ hq) _ (F.add _ hq) (F.lieb _ hq) (r := r) (by omega) hr).trans ?_
  have h := (gV_sum_Xi F hq r).trans (xi_use A0 xi q0 q1 hN hq)
  calc _ ≤ 2 * ((A + 1) / q ^ R) := by linarith
    _ = 2 * (A + 1) / q ^ R := by ring
    _ ≤ _ := div_le_div_of_nonneg_right ha (pow_nonneg q0.le _)

lemma root_use {T c B q : ℝ} (T1 : 1 ≤ T) (hc : c ≤ T) (q0 : 0 < q) (q1 : q ≤ 1) {N R : ℕ} (N0 : N ≠ 0) (hR : R ≤ 5 * N) (h : B ^ N ≤ c / q ^ R) : B ≤ T / q ^ 5 := by
  refine le_of_pow_le_pow_left₀ N0 (by positivity) (h.trans ?_)
  have e1 : T ≤ T ^ N := le_self_pow₀ T1 N0
  have e2 : q ^ (5 * N) ≤ q ^ R := pow_le_pow_of_le_one q0.le q1 hR
  rw [div_pow, ← pow_mul]
  exact div_le_div₀ (by positivity) (hc.trans e1) (pow_pos q0 _) e2

lemma tor_B (F : Fam0 ρ j S K) (S0 : 0 < S) (K0 : 0 ≤ K) (A0 : 0 < A) (xi : ∀ s ∈ Set.Ioc 0 S, s ^ 50 * Xi (ρ s) (j s) ^ 49 ≤ A) :
    ∃ b, 0 < b ∧ ∀ a, b ≤ a → ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, 1 + ∑ y, gT (ρ (q ^ 110)) (j (q ^ 110)) (n + 3) 0 y ^ 2 ≤ a / q ^ 5 := by
  obtain ⟨C, C0, hC⟩ := bub_pow K0
  set T := C * (A + 1) + 1 with hT
  have T1 : 1 ≤ T := by have : 0 < C * (A + 1) := by positivity
                        linarith
  refine ⟨1 + 4 * T, by linarith, fun a ha => ?_⟩
  filter_upwards [small_q S0 (N := 110) (by norm_num)] with q ⟨q0, q1, hq⟩
  obtain ⟨r, hr⟩ := Y_zero (F.law _ hq) (F.sum _ hq) (ε := 1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop (2 * r)] with n hn
  have h1 := sq_torus (F.law _ hq) _ (F.add _ hq) (F.lieb _ hq) (n := n + 3) (r := r) (by omega) hr
  have fin : ∀ x, SS (ρ (q ^ 110)) (j (q ^ 110)) x ≠ ∞ := fun x => ne_top_of_le_ne_top (F.sum _ hq) (ENNReal.le_tsum x)
  have h2 : ∑ x ∈ zb r, gV (ρ (q ^ 110)) (fl (j (q ^ 110))) (zb r) 0 x ^ 2 ≤ ∑ x ∈ zb r, (SS (ρ (q ^ 110)) (j (q ^ 110)) x).toReal ^ 2 :=
    sum_le_sum fun x _ => pow_le_pow_left₀ (Spin.gV_nonneg (F.law _ hq) fl_nonneg _ _ _) (gV_SS fin _ x) 2
  have h3 := (hC (fun x => (SS (ρ (q ^ 110)) (j (q ^ 110)) x).toReal) (fun x => ENNReal.toReal_nonneg) (F.up0 _ hq) (F.up _ hq) (zb r)).trans
    (mul_le_mul_of_nonneg_left ((Xi_sum (F.sum _ hq) (zb r)).trans (xi_use A0 xi q0 q1 (R := 120) (by norm_num) hq)) C0.le)
  have q5 : 0 < q ^ 5 := pow_pos q0 _
  have h4 : ∑ x ∈ zb r, (SS (ρ (q ^ 110)) (j (q ^ 110)) x).toReal ^ 2 ≤ T / q ^ 5 :=
    root_use T1 (c := C * (A + 1)) (by linarith) q0 q1 (N := 100) (R := 120) (by norm_num) (by norm_num) (h3.trans_eq (mul_div_assoc _ _ _).symm)
  have h5 : 1 ≤ 1 / q ^ 5 := (one_le_div q5).2 (pow_le_one₀ q0.le q1)
  calc _ ≤ 1 / q ^ 5 + 4 * (T / q ^ 5) := by linarith
    _ = (1 + 4 * T) / q ^ 5 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right ha q5.le

end bounds

/-- **The magnetization at the critical point**, from the bounds for the susceptibility and the inequality for the curvature. -/
theorem mag_zero {ρ₀ : Measure ℝ} (hρ : Law ρ₀) (h4 : Four ρ₀) {J : ℝ≥0} {Q : ∀ n : ℕ, Matrix (To (n + 3)) (To (n + 3)) ℝ} {q S c C K A : ℝ} (q0 : 0 < q) (S0 : 0 < S) (c0 : 0 < c)
    (C0 : 0 ≤ C) (K0 : 0 ≤ K) (A0 : 0 < A) (H : ∀ n, Hom (mJ (tJ J)) (Q n) 0 q S) {ρ : ℝ → Measure ℝ} {j : ℝ → ℝ≥0}
    (e : ∀ s ∈ Set.Icc 0 S, ∀ n x y, G ρ₀ (Ks (mJ (tJ J)) (Q n) s) x y = gT (ρ s) (j s) (n + 3) x y) (F : Fam0 ρ j S K)
    (xi : ∀ s ∈ Set.Ioc 0 S, s ^ 50 * Xi (ρ s) (j s) ^ 49 ≤ A)
    (ineq : ∀ n, ∀ s ∈ Set.Icc 0 S, ∀ h, 0 < h → ∀ δ, 0 < δ → δ ≤ 1 → h * (mg2 ρ₀ (mJ (tJ J)) (Q n) 0 s h + δ * c * (mg1 ρ₀ (mJ (tJ J)) (Q n) 0 s h ^ 2 * mgD ρ₀ (mJ (tJ J)) (Q n) 0 s h))
      ≤ C * δ ^ 2 * (1 + ∑ y, G ρ₀ (Ks (mJ (tJ J)) (Q n) s) 0 y ^ 2) * mg1 ρ₀ (mJ (tJ J)) (Q n) 0 s 0 ^ 2 * mg ρ₀ (mJ (tJ J)) (Q n) 0 s h ^ 2)
    {m : ℝ} (m0 : 0 < m) : ∃ h, 0 < h ∧ ∃ᶠ n in atTop, mg ρ₀ (mJ (tJ J)) (Q n) 0 0 h < m := by
  obtain ⟨b, b0, hb⟩ := tor_B F S0 K0 A0 xi
  set a := 2 * (A + 1) + b with ha
  have a1 : 2 * (A + 1) ≤ a := by linarith
  have a2 : b ≤ a := by linarith
  have eX : ∀ s ∈ Set.Icc 0 S, ∀ n, mg1 ρ₀ (mJ (tJ J)) (Q n) 0 s 0 = ∑ y, gT (ρ s) (j s) (n + 3) 0 y := fun s hs n => by
    rw [← G_sum_eq hρ (H n) s 0]; exact sum_congr rfl fun y _ => e s hs n 0 y
  have eB : ∀ s ∈ Set.Icc 0 S, ∀ n, ∑ y, G ρ₀ (Ks (mJ (tJ J)) (Q n) s) 0 y ^ 2 = ∑ y, gT (ρ s) (j s) (n + 3) 0 y ^ 2 := fun s hs n =>
    sum_congr rfl fun y _ => by rw [e s hs n 0 y]
  refine MagCore.crit_zero (S := S) (C0 := q) (c := c) (C := C) (a := a) S0 q0 c0 C0 (by positivity) (M := fun n => mg ρ₀ (mJ (tJ J)) (Q n) 0) (χ := fun n => mg1 ρ₀ (mJ (tJ J)) (Q n) 0)
    (χ' := fun n => mg2 ρ₀ (mJ (tJ J)) (Q n) 0) (D := fun n => mgD ρ₀ (mJ (tJ J)) (Q n) 0) (B := fun n s => 1 + ∑ y, G ρ₀ (Ks (mJ (tJ J)) (Q n) s) 0 y ^ 2)
    (Eventually.of_forall fun n => (H n).mag hρ h4 q0.le) (Eventually.of_forall fun n s hs h h0 δ d0 d1 => ?_)
    (fun n s => by have : 0 ≤ ∑ y, G ρ₀ (Ks (mJ (tJ J)) (Q n) s) 0 y ^ 2 := sum_nonneg fun y _ => sq_nonneg _
                   linarith) (Eventually.of_forall fun n s hs s' hs' hss => ?_) ?_ ?_ ?_ m0
  · have := ineq n s hs h h0 δ d0 d1
    generalize (1 + ∑ y, G ρ₀ (Ks (mJ (tJ J)) (Q n) s) 0 y ^ 2) = B at this ⊢
    generalize mg1 ρ₀ (mJ (tJ J)) (Q n) 0 s h = x1 at this ⊢
    generalize mg1 ρ₀ (mJ (tJ J)) (Q n) 0 s 0 = x at this ⊢
    generalize mg2 ρ₀ (mJ (tJ J)) (Q n) 0 s h = x2 at this ⊢
    generalize mgD ρ₀ (mJ (tJ J)) (Q n) 0 s h = D at this ⊢
    generalize mg ρ₀ (mJ (tJ J)) (Q n) 0 s h = M at this ⊢
    refine le_of_mul_le_mul_left ?_ h0
    have k : h * (δ * (c * (x1 ^ 2 * D) - C * δ * B * x ^ 2 * M ^ 2 / h)) = h * (δ * c * (x1 ^ 2 * D)) - C * δ ^ 2 * B * x ^ 2 * M ^ 2 := by field_simp
    rw [k]; linarith
  · refine add_le_add le_rfl (sum_le_sum fun y _ => pow_le_pow_left₀ ?_ ?_ 2)
    · rw [e s' hs']; unfold gT
      rcases hs'.1.eq_or_lt with z | z
      · have z' : s = 0 := le_antisymm (hss.trans_eq z.symm) hs.1
        change 0 ≤ gT (ρ s') (j s') (n + 3) 0 y
        rw [← e s' hs', ← cv_zero hρ (H n)]
        exact cv_nonneg hρ ((H n).off s' hs'.2) (fun _ => le_rfl) _ _
      · exact gT_nonneg (F.law s' ⟨z, hs'.2⟩) _ _ _
    · rw [← cv_zero hρ (H n), ← cv_zero hρ (H n)]; exact cv_anti hρ (H n) hs'.2 hss 0 y
  · filter_upwards [tor_X F S0 A0 xi (N := 100) (R := 105) (by norm_num) (by norm_num) a1, small_q S0 (N := 100) (by norm_num)] with q h ⟨_, _, hq⟩
    filter_upwards [h] with n hn
    rw [eX _ (Set.Ioc_subset_Icc_self hq)]; exact hn
  · filter_upwards [tor_X F S0 A0 xi (N := 110) (R := 120) (by norm_num) (by norm_num) a1, small_q S0 (N := 110) (by norm_num)] with q h ⟨_, _, hq⟩
    filter_upwards [h] with n hn
    rw [eX _ (Set.Ioc_subset_Icc_self hq)]; exact hn
  · filter_upwards [hb a a2, small_q S0 (N := 110) (by norm_num)] with q h ⟨_, _, hq⟩
    filter_upwards [h] with n hn
    rw [eB _ (Set.Ioc_subset_Icc_self hq)]; exact hn

/-! ### Ising spins -/

lemma sq_anti {ρ₀ : Measure ℝ} (hρ : Law ρ₀) {V : Type*} [Fintype V] [DecidableEq V] {M Q : Matrix V V ℝ} {o : V} {q S : ℝ} (H : Hom M Q o q S) {s s' : ℝ} (hs' : s' ≤ S) (hss : s ≤ s') :
    ∑ y, G ρ₀ (Ks M Q s') o y ^ 2 ≤ ∑ y, G ρ₀ (Ks M Q s) o y ^ 2 := by
  refine sum_le_sum fun y _ => ?_
  rw [← cv_zero hρ H, ← cv_zero hρ H]
  exact pow_le_pow_left₀ (cv_nonneg hρ (H.off s' hs') (fun _ => le_rfl) _ _) (cv_anti hρ H hs' hss o y) 2

/-- The couplings below the critical one. -/
noncomputable def ji (s : ℝ) : ℝ≥0 := Jc (ising 1) - s.toNNReal

lemma ji_coe {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ Jc (ising 1)) : (ji s : ℝ) = Jc (ising 1) - s := by
  unfold ji
  rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.2 h1), Real.coe_toNNReal _ h0]

lemma ji_Ks {n : ℕ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ Jc (ising 1)) : Ks (mJ (tJ (n := n) (Jc (ising 1)))) (mJ tA) s = (ji s : ℝ) • mJ tA := by
  ext x y
  simp only [Ks, Matrix.add_apply, Matrix.smul_apply, mJ, tJ, NNReal.coe_mul, smul_eq_mul, ji_coe h0 h1]; ring

lemma ji_mJ {n : ℕ} (s : ℝ) : (ji s : ℝ) • mJ tA = mJ (tJ (n := n) (ji s)) := by ext x y; simp [mJ, tJ]

lemma ising_e {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ Jc (ising 1)) {n : ℕ} [NeZero n] (x y : To n) : G (ising 1) (Ks (mJ (tJ (Jc (ising 1)))) (mJ tA) s) x y = gT (ising 1) (ji s) n x y := by
  unfold gT; rw [ji_Ks h0 h1, ji_mJ]

theorem ising_fam : ∃ K c₀ C₁ C₂ : ℝ, 0 < K ∧ 0 < c₀ ∧ 0 < C₁ ∧ 0 ≤ C₂ ∧ Fam (fun _ => ising 1) ji (Jc (ising 1) / 2) K c₀ C₁ C₂ := by
  obtain ⟨C, _, _, _, _, _, _, C0, -, -, -, F⟩ := facts_ising
  have I := ising_law 1
  set J := Jc (ising 1) with hJ
  have J0 : (0 : ℝ) < J := by exact_mod_cast F.J_pos
  have le : ∀ s ∈ Set.Ioc (0 : ℝ) (J / 2), ji s ≤ J := fun s _ => tsub_le_self
  have half : J / 2 ≤ J := half_le_self zero_le
  have up : ∀ s ∈ Set.Ioc (0 : ℝ) (J / 2), ∀ v, (SS (ising 1) (ji s) v).toReal ≤ isG0 J v := fun s hs v => by
    have e : isG0 J v = (SS (ising 1) J v).toReal := by unfold isG0; rw [isG_SS]
    rw [e]; exact ENNReal.toReal_mono (fin_ising J v) (SS_le I (le s hs) v)
  refine ⟨C / J, (SS (ising 1) (J / 2) 0).toReal, 2 / J, 2 / J * J ^ 2, by positivity, ENNReal.toReal_pos (ising_pos (by exact_mod_cast half_pos J0) 0).ne' (fin_ising _ 0),
    by positivity, by positivity, ⟨⟨fun _ _ => I, fun _ _ => add_law_ising, fun _ _ => lieb_ising, fun s hs => ?_, fun s hs => ?_, fun s hs v hv => ?_⟩, fun s hs => ?_, ?_⟩⟩
  · refine lt_Jc I lieb_ising fin_ising bdd_ising ?_
    rw [← NNReal.coe_lt_coe, ji_coe hs.1.le (by linarith [hs.2])]; linarith [hs.1]
  · refine (up s hs 0).trans ?_
    rw [le_div_iff₀ J0, mul_comm]; exact F.C1'
  · refine (up s hs v).trans ?_
    rw [div_div, mul_comm (J : ℝ), ← div_div, le_div_iff₀ J0, mul_comm]; exact F.C1 v hv
  · refine ENNReal.toReal_mono (fin_ising _ _) (SS_le I ?_ 0)
    rw [← NNReal.coe_le_coe, ji_coe hs.1.le (by linarith [hs.2])]; push_cast; linarith [hs.2]
  · intro s hs s' hs' hss n n1 _
    have H := hom_adj (n := n) J (S := J / 2) (by linarith)
    set X : ℝ → ℝ := fun s => ∑ y, G (ising 1) (Ks (mJ (tJ (n := n) J)) (mJ tA) s) 0 y with hX
    set B : ℝ → ℝ := fun s => ∑ y, G (ising 1) (Ks (mJ (tJ (n := n) J)) (mJ tA) s) 0 y ^ 2 with hB
    have m : ∀ r ∈ Set.Icc s' s, 0 ≤ r ∧ r ≤ J / 2 ∧ r ≤ J := fun r hr => ⟨hs'.1.le.trans hr.1, hr.2.trans hs.2, (hr.2.trans hs.2).trans (by linarith)⟩
    have X0 : ∀ r ∈ Set.Icc s' s, 0 ≤ X r := fun r hr => sum_nonneg fun y _ => by
      rw [ising_e (m r hr).1 (m r hr).2.2]; exact gT_nonneg I _ _ _
    have B0 : ∀ r, 0 ≤ B r := fun r => sum_nonneg fun y _ => sq_nonneg _
    have w := riccati (W := fun r => (J - r) * X r) (D := fun r => (J - r) * XD (ising 1) (mJ (tJ (n := n) J)) (mJ tA) 0 r + X r) (c := 1 + J ^ 2 * B s') hss (by have := B0 s'; positivity)
      (fun r hr => by
        refine (((hasDerivAt_id r).const_sub (J : ℝ)).mul (X_ds I (mJ (tJ (n := n) J)) (mJ tA) 0 r)).congr_deriv ?_
        simp only [id, hX]; ring)
      (fun r hr => mul_nonneg (by linarith [(m r hr).2.2]) (X0 r hr)) fun r hr => by
        have g := ising_grow (o := (0 : To n)) (fun x => tA_diag n1 x) H (ji_Ks (m r hr).1 (m r hr).2.2)
        rw [ji_coe (m r hr).1 (m r hr).2.2] at g
        change X r ^ 2 ≤ B r * ((J - r) * XD (ising 1) (mJ (tJ (n := n) J)) (mJ tA) 0 r + X r) at g
        set E := (J - r) * XD (ising 1) (mJ (tJ (n := n) J)) (mJ tA) 0 r + X r
        have b1 : B r ≤ B s' := sq_anti I H (m r hr).2.1 hr.1
        have k1 : 0 ≤ (J : ℝ) - r := by linarith [(m r hr).2.2]
        have k2 : ((J : ℝ) - r) ^ 2 ≤ J ^ 2 := pow_le_pow_left₀ k1 (by linarith [(m r hr).1]) 2
        have E0 : 0 ≤ E := by
          have x := X_ds I (mJ (tJ (n := n) J)) (mJ tA) 0 r
          have d : 0 ≤ XD (ising 1) (mJ (tJ (n := n) J)) (mJ tA) 0 r := by
            have : AntitoneOn X (Set.Iic (J / 2 : ℝ)) := fun a _ b hb hab => sum_le_sum fun y _ => by
              rw [← cv_zero I H, ← cv_zero I H]; exact cv_anti I H hb hab 0 y
            have hn : r < J / 2 ∨ r = J / 2 := (m r hr).2.1.lt_or_eq
            have := (x.hasDerivWithinAt (s := Set.Iic (J / 2 : ℝ))).derivWithin ((uniqueDiffOn_Iic _) r (m r hr).2.1) ▸ AntitoneOn.derivWithin_nonpos (x := r) this
            linarith
          exact add_nonneg (mul_nonneg k1 d) (X0 r hr)
        calc ((J - r) * X r) ^ 2 = (J - r) ^ 2 * X r ^ 2 := by ring
          _ ≤ J ^ 2 * (B s' * E) := mul_le_mul k2 (g.trans (mul_le_mul_of_nonneg_right b1 E0)) (sq_nonneg _) (by positivity)
          _ ≤ _ := by linarith
    have r1 : ∑ y, gT (ising 1) (ji s) n 0 y = X s := sum_congr rfl fun y _ => (ising_e hs.1.le (by linarith [hs.2]) 0 y).symm
    have r2 : ∑ y, gT (ising 1) (ji s') n 0 y ^ 2 = B s' := sum_congr rfl fun y _ => by rw [ising_e hs'.1.le (by linarith [hs'.2]) 0 y]
    rw [r1, r2]
    have p := X0 s (Set.right_mem_Icc.2 hss.le)
    have d : 0 ≤ s - s' := by linarith
    have k : (s - s') * X s * (J / 2) ≤ 1 + J ^ 2 * B s' := by
      refine le_trans ?_ w
      have : (J : ℝ) / 2 ≤ J - s := by linarith [hs.2]
      nlinarith [mul_nonneg d p, mul_le_mul_of_nonneg_left this (mul_nonneg d p)]
    rw [← le_div_iff₀ (by positivity)] at k
    refine k.trans_eq ?_
    field_simp

/-- **The magnetization of the Ising model at the critical point.** -/
theorem ising_mag {m : ℝ} (m0 : 0 < m) : ∃ h, 0 < h ∧ ∃ᶠ n : ℕ in atTop, mg (ising 1) (mJ (tJ (n := n + 3) (Jc (ising 1)))) (mJ tA) 0 0 h < m := by
  obtain ⟨K, c₀, C₁, C₂, K0, c0, h1, h2, F⟩ := ising_fam
  have J0 : (0 : ℝ) < Jc (ising 1) := by exact_mod_cast Jc_pos (ising_law 1) lieb_ising fin_ising bdd_ising
  obtain ⟨A, A0, hA⟩ := susc (S := Jc (ising 1) / 2) (by positivity) K0 c0 h1 h2
  refine mag_zero (ising_law 1) four_ising (q := 8) (S := Jc (ising 1) / 2) (c := Jc (ising 1)) (C := 8 * Jc (ising 1) ^ 2 * 8 ^ 2) (by norm_num) (by positivity) J0 (by positivity) K0.le A0
    (fun n => hom_adj _ (by linarith)) (fun s hs n x y => ising_e hs.1 (by linarith [hs.2]) x y) F.toFam0 (hA _ _ F) (fun n s hs h h0 δ d0 d1 => ?_) m0
  have H := hom_adj (n := n + 3) (Jc (ising 1)) (S := Jc (ising 1) / 2) (by linarith)
  have i := ising_hom (o := (0 : To (n + 3))) (fun x => tA_diag (by omega) x) H (by norm_num) (ji_Ks hs.1 (by linarith [hs.2])) h0 d0.le d1
  rw [ji_coe hs.1 (by linarith [hs.2])] at i
  have D0 := mgD_nonneg (ising_law 1) H hs.2 h0.le
  have B0 : 0 ≤ ∑ y, G (ising 1) (Ks (mJ (tJ (n := n + 3) (Jc (ising 1)))) (mJ tA) s) 0 y ^ 2 := sum_nonneg fun y _ => sq_nonneg _
  generalize (∑ y, G (ising 1) (Ks (mJ (tJ (n := n + 3) (Jc (ising 1)))) (mJ tA) s) 0 y ^ 2) = B at i B0 ⊢
  generalize mg1 (ising 1) (mJ (tJ (n := n + 3) (Jc (ising 1)))) (mJ tA) 0 s h = x1 at i ⊢
  generalize mg1 (ising 1) (mJ (tJ (n := n + 3) (Jc (ising 1)))) (mJ tA) 0 s 0 = x at i ⊢
  generalize mg2 (ising 1) (mJ (tJ (n := n + 3) (Jc (ising 1)))) (mJ tA) 0 s h = x2 at i ⊢
  generalize mgD (ising 1) (mJ (tJ (n := n + 3) (Jc (ising 1)))) (mJ tA) 0 s h = D at i D0 ⊢
  generalize mg (ising 1) (mJ (tJ (n := n + 3) (Jc (ising 1)))) (mJ tA) 0 s h = M at i ⊢
  obtain ⟨s0, s1⟩ := hs
  generalize (Jc (ising 1) : ℝ) = J at *
  have k1 : δ * J * (x1 ^ 2 * D) ≤ 2 * δ * (J - s) * (x1 ^ 2 * D) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have k2 : (J - s) ^ 2 ≤ J ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc _ ≤ h * (x2 + 2 * δ * (J - s) * (x1 ^ 2 * D)) := mul_le_mul_of_nonneg_left (by linarith) h0.le
    _ ≤ _ := i
    _ = (J - s) ^ 2 * (8 * δ ^ 2 * 8 ^ 2 * B * x ^ 2 * M ^ 2) := by ring
    _ ≤ J ^ 2 * (8 * δ ^ 2 * 8 ^ 2 * B * x ^ 2 * M ^ 2) := mul_le_mul_of_nonneg_right k2 (by positivity)
    _ ≤ J ^ 2 * (8 * δ ^ 2 * 8 ^ 2 * (1 + B) * x ^ 2 * M ^ 2) := by gcongr; linarith
    _ = _ := by ring

end DSTriviality.Flat
