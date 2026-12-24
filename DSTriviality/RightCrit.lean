module

public import DSTriviality.CritPhi

/-!
# Continuity from the right at the critical point

`fin_step`: in a finite system, let the magnetization in the uniform field `h` be at most `m`, for all couplings `K + s Q`, `0 ≤ s ≤ t`.  Then
`G_t(v,o) ≤ G_0(v,o) + q m² t / h² + m²`.  This follows from the concavity of the magnetization in the field.
`right_cont`: if the magnetization at the critical point vanishes with the field, then the two-point function is continuous from the right there.
`ising_right`, `phi_right`, `phi_mass`: `RightCont` for Ising spins and `φ⁴`, and `MassCont`, at the critical coupling.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin (Law Tm tm_coord ext0 sd)
open PhiFour (nsq Pos)

section fin
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Measure ℝ} (hρ : Law ρ)
include hρ

/-- The second moment increases with the field. -/
lemma sec_mono {K : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ K x y) {h : ι → ℝ} (n0 : ∀ x, 0 ≤ h x) (o y : ι) :
    ∫ φ, φ o * φ y ∂st ρ K 0 ≤ ∫ φ, φ o * φ y ∂st ρ K h := by
  have := st_prob hρ K (0 : ι → ℝ)
  have := st_prob hρ K h
  have key : ∀ o y : ι, ∫ φ, φ o * φ y ∂st ρ K 0 ≤ ∫ φ, φ o * φ y ∂st ρ K h := fun o y => by
    have k := two_pos hρ h0 (K := K) (h := h) (h' := 0) (fun _ _ => le_rfl) (fun _ => le_rfl) n0 ((Pos.coord (o, (1 : Fin 2))).mul (Pos.coord (y, 0)))
    have b := bil (μ := st ρ K h) (ν := st ρ K 0) (f := ![fun φ => φ o * φ y, fun φ => φ o, fun φ => φ y, fun _ => 1]) (g := ![fun _ => 1, fun φ => φ y, fun φ => -φ o, fun φ => -(φ o * φ y)])
      (by intro a; fin_cases a; exacts [st_int hρ _ _ ((tm_coord o).mul (tm_coord y)), st_int hρ _ _ (tm_coord o), st_int hρ _ _ (tm_coord y), integrable_const _])
      (by intro a; fin_cases a; exacts [integrable_const _, st_int hρ _ _ (tm_coord y), (st_int hρ _ _ (tm_coord o)).neg, (st_int hρ _ _ ((tm_coord o).mul (tm_coord y))).neg])
    have a1 := mn_zero hρ K o
    have a2 := mn_zero hρ K y
    unfold mn at a1 a2
    simp only [Fin.sum_univ_four, Matrix.cons_val, integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul, a1, a2, mul_zero, add_zero, integral_neg, neg_zero] at b
    have e : ∀ e : (ι → ℝ) × (ι → ℝ), sd (o, 1) e * sd (y, 0) e = e.1 o * e.1 y + e.1 o * e.2 y + e.1 y * -e.2 o + -(e.2 o * e.2 y) := fun e => by
      simp only [sd, one_ne_zero, ite_false, ite_true]; ring
    simp only [e] at k
    rw [b] at k
    linarith
  exact key o y

lemma G_field {K : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ K x y) {h : ι → ℝ} (n0 : ∀ x, 0 ≤ h x) (o y : ι) :
    Spin.G ρ K o y ≤ cv (st ρ K h) o y + mn (st ρ K h) o * mn (st ρ K h) y := by
  have a := sec_mono hρ h0 n0 o y
  have e : Spin.G ρ K o y = ∫ φ, φ o * φ y ∂st ρ K 0 := (st_ev ρ K fun φ => φ o * φ y).symm
  rw [e]; unfold cv mn; linarith

/-- The covariance at zero field. -/
lemma cv_z (K : Matrix ι ι ℝ) (o y : ι) : cv (st ρ K 0) o y = Spin.G ρ K o y := by
  have e : Spin.G ρ K o y = ∫ φ, φ o * φ y ∂st ρ K 0 := (st_ev ρ K fun φ => φ o * φ y).symm
  have a := mn_zero hρ K o
  unfold mn at a
  rw [e]; unfold cv; rw [a, zero_mul, sub_zero]

/-- Concavity of the magnetization in the field. -/
lemma conc (h4 : Four ρ) {K : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ K x y) {a b : ι → ℝ} (a0 : ∀ x, 0 ≤ a x) (b0 : ∀ x, 0 ≤ b x) (o : ι) :
    ∑ z, b z * cv (st ρ K (a + b)) o z ≤ mn (st ρ K (a + b)) o - mn (st ρ K a) o ∧ mn (st ρ K (a + b)) o - mn (st ρ K a) o ≤ ∑ z, b z * cv (st ρ K a) o z := by
  have d := mn_deriv hρ K a b o
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => mn (st ρ K (a + s • b)) o) (fun s => ∑ z, b z * cv (st ρ K (a + s • b)) o z) zero_lt_one
    (fun s _ => (d s).continuousAt.continuousWithinAt) fun s _ => d s
  rw [one_smul, zero_smul, add_zero, sub_zero, div_one] at e
  rw [← e]
  have p : ∀ x, a x ≤ (a + c • b) x := fun x => le_add_of_nonneg_right (mul_nonneg hc.1.le (b0 x))
  constructor
  · refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ghs_cov hρ h4 h0 (fun x => (a0 x).trans (p x)) (fun x => ?_) o z) (b0 z)
    exact add_le_add le_rfl (mul_le_of_le_one_left (b0 x) hc.2.le)
  · exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ghs_cov hρ h4 h0 a0 p o z) (b0 z)

/-- **The step in a finite system.** -/
theorem fin_step (h4 : Four ρ) {K Q : Matrix ι ι ℝ} (K0 : ∀ x y, x ≠ y → 0 ≤ K x y) (Q0 : ∀ x y, 0 ≤ Q x y) (Qs : ∀ x y, Q x y = Q y x) {q : ℝ} (Qr : ∀ x, ∑ y, Q x y ≤ q)
    {t h m : ℝ} (t0 : 0 ≤ t) (hh : 0 < h) (hm : ∀ s ∈ Set.Icc 0 t, ∀ x, mn (st ρ (K + s • Q) fun _ => h) x ≤ m) (v o : ι) :
    Spin.G ρ (K + t • Q) o v ≤ Spin.G ρ K o v + q * m ^ 2 * t / h ^ 2 + m ^ 2 := by
  have off : ∀ s ∈ Set.Icc 0 t, ∀ x y, x ≠ y → 0 ≤ (K + s • Q) x y := fun s hs x y hxy => add_nonneg (K0 x y hxy) (mul_nonneg hs.1 (Q0 x y))
  have hn : ∀ x : ι, 0 ≤ (fun _ => h : ι → ℝ) x := fun _ => hh.le
  have mt : t ∈ Set.Icc 0 t := ⟨t0, le_rfl⟩
  have mz : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, t0⟩
  have m0 : 0 ≤ m := (mn_nonneg hρ (off t mt) hn o).trans (hm t mt o)
  -- the magnetization is Lipschitz in the couplings
  have der : ∀ s ∈ Set.Icc 0 t, 1 / 2 * ∑ u, ∑ w, Q u w * ct3 (st ρ (K + s • Q) fun _ => h) o u w ≤ q * m ^ 2 / h := fun s hs => by
    set ν := st ρ (K + s • Q) fun _ => h
    have c0 : ∀ y, 0 ≤ cv ν o y := fun y => cv_nonneg hρ (off s hs) hn o y
    have b : ∀ u w, Q u w * ct3 ν o u w ≤ m * (Q u w * cv ν o u) + m * (Q u w * cv ν o w) := fun u w => by
      have g : k3 ν o u w ≤ 0 := ghs_three hρ h4 (off s hs) hn o u w
      have a1 := mul_le_mul_of_nonneg_right (hm s hs w) (c0 u)
      have a2 := mul_le_mul_of_nonneg_right (hm s hs u) (c0 w)
      have : ct3 ν o u w ≤ m * cv ν o u + m * cv ν o w := by rw [ct3_eq]; linarith
      have := mul_le_mul_of_nonneg_left this (Q0 u w)
      linarith
    have s1 : ∑ u, ∑ w, Q u w * cv ν o u ≤ q * ∑ u, cv ν o u := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ => by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (Qr u) (c0 u)
    have s2 : ∑ u, ∑ w, Q u w * cv ν o w = ∑ u, ∑ w, Q u w * cv ν o u := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by rw [Qs]
    have t1 : ∑ u, ∑ w, Q u w * ct3 ν o u w ≤ m * (∑ u, ∑ w, Q u w * cv ν o u) + m * ∑ u, ∑ w, Q u w * cv ν o w := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => b u w
    rw [s2] at t1
    have t2 : h * ∑ u, cv ν o u ≤ m := by
      have c := (conc hρ h4 (off s hs) (a := 0) (b := fun _ => h) (fun _ => le_rfl) hn o).1
      rw [zero_add, mn_zero hρ, sub_zero, ← Finset.mul_sum] at c
      exact c.trans (hm s hs o)
    have q0 : 0 ≤ q := (Finset.sum_nonneg fun y _ => Q0 o y).trans (Qr o)
    have t3 : ∑ u, cv ν o u ≤ m / h := by rw [le_div_iff₀ hh]; linarith
    have t4 := mul_le_mul_of_nonneg_left (s1.trans (mul_le_mul_of_nonneg_left t3 q0)) m0
    calc _ ≤ m * (q * (m / h)) := by linarith
      _ = _ := by ring
  have lip : mn (st ρ (K + t • Q) fun _ => h) o - mn (st ρ K fun _ => h) o ≤ q * m ^ 2 / h * t := by
    have d := fun s => st_derivK hρ K Q (fun _ => h) (tm_coord o) s
    have := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 t) (f := fun s : ℝ => ∫ φ, φ o ∂st ρ (K + s • Q) fun _ => h) (fun s _ => (d s).continuousAt.continuousWithinAt)
      (fun s _ => (d s).differentiableAt.differentiableWithinAt) (C := q * m ^ 2 / h) (fun s hs => by rw [(d s).deriv]; exact der s (interior_subset hs)) 0 mz t mt t0
    simp only [zero_smul, add_zero, sub_zero] at this
    exact this
  -- the field without the site `v`
  set b : ι → ℝ := Pi.single v h with hb
  set a : ι → ℝ := (fun _ => h) - b with ha
  have b0 : ∀ x, 0 ≤ b x := fun x => by
    rw [hb]; by_cases e : x = v
    · subst e; rw [Pi.single_eq_same]; exact hh.le
    · rw [Pi.single_eq_of_ne e]
  have a0 : ∀ x, 0 ≤ a x := fun x => by
    rw [ha, hb, Pi.sub_apply]; by_cases e : x = v
    · subst e; rw [Pi.single_eq_same, sub_self]
    · rw [Pi.single_eq_of_ne e, sub_zero]; exact hh.le
  have ab : a + b = fun _ => h := sub_add_cancel _ _
  have sb : ∀ f : ι → ℝ, ∑ z, b z * f z = h * f v := fun f => by
    rw [Finset.sum_eq_single v (fun z _ hz => by rw [hb, Pi.single_eq_of_ne hz, zero_mul]) fun hv => absurd (Finset.mem_univ v) hv, hb, Pi.single_eq_same]
  have c1 := (conc hρ h4 (off t mt) a0 b0 o).1
  have c2 := (conc hρ h4 K0 a0 b0 o).2
  rw [ab, sb] at c1 c2
  have c3 : cv (st ρ K a) o v ≤ Spin.G ρ K o v := by rw [← cv_z hρ]; exact ghs_cov hρ h4 K0 (fun _ => le_rfl) a0 o v
  have c4 : mn (st ρ K a) o ≤ mn (st ρ (K + t • Q) a) o := mn_mono hρ K0 (fun x y => le_add_of_nonneg_right (mul_nonneg t0 (Q0 x y))) a0 (fun _ => le_rfl) o
  have c5 := mul_le_mul_of_nonneg_left c3 hh.le
  have c6 : cv (st ρ (K + t • Q) fun _ => h) o v ≤ Spin.G ρ K o v + q * m ^ 2 * t / h ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hh
    have : h * (Spin.G ρ K o v + q * m ^ 2 * t / h ^ 2) = h * Spin.G ρ K o v + q * m ^ 2 / h * t := by field_simp
    rw [this]; linarith
  have g := G_field hρ (off t mt) hn o v
  have g2 := mul_le_mul (hm t mt o) (hm t mt v) (mn_nonneg hρ (off t mt) hn v) m0
  rw [sq m]
  rw [sq m] at c6
  linarith

/-- The magnetization in a part of the system is smaller. -/
lemma mn_embed {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ↪ κ) {K : Matrix κ κ ℝ} (K0 : ∀ x y, 0 ≤ K x y) {h : ℝ} (hh : 0 ≤ h) (x : ι) :
    mn (st ρ (fun x y => K (e x) (e y)) fun _ => h) x ≤ mn (st ρ K fun _ => h) (e x) := by
  classical
  set h' : κ → ℝ := fun a => if a ∈ Finset.univ.map e then h else 0 with hh'
  have l : ∀ φ : κ → ℝ, lin h' φ = lin (fun _ => h) fun x => φ (e x) := fun φ => by
    unfold lin
    simp only [hh', ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_map]
  have E : mn (st ρ (fun x y => K (e x) (e y)) fun _ => h) x = mn (st ρ (ext0 e K) h') (e x) := by
    refine (st_evl hρ (fun x y => K (e x) (e y)) (fun _ => h) fun φ => φ x).trans (Eq.trans ?_ (st_evl hρ (ext0 e K) h' fun φ => φ (e x)).symm)
    simp only [l]
    rw [Spin.ev_ext0 hρ e K fun φ => φ x * Real.exp (lin (fun _ => h) φ), Spin.ev_ext0 hρ e K fun φ => Real.exp (lin (fun _ => h) φ)]
  rw [E]
  refine mn_mono hρ (fun a b _ => ?_) (fun a b => ?_) (fun a => ?_) (fun a => ?_) (e x)
  · unfold ext0; split_ifs; exacts [K0 _ _, le_rfl]
  · unfold ext0; split_ifs; exacts [le_rfl, K0 _ _]
  · simp only [hh']; split_ifs; exacts [hh, le_rfl]
  · simp only [hh']; split_ifs; exacts [le_rfl, hh]

end fin

/-- The base point of the couplings can be moved. -/
lemma Hom.shift {ι : Type*} [Fintype ι] [DecidableEq ι] {M Q : Matrix ι ι ℝ} {o : ι} {q : ℝ} (H : Hom M Q o q 0) (t : ℝ) : Hom (Ks M Q (-t)) Q o q t where
  tr x := by
    obtain ⟨σ, h, p⟩ := H.tr x
    exact ⟨σ, h, fun a b => by simp only [Ks, Matrix.add_apply, Matrix.smul_apply, p.1, p.2], p.2⟩
  Q0 := H.Q0
  sy := H.sy
  row := H.row
  off s hs x y hxy := by
    have := H.off (s - t) (by linarith) x y hxy
    simp only [Ks, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    linarith

lemma Ks_shift {ι : Type*} (M Q : Matrix ι ι ℝ) (t s : ℝ) : Ks (Ks M Q (-t)) Q s = Ks M Q (s - t) := by
  ext x y; simp only [Ks, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- The magnetization slightly above the critical point. -/
lemma mag_shift {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Measure ℝ} (hρ : Law ρ) (h4 : Four ρ) {M Q : Matrix ι ι ℝ} {o : ι} {q : ℝ} (q0 : 0 ≤ q) (H : Hom M Q o q 0) {t h m : ℝ} (t0 : 0 ≤ t)
    (hh : 0 < h) (m0 : 0 < m) (hm : mg ρ M Q o 0 h < 2 * m) (ht : 4 * m * q * t ≤ h) : mg ρ M Q o (-t) h ≤ 4 * m := by
  by_contra c
  have A := (H.shift t).mag hρ h4 q0
  have e : ∀ s, mg ρ (Ks M Q (-t)) Q o s h = mg ρ M Q o (s - t) h := fun s => by unfold mg us; rw [Ks_shift]
  have := MagCore.keep A (s := t) ⟨t0, le_rfl⟩ hh m0 (by rw [e, zero_sub]; exact (not_le.1 c).le) ht
  rw [e, sub_self] at this
  linarith

end DSTriviality.Src

namespace DSTriviality.Flat

open Current Src GS
open Spin (G gV ising ising_law Law gInf)

variable {ρ : Measure ℝ} {J : ℝ≥0}

/-- **Continuity from the right.** -/
theorem right_cont (hρ : Law ρ) (h4 : Four ρ) (fin : ∀ x, SS ρ J x ≠ ∞) {q : ℝ} (q0 : 0 < q) {Q : Z4 → Z4 → ℝ} (Q0 : ∀ x y, 0 ≤ Q x y) (Qs : ∀ x y, Q x y = Q y x)
    {T : ∀ n : ℕ, Matrix (To (n + 3)) (To (n + 3)) ℝ} (H : ∀ n, Hom (mJ (tJ J)) (T n) 0 q 0)
    {w : ℕ} (QT : ∀ (n r : ℕ) (hn : 2 * r + 1 < n + 3), 2 * r + w < n + 3 → ∀ (x y : (zb r : Finset Z4)), T n (bxe hn x) (bxe hn y) = Q x y)
    (hm : ∀ m, 0 < m → ∃ h, 0 < h ∧ ∃ᶠ n in atTop, mg ρ (mJ (tJ J)) (T n) 0 0 h < m) (v : Z4) :
    Tendsto (fun t : ℝ => (gInf ρ (fun x y => fl J x y + t * Q x y) v 0).toReal) (𝓝[≥] 0) (𝓝 (SS ρ J v).toReal) := by
  have K0 : ∀ t : ℝ, 0 ≤ t → ∀ x y, 0 ≤ fl J x y + t * Q x y := fun t t0 x y => add_nonneg (fl_nonneg x y) (mul_nonneg t0 (Q0 x y))
  -- the bound in every box
  have main : ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → gInf ρ (fun x y => fl J x y + t * Q x y) v 0 ≤ ENNReal.ofReal ((SS ρ J v).toReal + ε) := fun ε ε0 => by
    set μ := min 1 (ε / 32) with hμ
    have μ0 : 0 < μ := lt_min one_pos (by positivity)
    have μ1 : (4 * μ) ^ 2 ≤ ε / 2 := by
      have a1 : μ ≤ 1 := min_le_left _ _
      have a2 : μ ≤ ε / 32 := min_le_right _ _
      nlinarith
    obtain ⟨h, h0, fr⟩ := hm (2 * μ) (by positivity)
    set t₀ := min (h / (4 * μ * q)) (ε / 2 * h ^ 2 / (q * (4 * μ) ^ 2)) with ht
    refine ⟨t₀, by positivity, fun t t0 tt => iSup_le fun V => ENNReal.ofReal_le_ofReal ?_⟩
    have b1 : 4 * μ * q * t ≤ h := by
      have := tt.trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have b2 : q * (4 * μ) ^ 2 * t / h ^ 2 ≤ ε / 2 := by
      have := tt.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      rw [div_le_iff₀ (by positivity)]; linarith
    -- a box that contains `V`, inside a large torus
    set r := (insert v V).sup nrm with hr
    have VB : V ⊆ zb r := fun x hx => mem_zb.2 (le_sup (mem_insert_of_mem hx))
    have vB : v ∈ zb r := mem_zb.2 (le_sup (mem_insert_self _ _))
    have oB : (0 : Z4) ∈ zb r := mem_zb.2 (by rw [nrm_zero]; exact Nat.zero_le _)
    refine (Spin.gV_mono hρ (K0 t t0) VB v 0).trans ?_
    obtain ⟨n, hn1, hn2⟩ := (fr.and_eventually (eventually_ge_atTop (2 * r + w))).exists
    have hn : 2 * r + 1 < n + 3 := by omega
    have hw : 2 * r + w < n + 3 := by omega
    let K : Matrix (zb r : Finset Z4) (zb r : Finset Z4) ℝ := fun x y => fl J x y
    let Q' : Matrix (zb r : Finset Z4) (zb r : Finset Z4) ℝ := fun x y => Q x y
    have mb : ∀ s ∈ Set.Icc 0 t, ∀ x, mn (st ρ (K + s • Q') fun _ => h) x ≤ 4 * μ := fun s hs x => by
      have e : (K + s • Q') = fun x y => Ks (mJ (tJ J)) (T n) (-s) (bxe hn x) (bxe hn y) := by
        ext x y
        simp only [Ks, Matrix.add_apply, Matrix.smul_apply, neg_neg, QT n r hn hw, fl_box]
        rfl
      rw [e]
      refine (mn_embed hρ (bxe hn) (K := Ks (mJ (tJ J)) (T n) (-s)) (fun a b => ?_) h0.le x).trans ?_
      · simp only [Ks, Matrix.add_apply, Matrix.smul_apply, neg_neg]
        exact add_nonneg (NNReal.coe_nonneg _) (mul_nonneg hs.1 ((H n).Q0 a b))
      · rw [show mn (st ρ (Ks (mJ (tJ J)) (T n) (-s)) fun _ => h) (bxe hn x) = mg ρ (mJ (tJ J)) (T n) 0 (-s) h from mn_eq hρ (H n) (-s) h _]
        refine mag_shift hρ h4 q0.le (H n) hs.1 h0 μ0 hn1 (le_trans ?_ b1)
        exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
    have key := fin_step hρ h4 (K := K) (Q := Q') (fun x y _ => fl_nonneg _ _) (fun x y => Q0 _ _) (fun x y => Qs _ _) (q := q) (fun x => ?_) t0 h0 mb ⟨v, vB⟩ ⟨0, oB⟩
    · have g1 : gV ρ (fun x y => fl J x y + t * Q x y) (zb r) v 0 = G ρ (K + t • Q') ⟨0, oB⟩ ⟨v, vB⟩ := by
        rw [Spin.G_symm]; unfold gV; rw [dite_eq_left ⟨vB, oB⟩]; rfl
      have g2 : G ρ K ⟨0, oB⟩ ⟨v, vB⟩ ≤ (SS ρ J v).toReal := by
        have := gV_SS fin (zb r) v
        unfold gV at this
        rwa [dite_eq_left ⟨oB, vB⟩] at this
      rw [g1]; linarith
    · have := (H n).row (bxe hn x)
      refine le_trans ?_ this
      have e : ∑ y, Q' x y = ∑ y, T n (bxe hn x) (bxe hn y) := sum_congr rfl fun y _ => (QT n r hn hw x y).symm
      rw [e, ← sum_map univ (bxe hn) fun y => T n (bxe hn x) y]
      exact sum_le_univ_sum_of_nonneg fun y => (H n).Q0 _ _
  have low : ∀ t : ℝ, 0 ≤ t → SS ρ J v ≤ gInf ρ (fun x y => fl J x y + t * Q x y) v 0 := fun t t0 =>
    Spin.gInf_le hρ fl_nonneg (fun x y => le_add_of_nonneg_right (mul_nonneg t0 (Q0 x y))) v 0
  have s0 : 0 ≤ (SS ρ J v).toReal := ENNReal.toReal_nonneg
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨t₀, p, hp⟩ := main 1 one_pos
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ge_mem_nhds p)] with t t0 tt
    exact ha.trans_le (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hp t t0 tt)) (low t t0))
  · obtain ⟨t₀, p, hp⟩ := main ((a - (SS ρ J v).toReal) / 2) (by linarith)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ge_mem_nhds p)] with t t0 tt
    have := ENNReal.toReal_le_of_le_ofReal (by linarith) (hp t t0 tt)
    linarith

/-! ### The three cases -/

open Classical in
/-- The adjacency matrix of the lattice. -/
noncomputable def zA (x y : Z4) : ℝ := if Spin.nn x y then 1 else 0

lemma zA_box (n r : ℕ) (hn : 2 * r + 1 < n + 3) (x y : (zb r : Finset Z4)) : mJ tA (bxe hn x) (bxe hn y) = zA x y := by
  change ((tA (pr (n + 3) x) (pr (n + 3) y) : ℝ≥0) : ℝ) = _
  have k := nn_box hn (mem_zb.1 x.2) (mem_zb.1 y.2)
  unfold tA zA
  by_cases h : Spin.nn x.1 y.1
  · rw [ite_eq_left h, ite_eq_left (k.2 h), NNReal.coe_one]
  · rw [ite_eq_right h, ite_eq_right (mt k.1 h), NNReal.coe_zero]

/-- Continuity from the right in the coupling. -/
theorem right_J (hρ : Law ρ) (h4 : Four ρ) (fin : ∀ x, SS ρ J x ≠ ∞) (hm : ∀ m, 0 < m → ∃ h, 0 < h ∧ ∃ᶠ n : ℕ in atTop, mg ρ (mJ (tJ (n := n + 3) J)) (mJ tA) 0 0 h < m) (v : Z4) :
    Tendsto (fun J' : ℝ≥0 => (SS ρ J' v).toReal) (𝓝[≥] J) (𝓝 (SS ρ J v).toReal) := by
  have c := right_cont hρ h4 fin (q := 8) (by norm_num) (Q := zA) (fun x y => by unfold zA; split_ifs <;> norm_num) (fun x y => by unfold zA; rw [Spin.nn_symm])
    (T := fun n => mJ tA) (fun n => hom_adj J J.2) (w := 0) (fun n r hn _ x y => zA_box n r hn x y) hm v
  have u : Tendsto (fun J' : ℝ≥0 => (J' : ℝ) - J) (𝓝[≥] J) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (NNReal.continuous_coe.tendsto J).sub_const (J : ℝ)
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with J' hJ'
      exact sub_nonneg.2 (NNReal.coe_le_coe.2 hJ')
  refine (c.comp u).congr fun J' => ?_
  have e : (fun x y => fl J x y + ((J' : ℝ) - J) * zA x y) = fl J' := by
    ext x y; unfold fl zA; split_ifs <;> ring
  simp only [Function.comp, e]; rfl

/-- **Ising spins: continuity from the right at the critical coupling.** -/
theorem ising_right : RightCont (Jc (ising 1)) := fun v => by
  have h := right_J (ising_law 1) four_ising (fin_ising _) (fun m m0 => ising_mag m0) v
  have e : ∀ J, isG0 J v = (SS (ising 1) J v).toReal := fun J => by unfold isG0; rw [isG_SS]
  simp only [e]; exact h

/-- **`φ⁴`: continuity from the right at the critical coupling.** -/
theorem phi_right {l : ℝ} (hl : 0 < l) (mu : ℝ) : Phi4.RightCont l mu (Jc (nphi l mu)) := fun v => by
  have h := right_J (nphi_law hl) (four_nphi hl mu) (fin_phi hl mu _) (fun m m0 => by
    obtain ⟨h, h0, fr⟩ := phi_mag hl mu m0
    refine ⟨h, h0, fr.mono fun n hn => ?_⟩
    unfold mg us at hn ⊢
    rw [Ks0] at hn ⊢
    exact hn) v
  have e : ∀ J, Phi4.phG0 l mu J v = (SS (nphi l mu) J v).toReal := fun J => by unfold Phi4.phG0; rw [phG_SS]
  simp only [e]; exact h

/-- **`φ⁴`: continuity from the left in the mass at the critical point.** -/
theorem phi_mass {l : ℝ} (hl : 0 < l) (mu : ℝ) : Phi4.MassCont l mu (Jc (nphi l mu)) := fun v => by
  classical
  set J := Jc (nphi l mu)
  have c := right_cont (nphi_law hl) (four_nphi hl mu) (fin_phi hl mu J) (q := 1) one_pos (Q := fun x y => if x = y then 1 else 0) (fun x y => by split_ifs <;> norm_num) (fun x y => by simp only [eq_comm])
    (T := fun n => 1) (fun n => hom_one J 0) (w := 0) (fun n r hn _ x y => by rw [Matrix.one_apply]; simp only [EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff]) (fun m m0 => phi_mag hl mu m0) v
  have u : Tendsto (fun m : ℝ => mu - m) (𝓝[≤] mu) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (tendsto_id (x := 𝓝 mu)).const_sub mu
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact sub_nonneg.2 (Set.mem_Iic.1 hm)
  have e : ∀ m, Phi4.phG0 l m J v = (SS (nphi l m) J v).toReal := fun m => by unfold Phi4.phG0; rw [phG_SS]
  simp only [e]
  refine (c.comp u).congr fun m => congrArg ENNReal.toReal ?_
  unfold SS gInf
  refine iSup_congr fun V => congrArg ENNReal.ofReal ?_
  unfold gV
  split_ifs with k
  · have g := G_mass (V := V) hl mu (fun a b : V => fl J a b) (m - mu) ⟨v, k.1⟩ ⟨0, k.2⟩
    rw [add_sub_cancel] at g
    rw [← g]
    congr 1
    ext a b
    change fl J a b + (mu - m) * (if (a : Z4) = b then 1 else 0) = fl J a b + -(m - mu) * (1 : Matrix V V ℝ) a b
    rw [Matrix.one_apply]
    simp only [Subtype.ext_iff, neg_sub]
  · rfl

end DSTriviality.Flat
