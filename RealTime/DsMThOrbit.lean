import RealTime.DsMThFam

/-!
# The orbit of a test function in the static patch under complex boosts

`Wz m g z` is the vector in the one-particle space of mass `√m` of the test function `g`, in the backward light cone, moved by the complex boost `z`.  It is an orbit of the boosts for
`0 ≤ Im z ≤ π` (`orbit_sc`), at `z = 0` it is the vector `φ(f)Ω` (`Wz_zero`), and at `z = iπ` inner products are reversed (`Wz_top`).
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate RealInnerProductSpace ContDiff Matrix

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m : ℝ} {g : (Fin 4 → ℝ) → ℝ}

/-! ### Boosts -/

lemma boost_isom (s : ℝ) : Isom .dS (boost s) := by
  have h := Real.cosh_sq s
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [boost, gm, Matrix.mul_apply, Fin.sum_univ_five, Space.sgn] <;> linarith
  · change 0 < boost s 0 0
    simpa [boost] using Real.cosh_pos s

lemma boost_add (s t : ℝ) : boost (s + t) = boost s * boost t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [boost, Matrix.mul_apply, Fin.sum_univ_five, Real.cosh_add, Real.sinh_add] <;> ring

lemma boost_zero : boost 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [boost]

lemma boost_grp (km : kap m < 3 / 2) : UGroup fun s => UM m (boost s) where
  iso s x y := UM_iso km (boost_isom s) x y
  zero := by rw [boost_zero, UM_one km]
  add s t := by rw [UM_mul km (boost_isom s) (boost_isom t), boost_add]

lemma boost_lc (t : ℝ) (Z : Fin 5 → ℂ) : lc .dS (mv (boost t) Z) = Real.exp t * lc .dS Z := by
  have : (Real.exp t : ℂ) = Complex.cosh t + Complex.sinh t := by rw [Complex.cosh_add_sinh, ofReal_exp]
  rw [this]
  have k := Complex.cosh_add_sinh t
  simp [lc, mv, boost, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; linear_combination (Z 0 + Z 4) * k

lemma boost_ch (t : ℝ) (Z : Fin 5 → ℂ) (i : Fin 4) : ch .dS (mv (boost t) Z) i = Real.exp (-t) * ch .dS Z i := by
  have e : ∀ a : ℂ, a / (Real.exp t * lc .dS Z) = Real.exp (-t) * (a / lc .dS Z) := fun a => by rw [Real.exp_neg, ofReal_inv, div_mul_eq_div_div, div_right_comm, div_eq_inv_mul]
  have m : ∀ j : Fin 5, j ≠ 0 → j ≠ 4 → mv (boost t) Z j = Z j := fun j h0 h4 => by
    fin_cases j <;> simp_all [mv, boost, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  fin_cases i <;> simp only [ch, boost_lc, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e]
  · rw [m 1 (by decide) (by decide)]
  · rw [m 2 (by decide) (by decide)]
  · rw [m 3 (by decide) (by decide)]

lemma Bb_dil {a : ℂ} (ha : a ≠ 0) (ca : conj a = a) (v w : Fin 4 → ℂ) : Bb (fun i => a * v i) w = Bb v fun i => a⁻¹ * w i := by
  unfold Bb Qc
  simp only [map_mul, ca]
  have e : ∀ i, w i - a * conj (v i) = a * (a⁻¹ * w i - conj (v i)) := fun i => by field_simp
  have e' : 2 * w 0 * (a * conj (v 0)) = a ^ 2 * (2 * (a⁻¹ * w 0) * conj (v 0)) := by field_simp
  rw [e 0, e 1, e 2, e 3, e']
  congr 1
  rw [show ∀ x y u z : ℂ, (a * x) ^ 2 - (a * y) ^ 2 - (a * u) ^ 2 - (a * z) ^ 2 = a ^ 2 * (x ^ 2 - y ^ 2 - u ^ 2 - z ^ 2) from fun _ _ _ _ => by ring, mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

/-! ### Points in the tube -/

lemma sc_gap {z : ℂ} (hz : z ∈ strip Real.pi) (x : Fin 4 → ℝ) : gap (sc z x) = Real.exp (-z.re) * Real.sin z.im * (-x 0 - ‖sp x‖) := by
  have sn : 0 ≤ Real.sin z.im := Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2
  have e : spi (sc z x) = (cexp (-z)).im • sp x := by
    ext i; fin_cases i <;> simp [spi, sp, sc]
  have e0 : (sc z x 0).im = (cexp (-z)).im * x 0 := by simp [sc]
  unfold gap
  rw [e, e0, norm_smul, exp_im, norm_neg, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le sn)]; ring

lemma sin_pos' {z : ℂ} (hz : z ∈ strip' Real.pi) : 0 < Real.exp (-z.re) * Real.sin z.im := mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)

lemma sc_tb {z : ℂ} (hz : z ∈ strip' Real.pi) {x : Fin 4 → ℝ} (hx : ‖sp x‖ < -x 0) : Tb (sc z x) := by
  have := sc_gap (strip'_sub _ hz) x
  have p := mul_pos (sin_pos' hz) (sub_pos.2 hx)
  rw [← this] at p
  exact sub_pos.1 p

lemma InC.low (h : Tf g) (c : InC g) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ tsupport g, δ ≤ -x 0 - ‖sp x‖ := by
  rcases (tsupport g).eq_empty_or_nonempty with k | k
  · exact ⟨1, one_pos, fun x hx => by rw [k] at hx; exact hx.elim⟩
  have cc : Continuous fun x : Fin 4 → ℝ => -x 0 - ‖sp x‖ := by have := sp_cont; fun_prop
  obtain ⟨x0, h0, m0⟩ := h.2.isCompact.exists_isMinOn k cc.continuousOn
  exact ⟨_, sub_pos.2 (c x0 h0), fun x hx => m0 hx⟩

/-- **Inside the strip** the vector is the integral of the vectors of the points `e^{-z}x`. -/
theorem vec_eq (km : kap m < 3 / 2) (h : Tf g) (c : InC g) {z : ℂ} (hz : z ∈ strip' Real.pi) (ψ : OneP) :
    inner ℂ ψ (vec cone (Fz m g) z) = ∫ x, (g x : ℂ) * inner ℂ ψ (kM m (sc z x)) := by
  have hz' := strip'_sub _ hz
  have pi0 := Real.pi_pos
  obtain ⟨δ0, d0, hδ⟩ := c.low h
  set δ := Real.exp (-z.re) * Real.sin z.im * δ0 with hδ'
  have d1 : 0 < δ := mul_pos (sin_pos' hz) d0
  have gd : ∀ x ∈ tsupport g, δ ≤ gap (sc z x) := fun x hx => by rw [sc_gap hz']; exact mul_le_mul_of_nonneg_left (hδ x hx) (sin_pos' hz).le
  have hi : Integrable (hh g) := (hh_tf h c).int
  have I0 : Integrable (Function.uncurry fun (y : P × ℝ) x => (g x : ℂ) * (conj (ψ y.1) * ig m (sc z x) y.1 y.2)) ((cone.prod volume).prod volume) := by
    refine (((joint_int (kap_nonneg m) km (Lp.memLp ψ)).mul_prod hi.norm).const_mul ((4 * Real.pi ^ 2)⁻¹ * ‖cz z‖ * (1 + 2 / δ ^ 2))).mono' ?_ (ae_of_all _ fun y => ?_)
    · have a : AEStronglyMeasurable (fun y : (P × ℝ) × (Fin 4 → ℝ) => conj (ψ y.1.1)) ((cone.prod volume).prod volume) :=
        ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ)).comp_fst (ν := (volume : Measure ℝ))).comp_fst (ν := (volume : Measure (Fin 4 → ℝ)))
      have b : Measurable fun y : (P × ℝ) × (Fin 4 → ℝ) => ig m (sc z y.2) y.1.1 y.1.2 := by
        have c1 : Measurable fun y : (P × ℝ) × (Fin 4 → ℝ) => (cM m y.1.2 : ℂ) := (Complex.continuous_ofReal.comp ((cM_cont m).comp (by fun_prop : Continuous fun y : (P × ℝ) × (Fin 4 → ℝ) => y.1.2))).measurable
        have c4 : Measurable fun y : (P × ℝ) × (Fin 4 → ℝ) => (√‖y.1.1‖ : ℂ) := by fun_prop
        have c5 : Measurable fun y : (P × ℝ) × (Fin 4 → ℝ) => mo (sc z y.2) y.1.1 y.1.2 := by unfold mo sc; fun_prop
        have c6 : Measurable fun y : (P × ℝ) × (Fin 4 → ℝ) => amp (sc z y.2 0) := by unfold amp sc; fun_prop
        exact (c6.const_mul _).mul (c4.mul (c1.mul c5))
      exact ((Complex.measurable_ofReal.comp (h.1.continuous.measurable.comp measurable_snd)).aestronglyMeasurable).mul (a.mul b.aestronglyMeasurable)
    · simp only [Function.uncurry]
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real]
      by_cases k : g y.2 = 0
      · simp [k, hh]
      have hx := subset_tsupport _ k
      have x0 := c.neg hx
      have am : ‖amp (sc z y.2 0)‖ = ‖cz z‖ * (-y.2 0) ^ (3 / 2 : ℝ) := by
        change ‖amp (cexp (-z) * y.2 0)‖ = _
        rw [amp_sc hz' x0, norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg x0.le _)]
      have := ig_bd (m := m) (w := sc z y.2) d1 (gd _ hx) am.le y.1.1 y.1.2
      have e : ‖hh g y.2‖ = ‖g y.2‖ * (-y.2 0) ^ (3 / 2 : ℝ) := by rw [hh, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg x0.le _)]
      rw [e]
      calc _ ≤ ‖g y.2‖ * (‖ψ y.1.1‖ * ((4 * Real.pi ^ 2)⁻¹ * (‖cz z‖ * (-y.2 0) ^ (3 / 2 : ℝ)) * (1 + 2 / δ ^ 2) * Dk (kap m) y.1.1 y.1.2)) := by gcongr
        _ = _ := by ring
  rw [vec_ip ψ ((fam_sc km h c).mem hz')]
  have I1 := I0.integral_prod_left
  have e1 : ∀ y : P × ℝ, ∫ x, (g x : ℂ) * (conj (ψ y.1) * ig m (sc z x) y.1 y.2) = conj (ψ y.1) * Gz m g z y.1 y.2 := fun y => by
    unfold Gz; rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  simp only [Function.uncurry, e1] at I1
  have e2 : ∫ p, Fz m g z p * conj (ψ p) ∂cone = ∫ y : P × ℝ, (∫ x : Fin 4 → ℝ, (g x : ℂ) * (conj (ψ y.1) * ig m (sc z x) y.1 y.2)) ∂(cone.prod volume : Measure (P × ℝ)) := by
    simp only [e1]
    rw [integral_prod _ I1]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [integral_const_mul, mul_comm]; rfl
  rw [e2, integral_integral_swap I0]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  by_cases k : g x = 0
  · simp [k]
  rw [integral_const_mul, kM_pair km ψ (sc_tb hz (c x (subset_tsupport _ k)))]

lemma vec_mem (km : kap m < 3 / 2) (h : Tf g) (c : InC g) {z : ℂ} (hz : z ∈ strip Real.pi) : vec cone (Fz m g) z ∈ Ks m := by
  have cl : IsClosed (Ks m : Set OneP) := Submodule.isClosed_topologicalClosure _
  have inn : MapsTo (vec cone (Fz m g)) (strip' Real.pi) (Ks m : Set OneP) := fun z hz => by
    have q : ∀ ψ ∈ (Ks m)ᗮ, inner ℂ ψ (vec cone (Fz m g) z) = 0 := fun ψ hψ => by
      rw [vec_eq km h c hz]
      refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
      by_cases k : g x = 0
      · simp [k]
      have := (Submodule.mem_orthogonal _ _).1 hψ _ (kM_mem (m := m) (sc_tb hz (c x (subset_tsupport _ k))))
      have t : inner ℂ ψ (kM m (sc z x)) = 0 := by rw [← inner_conj_symm, this, map_zero]
      simp [t]
    have : vec cone (Fz m g) z ∈ (Ks m)ᗮᗮ := (Submodule.mem_orthogonal _ _).2 q
    rwa [Submodule.orthogonal_orthogonal_eq_closure, cl.submodule_topologicalClosure_eq] at this
  have := ((fam_sc km h c).cont_vec z hz).mono (strip'_sub _) |>.mem_closure (by rw [strip'_closure Real.pi_pos]; exact hz) inn
  rwa [cl.closure_eq] at this

open Classical in
/-- **The continued vector** in the one-particle space. -/
noncomputable def Wz (m : ℝ) (g : (Fin 4 → ℝ) → ℝ) (z : ℂ) : Ks m := if h : vec cone (Fz m g) z ∈ Ks m then ⟨_, h⟩ else 0

lemma Wz_val (km : kap m < 3 / 2) (h : Tf g) (c : InC g) {z : ℂ} (hz : z ∈ strip Real.pi) : (Wz m g z : OneP) = vec cone (Fz m g) z := by
  unfold Wz; rw [dite_eq_left (vec_mem km h c hz)]

lemma Wz_cont (km : kap m < 3 / 2) (h : Tf g) (c : InC g) : ContinuousOn (Wz m g) (strip Real.pi) :=
  continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ((continuousOn_iff_continuous_domRestrict.1 (fam_sc km h c).cont_vec).congr fun z => (Wz_val km h c z.2).symm))

lemma Wz_kd (km : kap m < 3 / 2) (h : Tf g) (c : InC g) {z : ℂ} (hz : z ∈ strip' Real.pi) {Z : Fin 5 → ℂ} (hZ : Tube .dS Z) :
    inner ℂ (kd m Z) (Wz m g z) = ∫ x, (g x : ℂ) * FM m (Bb (ch .dS Z) (sc z x)) := by
  rw [Submodule.coe_inner, Wz_val km h c (strip'_sub _ hz), kd, kv_val (ch_tube hZ), vec_eq km h c hz]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  by_cases k : g x = 0
  · simp [k]
  rw [kM_ip km (ch_tube hZ) (sc_tb hz (c x (subset_tsupport _ k)))]

lemma Wz_shift' (km : kap m < 3 / 2) (h : Tf g) (c : InC g) {z : ℂ} (hz : z ∈ strip' Real.pi) (t : ℝ) : Wz m g (z + t) = UM m (boost t) (Wz m g z) := by
  have hz' : z + t ∈ strip' Real.pi := by simpa [strip'] using hz
  rw [← sub_eq_zero]
  refine kd_orth fun Z hZ => ?_
  have hB := boost_isom (-t)
  have adj := (boost_grp km).adj t (kd m Z) (Wz m g z)
  rw [inner_sub_right, sub_eq_zero, ← adj, UM_kd km hB hZ, Wz_kd km h c hz (iso_tube hB hZ), Wz_kd km h c hz' hZ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  have e : ch .dS (mv (boost (-t)) Z) = fun i => (Real.exp t : ℂ) * ch .dS Z i := funext fun i => by rw [boost_ch, neg_neg]
  rw [e, Bb_dil (by exact_mod_cast (Real.exp_pos t).ne') (conj_ofReal _)]
  have e2 : sc (z + t) x = fun i => (Real.exp t : ℂ)⁻¹ * sc z x i := funext fun i => by
    unfold sc; rw [neg_add, Complex.exp_add, Complex.exp_neg (t : ℂ), ofReal_exp]; ring
  rw [e2]

/-- **The orbit in the strip.** -/
theorem orbit_sc (km : kap m < 3 / 2) (h : Tf g) (c : InC g) : Orbit (fun s => UM m (boost s)) Real.pi (Wz m g) where
  cont := Wz_cont km h c
  holo χ := ((fam_sc km h c).holo_vec (χ : OneP)).congr fun z hz => by rw [Submodule.coe_inner, Wz_val km h c (strip'_sub _ hz)]
  shift z hz t := by
    have sh : ContinuousOn (fun z : ℂ => Wz m g (z + t)) (strip Real.pi) := (Wz_cont km h c).comp (by fun_prop) fun z hz => by simpa [strip] using hz
    have : EqOn (fun z : ℂ => Wz m g (z + t)) (fun z => UM m (boost t) (Wz m g z)) (strip Real.pi) :=
      EqOn.of_subset_closure (s := strip' Real.pi) (fun z hz => Wz_shift' km h c hz t) sh ((UM m (boost t)).continuous.comp_continuousOn (Wz_cont km h c)) (strip'_sub _) (strip'_closure Real.pi_pos).ge
    exact this hz

/-! ### The two edges of the strip -/

/-- At `z = 0` it is the vector of the test function. -/
lemma vec_zero (m : ℝ) (g : (Fin 4 → ℝ) → ℝ) : vec cone (Fz m g) 0 = wM m g 0 := by
  have e : (fun p => ∫ t, sm m g 0 p t) = Fz m g 0 := by
    funext p
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    rw [sm_eq, Gz]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have : tpt 0 x = sc 0 x := by rw [tpt_zero]; funext i; simp [cx, sc]
    change (g x : ℂ) * ig m (tpt 0 x) p t = _
    rw [this]
  unfold vec wM
  rw [e]

lemma real_eq {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]

/-- Conjugation at real momenta. -/
lemma lap_conj (u : (Fin 4 → ℝ) → ℝ) {q q' : Fin 4 → ℂ} (h : ∀ i, q' i = -conj (q i)) : lap u q' = conj (lap u q) := by
  unfold lap
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_mul, conj_ofReal, ← Complex.exp_conj, conj_I]
  congr 2
  simp only [dt, map_sum, map_mul, conj_ofReal, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- At the upper edge the functions are the conjugates of the ones at the lower edge. -/
lemma Fz_top (c : InC g) (s : ℝ) (p : P) : Fz m g (I * Real.pi + s) p = conj (Fz m g s p) := by
  have pi0 := Real.pi_pos.le
  have i1 : I * (Real.pi : ℂ) + s ∈ strip Real.pi := ⟨by simpa using pi0, by simp⟩
  have i0 : (s : ℂ) ∈ strip Real.pi := ⟨by simp, by simpa using pi0⟩
  unfold Fz
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  have ex : cexp (-(I * Real.pi + s)) = -cexp (-(s : ℂ)) := by
    rw [neg_add, Complex.exp_add, show -(I * (Real.pi : ℂ)) = -(Real.pi * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  have cj0 : conj (cexp (-(s : ℂ))) = cexp (-(s : ℂ)) := by rw [← Complex.exp_conj]; simp
  have q : ∀ i, qz (I * Real.pi + s) p t i = -conj (qz s p t i) := fun i => by
    unfold qz; rw [ex]
    fin_cases i
    all_goals
      simp only [Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      rw [map_mul, cj0, conj_ofReal, neg_mul]
  have l : lap (hh g) (qz (I * Real.pi + s) p t) = conj (lap (hh g) (qz s p t)) := lap_conj _ q
  have cc : cz (I * Real.pi + s) = conj (cz s) := by
    unfold cz
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_sub, conj_ofReal, conj_I]; push_cast; ring
  rw [Gz_eq c i1, Gz_eq c i0, l, cc]
  simp only [map_mul, conj_ofReal]

/-- **The upper edge**: inner products are reversed. -/
theorem Wz_top (km : kap m < 3 / 2) {g' : (Fin 4 → ℝ) → ℝ} (h : Tf g) (c : InC g) (h' : Tf g') (c' : InC g') (s : ℝ) :
    inner ℂ (Wz m g (I * Real.pi)) (UM m (boost s) (Wz m g' (I * Real.pi))) = inner ℂ (UM m (boost s) (Wz m g' 0)) (Wz m g 0) := by
  have pi0 := Real.pi_pos.le
  have i0 : I * (Real.pi : ℂ) ∈ strip Real.pi := ⟨by simpa using pi0, by simp⟩
  have i1 : I * (Real.pi : ℂ) + s ∈ strip Real.pi := ⟨by simpa using pi0, by simp⟩
  have o0 : (0 : ℂ) ∈ strip Real.pi := ⟨le_rfl, pi0⟩
  have o1 : (0 : ℂ) + s ∈ strip Real.pi := ⟨by simp, by simpa using pi0⟩
  rw [← (orbit_sc km h' c').shift _ i0 s, ← (orbit_sc km h' c').shift _ o0 s, Submodule.coe_inner, Submodule.coe_inner, Wz_val km h c i0, Wz_val km h' c' i1, Wz_val km h' c' o1, Wz_val km h c o0, ip_eq, ip_eq]
  refine integral_congr_ae ?_
  have t0 := fun p => Fz_top (m := m) c 0 p
  simp only [ofReal_zero, add_zero] at t0
  filter_upwards [vec_ae ((fam_sc km h c).mem i0), vec_ae ((fam_sc km h' c').mem i1), vec_ae ((fam_sc km h' c').mem o1), vec_ae ((fam_sc km h c).mem o0)] with p h1 h2 h3 h4
  rw [h1, h2, h3, h4, Fz_top c', t0, Complex.conj_conj, zero_add, mul_comm]

end RealTime.DsM.Th
