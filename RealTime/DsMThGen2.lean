import RealTime.DsMThGen

/-!
# The derivative of the continued vectors, and the boundary of the strip

`Wz_der`: inside the strip `d/dz ⟨χ, Wz m g z⟩ = ⟨χ, Wz m (gL g) z⟩`.  `Wz_rder`: the derivative in the real time, on the boundary.  `Wz_near`: at late times the values at the boundary are approached
uniformly, also in units of the decaying function `e^{-(3/2-k)s}`.
-/

open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate ContDiff

namespace RealTime.DsM.Th

open DSTriviality.Mink
open FlatTriviality hiding cone

variable {m : ℝ} {g : (Fin 4 → ℝ) → ℝ}

lemma gL_hh (h : Tf g) (c : InC g) (x : Fin 4 → ℝ) : gL (hh g) x = hh (gL g) x + 3 / 2 * hh g x := by
  by_cases hx : x ∈ tsupport g
  · have x0 := c.neg hx
    have d1 := (h.1.differentiable (by simp) x).hasFDerivAt
    have p : HasFDerivAt (fun x : Fin 4 → ℝ => -x 0) (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt.neg
    have d2 := p.rpow_const (p := 3 / 2) (Or.inl x0.ne')
    have d : fderiv ℝ (hh g) x = _ := (d1.mul d2).fderiv
    unfold gL
    rw [d]
    have e : (-x 0) ^ (3 / 2 : ℝ) = (-x 0) ^ (3 / 2 - 1 : ℝ) * (-x 0) := by rw [← Real.rpow_add_one x0.ne']; norm_num
    simp only [hh, _root_.add_apply, _root_.smul_apply, _root_.neg_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [e]; ring
  · have a : hh g x = 0 := by rw [hh, image_eq_zero_of_notMem_tsupport hx, zero_mul]
    have b : gL (hh g) x = 0 := image_eq_zero_of_notMem_tsupport fun k => hx (hh_supp (gL_supp k))
    have c : hh (gL g) x = 0 := by rw [hh, image_eq_zero_of_notMem_tsupport fun k => hx (gL_supp k), zero_mul]
    rw [a, b, c]; ring

lemma Gz_der (h : Tf g) (c : InC g) {z : ℂ} (hz : z ∈ strip' Real.pi) (p : P) (t : ℝ) : HasDerivAt (fun z => Gz m g z p t) (Gz m (gL g) z p t) z := by
  set q : Fin 4 → ℂ := ![(‖p‖ * Real.cosh t : ℝ), (-p 0 : ℝ), (-p 1 : ℝ), (-p 2 : ℝ)] with hq
  have e : ∀ z, qz z p t = fun i => cexp (-z) * q i := fun z => by funext i; fin_cases i <;> rfl
  have gd := qz_good c (strip'_sub _ hz) p t
  have l := lap_der (hh_tf h c) q (z := z) (by rw [← e]; exact gd)
  have cd : HasDerivAt cz (-(3 / 2) * cz z) z := by
    unfold cz
    have := (((hasDerivAt_id z).const_sub ((Real.pi / 2 : ℝ) * I)).const_mul ((3 / 2 : ℝ) : ℂ)).cexp
    refine this.congr_deriv ?_
    simp only [id]; push_cast; ring
  have v : lap (gL (hh g)) (qz z p t) = lap (hh (gL g)) (qz z p t) + 3 / 2 * lap (hh g) (qz z p t) := by
    have i1 := lap_int (hS (gL_tf h) (gL_inC c)) (qz_good (gL_inC c) (strip'_sub _ hz) p t) (v := hS (gL_tf h) (gL_inC c)) subset_rfl
    have i2 := lap_int (hS h c) gd (v := hS h c) subset_rfl
    rw [hS_coe] at i1 i2
    unfold lap
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [gL_hh h c]; push_cast; ring
  simp only [← e] at l
  rw [v] at l
  have d := ((cd.const_mul (((4 * Real.pi ^ 2)⁻¹ : ℝ) : ℂ)).mul_const ((√‖p‖ : ℂ) * cM m t)).mul l
  rw [Gz_eq (gL_inC c) (strip'_sub _ hz)]
  refine (d.congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [(strip'_open _).mem_nhds hz] with w hw using Gz_eq c (strip'_sub _ hw) p t

/-- A ball in the strip with bounded real part. -/
lemma strip_ball {z0 : ℂ} (h0 : z0 ∈ strip' Real.pi) : ∃ R > 0, ∀ z ∈ Metric.ball z0 R, z ∈ strip' Real.pi ∧ |z.re| ≤ |z0.re| + 1 := by
  have o : IsOpen (strip' Real.pi ∩ {z | |z.re| < |z0.re| + 1}) := (strip'_open _).inter (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨R, R0, hR⟩ := Metric.isOpen_iff.1 o z0 ⟨h0, by simp⟩
  exact ⟨R, R0, fun z hz => ⟨(hR hz).1, (hR hz).2.le⟩⟩

lemma Gz_line (h : Tf g) (c : InC g) {w : ℂ} (hw : w ∈ strip' Real.pi) (p : P) : Continuous fun t => Gz m g w p t := by
  have pc : Continuous fun t : ℝ => ((p, t) : P × ℝ) := by fun_prop
  have := (Gz_cont (m := m) h c (strip'_sub _ hw)).comp pc
  exact this

lemma Fz_der (km : kap m < 3 / 2) (h : Tf g) (c : InC g) {z : ℂ} (hz : z ∈ strip' Real.pi) (p : P) : HasDerivAt (fun z => Fz m g z p) (Fz m (gL g) z p) z := by
  obtain ⟨R, R0, hR⟩ := strip_ball hz
  have bn := Metric.ball_mem_nhds z R0
  have D := Dk_int' (kap_nonneg m) km p
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ w ∈ Metric.ball z R, ∀ t, ‖Gz m (gL g) w p t‖ ≤ A * Dk (kap m) p t :=
    ⟨_, fun w hw t => Gz_bd (gL_tf h) (gL_inC c) (strip'_sub _ (hR w hw).1) (hR w hw).2 p t⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ t, ‖Gz m g z p t‖ ≤ B * Dk (kap m) p t := ⟨_, fun t => Gz_bd h c (strip'_sub _ hz) le_rfl p t⟩
  have c1 : ∀ w ∈ Metric.ball z R, Continuous fun t => Gz m g w p t := fun w hw => Gz_line h c (hR w hw).1 p
  have c2 : Continuous fun t => Gz m (gL g) z p t := Gz_line (gL_tf h) (gL_inC c) hz p
  have dd : ∀ t, ∀ w ∈ Metric.ball z R, HasDerivAt (fun z => Gz m g z p t) (Gz m (gL g) w p t) w := fun t w hw => Gz_der h c (hR w hw).1 p t
  have ev : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (fun t => Gz m g w p t) volume := eventually_of_mem bn fun w hw => (c1 w hw).aestronglyMeasurable
  have i0 : Integrable fun t => Gz m g z p t := (D.const_mul B).mono' (c1 z (Metric.mem_ball_self R0)).aestronglyMeasurable (ae_of_all _ hB)
  unfold Fz
  generalize Gz m (gL g) = G' at *
  generalize Gz m g = G at *
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := (volume : Measure ℝ)) (F := fun z t => G z p t) (F' := fun z t => G' z p t) (bound := fun t => A * Dk (kap m) p t) bn ev i0
    c2.aestronglyMeasurable (ae_of_all _ fun t w hw => hA w hw t) (D.const_mul A) (ae_of_all _ dd)).2

lemma Fz_le (km : kap m < 3 / 2) (h : Tf g) (c : InC g) {z : ℂ} (hz : z ∈ strip Real.pi) {R : ℝ} (hR : |z.re| ≤ R) (p : P) : ‖Fz m g z p‖ ≤ CG h c R * Ek (kap m) p := by
  unfold Fz Ek
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((Dk_int' (kap_nonneg m) km p).const_mul _) (ae_of_all _ fun t => Gz_bd h c hz hR p t)

/-- **The derivative inside the strip.** -/
theorem Wz_der (km : kap m < 3 / 2) (h : Tf g) (c : InC g) (χ : Ks m) {z : ℂ} (hz : z ∈ strip' Real.pi) : HasDerivAt (fun z => inner ℂ χ (Wz m g z)) (inner ℂ χ (Wz m (gL g) z)) z := by
  obtain ⟨R, R0, hR⟩ := strip_ball hz
  set ψ : OneP := χ.1 with hψ
  have mc : AEStronglyMeasurable (fun p => conj (ψ p)) cone := continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ)
  have F1 := fam_sc km h c
  have F2 := fam_sc km (gL_tf h) (gL_inC c)
  have bi : ∀ C : ℝ, Integrable (fun p => C * (Ek (kap m) p * ‖ψ p‖)) cone := fun C => ((Ek_mem (kap_nonneg m) km).integrable_mul (Lp.memLp ψ).norm).const_mul C
  have bd : ∀ {g : (Fin 4 → ℝ) → ℝ} (h : Tf g) (c : InC g) {w : ℂ}, w ∈ Metric.ball z R → ∀ p, ‖Fz m g w p * conj (ψ p)‖ ≤ CG h c (|z.re| + 1) * (Ek (kap m) p * ‖ψ p‖) := fun {g} h c {w} hw p => by
    rw [norm_mul, RCLike.norm_conj, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Fz_le km h c (strip'_sub _ (hR w hw).1) (hR w hw).2 p) (norm_nonneg _)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := cone) (F := fun z p => Fz m g z p * conj (ψ p)) (F' := fun z p => Fz m (gL g) z p * conj (ψ p))
    (bound := fun p => CG (gL_tf h) (gL_inC c) (|z.re| + 1) * (Ek (kap m) p * ‖ψ p‖)) (Metric.ball_mem_nhds z R0)
    (eventually_of_mem (Metric.ball_mem_nhds z R0) fun w hw => (F1.meas w (strip'_sub _ (hR w hw).1)).mul mc)
    ((bi _).mono' ((F1.meas z (strip'_sub _ hz)).mul mc) (ae_of_all _ (bd h c (Metric.mem_ball_self R0)))) ((F2.meas z (strip'_sub _ hz)).mul mc)
    (ae_of_all _ fun p w hw => bd (gL_tf h) (gL_inC c) hw p) (bi _) (ae_of_all _ fun p w hw => (Fz_der km h c (hR w hw).1 p).mul_const _)).2
  rw [Submodule.coe_inner, Wz_val km (gL_tf h) (gL_inC c) (strip'_sub _ hz), vec_ip _ (F2.mem (strip'_sub _ hz))]
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [(strip'_open _).mem_nhds hz] with w hw
  rw [Submodule.coe_inner, Wz_val km h c (strip'_sub _ hw), vec_ip _ (F1.mem (strip'_sub _ hw))]

lemma Wz_bdd (km : kap m < 3 / 2) (h : Tf g) (c : InC g) (χ : Ks m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip Real.pi, ‖inner ℂ χ (Wz m g z)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (orbit_sc km h c).bdd (boost_grp km)
  exact ⟨‖χ‖ * C, mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hC 0 ⟨le_rfl, Real.pi_pos.le⟩)), fun z hz => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _))⟩

lemma ip_cont (km : kap m < 3 / 2) (h : Tf g) (c : InC g) (χ : Ks m) : ContinuousOn (fun z => inner ℂ χ (Wz m g z)) (strip Real.pi) := continuousOn_const.inner (Wz_cont km h c)

/-- A path from the inside to a point of the boundary. -/
lemma edge_path (s : ℝ) : Tendsto (fun ε : ℝ => (s : ℂ) + ε * I) (𝓝[>] 0) (𝓝[strip Real.pi] (s : ℂ)) ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s : ℝ, (s : ℂ) + ε * I ∈ strip' Real.pi := by
  have pi0 := Real.pi_pos
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s : ℝ, (s : ℂ) + ε * I ∈ strip' Real.pi := by
    filter_upwards [Ioo_mem_nhdsGT pi0] with ε hε s using ⟨by simpa using hε.1, by simpa using hε.2⟩
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨?_, ev.mono fun ε h => strip'_sub _ (h s)⟩, ev⟩
  have := (by fun_prop : Continuous fun ε : ℝ => (s : ℂ) + ε * I).tendsto 0
  simp only [ofReal_zero, zero_mul, add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- **The derivative in the real time.** -/
theorem Wz_rder (km : kap m < 3 / 2) (h : Tf g) (c : InC g) (χ : Ks m) : HasDerivAt (fun s : ℝ => inner ℂ χ (Wz m g s)) (inner ℂ χ (Wz m (gL g) 0)) 0 := by
  have pi0 := Real.pi_pos
  have real_mem : ∀ s : ℝ, (s : ℂ) ∈ strip Real.pi := fun s => ⟨by simp, by simpa using pi0.le⟩
  set f : ℂ → ℂ := fun z => inner ℂ χ (Wz m g z) with hf
  set f' : ℂ → ℂ := fun z => inner ℂ χ (Wz m (gL g) z) with hf'
  have cf : ContinuousOn f (strip Real.pi) := ip_cont km h c χ
  have cf' : ContinuousOn f' (strip Real.pi) := ip_cont km (gL_tf h) (gL_inC c) χ
  obtain ⟨C, C0, hC⟩ := Wz_bdd km (gL_tf h) (gL_inC c) χ
  have row : ∀ ε : ℝ, (∀ s : ℝ, (s : ℂ) + ε * I ∈ strip Real.pi) → Continuous fun s : ℝ => f' (s + ε * I) := fun ε hε => cf'.comp_continuous (by fun_prop) hε
  have ftc : ∀ s : ℝ, ∫ u in (0 : ℝ)..s, f' u = f s - f 0 := fun s => by
    have ev := (edge_path 0).2
    have t1 : Tendsto (fun ε : ℝ => ∫ u in (0 : ℝ)..s, f' (u + ε * I)) (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..s, f' u)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ intervalIntegrable_const (ae_of_all _ fun u _ => ?_)
      · exact ev.mono fun ε hε => (row ε fun s => strip'_sub _ (hε s)).aestronglyMeasurable
      · exact ev.mono fun ε hε => ae_of_all _ fun u _ => hC _ (strip'_sub _ (hε u))
      · exact (cf' u (real_mem u)).tendsto.comp (edge_path u).1
    have t2 : Tendsto (fun ε : ℝ => f (s + ε * I) - f ((0 : ℝ) + ε * I)) (𝓝[>] 0) (𝓝 (f s - f 0)) := by
      have a := ((cf s (real_mem s)).tendsto.comp (edge_path s).1).sub ((cf (0 : ℝ) (real_mem 0)).tendsto.comp (edge_path 0).1)
      rw [ofReal_zero] at a
      refine a.congr fun ε => ?_
      simp only [Function.comp, ofReal_zero]
    refine tendsto_nhds_unique t1 (t2.congr' (ev.mono fun ε hε => ?_))
    have d : ∀ u ∈ uIcc 0 s, HasDerivAt (fun u : ℝ => f (u + ε * I)) (f' (u + ε * I)) u := fun u _ => by
      have a := Wz_der km h c χ (hε u)
      have b : HasDerivAt (fun u : ℝ => (u : ℂ) + ε * I) 1 u := ((hasDerivAt_id u).ofReal_comp).add_const _
      have := a.comp u b
      rw [mul_one] at this; exact this
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt d ((row ε fun s => strip'_sub _ (hε s)).intervalIntegrable _ _)).symm
  have c0 : Continuous fun u : ℝ => f' u := by simpa using row 0 (by simpa using real_mem)
  have e : (fun s : ℝ => f s) = fun s : ℝ => (∫ u in (0 : ℝ)..s, f' u) + f 0 := by funext s; rw [ftc]; ring
  rw [e]
  have := (c0.integral_hasStrictDerivAt 0 0).hasDerivAt.add_const (f 0)
  rw [ofReal_zero] at this; exact this

/-- **The approach to the boundary at late times.** -/
theorem Wz_near (km : kap m < 3 / 2) (h : Tf g) (c : InC g) (χ : Ks m) {C b : ℝ} (hC : ∀ z ∈ strip Real.pi, ‖inner ℂ χ (Wz m (gL g) z)‖ ≤ C * Real.exp (-(b * z.re))) (s : ℝ) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < Real.pi) :
    ‖inner ℂ χ (Wz m g (s + θ * I)) - inner ℂ χ (Wz m g s)‖ ≤ C * Real.exp (-(b * s)) * θ := by
  have real_mem : (s : ℂ) ∈ strip Real.pi := ⟨by simp, by simpa using (t0.trans t1).le⟩
  have t := (((ip_cont km h c χ) s real_mem).tendsto.comp (edge_path s).1).const_sub (inner ℂ χ (Wz m g (s + θ * I)))
  have mem : ∀ u ∈ Ioo 0 Real.pi, (s : ℂ) + (u : ℝ) * I ∈ strip' Real.pi := fun u hu => ⟨by simpa using hu.1, by simpa using hu.2⟩
  have C0 : 0 ≤ C * Real.exp (-(b * s)) := (norm_nonneg _).trans (by simpa using hC s real_mem)
  refine le_of_tendsto t.norm ?_
  filter_upwards [Ioo_mem_nhdsGT t0] with ε hε
  have d : ∀ u ∈ Ioo 0 Real.pi, HasDerivWithinAt (fun u : ℝ => inner ℂ χ (Wz m g (s + u * I))) (inner ℂ χ (Wz m (gL g) (s + u * I)) * I) (Ioo 0 Real.pi) u := fun u hu => by
    have a := Wz_der km h c χ (mem u hu)
    have b : HasDerivAt (fun u : ℝ => (s : ℂ) + u * I) I u := by simpa using ((hasDerivAt_id u).ofReal_comp.mul_const I).const_add (s : ℂ)
    exact (a.comp u b).hasDerivWithinAt
  have := (convex_Ioo 0 Real.pi).norm_image_sub_le_of_norm_hasDerivWithin_le d (C := C * Real.exp (-(b * s))) (fun u hu => by
    rw [norm_mul, norm_I, mul_one]; simpa using hC _ (strip'_sub _ (mem u hu))) ⟨hε.1, hε.2.trans t1⟩ ⟨t0, t1⟩
  refine this.trans (mul_le_mul_of_nonneg_left ?_ C0)
  rw [Real.norm_of_nonneg (by linarith [hε.2])]; linarith [hε.1]

end RealTime.DsM.Th
