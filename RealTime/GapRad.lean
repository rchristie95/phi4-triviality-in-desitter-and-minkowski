import RealTime.GapKn
import RealTime.GapRot2

/-!
# The limits of the rescaled Fourier transforms are rotation invariant

`LimK.radial`: a limit `K` of `p ↦ Fh S_n (a_n p) / Fh S_n (a_n, 0, 0, 0)` depends only on the length of `p`.  The two families of mirrors give two Stieltjes functions,
one in the frame of the axes (`LimK.ax_sti`) and one in the frame of the diagonals (`LimK.dg_sti`), and `rot_core` does the rest.
-/

open Finset Filter Topology

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel

lemma near_pi {S : Z4 → ℝ} (h : Fld S) (r s : ℝ) {u v : ℝ} (hu : |u| < Real.pi) (hv : |v| < Real.pi) :
    Fh S ![Real.pi, Real.pi, r, s] ≤ Fh S ![u + Real.pi, v + Real.pi, r, s] ∧
      Fh S ![u + Real.pi, v + Real.pi, r, s] ≤ (Real.pi / (Real.pi - |u|)) ^ 2 * (Real.pi / (Real.pi - |v|)) ^ 2 * Fh S ![Real.pi, Real.pi, r, s] := by
  have u0 := abs_nonneg u
  have v0 := abs_nonneg v
  have cc : ∀ x : ℝ, Real.cos (x + Real.pi) = Real.cos (Real.pi - |x|) := fun x => by rw [Real.cos_add_pi, Real.cos_pi_sub, Real.cos_abs]
  have e : Fh S ![u + Real.pi, v + Real.pi, r, s] = Fh S ![Real.pi - |u|, Real.pi - |v|, r, s] := Fh_cos h _ _ fun i => by
    fin_cases i; exacts [cc u, cc v, rfl, rfl]
  rw [e]
  constructor
  · refine Fh_anti h _ _ fun i => ?_
    have : ∀ x : ℝ, Real.cos Real.pi ≤ Real.cos x := fun x => by rw [Real.cos_pi]; exact Real.neg_one_le_cos x
    fin_cases i; exacts [this _, this _, le_rfl, le_rfl]
  · have a := Fh_ratio h (p := ![Real.pi - |u|, Real.pi - |v|, r, s]) (q := ![Real.pi, Real.pi - |v|, r, s]) 0 (by change 0 < Real.pi - |u|; linarith) (by change Real.pi - |u| ≤ Real.pi; linarith) le_rfl
      fun l hl => by fin_cases l; exacts [absurd rfl hl, rfl, rfl, rfl]
    have b := Fh_ratio h (p := ![Real.pi, Real.pi - |v|, r, s]) (q := ![Real.pi, Real.pi, r, s]) 1 (by change 0 < Real.pi - |v|; linarith) (by change Real.pi - |v| ≤ Real.pi; linarith) le_rfl
      fun l hl => by fin_cases l; exacts [rfl, absurd rfl hl, rfl, rfl]
    rw [mul_assoc]
    exact a.trans (mul_le_mul_of_nonneg_left b (sq_nonneg _))

section lim
variable {S : ℕ → Z4 → ℝ} {a : ℕ → ℝ} {K : (Fin 4 → ℝ) → ℝ} (L : LimK S a K)
include L

/-- The mirrors orthogonal to the axis. -/
theorem LimK.ax_sti (x y z : ℝ) : PosSti fun Z => K ![√Z, x, y, z] := fun s c hs hc => by
  have pt : ∀ w ∈ s, Tendsto (fun n => Kn (S n) (a n) ![ang (a n) w / a n, x, y, z]) atTop (𝓝 (K ![√w, x, y, z])) := fun w hw =>
    L.joint (fun h => (Real.sqrt_pos.2 (hs w hw)).ne' (by simpa using congrFun h 0)) tendsto_id
      (tendsto_pi_nhds.2 fun l => by fin_cases l; exacts [ang_lim L.apos L.lim0 w, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds])
  refine ge_of_tendsto (tendsto_finsetSum s fun w hw => (pt w hw).const_mul (c w)) ?_
  have big : ∀ᶠ n in atTop, ∀ w ∈ s, a n * √w ≤ 2 := (eventually_all_finset s).2 fun w _ => L.ev _ 2 two_pos
  filter_upwards [L.ev1, big] with n h1 h2
  have an := L.apos n
  have F0 := Fax_pos (L.fld n) (L.pos n) an (by linarith [Real.pi_gt_three])
  have k := Dir_sti (L.fld n).ax ![a n * x, a n * y, a n * z] hc (t := a n ^ 2) (by positivity) (θ := ang (a n)) fun w hw => ang_cos an.le (hs w hw).le (h2 w hw)
  have e : ∀ w, Kn (S n) (a n) ![ang (a n) w / a n, x, y, z] = TF (fun n' (y : Fin 3 → ℤ) => S n (Fin.cons n' y : Fin 4 → ℤ)) (ang (a n) w) ![a n * x, a n * y, a n * z] / Fh (S n) (ax1 (a n)) := fun w => by
    rw [← Fh_cons]
    unfold Kn
    congr 2
    ext l; fin_cases l
    · exact mul_div_cancel₀ _ an.ne'
    · rfl
    · rfl
    · rfl
  simp only [e, mul_div_assoc']
  rw [← sum_div]
  exact div_nonneg k F0.le

/-- The mirrors orthogonal to the diagonal.  The constant `b` is a limit of the values near `(π, π, 0, 0)`. -/
theorem LimK.dg_sti (y z : ℝ) : ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ ∀ x, PosSti fun Z => K ![(√Z + x) / √2, (√Z - x) / √2, y, z] + b := by
  have pi3 := Real.pi_gt_three
  have r2 : 0 < √2 := by positivity
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  set U := Ultrafilter.of (atTop : Filter ℕ) with hU
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  set P : ℕ → ℝ := fun n => Fh (S n) ![Real.pi, Real.pi, a n * y, a n * z] / Fh (S n) (ax1 (a n)) with hP
  have Pb : ∀ᶠ n in atTop, 0 ≤ P n ∧ P n ≤ 1 := L.ev1.mono fun n h1 => by
    have F0 := Fax_pos (L.fld n) (L.pos n) (L.apos n) (by linarith)
    have pp : |Real.pi| = Real.pi := abs_of_pos Real.pi_pos
    exact ⟨div_nonneg (Fh_nonneg (L.fld n) _) F0.le, (div_le_one F0).2 (Fh_ax (L.fld n) (p := ![Real.pi, Real.pi, a n * y, a n * z]) 0 (L.apos n).le (by change a n ≤ |Real.pi|; rw [pp]; linarith) pp.le)⟩
  obtain ⟨b, hb, hPb⟩ : ∃ b ∈ Set.Icc (0 : ℝ) 1, Tendsto P U (𝓝 b) := by
    have : ((U.map P : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 1) := le_principal_iff.2 (hU Pb)
    exact isCompact_Icc.ultrafilter_le_nhds _ this
  refine ⟨b, hb.1, hb.2, fun x s c hs hc => ?_⟩
  have q2p : ∀ n, 0 < √2 * a n := fun n => mul_pos r2 (L.apos n)
  have q20 : Tendsto (fun n => √2 * a n) atTop (𝓝 0) := by simpa using L.lim0.const_mul √2
  set θ : ℕ → ℝ → ℝ := fun n w => ang (√2 * a n) w with hθ
  have tl : ∀ w, Tendsto (fun n => θ n w / (√2 * a n)) atTop (𝓝 √w) := fun w => ang_lim q2p q20 w
  have t0 : ∀ w, Tendsto (fun n => θ n w) atTop (𝓝 0) := fun w => by
    have := (tl w).mul q20
    rw [mul_zero] at this
    exact this.congr fun n => div_mul_cancel₀ _ (q2p n).ne'
  -- the first term
  have pt : ∀ w ∈ s, Tendsto (fun n => Kn (S n) (a n) ![(θ n w / (√2 * a n) + x) / √2, (θ n w / (√2 * a n) - x) / √2, y, z]) U (𝓝 (K ![(√w + x) / √2, (√w - x) / √2, y, z])) := fun w hw => by
    refine (L.joint (fun h => ?_) tendsto_id (tendsto_pi_nhds.2 fun l => ?_)).mono_left hU
    · have h1 : (√w + x) / √2 = 0 := by simpa using congrFun h 0
      have h2 : (√w - x) / √2 = 0 := by simpa using congrFun h 1
      rw [div_eq_zero_iff, or_iff_left r2.ne'] at h1 h2
      have := Real.sqrt_pos.2 (hs w hw); linarith
    · fin_cases l; exacts [((tl w).add_const x).div_const _, ((tl w).sub_const x).div_const _, tendsto_const_nhds, tendsto_const_nhds]
  -- the second term
  set Q : ℕ → ℝ → ℝ := fun n w => Fh (S n) ![(θ n w + √2 * a n * x) / 2 + Real.pi, (θ n w - √2 * a n * x) / 2 + Real.pi, a n * y, a n * z] / Fh (S n) (ax1 (a n)) with hQ
  have qt : ∀ w, Tendsto (fun n => Q n w) U (𝓝 b) := fun w => by
    have u0 : Tendsto (fun n => |(θ n w + √2 * a n * x) / 2|) atTop (𝓝 0) := by simpa using (((t0 w).add (q20.mul_const x)).div_const 2).abs
    have v0 : Tendsto (fun n => |(θ n w - √2 * a n * x) / 2|) atTop (𝓝 0) := by simpa using (((t0 w).sub (q20.mul_const x)).div_const 2).abs
    have f : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) → Tendsto (fun n => (Real.pi / (Real.pi - u n)) ^ 2) atTop (𝓝 1) := fun u hu => by
      have := ((tendsto_const_nhds (x := Real.pi)).div (hu.const_sub Real.pi) (by rw [sub_zero]; exact Real.pi_ne_zero)).pow 2
      rwa [sub_zero, div_self Real.pi_ne_zero, one_pow] at this
    have up := (((f _ u0).mul (f _ v0)).mono_left hU).mul hPb
    rw [one_mul, one_mul] at up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hPb up (hU ?_) (hU ?_)
    · filter_upwards [L.ev1, u0.eventually_lt_const Real.pi_pos, v0.eventually_lt_const Real.pi_pos] with n h1 h2 h3
      exact div_le_div_of_nonneg_right (near_pi (L.fld n) _ _ h2 h3).1 (Fax_pos (L.fld n) (L.pos n) (L.apos n) (by linarith)).le
    · filter_upwards [L.ev1, u0.eventually_lt_const Real.pi_pos, v0.eventually_lt_const Real.pi_pos] with n h1 h2 h3
      have := div_le_div_of_nonneg_right (near_pi (L.fld n) (a n * y) (a n * z) h2 h3).2 (Fax_pos (L.fld n) (L.pos n) (L.apos n) (by linarith)).le
      rwa [mul_div_assoc] at this
  refine ge_of_tendsto (tendsto_finsetSum s fun w hw => ((pt w hw).add (qt w)).const_mul (c w)) (hU ?_)
  have big : ∀ᶠ n in atTop, ∀ w ∈ s, a n * (√2 * √w) ≤ 2 := (eventually_all_finset s).2 fun w _ => L.ev _ 2 two_pos
  filter_upwards [L.ev1, big] with n h1 h2
  have an := L.apos n
  have F0 := Fax_pos (L.fld n) (L.pos n) an (by linarith)
  have k := Dir_sti (L.fld n).dg ![√2 * a n * x, a n * y, a n * z] hc (t := (√2 * a n) ^ 2) (by positivity) (θ := θ n) fun w hw => ang_cos (q2p n).le (hs w hw).le (by linarith [h2 w hw])
  have e : ∀ w, Kn (S n) (a n) ![(θ n w / (√2 * a n) + x) / √2, (θ n w / (√2 * a n) - x) / √2, y, z] + Q n w
      = 2 * TF (fun n' (y : Fin 3 → ℤ) => S n (dpt n' y)) (θ n w) ![√2 * a n * x, a n * y, a n * z] / Fh (S n) (ax1 (a n)) := fun w => by
    have g : ∀ t, a n * ((t / (√2 * a n) + x) / √2) = (t + √2 * a n * x) / 2 := fun t => by
      have := an.ne'; field_simp; linear_combination (t + √2 * a n * x) * (-1) * (Real.sq_sqrt (zero_le_two (α := ℝ)))
    have g2 : (fun l => a n * (![(θ n w / (√2 * a n) + x) / √2, (θ n w / (√2 * a n) - x) / √2, y, z] : Fin 4 → ℝ) l) = ![(θ n w + √2 * a n * x) / 2, (θ n w - √2 * a n * x) / 2, a n * y, a n * z] := by
      ext l; fin_cases l
      · exact g _
      · have := g (θ n w); change a n * ((θ n w / (√2 * a n) - x) / √2) = (θ n w - √2 * a n * x) / 2
        rw [sub_div, mul_sub]; rw [add_div, mul_add] at this
        have h3 : a n * (x / √2) = √2 * a n * x / 2 := by
          rw [div_eq_mul_inv, show (√2)⁻¹ = √2 / 2 by rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff r2.ne', s2]]; ring
        linarith
      · rfl
      · rfl
    have g3 : Kn (S n) (a n) ![(θ n w / (√2 * a n) + x) / √2, (θ n w / (√2 * a n) - x) / √2, y, z] = Fh (S n) ![(θ n w + √2 * a n * x) / 2, (θ n w - √2 * a n * x) / 2, a n * y, a n * z] / Fh (S n) (ax1 (a n)) := by
      unfold Kn; rw [g2]
    rw [g3, dg_eq (L.fld n)]
    exact (add_div _ _ _).symm
  simp only [e]
  have : ∀ w, c w * (2 * TF (fun n' (y : Fin 3 → ℤ) => S n (dpt n' y)) (θ n w) ![√2 * a n * x, a n * y, a n * z] / Fh (S n) (ax1 (a n)))
      = 2 / Fh (S n) (ax1 (a n)) * (c w * TF (fun n' (y : Fin 3 → ℤ) => S n (dpt n' y)) (θ n w) ![√2 * a n * x, a n * y, a n * z]) := fun w => by ring
  simp only [this]
  rw [← mul_sum]
  exact mul_nonneg (by positivity) k

/-- The line `p₀ = ρ cos θ`, `p₁ = ρ sin θ`. -/
lemma LimK.rot1 {y z : ℝ} (yz : y ≠ 0 ∨ z ≠ 0) {r : ℝ} (r0 : 0 < r) (θ : ℝ) : K ![r * Real.cos θ, r * Real.sin θ, y, z] = K ![r, 0, y, z] := by
  have ne : ∀ u v : ℝ, (![u, v, y, z] : Fin 4 → ℝ) ≠ 0 := fun u v h => yz.elim (fun k => k (by simpa using congrFun h 2)) fun k => k (by simpa using congrFun h 3)
  obtain ⟨b, b0, b1, hb⟩ := L.dg_sti y z
  obtain ⟨d, d0, d1, j, hj⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∃ j : Fin 4, ∀ u v : ℝ, d ≤ |(![u, v, y, z] : Fin 4 → ℝ) j| := by
    rcases yz with h | h
    · exact ⟨min |y| 1, lt_min (abs_pos.2 h) one_pos, min_le_right _ _, 2, fun u v => min_le_left _ _⟩
    · exact ⟨min |z| 1, lt_min (abs_pos.2 h) one_pos, min_le_right _ _, 3, fun u v => min_le_left _ _⟩
  have bd : ∀ u v, |K ![u, v, y, z]| ≤ (1 / d) ^ 2 := fun u v => by rw [abs_of_nonneg (L.nonneg (ne u v))]; exact L.bd d0 d1 j (hj u v)
  have ct : Continuous fun p : ℝ × ℝ => K ![p.1, p.2, y, z] := L.cont.comp_continuous (f := fun p : ℝ × ℝ => (![p.1, p.2, y, z] : Fin 4 → ℝ))
    (continuous_pi fun l => by fin_cases l; exacts [continuous_fst, continuous_snd, continuous_const, continuous_const]) fun p => ne _ _
  have sw : ∀ u v, K ![v, u, y, z] = K ![u, v, y, z] := fun u v => by
    rw [← L.perm (ne u v) (Equiv.swap 0 1)]; congr 1; ext l; fin_cases l <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have ev1 : ∀ u v, K ![-u, v, y, z] = K ![u, v, y, z] := fun u v => L.even (ne _ _) fun l => by fin_cases l; exacts [abs_neg _, rfl, rfl, rfl]
  have ev2 : ∀ u v, K ![u, -v, y, z] = K ![u, v, y, z] := fun u v => L.even (ne _ _) fun l => by fin_cases l; exacts [rfl, abs_neg _, rfl, rfl]
  refine rot_core (k := fun u v => K ![u, v, y, z]) (C := (1 / d) ^ 2 + 1) (b := b) ⟨ct, fun u v => (bd u v).trans (by linarith), fun x _ => ?_⟩ ⟨?_, fun u v => ?_, fun x _ => ?_⟩ ev1 sw r θ r0
  · have := L.ax_sti x y z
    simpa only [sw] using this
  · exact (ct.comp (f := fun p : ℝ × ℝ => ((p.1 + p.2) / √2, (p.1 - p.2) / √2)) (by fun_prop)).add continuous_const
  · exact (abs_add_le _ _).trans (add_le_add (bd _ _) (by rwa [abs_of_nonneg b0]))
  · have := hb x
    have e : ∀ Z, K ![(√Z + x) / √2, (√Z - x) / √2, y, z] = K ![(x + √Z) / √2, (x - √Z) / √2, y, z] := fun Z => by
      rw [← ev2, add_comm, ← neg_div, neg_sub]
    simp only [e] at this
    exact this

lemma LimK.rot2 {x y z w : ℝ} (h : (![x, y, z, w] : Fin 4 → ℝ) ≠ 0) : K ![x, y, z, w] = K ![√(x ^ 2 + y ^ 2), 0, z, w] := by
  set c : ℂ := ⟨x, y⟩ with hc
  have nc : ‖c‖ = √(x ^ 2 + y ^ 2) := by rw [Complex.norm_def, Complex.normSq_apply]; simp only [hc, sq]
  have hx : x = ‖c‖ * Real.cos (Complex.arg c) := (Complex.norm_mul_cos_arg c).symm
  have hy : y = ‖c‖ * Real.sin (Complex.arg c) := (Complex.norm_mul_sin_arg c).symm
  rw [← nc]
  by_cases c0 : c = 0
  · have x0 : x = 0 := congrArg Complex.re c0
    have y0 : y = 0 := congrArg Complex.im c0
    rw [c0, norm_zero, x0, y0]
  have r0 : 0 < ‖c‖ := norm_pos_iff.2 c0
  generalize Complex.arg c = θ at hx hy
  generalize ‖c‖ = r at hx hy r0
  subst hx hy
  by_cases k : z ≠ 0 ∨ w ≠ 0
  · exact L.rot1 k r0 θ
  push Not at k
  obtain ⟨rfl, rfl⟩ := k
  have t : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have l : ∀ u v : ℝ, (![u, v, 0, 0] : Fin 4 → ℝ) ≠ 0 → Tendsto (fun n : ℕ => K ![u, v, 1 / (n + 1), 0]) atTop (𝓝 (K ![u, v, 0, 0])) := fun u v h =>
    ((L.cont.continuousAt (isOpen_ne.mem_nhds h)).tendsto).comp (tendsto_pi_nhds.2 fun l => by fin_cases l; exacts [tendsto_const_nhds, tendsto_const_nhds, t, tendsto_const_nhds])
  exact tendsto_nhds_unique (l _ _ h) ((l r 0 fun h => r0.ne' (by simpa using congrFun h 0)).congr fun n => (L.rot1 (Or.inl (by positivity)) r0 θ).symm)

/-- **Rotation invariance of all limits.** -/
theorem LimK.radial {p : Fin 4 → ℝ} (p0 : p ≠ 0) : K p = K (ax1 √(∑ i, p i ^ 2)) := by
  have sq : ∀ a b : ℝ, √(√(a ^ 2 + b ^ 2) ^ 2 + 0 ^ 2) = √(a ^ 2 + b ^ 2) := fun a b => by rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (Real.sqrt_nonneg _)]
  have e : p = ![p 0, p 1, p 2, p 3] := by ext l; fin_cases l <;> rfl
  have pos : 0 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 p0
    have h := sum_pos' (s := univ) (f := fun i => p i ^ 2) (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, by have : p j ≠ 0 := hj; positivity⟩
    rwa [Fin.sum_univ_four] at h
  set r1 := √(p 0 ^ 2 + p 1 ^ 2) with h1
  have q1 : r1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
  set r2 := √(r1 ^ 2 + p 2 ^ 2) with h2
  have q2 : r2 ^ 2 = r1 ^ 2 + p 2 ^ 2 := Real.sq_sqrt (by positivity)
  have nz : ∀ u v w : ℝ, 0 < u ^ 2 + v ^ 2 + w ^ 2 → (![u, v, 0, w] : Fin 4 → ℝ) ≠ 0 ∧ (![u, 0, v, w] : Fin 4 → ℝ) ≠ 0 := fun u v w k => by
    constructor <;>
    · intro h
      have a := congrFun h 0; have b := congrFun h 1; have c := congrFun h 2; have d := congrFun h 3
      simp at a b c d
      simp [*] at k
  have s1 : K ![r1, 0, p 2, p 3] = K ![r1, p 2, 0, p 3] := by
    rw [← L.perm (nz r1 (p 2) (p 3) (by rw [q1]; linarith)).1 (Equiv.swap 1 2)]; congr 1; ext l; fin_cases l <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have n3 : (![r2, 0, 0, p 3] : Fin 4 → ℝ) ≠ 0 := by have := (nz r2 0 (p 3) (by rw [q2, q1]; linarith)).1; simpa using this
  have n4 : (![r2, p 3, 0, 0] : Fin 4 → ℝ) ≠ 0 := fun h => n3 (by
    have a := congrFun h 0; have b := congrFun h 1; simp at a b; rw [a, b]; ext l; fin_cases l <;> rfl)
  have s2 : K ![r2, 0, 0, p 3] = K ![r2, p 3, 0, 0] := by
    rw [← L.perm n4 (Equiv.swap 1 3)]; congr 1; ext l; fin_cases l <;> simp [Equiv.swap_apply_of_ne_of_ne]
  calc K p = K ![p 0, p 1, p 2, p 3] := by rw [← e]
    _ = K ![r1, 0, p 2, p 3] := L.rot2 (by rwa [← e])
    _ = K ![r2, 0, 0, p 3] := by rw [s1]; exact L.rot2 (nz r1 (p 2) (p 3) (by rw [q1]; linarith)).1
    _ = K ![√(r2 ^ 2 + p 3 ^ 2), 0, 0, 0] := by rw [s2]; exact L.rot2 n4
    _ = _ := by rw [q2, q1, Fin.sum_univ_four]

end lim
end RealTime.Gap
