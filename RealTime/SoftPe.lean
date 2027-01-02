import RealTime.SoftPd
/-!
# Flows of finite length as backgrounds

`Dt` collects what is used about the critical flow up to a scale `J`: it holds for the flows on all tori, for their restrictions to smaller
tori and for the limit flow.
-/
open Finset Filter MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace RealTime.Soft.P
open Rg sY_Idx

/-- A flow up to the scale `J`, in the coordinates `(g, z, ν)`. -/
structure Dt (Nc L N J : ℕ) [NeZero L] (Cp C σ m2 : ℝ) (G : ℕ → ℝ) (W : ℕ → ℝ × ℝ × ℝ) : Prop where
  hJ : J + 2 ≤ N
  t : crL_Tor L N σ m2
  pos : ∀ j ≤ J, 0 < G j
  ra : ∀ j < J, G j / 2 ≤ G (j + 1) ∧ G (j + 1) ≤ G j
  dm : ∀ j ≤ J, crL_Dm L j Cp (G j) (W j)
  near : ∀ j ≤ J, |(W j).1 - G j| ≤ C * (G j ^ 2 * |Real.log (G j)|)
  st : ∀ j < J, |(W (j + 1)).1 - (W j).1| ≤ C * G j ^ 2
  nu : ∀ j ≤ J, |(W j).2.2| ≤ C * G j / (L : ℝ) ^ (2 * j)
  step : ∀ j < J, W (j + 1) = crL_vp Nc L N σ m2 j (W j) (crL_K Nc L N σ m2 W j)

/-- The counterterms along the flow. -/
noncomputable def gW (Nc L N : ℕ) [NeZero L] (σ m2 : ℝ) (W : ℕ → ℝ × ℝ × ℝ) (j : ℕ) : ℂ :=
  crit_gam (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (crit_V (W j)) (crL_K Nc L N σ m2 W j)

section
variable {Nc L N N' J : ℕ} [NeZero L] {q : st_Prm} {Cp CR A C1 C2 M gs c B σ m2 C Cb : ℝ} {G : ℕ → ℝ} {W : ℕ → ℝ × ℝ × ℝ}

theorem Dt.anti (D : Dt Nc L N J Cp C σ m2 G W) : ∀ i n, i + n ≤ J → G (i + n) ≤ G i := fun i n => by
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih => intro h; exact (D.ra (i + n) (by omega)).2.trans (ih (by omega))
theorem Dt.le0 (D : Dt Nc L N J Cp C σ m2 G W) {j : ℕ} (hj : j ≤ J) : G j ≤ G 0 := by
  have := D.anti 0 j (by omega); rwa [zero_add] at this
theorem Dt.kd (D : Dt Nc L N J Cp C σ m2 G W) (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (h0 : G 0 ≤ gs) :
    ∀ j ≤ J, crE_Kd q (G j) CR (crL_K Nc L N σ m2 W j) :=
  crL_climb X D.t (by have := D.hJ; omega) (fun j hj => ⟨D.pos j hj, (D.le0 hj).trans h0⟩) D.ra fun j hj => D.dm j hj.le

/-- **The flow is a background of the part `flow`.** -/
theorem Dt.bgd (D : Dt Nc L N J Cp C σ m2 G W) (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (h0 : G 0 ≤ gs) (hC : 0 ≤ C) (hCb : C ≤ Cb) (hR : 4 * CR ≤ Cb) :
    fl_Bgd (crit_par Nc L N J q Cp σ m2) CR Cb G (fun j => crit_V (W j)) (crL_K Nc L N σ m2 W) (gW Nc L N σ m2 W) where
  K0 := rfl
  Vs j hj := by
    have hj : j < J := hj
    have ad := crL_Ad X (D.pos j hj.le) (D.dm j hj.le) (D.kd X h0 j hj.le) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2)
    have := (X.own N j σ m2 (X.sc D.t (by have := D.hJ; omega)) _ _ (D.pos j hj.le) ((D.le0 hj.le).trans h0) (D.ra j hj).1 (D.ra j hj).2).2.1 _ _ ad
    show crit_V (W (j + 1)) = _
    rw [D.step j hj]; exact this.symm
  Ks j hj := rfl
  g0 := D.pos
  gr := D.ra
  gl i j hij hj := by
    have hj' : j ≤ J := hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
    have e : ∀ k, (4 * (crit_V (W k) : st_Pot L N) 0 four).re = (W k).1 := fun k => congrArg Prod.fst (ct_crd_V (L := L) (N := N) (W k))
    show |(4 * (crit_V (W i) : st_Pot L N) 0 four).re - (4 * (crit_V (W (i + n)) : st_Pot L N) 0 four).re| ≤ _
    rw [e, e]
    push_cast
    rw [add_sub_cancel_left]
    have : ∀ n, i + n ≤ J → |(W i).1 - (W (i + n)).1| ≤ C * n * G i ^ 2 := fun n => by
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro h
        have a := ih (by omega)
        have s := D.st (i + n) (by omega)
        have e : C * G (i + n) ^ 2 ≤ C * G i ^ 2 := by
          have := D.pos (i + n) (by omega); have := D.anti i n (by omega); gcongr
        have t := abs_sub_le (W i).1 (W (i + n)).1 (W (i + n + 1)).1
        rw [abs_sub_comm (W (i + n)).1] at t
        show |(W i).1 - (W (i + n + 1)).1| ≤ _
        push_cast; linarith
    refine (this n (by omega)).trans ?_
    gcongr
  bg j hj := ((crL_Ad X (D.pos j hj) (D.dm j hj) (D.kd X h0 j hj) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2)).mono (D.pos j hj).le (by linarith [X.CR0])).1
  gV j hj := by
    have e : (4 * (crit_V (W j) : st_Pot L N) 0 four).re = (W j).1 := congrArg Prod.fst (ct_crd_V (L := L) (N := N) (W j))
    show |(4 * (crit_V (W j) : st_Pot L N) 0 four).re - G j| ≤ _
    rw [e]
    have hC0 := hC.trans hCb
    calc _ ≤ C * (G j ^ 2 * |Real.log (G j)|) := D.near j hj
      _ ≤ Cb * (G j ^ 2 * |Real.log (G j)|) := by gcongr
      _ = Cb * G j ^ 2 * |Real.log (G j)| := by ring
      _ ≤ _ := by gcongr; linarith
  zV j hj := by
    have := (D.dm j hj).2.2.1
    show ‖(crit_V (W j) : st_Pot L N) 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ Cp / 2 * G j
    have e : (crit_V (W j) : st_Pot L N) 0 (dd ⟨(0, 0), le_rfl⟩) = ((-(W j).2.1 / 2 : ℝ) : ℂ) := by simp [crit_V]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_two]
    linarith
  νV j hj := by
    show ‖2 * (crit_V (W j) : st_Pot L N) 0 two‖ ≤ Cb * G j / (L : ℝ) ^ (2 * j)
    have e : 2 * (crit_V (W j) : st_Pot L N) 0 two = (((W j).2.2 : ℝ) : ℂ) := by simp only [crit_V]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have := (D.pos j hj).le
    refine (D.nu j hj).trans ?_
    gcongr
  bdK j hj := (D.kd X h0 j hj).small.trans (ENNReal.ofReal_le_ofReal (by have := (D.pos j hj).le; gcongr))
  real j hj := (D.kd X h0 j hj).real

/-- The flow on a smaller torus. -/
theorem Dt.res (D : Dt Nc L N J Cp C σ m2 G W) (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (h0 : G 0 ≤ gs) (h : N' ≤ N) (hJ : J + 2 ≤ N') :
    Dt Nc L N' J Cp C σ m2 G W := by
  have cl := crL_climb X (D.t.mono h) (show J < N' by omega) (fun j hj => ⟨D.pos j hj, (D.le0 hj).trans h0⟩) D.ra fun j hj => D.dm j hj.le
  refine { D with hJ := hJ, t := D.t.mono h, step := fun j hj => ?_ }
  rw [D.step j hj]
  exact (crL_res X D.t h (V := W) (J := J) (by omega) (fun i hi => (D.kd X h0 i hi).adm) (fun i hi => (cl i hi).adm) j hj.le).2 (by omega)

/-- The critical flow. -/
theorem Dt.of_good {lam : ℝ} {K : ∀ j, st_Act L N j} (h : crit_Good Nc L N q Cp CR C lam σ m2 G W K) (t : crL_Tor L N σ m2) (hJ : J + 2 ≤ N) :
    Dt Nc L N J Cp C σ m2 G W :=
  ⟨hJ, t, fun j hj => h.pos j (by omega), fun j hj => h.ratio j (by omega), fun j hj => crL_gD h (by omega), fun j hj => h.g_near j (by omega),
    fun j hj => h.g_step j (by omega), fun j hj => h.nu_le j (by omega), fun j hj => crL_gV h (by omega)⟩
end
end RealTime.Soft.P
