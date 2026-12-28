import FixedCoupling.RgCrE10
/-!
# Package C6, part 11: `crit_Good` for the flow of a given start
-/
open Finset MeasureTheory Filter
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx

/-- The arithmetic of the start: `1/g₀ - 1/lam` is bounded. -/
theorem crE_start {x lam z Cp : ℝ} (hx : 0 < x) (hl : 0 < lam) (e : x = lam * (1 + z) ^ 2) (hz : |z| ≤ Cp * x) (h1 : |z| ≤ 1) : |1 / x - 1 / lam| ≤ 3 * Cp := by
  have : 1 / x - 1 / lam = -(z * (2 + z)) / x := by
    have h : 1 / lam = (1 + z) ^ 2 / x := by rw [div_eq_div_iff hl.ne' hx.ne', e]; ring
    rw [h, ← sub_div]
    congr 1; ring
  rw [this, abs_div, abs_neg, abs_mul, abs_of_pos hx, div_le_iff₀ hx]
  have a := abs_add_le 2 z
  rw [abs_two] at a
  have := mul_le_mul hz (show |2 + z| ≤ 3 by linarith) (abs_nonneg _) ((abs_nonneg _).trans hz)
  linarith

section
variable {Nc L N : ℕ} [NeZero L] {σ m2 : ℝ} {q : st_Prm} {Cp CR A M gs B cc T H x : ℝ} {g zb mb : ℕ → ℝ} {U : ℕ → ℝ × ℝ × ℝ}
  (pk : crE_Pk Nc L q Cp CR A M gs) (cd : crE_cd L N σ m2) (hR : 0 < CR) (F : crE_Fl Nc L N σ m2 q CR B cc T H x g zb mb U)
  (hg : x ≤ gs) (hH : 0 ≤ H) (hC : bbs_Z cc 0 T + 2 ≤ Cp) (hC2 : 2 ≤ Cp)
include pk cd hR F hg hH hC hC2

/-- The physical couplings against the new variables. -/
theorem crE_vU {j : ℕ} (hj : j < N) : (∀ w Γ : st_Cov L N, crit_Ad q (g j) Cp (4 * CR) w Γ (crE_V Nc L N σ m2 U j) (crE_K Nc L N σ m2 U j)) ∧
    |(crE_V Nc L N σ m2 U j).1 - (U j).1| ≤ 32 * A * Cp ^ 2 * g j ^ 2 ∧ |(crE_V Nc L N σ m2 U j).2.1| ≤ Cp * g j ∧
    |(crE_V Nc L N σ m2 U j).2.2| ≤ Cp * g j / (L : ℝ) ^ (2 * j) := by
  obtain ⟨g1, g2, -, -, -⟩ := crE_g pk cd hR F hg hH hC j
  have u := (crE_u pk cd hR F hg hH hC j).2
  have A0 : 0 ≤ A := by linarith [pk.A1]
  obtain ⟨ha, hb⟩ := crE_ab pk.A1 (fun j hj => pk.adm N j σ m2 cd hj) hj
  have C0 : 0 ≤ Cp := by linarith
  have s1 : Cp * g j ≤ flow_rad A / 2 := (mul_le_mul_of_nonneg_left g2 C0).trans pk.gr.2
  have s2 : 32 * A * Cp ^ 2 * g j ≤ 1 / 4 := (mul_le_mul_of_nonneg_left g2 (by positivity)).trans pk.gr.1
  have kd := (crE_same pk cd hR F hg hH hC j hj).2
  have ad := fun w Γ => crE_Ad_of A0 hC2 g1 s1 s2 ha hb u kd w Γ
  obtain ⟨-, i2, i3, -⟩ := crE_in_bd A0 hC2 g1 s1 s2 ha hb u
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨d1, d2, d3⟩ := crE_co (flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) (U j) - U j)
  simp only [Prod.fst_sub, Prod.snd_sub] at d1 d2 d3
  refine ⟨ad, d1.trans i2, ?_, ?_⟩
  · have := abs_add_le ((flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) (U j)).2.1 - (U j).2.1) (U j).2.1
    rw [sub_add_cancel] at this
    have := d2.trans i3
    show |(flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) (U j)).2.1| ≤ _
    linarith
  · have := abs_add_le ((flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) (U j)).2.2 - (U j).2.2) (U j).2.2
    rw [sub_add_cancel] at this
    have := d3.trans i3
    show |(flow_Tinv (crE_a Nc L N σ m2 j) (crE_b Nc L N σ m2 j) (U j)).2.2 / (L : ℝ) ^ (2 * j)| ≤ _
    rw [abs_div, abs_of_pos (crE_Lp (L := L) _)]
    have := crE_Lp (L := L) (2 * j)
    gcongr
    linarith

theorem crE_V0 : crE_V Nc L N σ m2 U 0 = U 0 := by
  have A0 : 0 ≤ A := by linarith [pk.A1]
  obtain ⟨g1, g2, -, -, -⟩ := crE_g pk cd hR F hg hH hC 0
  have u := (crE_u pk cd hR F hg hH hC 0).2
  have s1 : Cp * g 0 ≤ flow_rad A / 2 := (mul_le_mul_of_nonneg_left g2 (by linarith)).trans pk.gr.2
  have s2 : 32 * A * Cp ^ 2 * g 0 ≤ 1 / 4 := (mul_le_mul_of_nonneg_left g2 (by positivity)).trans pk.gr.1
  have n := (crE_in_bd A0 hC2 g1 s1 s2 (a := 0) (b := 0) (by simpa using A0) (by simpa using A0) u).1
  have e : flow_T 0 0 (U 0) = U 0 := by rw [crE_T_eq]; simp [crE_Q]
  have i := flow_inv_T (b := 0) A0 (a := 0) (by simpa using A0) (n.trans (by linarith [flow_rad_pos A0]))
  rw [e] at i
  rw [crE_V, crE_in, (crE_ab0 Nc L N σ m2).1, (crE_ab0 Nc L N σ m2).2, i, crE_us]
  simp

/-- One step of the first coordinate. -/
theorem crE_gstep {j : ℕ} (hj : j + 1 < N) : |(crE_V Nc L N σ m2 U (j + 1)).1 - (crE_V Nc L N σ m2 U j).1| ≤ (64 * A * Cp ^ 2 + 4 * B + M) * g j ^ 2 := by
  have a1 := (crE_vU pk cd hR F hg hH hC hC2 hj).2.1
  have a2 := (crE_vU pk cd hR F hg hH hC hC2 (by omega : j < N)).2.1
  obtain ⟨g1, g2, -, g3, g4⟩ := crE_g pk cd hR F hg hH hC j
  have u := (crE_u pk cd hR F hg hH hC j).2
  have gp1 := (crE_g pk cd hR F hg hH hC (j + 1)).1
  have A0 : 0 ≤ A := by linarith [pk.A1]
  have k0 : crE_Kd q (g j) CR (bbs_KK 0 (crE_Psi Nc L N σ m2) U j) :=
    ⟨F.adm j, F.sym j (by omega), (F.small j).trans (ENNReal.ofReal_le_ofReal (by gcongr; norm_num)), F.real j⟩
  obtain ⟨-, -, -, -, -, s6, -⟩ := pk.step N j σ m2 cd hj _ _ g1 g2 g3 g4 _ _ _ _ k0 u k0 u
  have r1 := (crE_co _).1.trans s6
  have e : (U (j + 1)).1 = (U j).1 - (crE_c Nc L N σ m2 cc).β j * (U j).1 ^ 2 + (crE_rho Nc L N σ m2 j (bbs_KK 0 (crE_Psi Nc L N σ m2) U j) (U j)).1 := by
    have := congrArg Prod.fst (F.fl j)
    rwa [crE_Phi, ite_eq_left hj] at this
  have b0 := F.hy.rc.nonneg j
  have b1 := F.hy.rc.le j
  have U1 : (U j).1 ^ 2 ≤ 4 * g j ^ 2 := by
    have := abs_le.1 u.1
    nlinarith
  have t : |(crE_c Nc L N σ m2 cc).β j * (U j).1 ^ 2| ≤ 4 * B * g j ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ B * (4 * g j ^ 2) := mul_le_mul b1 U1 (sq_nonneg _) (b0.trans b1)
      _ = _ := by ring
  have gg : g (j + 1) ^ 2 ≤ g j ^ 2 := by gcongr
  have g3' : M * g j ^ 3 ≤ M * g j ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one g1.le (g2.trans pk.gs1) (by norm_num)) pk.M0
  have a1' := a1.trans (mul_le_mul_of_nonneg_left gg (by positivity))
  have p1 := abs_le.1 a1'
  have p2 := abs_le.1 a2
  have p3 := abs_le.1 t
  have p4 := abs_le.1 (r1.trans g3')
  rw [abs_le]
  constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2]

/-- **All bounds.** -/
theorem crE_good (hM : M * x ≤ flow_rad A) (hx : Cp * x ≤ 1) {lam C : ℝ} (hl : 0 < lam) (hm : x = lam * (1 + (U 0).2.1) ^ 2)
    (k1 : 32 * A * Cp ^ 2 + H ≤ C) (k2 : 64 * A * Cp ^ 2 + 4 * B + M ≤ C) (k3 : Cp ≤ C) (k4 : 2 * CR ≤ C) (k5 : 1 / cc ≤ C) (k6 : 3 * Cp + 2 * B ≤ C) :
    crit_Good Nc L N q Cp CR C lam σ m2 g (crE_V Nc L N σ m2 U) (crE_K Nc L N σ m2 U) := by
  have G := crE_g pk cd hR F hg hH hC
  have vU := fun {j} (hj : j < N) => crE_vU pk cd hR F hg hH hC hC2 hj
  have V0 := crE_V0 pk cd hR F hg hH hC hC2
  have St := fun {j} (hj : j + 1 < N) => crE_Vstep pk cd hR F hg hH hC hM hj
  have x0 : 0 < x := by rw [← F.g0]; exact (G 0).1
  have c0 := F.hy.A1.c0
  have B0 := F.hy.A1.B0
  have rc := F.hy.rc
  refine { flow := ⟨rfl, fun j hj => rfl, fun j hj => ?_⟩, start := ?_, real := fun j hj => (crE_same pk cd hR F hg hH hC j hj).2.real, pos := fun j _ => (G j).1,
           ratio := fun j _ => ⟨(G j).2.2.2.1, (G j).2.2.2.2⟩, recur := fun j hj => ?_, bg := fun j hj => ?_, g_near := fun j hj => ?_, g_step := fun j hj => ?_,
           z_le := fun j hj => ?_, nu_le := fun j hj => ?_, K_dom := fun j hj => ?_, K_le := fun j hj => ?_, asy := fun j hj => ?_ }
  · obtain ⟨g1, g2, g5, g3, g4⟩ := G j
    have u := (crE_u pk cd hR F hg hH hC j).2
    have kd := (crE_same pk cd hR F hg hH hC j (by omega)).2
    rw [St hj]
    exact (pk.step N j σ m2 cd hj _ _ g1 g2 g3 g4 _ _ _ _ kd u kd u).2.1.symm
  · rw [V0, F.st, F.g0]; exact ⟨rfl, hm⟩
  · have := rc.step j
    simp only [crE_c, ite_eq_left hj] at this
    exact this
  · exact ((vU (by omega : j < N)).1 _ _).mono (G j).1.le (by linarith) |>.1
  · have a := (vU hj).2.1
    have b := (F.dom j).1
    have w := bbs_g2_le_w F.hy j
    have A0 : 0 ≤ A := by linarith [pk.A1]
    have t := abs_add_le ((crE_V Nc L N σ m2 U j).1 - (U j).1) ((U j).1 - g j)
    rw [sub_add_sub_cancel] at t
    have w0 : 0 ≤ bbs_w g j := (sq_nonneg _).trans w
    have a' := a.trans (mul_le_mul_of_nonneg_left w (by positivity))
    calc _ ≤ (32 * A * Cp ^ 2 + H) * bbs_w g j := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right k1 w0
  · exact (crE_gstep pk cd hR F hg hH hC hC2 hj).trans (mul_le_mul_of_nonneg_right k2 (sq_nonneg _))
  · have a := (vU hj).2.2.1
    exact ⟨a.trans (mul_le_mul_of_nonneg_right k3 (G j).1.le), a⟩
  · have := crE_Lp (L := L) (2 * j)
    have := (G j).1
    exact (vU hj).2.2.2.trans (by gcongr)
  · have ad := ((vU hj).1 (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2)).1
    exact ⟨ad.dom, ad.adm⟩
  · rw [stH_nK_congr (crE_same pk cd hR F hg hH hC j hj).1]
    refine (F.small j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right k4 (by have := (G j).1; positivity)))
  · have z := (vU (by omega : 0 < N)).2.2.1
    rw [V0, F.g0] at z
    have s := abs_le.1 (crE_start x0 hl hm z (z.trans hx))
    have lo := flow_inv_lower rc (Nat.zero_le j)
    have up := flow_inv_upper rc (Nat.zero_le j)
    rw [F.g0] at lo up
    have e : ∀ l, cc ≤ (crE_c Nc L N σ m2 cc).β l := fun l => by
      obtain ⟨E, hE, hE'⟩ := F.hy.A1.ge
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hE)] at hE'
      exact hE' l le_top (by simp)
    have s1 : cc * j ≤ ∑ l ∈ Ico 0 j, (crE_c Nc L N σ m2 cc).β l := by
      have := Finset.card_nsmul_le_sum (Ico 0 j) (crE_c Nc L N σ m2 cc).β cc fun l _ => e l
      rw [Nat.card_Ico, nsmul_eq_mul, Nat.sub_zero] at this; linarith
    have s2 : ∑ l ∈ Ico 0 j, (crE_c Nc L N σ m2 cc).β l ≤ B * j := by
      have := Finset.sum_le_card_nsmul (Ico 0 j) (crE_c Nc L N σ m2 cc).β B fun l _ => rc.le l
      rw [Nat.card_Ico, nsmul_eq_mul, Nat.sub_zero] at this; linarith
    have Bx := rc.small
    rw [F.g0] at Bx
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have s3 : (∑ l ∈ Ico 0 j, (crE_c Nc L N σ m2 cc).β l) / (1 - B * x) ≤ 2 * B * j := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg B0.le j0]
    have C0 : 0 < C := lt_of_lt_of_le (by positivity) k5
    have cj : (j : ℝ) / C ≤ cc * j := by
      rw [div_le_iff₀ C0]
      have : 1 ≤ C * cc := by rwa [div_le_iff₀ c0] at k5
      nlinarith
    constructor
    · linarith [s.1]
    · have : 2 * B * j ≤ C * j := mul_le_mul_of_nonneg_right (by linarith) j0
      linarith [s.2]
end
end Rg
