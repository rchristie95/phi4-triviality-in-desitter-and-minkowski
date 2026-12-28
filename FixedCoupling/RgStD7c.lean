import FixedCoupling.RgStD7b
/-!
# Package 4, part 17: 4g
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx
section
variable {E : st_Env}
set_option maxHeartbeats 800000 in
theorem stD_4g_T (h1f : Spec1f) (h2a : Spec2a) (hE : E.Ok) {C : ℝ} (hC : 1 ≤ C) (G : stD_G E C) (hK : stD_K7 C E.q (E.c * (1 + E.B)) * E.g ^ (1 / 100 : ℝ) ≤ 1)
    {A : E.Pot} (hA : E.Gd E.c A) (b : E.Bk) (ζ φ : E.Fld) (t : unitInterval) :
    E.T' true (fun ψ => st_Vb A b (ψ + ζ) - st_Vb (E.fU A) b ψ) φ ≤ ENNReal.ofReal
      (stD_C7 E.q.l₀ E.q.k₀ E.c C * E.ep true * E.pb b (φ + (t : ℝ) • ζ) ^ 4 * (1 + E.nz E.j b ζ) ^ 4 * Real.exp (E.g ^ (1 / 2 : ℝ) * E.pf b φ ^ 2)) := by
  have hg := hE.g0
  have hg1 := hE.g1
  have hB := hE.B1
  have hc := hE.c1
  have hj := hE.sc.hj
  have hk := hE.k0
  obtain ⟨l1, l2, l3, -, -⟩ := stD_l0 hE
  have hL : (0:ℝ) < ((E.L ^ E.j : ℕ) : ℝ) := by have := NeZero.pos E.L; positivity
  set cB := E.c * (1 + E.B) with hcB
  have cB0 : 0 ≤ cB := by positivity
  have K0 := stD_KS_one cB0 hE.k0
  have w1 : 0 ≤ (C * cB) ^ 2 := sq_nonneg _
  have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := by positivity
  unfold stD_K7 at hK
  have hKS : stD_KS E.q cB * E.g ^ (1 / 100 : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith) g0).trans hK
  have hlk : (E.q.l₀:ℝ) / E.q.k₀ ≤ stD_KS E.q cB := by
    unfold stD_KS
    have e8 := stD_e8_pos E.q.P
    have : 0 ≤ 144 * cB / stD_e8 E.q.P := by positivity
    have : (0:ℝ) ≤ 20000 * E.q.l₀ ^ 4 := by positivity
    linarith
  have q' := stD_h (L := E.L) (i := E.j) hE.k0 hE.k1 l1 hg hg1 hKS hlk
  change 0 < (E.H false : ℝ) ∧ E.H false ≤ E.H true ∧ 0 < (E.H true : ℝ) ∧ E.g * ((E.L ^ E.j : ℕ) : ℝ) ^ 4 * (E.H true : ℝ) ^ 4 = E.q.k₀ ^ 4 ∧
    ((E.H false : ℝ) / E.H true) ^ 2 = (E.q.l₀ / E.q.k₀) ^ 2 * E.g ^ (1 / 2 : ℝ) ∧ ((E.H true : ℝ) / E.H false) ^ 2 * E.g ≤ E.g ^ (1 / 2 : ℝ) at q'
  obtain ⟨-, p2, p3, p4, p5, p6⟩ := q'
  set lk := (E.q.l₀:ℝ) / E.q.k₀ with hlk'
  have lk0 : 0 ≤ lk := by positivity
  set γ := E.g ^ (1 / 4 : ℝ) with hγ
  have γ0 : 0 < γ := by positivity
  have γ1 : γ ≤ 1 := Real.rpow_le_one hg.le hg1 (by norm_num)
  have γ2 : E.g ^ (1 / 2 : ℝ) = γ ^ 2 := by rw [hγ, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
  have γ3 : E.g ^ (3 / 4 : ℝ) = γ ^ 3 := by rw [hγ, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
  have γ4 : E.g = γ ^ 4 := by rw [hγ, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
  set h := E.H true with hh
  set l := E.H false with hl
  have lh : (l:ℝ) / h = lk * γ := by
    rw [γ2, ← mul_pow] at p5
    exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).1 p5
  have hl3 : (h:ℝ) / l * γ ≤ 1 := by
    rw [γ2, γ4] at p6
    have : (((h:ℝ) / l) * γ) ^ 2 ≤ 1 := by
      have : (((h:ℝ) / l) * γ) ^ 2 * γ ^ 2 ≤ 1 * γ ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 this
  obtain ⟨d1, d2, -, d3⟩ := stD_Dg h1f h2a hE hC G hA true
  have hn : E.nv false A ≤ cB * E.g := hA.nrm.trans (le_of_eq (by ring))
  have nT : E.nv true A ≤ 16 := stD_nv_T' hE hKS hA
  have d3' : E.nv true (st_PP E.w E.Γ A) ≤ γ ^ 3 := by
    have := stD_gpow (a := (C * cB) ^ 2) (x := 1) (y := 3 / 4) hg hg1 hK (by linarith) (by norm_num)
    rw [Real.rpow_one, γ3] at this
    exact d3.trans this
  have hra : E.ra true = lk ^ 2 * γ ^ 2 := by rw [← γ2, ← p5]; rfl
  set d := (16 * C * lk ^ 2 + 1) * γ with hd
  have d0 : 0 ≤ d := by positivity
  have dD : E.nv true (A - E.fU A) ≤ d := by
    refine d1.trans ?_
    rw [hra]
    calc _ ≤ C * (lk ^ 2 * γ ^ 2) * 16 + γ ^ 3 := by gcongr
      _ = 16 * C * lk ^ 2 * (γ * γ) + γ * (γ * γ) := by ring
      _ ≤ 16 * C * lk ^ 2 * (γ * 1) + γ * (1 * 1) := by gcongr
      _ = d := by rw [hd]; ring
  have cBg : cB * E.g ≤ γ ^ 3 := by
    have := stD_gpow (a := cB) (x := 1) (y := 3 / 4) hg hg1 hK (by linarith) (by norm_num)
    rwa [Real.rpow_one, γ3] at this
  have lne : l ≠ 0 := by intro h; rw [h] at l2; simp at l2
  have hne : h ≠ 0 := by intro h; rw [h] at p3; simp at p3
  have hcard : ((st_bl b).card : ℝ) = ((E.L ^ E.j : ℕ) : ℝ) ^ 4 := by rw [stD_card (by omega)]; push_cast; rfl
  have W := stD_wc E.j l hn
  have WD := stD_wc E.j h dD
  have WP := stD_wc E.j h d3'
  have Rne : ((E.L ^ E.j : ℕ) : ℝ≥0) ≠ 0 := by have := NeZero.ne E.L; positivity
  set n := ((E.L ^ E.j : ℕ) : ℝ) ^ 4 with hnn
  have n0 : 0 < n := by positivity
  set y := φ + (t : ℝ) • ζ with hy
  have hp : n + ∑ x ∈ st_bl b, (y x / h) ^ 4 ≤ n * E.pb b y ^ 4 := by
    have a0 : 0 ≤ lat_avg4 (st_bl b) h y := by unfold lat_avg4; positivity
    have e1 : ∑ x ∈ st_bl b, (y x / h) ^ 4 = n * lat_avg4 (st_bl b) h y := by unfold lat_avg4; rw [hcard]; field_simp
    set w := lat_avg4 (st_bl b) h y ^ (1 / 4 : ℝ) with hw
    have w0 : 0 ≤ w := Real.rpow_nonneg a0 _
    have w4 : lat_avg4 (st_bl b) h y = w ^ 4 := by rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul a0]; norm_num
    have hpb : E.pb b y = 1 + w + norm_PhiA h ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 15 b) (st_cht b) y := rfl
    have : 1 + w ≤ E.pb b y := by rw [hpb]; exact le_add_of_nonneg_right (apply_nonneg _ _)
    have h4 := pow_le_pow_left₀ (by linarith) this 4
    have h5 : 1 + w ^ 4 ≤ (1 + w) ^ 4 := by nlinarith [pow_nonneg w0 2, pow_nonneg w0 3]
    rw [e1, w4]
    calc _ = n * (1 + w ^ 4) := by ring
      _ ≤ _ := by gcongr; linarith
  have key := stD_dV (h := h) (l := l) (R := ((E.L ^ E.j : ℕ) : ℝ≥0)) (P := E.q.P) (A := A) (U := E.fU A) (s := st_bl b) (Y := st_nb 15 b) (n := n)
    (m₄ := 4 * (lk * γ)) (m₂ := γ ^ 2) (d := d) (d' := γ ^ 3) hne lne Rne p2
    (by have := hE.hP; omega) (fun x hx => stD_near_nb hx (by norm_num)) n0 hcard.le d0 (by positivity) (by positivity) (by positivity)
    (fun x _ => by
      have h1 : ‖A x four‖ ≤ 4 * E.g := by have := hA.up x; rw [norm_mul] at this; norm_num at this; linarith
      have k4 : E.q.k₀ ^ 4 ≤ 1 := pow_le_one₀ hk.le hE.k1
      calc _ ≤ 4 * E.g * (n * (h ^ 3 * l)) := by gcongr
        _ = 4 * (E.g * n * h ^ 4) * (l / h) := by field_simp
        _ = 4 * E.q.k₀ ^ 4 * (lk * γ) := by rw [p4, lh]
        _ ≤ 4 * 1 * (lk * γ) := by gcongr
        _ = _ := by ring)
    (fun x _ S h1 h4 => by
      have := (W x).2.2.2 S h1 h4
      calc _ = ‖A x S‖ * (n * ((l:ℝ) ^ 2 / (((E.L ^ E.j : ℕ) : ℝ≥0) : ℝ) ^ sY_dif S)) * (h / l) := by field_simp
        _ ≤ γ ^ 3 * (h / l) := by gcongr; exact this.trans cBg
        _ = γ ^ 2 * (h / l * γ) := by ring
        _ ≤ γ ^ 2 * 1 := by gcongr
        _ = _ := mul_one _)
    (fun x _ => (WD x).1) (fun x _ => (WD x).2.1) (fun x _ => (WD x).2.2.1) (fun x _ S h1 h2 h4 => by rw [d2 x S h1 h2]; exact (WP x).2.2.2 S h1 h4)
    φ ζ (Z := E.nz E.j b ζ) (sob_PhiY_mono _ _ _ (stD_nb_mono b (by norm_num)) ζ) t.2.1 t.2.2 hp
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  clear W WD WP key hra d1 d2 d3 d3' dD cBg hn nT hcard hKS hK w1 p2 p3 p4 p5 p6 hl3 lh hlk K0 hA G
  have Z0 : 0 ≤ E.nz E.j b ζ := apply_nonneg _ _
  set z := 1 + E.nz E.j b ζ with hz
  have z1 : 1 ≤ z := by linarith
  have z2 : z ^ 2 ≤ z ^ 4 := pow_le_pow_right₀ z1 (by norm_num)
  have z4 : 1 ≤ z ^ 4 := one_le_pow₀ z1
  have p1' : 1 ≤ E.pb b y ^ 4 := by
    have : 0 ≤ ∑ x ∈ st_bl b, (y x / h) ^ 4 := sum_nonneg fun x _ => by positivity
    have : n * 1 ≤ n * E.pb b y ^ 4 := by linarith
    exact le_of_mul_le_mul_left this n0
  set p := E.pb b y ^ 4 with hpp
  have ev : 1 + norm_PhiY h ((E.L ^ E.j : ℕ) : ℝ≥0) E.q.P (st_nb 15 b) φ = E.pf b φ := rfl
  rw [ev]
  have v1 : 1 ≤ E.pf b φ := by rw [← ev]; exact le_add_of_nonneg_right (apply_nonneg _ _)
  set v := E.pf b φ with hv
  rw [γ2]
  set X := Real.exp (γ ^ 2 * v ^ 2) with hX
  have x1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have x2 : γ ^ 2 * v ^ 2 ≤ X := by have := Real.add_one_le_exp (γ ^ 2 * v ^ 2); linarith
  have x3 : γ * v ≤ X := by
    have := Real.add_one_le_exp (γ ^ 2 * v ^ 2)
    nlinarith [sq_nonneg (γ * v - 1)]
  have pz : 1 ≤ p * z ^ 4 := one_le_mul_of_one_le_of_one_le p1' z4
  have ee : γ ≤ E.ep true := by
    show γ ≤ E.g ^ (1 / 4 : ℝ) * (1 + E.B * E.g ^ (1 / 2 : ℝ))
    refine le_mul_of_one_le_right γ0.le ?_
    have : 0 ≤ E.B * E.g ^ (1 / 2 : ℝ) := by positivity
    linarith
  unfold stD_C7
  rw [abs_of_nonneg (by linarith : 0 ≤ E.c), abs_of_pos hk, ← hlk']
  have r1 : z ^ 4 * p * (256 * (4 * (lk * γ)) + 24 * d) ≤ (1024 * lk + 384 * C * lk ^ 2 + 24) * γ * (p * z ^ 4) * X := by
    calc _ = (1024 * lk + 384 * C * lk ^ 2 + 24) * γ * (p * z ^ 4) * 1 := by rw [hd]; ring
      _ ≤ _ := by gcongr
  have r2 : 54 * γ ^ 2 * (z ^ 2 * v) ≤ 54 * γ * (p * z ^ 4) * X := by
    calc _ = 54 * γ * (1 * z ^ 2) * (γ * v) := by ring
      _ ≤ 54 * γ * (p * z ^ 4) * X := by gcongr
  have r3 : 24 * γ ^ 3 * v ^ 2 ≤ 24 * γ * (p * z ^ 4) * X := by
    calc _ = 24 * γ * 1 * (γ ^ 2 * v ^ 2) := by ring
      _ ≤ 24 * γ * (p * z ^ 4) * X := by gcongr
  have q0 : 0 ≤ (p * z ^ 4) * X := by positivity
  have c0 : 0 ≤ 1024 * (E.q.l₀:ℝ) ^ 4 + 48 * C * E.c + 54 * E.c := by positivity
  calc _ ≤ (1024 * lk + 384 * C * lk ^ 2 + 102) * γ * ((p * z ^ 4) * X) := by linarith
    _ ≤ (1024 * (lk + E.q.l₀ ^ 4) + 384 * C * lk ^ 2 + 48 * C * E.c + 54 * E.c + 200) * E.ep true * ((p * z ^ 4) * X) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) ee γ0.le ?_) q0
      positivity
    _ = _ := by ring

theorem st_4g (h1f : Spec1f) (h2a : Spec2a) (h2b : Spec2b) (h2g : Spec2g) : Spec4g := by
  refine st_lvl1_mono (fun P Nc k₀ κ L l₀ Cp c C => stD_C7 l₀ k₀ c C) (fun P Nc k₀ κ L l₀ Cp c C hC => ?_) ?_
    (stD_lvl11 (fun C q L _ c _ _ B => stD_K7 C q (c * (1 + B))) (stD_G_lvl h2b h2g))
  · unfold stD_C7
    have : 0 ≤ 1024 * ((l₀:ℝ) / |k₀| + l₀ ^ 4) + 384 * C * (l₀ / |k₀|) ^ 2 + 48 * C * |c| + 54 * |c| := by positivity
    linarith
  · rintro E hE C hC ⟨G, hK⟩ γ A hA b ζ
    exact ⟨fun φ t => stD_4g_T h1f h2a hE hC G hK hA.a b ζ φ t, stD_4g_F h1f h2a hE hC G hK hA.a b ζ⟩
end
end Rg
