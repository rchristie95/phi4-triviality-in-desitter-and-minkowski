import FixedCoupling.RgStD7
/-!
# Package 4, part 16: 4g
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

/-- The coefficients of a potential from its norm, with the volume of a block. -/
theorem stD_wc {L N : ℕ} [NeZero L] (i : ℕ) (h : ℝ≥0) {V : st_Pot L N} {a : ℝ} (ha : st_nV i h V ≤ a) (x) :
    ‖V x one‖ * ((L ^ i : ℕ) : ℝ) ^ 4 ≤ a ∧ ‖V x two‖ * (((L ^ i : ℕ) : ℝ) ^ 4 * h ^ 2) ≤ a ∧ ‖V x four‖ * (((L ^ i : ℕ) : ℝ) ^ 4 * h ^ 4) ≤ a ∧
    ∀ S, S ≠ one → S ≠ four → ‖V x S‖ * (((L ^ i : ℕ) : ℝ) ^ 4 * ((h : ℝ) ^ 2 / ((((L ^ i : ℕ) : ℝ≥0) : ℝ)) ^ sY_dif S)) ≤ a := by
  have hL : (0:ℝ) < (L:ℝ) ^ i := by have : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
                                    positivity
  have c := fun S => (stD_coef i h.coe_nonneg V x S).trans ha
  have e4 : (L:ℝ) ^ (4 * i) = ((L:ℝ) ^ i) ^ 4 := by rw [← pow_mul]; ring_nf
  have hh := h.coe_nonneg
  push_cast
  have k2 : ∀ S, S ≠ one → S ≠ four → ‖V x S‖ * (((L:ℝ) ^ i) ^ 4 * ((h : ℝ) ^ 2 / ((L:ℝ) ^ i) ^ sY_dif S)) ≤ a := fun S h1 h4 => by
    refine le_trans ?_ (c S)
    have hd : sY_deg S = 2 := by cases S <;> simp_all [sY_deg]
    have hf : 1 ≤ st_fac S := by cases S <;> simp [st_fac]
    have e : st_w L i h S * ‖V x S‖ = st_fac S * (‖V x S‖ * (((L:ℝ) ^ i) ^ 4 * ((h : ℝ) ^ 2 / ((L:ℝ) ^ i) ^ sY_dif S))) := by
      rw [st_w, hd, e4]; ring
    rw [e]; exact le_mul_of_one_le_left (by positivity) hf
  refine ⟨?_, ?_, ?_, k2⟩
  · have := c one; simp only [st_w, st_fac, sY_deg, sY_dif, e4, pow_zero, div_one, mul_one] at this; linarith
  · have := k2 two (by simp) (by simp); simpa [sY_dif] using this
  · have := c four; simp only [st_w, st_fac, sY_deg, sY_dif, e4, pow_zero, div_one] at this
    have h0 : 0 ≤ ‖V x four‖ * (((L:ℝ) ^ i) ^ 4 * h ^ 4) := by positivity
    linarith

section
variable {E : st_Env}
/-- What 4g needs. -/
structure stD_G (E : st_Env) (C : ℝ) : Prop where
  up : ∀ V : E.Pot, E.nv true V ≤ C * E.g⁻¹ * E.nv false V
  PP : ∀ A : E.Pot, E.nv false (st_PP E.w E.Γ A) ≤ C * E.nv false A * E.nv false A
  EV : ∀ (s : Bool) (A : E.Pot), E.nv s (st_EV E.Γ A - A) ≤ C * E.ra s * E.nv s A
theorem stD_G_lvl (h2b : Spec2b) (h2g : Spec2g) : st_lvl1 stD_G := by
  refine st_lvl1_imp ?_ (st_lvl1_and h2b h2g)
  rintro E hE C hC ⟨⟨C₁, a1, a1', b⟩, C₂, a2, a2', g⟩
  have nn : ∀ s, ∀ A : E.Pot, 0 ≤ E.nv s A := fun s A => stD_nV_nonneg _ _ _
  have hg := hE.g0
  refine ⟨fun V => ((b true V).2.2.1).trans ?_, fun A => (g.1 A A).trans ?_, fun s A => (g.2 s A).trans ?_⟩
  · have := nn false V; gcongr
  · have := nn false A; gcongr
  · have := nn s A; have : 0 ≤ E.ra s := sq_nonneg _; gcongr

/-- `D = A - U`: size, and its gradient terms. -/
theorem stD_Dg (h1f : Spec1f) (h2a : Spec2a) (hE : E.Ok) {C : ℝ} (hC : 1 ≤ C) (G : stD_G E C) {A : E.Pot} (hA : E.Gd E.c A) (s : Bool) :
    E.nv s (A - E.fU A) ≤ C * E.ra s * E.nv s A + E.nv s (st_PP E.w E.Γ A) ∧
    (∀ x S, S ≠ one → S ≠ two → (A - E.fU A) x S = st_PP E.w E.Γ A x S) ∧
    E.nv false (st_PP E.w E.Γ A) ≤ C * (E.c * (1 + E.B)) ^ 2 * E.g ^ 2 ∧ E.nv true (st_PP E.w E.Γ A) ≤ (C * (E.c * (1 + E.B))) ^ 2 * E.g := by
  obtain ⟨p1, p2, p3, -⟩ := h2a E hE
  have hg := hE.g0
  have n0 : 0 ≤ E.nv false A := stD_nV_nonneg _ _ _
  have hn : E.nv false A ≤ E.c * (1 + E.B) * E.g := hA.nrm.trans (le_of_eq (by ring))
  have f1 : E.nv false (st_PP E.w E.Γ A) ≤ C * (E.c * (1 + E.B)) ^ 2 * E.g ^ 2 := by
    refine (G.PP A).trans ?_
    calc _ = C * E.nv false A ^ 2 := by ring
      _ ≤ C * (E.c * (1 + E.B) * E.g) ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨?_, fun x S h1 h2 => ?_, f1, ?_⟩
  · have e : A - E.fU A = -(st_EV E.Γ A - A) + st_PP E.w E.Γ A := by unfold st_Env.fU; abel
    rw [e]
    refine (stD_nV_add _ _ _ _).trans (add_le_add ?_ le_rfl)
    rw [stD_nV_neg]; exact G.EV s A
  · have := (h1f E hE E.Γ p1 p3 A x).2.2.1 S h1 h2
    simp only [st_Env.fU, Pi.sub_apply, this]; ring
  · refine (G.up _).trans ?_
    calc _ ≤ C * E.g⁻¹ * (C * (E.c * (1 + E.B)) ^ 2 * E.g ^ 2) := by gcongr
      _ = _ := by field_simp

noncomputable def stD_C7 (l₀ : ℝ≥0) (k₀ c C : ℝ) : ℝ := 1024 * (l₀ / |k₀| + l₀ ^ 4) + 384 * C * (l₀ / |k₀|) ^ 2 + 48 * C * |c| + 54 * |c| + 200
noncomputable def stD_K7 (C : ℝ) (q : st_Prm) (cB : ℝ) : ℝ := stD_KS q cB + (C * cB) ^ 2 + cB + 1

theorem stD_4g_F (h1f : Spec1f) (h2a : Spec2a) (hE : E.Ok) {C : ℝ} (hC : 1 ≤ C) (G : stD_G E C) (hK : stD_K7 C E.q (E.c * (1 + E.B)) * E.g ^ (1 / 100 : ℝ) ≤ 1)
    {A : E.Pot} (hA : E.Gd E.c A) (b : E.Bk) (ζ : E.Fld) :
    E.T' false (fun ψ => st_Vb A b (ψ + ζ) - st_Vb (E.fU A) b ψ) 0 ≤ ENNReal.ofReal (stD_C7 E.q.l₀ E.q.k₀ E.c C * E.ep false * (1 + E.nz E.j b ζ) ^ 4) := by
  have hg := hE.g0
  have hg1 := hE.g1
  have hB := hE.B1
  have hc := hE.c1
  have hj := hE.sc.hj
  obtain ⟨l1, l2, l3, -, -⟩ := stD_l0 hE
  have hL : (0:ℝ) < ((E.L ^ E.j : ℕ) : ℝ) := by have := NeZero.pos E.L; positivity
  set cB := E.c * (1 + E.B) with hcB
  have cB0 : 0 ≤ cB := by positivity
  obtain ⟨d1, d2, d3, -⟩ := stD_Dg h1f h2a hE hC G hA false
  rw [stD_ra_false hE, mul_one] at d1
  have K0 := stD_KS_one cB0 hE.k0
  have hn : E.nv false A ≤ cB * E.g := hA.nrm.trans (le_of_eq (by ring))
  have g2 : C * cB ^ 2 * E.g ^ 2 ≤ (1 + E.B) * E.g := by
    have := stD_gpow (a := (C * cB) ^ 2) (x := 1) (y := 0) hg hg1 hK (by unfold stD_K7; linarith) (by norm_num)
    rw [Real.rpow_one, Real.rpow_zero] at this
    calc C * cB ^ 2 * E.g ^ 2 ≤ C ^ 2 * cB ^ 2 * E.g ^ 2 := by gcongr; nlinarith
      _ = ((C * cB) ^ 2 * E.g) * E.g := by ring
      _ ≤ (1 + E.B) * E.g := by gcongr; linarith
  set d := (C * E.c + 1) * ((1 + E.B) * E.g) with hd
  have dD : E.nv false (A - E.fU A) ≤ d := by
    calc _ ≤ C * (cB * E.g) + (1 + E.B) * E.g := d1.trans (add_le_add (by gcongr) (d3.trans g2))
      _ = d := by rw [hd, hcB]; ring
  have d0 : 0 ≤ d := by positivity
  have lne : E.H false ≠ 0 := by intro h; rw [h] at l2; simp at l2
  have hcard : ((st_bl b).card : ℝ) = ((E.L ^ E.j : ℕ) : ℝ) ^ 4 := by rw [stD_card (by omega)]; push_cast; rfl
  have e4 : ((E.L ^ E.j : ℕ) : ℝ) ^ 4 * (E.H false : ℝ) ^ 4 = E.q.l₀ ^ 4 := by rw [← l3]; push_cast; ring
  have W := stD_wc E.j (E.H false) hn
  have WD := stD_wc E.j (E.H false) dD
  have Rne : ((E.L ^ E.j : ℕ) : ℝ≥0) ≠ 0 := by have := NeZero.ne E.L; positivity
  have key := stD_dV (h := E.H false) (l := E.H false) (R := ((E.L ^ E.j : ℕ) : ℝ≥0)) (P := E.q.P) (A := A) (U := E.fU A) (s := st_bl b) (Y := st_nb 15 b) (n := ((E.L ^ E.j : ℕ) : ℝ) ^ 4)
    (m₄ := 4 * E.g * E.q.l₀ ^ 4) (m₂ := cB * E.g) (d := d) (d' := d) lne lne Rne le_rfl
    (by have := hE.hP; omega) (fun x hx => stD_near_nb hx (by norm_num)) (by positivity) hcard.le d0 d0 (by positivity) (by positivity)
    (fun x _ => by
      have h1 : ‖A x four‖ ≤ 4 * E.g := by have := hA.up x; rw [norm_mul] at this; norm_num at this; linarith
      calc _ = ‖A x four‖ * (((E.L ^ E.j : ℕ) : ℝ) ^ 4 * (E.H false : ℝ) ^ 4) := by ring
        _ ≤ _ := by rw [e4]; gcongr)
    (fun x _ S h1 h4 => by have := (W x).2.2.2 S h1 h4; rwa [← pow_two])
    (fun x _ => (WD x).1) (fun x _ => (WD x).2.1) (fun x _ => (WD x).2.2.1) (fun x _ S h1 _ h4 => (WD x).2.2.2 S h1 h4)
    0 ζ (Z := E.nz E.j b ζ) (sob_PhiY_mono _ _ _ (stD_nb_mono b (by norm_num)) ζ) (t := 0) le_rfl zero_le_one (p := 1) (by simp)
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [map_zero, add_zero, one_pow, mul_one, mul_one]
  have Z0 : 0 ≤ E.nz E.j b ζ := apply_nonneg _ _
  set z := 1 + E.nz E.j b ζ with hz
  have z1 : 1 ≤ z := by linarith
  have z2 : z ^ 2 ≤ z ^ 4 := pow_le_pow_right₀ z1 (by norm_num)
  have z4 : 1 ≤ z ^ 4 := one_le_pow₀ z1
  have ee : E.ep false = (1 + E.B) * E.g := rfl
  rw [ee]
  set e := (1 + E.B) * E.g with he
  have e0 : 0 ≤ e := by positivity
  have ge : E.g ≤ e := by rw [he]; nlinarith
  have cg : cB * E.g = E.c * e := by rw [hcB, he]; ring
  rw [cg]
  unfold stD_C7
  rw [abs_of_nonneg (by linarith : 0 ≤ E.c), mul_one]
  have k0 : 0 ≤ 1024 * ((E.q.l₀:ℝ) / |E.q.k₀|) + 384 * C * (E.q.l₀ / |E.q.k₀|) ^ 2 + 152 := by positivity
  have y1 : 256 * (4 * E.g * E.q.l₀ ^ 4) ≤ 256 * (4 * e * (E.q.l₀:ℝ) ^ 4) := by gcongr
  have y2 : 54 * (E.c * e) * z ^ 2 ≤ 54 * (E.c * e) * z ^ 4 := mul_le_mul_of_nonneg_left z2 (by positivity)
  have y3 : 24 * d ≤ 24 * d * z ^ 4 := le_mul_of_one_le_right (by positivity) z4
  have y4 : z ^ 4 * (256 * (4 * E.g * E.q.l₀ ^ 4) + 24 * d) ≤ z ^ 4 * (256 * (4 * e * E.q.l₀ ^ 4) + 24 * d) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have ez : 0 ≤ e * z ^ 4 := by positivity
  calc _ ≤ z ^ 4 * (256 * (4 * e * E.q.l₀ ^ 4) + 24 * d) + 54 * (E.c * e) * z ^ 4 + 24 * d * z ^ 4 := by linarith
    _ = (1024 * E.q.l₀ ^ 4 + 48 * C * E.c + 54 * E.c + 48) * (e * z ^ 4) := by rw [hd]; ring
    _ ≤ (1024 * (E.q.l₀ / |E.q.k₀| + E.q.l₀ ^ 4) + 384 * C * (E.q.l₀ / |E.q.k₀|) ^ 2 + 48 * C * E.c + 54 * E.c + 200) * (e * z ^ 4) := mul_le_mul_of_nonneg_right (by linarith) ez
    _ = _ := by ring

end
end Rg
