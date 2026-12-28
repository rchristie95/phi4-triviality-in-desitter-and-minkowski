import FixedCoupling.RgSmbB18
/-!
# P5, part 19: the reduction for `X^{2m+1}` summed over the places: `smb_xs`
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k N : ℕ} {c C M ρ zb β : ℝ} {J u : F.Site a → F.Site a → ℝ} {Θ : F.Fld a → ℝ} {ℓ : F.Site a → F.Fld a → ℝ}

/-- `a⁴ ∑ |v| θ`. -/
noncomputable def smb_Vθ (F : sm_Fam) (a : ℝ) (v : F.Site a → ℝ) : ℝ := a ^ 4 * ∑ x, |v x| * F.th a x

/-- `∑ |v| |X(u_x)|`. -/
lemma smb_linu (S : smb_St F a t k N C M ρ J u Θ ℓ zb) {v : F.Site a → ℝ} (hv : ∀ x, |v x| ≤ F.Om a x) : a * ∑ x, |v x| * |F.lin a (F.O3 a) (u x)| ≤ 80000 * (16000 * C ^ 3 * ρ ^ 2) := by
  have a0 := S.Z.a0; have C1 := S.C1; have ρ1 := S.ρ1
  have h : ∀ x, |v x| * |F.lin a (F.O3 a) (u x)| ≤ 2 * (a ^ 3 * ∑ y, F.O3 a y * |u x y|) := fun x => by
    refine mul_le_mul ((hv x).trans (smb_Om2 x)) ?_ (abs_nonneg _) (by norm_num)
    unfold sm_Fam.lin; rw [abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun y _ => ?_))) (by positivity)
    rw [abs_mul, abs_of_pos (smb_O3_pos y)]
  calc _ ≤ a * ∑ x, 2 * (a ^ 3 * ∑ y, F.O3 a y * |u x y|) := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) a0.le
    _ = 2 * a ^ 4 * ∑ y, F.O3 a y * ∑ x, |u x y| := by
        simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
    _ ≤ 2 * a ^ 4 * ∑ y, F.O3 a y * (16000 * C ^ 3 * ρ ^ 2) := by
        gcongr with y _
        · exact (smb_O3_pos y).le
        · exact S.H.tosmb_LPl.u_colm S.s1 y
    _ ≤ 2 * a ^ 4 * (40000 / a ^ 4 * (16000 * C ^ 3 * ρ ^ 2)) := by
        rw [← sum_mul]; gcongr; exact smb_O3_sum a0 S.Z.a1
    _ = _ := by field_simp; norm_num

/-- The factor of the pairings. -/
noncomputable def smb_E (F : sm_Fam) (a t c M β Rr : ℝ) (v : F.Site a → ℝ) (D : ℕ) : ℝ :=
  smb_c9 D * ((smb_α F a c * β)⁻¹ * (8196 * smb_T F a t Rr) + smb_V F a v / a * √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ))

theorem smb_xs (S : smb_St F a t k N C M ρ J u Θ ℓ zb) (W : smb_Cx F a t k c C β J u (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ Θ) (m : ℕ) {v : F.Site a → ℝ} {Rr : ℝ} (hv : ∀ x, |v x| ≤ F.Om a x) (sv : ∀ x, v x ≠ 0 → F.nr a x ≤ Rr)
    {r : ℕ} (hr : 4 * (a * (r + 2 : ℕ)) ≤ 1) (hr' : C * ρ ≤ r) :
    a * F.G a * ∑ x, |v x| * |∫ χ, smb_cb F a J x χ * (F.lin a (F.O3 a) χ ^ (2 * m + 1) * Θ χ) ∂F.law a t| ≤
      β ^ (2 * m + 1) * (F.G a / a ^ 2 * (smb_α F a c * (50000 * C ^ 4 / ρ ^ 2) + F.G a * (16000 * C ^ 3 * ρ ^ 2) * (smb_α F a c ^ 5 * (16 * C ^ 2)) + C * F.g a * C * (smb_α F a c ^ 3 * (4 * C))) * smb_E F a t c M β Rr v (2 * m + 1))
      + F.G a * (8 * C * (sh_u (4 * M) (F.g a) / smb_s F a) ^ 2 * ((2 * m + 1) * (β ^ (2 * m) * smb_c9 (2 * m)))) * (80000 * (16000 * C ^ 3 * ρ ^ 2))
      + F.G a / a ^ 3 * (8 * C * (sh_u (4 * M) (F.g a) / smb_s F a) ^ 2 * (C / smb_s F a) * (β ^ (2 * m + 1) * (smb_c9 (2 * m + 1) * √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ))) * smb_V F a v
        + 8 * C * (sh_u (4 * M) (F.g a) / smb_s F a) ^ 2 * (sh_u (4 * M) (F.g a) / smb_s F a * (C * sh_u (4 * M) (F.g a) ^ N) * (a * ρ) ^ 2) * (β ^ (2 * m + 1) * smb_c9 (2 * m + 1)) * (F.g a * smb_V F a v + smb_Vθ F a v)) := by
  have C1 := S.C1; have ρ1 := S.ρ1; have G0 := S.G0; have g0 := S.Z.g0; have U1 := S.U1; have s1 := S.s1'
  have a0 := S.Z.a0
  have β0 : 0 < β := by linarith [W.β1]
  have α0 := W.α0
  have rr : 4 * (a * r) ≤ 1 := by refine le_trans ?_ hr; push_cast; nlinarith
  have rg : ∀ {x y : F.Site a}, (cov_len (y - x) : ℝ) ≤ C * ρ → y ∈ smb_cu x r := fun h => smb_cu_len (by exact_mod_cast h.trans hr')
  have Jr : ∀ x y, J x y ≠ 0 → y ∈ smb_cu x r := fun x y h => rg (S.H.js x y h)
  have ur : ∀ x y, u x y ≠ 0 → y ∈ smb_cu x r := fun x y h => rg (S.H.us x y h)
  have Jr' : ∀ x y, J x y ≠ 0 → y ∈ smb_cu x (r + 2) := fun x y h => smb_cu_mono (by omega) (Jr x y h)
  have k1 := smb_KS W hv sv rr S.H.J_colm Jr (Q := fun x y => if y = x then 1 else 0) zero_le_one (fun x y => by split_ifs <;> norm_num) (fun x => by simp) (fun y => by simp) (fun x y h => by
    have : y = x := by by_contra h'; simp [h'] at h
    rw [this]; exact smb_cu_len (by simp [cov_len])) (2 * m + 1)
  have k2 := smb_KS W hv sv rr S.H.J_colm Jr (Q := fun x y => |u x y|) (q := 16000 * C ^ 3 * ρ ^ 2) (by positivity) (fun x y => abs_nonneg _) (S.H.tosmb_LPl.u_row S.s1) (S.H.tosmb_LPl.u_colm S.s1) (fun x y h => ur x y (abs_ne_zero.1 h)) (2 * m + 1)
  have k3 := smb_KS W hv sv hr S.H.J_colm Jr' (Q := fun x y => |smb_Lu F a u x y|) (q := C) (by linarith) (fun x y => abs_nonneg _) S.H.ul
    (fun y => ((smb_colm (smb_Lu_tr S.H.tru) (fun r => |r|) y).trans (smb_row (smb_Lu_tr S.H.tru) (fun r => |r|) 0).symm).trans_le (S.H.ul 0)) (fun x y h => smb_Lu_rng ur x y (abs_ne_zero.1 h)) (2 * m + 1)
  have e1 : ∀ x : F.Site a, ∑ y, (if y = x then (1 : ℝ) else 0) * smb_Bd F a t c β J (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ (2 * m + 1) x y = smb_Bd F a t c β J (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ (2 * m + 1) x x := fun x => by simp
  simp only [e1] at k1
  have k4 := smb_linu S hv
  have px := fun x => smb_perx S W m x
  have c9 := smb_c9_1 (2 * m)
  have c9' := smb_c9_1 (2 * m + 1)
  unfold smb_E
  have eV : smb_V F a v = a ^ 4 * ∑ x, |v x| := rfl
  have eT : smb_Vθ F a v = a ^ 4 * ∑ x, |v x| * F.th a x := rfl
  set Bd := smb_Bd F a t c β J (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ (2 * m + 1) with hBd
  set sP := √((F.law a t).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ)
  set E := smb_c9 (2 * m + 1) * ((smb_α F a c * β)⁻¹ * (8196 * smb_T F a t Rr) + smb_V F a v / a * sP) with hE
  have k1' : a ^ 3 * ∑ x, |v x| * Bd x x ≤ E := k1.trans (le_of_eq (by rw [hE]; ring))
  have k2' : a ^ 3 * ∑ x, |v x| * ∑ y, |u x y| * Bd x y ≤ (16000 * C ^ 3 * ρ ^ 2) * E := k2.trans (le_of_eq (by rw [hE]; ring))
  have k3' : a ^ 3 * ∑ x, |v x| * ∑ y, |smb_Lu F a u x y| * Bd x y ≤ C * E := k3.trans (le_of_eq (by rw [hE]; ring))
  clear_value E
  generalize smb_α F a c = α at *
  generalize sh_u (4 * M) (F.g a) = U at *
  generalize (smb_s F a : ℝ) = s at *
  generalize F.g a = g at *
  generalize F.G a = G at *
  generalize smb_c9 (2 * m) = c8 at *
  generalize smb_c9 (2 * m + 1) = c9 at *
  have px' : ∀ x, |v x| * |∫ χ, smb_cb F a J x χ * (F.lin a (F.O3 a) χ ^ (2 * m + 1) * Θ χ) ∂F.law a t| ≤
      β ^ (2 * m + 1) * (α * (50000 * C ^ 4 / ρ ^ 2)) * (|v x| * Bd x x) + β ^ (2 * m + 1) * (G * (α ^ 5 * (16 * C ^ 2))) * (|v x| * ∑ y, |u x y| * Bd x y)
      + β ^ (2 * m + 1) * (C * g * (α ^ 3 * (4 * C))) * (|v x| * ∑ y, |smb_Lu F a u x y| * Bd x y)
      + 8 * C * (U / s) ^ 2 * ((2 * m + 1) * (β ^ (2 * m) * c8)) * (|v x| * |F.lin a (F.O3 a) (u x)|)
      + (8 * C * (U / s) ^ 2 * (C / s) * (β ^ (2 * m + 1) * (c9 * sP)) + 8 * C * (U / s) ^ 2 * (U / s * (C * U ^ N) * (a * ρ) ^ 2) * (β ^ (2 * m + 1) * c9) * g) * |v x|
      + 8 * C * (U / s) ^ 2 * (U / s * (C * U ^ N) * (a * ρ) ^ 2) * (β ^ (2 * m + 1) * c9) * (|v x| * F.th a x) := fun x => by
    refine (mul_le_mul_of_nonneg_left (px x) (abs_nonneg (v x))).trans (le_of_eq ?_)
    have i1 : ∑ y, G * |u x y| * (α ^ 5 * (16 * C ^ 2 * Bd x y)) = G * (α ^ 5 * (16 * C ^ 2)) * ∑ y, |u x y| * Bd x y := by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    have i2 : ∑ y, C * g * |smb_Lu F a u x y| * (α ^ 3 * (4 * C * Bd x y)) = C * g * (α ^ 3 * (4 * C)) * ∑ y, |smb_Lu F a u x y| * Bd x y := by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [i1, i2]; ring
  have sm := sum_le_sum fun x (_ : x ∈ (univ : Finset (F.Site a))) => px' x
  simp only [sum_add_distrib, ← mul_sum] at sm
  generalize ∑ x, |v x| * |∫ χ, smb_cb F a J x χ * (F.lin a (F.O3 a) χ ^ (2 * m + 1) * Θ χ) ∂F.law a t| = L0 at *
  generalize ∑ x, |v x| * Bd x x = S1 at *
  generalize ∑ x, |v x| * ∑ y, |u x y| * Bd x y = S2 at *
  generalize ∑ x, |v x| * ∑ y, |smb_Lu F a u x y| * Bd x y = S3 at *
  generalize ∑ x, |v x| * |F.lin a (F.O3 a) (u x)| = S4 at *
  generalize ∑ x, |v x| * F.th a x = S6 at *
  generalize ∑ x, |v x| = S5 at *
  rw [eV, eT]
  have s0 : 0 < s := by linarith
  have A1 : 0 ≤ β ^ (2 * m + 1) * (α * (50000 * C ^ 4 / ρ ^ 2)) := by positivity
  have A2 : 0 ≤ β ^ (2 * m + 1) * (G * (α ^ 5 * (16 * C ^ 2))) := by positivity
  have A3 : 0 ≤ β ^ (2 * m + 1) * (C * g * (α ^ 3 * (4 * C))) := by positivity
  have A4 : 0 ≤ 8 * C * (U / s) ^ 2 * ((2 * m + 1) * (β ^ (2 * m) * c8)) := by positivity
  have G2 : 0 ≤ G / a ^ 2 := by positivity
  have t1 := mul_le_mul_of_nonneg_left k1' (mul_nonneg G2 A1)
  have t2 := mul_le_mul_of_nonneg_left k2' (mul_nonneg G2 A2)
  have t3 := mul_le_mul_of_nonneg_left k3' (mul_nonneg G2 A3)
  have t4 := mul_le_mul_of_nonneg_left k4 (mul_nonneg G0.le A4)
  have t0 := mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ a * G)
  refine t0.trans (le_trans ?_ (le_of_le_of_eq (add_le_add_left (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) (G / a ^ 3 * ((8 * C * (U / s) ^ 2 * (C / s) * (β ^ (2 * m + 1) * (c9 * sP)) + 8 * C * (U / s) ^ 2 * (U / s * (C * U ^ N) * (a * ρ) ^ 2) * (β ^ (2 * m + 1) * c9) * g) * (a ^ 4 * S5)
      + 8 * C * (U / s) ^ 2 * (U / s * (C * U ^ N) * (a * ρ) ^ 2) * (β ^ (2 * m + 1) * c9) * (a ^ 4 * S6)))) ?_))
  · generalize β ^ (2 * m + 1) * (α * (50000 * C ^ 4 / ρ ^ 2)) = z1
    generalize β ^ (2 * m + 1) * (G * (α ^ 5 * (16 * C ^ 2))) = z2
    generalize β ^ (2 * m + 1) * (C * g * (α ^ 3 * (4 * C))) = z3
    generalize 8 * C * (U / s) ^ 2 * ((2 * m + 1) * (β ^ (2 * m) * c8)) = z4
    generalize 8 * C * (U / s) ^ 2 * (U / s * (C * U ^ N) * (a * ρ) ^ 2) * (β ^ (2 * m + 1) * c9) = z6
    generalize 8 * C * (U / s) ^ 2 * (C / s) * (β ^ (2 * m + 1) * (c9 * sP)) = z5
    refine le_of_eq ?_
    field_simp
    ring
  · ring
end Rg
