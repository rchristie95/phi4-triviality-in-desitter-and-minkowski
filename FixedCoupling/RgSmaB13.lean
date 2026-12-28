import FixedCoupling.RgSmaB12

/-!
# Package P2, part 12: `sm_LP` at one spacing and one radius `R`, `ρ = R/a`
-/
open Finset Filter Topology Matrix FlatTriviality
namespace Rg
variable {F : sm_Fam}

/-- The conditions on `a`, uniform in `R_b ≤ R ≤ 1`. -/
structure sma_Ok3 (F : sm_Fam) (C a : ℝ) : Prop extends sma_Ok F a where
  a0 : 0 < a
  a1 : a ≤ 1 / 4
  side1 : 1 ≤ F.side a
  far : ∀ x : F.Site a, F.nr a x ≤ bx_LL a → 2 * (F.nr a x + C + a) < F.side a ∧ F.m2 a ≤ a ^ 2 * F.Om a x ^ 2

lemma sma_diffs_J {M : ℕ} [NeZero M] (f : (Fin 4 → ZMod M) → ℝ) {n : ℕ} (w : Fin n → Fin 4 × Bool) (x y : Fin 4 → ZMod M) :
    norm_diffs w (fun y => f (y - x)) y = cov_diffs ((mom_steps [] (List.ofFn w)).map (mom_pr M)) f (y - x) :=
  (show norm_diffs w (fun y => f (y - x)) y = mom_DD (fun x y => f (y - x)) [] (List.ofFn w) x y from rfl).trans (mom_DD_ker f [] (List.ofFn w) x y)

lemma sma_steps_len {n : ℕ} (w : Fin n → Fin 4 × Bool) : (mom_steps [] (List.ofFn w)).length = n := by
  rw [mom_steps_length, List.length_nil, List.length_ofFn, zero_add]

lemma sma_shift_L1 {M : ℕ} [NeZero M] (U : (Fin 4 → ZMod M) → ℝ) (x : Fin 4 → ZMod M) : ∑ y, |∑ i : Fin 4, (2 * U (y - x) - U (y + Pi.single i 1 - x) - U (y - Pi.single i 1 - x))| =
    ∑ z, |∑ i, (2 * U z - U (z + cov_unit M i) - U (z - cov_unit M i))| := by
  rw [← Equiv.sum_comp (Equiv.subRight x) fun z => |∑ i, (2 * U z - U (z + cov_unit M i) - U (z - cov_unit M i))|]
  refine sum_congr rfl fun y _ => congrArg abs (sum_congr rfl fun i _ => ?_)
  simp only [Equiv.subRight_apply, cov_unit]
  rw [add_sub_right_comm, sub_right_comm y]

section
variable (B : sm_Base F) {a R Cc Cg Ck : ℝ} (h : sma_Ok3 F Cc a) (hc : 1 ≤ Cc) (Cg0 : 0 ≤ Cg) (Ck0 : 0 ≤ Ck) (R0 : 0 < R) (R1 : R ≤ 1)
  (hS : (F.L : ℝ) ^ (F.J a + F.m a) ≤ R / a) {J V : F.Site a → ℝ} (P : sma_JV (F.m2 a) (sma_Gk (F.L ^ F.N a) (F.m2 a)) (R / a) Cc F.q.P J V)
  (hg : ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length ≤ 8 * F.q.P + 16 → ∀ z : F.Site a,
    |cov_diffs (as.map (mom_pr (F.L ^ F.N a))) (sma_g F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2)) z| ≤ Cg / max ((F.L : ℝ) ^ (F.J a + F.m a)) (cov_len z : ℝ) ^ (as.length + 2))
  (hk : ∀ z, |sma_kg (F.m2 a) (sma_g F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2)) z| ≤ Ck / ((F.L : ℝ) ^ (F.J a + F.m a)) ^ 4)
  (hr : ∀ z, sma_kg (F.m2 a) (sma_g F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2)) z ≠ 0 → (cov_len z : ℝ) ≤ Ck * (F.L : ℝ) ^ (F.J a + F.m a))
include B h hc Cg0 Ck0 R0 R1 hS P hg hk hr

set_option maxHeartbeats 1600000 in
theorem sma_LPone {C : ℝ} (h1 : Cc + 1 ≤ C) (h2 : Cc * (26 * (1 + Cc) ^ 6) ≤ C) (h3 : Cg + 360000 * Cc ^ 5 * Cg ≤ C) (h4 : 2 * ((2 * Ck + 1) ^ 4 * Ck) + 4 * (Cg + 360000 * Cc ^ 5 * Cg) * (2500 * (Cc + 1) ^ 2) ≤ C)
    (h5 : 90000 * Cc ^ 3 * Cg ≤ C) : sm_LP F a R C (fun x y => J (y - x)) (fun x y => sma_u (sma_g F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2)) J (y - x)) := by
  have a0 := h.a0
  have S1 := sma_S B a
  have C0 : 0 < C := by linarith
  set S := (F.L : ℝ) ^ (F.J a + F.m a) with hSd
  set g := sma_g F.Nc (F.L ^ F.N a) (F.m2 a) (S / 2) with hgd
  set ρ := R / a with hρ
  have S0 : 0 < S := by linarith
  have r1 : 1 ≤ ρ := S1.trans hS
  have r0 : 0 < ρ := by linarith
  have aρ : a * ρ = R := by rw [hρ]; field_simp
  have m0 := sma_m0 B a
  have mM := sma_mM B a
  have M0 : (0:ℝ) < ((F.L ^ F.N a : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (F.L ^ F.N a)
  have sd : F.side a = a * ((F.L ^ F.N a : ℕ) : ℝ) := by unfold sm_Fam.side; push_cast; rfl
  have mρ : F.m2 a * ρ ^ 2 = R ^ 2 / F.side a ^ 2 := by
    rw [sd, mul_pow, hρ, eq_div_iff (by positivity)]
    calc _ = (F.m2 a * ((F.L ^ F.N a : ℕ) : ℝ) ^ 2) * (R / a) ^ 2 * a ^ 2 := by ring
      _ = _ := by rw [mM]; field_simp
  have mρ1 : F.m2 a * ρ ^ 2 ≤ 1 := by
    rw [mρ, div_le_one (by have := h.side1; positivity)]
    exact pow_le_pow_left₀ R0.le (R1.trans h.side1) 2
  have ds : ∀ x y : F.Site a, F.dst a x y = a * cov_len (y - x) := fun _ _ => rfl
  have rng : ∀ (c : ℝ) (x y : F.Site a), c ≤ C → (cov_len (y - x) : ℝ) ≤ c * ρ → F.dst a x y ≤ C * R := fun c x y h1 h2 => by
    rw [ds, ← aρ]
    calc _ ≤ a * (c * ρ) := by gcongr
      _ ≤ a * (C * ρ) := by gcongr
      _ = _ := by ring
  have g0 : ∀ z, |g z| ≤ Cg / max S (cov_len z : ℝ) ^ 2 := fun z => by simpa [cov_diffs] using hg [] (by simp) (Nat.zero_le _) z
  refine ⟨fun x y => sma_LPeq B h.tosma_Ok J x y, fun x y z => by simp only [add_sub_add_right_eq_sub], fun x y z => by simp only [add_sub_add_right_eq_sub], fun x y => P.J0 _,
    fun x y hxy => rng Cc x y (by linarith) (P.Jr _ hxy), fun n hn w x y => ?_, fun x => ?_, fun x hx => ?_, fun x y hxy => rng (Cc + 1) x y h1 (sma_u_rng B h.tosma_Ok P (by positivity) hS _ hxy), fun n hn w x y => ?_, fun x => ?_, fun x => ?_⟩
  · rw [sma_diffs_J]
    have := P.Jd ((mom_steps [] (List.ofFn w)).map (mom_pr (F.L ^ F.N a))) (fun b hb => by
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      exact sma_St_of (mom_steps_ok _ _ b' hb')) (by rw [List.length_map, sma_steps_len]; omega) (y - x)
    rw [List.length_map, sma_steps_len] at this
    refine this.trans ?_
    rw [show a / R = ρ⁻¹ by rw [hρ, inv_div], inv_pow, ← div_eq_mul_inv]
    gcongr; linarith
  · have e : ∑ y, J (y - x) = ∑ z, J z := Equiv.sum_comp (Equiv.subRight x) J
    have k := sma_kg_sum (F.m2 a) V
    rw [sum_congr rfl fun z _ => P.kg z, sum_sub_distrib, sum_ite_eq' univ (0 : F.Site a), ite_eq_left (mem_univ _)] at k
    have v0 : 0 ≤ ∑ z, V z := sum_nonneg fun z _ => P.V0 z
    rw [e, show ∑ z, J z - 1 = -(F.m2 a * ∑ z, V z) by linarith, abs_neg, abs_of_nonneg (mul_nonneg m0.le v0), mul_div_assoc, ← mρ]
    calc _ ≤ F.m2 a * (Cc * ρ ^ 2) := by gcongr; exact P.Vs
      _ = Cc * (F.m2 a * ρ ^ 2) := by ring
      _ ≤ _ := by gcongr; linarith
  · obtain ⟨f1, f2⟩ := h.far x hx
    rw [sd] at f1
    have := sma_JO a0 h.a1 m0.le (by linarith : 0 ≤ Cc) P.V0 P.kg (fun z hz => by
      calc a * (cov_len z : ℝ) ≤ a * (Cc * ρ) := by gcongr; exact P.Vr z hz
        _ = Cc * R := by rw [← aρ]; ring
        _ ≤ Cc := mul_le_of_le_one_right (by linarith) R1) P.Vs x f1 f2
    refine this.trans ?_
    have O0 : 0 < F.Om a x := sma_conf_pos _
    calc _ = Cc * (26 * (1 + Cc) ^ 6) * (a * ρ) ^ 2 * F.Om a x ^ 3 := by unfold sm_Fam.Om; ring
      _ ≤ _ := by rw [aρ]; gcongr
  · rw [sma_diffs_J, sma_u_diffs]
    set as := mom_steps [] (List.ofFn w) with has
    have l : as.length = n := sma_steps_len w
    have hD : ∀ z : F.Site a, |cov_diffs (as.map (mom_pr (F.L ^ F.N a))) g z| ≤ Cg / S ^ n / max S (cov_len z : ℝ) ^ 2 := fun z => by
      refine (hg as (mom_steps_ok _ _) (by omega) z).trans ?_
      rw [l, div_div, pow_add]
      gcongr
      exact le_max_left _ _
    have m1 : 0 < max S (cov_len (y - x) : ℝ) := lt_max_of_lt_left S0
    have e1 : a * F.Lam a = S⁻¹ := by unfold sm_Fam.Lam sm_Fam.Li; rw [← hSd]; field_simp
    have e2 : max (F.Li a) (F.dst a x y) = a * max S (cov_len (y - x) : ℝ) := by rw [mul_max_of_nonneg _ _ a0.le]; rfl
    refine (abs_sub _ _).trans ((add_le_add (hD _) (sma_cv_all P hc S1 hS (by positivity) hD _)).trans ?_)
    rw [e1, e2]
    calc _ = (Cg + 360000 * Cc ^ 5 * Cg) * (S⁻¹ ^ n / max S (cov_len (y - x) : ℝ) ^ 2) := by rw [inv_pow]; field_simp
      _ ≤ C * (S⁻¹ ^ n / max S (cov_len (y - x) : ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp
  · rw [sma_shift_L1]
    exact (sma_u_L1 P hc S1 hS m0.le mρ1 Cg0 g0 Ck0 hk hr fun z hz => sma_u_rng B h.tosma_Ok P (by positivity) hS z hz).trans h4
  · have e : F.C1 a 0 0 = g 0 := by rw [sma_C1eq B h.tosma_Ok]; simp [sma_C1, hgd, hSd]
    beta_reduce
    rw [sub_self, e]
    have := sma_cv_near P hc S1 hS Cg0 g0 (z := 0) (by rw [cov_len_ok.zero]; push_cast; positivity)
    unfold sma_u
    rw [sub_sub_cancel_left, abs_neg]
    refine this.trans ?_
    calc _ ≤ C / ρ ^ 2 := by gcongr
      _ = _ := by rw [hρ]; field_simp
end
end Rg
