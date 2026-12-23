import DSTriviality.GradEst

/-!
# Regular scales

`good_reg`: a scale `m = 2^k ≥ 64` with `χ_{2^ρ m} ≥ χ_{64m} + χ_m` is regular (Aizenman and Duminil-Copin, proof of Theorem 5.12).
`small_reg`: scales below a fixed bound are regular with a constant that depends on the bound.
-/

open Finset

namespace DSTriviality.Flat

open Current

variable {G : Z4 → ℝ}

lemma chiB_nonneg (h : ∀ x, 0 ≤ G x) (r : ℕ) : 0 ≤ chiB G r := sum_nonneg fun _ _ => h _

lemma chiB_mono (h : ∀ x, 0 ≤ G x) {r s : ℕ} (k : r ≤ s) : chiB G r ≤ chiB G s :=
  sum_le_sum_of_subset_of_nonneg (fun _ hv => mem_zb.2 ((mem_zb.1 hv).trans k)) fun _ _ _ => h _

lemma zb_sub {r s : ℕ} (k : r ≤ s) : zb r ⊆ zb s := fun _ hv => mem_zb.2 ((mem_zb.1 hv).trans k)

/-- `G` is at most its mean over a ball that is four times smaller. -/
lemma chi_ge (m4 : Mono4 G) {v : Z4} {r : ℕ} (h : 4 * r ≤ nrm v) : (2 * r + 1 : ℝ) ^ 4 * G v ≤ chiB G r := by
  have := card_nsmul_le_sum (zb r) G (G v) fun u hu => m4 u v ((Nat.mul_le_mul_left 4 (mem_zb.1 hu)).trans h)
  rw [zb_card, nsmul_eq_mul] at this
  exact_mod_cast this

/-- `G` is at least its mean over the sites between `4r` and `R`. -/
lemma chi_diff (h : ∀ x, 0 ≤ G x) (m4 : Mono4 G) {u : Z4} {r R : ℕ} (hr : r ≤ R) (hu : 4 * nrm u ≤ r + 1) : chiB G R - chiB G r ≤ (2 * R + 1 : ℝ) ^ 4 * G u := by
  unfold chiB
  rw [← sum_sdiff (zb_sub hr), add_sub_cancel_right]
  refine (sum_le_card_nsmul _ _ (G u) fun v hv => m4 u v ?_).trans ?_
  · have := (mem_sdiff.1 hv).2; rw [mem_zb] at this; omega
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (h u)
    have := (card_le_card (sdiff_subset (s := zb R) (t := zb r))).trans_eq (zb_card R)
    exact_mod_cast this

/-- From one site to another along a path. -/
lemma path (v : Z4) {g : ℝ} : ∀ (n : ℕ) (w : Z4), ∑ i, (w i - v i).natAbs = n →
    (∀ z z' : Z4, (∀ i, (z i - v i).natAbs ≤ (w i - v i).natAbs) → Spin.nn z z' → |G z' - G z| ≤ g) → |G w - G v| ≤ n * g := fun n => by
  induction n with
  | zero =>
    intro w h _
    have : w = v := funext fun i => by have := (sum_eq_zero_iff.1 h) i (mem_univ i); omega
    simp [this]
  | succ n ih =>
    intro w h H
    obtain ⟨i, _, hi⟩ : ∃ i ∈ univ, (w i - v i).natAbs ≠ 0 := by
      by_contra k; push Not at k; rw [sum_eq_zero k] at h; omega
    -- one step from `w` towards `v`
    set e : ℤ := if v i < w i then -1 else 1 with he
    have e1 : (w i + e - v i).natAbs + 1 = (w i - v i).natAbs := by rw [he]; split_ifs <;> omega
    set w' : Z4 := Function.update w i (w i + e) with hw'
    have wi : w' i = w i + e := by rw [hw', Function.update_self]
    have wo : ∀ l, l ≠ i → w' l = w l := fun l hl => by rw [hw', Function.update_of_ne hl]
    have le : ∀ l, (w' l - v l).natAbs ≤ (w l - v l).natAbs := fun l => by
      by_cases hl : l = i
      · rw [hl, wi]; omega
      · rw [wo l hl]
    have s : ∑ l, (w' l - v l).natAbs = n := by
      rw [← add_sum_erase _ _ (mem_univ i)] at h ⊢
      rw [sum_congr rfl fun l hl => by rw [wo l (ne_of_mem_erase hl)], wi]; omega
    have a := ih w' s fun z z' hz => H z z' fun l => (hz l).trans (le l)
    have b := H w' w le ⟨i, by rw [wi, he]; split_ifs <;> omega, wo⟩
    have := abs_sub_le (G w) (G w') (G v)
    push_cast
    linarith

lemma Reg.weaken {P P' c c' : ℝ} {k : ℕ} (R : Reg G P c k) (h : ∀ x, 0 ≤ G x) (hP : P ≤ P') (hc : c' ≤ c) : Reg G P' c' k where
  P1 v w a b c d := (R.P1 v w a b c d).trans (mul_le_mul_of_nonneg_right hP (h _))
  P2 v w a b c d := (R.P2 v w a b c d).trans (by have := h v; gcongr)
  P3 v w a b := R.P3 v w a ((mul_le_mul_of_nonneg_right hP (by positivity)).trans_lt b)
  P4 := le_trans (by have := chiB_nonneg h (2 ^ k); gcongr) R.P4

/-- The constant `A` in the regular scales. -/
noncomputable def cA (ρ : ℕ) : ℝ := 64 ^ 4 * (3 * 2 ^ ρ) ^ 4

set_option maxHeartbeats 1000000 in
/-- **Good scales are regular.** -/
theorem good_reg (M : Mon G) (m4 : Mono4 G) {c₄ : ℝ} (h4 : 0 < c₄) (sl : Slide G c₄) {ρ k : ℕ} (hk : 6 ≤ k)
    (hg : chiB G (64 * 2 ^ k) + chiB G (2 ^ k) ≤ chiB G (2 ^ (k + ρ))) (pos : ∀ v, 0 < G v) :
    Reg G (1024 * cA ρ ^ 2 + 128 * c₄ * cA ρ + 32) (1 / cA ρ) k := by
  have nn := M.nonneg
  set m := 2 ^ k with hm
  have m64 : 64 ≤ m := by calc 64 = 2 ^ 6 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right two_pos hk
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set D : ℝ := (3 * 2 ^ ρ) ^ 4 with hD
  set A := cA ρ with hA
  have D1 : 1 ≤ D := by
    have : (1 : ℝ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
    exact one_le_pow₀ (by linarith)
  have AD : A = 64 ^ 4 * D := rfl
  have A1 : 1 ≤ A := by rw [AD]; nlinarith
  have DA : D ≤ A := by rw [AD]; nlinarith
  have x0 : 0 < chiB G m := sum_pos (fun _ _ => pos _) ⟨0, mem_zb.2 (by rw [nrm_zero]; omega)⟩
  -- (*)
  have a : ∀ u, nrm u ≤ 16 * m → chiB G m ≤ D * m ^ 4 * G u := fun u hu => by
    have big : 64 * m ≤ 2 ^ (k + ρ) := by
      by_contra h
      have := chiB_mono nn (le_of_not_ge h)
      linarith
    have := chi_diff nn m4 (u := u) big (by omega)
    have t : (2 * ((2 ^ (k + ρ) : ℕ) : ℝ) + 1) ^ 4 ≤ D * m ^ 4 := by
      rw [hD, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 4
      have : (1 : ℝ) ≤ 2 ^ (k + ρ) := one_le_pow₀ (by norm_num)
      rw [hm]; push_cast; rw [mul_assoc, ← pow_add, add_comm ρ k]; linarith
    have := mul_le_mul_of_nonneg_right t (nn u)
    linarith
  -- (**)
  have b : ∀ x, m ≤ 16 * nrm x → m ^ 4 * G x ≤ 64 ^ 4 * chiB G m := fun x hx => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have e : m = 64 * 2 ^ j := by rw [hm, pow_add]; norm_num
    have c := chi_ge m4 (v := x) (r := 2 ^ j) (by omega)
    have l : ((2 ^ j : ℕ) : ℝ) ^ 4 * G x ≤ (2 * ((2 ^ j : ℕ) : ℝ) + 1) ^ 4 * G x := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (2 ^ j)]) 4) (nn x)
    have t := (l.trans c).trans (chiB_mono nn (r := 2 ^ j) (s := m) (by omega))
    have em : (m : ℝ) = 64 * ((2 ^ j : ℕ) : ℝ) := by rw [e]; push_cast; ring
    rw [em, mul_pow]; linarith
  have cmp : ∀ x u, m ≤ 16 * nrm x → nrm u ≤ 16 * m → G x ≤ A * G u := fun x u hx hu => by
    have h1 := a u hu
    have h2 := b x hx
    have : (m : ℝ) ^ 4 * G x ≤ m ^ 4 * (A * G u) := by rw [AD]; nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have A2 : A ≤ A ^ 2 := by nlinarith
  have P0 : A ≤ 1024 * A ^ 2 + 128 * c₄ * A + 32 := by nlinarith [show 0 ≤ 128 * c₄ * A by positivity]
  refine ⟨fun v w h1 h2 h3 h4 => ?_, fun v w h1 h2 h3 h4 => ?_, fun v w h1 h2 => ?_, ?_⟩
  · exact (cmp v w (by omega) (by omega)).trans (mul_le_mul_of_nonneg_right P0 (nn _))
  · -- P2
    have v0 : (0 : ℝ) < nrm v := by exact_mod_cast (by omega : 0 < nrm v)
    have v4 : (nrm v : ℝ) ≤ 4 * m := by exact_mod_cast h2
    have inv : 1 / (m : ℝ) ≤ 4 / nrm v := by rw [div_le_div_iff₀ m0 v0]; linarith
    have d0 : (0 : ℝ) ≤ nrm (v - w) := Nat.cast_nonneg _
    by_cases far : m ≤ 8 * nrm (v - w)
    · have c1 := cmp w v (by omega) (by omega)
      have ab : |G v - G w| ≤ A * G v := by rw [abs_le]; constructor <;> nlinarith [nn v, nn w]
      refine ab.trans (mul_le_mul_of_nonneg_right ?_ (nn v))
      have f : (m : ℝ) ≤ 8 * nrm (v - w) := by exact_mod_cast far
      have : 1 ≤ 32 * ((nrm (v - w) : ℝ) / nrm v) := by rw [mul_div_assoc', le_div_iff₀ v0]; linarith
      calc A ≤ A * (32 * ((nrm (v - w) : ℝ) / nrm v)) := le_mul_of_one_le_right (by linarith) this
        _ = 32 * A * ((nrm (v - w) : ℝ) / nrm v) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ 128 * c₄ * A := by positivity
          nlinarith
    · have key := path (G := G) v (g := 64 * A ^ 2 / m * G v) _ w rfl fun z z' hz hn => by
        have zn : nrm (z - v) ≤ nrm (v - w) := by
          rw [nrm_sub_comm v w]
          exact nrm_le.2 fun i => (hz i).trans (le_nrm (w - v) i)
        have t1 := nrm_tri v z
        have t2 := nrm_tri z v
        rw [nrm_sub_comm] at t1
        have z1 : m ≤ 4 * nrm z := by omega
        have gz := M.grad (v := z) (z := z') (by omega) (K := A) (cmp _ _ (by
          have : nrm (Fin.cons ((nrm z / 2 : ℕ) : ℤ) 0 : Z4) ≥ nrm z / 2 := (le_of_eq (by rw [Fin.cons_zero, Int.natAbs_natCast])).trans (le_nrm (Fin.cons ((nrm z / 2 : ℕ) : ℤ) 0 : Z4) 0)
          omega) (by omega)) hn
        refine gz.trans ?_
        have z0 : (0 : ℝ) < nrm z := by exact_mod_cast (by omega : 0 < nrm z)
        have zv := cmp z v (by omega) (by omega)
        have zz : (m : ℝ) ≤ 4 * nrm z := by exact_mod_cast z1
        have i2 : 1 / (nrm z : ℝ) ≤ 4 / m := by rw [div_le_div_iff₀ z0 m0]; linarith
        calc _ = 16 * A * (1 / nrm z) * G z := by ring
          _ ≤ 16 * A * (4 / m) * (A * G v) := by have := nn z; gcongr
          _ = _ := by ring
      have cnt : ((∑ i, (w i - v i).natAbs : ℕ) : ℝ) ≤ 4 * nrm (v - w) := by
        rw [nrm_sub_comm v w]
        have := sum_le_card_nsmul univ (fun i => (w i - v i).natAbs) (nrm (w - v)) fun i _ => le_nrm (w - v) i
        rw [card_univ, Fintype.card_fin, smul_eq_mul] at this
        exact_mod_cast this
      rw [abs_sub_comm]
      refine key.trans ?_
      have g0 : 0 ≤ 64 * A ^ 2 / m * G v := by have := nn v; positivity
      calc _ ≤ 4 * nrm (v - w) * (64 * A ^ 2 / m * G v) := by gcongr
        _ = 256 * A ^ 2 * nrm (v - w) * (1 / m) * G v := by ring
        _ ≤ 256 * A ^ 2 * nrm (v - w) * (4 / nrm v) * G v := by have := nn v; gcongr
        _ = 1024 * A ^ 2 * (nrm (v - w) / nrm v) * G v := by ring
        _ ≤ _ := by
          have := nn v
          gcongr
          have : 0 ≤ 128 * c₄ * A := by positivity
          linarith
  · -- P3
    set P := 1024 * A ^ 2 + 128 * c₄ * A + 32 with hP
    have P32 : 32 ≤ P := by nlinarith [show 0 ≤ 128 * c₄ * A by positivity]
    have h2' : P * m < nrm w := by rw [hm]; push_cast; exact h2
    have w32 : (32 : ℝ) * m < nrm w := (mul_le_mul_of_nonneg_right P32 m0.le).trans_lt h2'
    have w32' : 32 * m < nrm w := by exact_mod_cast w32
    set r := nrm w / 4 with hr
    have mr : m ≤ r := by omega
    have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have wr : (nrm w : ℝ) ≤ 8 * r := by exact_mod_cast (by omega : nrm w ≤ 8 * r)
    have e1 := chi_ge m4 (v := w) (r := r) (by omega)
    have e2 := sl m r (by omega) mr
    have e3 := a v (by omega)
    rw [div_le_iff₀ (by positivity)] at e2
    have e4 : (r : ℝ) ^ 4 * G w ≤ (2 * r + 1) ^ 4 * G w := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0.le (by linarith) 4) (nn w)
    have e5 : (r : ℝ) ^ 2 * (r ^ 2 * G w) ≤ r ^ 2 * (c₄ * D * m ^ 2 * G v) := by
      calc _ = (r : ℝ) ^ 4 * G w := by ring
        _ ≤ c₄ * (chiB G m / m ^ 2) * r ^ 2 := by linarith
        _ ≤ c₄ * (D * m ^ 4 * G v / m ^ 2) * r ^ 2 := by gcongr
        _ = _ := by field_simp
    have e6 := le_of_mul_le_mul_left e5 (by positivity)
    have Pm : P * m ≤ 8 * r := by linarith
    have Pm2 : P * m * (P * m) ≤ 8 * r * (8 * r) := mul_le_mul Pm Pm (by positivity) (by positivity)
    have PP : 128 * (c₄ * D) ≤ P * P := by
      have : 128 * (c₄ * D) ≤ P := by
        have : c₄ * D ≤ c₄ * A := by gcongr
        linarith [sq_nonneg A]
      exact this.trans (le_mul_of_one_le_right (by linarith) (by linarith))
    have fin : (r : ℝ) ^ 2 * G w ≤ r ^ 2 * (1 / 2 * G v) := by
      refine e6.trans ?_
      have : c₄ * D * m ^ 2 ≤ r ^ 2 / 2 := by linarith [mul_le_mul_of_nonneg_right PP (sq_nonneg (m : ℝ))]
      calc _ ≤ r ^ 2 / 2 * G v := mul_le_mul_of_nonneg_right this (nn v)
        _ = _ := by ring
    exact le_of_mul_le_mul_left fin (by positivity)
  · -- P4
    have low : (m : ℝ) ^ 4 * (chiB G m / (D * m ^ 4)) ≤ chiB G (2 * m) - chiB G m := by
      unfold chiB
      rw [← sum_sdiff (zb_sub (by omega : m ≤ 2 * m)), add_sub_cancel_right]
      have := card_nsmul_le_sum (zb (2 * m) \ zb m) G (chiB G m / (D * m ^ 4)) fun v hv => by
        rw [div_le_iff₀' (by positivity)]
        exact a v ((mem_zb.1 (mem_sdiff.1 hv).1).trans (by omega))
      refine le_trans ?_ this
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg x0.le (by positivity))
      rw [card_sdiff_of_subset (zb_sub (by omega)), zb_card, zb_card]
      have : m ^ 4 + (2 * m + 1) ^ 4 ≤ (2 * (2 * m) + 1) ^ 4 := by
        have h1 : (2 * (2 * m) + 1) = 2 * m + (2 * m + 1) := by ring
        rw [h1]
        nlinarith [Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2), Nat.zero_le m]
      exact_mod_cast Nat.le_sub_of_add_le this
    have e : (m : ℝ) ^ 4 * (chiB G m / (D * m ^ 4)) = 1 / D * chiB G m := by field_simp
    rw [e] at low
    have : 1 / A * chiB G m ≤ 1 / D * chiB G m := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by linarith) DA) x0.le
    linarith

/-- Bounds on `G` from (C1) and (C2). -/
structure Bds (G : Z4 → ℝ) (J C₁ c₂ : ℝ) : Prop where
  J0 : 0 < J
  c0 : 0 < c₂
  up : ∀ v, v ≠ 0 → J * G v ≤ C₁ / (nrm v : ℝ) ^ 2
  up0 : J * G 0 ≤ C₁
  lo : ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * G v

/-- **Small scales are regular**, with constants that depend only on those in the bounds. -/
theorem small_reg {C₁ c₂ : ℝ} (C0 : 0 < C₁) (c0 : 0 < c₂) (N : ℕ) :
    ∃ P c : ℝ, 0 ≤ P ∧ 0 < c ∧ ∀ {G : Z4 → ℝ} {J : ℝ}, Bds G J C₁ c₂ → (∀ x, 0 ≤ G x) → (∀ v, G v ≤ G 0) → ∀ k, 2 ^ k ≤ N → Reg G P c k := by
  rcases Nat.eq_zero_or_pos N with rfl | N1
  · exact ⟨0, 1, le_rfl, one_pos, fun _ _ _ k hk => absurd hk (by have := Nat.two_pow_pos k; omega)⟩
  have N0 : (1 : ℝ) ≤ N := by exact_mod_cast N1
  set F : ℝ := (4 * N) ^ 3 with hF
  have F1 : 1 ≤ F := one_le_pow₀ (by linarith)
  set A := C₁ * F / c₂ with hA
  have A0 : 0 < A := by positivity
  set P := A * (4 * N) + 2 * A + 1 with hP
  have P1 : 1 ≤ P := by linarith [show 0 ≤ A * (4 * N) by positivity]
  have PA : A ≤ P := by linarith [show 0 ≤ A * (4 * N) by positivity]
  refine ⟨P, 1 / (A * (3 * N) ^ 4), by linarith, by positivity, ?_⟩
  intro G J B nn h0
  obtain ⟨J0, -, up, up0, lo⟩ := B
  have hi : ∀ v, J * G v ≤ C₁ := fun v => (mul_le_mul_of_nonneg_left (h0 v) J0.le).trans up0
  have low : ∀ u, nrm u ≤ 4 * N → c₂ / F ≤ J * G u := fun u hu => by
    have g : ∀ u : Z4, u ≠ 0 → nrm u ≤ 4 * N → c₂ / F ≤ J * G u := fun u h0 hu => by
      refine le_trans ?_ (lo u h0)
      have u1 : (0 : ℝ) < nrm u := by exact_mod_cast nrm_pos h0
      refine div_le_div_of_nonneg_left c0.le (by positivity) (pow_le_pow_left₀ u1.le ?_ 3)
      exact_mod_cast hu
    by_cases h : u = 0
    · subst h
      refine (g (fun _ => 1) (fun h => by have := congrFun h 0; simp at this) (nrm_le.2 fun i => by simp; omega)).trans ?_
      exact mul_le_mul_of_nonneg_left (h0 _) J0.le
    · exact g u h hu
  have cmp : ∀ x u, nrm u ≤ 4 * N → G x ≤ A * G u := fun x u hu => by
    have h1 := hi x
    have h2 := low u hu
    refine le_of_mul_le_mul_left (?_ : J * G x ≤ J * (A * G u)) J0
    calc _ ≤ C₁ := h1
      _ = A * (c₂ / F) := by rw [hA]; field_simp
      _ ≤ A * (J * G u) := by gcongr
      _ = _ := by ring
  refine fun k hk => ⟨fun v w h1 h2 h3 h4 => ?_, fun v w h1 h2 h3 h4 => ?_, fun v w h1 h2 => ?_, ?_⟩
  · exact (cmp v w (by omega)).trans (mul_le_mul_of_nonneg_right PA (nn _))
  · by_cases e : v = w
    · subst e; simp [nrm_zero]
    · have d1 : (1 : ℝ) ≤ nrm (v - w) := by exact_mod_cast nrm_pos (sub_ne_zero.2 e)
      have v0 : (0 : ℝ) < nrm v := by
        have := Nat.two_pow_pos k
        exact_mod_cast (by omega : 0 < nrm v)
      have vN : (nrm v : ℝ) ≤ 4 * N := by exact_mod_cast (by omega : nrm v ≤ 4 * N)
      have c1 := cmp w v (by omega)
      have c2 := cmp v v (by omega)
      have ab : |G v - G w| ≤ A * G v := by rw [abs_le]; constructor <;> linarith [nn v, nn w]
      refine ab.trans (mul_le_mul_of_nonneg_right ?_ (nn v))
      rw [mul_div_assoc', le_div_iff₀ v0]
      calc A * nrm v ≤ A * (4 * N) := by gcongr
        _ ≤ P * 1 := by linarith
        _ ≤ _ := by gcongr
  · have wP : P < nrm w := lt_of_le_of_lt (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))) h2
    have w0 : w ≠ 0 := fun h => by rw [h, nrm_zero] at wP; norm_num at wP; linarith
    have w1 : (0 : ℝ) < nrm w := by linarith
    have u := up w w0
    have l := low v (by omega)
    refine le_of_mul_le_mul_left (?_ : J * G w ≤ J * (1 / 2 * G v)) J0
    calc _ ≤ C₁ / (nrm w : ℝ) ^ 2 := u
      _ ≤ C₁ / (2 * A) := by
        refine div_le_div_of_nonneg_left C0.le (by positivity) ?_
        have : 2 * A ≤ P := by linarith [show 0 ≤ A * (4 * N) by positivity]
        nlinarith
      _ = 1 / 2 * (c₂ / F) := by rw [hA]; field_simp
      _ ≤ 1 / 2 * (J * G v) := by gcongr
      _ = _ := by ring
  · set m := 2 ^ k with hm
    have m1 : 1 ≤ m := Nat.one_le_two_pow
    -- one site at distance `2m`
    have e1 : nrm (ek (k + 1)) = 2 * m := by rw [nrm_ek, pow_succ, mul_comm]
    have st : chiB G m + G (ek (k + 1)) ≤ chiB G (2 * m) := by
      unfold chiB
      rw [← sum_sdiff (zb_sub (by omega : m ≤ 2 * m)), add_comm]
      refine add_le_add (single_le_sum (f := G) (fun _ _ => nn _) ?_) le_rfl
      rw [mem_sdiff, mem_zb, mem_zb, e1]; omega
    have ub : chiB G m ≤ (3 * N) ^ 4 * (A * G (ek (k + 1))) := by
      refine (sum_le_card_nsmul _ _ _ fun v _ => cmp v (ek (k + 1)) (by omega)).trans ?_
      rw [zb_card, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg A0.le (nn _))
      push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ 4
      exact_mod_cast (by omega : 2 * m + 1 ≤ 3 * N)
    have : 1 / (A * (3 * N) ^ 4) * chiB G m ≤ G (ek (k + 1)) := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
    linarith

end DSTriviality.Flat
