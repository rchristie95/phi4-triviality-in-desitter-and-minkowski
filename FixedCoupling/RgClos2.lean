import FixedCoupling.RgClos

/-!
# Lemma 1 of `notes/t6_combinatorics.md` for `ℤ⁴` and for the torus

`clos_lemma1a`, `clos_lemma1b`, `clos_lemma1c`: Lemma 1 (a), (b), (c) for polymers of blocks of
`ℤ⁴`, with the closure `clos` and the graph `grid` of `RgPoly`, `L ≥ 81`, `ξ = 1/625`.

`clos_torus1a`, `clos_torus1b`, `clos_torus1c`: the same on the torus with `M` blocks of the next
scale and `L * M` blocks of scale `j` in each direction. The text has `M ≥ L ≥ 81`; here `M ≥ 4`
is enough. Blocks are points of `Fin 4 → ZMod (L * M)`.

`clos_conn`, `clos_torus_conn`: the closure of a connected polymer is connected (used in the text
without proof, where `A_+(X')` is written as one power of `ρ`).

Differences from the text: none in the statements of (b) and (c); (a) is proved for `L ≥ 16`.
The torus has the same number of blocks in each of the four directions, as in the text.
-/

open Finset

namespace Rg

/-- The line of integer positions. -/
def clos_lineZ (L : ℕ) (hL : 0 < L) : clos_Line L ℤ ℤ where
  near x y := |x - y| ≤ 1
  near_symm x y h := by rwa [abs_sub_comm]
  nb x := Finset.Icc (x - 1) (x + 1)
  nb_card x := by rw [Int.card_Icc]; omega
  mem_nb x y h := by rw [abs_le] at h; rw [Finset.mem_Icc]; omega
  self_nb x := by rw [Finset.mem_Icc]; omega
  u x := x / (L : ℤ)
  s D := Finset.Icc (D - 1) (D + 1)
  t D := Finset.Icc (D - 2) (D + 2)
  r D x := x - L * (D - 1)
  self_s D := by rw [Finset.mem_Icc]; omega
  s_card D := by rw [Int.card_Icc]; omega
  t_card D := by rw [Int.card_Icc]; omega
  disj D E h := by
    rw [Finset.disjoint_left]
    intro F h1 h2
    rw [Finset.mem_Icc] at h h1 h2
    omega
  r_nonneg D x h := by
    rw [Finset.mem_Icc] at h
    have hL' : (0 : ℤ) < L := by omega
    have := (Int.le_ediv_iff_mul_le hL').1 h.1
    linarith
  r_lt D x h := by
    rw [Finset.mem_Icc] at h
    have hL' : (0 : ℤ) < L := by omega
    have := (Int.ediv_lt_iff_lt_mul hL').1 (show x / (L : ℤ) < D + 2 by omega)
    linarith
  r_lip D x y _ _ h := by
    rwa [show x - L * (D - 1) - (y - L * (D - 1)) = x - y by ring]
  r_inj D x y _ _ h := by
    have hL' : (L : ℤ) ≠ 0 := by omega
    have e : ∀ z : ℤ, (z - L * (D - 1)) / (L : ℤ) = z / L - (D - 1) := fun z => by
      rw [show z - L * (D - 1) = z + L * (-(D - 1)) by ring, Int.add_mul_ediv_left _ _ hL']
      ring
    rw [e, e] at h
    linarith
  r_mid D x h := by
    have hL' : (0 : ℤ) < L := by omega
    have h1 := (Int.le_ediv_iff_mul_le hL').1 h.ge
    have h2 := (Int.ediv_lt_iff_lt_mul hL').1 (show x / (L : ℤ) < D + 1 by omega)
    constructor <;> linarith
  r_exit D x y h h' hxy := by
    have hL' : (0 : ℤ) < L := by omega
    rw [Finset.mem_Icc] at h h'
    rw [abs_le] at hxy
    have h1 := (Int.le_ediv_iff_mul_le hL').1 h.1
    have h2 := (Int.ediv_lt_iff_lt_mul hL').1 (show x / (L : ℤ) < D + 2 by omega)
    by_cases c : D - 1 ≤ y / (L : ℤ)
    · have h3 := (Int.le_ediv_iff_mul_le hL').1 (show D + 2 ≤ y / (L : ℤ) by omega)
      right
      have e : (D + 2) * (L : ℤ) = L * (D - 1) + 3 * L := by ring
      omega
    · have h3 := (Int.ediv_lt_iff_lt_mul hL').1 (show y / (L : ℤ) < D - 1 by omega)
      left
      have e : (D - 1) * (L : ℤ) = L * (D - 1) := by ring
      omega
  near_u x y h := by
    have hL' : (L : ℤ) ≠ 0 := by omega
    have hL1 : (0 : ℤ) < L := by omega
    rw [abs_le] at h
    have h1 := Int.ediv_le_ediv hL1 (show y ≤ x + L by omega)
    have h2 := Int.ediv_le_ediv hL1 (show x ≤ y + L by omega)
    have e : ∀ z : ℤ, (z + L) / (L : ℤ) = z / L + 1 := fun z => by
      have := Int.add_mul_ediv_right z 1 hL'
      rwa [one_mul] at this
    rw [e] at h1 h2
    rw [Finset.mem_Icc]
    omega

theorem clos_lineZ_graph (L : ℕ) (hL : 0 < L) : (clos_lineZ L hL).clos_graph = grid := rfl

theorem clos_lineZ_cl (L : ℕ) (hL : 0 < L) (X : Finset (Fin 4 → ℤ)) :
    (clos_lineZ L hL).clos_cl X = clos L X := rfl

/-- **Lemma 1 (a)** for `ℤ⁴`: the closure of a small polymer has at most 16 blocks. -/
theorem clos_lemma1a (L : ℕ) (hL : 16 ≤ L) (X : Finset (Fin 4 → ℤ)) (hX : Small grid X) :
    (clos L X).card ≤ 16 :=
  (clos_lineZ L (by omega)).clos_a X hL hX

/-- **Lemma 1 (b)** for `ℤ⁴`: `(1 + ξ) |X'| ≤ |X|` with `ξ = 1/625`, if `X` is connected with
more than 16 blocks and `L ≥ 81`. -/
theorem clos_lemma1b (L : ℕ) (hL : 81 ≤ L) (X : Finset (Fin 4 → ℤ)) (hX : Conn grid X)
    (h16 : 16 < X.card) : (1 + 1 / 625 : ℝ) * ((clos L X).card : ℝ) ≤ X.card :=
  (clos_lineZ L (by omega)).clos_b_real X hL hX h16

/-- **Lemma 1 (c)** for `ℤ⁴`: `(1 + ξ) (|X'| - 16)₊ ≤ (|X| - 16)₊` for every connected `X`. -/
theorem clos_lemma1c (L : ℕ) (hL : 81 ≤ L) (X : Finset (Fin 4 → ℤ)) (hX : Conn grid X) :
    (1 + 1 / 625 : ℝ) * (((clos L X).card - 16 : ℕ) : ℝ) ≤ ((X.card - 16 : ℕ) : ℝ) :=
  (clos_lineZ L (by omega)).clos_c X hL hX

/-- The closure of a connected polymer is connected. -/
theorem clos_conn (L : ℕ) (hL : 0 < L) (X : Finset (Fin 4 → ℤ)) (hX : Conn grid X) :
    Conn grid (clos L X) := by
  refine (clos_lineZ L hL).clos_cl_conn X grid (fun D E h hne => ⟨hne, fun i => ?_⟩) hX
  have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 h i)
  rw [abs_le]
  omega

/-! ### The torus -/

/-- Blocks of the torus with `N` blocks in each direction: two blocks touch if they differ and
every coordinate differs by `-1`, `0` or `1`. -/
def clos_torus (N : ℕ) : SimpleGraph (Fin 4 → ZMod N) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ x i = y i + 1 ∨ y i = x i + 1
  symm := ⟨fun x y h => ⟨h.1.symm, fun i => by
    rcases h.2 i with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- The position at the next scale. -/
def clos_tu (L M : ℕ) (x : ZMod (L * M)) : ZMod M := ((x.val / L : ℕ) : ZMod M)

/-- The closure on the torus. -/
def clos_tcl (L M : ℕ) (X : Finset (Fin 4 → ZMod (L * M))) : Finset (Fin 4 → ZMod M) :=
  X.image fun x i => clos_tu L M (x i)

section
variable (L M : ℕ) [NeZero L] [NeZero M]

/-- Position counted from the start of the block `e`. -/
theorem clos_tval (e : ZMod M) (x : ZMod (L * M)) :
    (x - ((L * e.val : ℕ) : ZMod (L * M))).val =
      L * (clos_tu L M x - e).val + x.val % L := by
  have : NeZero (L * M) := ⟨mul_ne_zero (NeZero.ne L) (NeZero.ne M)⟩
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hK := ZMod.val_lt (clos_tu L M x - e)
  have hm := Nat.mod_lt x.val hL
  have hlt : L * (clos_tu L M x - e).val + x.val % L < L * M := by
    calc _ < L * (clos_tu L M x - e).val + L := by omega
      _ = L * ((clos_tu L M x - e).val + 1) := by ring
      _ ≤ L * M := Nat.mul_le_mul_left _ hK
  have h1 : (clos_tu L M x - e).val + e.val ≡ x.val / L [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, clos_tu]
    ring
  have h2 : L * ((clos_tu L M x - e).val + e.val) + x.val % L ≡ x.val [MOD L * M] := by
    have := (h1.mul_left' L).add_right (x.val % L)
    rwa [Nat.div_add_mod] at this
  have h3 : x - ((L * e.val : ℕ) : ZMod (L * M)) =
      ((L * (clos_tu L M x - e).val + x.val % L : ℕ) : ZMod (L * M)) := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
    rw [ZMod.natCast_zmod_val] at this
    rw [sub_eq_iff_eq_add]
    nth_rewrite 1 [← this]
    push_cast
    ring
  rw [h3, ZMod.val_natCast_of_lt hlt]

/-- Adding one moves the representative by one or wraps around. -/
theorem clos_val_succ (N : ℕ) [NeZero N] (z : ZMod N) :
    (z + 1).val = z.val + 1 ∨ (z.val = N - 1 ∧ (z + 1).val = 0) := by
  have hz := ZMod.val_lt z
  have e : z + 1 = ((z.val + 1 : ℕ) : ZMod N) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  by_cases h : z.val + 1 < N
  · left; rw [e, ZMod.val_natCast_of_lt h]
  · right
    have h' : z.val + 1 = N := by omega
    refine ⟨by omega, ?_⟩
    rw [e, h', ZMod.natCast_self, ZMod.val_zero]

theorem clos_star_val (hM : 4 ≤ M) (E D : ZMod M) :
    E ∈ ({D - 1, D, D + 1} : Finset (ZMod M)) ↔ (E - (D - 1)).val < 3 := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have v : ∀ k : ℕ, k < 3 → ((k : ℕ) : ZMod M).val = k := fun k hk =>
    ZMod.val_natCast_of_lt (by omega)
  constructor
  · rintro (rfl | rfl | rfl)
    · simp
    · have := v 1 (by omega)
      rw [show E - (E - 1) = ((1 : ℕ) : ZMod M) by push_cast; ring, this]; omega
    · have := v 2 (by omega)
      rw [show D + 1 - (D - 1) = ((2 : ℕ) : ZMod M) by push_cast; ring, this]; omega
  · intro h
    have e : E - (D - 1) = (((E - (D - 1)).val : ℕ) : ZMod M) := (ZMod.natCast_zmod_val _).symm
    generalize (E - (D - 1)).val = k at e h
    interval_cases k
    · left; linear_combination e
    · right; left; push_cast at e; linear_combination e
    · right; right; push_cast at e; linear_combination e

theorem clos_tr_iff (hM : 4 ≤ M) (D : ZMod M) (x : ZMod (L * M)) :
    clos_tu L M x ∈ ({D - 1, D, D + 1} : Finset (ZMod M)) ↔
      (x - ((L * (D - 1).val : ℕ) : ZMod (L * M))).val < 3 * L := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hm := Nat.mod_lt x.val hL
  rw [clos_star_val M hM, clos_tval]
  constructor
  · intro h
    nlinarith [Nat.mul_le_mul_left L (Nat.le_of_lt_succ h)]
  · intro h
    by_contra hn
    have h3 : L * 3 ≤ L * (clos_tu L M x - (D - 1)).val := Nat.mul_le_mul_left L (not_lt.1 hn)
    omega

theorem clos_near_u (x : ZMod (L * M)) :
    clos_tu L M (x + 1) = clos_tu L M x ∨ clos_tu L M (x + 1) = clos_tu L M x + 1 := by
  have : NeZero (L * M) := ⟨mul_ne_zero (NeZero.ne L) (NeZero.ne M)⟩
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  unfold clos_tu
  rcases clos_val_succ (L * M) x with h | ⟨h1, h2⟩
  · rw [h, Nat.succ_div]
    split_ifs
    · right; push_cast; rfl
    · left; rfl
  · right
    have e : x.val / L + 1 = M := by
      have : (x.val + 1) / L = x.val / L + if L ∣ x.val + 1 then 1 else 0 := Nat.succ_div
      have hp : 0 < L * M := Nat.mul_pos hL hM
      rw [show x.val + 1 = L * M by omega, Nat.mul_div_cancel_left _ hL,
        ite_eq_left (dvd_mul_right _ _)] at this
      exact this.symm
    have e' : ((x.val / L : ℕ) : ZMod M) + 1 = ((x.val / L + 1 : ℕ) : ZMod M) := by push_cast; rfl
    rw [h2, Nat.zero_div, e', e, ZMod.natCast_self, Nat.cast_zero]

/-- The line of positions on the torus. -/
def clos_lineT (hM : 4 ≤ M) : clos_Line L (ZMod (L * M)) (ZMod M) where
  near x y := x = y ∨ x = y + 1 ∨ y = x + 1
  near_symm x y h := by
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  nb x := {x - 1, x, x + 1}
  nb_card x := Finset.card_le_three
  mem_nb x y h := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h with h | h | h
    · exact Or.inr (Or.inl h.symm)
    · left; rw [h]; ring
    · exact Or.inr (Or.inr h)
  self_nb x := by simp
  u := clos_tu L M
  s D := {D - 1, D, D + 1}
  t D := {D - 2, D - 1, D, D + 1, D + 2}
  r D x := ((x - ((L * (D - 1).val : ℕ) : ZMod (L * M))).val : ℤ)
  self_s D := by simp
  s_card D := Finset.card_le_three
  t_card D := Finset.card_le_five
  disj D E h := by
    rw [Finset.disjoint_left]
    intro F h1 h2
    apply h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1] at h2
    · right; right; left; linear_combination -h2
    · right; left; linear_combination -h2
    · left; linear_combination -h2
    · right; right; right; left; linear_combination -h2
    · right; right; left; linear_combination -h2
    · right; left; linear_combination -h2
    · right; right; right; right; linear_combination -h2
    · right; right; right; left; linear_combination -h2
    · right; right; left; linear_combination -h2
  r_nonneg D x _ := Int.natCast_nonneg _
  r_lt D x h := by
    have := (clos_tr_iff L M hM D x).1 h
    exact_mod_cast this
  r_lip D x y hx hy h := by
    have : NeZero (L * M) := ⟨mul_ne_zero (NeZero.ne L) (NeZero.ne M)⟩
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have h1 := (clos_tr_iff L M hM D x).1 hx
    have h2 := (clos_tr_iff L M hM D y).1 hy
    have h4 : 4 * L ≤ L * M := by nlinarith
    rw [abs_le]
    rcases h with rfl | rfl | rfl
    · omega
    · rw [add_sub_right_comm] at h1 ⊢
      have := clos_val_succ (L * M) (y - ((L * (D - 1).val : ℕ) : ZMod (L * M)))
      omega
    · rw [add_sub_right_comm] at h2 ⊢
      have := clos_val_succ (L * M) (x - ((L * (D - 1).val : ℕ) : ZMod (L * M)))
      omega
  r_inj D x y hx hy h := by
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have h' : (x - ((L * (D - 1).val : ℕ) : ZMod (L * M))).val / L =
        (y - ((L * (D - 1).val : ℕ) : ZMod (L * M))).val / L := by exact_mod_cast h
    rw [clos_tval, clos_tval, Nat.mul_add_div hL, Nat.mul_add_div hL,
      Nat.div_eq_of_lt (Nat.mod_lt _ hL), Nat.div_eq_of_lt (Nat.mod_lt _ hL)] at h'
    exact sub_left_injective (ZMod.val_injective M (by simpa using h'))
  r_mid D x h := by
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hm := Nat.mod_lt x.val hL
    have e : (D - (D - 1)).val = 1 := by
      rw [show D - (D - 1) = ((1 : ℕ) : ZMod M) by push_cast; ring]
      exact ZMod.val_natCast_of_lt (by omega)
    have := clos_tval L M (D - 1) x
    rw [h, e] at this
    omega
  r_exit D x y hx hy h := by
    have : NeZero (L * M) := ⟨mul_ne_zero (NeZero.ne L) (NeZero.ne M)⟩
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have h1 := (clos_tr_iff L M hM D x).1 hx
    have h2 := mt (clos_tr_iff L M hM D y).2 hy
    rcases h with rfl | rfl | rfl
    · exact absurd hx hy
    · rw [add_sub_right_comm] at h1 ⊢
      have := clos_val_succ (L * M) (y - ((L * (D - 1).val : ℕ) : ZMod (L * M)))
      omega
    · rw [add_sub_right_comm] at h2
      have := clos_val_succ (L * M) (x - ((L * (D - 1).val : ℕ) : ZMod (L * M)))
      omega
  near_u x y h := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h with rfl | rfl | rfl
    · right; left; rfl
    · rcases clos_near_u L M y with h | h
      · right; left; exact h.symm
      · left; rw [h]; ring
    · rcases clos_near_u L M x with h | h
      · right; left; exact h
      · right; right; exact h

/-- **Lemma 1 (a)** on the torus. -/
theorem clos_torus1a (hM : 4 ≤ M) (hL : 16 ≤ L) (X : Finset (Fin 4 → ZMod (L * M)))
    (hX : Small (clos_torus (L * M)) X) : (clos_tcl L M X).card ≤ 16 :=
  (clos_lineT L M hM).clos_a X hL hX

/-- **Lemma 1 (b)** on the torus. -/
theorem clos_torus1b (hM : 4 ≤ M) (hL : 81 ≤ L) (X : Finset (Fin 4 → ZMod (L * M)))
    (hX : Conn (clos_torus (L * M)) X) (h16 : 16 < X.card) :
    (1 + 1 / 625 : ℝ) * ((clos_tcl L M X).card : ℝ) ≤ X.card :=
  (clos_lineT L M hM).clos_b_real X hL hX h16

/-- **Lemma 1 (c)** on the torus. -/
theorem clos_torus1c (hM : 4 ≤ M) (hL : 81 ≤ L) (X : Finset (Fin 4 → ZMod (L * M)))
    (hX : Conn (clos_torus (L * M)) X) :
    (1 + 1 / 625 : ℝ) * (((clos_tcl L M X).card - 16 : ℕ) : ℝ) ≤ ((X.card - 16 : ℕ) : ℝ) :=
  (clos_lineT L M hM).clos_c X hL hX

/-- The closure of a connected polymer of the torus is connected. -/
theorem clos_torus_conn (hM : 4 ≤ M) (X : Finset (Fin 4 → ZMod (L * M)))
    (hX : Conn (clos_torus (L * M)) X) : Conn (clos_torus M) (clos_tcl L M X) := by
  refine (clos_lineT L M hM).clos_cl_conn X (clos_torus M) (fun D E h hne => ⟨hne, fun i => ?_⟩) hX
  have h := Fintype.mem_piFinset.1 h i
  change E i ∈ ({D i - 1, D i, D i + 1} : Finset (ZMod M)) at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h
  · right; left; rw [h]; ring
  · left; exact h.symm
  · right; right; exact h

end

end Rg
