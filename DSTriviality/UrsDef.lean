module

public import DSTriviality.UrsTwo
public import DSTriviality.WalkPerturb
public import DSTriviality.RegionGks

/-!
# The equation for the mean in a signed source

Two models: couplings `J` with two-point function `G₀`, and `J + diag d`, `d ≥ 0`, with `G`.  Let `M` be the mean of the second model in a real source `h` of any sign, `|h| ≤ y`.
`defect`: `|G₀ (h + d M) - M| ≤ (64 P³ + 36 P Y) G₀ λ`, if `G y ≤ P`, `G₀ d G ≤ Y`, `G λ ≤ B` and `64 B P² ≤ 1`.
The proof compares both sides as functions of the masses; it uses no random walks in a source.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

namespace DSTriviality.Urs

open Src (lin)
open PhiFour

variable {V : Type} [Fintype V] [DecidableEq V] {lam b : V → ℝ} {J K : Matrix V V ℝ}

section
variable (hl : ∀ i, 0 < lam i) (hK : EntryNonneg K) (sK : K.IsSymm)
include hl hK sK

/-- No zero and a bound for the mean, for every source below `w`, if `G w ≤ A`. -/
lemma pos_all {w : V → ℝ} {A B : ℝ} (A0 : 0 < A) (B0 : 0 ≤ B) (hA : ∀ x, ∑ z, PhiFour.S2 lam b K x z * w z ≤ A) (hB : ∀ x, ∑ z, PhiFour.S2 lam b K x z * lam z ≤ B) (hs : 16 * B * A ^ 2 ≤ 1)
    {y : V → ℝ} (y0 : ∀ x, 0 ≤ y x) (yw : ∀ x, y x ≤ w x) : Pos (avg lam b K) y ∧ ∀ x, mt lam b K y x ≤ 2 * A := by
  have hA' : ∀ x, ∑ z, PhiFour.S2 lam b K x z * y z ≤ A * (fun _ => 1 : V → ℝ) x := fun x => by
    simp only [mul_one]
    exact (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (yw z) (S2_nonneg hl hK x z)).trans (hA x)
  have hB' : ∀ x, ∑ z, PhiFour.S2 lam b K x z * (lam z * (fun _ => 1 : V → ℝ) z ^ 3) ≤ B * (fun _ => 1 : V → ℝ) x := fun x => by simpa using hB x
  have hs' : 16 * B * A ^ 2 * (1 : ℝ) ^ 2 ≤ 1 := by simpa using hs
  have z := fun (r : ℝ) r0 r1 => zero_free hl hK sK (u := fun _ => 1) (fun _ => one_pos) y0 A0 B0 one_pos hA' hB' hs' (θ := r) r0 r1
  refine ⟨by simpa using pos_iff hl y (θ := 1) z zero_le_one, fun x => ?_⟩
  have := mt_small hl hK sK (u := fun _ => 1) (fun _ => one_pos) y0 A0 B0 one_pos hA' hB' hs' zero_le_one le_rfl z x
  simpa using this

/-- The derivative of the mean in a signed source in the mass at another site. -/
lemma Mh_dz {y h : V → ℝ} (P : Pos (avg lam b K) y) (yp : ∀ x, 0 < y x) (hh : ∀ x, |h x| ≤ y x) (x z : V) :
    ∃ d, HasDerivAt (fun s : ℝ => Mh lam (shb lam b (s • Pi.single x 1)) K h z) d 0 ∧ |d| ≤ 2 * lam x * mt lam b K y x * Sy lam b K y x z := by
  have y0 := fun x => (yp x).le
  have z0 : shb lam b ((0 : ℝ) • Pi.single x 1) = b := by ext i; simp [shb]
  obtain ⟨d, hd, d1⟩ := mt_dz hl hK sK y0 P yp x z
  have D := (wI_d (K := K) hl b x ((Tame.coord z).mul (tame_ex h))).div (wI_d (K := K) hl b x (tame_ex h)) (by rw [z0]; exact (exp_p hl b h).ne')
  refine ⟨_, D, le_trans ?_ d1⟩
  set e := (-(lam x * wI lam b K fun φ => φ x ^ 2 * (φ z * Real.exp (lin h φ))) * wI lam (shb lam b ((0 : ℝ) • Pi.single x 1)) K (fun φ => Real.exp (lin h φ)) -
    wI lam (shb lam b ((0 : ℝ) • Pi.single x 1)) K (fun φ => φ z * Real.exp (lin h φ)) * -(lam x * wI lam b K fun φ => φ x ^ 2 * Real.exp (lin h φ))) / wI lam (shb lam b ((0 : ℝ) • Pi.single x 1)) K (fun φ => Real.exp (lin h φ)) ^ 2 with he
  have D' : HasDerivAt (fun s : ℝ => Mh lam (shb lam b (s • Pi.single x 1)) K h z) e 0 := D
  have key : ∀ s : ℝ, 0 ≤ s → |Mh lam b K h z - Mh lam (shb lam b (s • Pi.single x 1)) K h z| ≤ mt lam b K y z - mt lam (shb lam b (s • Pi.single x 1)) K y z := fun s hs => by
    have := (cmp_t hl hK sK y0 (t := s • Pi.single x 1) (smul_nonneg hs (Pi.single_nonneg.2 zero_le_one)) hh P).diff (Pi.single z 1) (sng hl hK sK y0 z)
    simp only [lin_one, rat hl] at this
    exact this
  have a1 := nonneg_der (((hasDerivAt_const (0 : ℝ) (mt lam b K y z)).sub hd).sub ((hasDerivAt_const (0 : ℝ) (Mh lam b K h z)).sub D')) (by simp only [Pi.sub_apply, Pi.add_apply]; rw [z0]; ring) fun s hs => by
    have := (abs_le.1 (key s hs)).2; simp only [Pi.sub_apply]; linarith
  have a2 := nonneg_der (((hasDerivAt_const (0 : ℝ) (mt lam b K y z)).sub hd).add ((hasDerivAt_const (0 : ℝ) (Mh lam b K h z)).sub D')) (by simp only [Pi.sub_apply, Pi.add_apply]; rw [z0]; ring) fun s hs => by
    have := (abs_le.1 (key s hs)).1; simp only [Pi.sub_apply, Pi.add_apply]; linarith
  rw [abs_le]; constructor <;> linarith
end

variable (hl : ∀ i, 0 < lam i) (hJ : EntryNonneg J) (sJ : J.IsSymm) {d : V → ℝ} (d0 : ∀ x, 0 ≤ d x) {y h : V → ℝ} (yp : ∀ x, 0 < y x) (hh : ∀ x, |h x| ≤ y x)
  {P Y B : ℝ} (P0 : 0 < P) (Y0 : 0 < Y) (B0 : 0 ≤ B)
  (hP : ∀ x, ∑ z, PhiFour.S2 lam b (J + Matrix.diagonal d) x z * y z ≤ P)
  (hY : ∀ x w, ∑ z, PhiFour.S2 lam b J x z * (d z * PhiFour.S2 lam b (J + Matrix.diagonal d) z w) ≤ Y)
  (hB : ∀ x, ∑ z, PhiFour.S2 lam b (J + Matrix.diagonal d) x z * lam z ≤ B) (hs : 64 * B * P ^ 2 ≤ 1)

omit [Fintype V] in
lemma dia_n (d0 : ∀ x, 0 ≤ d x) (x z : V) : 0 ≤ (Matrix.diagonal d : Matrix V V ℝ) x z := by rw [Matrix.diagonal_apply]; split_ifs <;> [exact d0 x; exact le_rfl]
omit [Fintype V] in
lemma dia_nn (hJ : EntryNonneg J) (d0 : ∀ x, 0 ≤ d x) : EntryNonneg (J + Matrix.diagonal d) := fun x z => add_nonneg (hJ x z) (dia_n d0 x z)
omit [Fintype V] in
lemma dia_sy (sJ : J.IsSymm) : (J + Matrix.diagonal d).IsSymm := sJ.add (Matrix.isSymm_diagonal d)

include hl hJ sJ d0 yp hh P0 Y0 B0 hP hY hB hs

/-- What holds at every value of the masses. -/
lemma def_loc {t : V → ℝ} (ht : 0 ≤ t) : Pos (avg lam (shb lam b t) (J + Matrix.diagonal d)) y ∧ (∀ x, mt lam (shb lam b t) (J + Matrix.diagonal d) y x ≤ 4 * P) ∧
    (∀ x, ∑ z, PhiFour.S2 lam (shb lam b t) J x z * (d z * Sy lam (shb lam b t) (J + Matrix.diagonal d) y x z) ≤ 4 * Y) ∧
    ∀ x, 0 ≤ PhiFour.S2 lam (shb lam b t) (J + Matrix.diagonal d) x x - PhiFour.S2 lam (shb lam b t) J x x ∧ PhiFour.S2 lam (shb lam b t) (J + Matrix.diagonal d) x x - PhiFour.S2 lam (shb lam b t) J x x ≤ Y := by
  have hK := dia_nn hJ d0
  have sK := dia_sy (d := d) sJ
  have y0 := fun x => (yp x).le
  set K := J + Matrix.diagonal d with hKd
  set b' := shb lam b t with hb'
  have G1 : ∀ x z, PhiFour.S2 lam b' K x z ≤ PhiFour.S2 lam b K x z := S2_shb_le hl hK sK b ht
  have G2 : ∀ x z, PhiFour.S2 lam b' J x z ≤ PhiFour.S2 lam b J x z := S2_shb_le hl hJ sJ b ht
  have n1 : ∀ x z, 0 ≤ PhiFour.S2 lam b' K x z := S2_nonneg hl hK
  have n2 : ∀ x z, 0 ≤ PhiFour.S2 lam b' J x z := S2_nonneg hl hJ
  have hB' : ∀ x, ∑ z, PhiFour.S2 lam b' K x z * lam z ≤ B := fun x => (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (G1 x z) (hl z).le).trans (hB x)
  have hP' : ∀ x, ∑ z, PhiFour.S2 lam b' K x z * y z ≤ P := fun x => (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (G1 x z) (y0 z)).trans (hP x)
  have hY' : ∀ x w, ∑ z, PhiFour.S2 lam b' J x z * (d z * PhiFour.S2 lam b' K z w) ≤ Y := fun x w =>
    (sum_le_sum fun z _ => mul_le_mul (G2 x z) (mul_le_mul_of_nonneg_left (G1 z w) (d0 z)) (mul_nonneg (d0 z) (n1 z w)) ((n2 x z).trans (G2 x z))).trans (hY x w)
  have A := fun (x : V) {y' : V → ℝ} => pos_all (b := b') (y := y') hl hK sK (w := y + (P / Y) • fun z => PhiFour.S2 lam b' J x z * d z) (A := 2 * P) (by positivity) B0 (fun w => by
    have e : ∑ z, PhiFour.S2 lam b' K w z * (y + (P / Y) • fun z => PhiFour.S2 lam b' J x z * d z) z = ∑ z, PhiFour.S2 lam b' K w z * y z + P / Y * ∑ z, PhiFour.S2 lam b' J x z * (d z * PhiFour.S2 lam b' K z w) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [S2_symm (x := z) (y := w)]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (hY' x w) (div_pos P0 Y0).le
    rw [div_mul_cancel₀ _ Y0.ne'] at this
    linarith [hP' w]) hB' (by linarith)
  have k0 : ∀ x z, 0 ≤ (fun z => PhiFour.S2 lam b' J x z * d z) z := fun x z => mul_nonneg (n2 x z) (d0 z)
  have r0 := (div_pos P0 Y0).le
  have PP : ∀ x : V, Pos (avg lam b' K) y ∧ ∀ x, mt lam b' K y x ≤ 2 * (2 * P) := fun x => A x y0 fun z => le_add_of_nonneg_right (mul_nonneg r0 (k0 x z))
  refine ⟨?_, fun x => by linarith [(PP x).2 x], fun x => ?_, fun x => ⟨sub_nonneg.2 (gks_mono hl hJ (fun x z => le_add_of_nonneg_right (dia_n d0 x z)) ((PhiFour.Pos.coord x).mul (.coord x)) ((Tame.coord x).mul (.coord x))), ?_⟩⟩
  · by_cases ne : Nonempty V
    · exact (PP ne.some).1
    · intro r _ _
      have : IsEmpty V := not_nonempty_iff.1 ne
      have e : (fun φ : V → ℝ => Real.cos (r * lin y φ)) = fun _ => 1 := funext fun φ => by simp [Src.lin]
      rw [e, avg_eq, div_self (wI_one_pos hl _ _).ne']; exact one_pos
  · have q : ∀ z, 0 ≤ ((P / Y) • fun z => PhiFour.S2 lam b' J x z * d z) z := fun z => mul_nonneg r0 (k0 x z)
    have s := sy_le (b := b') hl hK sK y0 q (fun s s0 s1 => (A x (fun z => add_nonneg (y0 z) (mul_nonneg s0 (q z))) fun z => add_le_add le_rfl (mul_le_of_le_one_left (q z) s1)).1) x
    have m := (A x (y' := y + (P / Y) • fun z => PhiFour.S2 lam b' J x z * d z) (fun z => add_nonneg (y0 z) (q z)) fun z => le_rfl).2 x
    have m0 := mt_nonneg hl hK sK y0 (PP x).1 x
    have e : ∑ z, Sy lam b' K y x z * ((P / Y) • fun z => PhiFour.S2 lam b' J x z * d z) z = P / Y * ∑ z, PhiFour.S2 lam b' J x z * (d z * Sy lam b' K y x z) := by
      rw [mul_sum]; exact sum_congr rfl fun z _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e] at s
    have h1 : P / Y * ∑ z, PhiFour.S2 lam b' J x z * (d z * Sy lam b' K y x z) ≤ P / Y * (4 * Y) := by
      have : P / Y * (4 * Y) = 4 * P := by field_simp
      rw [this]; linarith
    exact le_of_mul_le_mul_left h1 (div_pos P0 Y0)
  · have w := walk_SL hl hJ sJ (v := Matrix.diagonal d) (fun x z => dia_n d0 x z) (Matrix.isSymm_diagonal d) b' x x
    have e : ∑ z, ∑ z', PhiFour.S2 lam b' J x z * Matrix.diagonal d z z' * PhiFour.S2 lam b' K z' x = ∑ z, PhiFour.S2 lam b' J x z * (d z * PhiFour.S2 lam b' K z x) :=
      sum_congr rfl fun z _ => by rw [sum_eq_single z (fun z' _ hz => by rw [Matrix.diagonal_apply_ne' _ hz]; ring) (by simp), Matrix.diagonal_apply_eq]; ring
    rw [← hKd, e] at w
    linarith [hY' x x]

/-- **The equation for the mean.** -/
theorem defect (x : V) : |∑ z, PhiFour.S2 lam b J x z * (h z + d z * Mh lam b (J + Matrix.diagonal d) h z) - Mh lam b (J + Matrix.diagonal d) h x| ≤ (64 * P ^ 3 + 36 * P * Y) * ∑ z, PhiFour.S2 lam b J x z * lam z := by
  have hK := dia_nn hJ d0
  have sK := dia_sy (d := d) sJ
  have y0 := fun x => (yp x).le
  have L := fun {t : V → ℝ} (ht : 0 ≤ t) => def_loc (b := b) hl hJ sJ d0 yp hh P0 Y0 B0 hP hY hB hs ht
  set K := J + Matrix.diagonal d with hKd
  have z : shb lam b 0 = b := by ext i; simp [shb]
  set q := 64 * P ^ 3 + 36 * P * Y with hq
  set M := fun t : V → ℝ => Mh lam (shb lam b t) K h with hM
  have Mb : ∀ t, 0 ≤ t → ∀ x, |M t x| ≤ 4 * P := fun t ht x => (Mh_le hl hK sK y0 hh (L ht).1 x).trans ((L ht).2.1 x)
  set N := fun (t : V → ℝ) x => ∑ z, PhiFour.S2 lam (shb lam b t) J x z * (h z + d z * M t z) with hN
  -- the derivative of the defect
  have dD : ∀ t, 0 ≤ t → ∀ x, ∃ e, HasDerivAt (fun s : ℝ => N (t + s • Pi.single x 1) x - M (t + s • Pi.single x 1) x) e 0 ∧
      |e - ((shb lam b t x + lam x * Tq lam (shb lam b t) J (fun _ => 1) x) * (N t x - M t x) - ∑ w, J x w * (N t w - M t w))| ≤ lam x * q := fun t ht x => by
    obtain ⟨PP, m4, s4, g4⟩ := L ht
    choose D hD bD using fun z => Mh_dz hl hK sK PP yp hh x z
    have dG : ∀ z, HasDerivAt (fun s : ℝ => PhiFour.S2 lam (shb lam (shb lam b t) (s • Pi.single x 1)) J x z)
        ((shb lam b t x + lam x * Tq lam (shb lam b t) J (fun _ => 1) x) * PhiFour.S2 lam (shb lam b t) J x z - (Pi.single z 1 : V → ℝ) x - ∑ w, J x w * PhiFour.S2 lam (shb lam b t) J w z) 0 := fun z => by
      have := G_d (K := J) hl sJ (shb lam b t) (Pi.single z 1) x
      simpa [Pi.single_apply] using this
    have z0 : shb lam (shb lam b t) ((0 : ℝ) • Pi.single x 1) = shb lam b t := by ext i; simp [shb]
    have dN := HasDerivAt.fun_sum (u := univ) fun z (_ : z ∈ univ) => (dG z).mul (((hD z).const_mul (d z)).const_add (h z))
    have dM := Mh_d (K := K) hl sK (shb lam b t) h x
    refine ⟨_, (dN.sub dM).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp only [hN, hM, shb_add]; rfl), ?_⟩
    simp only [z0]
    set β := shb lam b t x + lam x * Tq lam (shb lam b t) J (fun _ => 1) x with hβ
    set G := PhiFour.S2 lam (shb lam b t) J with hG
    have e1 : ∑ z, ((β * G x z - (Pi.single z 1 : V → ℝ) x - ∑ w, J x w * G w z) * (h z + d z * Mh lam (shb lam b t) K h z) + G x z * (d z * D z))
        = β * N t x - (h x + d x * M t x) - ∑ w, J x w * N t w + ∑ z, G x z * (d z * D z) := by
      rw [sum_add_distrib]; congr 1
      simp only [sub_mul, sum_sub_distrib]
      congr 1
      · congr 1
        · simp only [hN, mul_sum]; exact sum_congr rfl fun _ _ => by ring
        · simp [Pi.single_apply, hM]
      · simp only [hN, mul_sum, sum_mul]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have e2 : ∑ z, K x z * Mh lam (shb lam b t) K h z = ∑ z, J x z * M t z + d x * M t x := by
      simp only [hKd, Matrix.add_apply, add_mul, sum_add_distrib]
      congr 1
      rw [sum_eq_single x (fun z' _ hz => by rw [Matrix.diagonal_apply_ne' _ hz]; ring) (by simp), Matrix.diagonal_apply_eq]
    rw [e1, e2]
    have e3 : ∑ w, J x w * (N t w - M t w) = ∑ w, J x w * N t w - ∑ w, J x w * M t w := by rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [e3]
    set Th := Tq lam (shb lam b t) K (fun φ => Real.exp (lin h φ)) x with hTh
    set T1 := Tq lam (shb lam b t) K (fun _ => 1) x with hT1
    set T0 := Tq lam (shb lam b t) J (fun _ => 1) x with hT0
    have r1 : |Th - T1| ≤ (4 * P) ^ 2 := ((T_near hl hK sK y0 hh PP x).trans (var_le hl hK sK y0 PP x)).trans (pow_le_pow_left₀ (mt_nonneg hl hK sK y0 PP x) (m4 x) 2)
    have r2 : 0 ≤ T1 - T0 ∧ T1 - T0 ≤ Y := by
      have e : ∀ K : Matrix V V ℝ, Tq lam (shb lam b t) K (fun _ => 1) x = PhiFour.S2 lam (shb lam b t) K x x := fun K => by unfold Tq PhiFour.S2; rw [avg_eq]; simp only [sq, mul_one]
      rw [hT1, hT0, e, e]; exact g4 x
    have r3 : |Th - T0| ≤ (4 * P) ^ 2 + Y := by have := abs_le.1 r1; rw [abs_le]; constructor <;> linarith [r2.1, r2.2]
    have r4 : |∑ z, G x z * (d z * D z)| ≤ 2 * lam x * (4 * P) * (4 * Y) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ z ∈ univ, |G x z * (d z * D z)| ≤ 2 * lam x * (4 * P) * (G x z * (d z * Sy lam (shb lam b t) K y x z)) := fun z _ => by
        rw [abs_mul, abs_mul, abs_of_nonneg (S2_nonneg hl hJ x z), abs_of_nonneg (d0 z)]
        have h1 : |D z| ≤ 2 * lam x * (4 * P) * Sy lam (shb lam b t) K y x z := (bD z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (m4 x) (mul_nonneg two_pos.le (hl x).le)) (sy_nn hl hK sK y0 PP x z))
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (d0 z)) (S2_nonneg (b := shb lam b t) hl hJ x z)
        linarith
      refine (sum_le_sum this).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (s4 x) (by have := hl x; positivity)
    have r5 : |lam x * ((Th - T0) * M t x)| ≤ lam x * (((4 * P) ^ 2 + Y) * (4 * P)) := by
      rw [abs_mul, abs_mul, abs_of_pos (hl x)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul r3 (Mb t ht x) (abs_nonneg _) (by positivity)) (hl x).le
    have e4 : β * N t x - (h x + d x * M t x) - ∑ w, J x w * N t w + ∑ z, G x z * (d z * D z) - ((shb lam b t x + lam x * Th) * Mh lam (shb lam b t) K h x - h x - (∑ z, J x z * M t z + d x * M t x))
        - (β * (N t x - M t x) - (∑ w, J x w * N t w - ∑ w, J x w * M t w)) = ∑ z, G x z * (d z * D z) - lam x * ((Th - T0) * M t x) := by simp only [hβ, hM]; ring
    rw [e4]
    refine (abs_sub _ _).trans ((add_le_add r4 r5).trans (le_of_eq ?_))
    rw [hq]; ring
  have bN : ∀ t, 0 ≤ t → ∀ x, |N t x - M t x| ≤ ∑ x, ∑ z, PhiFour.S2 lam b J x z * |y z + d z * (4 * P)| + 4 * P := fun t ht x => by
    refine (abs_sub _ _).trans (add_le_add ?_ (Mb t ht x))
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => ?_).trans (single_le_sum (f := fun x => ∑ z, PhiFour.S2 lam b J x z * |y z + d z * (4 * P)|) (fun x _ => sum_nonneg fun z _ => mul_nonneg (S2_nonneg hl hJ x z) (abs_nonneg _)) (mem_univ x)))
    rw [abs_mul, abs_of_nonneg (S2_nonneg hl hJ x z)]
    refine mul_le_mul (S2_shb_le hl hJ sJ b ht x z) ((abs_add_le _ _).trans ((add_le_add (hh z) ?_).trans (le_abs_self _))) (abs_nonneg _) (S2_nonneg hl hJ x z)
    rw [abs_mul, abs_of_nonneg (d0 z)]; exact mul_le_mul_of_nonneg_left (Mb t ht z) (d0 z)
  have q0 : 0 < q := by positivity
  have key : ∀ e : ℝ, |e| = 1 → 0 ≤ ∑ z, PhiFour.S2 lam b J x z * (lam z * q) - e * (N 0 x - M 0 x) := fun e he => by
    have := cmpr (K := J) hl hJ b (D := fun t x => ∑ z, PhiFour.S2 lam (shb lam b t) J x z * (lam z * q) - e * (N t x - M t x))
      (C := ∑ x, ∑ z, PhiFour.S2 lam b J x z * |lam z * q| + (∑ x, ∑ z, PhiFour.S2 lam b J x z * |y z + d z * (4 * P)| + 4 * P)) (fun t ht x => by
        refine (abs_sub _ _).trans (add_le_add (G_bd hl hJ sJ y0 ht _ x) ?_)
        rw [abs_mul, he, one_mul]; exact bN t ht x) (fun t ht x => by
        obtain ⟨e', h1, h2⟩ := dD t ht x
        have dg := (G_d (K := J) hl sJ (shb lam b t) (fun z => lam z * q) x).congr_of_eventuallyEq (f₁ := fun s : ℝ => ∑ z, PhiFour.S2 lam (shb lam b (t + s • Pi.single x 1)) J x z * (lam z * q)) (Eventually.of_forall fun s => by simp only [shb_add])
        refine ⟨_, dg.sub (h1.const_mul e), ?_⟩
        change _ ≤ (shb lam b t x + lam x * Tq lam (shb lam b t) J (fun _ => 1) x) * _ - _
        have s : ∑ w, J x w * (∑ z, PhiFour.S2 lam (shb lam b t) J w z * (lam z * q) - e * (N t w - M t w)) = ∑ w, J x w * ∑ z, PhiFour.S2 lam (shb lam b t) J w z * (lam z * q) - e * ∑ w, J x w * (N t w - M t w) := by
          rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
        rw [s]
        set r := (shb lam b t x + lam x * Tq lam (shb lam b t) J (fun _ => 1) x) * (N t x - M t x) - ∑ w, J x w * (N t w - M t w) with hr
        have k : -(e * (e' - r)) ≤ lam x * q := by
          refine (neg_le_abs _).trans ?_
          rw [abs_mul, he, one_mul]; exact h2
        have : e * (e' - r) = e * e' - e * ((shb lam b t x + lam x * Tq lam (shb lam b t) J (fun _ => 1) x) * (N t x - M t x)) + e * ∑ w, J x w * (N t w - M t w) := by rw [hr]; ring
        linarith) x
    rwa [z] at this
  have a := key 1 (by simp)
  have c := key (-1) (by simp)
  have e1 : ∑ z, PhiFour.S2 lam b J x z * (lam z * q) = q * ∑ z, PhiFour.S2 lam b J x z * lam z := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [e1] at a c
  simp only [hN, hM, z] at a c
  rw [abs_le]; constructor <;> linarith

end DSTriviality.Urs
