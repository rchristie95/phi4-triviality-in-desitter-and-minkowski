import FixedCoupling.RgBxS6
/-!
# Package B-b, part 8: `bxS_Err` from explicit numbers

`ρ` : the added mass vanishes for `|x| ≤ ρ/2`.  `a² E` : an upper bound of it.  `s` : a lower bound of the mass at the levels `≥ n/32`.  `m` : the number of steps.
-/
open MeasureTheory Finset FlatTriviality
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat DSTriviality.GS
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)

/-- The geometry in numbers. -/
structure bxS_Dat (l b a t : ℝ) (n : ℕ) (β : Z4 → ℝ) (ρ E s : ℝ) (m r : ℕ) (S W : Finset Z4) : Prop where
  n64 : 64 ≤ n
  ρ0 : 0 < ρ
  E0 : 0 ≤ E
  up : ∀ x, β x ≤ a ^ 2 * E
  sup : ∀ x, β x ≠ 0 → ρ ≤ 2 * (a * nrm x) ∧ nrm x ≤ 2 * n
  low : ∀ x, n / 32 + 1 ≤ nrm x → nrm x ≤ 2 * n → 2 * b + s ≤ bxS_bM b a t β x
  all : 4 * (t * a ^ 2) ≤ 1
  S0 : (0 : Z4) ∈ S
  Sr : S ⊆ zb r
  SW : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W
  su : ∑' x, SS (nphi (l / 4) (2 * b + s)) 1 x ≠ ∞
  fx : Ys (nphi (l / 4) (2 * b + s)) 1 S W ≤ 1 / 2
  mr : m * (r + 1) ≤ n / 32

section
variable {l b a t : ℝ} {n : ℕ} [NeZero n] {V : Finset Z4} {bT : Tor n → ℝ} {β : Z4 → ℝ} {ρ E s : ℝ} {m r : ℕ} {S W : Finset Z4}

/-- A bound of all sites. -/
noncomputable def bxS_B (l b : ℝ) : ℝ := bxS_M (l / 4) (2 * b - 1) 8

lemma bxS_bM_ge (H : bxS_Set l b a t n V bT β) (D : bxS_Dat l b a t n β ρ E s m r S W) (x : Z4) : 2 * b - 1 ≤ bxS_bM b a t β x := by
  unfold bxS_bM
  have h1 := H.β0 x
  have h2 : cf a x ^ 2 ≤ 4 := by have := bxS_cf_two a x; have := bx_cf_pos a x; nlinarith
  have h3 : 0 ≤ t * a ^ 2 := mul_nonneg H.t0 (sq_nonneg _)
  have := D.all
  nlinarith

lemma bxS_crude {ι : Type} [Fintype ι] [DecidableEq ι] (hl : 0 < l) {b' : ι → ℝ} (hb : ∀ x, 2 * b - 1 ≤ b' x) {K : Matrix ι ι ℝ} (K0 : EntryNonneg K) (sK : K.IsSymm) (hK : ∀ x, ∑ y, K x y ≤ 8)
    {h : ι → ℝ} (h0 : ∀ x, 0 ≤ h x) {W : ℝ} (hW : ∑ x, h x ≤ W) (z : ι) : mf (fun _ => l) b' K h z ≤ bxS_B l b * W := by
  have s2 := fun y => bxS_S2_le hl hb K0 sK (by norm_num) hK z y
  have B0 : 0 ≤ bxS_B l b := (S2_nonneg (fun _ => hl) K0 z z).trans (s2 z)
  unfold mf
  calc _ ≤ ∑ x, bxS_B l b * h x := sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (s2 x) (h0 x)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hW B0

lemma bxS_w_tor (a0 : 0 < a) (a1 : a ≤ 1) : ∑ x : Tor n, bxS_w a (bxS_c x) ≤ 40000 / a := by
  classical
  rw [← sum_image (s := univ) (g := bxS_c) (f := fun x => bxS_w a x) fun x _ y _ h => bxS_c_inj h]
  exact bxS_w_sum a0 a1 _

/-- The error at the faces of the cube. -/
noncomputable def bxS_ε (l b a : ℝ) (m : ℕ) : ℝ := bxS_B l b * (40000 / a) / 2 ^ m

lemma bxS_B_nn (hl : 0 < l) : 0 ≤ bxS_B l b := by unfold bxS_B bxS_M; positivity

/-- Decay in `V`. -/
lemma bxS_face (H : bxS_Set l b a t n V bT β) (D : bxS_Dat l b a t n β ρ E s m r S W) (x : V) (h1 : n ≤ 2 * nrm x.1 + 2) (h2 : 2 * nrm x.1 ≤ n + 2) :
    mf (fun _ => l) (fun x : V => bxS_bM b a t β x) (bxS_nK V) (fun x : V => bxS_wn a (n / 8) x) x ≤ bxS_ε l b a m := by
  have hl := H.l0
  have := D.n64; have mr := D.mr
  have M0 : 0 ≤ bxS_B l b * (40000 / a) := mul_nonneg (bxS_B_nn hl) (by have := H.a0; positivity)
  have key := bxS_iter (ι := V) (R := n / 8 + 1) (d := r + 1) (lev := fun x : V => bxS_lev (2 * n) x) (b := fun x : V => bxS_bM b a t β x) (K := bxS_nK V) (mu := 2 * b + s) (S := S) (W := W)
    (h := fun x : V => bxS_wn a (n / 8) x) (H := 0) hl bxS_nK_nn bxS_nK_symm D.su D.fx
    (fun x hx => bxS_ch_box D.S0 D.Sr D.SW (fun z hz => D.low z (by unfold bxS_lev at hz; omega) (by unfold bxS_lev at hz; omega)) x hx)
    (fun z => bxS_wn_nn H.a0 _ z) le_rfl M0 (fun z hz => by unfold bxS_wn; rw [ite_eq_left (by unfold bxS_lev at hz; omega)])
    (fun z => bxS_crude (ι := V) (b' := fun x : V => bxS_bM b a t β x) (h := fun x : V => bxS_wn a (n / 8) x) hl (fun x => bxS_bM_ge H D x) bxS_nK_nn bxS_nK_symm bxS_nK_row (fun z => bxS_wn_nn H.a0 _ z)
      (by rw [sum_coe_sort V fun x => bxS_wn a (n / 8) x]; exact (sum_le_sum fun x _ => bxS_wn_le H.a0 _ x).trans (bxS_w_sum H.a0 H.a1 V)) z)
    m x (by unfold bxS_lev; omega)
  rw [zero_mul, mul_zero, zero_add] at key
  exact key

lemma bxS_bT (H : bxS_Set l b a t n V bT β) (x : Tor n) : bT x = bxS_bM b a t β (bxS_c x) := H.eq x

/-- Decay on the torus. -/
lemma bxS_torD (H : bxS_Set l b a t n V bT β) (D : bxS_Dat l b a t n β ρ E s m r S W) {R : ℕ} (hR : n / 32 + 1 ≤ R) {h : Tor n → ℝ} (h0 : ∀ x, 0 ≤ h x) (hw : ∀ x, h x ≤ bxS_w a (bxS_c x))
    {h1 : ℝ} (h10 : 0 ≤ h1) (hh : ∀ z, R ≤ nrm (bxS_c z) → h z ≤ h1) (x : Tor n) (hx : R + n / 32 ≤ nrm (bxS_c x)) :
    mf (fun _ => l) bT (bx_tK n) h x ≤ 2 * (h1 * Xi (nphi (l / 4) (2 * b + s)) 1) + bxS_ε l b a m := by
  have hl := H.l0
  have := D.n64; have mr := D.mr
  have rn : r ≤ n / 32 ∨ m = 0 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact Or.inr h
    · left; nlinarith
  have M0 : 0 ≤ bxS_B l b * (40000 / a) := mul_nonneg (bxS_B_nn hl) (by have := H.a0; positivity)
  have cr : ∀ z, mf (fun _ => l) bT (bx_tK n) h z ≤ bxS_B l b * (40000 / a) := fun z =>
    bxS_crude hl (fun x => by rw [bxS_bT H]; exact bxS_bM_ge H D _) bx_tK_nn bx_tK_symm (fun x => (bxS_tK_row x).le) h0 ((sum_le_sum fun x _ => hw x).trans (bxS_w_tor H.a0 H.a1)) z
  rcases rn with rn | rfl
  · exact bxS_iter (ι := Tor n) (R := R) (d := r + 1) (lev := fun x => nrm (bxS_c x)) (b := bT) (K := bx_tK n) (mu := 2 * b + s) (S := S) (W := W) hl bx_tK_nn bx_tK_symm D.su D.fx
      (fun x hx => bxS_ch_tor D.S0 D.Sr D.SW (by omega) (fun z hz => by rw [bxS_bT H]; exact D.low _ (by omega) (by have := bxS_c_le z; omega)) x hx)
      h0 h10 M0 hh cr m x (by omega)
  · have X0 : 0 ≤ h1 * Xi (nphi (l / 4) (2 * b + s)) 1 := mul_nonneg h10 ENNReal.toReal_nonneg
    have := cr x
    unfold bxS_ε; rw [pow_zero, div_one]; linarith

/-- The size of the far weights. -/
noncomputable def bxS_H (a : ℝ) (n : ℕ) : ℝ := a ^ 3 * (2048 / (a * n) ^ 2) ^ 3

/-- **The errors.**  `C₁` is the constant of `bxS_dec`. -/
theorem bxS_err {C₁ : ℝ} (C10 : 0 ≤ C₁) (H : bxS_Set l b a t n V bT β) (D : bxS_Dat l b a t n β ρ E s m r S W)
    (dec : ∀ γ : V → ℝ, (∀ x, 0 ≤ γ x) → ∀ x : V, mf (fun _ => l) (fun x => 2 * b + γ x) (bx_KL a t V) (fun x => bxS_w a x) x
      ≤ a * (C₁ * max 1 t ^ 3 * (1 + avg (fun _ => l) (fun x => 2 * b + γ x) (bx_KL a t V) fun φ => lin (fun x : V => bxS_w a x) φ ^ 2) * cf a x))
    {η : ℝ} (η0 : 0 ≤ η) (h1 : 80000 * 256 * (C₁ * max 1 t ^ 3) / (a * n) ^ 2 ≤ η ^ 2)
    (h2 : 40000 * (C₁ * max 1 t ^ 3) ^ 2 * (a * n) ^ 4 * E / ρ ^ 4 ≤ η ^ 2)
    (h3 : 16 * (n : ℝ) ^ 4 * bxS_ε l b a m ^ 2 ≤ η ^ 2)
    (h4 : 40000 / a * (2 * (bxS_H a n * Xi (nphi (l / 4) (2 * b + s)) 1) + bxS_ε l b a m) ≤ η ^ 2) : bxS_Err l b a t n V bT β (n / 8) η := by
  classical
  have hl := H.l0
  have a0 := H.a0
  have n64 := D.n64
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have P0 : 0 < a * n := mul_pos a0 n0
  have ε0 : 0 ≤ bxS_ε l b a m := by unfold bxS_ε; have := bxS_B_nn (b := b) hl; positivity
  have cp := bx_cf_pos a
  have T0 : 0 ≤ C₁ * max 1 t ^ 3 := by have := le_max_left 1 t; positivity
  have R16 : (n : ℝ) ≤ 16 * (n / 8 : ℕ) := by exact_mod_cast (by omega : n ≤ 16 * (n / 8))
  refine ⟨η0, by omega, fun γ γ0 γβ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have d := dec (fun x : V => γ x) fun x => γ0 x
    set F := avg (fun _ => l) (fun x : V => 2 * b + γ x) (bx_KL a t V) fun φ => lin (fun x : V => bxS_w a x) φ ^ 2 with hF
    have F0 : 0 ≤ F := avg_nonneg' (fun _ => hl) _ fun _ => sq_nonneg _
    refine (bxS_far hl a0 H.a1 H.t0 (D := C₁ * max 1 t ^ 3 * (1 + F)) (by positivity) (R := n / 8) (by omega) d).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + F))
    have : (a * n) ^ 2 / 256 ≤ (a * (n / 8 : ℕ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left R16 a0.le
      have := pow_le_pow_left₀ P0.le this 2
      nlinarith
    calc _ ≤ 80000 * (C₁ * max 1 t ^ 3 * (1 + F)) / ((a * n) ^ 2 / 256) := div_le_div_of_nonneg_left (by positivity) (by positivity) this
      _ = _ := by field_simp
  · have d := dec (fun x : V => γ x) fun x => γ0 x
    set F := avg (fun _ => l) (fun x : V => 2 * b + γ x) (bx_KL a t V) fun φ => lin (fun x : V => bxS_w a x) φ ^ 2 with hF
    refine (bxS_BBI hl a0 H.t0 (fun x : V => H.β0 x) (D := C₁ * max 1 t ^ 3 * (1 + F)) d).trans ?_
    have q : ∑ x : V, β x * (a * cf a x) ^ 2 ≤ 40000 * (a * n) ^ 4 * E / ρ ^ 4 := by
      rw [sum_coe_sort V fun x => β x * (a * cf a x) ^ 2]
      have ρ0 := D.ρ0; have E0 := D.E0
      calc _ = ∑ x ∈ V with β x ≠ 0, β x * (a * cf a x) ^ 2 := (sum_filter_of_ne fun x _ h => left_ne_zero_of_mul h).symm
        _ ≤ ∑ x ∈ V with β x ≠ 0, a ^ 2 * E * (a * (8 / ρ ^ 2)) ^ 2 := sum_le_sum fun x hx => by
            obtain ⟨p1, p2⟩ := D.sup x (mem_filter.1 hx).2
            have pos : 0 < nrm x := by
              rcases Nat.eq_zero_or_pos (nrm x) with h | h
              · rw [h, Nat.cast_zero, mul_zero, mul_zero] at p1; linarith
              · exact h
            have c1 := bxS_cf_le a0 pos le_rfl
            have pos' : (0 : ℝ) < nrm x := by exact_mod_cast pos
            have c2 : 2 / (a * (nrm x : ℝ)) ^ 2 ≤ 8 / ρ ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have := pow_le_pow_left₀ ρ0.le p1 2
              nlinarith
            have := cp x
            exact mul_le_mul (D.up x) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (c1.trans c2) a0.le) 2) (by positivity) (by positivity)
        _ ≤ (5 * (n : ℝ)) ^ 4 * (a ^ 2 * E * (a * (8 / ρ ^ 2)) ^ 2) := by
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 : (V.filter fun x => β x ≠ 0) ⊆ zb (2 * n) := fun x hx => mem_zb.2 (D.sup x (mem_filter.1 hx).2).2
            have h2 := card_le_card h1
            rw [Current.zb_card] at h2
            have h3 : (2 * (2 * n) + 1) ^ 4 ≤ (5 * n) ^ 4 := Nat.pow_le_pow_left (by omega) 4
            exact_mod_cast h2.trans h3
        _ = _ := by field_simp; ring
    calc _ ≤ (C₁ * max 1 t ^ 3 * (1 + F)) ^ 2 * (40000 * (a * n) ^ 4 * E / ρ ^ 4) := mul_le_mul_of_nonneg_left q (sq_nonneg _)
      _ = (40000 * (C₁ * max 1 t ^ 3) ^ 2 * (a * n) ^ 4 * E / ρ ^ 4) * (1 + F) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  · exact (bxS_BBM hl (fun x : V => bxS_wn_nn a0 _ x) ε0 fun x h1 h2 => bxS_face H D x h1 h2).trans h3
  · refine (bxS_BBT hl (fun x => bxS_wn_nn a0 _ _) ε0 fun x hx => ?_).trans (le_trans ?_ h3)
    · have := bxS_torD H D (R := n / 8 + 1) (by omega) (h := fun x => bxS_wn a (n / 8) (bxS_c x)) (fun x => bxS_wn_nn a0 _ _) (fun x => bxS_wn_le a0 _ _) (h1 := 0) le_rfl
        (fun z hz => by unfold bxS_wn; rw [ite_eq_left (by omega)]) x (by omega)
      rwa [zero_mul, mul_zero, zero_add] at this
    · have : 0 ≤ (n : ℝ) ^ 4 * bxS_ε l b a m ^ 2 := by positivity
      linarith
  · rw [bxS_sq fun _ => hl]
    have H0 : 0 ≤ bxS_H a n := by unfold bxS_H; positivity
    have X0 : 0 ≤ 2 * (bxS_H a n * Xi (nphi (l / 4) (2 * b + s)) 1) + bxS_ε l b a m := by
      have : 0 ≤ Xi (nphi (l / 4) (2 * b + s)) 1 := ENNReal.toReal_nonneg
      positivity
    have big : ∀ z : Tor n, n / 32 + 1 ≤ nrm (bxS_c z) → bxS_wf a (n / 8) (bxS_c z) ≤ bxS_H a n := fun z hz => by
      refine (bxS_wf_le a0 _ _).trans ?_
      unfold bxS_w bxS_H
      have c1 := bxS_cf_le a0 (Nat.succ_pos _) hz
      have c2 : (n : ℝ) ≤ 32 * (n / 32 + 1 : ℕ) := by exact_mod_cast (by omega : n ≤ 32 * (n / 32 + 1))
      have c3 : 2 / (a * ((n / 32 + 1 : ℕ) : ℝ)) ^ 2 ≤ 2048 / (a * n) ^ 2 := by
        have p := mul_le_mul_of_nonneg_left c2 a0.le
        have p' := pow_le_pow_left₀ P0.le p 2
        have : (0 : ℝ) < ((n / 32 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have := cp (bxS_c z)
      have c4 := c1.trans c3
      gcongr
    have s1 : ∀ x : Tor n, bxS_wf a (n / 8) (bxS_c x) * mf (fun _ => l) bT (bx_tK n) (fun x => bxS_wf a (n / 8) (bxS_c x)) x
        ≤ bxS_w a (bxS_c x) * (2 * (bxS_H a n * Xi (nphi (l / 4) (2 * b + s)) 1) + bxS_ε l b a m) := fun x => by
      by_cases h : n / 8 < nrm (bxS_c x)
      · exact mul_le_mul (bxS_wf_le a0 _ _) (bxS_torD H D (R := n / 32 + 1) le_rfl (fun x => bxS_wf_nn a0 _ _) (fun x => bxS_wf_le a0 _ _) H0 big x (by omega))
          (mf_nn (fun _ => hl) bx_tK_nn (fun x => bxS_wf_nn a0 _ _) x) (bxS_w_nn a0 _)
      · have : bxS_wf a (n / 8) (bxS_c x) = 0 := ite_eq_right h
        rw [this, zero_mul]
        exact mul_nonneg (bxS_w_nn a0 _) X0
    refine (sum_le_sum fun x _ => s1 x).trans ?_
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (bxS_w_tor a0 H.a1) X0).trans h4
end
end Rg
