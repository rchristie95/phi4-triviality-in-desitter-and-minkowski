import RealTime.AdsMVc
/-!
# A bounded potential, a function of the distance from a plane: the equation of motion against a direction
-/
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace RealTime.AdsM.V
open Rg RealTime.Mass
open RealTime.Mass.N (form_le cen_ar cen_ar2 kh kh_sum kh_TT Th_ev)
open MeasureTheory ProbabilityTheory Filter Topology Finset FlatTriviality
open scoped ENNReal NNReal Matrix
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {Pv : Prof} {a t : ℝ} {k k' : ℕ}
open scoped Nat

lemma kh_le (B : sm_Base F) (A : Rg.smb_At F a 0 k) (hr : a * (k * smb_s F a) ≤ 8) (t0 : t ≤ 0) {f : F.Site a → ℝ} {c : ℝ} (c0 : 0 ≤ c) (hf : ∀ y, |f y| ≤ c * F.O3 a y) (z : F.Site a) :
    (GGkV F Pv a t) (smb_dl z) (fun x => a ^ 3 * f x) ≤ c * kh F a k z := by
  have a0 := A.O.a0
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have G0 := Rg.sm_G2_nn B (t := 0) r0
  have kd : ∀ z u, F.kf a (smb_dl z) u = F.kk a z u := fun z u => by unfold sm_Fam.kf smb_dl; simp [Pi.single_apply]
  refine (GGk_le (Pv := Pv) B r0 t0 _ _).trans ?_
  unfold sm_Fam.GGk kh
  rw [mul_add, mul_left_comm c]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
  · rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [kd]
    refine (mul_le_mul_of_nonneg_left (smc_kfc A hr c0 hf v) (mul_nonneg (abs_nonneg _) (G0 u v))).trans (le_of_eq (by ring))
  · have : ∑ x, ∑ y, smb_dl z x * F.DD a x y * (a ^ 3 * f y) = ∑ y, F.DD a z y * (a ^ 3 * f y) := by
      rw [sum_eq_single z (fun x _ hx => by simp [smb_dl, Pi.single_apply, hx]) (by simp)]; simp [smb_dl]
    rw [this, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]
    calc _ ≤ |F.DD a z y| * (a ^ 3 * (c * F.O3 a y)) := by gcongr; exact hf y
      _ = _ := by unfold smb_hX; ring

/-- Four letters, three of them equal. -/
lemma wick4 (B : sm_Base F) (r0 : 0 ≤ F.ra a) (hD : (F.DD a).PosSemidef) (N : smb_New F Pv a t) (y : F.Site a) (h : F.Site a → ℝ) :
    |∫ χ, χ y ^ 3 * (∑ x, h x * χ x) ∂(lawV F Pv a t)| ≤ 3 * (GGkV F Pv a t) (smb_dl y) (smb_dl y) * (GGkV F Pv a t) (smb_dl y) h ∧ |∫ χ, χ y * (∑ x, h x * χ x) ∂(lawV F Pv a t)| ≤ (GGkV F Pv a t) (smb_dl y) h := by
  constructor
  · have n := N 4 ![smb_dl y, smb_dl y, smb_dl y, h]
    have e : ∀ χ : F.Fld a, ∏ i : Fin 4, ∑ x, (![smb_dl y, smb_dl y, smb_dl y, h] : Fin 4 → F.Site a → ℝ) i x * χ x = χ y ^ 3 * (∑ x, h x * χ x) := fun χ => by
      rw [Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smb_dl_ap]; ring
    simp only [e] at n
    refine n.trans (le_of_eq ?_)
    unfold sm_W
    have u : (univ : Finset (Fin 4)) = insert 3 (insert 2 (insert 1 (insert 0 ∅))) := by decide
    have s := smb_GGk_symm (Pv := Pv) (t := t) hD (smb_dl y) h
    rw [u, nw_W_insert _ (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_empty]
    have e0 : (insert 2 (insert 1 (insert 0 ∅)) : Finset (Fin 4)).erase 2 = insert 1 (insert 0 ∅) := by decide
    have e1 : (insert 2 (insert 1 (insert 0 ∅)) : Finset (Fin 4)).erase 1 = insert 2 (insert 0 ∅) := by decide
    have e2 : (insert 2 (insert 1 (insert 0 ∅)) : Finset (Fin 4)).erase 0 = insert 2 (insert 1 ∅) := by decide
    have d0 : (insert 0 ∅ : Finset (Fin 4)).erase 0 = ∅ := by decide
    have d1 : (insert 1 ∅ : Finset (Fin 4)).erase 1 = ∅ := by decide
    rw [e0, e1, e2, nw_W_insert _ (by decide), nw_W_insert _ (by decide), nw_W_insert _ (by decide)]
    simp only [sum_insert (notMem_empty _), sum_empty, d0, d1, nw_W_empty, Sym2.lift_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← s, max_self]
    ring
  · have n := N 2 ![smb_dl y, h]
    have e : ∀ χ : F.Fld a, ∏ i : Fin 2, ∑ x, (![smb_dl y, h] : Fin 2 → F.Site a → ℝ) i x * χ x = χ y * (∑ x, h x * χ x) := fun χ => by
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smb_dl_ap]
    simp only [e] at n
    refine n.trans (le_of_eq ?_)
    unfold sm_W
    have u : (univ : Finset (Fin 2)) = insert 1 (insert 0 ∅) := by decide
    have s := smb_GGk_symm (Pv := Pv) (t := t) hD (smb_dl y) h
    have d0 : (insert 0 ∅ : Finset (Fin 2)).erase 0 = ∅ := by decide
    rw [u, nw_W_insert _ (by decide)]
    simp only [sum_insert (notMem_empty _), sum_empty, d0, nw_W_empty, Sym2.lift_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← s, max_self]
    ring

lemma smc_momV (B : sm_Base F) (A : smb_At F Pv a t k) {β : F.Site a → ℝ} {V : ℝ} (h : (GGkV F Pv a t) β β ≤ V) (p : ℕ) : ∫ χ, (∑ x, β x * χ x) ^ (2 * p) ∂(lawV F Pv a t) ≤ ((2 * p - 1)‼ : ℝ) * V ^ p :=
  (A.nm β p).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (smb_GGk_nn (Pv := Pv) B (by linarith [A.O.r1]) β β) h p) (by positivity))

lemma smc_Pq4 (B : sm_Base F) (A : smb_At F Pv a t k) {V G c1 : ℝ} (hv : ∀ x : F.Site a, (GGkV F Pv a t) (smb_dl x) (smb_dl x) ≤ V) (V0 : 0 ≤ V) (hc : |c1| ≤ V) (U : F.Site a → ℝ) :
    ∫ χ, (G * ∑ y, (χ y ^ 3 - 3 * c1 * χ y) * U y) ^ 4 ∂(lawV F Pv a t) ≤ G ^ 4 * ((∑ y, |U y|) ^ 4 * (85104 * V ^ 6)) := by
  have := A.pr
  have U0 : 0 ≤ ∑ y, |U y| := sum_nonneg fun _ _ => abs_nonneg _
  have pq : ∀ y, smc_Po fun χ : F.Fld a => χ y ^ 3 - 3 * c1 * χ y := fun y => ((smc_Po.coord y).pow 3).sub ((smc_Po.coord y).cmul _)
  have pL : smc_Po fun χ : F.Fld a => (G * ∑ y, (χ y ^ 3 - 3 * c1 * χ y) * U y) ^ 4 := ((smc_Po.sum univ fun y _ => (pq y).mul (smc_Po.const (U y))).cmul G).pow 4
  have pR : smc_Po fun χ : F.Fld a => G ^ 4 * ((∑ y, |U y|) ^ 3 * ∑ y, |U y| * (χ y ^ 3 - 3 * c1 * χ y) ^ 4) := ((smc_Po.sum univ fun y _ => ((pq y).pow 4).cmul (|U y|)).cmul _).cmul _
  have c4 : c1 ^ 4 ≤ V ^ 4 := by
    rw [← Even.pow_abs ⟨2, rfl⟩ c1]; exact pow_le_pow_left₀ (abs_nonneg _) hc 4
  have one : ∀ y : F.Site a, ∫ χ, (χ y ^ 3 - 3 * c1 * χ y) ^ 4 ∂(lawV F Pv a t) ≤ 85104 * V ^ 6 := fun y => by
    have m6 := smc_momV B A (hv y) 6
    have m2 := smc_momV B A (hv y) 2
    simp only [smc_dl_lin] at m6 m2
    norm_num [Nat.doubleFactorial] at m6 m2
    have i12 := ((smc_Po.coord (V := F.Site a) y).pow 12).intW A
    have i4 := ((smc_Po.coord (V := F.Site a) y).pow 4).intW A
    refine (integral_mono (((pq y).pow 4).intW A) ((i12.const_mul 8).add (i4.const_mul (8 * 81 * c1 ^ 4))) fun χ => ?_).trans ?_
    · dsimp only [Pi.add_apply]
      have h : ∀ p q : ℝ, (p - q) ^ 4 ≤ 8 * (p ^ 4 + q ^ 4) := fun p q => by
        have h1 : (p - q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by nlinarith [sq_nonneg (p + q)]
        have h2 : (p - q) ^ 4 ≤ (2 * (p ^ 2 + q ^ 2)) ^ 2 := by
          calc _ = ((p - q) ^ 2) ^ 2 := by ring
            _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h1 2
        nlinarith [sq_nonneg (p ^ 2 - q ^ 2)]
      refine (h _ _).trans (le_of_eq (by ring))
    · rw [integral_add' (i12.const_mul 8) (i4.const_mul _), integral_const_mul, integral_const_mul]
      have j4 : 0 ≤ ∫ χ : F.Fld a, χ y ^ 4 ∂(lawV F Pv a t) := integral_nonneg fun χ => by positivity
      calc _ ≤ 8 * (10395 * V ^ 6) + 8 * 81 * V ^ 4 * (3 * V ^ 2) := by gcongr
        _ = _ := by ring
  refine (integral_mono (pL.intW A) (pR.intW A) fun χ => ?_).trans ?_
  · dsimp only; rw [mul_pow]; exact mul_le_mul_of_nonneg_left (smc_jen univ U _) (by positivity)
  · rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun y _ => (((pq y).pow 4).intW A).const_mul _]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ (∑ y, |U y|) ^ 3 * ∑ y, |U y| * (85104 * V ^ 6) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (one y) (abs_nonneg _)
      _ = _ := by rw [← sum_mul]; ring

lemma smc_pr4 (A : smb_At F Pv a t k) {X Y : F.Fld a → ℝ} (pX : smc_Po X) (pY : smc_Po Y) : ∫ χ, (X χ * Y χ) ^ 2 ∂(lawV F Pv a t) ≤ ∫ χ, X χ ^ 4 ∂(lawV F Pv a t) + ∫ χ, Y χ ^ 4 ∂(lawV F Pv a t) := by
  rw [← integral_add ((pX.pow 4).intW A) ((pY.pow 4).intW A)]
  refine integral_mono (((pX.mul pY).pow 2).intW A) (((pX.pow 4).add (pY.pow 4)).intW A) fun χ => ?_
  dsimp only; nlinarith [sq_nonneg (X χ ^ 2 - Y χ ^ 2), sq_nonneg (X χ ^ 2), sq_nonneg (Y χ ^ 2)]

set_option maxHeartbeats 2000000 in
/-- Crude second moments, `t ≤ 0`. -/
theorem smc_crT (B : sm_Base F) (D : sm_Dict F) (BN : BaseV F Pv) {K : ℝ} (K0 : 0 < K) (HD : Rg.sm_D F K) {C2 Cf Cv : ℝ} (C20 : 0 ≤ C2) (Cf0 : 0 ≤ Cf) (Cv0 : 0 ≤ Cv) (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, PathV F Pv K a t →
    ∀ (f v g : F.Site a → ℝ), (∀ y, |f y| ≤ Cf * F.O3 a y) → (∀ y, |v y| ≤ Cv * bx_LL a ^ 2 * F.O3 a y) → smc_Uq F a (C2 * sm_pl a 1) g →
      √(∫ χ, ((∑ z, a ^ 3 * f z * χ z) ^ n * ∑ z, a ^ 3 * v z * χ z) ^ 2 ∂(lawV F Pv a t)) ≤ c * bx_LL a ^ (2 * n + 14) ∧
      √(∫ χ, (n * (∑ z, a ^ 3 * f z * χ z) ^ (n - 1) * ∑ y, a ^ 3 * f y * smc_U F a g y) ^ 2 ∂(lawV F Pv a t)) ≤ c * bx_LL a ^ (2 * n + 14) ∧
      √(∫ χ, ((∑ z, a ^ 3 * f z * χ z) ^ n * smc_Pq F a g χ) ^ 2 ∂(lawV F Pv a t)) ≤ c * bx_LL a ^ (2 * n + 14) ∧
      √(∫ χ, ((∑ z, a ^ 3 * f z * χ z) ^ n) ^ 2 ∂(lawV F Pv a t)) ≤ c * bx_LL a ^ (2 * n + 14) := by
  obtain ⟨k, hA0⟩ := Rg.smb_at_ev B D
  have hA := smb_at_ev B D BN hA0
  obtain ⟨Cc, Cc1, hcr⟩ := smc_crude B D HD 1 le_rfl
  obtain ⟨vf, hvf⟩ : ∃ z : ℝ, z = Cf ^ 2 * smc_Xc k * (1 + K) := ⟨_, rfl⟩
  obtain ⟨vv, hvv⟩ : ∃ z : ℝ, z = Cv ^ 2 * smc_Xc k * (1 + K) := ⟨_, rfl⟩
  have X0 := smc_Xc0 k
  have vf0 : 0 ≤ vf := by rw [hvf]; positivity
  have vv0 : 0 ≤ vv := by rw [hvv]; positivity
  obtain ⟨c4, hc4⟩ : ∃ z : ℝ, z = ((2 * (2 * n) - 1)‼ : ℝ) * vf ^ (2 * n) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ z : ℝ, z = c4 + 3 * vv ^ 2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ z : ℝ, z = (n * (4 * Cf * C2)) ^ 2 * (((2 * (n - 1) - 1)‼ : ℝ) * vf ^ (n - 1)) := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ z : ℝ, z = c4 + C2 ^ 4 * (85104 * Cc ^ 6) := ⟨_, rfl⟩
  obtain ⟨c5, hc5⟩ : ∃ z : ℝ, z = ((2 * n - 1)‼ : ℝ) * vf ^ n := ⟨_, rfl⟩
  have c40 : 0 ≤ c4 := by rw [hc4]; positivity
  have c10 : 0 ≤ c1 := by rw [hc1]; positivity
  have c20 : 0 ≤ c2 := by rw [hc2]; positivity
  have c30 : 0 ≤ c3 := by rw [hc3]; positivity
  have c50 : 0 ≤ c5 := by rw [hc5]; positivity
  refine ⟨1 + (c1 + c2 + c3 + c5), by positivity, ?_⟩
  filter_upwards [hA, hA0, sm_ev B, hcr, smb_sz B, smc_len_ev B (4 * k), smc_pl1, smc_small 1 1 (show (0 : ℝ) < 1 / 100 by norm_num) one_pos] with a hA hA0 ev hcr Z l1 pl sp t ht f v g hf hv Us
  have A := hA t ht.1
  have p0 := path0 ev.2.2.2.2.1.le ht
  have A0 := hA0 0 p0.1
  have r0 : 0 ≤ F.ra a := by linarith [ev.2.2.1]
  obtain ⟨v10, c1b, -⟩ := hcr 0 p0
  have v1 : ∀ x : F.Site a, (GGkV F Pv a t) (smb_dl x) (smb_dl x) ≤ Cc * a ^ 2 * bx_LL a := fun x => (GGk_le (Pv := Pv) B r0 ht.1.1 _ _).trans (v10 x)
  have a0 := Z.a0
  have L1 : 1 ≤ bx_LL a := by linarith [Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have h8 : 4 * k * (a * smb_s F a) ≤ 1 := l1.2.1.trans (by
    have h1 := l1.2.2.1
    by_cases hk : k = 0
    · have := A.K.k1; omega
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
      have := l1.1; nlinarith)
  have G0 : 0 ≤ F.G a := by by_contra h; nlinarith [Z.G1]
  have G1 : F.G a ≤ 1 := by by_contra h; nlinarith [Z.G2, Z.l1]
  have sL := smc_LS K0 L1 p0
  have S0 := sm_S_nn (F := F) a 0
  have Vf : (GGkV F Pv a t) (fun z => a ^ 3 * f z) (fun z => a ^ 3 * f z) ≤ vf * bx_LL a := by
    refine ((GGk_le (Pv := Pv) B r0 ht.1.1 _ _).trans (smc_GG3 B A0 h8 Cf0 hf)).trans ?_
    rw [hvf]; calc _ ≤ Cf ^ 2 * smc_Xc k * ((1 + K) * bx_LL a) := by gcongr
      _ = _ := by ring
  have Vv : (GGkV F Pv a t) (fun z => a ^ 3 * v z) (fun z => a ^ 3 * v z) ≤ vv * bx_LL a ^ 5 := by
    refine ((GGk_le (Pv := Pv) B r0 ht.1.1 _ _).trans (smc_GG3 B A0 h8 (by positivity) hv)).trans ?_
    rw [hvv]; calc _ ≤ (Cv * bx_LL a ^ 2) ^ 2 * smc_Xc k * ((1 + K) * bx_LL a) := by gcongr
      _ = _ := by ring
  have pX := smc_Po.lin fun z : F.Site a => a ^ 3 * f z
  have pV := smc_Po.lin fun z : F.Site a => a ^ 3 * v z
  have pP : smc_Po (smc_Pq F a g) := (smc_Po.sum univ fun y _ => (((smc_Po.coord y).pow 3).sub ((smc_Po.coord y).cmul (3 * F.C1 a 0 0))).mul (smc_Po.const (smc_U F a g y))).cmul (F.G a)
  have pw : ∀ {p m : ℕ}, p ≤ m → bx_LL a ^ p ≤ bx_LL a ^ m := fun h => pow_le_pow_right₀ L1 h
  have M4 : ∫ χ, ((∑ z, a ^ 3 * f z * χ z) ^ n) ^ 4 ∂(lawV F Pv a t) ≤ c4 * bx_LL a ^ (2 * n + 14) := by
    have h := smc_momV B A Vf (2 * n)
    have e : ∀ χ : F.Fld a, ((∑ z, a ^ 3 * f z * χ z) ^ n) ^ 4 = (∑ z, a ^ 3 * f z * χ z) ^ (2 * (2 * n)) := fun χ => by rw [← pow_mul]; congr 1; ring
    simp only [e]
    refine h.trans ?_
    rw [hc4, mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (pw (by omega)) (by positivity)
  have plL : sm_pl a 1 ≤ bx_LL a := by
    have h1 : bx_LL a ^ (-(1 / 100) : ℝ) * bx_LL a ^ (1 / 100 : ℝ) = 1 := by rw [← Real.rpow_add L0]; norm_num
    have h2 : bx_LL a ^ (1 / 100 : ℝ) ≤ bx_LL a := by
      have := Real.rpow_le_rpow_of_exponent_le L1 (show (1 / 100 : ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
    have h3 : 0 < bx_LL a ^ (1 / 100 : ℝ) := by positivity
    calc _ = (1 * sm_pl a 1 * bx_LL a ^ (-(1 / 100) : ℝ)) * bx_LL a ^ (1 / 100 : ℝ) := by rw [mul_assoc, h1]; ring
      _ ≤ 1 * bx_LL a ^ (1 / 100 : ℝ) := by gcongr
      _ ≤ _ := by linarith
  have p10 : 0 ≤ sm_pl a 1 := by have := smc_pl_one pl 1; linarith
  have A2 : sm_A a ^ 2 ≤ bx_LL a := by
    have : sm_A a ^ 2 = bx_LL a ^ (5 / 8 : ℝ) := by rw [smc_A_eq L1, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
    rw [this]; have := Real.rpow_le_rpow_of_exponent_le L1 (show (5 / 8 : ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
  have U1 : ∑ y, |smc_U F a g y| ≤ C2 * bx_LL a ^ 2 / a ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    calc _ = a ^ 3 * ∑ y, |smc_U F a g y| := mul_comm _ _
      _ ≤ C2 * sm_pl a 1 * sm_A a ^ 2 := Us.s0
      _ ≤ C2 * bx_LL a * bx_LL a := by gcongr
      _ = _ := by ring
  have U0 : 0 ≤ ∑ y, |smc_U F a g y| := sum_nonneg fun _ _ => abs_nonneg _
  have I1 : |∑ y, a ^ 3 * f y * smc_U F a g y| ≤ 4 * Cf * C2 * bx_LL a := by
    calc _ ≤ ∑ y, a ^ 3 * (|smc_U F a g y| * F.Om a y) * (4 * Cf) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
          have o0 : 0 < F.Om a y := smc_O_pos (a := a) y
          have o2 : F.Om a y ≤ 2 := smc_O_le (a := a) y
          have o3 : F.O3 a y ≤ 4 * F.Om a y := by unfold sm_Fam.O3; nlinarith [mul_pos o0 o0]
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]
          calc _ ≤ a ^ 3 * (Cf * (4 * F.Om a y)) * |smc_U F a g y| := by gcongr; exact (hf y).trans (by gcongr)
            _ = _ := by ring)
      _ = (a ^ 3 * ∑ y, |smc_U F a g y| * F.Om a y) * (4 * Cf) := by rw [← sum_mul, mul_sum]
      _ ≤ C2 * bx_LL a * (4 * Cf) := mul_le_mul_of_nonneg_right (Us.s1.trans (mul_le_mul_of_nonneg_left plL C20)) (by positivity)
      _ = _ := by ring
  have up : ∀ c, c ≤ 1 + (c1 + c2 + c3 + c5) → c * bx_LL a ^ (2 * n + 14) ≤ (1 + (c1 + c2 + c3 + c5)) * bx_LL a ^ (2 * n + 14) := fun c h => mul_le_mul_of_nonneg_right h (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (smc_sqY c10 L1 le_rfl ((smc_pr4 A (pX.pow n) pV).trans ?_)).trans (up _ (by linarith))
    have h := smc_momV B A Vv 2
    norm_num [Nat.doubleFactorial] at h
    calc _ ≤ c4 * bx_LL a ^ (2 * n + 14) + 3 * vv ^ 2 * bx_LL a ^ (2 * n + 14) := by
          refine add_le_add M4 (h.trans ?_)
          calc _ = 3 * vv ^ 2 * bx_LL a ^ 10 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (pw (by omega)) (by positivity)
      _ = _ := by rw [hc1]; ring
  · refine (smc_sqY c20 L1 le_rfl ?_).trans (up _ (by linarith))
    have h := smc_momV B A Vf (n - 1)
    have e : ∀ χ : F.Fld a, (n * (∑ z, a ^ 3 * f z * χ z) ^ (n - 1) * ∑ y, a ^ 3 * f y * smc_U F a g y) ^ 2 = (n * ∑ y, a ^ 3 * f y * smc_U F a g y) ^ 2 * (∑ z, a ^ 3 * f z * χ z) ^ (2 * (n - 1)) := fun χ => by ring
    simp only [e]
    rw [integral_const_mul]
    have h2 : (n * ∑ y, a ^ 3 * f y * smc_U F a g y) ^ 2 ≤ (n * (4 * Cf * C2)) ^ 2 * bx_LL a ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      calc _ ≤ (n * (4 * Cf * C2 * bx_LL a)) ^ 2 := by gcongr
        _ = _ := by ring
    calc _ ≤ (n * (4 * Cf * C2)) ^ 2 * bx_LL a ^ 2 * (((2 * (n - 1) - 1)‼ : ℝ) * (vf * bx_LL a) ^ (n - 1)) := mul_le_mul h2 h (integral_nonneg fun χ => Even.pow_nonneg ⟨n - 1, two_mul _⟩ _) (by positivity)
      _ = c2 * bx_LL a ^ (2 + (n - 1)) := by rw [hc2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw (by omega)) c20
  · refine (smc_sqY c30 L1 le_rfl ((smc_pr4 A (pX.pow n) pP).trans ?_)).trans (up _ (by linarith))
    have h := smc_Pq4 B A v1 (by positivity) c1b (G := F.G a) (smc_U F a g)
    calc _ ≤ c4 * bx_LL a ^ (2 * n + 14) + C2 ^ 4 * (85104 * Cc ^ 6) * bx_LL a ^ (2 * n + 14) := by
          refine add_le_add M4 (h.trans ?_)
          calc _ ≤ 1 ^ 4 * ((C2 * bx_LL a ^ 2 / a ^ 3) ^ 4 * (85104 * (Cc * a ^ 2 * bx_LL a) ^ 6)) := by gcongr
            _ = C2 ^ 4 * (85104 * Cc ^ 6) * bx_LL a ^ 14 := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (pw (by omega)) (by positivity)
      _ = _ := by rw [hc3]; ring
  · refine (smc_sqY c50 L1 le_rfl ?_).trans (up _ (by linarith))
    have h := smc_momV B A Vf n
    have e : ∀ χ : F.Fld a, ((∑ z, a ^ 3 * f z * χ z) ^ n) ^ 2 = (∑ z, a ^ 3 * f z * χ z) ^ (2 * n) := fun χ => by rw [← pow_mul, mul_comm n 2]
    simp only [e]
    refine h.trans ?_
    rw [hc5, mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (pw (by omega)) (by positivity)

/-- **The cubic row.** -/
theorem cub_le (B : sm_Base F) {K0 : ℝ} {Pl : ℕ} (Y0 : Rg.smc_Yy F K0 k Pl a 0) {k' : ℕ} (A : smb_At F Pv a t k') (N : smb_New F Pv a t) (t0 : t ≤ 0) (G0 : 0 ≤ F.G a) {κ : ℝ} (κ0 : 0 ≤ κ) {g : F.Site a → ℝ} (Us : smc_Uq F a κ g) (sA : 16 * sm_A a ≤ 4 * √(bx_LL a) + 1)
    {f : F.Site a → ℝ} {c : ℝ} (c0 : 0 ≤ c) (hf : ∀ y, |f y| ≤ c * F.O3 a y) :
    |∫ χ, (∑ x, a ^ 3 * f x * χ x) * smc_Pq F a g χ ∂(lawV F Pv a t)| ≤ F.G a * (6 * K0 * κ * c * ((a * smb_s F a : ℝ)⁻¹) ^ 2 * RealTime.Mass.N.Th F a k) := by
  have a0 := Y0.a0
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have K00 : 0 ≤ K0 := by linarith [Y0.K1]
  have s1 := Y0.s1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  set X : F.Fld a → ℝ := fun χ => ∑ x, a ^ 3 * f x * χ x with hX
  have pX : smc_Po X := smc_Po.lin _
  have k8 : a * (k * smb_s F a) ≤ 8 := by
    have := Y0.hr
    have h : a * (k * smb_s F a) ≤ a * ((k + F.q.P + 6) * smb_s F a) := by gcongr; linarith [(Nat.cast_nonneg F.q.P : (0 : ℝ) ≤ _)]
    linarith
  have kh0 : ∀ z, 0 ≤ kh F a k z := fun z => by
    unfold kh
    have := smb_c10_1 Y0.A.K.k1
    have G2 := Rg.sm_G2_nn B (t := 0) r0
    refine add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (mul_nonneg (abs_nonneg _) (G2 u v)) (mul_nonneg (by linarith) (mul_nonneg (by positivity) (smb_O3_pos v).le)))) (sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) ?_)
    unfold smb_hX; exact (mul_pos (by positivity) (smb_O3_pos y)).le
  have one : ∀ y, |∫ χ, X χ * (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) ∂(lawV F Pv a t)| ≤ 6 * (K0 / (smb_s F a : ℝ) ^ 2) * (c * kh F a k y) := fun y => by
    have w := wick4 B r0 Y0.hD N y (fun x => a ^ 3 * f x)
    have kk := kh_le (Pv := Pv) B Y0.A k8 t0 c0 hf y
    have al := (GGk_le (Pv := Pv) B r0 t0 (smb_dl y) (smb_dl y)).trans (Y0.al y)
    have g0 := smb_GGk_nn (Pv := Pv) (t := t) B r0 (smb_dl y) (fun x => a ^ 3 * f x)
    have g1 := smb_GGk_nn (Pv := Pv) (t := t) B r0 (smb_dl y) (smb_dl y)
    have i1 := (((smc_Po.coord y).pow 3).mul pX).intW A
    have i2 := ((smc_Po.coord y).mul pX).intW A
    have e : ∫ χ, X χ * (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) ∂(lawV F Pv a t) = ∫ χ, χ y ^ 3 * X χ ∂(lawV F Pv a t) - 3 * F.C1 a 0 0 * ∫ χ, χ y * X χ ∂(lawV F Pv a t) := by
      rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]; exact integral_congr_ae (ae_of_all _ fun χ => by dsimp only; ring)
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have V0 : 0 ≤ K0 / (smb_s F a : ℝ) ^ 2 := by positivity
    have h1 : 3 * (GGkV F Pv a t) (smb_dl y) (smb_dl y) * (GGkV F Pv a t) (smb_dl y) (fun x => a ^ 3 * f x) ≤ 3 * (K0 / (smb_s F a : ℝ) ^ 2) * (c * kh F a k y) := by gcongr
    have h2 : 3 * |F.C1 a 0 0| * |∫ χ, χ y * X χ ∂(lawV F Pv a t)| ≤ 3 * (K0 / (smb_s F a : ℝ) ^ 2) * (c * kh F a k y) := by
      have := Y0.c1
      have := w.2.trans kk
      gcongr
    linarith [w.1.trans h1]
  have ii : ∀ y ∈ (univ : Finset (F.Site a)), Integrable (fun χ => X χ * (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) * smc_U F a g y) ((lawV F Pv a t)) := fun y _ =>
    ((pX.mul (((smc_Po.coord y).pow 3).sub ((smc_Po.coord y).cmul (3 * F.C1 a 0 0)))).mul (smc_Po.const _)).intW A
  have e : ∫ χ, X χ * smc_Pq F a g χ ∂(lawV F Pv a t) = F.G a * ∑ y, (∫ χ, X χ * (χ y ^ 3 - 3 * F.C1 a 0 0 * χ y) ∂(lawV F Pv a t)) * smc_U F a g y := by
    simp only [← integral_mul_const]
    rw [← integral_finsetSum _ ii, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun χ => ?_)
    dsimp only
    unfold smc_Pq; rw [mul_left_comm, mul_sum]; congr 1; exact sum_congr rfl fun y _ => by ring
  rw [e, abs_mul, abs_of_nonneg G0]
  refine mul_le_mul_of_nonneg_left ?_ G0
  calc _ ≤ ∑ y, (6 * (K0 / (smb_s F a : ℝ) ^ 2) * (c * kh F a k y)) * (a * (κ * (if F.nr a y ≤ 4 * √(bx_LL a) + 1 then F.Om a y else 0))) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        rw [abs_mul]
        have := kh0 y
        refine mul_le_mul (one y) ?_ (abs_nonneg _) (by positivity)
        by_cases h : smc_U F a g y = 0
        · rw [h, abs_zero]; split_ifs
          · have := smb_Om_pos (F := F) y; positivity
          · simp
        · rw [if_pos ((Us.sp y h).trans sA)]; exact Us.bd y
    _ = _ := by unfold RealTime.Mass.N.Th; simp only [mul_sum]; exact sum_congr rfl fun y _ => by field_simp

set_option maxHeartbeats 4000000 in
/-- **The equation of motion**, uniformly in `-3/2 ≤ τ ≤ 0`, if `S` is bounded at `t = 0`: `⟨(f,fi)(v,fi)⟩ = ∫ f g + o(1)` for `v = Hg/a² - 2τΩ²g`. -/
theorem smc_cen1 (B : sm_Base F) (D : sm_Dict F) (BN : BaseV F Pv) {K K' : ℝ} (K0 : 0 < K) (HD : Rg.sm_D F K) (Hd : Rg.sm_dec F K) (hS : ∀ᶠ a in 𝓝[>] 0, F.S a 0 ≤ K')
    {R₀ : ℝ} (hR0 : 0 ≤ R₀) {Cκ Cf Cv : ℝ} (Cκ1 : 1 ≤ Cκ) (Cf0 : 0 ≤ Cf) (Cv0 : 0 ≤ Cv) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, RngV F Pv a t →
    ∀ (f v g : F.Site a → ℝ), (∀ y, |f y| ≤ Cf * F.O3 a y) → (∀ y, |v y| ≤ Cv * bx_LL a ^ 2 * F.O3 a y) → DqV F Pv R₀ a Cκ (2 * F.tau a t) v g →
      |∫ χ, F.lin a f χ * F.lin a v χ ∂(lawV F Pv a t) - F.I a fun y => f y * g y| ≤ ε := by
  obtain ⟨k, hA⟩ := smc_At_ev B D
  have hAN := smb_at_ev B D BN (hA.mono fun a h => h.1)
  obtain ⟨K1, ky, K11, hYy⟩ := Rg.smc_Yy_ev B D HD Hd
  have hYy := hYy 1 le_rfl
  obtain ⟨CT, CT0, hT⟩ := Th_ev B D Hd K1 ky hS
  obtain ⟨C2, C21, hU⟩ := smc_uq B D Cκ1
  have C20 : 0 ≤ C2 := by linarith
  obtain ⟨Cm, hCm⟩ : ∃ z : ℝ, z = 1 + Cf ^ 2 * smc_Xc k * (1 + |K'|) := ⟨_, rfl⟩
  have Cm1 : 1 ≤ Cm := by rw [hCm]; have := smc_Xc0 k; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨δ, hδ⟩ : ∃ z : ℝ, z = ε / (4 * (1 + Cm)) := ⟨_, rfl⟩
  have ε8 : 0 < δ := by rw [hδ]; positivity
  have δε : δ * (1 + Cm) = ε / 4 := by rw [hδ]; field_simp
  obtain ⟨c, c0, hcr⟩ := smc_crT B D BN K0 HD C20 Cf0 Cv0 1
  obtain ⟨M, M1, hTy⟩ := sm_TyN B D BN HD (2 * (2 * 1 + 14 + 3))
  obtain ⟨CΘ, CΘ0, hΘ⟩ := sh1_Typ_cut
  obtain ⟨C', c', C'0, hlast⟩ := BN.last sh_k (4 * M) smb_k.1 smb_k.2 (by linarith)
  obtain ⟨cQ, cQ1, hQ⟩ := smc_Q_ev B
  obtain ⟨Kw, Kw0, hW⟩ := smc_Wk B D
  set W1 := CΘ * (k * Cκ * cQ ^ 3) with hW1
  have big : ∀ᶠ a : ℝ in 𝓝[>] 0, |K'| ≤ K * √(bx_LL a) :=
    ((Real.tendsto_sqrt_atTop.comp sm_LL).const_mul_atTop K0).eventually_ge_atTop _
  filter_upwards [hYy, hT, hAN, hS, big, sm_ev B, sm_newk B D BN, smc_len_ev B (4 * k), smb_pl_ev 1, smb_y_top.eventually_ge_atTop 16, (smb_y_top.eventually_ge_atTop (54 * K1 * C2 * Cf * K1 ^ 2 * CT / δ)), hU, hcr, hA, hTy, hlast, hQ, hW, sma_ok B, smc_len_ev B 1, smc_remq B D hA (M := 4 * M) C'0.le (by linarith) (by linarith : 0 ≤ Cκ) ε8 c' 0 hR0,
      smc_small (3 * c + W1 * c) 0 (show (0 : ℝ) < 1 by norm_num) ε8, smc_small (1 * (512000 * Cf * Kw * Cκ * cQ ^ 2)) 0 (show (0 : ℝ) < 1 / 2 by norm_num) ε8, D.c1.choose_spec]
    with a hYy hT hAN hS big ev hN l1k ply y16 yb hU hcr hA hTy last Q hW ok l1 hrem sml sml2 hc1 t htr f v g hf hv R
  have ht : PathV F Pv K a t := ⟨htr, (hS.trans (le_abs_self _)).trans big⟩
  have p0 := path0 ev.2.2.2.2.1.le ht
  have A := hAN t ht.1
  have A0 := hA.1 0 p0.1
  have Y0 := hYy 0 p0
  have hT := hT 1 p0 Y0
  have a0 := A.O.a0
  have pr := A.pr
  have Us := hU 0 p0.1 _ g 0 R.to0
  have L1 : 1 ≤ bx_LL a := by linarith [Q.Z.l1]
  have L0 : 0 < bx_LL a := by linarith
  have g0 := Q.Z.g0
  have g1 : F.g a < 1 := by linarith [Q.Z.g3]
  have G0 : 0 ≤ F.G a := by by_contra h; nlinarith [Q.Z.G1]
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast Q.s1
  obtain ⟨R0, lk, lR, _, _, _⟩ := l1
  have as1 : a * smb_s F a ≤ 1 := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨⟨QW, Q3, EY, L, ωQ, Ker, T⟩, ϖ, zb, Co⟩ := last t ht.1
  obtain ⟨Θ, cΘ, oΘ, sΘ⟩ := hΘ (F.par a) (F.m a) M (F.g a) (by linarith) g0 g1
  have sC := hc1.2.1
  have hK : (F.C1 a)⁻¹.IsSymm := by unfold Matrix.IsSymm; rw [Matrix.transpose_nonsing_inv, sC]
  set h : F.Site a → ℝ := fun z => a ^ 3 * f z with hh
  set β : F.Site a → ℝ := fun z => a ^ 3 * v z with hβ
  have lf : ∀ (f : F.Site a → ℝ) (χ : F.Fld a), F.lin a f χ = ∑ z, a ^ 3 * f z * χ z := fun f χ => by unfold sm_Fam.lin; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  simp only [lf]
  have pX := smc_Po.lin h
  have pP : smc_Po (smc_Pq F a g) := (smc_Po.sum univ fun y _ => (((smc_Po.coord y).pow 3).sub ((smc_Po.coord y).cmul (3 * F.C1 a 0 0))).mul (smc_Po.const (smc_U F a g y))).cmul (F.G a)
  have pD : smc_Po fun χ : F.Fld a => (1 : ℕ) * (∑ z, h z * χ z) ^ (1 - 1) * ∑ y, h y * smc_U F a g y := ((pX.pow (1 - 1)).cmul (1 : ℕ)).mul (smc_Po.const _)
  have sc := smc_scoreq B A hK (β := β) (h := fun y => a * smc_H g y) (U := smc_U F a g) L CΘ0.le cΘ oΘ sΘ (pX.pow 1) (smc_cdn h 1) pD (smc_Uinv B ok g) (fun χ => smc_fdn h _ 1 χ) ε8.le pP
    (fun χ hχ => by
      have := hrem t ht.1 (by linarith : 0 ≤ Cκ) (le_of_eq (by unfold sm_pl; simp)) R L T Co χ hχ
      simp only [mul_zero, add_zero] at this
      exact this)
  obtain ⟨r1, r2, r3, r4⟩ := hcr t ht f v g hf hv Us
  -- the atypical part
  set q := √(((lawV F Pv a t)).real (sh_Typ (F.par a) (F.m a) M (F.g a))ᶜ) with hq
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have q1 : q ≤ (bx_LL a ^ (2 * 1 + 14 + 3))⁻¹ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (hTy t ht).trans (le_of_eq ?_)⟩
    rw [inv_pow, ← pow_mul, mul_comm]
  have A2 : sm_A a ^ 2 ≤ bx_LL a := by
    have : sm_A a ^ 2 = bx_LL a ^ (5 / 8 : ℝ) := by rw [smc_A_eq L1, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
    rw [this]; have := Real.rpow_le_rpow_of_exponent_le L1 (show (5 / 8 : ℝ) ≤ 1 by norm_num); rwa [Real.rpow_one] at this
  have gs : ∑ y, |g y| ≤ Cκ * bx_LL a / a ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have := R.g1.trans (mul_le_mul_of_nonneg_left A2 (by linarith : 0 ≤ Cκ))
    linarith
  have u1 : 1 ≤ sh_u M (F.g a) := smb_u1 Q.Z M1
  set fi := sh_Ph (F.par a) (F.m a) (sh_u M (F.g a) / sh_S (F.par a) (F.m a)) (smc_U F a g) with hfi
  have t1 : CΘ * fi ≤ W1 * bx_LL a ^ 2 := by
    have es : sh_S (F.par a) (F.m a) = smb_s F a := by unfold sh_S smb_s; push_cast; rfl
    have h1 := smc_U_ph A.K hA.2 a0 g (v := sh_u M (F.g a)) (by linarith)
    rw [hfi, es]
    have h2 : k * a / (sh_u M (F.g a) * (smb_s F a : ℝ) ^ 3) * ∑ z, |g z| ≤ k * Cκ * bx_LL a * (cQ ^ 3 * bx_LL a) := by
      have y3 : (a * smb_s F a : ℝ)⁻¹ ^ 3 ≤ cQ ^ 3 * bx_LL a := by
        calc _ ≤ (cQ * bx_LL a ^ (51 / 200 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) Q.as2 3
          _ = cQ ^ 3 * bx_LL a ^ (153 / 200 : ℝ) := by rw [mul_pow, ← Real.rpow_natCast (bx_LL a ^ _), ← Real.rpow_mul L0.le]; norm_num
          _ ≤ cQ ^ 3 * bx_LL a ^ (1 : ℝ) := by gcongr; norm_num
          _ = _ := by rw [Real.rpow_one]
      calc _ ≤ k * a / (1 * (smb_s F a : ℝ) ^ 3) * (Cκ * bx_LL a / a ^ 4) := by gcongr
        _ = k * Cκ * bx_LL a * (a * smb_s F a : ℝ)⁻¹ ^ 3 := by field_simp
        _ ≤ _ := by gcongr
    calc _ ≤ CΘ * (k * Cκ * bx_LL a * (cQ ^ 3 * bx_LL a)) := mul_le_mul_of_nonneg_left (h1.trans h2) CΘ0.le
      _ = _ := by rw [hW1]; ring
  have fi0 : 0 ≤ CΘ * fi := mul_nonneg CΘ0.le (apply_nonneg _ _)
  have at1 := smc_at c0 L1 r1 r2 r3 r4 (Real.sqrt_nonneg _) q0 q1 fi0 t1
  have at2 := at1.trans (show _ ≤ δ by
    unfold sm_pl at sml; rw [pow_zero, mul_one, Real.rpow_neg_one] at sml; exact sml)
  simp only [pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero] at sc
  rw [integral_const, probReal_univ, one_smul] at sc
  -- the cubic term
  have y1 := Y0.y1
  have yp : 0 < smb_y a := by linarith
  have q1' : 1 ≤ √(bx_LL a) := Real.one_le_sqrt.2 L1
  have sA : 16 * sm_A a ≤ 4 * √(bx_LL a) + 1 := by
    have e1 : sm_A a ^ 2 = smb_y a ^ 125 := by
      rw [smc_A_eq L1]; unfold smb_y
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul L0.le, ← Real.rpow_mul L0.le]; norm_num
    have e2 : bx_LL a = smb_y a ^ 200 := by unfold smb_y; rw [← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
    have h : 4 * sm_A a ≤ √(bx_LL a) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, e1, e2]
      calc (4 : ℝ) ^ 2 * smb_y a ^ 125 ≤ smb_y a * smb_y a ^ 125 := by gcongr; linarith
        _ = smb_y a ^ 126 := by ring
        _ ≤ _ := pow_le_pow_right₀ y1 (by norm_num)
    linarith
  have pl0 : 0 ≤ sm_pl a 1 := by unfold sm_pl; exact pow_nonneg (Real.log_nonneg L1) _
  have cb := cub_le B Y0 A (hN t ht.1) ht.1.1 G0 (mul_nonneg C20 pl0) Us sA Cf0 hf
  have cb2 : |∫ χ, (∑ x, a ^ 3 * f x * χ x) * smc_Pq F a g χ ∂(lawV F Pv a t)| ≤ δ := by
    refine cb.trans ?_
    have e2 : bx_LL a = smb_y a ^ 200 := by unfold smb_y; rw [← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
    have hG : F.G a ≤ 9 / smb_y a ^ 200 := by rw [le_div_iff₀ (by positivity), ← e2]; exact Q.Z.G2
    exact cen_ar y1 G0 hG (by linarith) C20 Cf0 CT0 Y0.li (by positivity) ply pl0 hT ε8 yb
  -- the right side
  have iu := smc_IU a0 (by exact_mod_cast Q.s1) as1 Kw0 hW Cf0 hf R.Hg
  have as2 : (a * smb_s F a) ^ 2 ≤ cQ ^ 2 * bx_LL a ^ (-(1 / 2) : ℝ) := by
    calc _ ≤ (cQ * bx_LL a ^ (-(51 / 200) : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) Q.as1 2
      _ = cQ ^ 2 * bx_LL a ^ (-(51 / 100) : ℝ) := by rw [mul_pow, ← Real.rpow_natCast (bx_LL a ^ _), ← Real.rpow_mul L0.le]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)) (by positivity)
  unfold sm_pl at sml2; rw [pow_zero, mul_one, one_mul] at sml2
  have iu2 : _ ≤ δ := iu.trans ((mul_le_mul_of_nonneg_left as2 (by positivity)).trans (le_trans (le_of_eq (by ring)) sml2))
  -- the first moment
  have h8 : 4 * k * (a * smb_s F a) ≤ 1 := l1k.2.1.trans (by
    have h1 := l1k.2.2.1
    have := A.K.k1
    have : (1 : ℝ) ≤ k := by exact_mod_cast this
    exact cen_ar2 this l1k.1.le h1)
  have r0 : 0 ≤ F.ra a := by linarith [ev.2.2.1]
  have Vf : (GGkV F Pv a t) h h ≤ Cm - 1 := by
    refine ((GGk_le (Pv := Pv) B r0 ht.1.1 _ _).trans (smc_GG3 B A0 h8 Cf0 hf)).trans ?_
    rw [hCm, add_sub_cancel_left]
    have := smc_Xc0 k
    gcongr
    exact hS.trans (le_abs_self _)
  have x1 : ∫ χ, |∑ z, h z * χ z| ∂(lawV F Pv a t) ≤ Cm := by
    have m := A.nm h 1
    rw [pow_one] at m
    have d1 : ((2 * 1 - 1).doubleFactorial : ℝ) = 1 := by norm_num
    rw [d1, one_mul] at m
    refine (integral_mono (pX.abs.intW A) (((smc_Po.const 1).add (pX.pow 2)).intW A) fun χ => ?_).trans ?_
    · dsimp only; nlinarith [sq_abs (∑ z, h z * χ z), sq_nonneg (|∑ z, h z * χ z| - 1)]
    · rw [integral_add (integrable_const _) ((pX.pow 2).intW A)]
      simp only [integral_const, probReal_univ, one_smul]
      linarith
  have x1' : δ * ∫ χ, |∑ z, h z * χ z| ∂(lawV F Pv a t) ≤ δ * Cm := mul_le_mul_of_nonneg_left x1 ε8.le
  simp only [pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero] at at2
  have sc2 := sc.trans (add_le_add x1' at2)
  have e4 : ε = 4 * δ + 4 * (δ * Cm) := by linear_combination -4 * δε
  have nn : 0 ≤ δ * Cm := by positivity
  rw [abs_le] at sc2 cb2 iu2 ⊢
  constructor <;> linarith [sc2.1, sc2.2, cb2.1, cb2.2, iu2.1, iu2.2]
end RealTime.AdsM.V
