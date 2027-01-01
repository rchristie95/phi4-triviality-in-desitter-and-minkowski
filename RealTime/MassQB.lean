import RealTime.MassQA
import RealTime.MassNEq
import FixedCoupling.RgSmcC58
/-!
# The full field for `t ≤ 0`, part 2: the cubic term against a general linear form, by Newman's inequality

`f = O(Ω³)` may change sign.  `kh` bounds the kernel `GGk(δ_z, a³ f)` at `t = 0`, hence for all `t ≤ 0`.
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace RealTime.Mass.N
open Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- The bound of the kernel between a letter and `a³ f`, `|f| ≤ Ω³`. -/
noncomputable def kh (F : sm_Fam) (a : ℝ) (k : ℕ) (z : F.Site a) : ℝ := a ^ 2 * (∑ u, ∑ v, |F.kk a z u| * F.G2 a 0 u v * (smb_c10 k * (a ^ 3 * F.O3 a v))) + ∑ y, |F.DD a z y| * smb_hX F a y
/-- Its sum against `Ω` up to radius `4 𝖫^{1/2} + 1`. -/
noncomputable def Th (F : sm_Fam) (a : ℝ) (k : ℕ) : ℝ := a ^ 3 * ∑ z : F.Site a, (if F.nr a z ≤ 4 * √(bx_LL a) + 1 then F.Om a z else 0) * kh F a k z

lemma kh_le (B : sm_Base F) (A : Rg.smb_At F a 0 k) (hr : a * (k * smb_s F a) ≤ 8) (t0 : t ≤ 0) {f : F.Site a → ℝ} {c : ℝ} (c0 : 0 ≤ c) (hf : ∀ y, |f y| ≤ c * F.O3 a y) (z : F.Site a) :
    F.GGk a t (smb_dl z) (fun x => a ^ 3 * f x) ≤ c * kh F a k z := by
  have a0 := A.O.a0
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have G0 := sm_G2_nn B (t := 0) r0
  have kd : ∀ z u, F.kf a (smb_dl z) u = F.kk a z u := fun z u => by unfold sm_Fam.kf smb_dl; simp [Pi.single_apply]
  refine (GGk_le B r0 t0 _ _).trans ?_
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

theorem kh_sum (B : sm_Base F) (A : Rg.smb_At F a 0 k) (hr : 4 * (a * (k * smb_s F a)) ≤ 1) (hs : a * smb_s F a ≤ 1) {w : F.Site a → ℝ} {R : ℝ} (w0 : ∀ x, 0 ≤ w x) (w1 : ∀ x, w x ≤ F.Om a x) (w2 : ∀ x, w x ≠ 0 → F.nr a x ≤ R) :
    a ^ 3 * ∑ z, w z * kh F a k z ≤ 2049 * smb_c10 k ^ 2 * F.GG a 0 (fun u => if F.nr a u ≤ R + 1 then F.Om a u else 0) (F.O3 a) + 2 * (40000 * (81 * k ^ 5)) := by
  have a0 := A.O.a0
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have G0 := sm_G2_nn B (t := 0) r0
  have c1 := smb_c10_1 A.K.k1
  set W : F.Site a → ℝ := fun u => if F.nr a u ≤ R + 1 then F.Om a u else 0 with hW
  have W0 : ∀ u, 0 ≤ W u := fun u => by simp only [hW]; split_ifs; exacts [(smb_Om_pos u).le, le_rfl]
  have col : ∀ u, ∑ z, w z * |F.kk a z u| ≤ 2049 * smb_c10 k * W u := fun u => by
    have h : ∀ z, w z * |F.kk a z u| ≤ 2049 * W u * |F.kk a z u| := fun z => by
      by_cases h0 : F.kk a z u = 0
      · rw [h0]; simp
      by_cases h1 : w z = 0
      · rw [h1, zero_mul]; have := W0 u; positivity
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have m := A.K.ks z u h0
      have n1 := smb_nr_cu a0 m
      push_cast at n1
      have : W u = F.Om a u := if_pos (by linarith [w2 z h1])
      rw [this]
      exact (w1 z).trans (smb_Om_slow a0 (by push_cast; linarith) m)
    refine (sum_le_sum fun z _ => h z).trans ?_
    rw [← mul_sum]
    have := W0 u
    calc _ ≤ 2049 * W u * (81 * k ^ 5) := mul_le_mul_of_nonneg_left ((smb_kk_sum A.K).2 u) (by positivity)
      _ ≤ 2049 * W u * smb_c10 k := by refine mul_le_mul_of_nonneg_left ?_ (by positivity); unfold smb_c10; exact le_mul_of_one_le_left (by positivity) (by norm_num)
      _ = _ := by ring
  have d := smb_DD_hX A hs (w := w) (b := 2) (by norm_num) w0 fun x => (w1 x).trans (smb_Om2 x)
  unfold kh
  calc _ = smb_c10 k * a ^ 8 * (∑ u, ∑ v, (∑ z, w z * |F.kk a z u|) * F.G2 a 0 u v * F.O3 a v) + a ^ 3 * ∑ z, w z * ∑ y, |F.DD a z y| * smb_hX F a y := by
        have e1 : ∑ u, ∑ v, (∑ z, w z * |F.kk a z u|) * F.G2 a 0 u v * F.O3 a v = ∑ z, ∑ u, ∑ v, w z * |F.kk a z u| * F.G2 a 0 u v * F.O3 a v := by
          simp only [sum_mul]
          rw [sum_comm (s := (univ : Finset (F.Site a))) (f := fun z u => ∑ v, w z * |F.kk a z u| * F.G2 a 0 u v * F.O3 a v)]
          exact sum_congr rfl fun u _ => sum_comm
        rw [e1]
        simp only [mul_add, sum_add_distrib]
        congr 1
        simp only [mul_sum]
        exact sum_congr rfl fun z _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    _ ≤ smb_c10 k * a ^ 8 * (∑ u, ∑ v, (2049 * smb_c10 k * W u) * F.G2 a 0 u v * F.O3 a v) + 2 * (40000 * (81 * k ^ 5)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) (by positivity)) d
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (col u) (G0 u v)) (smb_O3_pos v).le
    _ = _ := by
        congr 1
        unfold sm_Fam.GG; simp only [mul_sum]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [abs_of_nonneg (W0 u), abs_of_pos (smb_O3_pos v)]; ring

theorem kh_TT (B : sm_Base F) (A : Rg.smb_At F a 0 k) (Z : smb_Sz F a) (hr : 4 * (a * (k * smb_s F a)) ≤ 1) (sd : bx_LL a ^ (F.pw + 3) ≤ F.side a) {C : ℝ} {n : ℕ} (C0 : 0 ≤ C) (z0 : 0 ≤ F.zs a)
    (dec : ∀ (x : F.Site a) (f : F.Site a → ℝ), F.nr a x ≤ F.side a / 4 → (∀ y, |f y| ≤ 1 ∧ (f y ≠ 0 → F.dst a x y ≤ 1)) → F.GG a 0 f (F.O3 a) ≤ C * sm_pl a n * min (1 + F.S a 0) ((1 + F.zs a * F.S a 0) / (1 + F.nr a x ^ 2))) :
    Th F a k ≤ (2049 * smb_c10 k ^ 2 * (2 ^ 31 * C * 3) + 2 * (40000 * (81 * k ^ 5))) * (sm_pl a (n + 1) * (1 + F.zs a * F.S a 0)) := by
  have a0 := Z.a0; have l1 := Z.l1
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have S0 := smb_S_nn B A
  have q1 : 10 ≤ √(bx_LL a) := Real.le_sqrt_of_sq_le (by linarith)
  have q2 : √(bx_LL a) ^ 2 = bx_LL a := Real.sq_sqrt (by linarith)
  have lg : 1 ≤ Real.log (bx_LL a) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have p1 : ∀ i, 1 ≤ sm_pl a i := fun i => one_le_pow₀ lg
  obtain ⟨j, hj, hj'⟩ := smb_jj l1
  have w0 : ∀ x : F.Site a, 0 ≤ (if F.nr a x ≤ 4 * √(bx_LL a) + 1 then F.Om a x else 0) := fun x => by split_ifs; exacts [(smb_Om_pos x).le, le_rfl]
  have h1 := kh_sum B A hr Z.hs (w := fun x => if F.nr a x ≤ 4 * √(bx_LL a) + 1 then F.Om a x else 0) (R := 4 * √(bx_LL a) + 1) w0
    (fun x => by split_ifs; exacts [le_rfl, (smb_Om_pos x).le]) (fun x h => by by_contra h'; exact h (ite_eq_right h'))
  have z1 : 1 ≤ 1 + F.zs a * F.S a 0 := by have := mul_nonneg z0 S0; linarith
  have sd' : 4 * √(bx_LL a) + 1 + 1 + 1 ≤ F.side a / 4 := by
    have : bx_LL a ^ 2 ≤ F.side a := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) sd
    nlinarith
  have h2 := smb_GGW B A (Q := C * sm_pl a n * (1 + F.zs a * F.S a 0)) (R := 4 * √(bx_LL a) + 1 + 1) (j := j) (by have := p1 n; positivity) sd' (by linarith) fun x f h h' => by
    refine (dec x f h h').trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by have := p1 n; positivity)
  have c0 : 0 ≤ 2049 * smb_c10 k ^ 2 := by positivity
  change Th F a k ≤ _ at h1
  refine h1.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h2 c0) _).trans ?_)
  have e : sm_pl a (n + 1) = sm_pl a n * sm_pl a 1 := by unfold sm_pl; rw [pow_add]
  have pp : 1 ≤ sm_pl a (n + 1) * (1 + F.zs a * F.S a 0) := one_le_mul_of_one_le_of_one_le (p1 _) z1
  have pn := p1 n
  calc _ ≤ 2049 * smb_c10 k ^ 2 * (2 ^ 31 * (C * sm_pl a n * (1 + F.zs a * F.S a 0)) * (3 * sm_pl a 1)) + 2 * (40000 * (81 * k ^ 5)) * (sm_pl a (n + 1) * (1 + F.zs a * F.S a 0)) := by
        refine add_le_add ?_ (le_mul_of_one_le_right (by positivity) pp)
        gcongr
    _ = _ := by rw [e]; ring

/-- `Th ≤ C y^68` if `S` is bounded at `t = 0`. -/
lemma Th_ev (B : sm_Base F) (D : sm_Dict F) {K K' : ℝ} (Hd : Rg.sm_dec F K) (K0 : ℝ) (k : ℕ) (hS : ∀ᶠ a in 𝓝[>] 0, F.S a 0 ≤ K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] 0, ∀ Pl, F.Path K a 0 → Rg.smc_Yy F K0 k Pl a 0 → Th F a k ≤ C * smb_y a ^ 68 := by
  obtain ⟨Cd, n, hd⟩ := Hd
  set CT : ℝ := 2049 * smb_c10 k ^ 2 * (2 ^ 31 * |Cd| * 3) + 2 * (40000 * (81 * k ^ 5)) with hCT
  have CT0 : 0 ≤ CT := by positivity
  refine ⟨CT * (1 + |K0| * |K'|), by positivity, ?_⟩
  filter_upwards [hd, hS, B.side, smb_pl_ev (n + 1), sm_ev B] with a hd hS sd pl e Pl p0 Y
  have y1 := Y.y1; have l1 := Y.Z.l1
  have y0 : 0 < smb_y a := by linarith
  have S0 := Y.S0
  have z0 : 0 ≤ F.zs a := e.2.2.2.2.1.le
  have kr : 4 * (a * (k * smb_s F a)) ≤ 1 := by
    have := Y.hr; have a0 := Y.a0; have := Y.s1
    have h : a * (k * smb_s F a) ≤ a * ((k + F.q.P + 6) * smb_s F a) := by gcongr; linarith [(Nat.cast_nonneg F.q.P : (0 : ℝ) ≤ _)]
    linarith
  have h := kh_TT B Y.A Y.Z kr sd.1 (abs_nonneg Cd) z0 fun x f h h' => (hd 0 p0 x f h h').trans (by
    have : 0 ≤ sm_pl a n := pow_nonneg (Real.log_nonneg (by linarith)) _
    have h2 : 0 ≤ min (1 + F.S a 0) ((1 + F.zs a * F.S a 0) / (1 + F.nr a x ^ 2)) := le_min (by linarith) (by positivity)
    gcongr; exact le_abs_self Cd)
  refine h.trans ?_
  rw [← hCT, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ CT0
  have h1 : F.zs a * F.S a 0 ≤ (|K0| * smb_y a ^ 67) * |K'| := mul_le_mul (Y.z2.trans (by gcongr; exact le_abs_self _)) (hS.trans (le_abs_self _)) S0 (by positivity)
  have y67 : 1 ≤ smb_y a ^ 67 := one_le_pow₀ y1
  calc _ ≤ smb_y a * ((1 + |K0| * |K'|) * smb_y a ^ 67) := by
        refine mul_le_mul pl ?_ (by positivity) y0.le
        linarith
    _ = _ := by ring

/-- Four letters, three of them equal. -/
lemma wick4 (B : sm_Base F) (r0 : 0 ≤ F.ra a) (hD : (F.DD a).PosSemidef) (N : smb_New F a t) (y : F.Site a) (h : F.Site a → ℝ) :
    |∫ χ, χ y ^ 3 * (∑ x, h x * χ x) ∂F.law a t| ≤ 3 * F.GGk a t (smb_dl y) (smb_dl y) * F.GGk a t (smb_dl y) h ∧ |∫ χ, χ y * (∑ x, h x * χ x) ∂F.law a t| ≤ F.GGk a t (smb_dl y) h := by
  constructor
  · have n := N 4 ![smb_dl y, smb_dl y, smb_dl y, h]
    have e : ∀ χ : F.Fld a, ∏ i : Fin 4, ∑ x, (![smb_dl y, smb_dl y, smb_dl y, h] : Fin 4 → F.Site a → ℝ) i x * χ x = χ y ^ 3 * (∑ x, h x * χ x) := fun χ => by
      rw [Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smb_dl_ap]; ring
    simp only [e] at n
    refine n.trans (le_of_eq ?_)
    unfold sm_W
    have u : (univ : Finset (Fin 4)) = insert 3 (insert 2 (insert 1 (insert 0 ∅))) := by decide
    have s := smb_GGk_symm (t := t) hD (smb_dl y) h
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
    have s := smb_GGk_symm (t := t) hD (smb_dl y) h
    have d0 : (insert 0 ∅ : Finset (Fin 2)).erase 0 = ∅ := by decide
    rw [u, nw_W_insert _ (by decide)]
    simp only [sum_insert (notMem_empty _), sum_empty, d0, nw_W_empty, Sym2.lift_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← s, max_self]
    ring
end RealTime.Mass.N
