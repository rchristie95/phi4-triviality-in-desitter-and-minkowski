import DSTriviality.SphereCrit

/-!
# The response of the flat critical model

At `t = 0` the hypothesis (R) is a consequence of (C3) and (C4): `a² J ∑_y G₀(x - y) Ω(y)³ ≤ M S₀ Ω(x)` for all `x`.  So the theorems for the sphere
hold for the flat critical model without (R).
-/

open Finset Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Current

open Spin (Om Om_pos)

variable {G₀ : Z4 → ℝ} {J : ℝ≥0} {a : ℝ}

/-- `J G₀(v) ≤ 256 c₄ σ/|v|²` for `|v| ≥ ℓ`, with `σ = J χ_ℓ/ℓ²`, from (C3) and (C4). -/
lemma far_chi {c₄ : ℝ} (G0 : ∀ v, 0 < G₀ v) (C3 : Mono4 G₀) (C4 : Slide G₀ c₄) {ℓ : ℕ} (l1 : 1 ≤ ℓ) {v : Z4} (hv : ℓ ≤ nrm v) :
    J * G₀ v ≤ 256 * (c₄ * (J * (chiB G₀ ℓ / (ℓ : ℝ) ^ 2))) / (nrm v : ℝ) ^ 2 := by
  have J0 : (0 : ℝ) ≤ J := J.2
  set n := nrm v with hn
  set m := n / 4 with hm
  have m4 : (n : ℝ) ≤ 4 * (2 * m + 1) := by exact_mod_cast (by omega : n ≤ 4 * (2 * m + 1))
  have npos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have c1 : (2 * (m : ℝ) + 1) ^ 4 * G₀ v ≤ chiB G₀ n := by
    have h : (zb m).card • G₀ v ≤ chiB G₀ m := card_nsmul_le_sum _ _ _ fun w hw => C3 w v (by have := mem_zb.1 hw; omega)
    rw [zb_card, nsmul_eq_mul] at h
    push_cast at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg (fun w hw => mem_zb.2 ((mem_zb.1 hw).trans (by omega))) fun w _ _ => (G0 w).le)
  have c2 : (n : ℝ) ^ 4 ≤ 256 * (2 * (m : ℝ) + 1) ^ 4 := (pow_le_pow_left₀ npos.le m4 4).trans_eq (by ring)
  have c5 : chiB G₀ n ≤ c₄ * (chiB G₀ ℓ / (ℓ : ℝ) ^ 2) * (n : ℝ) ^ 2 := (div_le_iff₀ (by positivity)).1 (C4 ℓ n l1 hv)
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)
  calc _ = (n : ℝ) ^ 4 * (J * G₀ v) := by ring
    _ ≤ 256 * (2 * (m : ℝ) + 1) ^ 4 * (J * G₀ v) := mul_le_mul_of_nonneg_right c2 (mul_nonneg J0 (G0 v).le)
    _ = 256 * (J * ((2 * (m : ℝ) + 1) ^ 4 * G₀ v)) := by ring
    _ ≤ 256 * (J * (c₄ * (chiB G₀ ℓ / (ℓ : ℝ) ^ 2) * (n : ℝ) ^ 2)) := by
        have := mul_le_mul_of_nonneg_left (c1.trans c5) J0; linarith
    _ = _ := by ring

lemma sq_sum_le (a : ℝ) (x : Z4) : a ^ 2 * ∑ l, (x l : ℝ) ^ 2 ≤ 4 * (a * nrm x) ^ 2 := by
  have : ∑ l, (x l : ℝ) ^ 2 ≤ 4 * (nrm x : ℝ) ^ 2 := by
    refine (sum_le_card_nsmul _ _ ((nrm x : ℝ) ^ 2) fun l _ => ?_).trans_eq (by simp)
    have h : |(x l : ℝ)| ≤ nrm x := by
      have e : |(x l : ℝ)| = ((x l).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [e]; exact_mod_cast le_nrm x l
    exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  calc _ ≤ a ^ 2 * (4 * (nrm x : ℝ) ^ 2) := mul_le_mul_of_nonneg_left this (sq_nonneg a)
    _ = _ := by ring

lemma Om_ge (a : ℝ) (x : Z4) {r : ℝ} (h : 4 * (a * nrm x) ^ 2 ≤ r) : 2 / (1 + r) ≤ Om a x := by
  have p : 0 ≤ a ^ 2 * ∑ l, (x l : ℝ) ^ 2 := by positivity
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [sq_sum_le a x])

lemma Om_le_inv (ha : 0 < a) (x : Z4) {n : ℕ} (hn : 1 ≤ n) (h : n ≤ nrm x) : Om a x ≤ 2 / (a * n) ^ 2 := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup (univ : Finset (Fin 4)) univ_nonempty fun i => (x i).natAbs
  have e : |(x i : ℝ)| = ((x i).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have k : (n : ℝ) ≤ |(x i : ℝ)| := by rw [e]; exact_mod_cast h.trans_eq hi
  have k2 : (n : ℝ) ^ 2 ≤ (x i : ℝ) ^ 2 := by rw [← sq_abs (x i : ℝ)]; exact pow_le_pow_left₀ (by positivity) k 2
  have k3 : (x i : ℝ) ^ 2 ≤ ∑ l, (x l : ℝ) ^ 2 := single_le_sum (f := fun l => (x l : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  rw [mul_pow]
  have := mul_le_mul_of_nonneg_left (k2.trans k3) (sq_nonneg a)
  linarith

/-- The number of steps in a unit of length. -/
lemma step_in (ha : 0 < a) (h1 : a ≤ 1) : 1 ≤ ⌊1 / a⌋₊ ∧ a * ⌊1 / a⌋₊ ≤ 1 ∧ 1 / 2 ≤ a * ⌊1 / a⌋₊ := by
  have l1 : 1 ≤ ⌊1 / a⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div ha).2 h1)
  have l1' : (1 : ℝ) ≤ ⌊1 / a⌋₊ := by exact_mod_cast l1
  have u := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ 1 / a)) ha.le
  have v := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (1 / a)).le ha.le
  rw [mul_one_div_cancel ha.ne'] at u v
  refine ⟨l1, u, ?_⟩
  nlinarith

/-- **`S₀ ≥ c J χ_ℓ/ℓ²`** for `ℓ = ⌊1/a⌋`. -/
theorem S0_ge_chi (ha : 0 < a) (h1 : a ≤ 1) (G0 : ∀ v, 0 < G₀ v) :
    ENNReal.ofReal (J * (chiB G₀ ⌊1 / a⌋₊ / (⌊1 / a⌋₊ : ℝ) ^ 2)) ≤ ENNReal.ofReal 2000000 * SP J (flat G₀) a := by
  classical
  obtain ⟨l1, l2, l3⟩ := step_in ha h1
  set ℓ := ⌊1 / a⌋₊ with hℓ
  have J0 : (0 : ℝ) ≤ J := J.2
  have ℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast l1
  have χ0 : 0 ≤ chiB G₀ ℓ := sum_nonneg fun v _ => (G0 v).le
  set f : Z4 × Z4 → Z4 × Z4 := fun q => (q.1, q.1 - q.2) with hf
  have inj : Function.Injective f := fun q r e => by
    have e1 : q.1 = r.1 := by have := congrArg Prod.fst e; exact this
    have e2 : q.1 - q.2 = r.1 - r.2 := by have := congrArg Prod.snd e; exact this
    rw [e1] at e2
    exact Prod.ext e1 (sub_right_injective e2)
  have low : ENNReal.ofReal (((2 * ℓ + 1) ^ 4 : ℕ) * ((2 / 17) ^ 6 * chiB G₀ ℓ)) ≤ SI (flat G₀) a := by
    refine le_trans ?_ (_root_.sum_le_tsum ((zb ℓ ×ˢ zb ℓ).image f))
    rw [sum_image fun _ _ _ _ e => inj e, sum_product, ← zb_card, ← nsmul_eq_mul, ENNReal.ofReal_nsmul]
    refine card_nsmul_le_sum _ _ _ fun u hu => ?_
    rw [chiB, mul_sum, ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (by positivity) (G0 v).le]
    refine sum_le_sum fun v hv => ?_
    have nu := mem_zb.1 hu
    have nv := mem_zb.1 hv
    have b : ∀ x : Z4, nrm x ≤ 2 * ℓ → 2 / 17 ≤ Om a x := fun x hx => by
      have h2 : a * nrm x ≤ 2 := by
        have : (nrm x : ℝ) ≤ 2 * ℓ := by exact_mod_cast hx
        nlinarith
      have := Om_ge a x (r := 16) (by have : (a * nrm x) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
                                      linarith)
      norm_num at this ⊢; exact this
    have b1 := pow_le_pow_left₀ (by norm_num) (b u (by omega)) 3
    have b2 := pow_le_pow_left₀ (by norm_num) (b (u - v) ((nrm_sub_le u v).trans (by omega))) 3
    have O := Om_pos a u
    simp only [hf, flat, omw_enn, sub_sub_cancel]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (by have := Om_pos a (u - v); positivity))]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (G0 v).le)
    calc (2 / 17 : ℝ) ^ 6 = (2 / 17) ^ 3 * (2 / 17) ^ 3 := by norm_num
      _ ≤ _ := mul_le_mul b1 b2 (by norm_num) (by positivity)
  have c := mul_le_mul_right low (ENNReal.ofReal (a ^ 6 * J))
  rw [← ENNReal.ofReal_mul (by positivity)] at c
  unfold SP
  refine le_trans ?_ (mul_le_mul_right c _)
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have cd : 16 * (ℓ : ℝ) ^ 4 ≤ ((2 * ℓ + 1) ^ 4 : ℕ) := by
    have : (2 * ℓ) ^ 4 ≤ (2 * ℓ + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    calc 16 * (ℓ : ℝ) ^ 4 = ((2 * ℓ) ^ 4 : ℕ) := by push_cast; ring
      _ ≤ _ := by exact_mod_cast this
  have r6 : (1 / 2 : ℝ) ^ 6 ≤ (a * ℓ) ^ 6 := pow_le_pow_left₀ (by norm_num) l3 6
  set σ := (J : ℝ) * (chiB G₀ ℓ / (ℓ : ℝ) ^ 2) with hσ
  have σ0 : 0 ≤ σ := by positivity
  calc σ ≤ 2000000 * (16 * (2 / 17) ^ 6 * (1 / 2) ^ 6) * σ := le_mul_of_one_le_left σ0 (by norm_num)
    _ ≤ 2000000 * (16 * (2 / 17) ^ 6 * (a * ℓ) ^ 6) * σ := by gcongr
    _ = 2000000 * (a ^ 6 * J * (16 * (ℓ : ℝ) ^ 4 * ((2 / 17) ^ 6 * chiB G₀ ℓ))) := by rw [hσ]; field_simp
    _ ≤ _ := by gcongr

/-- **(R) for the flat critical model**, from (C3) and (C4). -/
theorem resp_flat {c₄ : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (G0 : ∀ v, 0 < G₀ v) (h4 : 0 ≤ c₄) (C3 : Mono4 G₀) (C4 : Slide G₀ c₄) (x : Z4) :
    ENNReal.ofReal (a ^ 2 * J) * HI (flat G₀) a x ≤ ((500000000000000 * c₄).toNNReal : ℝ≥0∞) * SP J (flat G₀) a * ENNReal.ofReal (Om a x) := by
  classical
  obtain ⟨l1, l2, l3⟩ := step_in ha h1
  have low := S0_ge_chi (J := J) ha h1 G0
  set ℓ := ⌊1 / a⌋₊ with hℓ
  have J0 : (0 : ℝ) ≤ J := J.2
  have χ0 : ∀ r, 0 ≤ chiB G₀ r := fun r => sum_nonneg fun v _ => (G0 v).le
  set σ := (J : ℝ) * (chiB G₀ ℓ / (ℓ : ℝ) ^ 2) with hσ
  have σ0 : 0 ≤ σ := mul_nonneg J0 (div_nonneg (χ0 _) (by positivity))
  have cs : 0 ≤ c₄ * σ := mul_nonneg h4 σ0
  -- the scale of `x`
  set N := max ℓ (nrm x / 2) with hN
  have lN : ℓ ≤ N := le_max_left _ _
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set ρ := a * (N : ℝ) with hρ
  have ρ1 : 1 / 2 ≤ ρ := l3.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast lN) ha.le)
  have ρ0 : 0 < ρ := by linarith
  have Ox : 1 / ρ ^ 2 ≤ 20 * Om a x := by
    have n3 : (nrm x : ℝ) ≤ 3 * N := by exact_mod_cast (by omega : nrm x ≤ 3 * N)
    have k : a * nrm x ≤ 3 * ρ := (mul_le_mul_of_nonneg_left n3 ha.le).trans_eq (by rw [hρ]; ring)
    have := Om_ge a x (r := 36 * ρ ^ 2) (by have : (a * nrm x) ^ 2 ≤ (3 * ρ) ^ 2 := pow_le_pow_left₀ (by positivity) k 2
                                            linarith)
    have q : 1 / (40 * ρ ^ 2) * 2 ≤ 2 / (1 + 36 * ρ ^ 2) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have e : 1 / ρ ^ 2 = 20 * (1 / (40 * ρ ^ 2) * 2) := by field_simp; norm_num
    rw [e]; linarith
  have Oy : ∀ y : Z4, nrm (x - y) ≤ N → Om a y ≤ 2 / ρ ^ 2 := fun y hy => by
    rcases le_total (nrm x / 2) ℓ with k | k
    · have e : N = ℓ := max_eq_left k
      refine (Om_two a y).trans ?_
      rw [le_div_iff₀ (by positivity)]
      have : ρ ≤ 1 := by rw [hρ, e]; exact l2
      nlinarith
    · have e : N = nrm x / 2 := max_eq_right k
      exact Om_le_inv ha y (by omega) (by
        have := le_nrm_sub x y
        omega)
  have near : (J : ℝ) * chiB G₀ N ≤ c₄ * σ * (N : ℝ) ^ 2 := by
    have h := (div_le_iff₀ (by positivity)).1 (C4 ℓ N l1 lN)
    calc _ ≤ (J : ℝ) * (c₄ * (chiB G₀ ℓ / (ℓ : ℝ) ^ 2) * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h J0
      _ = _ := by rw [hσ]; ring
  have O := fun y : Z4 => (pow_pos (Om_pos a y) 3).le
  have fin : ∀ s : Finset Z4, a ^ 2 * J * ∑ y ∈ s, G₀ (x - y) * Om a y ^ 3 ≤ 210000000 * (c₄ * σ) * Om a x := fun s => by
    have e : ∀ y ∈ s, J * (G₀ (x - y) * Om a y ^ 3) ≤ (if nrm (x - y) ≤ N then (2 / ρ ^ 2) ^ 3 * (J * G₀ (x - y)) else 0)
        + 256 * (c₄ * σ) / (N : ℝ) ^ 2 * Om a y ^ 3 := fun y _ => by
      have g := (G0 (x - y)).le
      split_ifs with k
      · have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Om_pos a y).le (Oy y k) 3) (mul_nonneg J0 g)
        have : 0 ≤ 256 * (c₄ * σ) / (N : ℝ) ^ 2 * Om a y ^ 3 := mul_nonneg (by positivity) (O y)
        linarith
      · have k' := (not_le.1 k).le
        have f := far_chi (J := J) G0 C3 C4 l1 (lN.trans k')
        have f2 : 256 * (c₄ * σ) / (nrm (x - y) : ℝ) ^ 2 ≤ 256 * (c₄ * σ) / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ N0.le (by exact_mod_cast k') 2)
        have := mul_le_mul_of_nonneg_right (f.trans f2) (O y)
        linarith
    have c : ∑ y ∈ s.filter (fun y => nrm (x - y) ≤ N), G₀ (x - y) ≤ chiB G₀ N := by
      rw [← sum_image (f := G₀) (g := fun y => x - y) fun _ _ _ _ h => sub_right_injective h]
      refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => (G0 v).le
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
      exact mem_zb.2 (mem_filter.1 hy).2
    have sm : J * ∑ y ∈ s, G₀ (x - y) * Om a y ^ 3 ≤ (2 / ρ ^ 2) ^ 3 * (c₄ * σ * (N : ℝ) ^ 2) + 256 * (c₄ * σ) / (N : ℝ) ^ 2 * ∑ y ∈ s, Om a y ^ 3 := by
      rw [mul_sum]
      refine (sum_le_sum e).trans ?_
      rw [sum_add_distrib, ← sum_filter, ← mul_sum, ← mul_sum, ← mul_sum]
      have k := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left c J0).trans near) (by positivity : 0 ≤ (2 / ρ ^ 2) ^ 3)
      linarith
    have t := sum_Om ha h1 s
    have r4 : 1 ≤ 4 * ρ ^ 2 := by nlinarith
    calc _ = a ^ 2 * (J * ∑ y ∈ s, G₀ (x - y) * Om a y ^ 3) := by ring
      _ ≤ a ^ 2 * ((2 / ρ ^ 2) ^ 3 * (c₄ * σ * (N : ℝ) ^ 2) + 256 * (c₄ * σ) / (N : ℝ) ^ 2 * ∑ y ∈ s, Om a y ^ 3) :=
          mul_le_mul_of_nonneg_left sm (sq_nonneg a)
      _ = 8 * (c₄ * σ) * (1 / ρ ^ 2) * (1 / ρ ^ 2) + 256 * (c₄ * σ) * (1 / ρ ^ 2) * (a ^ 4 * ∑ y ∈ s, Om a y ^ 3) := by
          rw [hρ]; field_simp; norm_num
      _ ≤ 8 * (c₄ * σ) * (1 / ρ ^ 2) * 4 + 256 * (c₄ * σ) * (1 / ρ ^ 2) * 40000 := by
          gcongr
          rw [div_le_iff₀ (by positivity)]; exact r4
      _ = 10240032 * (c₄ * σ) * (1 / ρ ^ 2) := by ring
      _ ≤ 10240032 * (c₄ * σ) * (20 * Om a x) := mul_le_mul_of_nonneg_left Ox (by positivity)
      _ ≤ _ := by have := mul_nonneg cs (Om_pos a x).le; nlinarith
  have up : ENNReal.ofReal (a ^ 2 * J) * HI (flat G₀) a x ≤ ENNReal.ofReal (210000000 * (c₄ * σ) * Om a x) := by
    rw [HI, ← ENNReal.tsum_mul_left, _root_.tsum_eq_iSup_sum]
    refine iSup_le fun s => le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (fin s))
    rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (by positivity) (mul_nonneg (G0 _).le (O y))]
    refine sum_congr rfl fun y _ => ?_
    rw [omw_enn, flat, ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ 2 * (J : ℝ)), ENNReal.ofReal_mul (G0 _).le]
  refine up.trans ?_
  rw [ENNReal.ofReal_mul (by positivity), show 210000000 * (c₄ * σ) = 210000000 * c₄ * σ by ring, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (le_trans (mul_le_mul_right low _) ?_) _
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

end DSTriviality.Current
