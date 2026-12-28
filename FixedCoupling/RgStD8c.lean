import FixedCoupling.RgStD8b
/-!
# Package 4, part 13: 4k
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

section
variable {E : st_Env}
theorem stD_Rp_nonneg (s : Bool) (γ : ℝ) (X : Finset E.Bp) (φ : E.Fld) : 0 ≤ E.Rp s γ X φ := by
  cases s
  · exact Real.rpow_nonneg (by show 0 ≤ st_RG E.q X φ; rw [st_RG]; exact (Real.exp_pos _).le) _
  · rw [stD_Rp_true]; exact prod_nonneg fun _ _ => (Real.exp_pos _).le
/-- `𝔥₊² L^{2(j+1)} ≤ 2 g^{-1/2}`. -/
theorem stD_hR (hE : E.Ok) : ((E.Hp true : ℝ) * (E.L:ℝ) ^ (E.j + 1)) ^ 2 ≤ 2 * E.g ^ (-1 / 2 : ℝ) := by
  have hg := hE.g0
  have hgp := stD_gp hE
  have h0 := hE.k0
  have hL : (0:ℝ) < E.L := by exact_mod_cast NeZero.pos E.L
  have e2 : (E.Hp true : ℝ) = E.q.k₀ * E.gp ^ (-1 / 4 : ℝ) * ((E.L:ℝ) ^ (E.j + 1))⁻¹ := by
    show (st_h E.q.k₀ E.L (E.j + 1) E.gp : ℝ) = _
    rw [st_h, Real.coe_toNNReal _ (by positivity)]
  have e3 : (E.Hp true : ℝ) * (E.L:ℝ) ^ (E.j + 1) = E.q.k₀ * E.gp ^ (-1 / 4 : ℝ) := by rw [e2]; field_simp
  have e4 : (E.gp ^ (-1 / 4 : ℝ)) ^ 2 = E.gp ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hgp.le]; norm_num
  have e5 : E.gp ^ (-1 / 2 : ℝ) ≤ (E.g / 2) ^ (-1 / 2 : ℝ) := Real.rpow_le_rpow_of_nonpos (by linarith) hE.gp0 (by norm_num)
  have e6 : (E.g / 2) ^ (-1 / 2 : ℝ) ≤ 2 * E.g ^ (-1 / 2 : ℝ) := by
    rw [show E.g / 2 = 2⁻¹ * E.g by ring, Real.mul_rpow (by norm_num) hg.le]
    gcongr
    rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    calc (2:ℝ) ^ (-(-1 / 2) : ℝ) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  rw [e3, mul_pow, e4]
  calc _ ≤ 1 * E.gp ^ (-1 / 2 : ℝ) := by gcongr; exact pow_le_one₀ h0.le hE.k1
    _ ≤ _ := by linarith

/-- The size of `γ N`. -/
theorem stD_gN_le (hE : E.Ok) {γ : ℂ} (hγ : ‖γ‖ ≤ E.c * E.g ^ 2) (s : Bool) :
    E.nvp s (st_gN γ) ≤ if s then 2 * E.c * E.g ^ (3 / 2 : ℝ) else E.q.l₀ ^ 2 * E.c * E.g ^ 2 := by
  have hg := hE.g0
  have hc := hE.c1
  refine (stD_nV_gN (NNReal.coe_nonneg _) γ).trans ?_
  cases s
  · rw [(stD_l0 hE).2.2.2.2]; simp only [Bool.false_eq_true, ite_false]
    calc _ ≤ (E.q.l₀:ℝ) ^ 2 * (E.c * E.g ^ 2) := by gcongr
      _ = _ := by ring
  · simp only [ite_true]
    have e : E.g ^ (3 / 2 : ℝ) = E.g ^ (-1 / 2 : ℝ) * E.g ^ 2 := by rw [← Real.rpow_natCast E.g 2, ← Real.rpow_add hg]; norm_num
    calc _ ≤ 2 * E.g ^ (-1 / 2 : ℝ) * (E.c * E.g ^ 2) := by gcongr; exact stD_hR hE
      _ = _ := by rw [e]; ring

/-- `W[U] - W[V₊]` as three bilinear terms. -/
theorem stD_W_diff (h1g : Spec1g) (h1k : Spec1k) (hE : E.Ok) {w : st_Cov E.L E.N} (hw : w.PosSemidef) (γ : ℂ) (U : E.Pot) (x) :
    st_Wb w U U x - st_Wb w (U - st_cst U - st_gN γ) (U - st_cst U - st_gN γ) x =
      st_Wb w (U - st_cst U - st_gN γ) (st_gN γ) x + st_Wb w (st_gN γ) (U - st_cst U - st_gN γ) x + st_Wb w (st_gN γ) (st_gN γ) x := by
  set V := U - st_cst U - st_gN γ with hV
  have hd : st_drop U = st_drop ((1:ℂ) • V + st_gN γ) := by
    funext x S; simp only [st_drop]; split_ifs with h
    · rfl
    · simp [hV, st_cst, h]
  have e1 : st_Wb w U U x = st_Wb w ((1:ℂ) • V + st_gN γ) ((1:ℂ) • V + st_gN γ) x := by
    rw [← h1k E hE w hw U U x, hd, h1k E hE w hw]
  have L1 := (h1g E hE w w hw hw 1 V (st_gN γ) ((1:ℂ) • V + st_gN γ)).1
  have L2 := (h1g E hE w w hw hw 1 V (st_gN γ) V).2.1
  have L3 := (h1g E hE w w hw hw 1 V (st_gN γ) (st_gN γ)).2.1
  rw [e1, L1, L2, L3]
  simp only [Pi.add_apply, one_smul]; abel

set_option maxHeartbeats 800000 in
theorem st_4k (h1g : Spec1g) (h1k : Spec1k) (h2a : Spec2a) (h2e : Spec2e) (h2f : Spec2f) : Spec4k := by
  refine st_lvl1_mono (fun P Nc k₀ κ L l₀ Cp c C => 1 + stD_C4 6 P k₀ κ * (C * (72 * (l₀ / k₀) ^ 2 * |c| + 5 * l₀ ^ 2 * c ^ 2 + l₀ ^ 4 * c ^ 2)))
    (fun P Nc k₀ κ L l₀ Cp c C hC => by
      have := stD_C4_one 6 P k₀ κ
      have : 0 ≤ stD_C4 6 P k₀ κ * (C * (72 * (l₀ / k₀) ^ 2 * |c| + 5 * l₀ ^ 2 * c ^ 2 + l₀ ^ 4 * c ^ 2)) := by positivity
      linarith) ?_
    (stD_lvl11 (fun C q L _ c _ _ B => 2 * stD_KS q (c * (1 + B)) + ((stD_e8 q.P)⁻¹ + 64) + 2 * |c|) h2f)
  rintro E hE C hC ⟨h2, hK⟩ γ A hA B s
  have hg := hE.g0
  have hg1 := hE.g1
  have hc := hE.c1
  have hBB := hE.B1
  have hk := hE.k0
  rw [abs_of_nonneg (by linarith : 0 ≤ E.c)] at hK ⊢
  have hcB : 0 ≤ E.c * (1 + E.B) := by positivity
  have g0 : 0 ≤ E.g ^ (1 / 100 : ℝ) := by positivity
  have e8 := inv_pos.2 (stD_e8_pos E.q.P)
  have K0 := stD_KS_one hcB hE.k0
  obtain ⟨gp1, hKS⟩ := stD_gp_K hE K0 ((mul_le_mul_of_nonneg_right (by linarith) g0).trans hK)
  have S := stD_sclp hE gp1
  obtain ⟨p1, p2, p3, p4, p5, -, -⟩ := h2a E hE
  have hw : (E.w + E.Γ).PosSemidef := p2.add p1
  set V := E.fV γ A with hV
  have hVU : V = E.fU A - st_cst (E.fU A) - st_gN γ := rfl
  have nn : ∀ X : E.Pot, 0 ≤ E.nvp s X := fun X => stD_nV_nonneg _ _ _
  have hN := stD_gN_le hE hA.γ s
  set n := E.nvp s (st_gN γ) with hn
  set v := E.nvp s V with hv
  have hn0 : 0 ≤ n := nn _
  have hv0 : 0 ≤ v := nn _
  -- the bound of the difference
  set t := if s then E.g ^ (3 / 2 : ℝ) else (1 + E.B) * E.g ^ 3 with ht
  have ht0 : 0 ≤ t := by rw [ht]; split_ifs <;> positivity
  set c1 := 72 * ((E.q.l₀:ℝ) / E.q.k₀) ^ 2 * E.c + 5 * E.q.l₀ ^ 2 * E.c ^ 2 + E.q.l₀ ^ 4 * E.c ^ 2 with hc1
  have hc10 : 0 ≤ c1 := by positivity
  have size : E.ra s * (2 * v * n + n * n) ≤ c1 * t := by
    cases s
    · rw [stD_ra_false hE, one_mul]
      simp only [Bool.false_eq_true, ite_false] at hN ht
      have hv1 : v ≤ E.c * ((1 + E.B) * (2 * E.g)) := hA.v.nrm.trans (by gcongr; exact hE.gp1)
      have g4 : E.g ^ 4 ≤ (1 + E.B) * E.g ^ 3 := by
        calc E.g ^ 4 = E.g * E.g ^ 3 := by ring
          _ ≤ (1 + E.B) * E.g ^ 3 := by gcongr; linarith
      have z : 0 ≤ (E.q.l₀:ℝ) ^ 4 * E.c ^ 2 := by positivity
      calc 2 * v * n + n * n ≤ 2 * (E.c * ((1 + E.B) * (2 * E.g))) * (E.q.l₀ ^ 2 * E.c * E.g ^ 2) + (E.q.l₀ ^ 2 * E.c * E.g ^ 2) * (E.q.l₀ ^ 2 * E.c * E.g ^ 2) := by gcongr
        _ = 4 * E.q.l₀ ^ 2 * E.c ^ 2 * ((1 + E.B) * E.g ^ 3) + E.q.l₀ ^ 4 * E.c ^ 2 * E.g ^ 4 := by ring
        _ ≤ 4 * E.q.l₀ ^ 2 * E.c ^ 2 * ((1 + E.B) * E.g ^ 3) + E.q.l₀ ^ 4 * E.c ^ 2 * ((1 + E.B) * E.g ^ 3) := by gcongr
        _ ≤ c1 * t := by
          rw [ht, hc1]
          have : 0 ≤ (72 * ((E.q.l₀:ℝ) / E.q.k₀) ^ 2 * E.c + E.q.l₀ ^ 2 * E.c ^ 2) * ((1 + E.B) * E.g ^ 3) := by positivity
          linarith
    · simp only [ite_true] at hN ht
      have hlk : (E.q.l₀:ℝ) / E.q.k₀ ≤ stD_KS E.q (E.c * (1 + E.B)) := by
        unfold stD_KS
        have e8 := stD_e8_pos E.q.P
        have : 0 ≤ 144 * (E.c * (1 + E.B)) / stD_e8 E.q.P := by positivity
        have : (0:ℝ) ≤ 20000 * E.q.l₀ ^ 4 := by positivity
        linarith
      obtain ⟨-, -, -, -, p5, -⟩ := stD_h (L := E.L) (i := E.j) hE.k0 hE.k1 (stD_l0 hE).1 hg hg1 hK (by linarith)
      have hr : E.ra true = (E.q.l₀ / E.q.k₀) ^ 2 * E.g ^ (1 / 2 : ℝ) := p5
      have hr1 : E.ra true ≤ (E.q.l₀ / E.q.k₀) ^ 2 := by
        rw [hr]; exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hg.le hg1 (by norm_num))
      have hv1 : v ≤ 16 := stD_nv_T S hcB hKS hA.v
      have hn1 : n ≤ 1 := by
        have := stD_gpow (a := 2 * E.c) (x := 3 / 2) (y := 0) hg hg1 hK (by linarith) (by norm_num)
        rw [Real.rpow_zero] at this
        exact hN.trans this
      calc _ ≤ (E.q.l₀ / E.q.k₀) ^ 2 * (2 * 16 * n + 1 * n) := by gcongr
        _ = (E.q.l₀ / E.q.k₀) ^ 2 * 33 * n := by ring
        _ ≤ (E.q.l₀ / E.q.k₀) ^ 2 * 33 * (2 * E.c * E.g ^ (3 / 2 : ℝ)) := by gcongr
        _ ≤ _ := by
          rw [ht, hc1]
          have : 0 ≤ (6 * ((E.q.l₀:ℝ) / E.q.k₀) ^ 2 * E.c + 5 * E.q.l₀ ^ 2 * E.c ^ 2 + E.q.l₀ ^ 4 * E.c ^ 2) * E.g ^ (3 / 2 : ℝ) := by positivity
          linarith
  have sW : ∀ A A' : E.Pot, ContDiff ℝ ∞ (∑ x ∈ st_bl B, st_Wb (E.w + E.Γ) A A' x) := fun A A' => by
    rw [show (∑ x ∈ st_bl B, st_Wb (E.w + E.Γ) A A' x) = fun ψ => ∑ x ∈ st_bl B, st_Wb (E.w + E.Γ) A A' x ψ by funext ψ; rw [Finset.sum_apply]]
    exact ContDiff.sum fun x _ => (h2e E hE A A' x).2.2.2.smooth
  set M := st_gN (L := E.L) (N := E.N) γ with hM
  set H : E.Fn := fun φ => (∑ x ∈ st_bl B, st_Wb (E.w + E.Γ) V M x) φ + (∑ x ∈ st_bl B, st_Wb (E.w + E.Γ) M V x) φ + (∑ x ∈ st_bl B, st_Wb (E.w + E.Γ) M M x) φ with hH
  have eq : E.fD γ A B = fun φ => Complex.exp (-st_Vb V B φ) * H φ := by
    funext φ
    have h3 : ∀ x, st_Wb (E.w + E.Γ) (E.fU A) (E.fU A) x φ - st_Wb (E.w + E.Γ) V V x φ =
        st_Wb (E.w + E.Γ) V M x φ + st_Wb (E.w + E.Γ) M V x φ + st_Wb (E.w + E.Γ) M M x φ := fun x =>
      congrFun (stD_W_diff h1g h1k hE hw γ (E.fU A) x) φ
    show Complex.exp (-st_Vb V B φ) * _ = _
    congr 1
    simp only [hH, st_WB, Finset.sum_apply, st_W]
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => h3 x
  have sH : ContDiff ℝ ∞ H := ((sW V M).add (sW M V)).add (sW M M)
  refine stD_Bdp_of fun φ => ?_
  set Q := 1 + E.php s (st_nb 15 B) φ with hQ
  have hQ1 : 1 ≤ Q := le_add_of_nonneg_right (apply_nonneg _ _)
  have hr0 : 0 ≤ E.ra s := sq_nonneg _
  have TH : E.Tp s H φ ≤ ENNReal.ofReal (C * c1 * t * (Q ^ 6 * Real.exp (E.g ^ (1 / 50 : ℝ) * Q ^ 2))) := by
    have b := fun A A' => (h2 s A A' φ).2.2 B
    refine (norm_T_add_le _ ((sW V M).add (sW M V)) (sW M M) φ).trans ((add_le_add ((norm_T_add_le _ (sW V M) (sW M V) φ).trans (add_le_add (b V M) (b M V))) (b M M)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ex : 1 ≤ Real.exp (E.g ^ (1 / 50 : ℝ) * Q ^ 2) := Real.one_le_exp (by positivity)
    calc _ = C * (E.ra s * (2 * v * n + n * n)) * Q ^ 6 := by ring
      _ ≤ C * (c1 * t) * (Q ^ 6 * Real.exp (E.g ^ (1 / 50 : ℝ) * Q ^ 2)) := by
        refine mul_le_mul (by gcongr) (le_mul_of_one_le_right (by positivity) ex) (by positivity) (by positivity)
      _ = _ := by ring
  have st := stD_stabp hE hK (by linarith) (by linarith) hA.v B s φ 6
  have hc4 := stD_C4_one 6 E.q.P E.q.k₀ E.q.κ
  have R0 := stD_Rp_nonneg s (1 / 2) {B} φ
  rw [eq]
  refine (norm_T_mul_le _ (stD_exp_smooth (stD_VX_smooth V (st_bl B))) sH φ).trans ((mul_le_mul_right TH _).trans ?_)
  rw [ENNReal.ofReal_mul (by positivity), mul_left_comm, mul_comm _ (ENNReal.ofReal (Q ^ 6 * _))]
  refine (mul_le_mul_right st _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = stD_C4 6 E.q.P E.q.k₀ E.q.κ * (C * c1) * (t * E.Rp s (1 / 2) {B} φ) := by ring
    _ ≤ (1 + stD_C4 6 E.q.P E.q.k₀ E.q.κ * (C * c1)) * (t * E.Rp s (1 / 2) {B} φ) := by gcongr; linarith
    _ = _ := by ring
end
end Rg
