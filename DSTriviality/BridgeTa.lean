module

public import DSTriviality.StatementSphereTa
public import DSTriviality.BridgeSphereR3
public import DSTriviality.MassCont
public import DSTriviality.Strict

/-!
# The offset of the site model for laws that change with the spacing

By `Flat.ta_site` the critical coupling of the law with the mass lowered by `t J a²` is at least `J/(1 + δ)` for small `a`, with one `δ` for all laws.  In units with `J = 1` the critical laws with `κ₀ ≤ κ ≤ κ₁` form a
compact set, and the critical coupling is continuous and strictly increasing in the mass.  So lowering the mass by `ε` lowers it by at least a fixed factor (`drop_unif`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
open DSTriviality DSTriviality.Current DSTriviality.Flat DSTriviality.GS

namespace FlatTriviality

/-- **A lower mass lowers the critical coupling by a fixed factor**, for all critical laws between two couplings. -/
theorem drop_unif {ε κ₀ κ₁ : ℝ} (hε : 0 < ε) (h0 : 0 < κ₀) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ κ m : ℝ, κ₀ ≤ κ → κ ≤ κ₁ → (Jc (nphi κ m) : ℝ) = 1 → (Jc (nphi κ (m - ε)) : ℝ) ≤ q := by
  obtain ⟨C, C0, small⟩ := Jc_small
  set S : Set (ℝ × ℝ) := (Set.Icc κ₀ κ₁ ×ˢ Set.Icc (-(C * κ₁)) 8) ∩ (fun p : ℝ × ℝ => (Jc (nphi p.1 p.2) : ℝ)) ⁻¹' {1} with hS
  have sub : Set.Icc κ₀ κ₁ ×ˢ Set.Icc (-(C * κ₁)) 8 ⊆ {p : ℝ × ℝ | 0 < p.1} := fun p hp => h0.trans_le hp.1.1
  have cS : IsCompact S := by
    have k : IsCompact (Set.Icc κ₀ κ₁ ×ˢ Set.Icc (-(C * κ₁)) 8) := isCompact_Icc.prod isCompact_Icc
    exact k.of_isClosed_subset ((Jc_cont.mono sub).preimage_isClosed_of_isClosed k.isClosed isClosed_singleton) Set.inter_subset_left
  have cg : ContinuousOn (fun p : ℝ × ℝ => (Jc (nphi p.1 (p.2 - ε)) : ℝ)) S :=
    Jc_cont.comp (f := fun p : ℝ × ℝ => (p.1, p.2 - ε)) (by fun_prop) fun p hp => (h0.trans_le hp.1.1.1 : 0 < p.1)
  have mem : ∀ κ m : ℝ, κ₀ ≤ κ → κ ≤ κ₁ → (Jc (nphi κ m) : ℝ) = 1 → (κ, m) ∈ S := fun κ m h1 h2 h3 => by
    have k0 := h0.trans_le h1
    refine ⟨⟨⟨h1, h2⟩, ?_, ?_⟩, h3⟩
    · change -(C * κ₁) ≤ m
      have cc := mul_le_mul_of_nonneg_left h2 C0.le
      rcases lt_or_ge m 0 with hm | hm
      · have := small k0 m hm
        rw [h3] at this; linarith
      · have := mul_pos C0 k0; linarith
    · have := Jc_large k0 m
      rw [h3] at this; linarith
  rcases S.eq_empty_or_nonempty with e | ne
  · exact ⟨1 / 2, by norm_num, by norm_num, fun κ m h1 h2 h3 => absurd (mem κ m h1 h2 h3) (by rw [e]; exact Set.notMem_empty _)⟩
  obtain ⟨p, hp, mx⟩ := cS.exists_isMaxOn ne cg
  have p0 : 0 < p.1 := h0.trans_le hp.1.1.1
  rw [isMaxOn_iff] at mx
  refine ⟨Jc (nphi p.1 (p.2 - ε)), ?_, ?_, fun κ m h1 h2 h3 => mx (κ, m) (mem κ m h1 h2 h3)⟩
  · exact_mod_cast Jc_pos (nphi_law p0) (lieb_phi p0 _) (fin_phi p0 _) (bdd_phi p0 _)
  · have e : (Jc (nphi p.1 p.2) : ℝ) = 1 := hp.2
    rw [← e]
    exact_mod_cast Jc_strict p0 (by linarith : p.2 - ε < p.2)

/-- **One bound for all couplings between two positive numbers.** -/
theorem offset_between : OffsetBetween := fun Sig ε κ₀ κ₁ hε h0 => by
  obtain ⟨q, q0, q1, hq⟩ := drop_unif (κ₁ := κ₁) hε h0
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (1 + (δ : ℝ)) * q < 1 := by
    refine ⟨((1 - q) / 2).toNNReal, Real.toNNReal_pos.2 (by linarith), ?_⟩
    rw [Real.coe_toNNReal _ (by linarith)]; nlinarith
  obtain ⟨a₁, a0, a1, H⟩ := ta_site Sig.toNNReal δ0
  refine ⟨a₁, a0, fun l b J a t μ σ ha k0 k1 R => ?_⟩
  by_contra! hc
  have hl := R.lpos
  obtain rfl := (crit_phi_eq hl b J).1 R.crit
  have J0 : (0 : ℝ) < Jc (nphi l (2 * b)) := by exact_mod_cast jpos false hK_site hl
  have T := H hl ha ((key false hK_site R).2 (ha.trans a1))
  set J : ℝ := ((Jc (nphi l (2 * b)) : ℝ≥0) : ℝ) with hJ
  have T' : J ≤ (1 + (δ : ℝ)) * Jc (nphi l (2 * b - t * J * a ^ 2)) := by exact_mod_cast T
  -- units with `J = 1`
  set c := √(1 / J) with hc
  have c0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have c2 : c ^ 2 = 1 / J := Real.sq_sqrt (by positivity)
  have c4 : c ^ 4 * l = l / J ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, c2]; field_simp
  have e1 : (Jc (nphi (l / J ^ 2) (c ^ 2 * (2 * b))) : ℝ) = 1 := by rw [← c4, Jc_dil hl c0, c2, ← hJ]; field_simp
  have e2 : (Jc (nphi (l / J ^ 2) (c ^ 2 * (2 * b - t * J * a ^ 2))) : ℝ) = Jc (nphi l (2 * b - t * J * a ^ 2)) / J := by rw [← c4, Jc_dil hl c0, c2]; field_simp
  have e3 : c ^ 2 * (2 * b - t * J * a ^ 2) = c ^ 2 * (2 * b) - t * a ^ 2 := by rw [c2]; field_simp
  have kp : 0 < l / J ^ 2 := by positivity
  have m1 : (Jc (nphi (l / J ^ 2) (c ^ 2 * (2 * b) - t * a ^ 2)) : ℝ) ≤ Jc (nphi (l / J ^ 2) (c ^ 2 * (2 * b) - ε)) := by exact_mod_cast Jc_mono kp (by linarith)
  have m2 := m1.trans (hq _ _ k0 k1 e1)
  rw [← e3, e2, div_le_iff₀ J0] at m2
  have := mul_le_mul_of_nonneg_left m2 (by positivity : (0 : ℝ) ≤ 1 + δ)
  nlinarith

/-- **Lemma `lem:ta`, site model.** -/
theorem offset_seq : OffsetSeq := fun Sig κ l b J a t μ σ ha hκ hl R => by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨a₀, a0, H⟩ := offset_between Sig (ε / 2) (κ / 2) (2 * κ) (half_pos hε) (half_pos hκ)
  filter_upwards [ha.eventually_le_const a0, hl.eventually_const_le (half_lt_self hκ), hl.eventually_le_const (by linarith : κ < 2 * κ)] with n h1 h2 h3
  have h := H _ _ _ _ _ _ _ h1 h2 h3 (R n)
  have := (R n).reg.offset
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

end FlatTriviality
