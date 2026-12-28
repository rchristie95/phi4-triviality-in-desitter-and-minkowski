import FixedCoupling.RgInf
import FixedCoupling.RgClos3

/-!
Blocks, polymers and regulators on `ℤ⁴`, for Proposition 3 (T7) and Lemma 4 of
`notes/t1_t7_localisation.md`. The definitions are those of `notes/t2_t4_norms.md`, Section 2:

* `inf_bl R b k`: the sites of the blocks at sup distance at most `k` from the block `b`; the blocks have
  side `R`, a natural number (the text: `R = L^j`). `b = inf_bl R b 0`, `b^□ = inf_bl R b 15`,
  `b^(□,1) = inf_bl R b 16`.
* `inf_nb R X k`: the union over the blocks `b` of `X`. `X^□ = inf_nb R X 15`.
* `inf_G` is `G`, `inf_cG κ 𝔥 P l R γ` is `𝒢^(γ) = H^(1/γ) G~^γ`, both with `b^(□,1)`.
* `inf_A ρ α X = A(X)^α`, with `A` the weight `wt grid ρ` of `RgPoly`.
* `inf_N P h R W K = sup ‖K(X)‖_(h,T(φ)) / W(X,φ)` over connected `X` and all fields `φ` on `ℤ⁴`.
* `inf_Inv R K`: `K` is invariant under translations by blocks.

`inf_Reg` collects what the proof of (T7) uses about a pair of regulators; `inf_Reg_G`
(any side) and `inf_Reg_cG` (side at least 2) prove it for the regulators of the text: Steps 2 and 3
of the proof of Proposition 3.
-/

open scoped NNReal ContDiff Topology
open Finset Filter
local notation "ℝ≥0∞" => ENNReal

namespace Rg

/-! ### Blocks -/

/-- The sites of the blocks at sup distance at most `k` from the block `b`. -/
def inf_bl (R : ℕ) (b : sY_Site 4) (k : ℕ) : Finset (sY_Site 4) :=
  Fintype.piFinset fun i => Finset.Ico (R * (b i - k)) (R * (b i + k + 1))

theorem inf_mem_bl {R : ℕ} {b x : sY_Site 4} {k : ℕ} :
    x ∈ inf_bl R b k ↔ ∀ i, R * (b i - k) ≤ x i ∧ x i < R * (b i + k + 1) := by
  simp [inf_bl, Fintype.mem_piFinset]

/-- The definition by the distance of blocks: `up R x` is the block of `x`. -/
theorem inf_mem_bl_up {R : ℕ} (hR : 0 < R) {b x : sY_Site 4} {k : ℕ} :
    x ∈ inf_bl R b k ↔ ∀ i, |up R x i - b i| ≤ k := by
  rw [inf_mem_bl]
  refine forall_congr' fun i => ?_
  have hR' : (0 : ℤ) < R := by exact_mod_cast hR
  rw [abs_le, up, mul_comm, mul_comm (R : ℤ), ← Int.le_ediv_iff_mul_le hR', ← Int.ediv_lt_iff_lt_mul hR']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

/-- The sites of the blocks at distance at most `k` from `X`. -/
def inf_nb (R : ℕ) (X : Finset (sY_Site 4)) (k : ℕ) : Finset (sY_Site 4) :=
  X.biUnion fun b => inf_bl R b k

theorem inf_bl_mono (R : ℕ) (b : sY_Site 4) {k m : ℕ} (hk : k ≤ m) : inf_bl R b k ⊆ inf_bl R b m := by
  intro x hx
  rw [inf_mem_bl] at hx ⊢
  intro i
  have h1 : (k : ℤ) ≤ m := by exact_mod_cast hk
  have h2 := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg R)
  constructor <;> linarith [(hx i).1, (hx i).2]

theorem inf_nb_mono (R : ℕ) (X : Finset (sY_Site 4)) {k m : ℕ} (hk : k ≤ m) :
    inf_nb R X k ⊆ inf_nb R X m := Finset.biUnion_mono fun b _ => inf_bl_mono R b hk

/-- The translation of a polymer by `v` blocks. -/
def inf_tr (v : sY_Site 4) (X : Finset (sY_Site 4)) : Finset (sY_Site 4) :=
  X.map (Equiv.addRight v).toEmbedding

/-- Translation of the sites by `v` blocks. -/
def inf_bv (R : ℕ) (v : sY_Site 4) : sY_Site 4 := fun i => R * v i

theorem inf_mem_bl_tr (R : ℕ) (b v x : sY_Site 4) (k : ℕ) :
    x + inf_bv R v ∈ inf_bl R (b + v) k ↔ x ∈ inf_bl R b k := by
  simp only [inf_mem_bl, inf_bv, Pi.add_apply]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Connected sets stay connected under automorphisms of the graph of blocks. -/
theorem inf_conn_iso (β : grid ≃g grid) {X : Finset (sY_Site 4)} (hX : Conn grid X) :
    Conn grid (X.map β.toEquiv.toEmbedding) := by
  let f : grid.induce (X : Set (sY_Site 4)) →g
      grid.induce ((X.map β.toEquiv.toEmbedding : Finset _) : Set (sY_Site 4)) :=
    { toFun := fun x => ⟨β x.1, by simp⟩
      map_rel' := fun {a b} h => by
        have h1 : grid.Adj a.1 b.1 := h
        exact β.map_adj_iff.2 h1 }
  refine SimpleGraph.Connected.map f ?_ hX
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hy)
  exact ⟨⟨x, hx⟩, rfl⟩

/-- Translation as an automorphism of the graph of blocks. -/
def inf_trIso (v : sY_Site 4) : grid ≃g grid where
  toEquiv := Equiv.addRight v
  map_rel_iff' := by intro a b; simp [grid]

theorem inf_conn_tr (v : sY_Site 4) {X : Finset (sY_Site 4)} (hX : Conn grid X) :
    Conn grid (inf_tr v X) := inf_conn_iso (inf_trIso v) hX

theorem inf_card_tr (v : sY_Site 4) (X : Finset (sY_Site 4)) : (inf_tr v X).card = X.card :=
  Finset.card_map _

/-! ### Regulators -/

/-- Block average of `|φ/h|²`. -/
noncomputable def inf_avg (S : Finset (sY_Site 4)) (h : ℝ) (φ : sY_Site 4 → ℝ) : ℝ :=
  (∑ x ∈ S, (φ x / h) ^ 2) / S.card

/-- `G(X, φ) = ∏_(b ⊂ X) exp ‖φ‖²_(ℓ,Φ(b^(□,1)))`. -/
noncomputable def inf_G (P : ℕ) (l : ℝ) (R : ℕ) (X : Finset (sY_Site 4)) (φ : sY_Site 4 → ℝ) : ℝ :=
  Real.exp (∑ b ∈ X, inf_nrm P l R (inf_van (inf_bl R b 16)) φ ^ 2)

/-- `G~(X, φ)`. -/
noncomputable def inf_Gt (P : ℕ) (l : ℝ) (R : ℕ) (X : Finset (sY_Site 4)) (φ : sY_Site 4 → ℝ) : ℝ :=
  Real.exp (1 / 2 * ∑ b ∈ X, inf_nrm P l R (inf_aff (inf_bl R b 16)) φ ^ 2)

/-- `H(X, φ)`. -/
noncomputable def inf_H (κ 𝔥 : ℝ) (R : ℕ) (X : Finset (sY_Site 4)) (φ : sY_Site 4 → ℝ) : ℝ :=
  Real.exp (-κ * ∑ b ∈ X, inf_avg (inf_bl R b 0) 𝔥 φ)

/-- `𝒢^(γ) = H^(1/γ) G~^γ`. -/
noncomputable def inf_cG (κ 𝔥 : ℝ) (P : ℕ) (l : ℝ) (R : ℕ) (γ : ℝ) (X : Finset (sY_Site 4))
    (φ : sY_Site 4 → ℝ) : ℝ := inf_H κ 𝔥 R X φ ^ (1 / γ) * inf_Gt P l R X φ ^ γ

theorem inf_G_rpow (P : ℕ) (l : ℝ) (R : ℕ) (γ : ℝ) (X : Finset (sY_Site 4)) (φ : sY_Site 4 → ℝ) :
    inf_G P l R X φ ^ γ
      = Real.exp (γ * ∑ b ∈ X, inf_nrm P l R (inf_van (inf_bl R b 16)) φ ^ 2) := by
  rw [inf_G, ← Real.exp_mul, mul_comm]

theorem inf_cG_eq (κ 𝔥 : ℝ) (P : ℕ) (l : ℝ) (R : ℕ) (γ : ℝ) (X : Finset (sY_Site 4))
    (φ : sY_Site 4 → ℝ) : inf_cG κ 𝔥 P l R γ X φ
      = Real.exp (γ / 2 * ∑ b ∈ X, inf_nrm P l R (inf_aff (inf_bl R b 16)) φ ^ 2
        - κ / γ * ∑ b ∈ X, inf_avg (inf_bl R b 0) 𝔥 φ) := by
  rw [inf_cG, inf_H, inf_Gt, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1; ring

theorem inf_avg_nonneg (S : Finset (sY_Site 4)) (h : ℝ) (φ : sY_Site 4 → ℝ) : 0 ≤ inf_avg S h φ := by
  unfold inf_avg; positivity

/-! ### What (T7) uses about the regulators -/

/-- The properties of a pair of regulators that are used in the proof of (T7). -/
structure inf_Reg (R : ℕ) (Reg Reg' : Finset (sY_Site 4) → (sY_Site 4 → ℝ) → ℝ) : Prop where
  pos : ∀ X φ, 0 < Reg X φ
  pos' : ∀ X φ, 0 < Reg' X φ
  dep : ∀ X φ ψ, (∀ x ∈ inf_nb R X 16, φ x = ψ x) → Reg X φ = Reg X ψ
  dep' : ∀ X φ ψ, (∀ x ∈ inf_nb R X 16, φ x = ψ x) → Reg' X φ = Reg' X ψ
  tr' : ∀ v X φ, Reg' (inf_tr v X) φ = Reg' X (inf_sh (inf_bv R v) φ)
  le : ∀ X φ, Reg X φ ≤ Reg' X φ
  ball : ∀ X (ρ : ℝ), ∃ C, ∀ φ, (∀ x ∈ inf_nb R X 16, |φ x| ≤ ρ) → Reg X φ ≤ C
  coer : ∀ X, ∀ ε > 0, ∃ ρ c : ℝ, 0 < c ∧ ∀ φ, Reg X φ ≤ ε * Reg' X φ ∨
    (c ≤ Reg' X φ ∧ ∀ x ∈ inf_nb R X 16, |φ x| ≤ ρ)

section trans

theorem inf_nrm_sh {P : ℕ} {h R : ℝ} {U U' : Submodule ℝ (sY_Site 4 → ℝ)} (w : sY_Site 4)
    (hU : ∀ u, u ∈ U' ↔ inf_sh w u ∈ U) (φ : sY_Site 4 → ℝ) :
    inf_nrm P h R U' φ = inf_nrm P h R U (inf_sh w φ) := by
  unfold inf_nrm
  congr 1; ext A
  constructor
  · rintro ⟨u, hu, hN⟩
    exact ⟨_, (hU u).1 hu, inf_Nm_sh hN w⟩
  · rintro ⟨u, hu, hN⟩
    refine ⟨inf_sh (-w) u, (hU _).2 ?_, ?_⟩
    · convert hu using 1; funext x; simp [inf_sh]
    · convert inf_Nm_sh hN (-w) using 1; funext x; simp [inf_sh]

theorem inf_van_tr (R : ℕ) (b v : sY_Site 4) (k : ℕ) (u : sY_Site 4 → ℝ) :
    u ∈ inf_van (inf_bl R (b + v) k) ↔ inf_sh (inf_bv R v) u ∈ inf_van (inf_bl R b k) := by
  constructor
  · intro h x hx
    exact h _ ((inf_mem_bl_tr R b v x k).2 hx)
  · intro h x hx
    have := h (x - inf_bv R v) ((inf_mem_bl_tr R b v _ k).1 (by simpa using hx))
    simpa [inf_sh] using this

theorem inf_aff_tr (R : ℕ) (b v : sY_Site 4) (k : ℕ) (u : sY_Site 4 → ℝ) :
    u ∈ inf_aff (inf_bl R (b + v) k) ↔ inf_sh (inf_bv R v) u ∈ inf_aff (inf_bl R b k) := by
  constructor
  · rintro ⟨α, β, h⟩
    refine ⟨α + ∑ i, β i * (inf_bv R v i : ℝ), β, fun x hx => ?_⟩
    have := h _ ((inf_mem_bl_tr R b v x k).2 hx)
    simp only [inf_sh, this, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]; ring
  · rintro ⟨α, β, h⟩
    refine ⟨α - ∑ i, β i * (inf_bv R v i : ℝ), β, fun x hx => ?_⟩
    have := h (x - inf_bv R v) ((inf_mem_bl_tr R b v _ k).1 (by simpa using hx))
    simp only [inf_sh, sub_add_cancel, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      at this
    rw [this]; ring

theorem inf_sum_tr (v : sY_Site 4) (X : Finset (sY_Site 4)) (f : sY_Site 4 → ℝ) :
    ∑ b ∈ inf_tr v X, f b = ∑ b ∈ X, f (b + v) := Finset.sum_map _ _ _

theorem inf_nrm_van_tr (P : ℕ) (l : ℝ) (R : ℕ) (b v : sY_Site 4) (φ : sY_Site 4 → ℝ) :
    inf_nrm P l R (inf_van (inf_bl R (b + v) 16)) φ
      = inf_nrm P l R (inf_van (inf_bl R b 16)) (inf_sh (inf_bv R v) φ) :=
  inf_nrm_sh (inf_bv R v) (inf_van_tr R b v 16) φ

theorem inf_nrm_aff_tr (P : ℕ) (l : ℝ) (R : ℕ) (b v : sY_Site 4) (φ : sY_Site 4 → ℝ) :
    inf_nrm P l R (inf_aff (inf_bl R (b + v) 16)) φ
      = inf_nrm P l R (inf_aff (inf_bl R b 16)) (inf_sh (inf_bv R v) φ) :=
  inf_nrm_sh (inf_bv R v) (inf_aff_tr R b v 16) φ

theorem inf_G_tr (P : ℕ) (l : ℝ) (R : ℕ) (v : sY_Site 4) (X : Finset (sY_Site 4))
    (φ : sY_Site 4 → ℝ) : inf_G P l R (inf_tr v X) φ = inf_G P l R X (inf_sh (inf_bv R v) φ) := by
  rw [inf_G, inf_G, inf_sum_tr]
  simp only [inf_nrm_van_tr]

theorem inf_avg_tr (R : ℕ) (b v : sY_Site 4) (h : ℝ) (φ : sY_Site 4 → ℝ) :
    inf_avg (inf_bl R (b + v) 0) h φ = inf_avg (inf_bl R b 0) h (inf_sh (inf_bv R v) φ) := by
  have h1 : inf_bl R (b + v) 0 = (inf_bl R b 0).map (Equiv.addRight (inf_bv R v)).toEmbedding := by
    ext x
    rw [Finset.mem_map_equiv, ← inf_mem_bl_tr R b v]
    simp [Equiv.addRight]
  rw [inf_avg, h1, Finset.sum_map, Finset.card_map]; rfl

theorem inf_cG_tr (κ 𝔥 : ℝ) (P : ℕ) (l : ℝ) (R : ℕ) (γ : ℝ) (v : sY_Site 4) (X : Finset (sY_Site 4))
    (φ : sY_Site 4 → ℝ) :
    inf_cG κ 𝔥 P l R γ (inf_tr v X) φ = inf_cG κ 𝔥 P l R γ X (inf_sh (inf_bv R v) φ) := by
  rw [inf_cG_eq, inf_cG_eq, inf_sum_tr, inf_sum_tr]
  simp only [inf_nrm_aff_tr, inf_avg_tr]

end trans

section coer
variable {P : ℕ} {l 𝔥 κ : ℝ} {R : ℕ}

theorem inf_bl_sub_nb {X : Finset (sY_Site 4)} {b : sY_Site 4} (hb : b ∈ X) (k : ℕ) :
    inf_bl R b k ⊆ inf_nb R X k := Finset.subset_biUnion_of_mem (fun b => inf_bl R b k) hb

theorem inf_G_dep (X : Finset (sY_Site 4)) (φ ψ : sY_Site 4 → ℝ)
    (h : ∀ x ∈ inf_nb R X 16, φ x = ψ x) : inf_G P l R X φ = inf_G P l R X ψ := by
  rw [inf_G, inf_G]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [inf_nrm_congr le_rfl fun x hx => h x (inf_bl_sub_nb hb 16 hx)]

theorem inf_cG_dep (γ : ℝ) (X : Finset (sY_Site 4)) (φ ψ : sY_Site 4 → ℝ)
    (h : ∀ x ∈ inf_nb R X 16, φ x = ψ x) : inf_cG κ 𝔥 P l R γ X φ = inf_cG κ 𝔥 P l R γ X ψ := by
  rw [inf_cG_eq, inf_cG_eq]
  congr 3
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [inf_nrm_congr (inf_van_le_aff _) fun x hx => h x (inf_bl_sub_nb hb 16 hx)]
  · refine Finset.sum_congr rfl fun b hb => ?_
    unfold inf_avg
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [h x (inf_bl_sub_nb hb 16 (inf_bl_mono R b (Nat.zero_le _) hx))]

/-- Regulators are bounded on bounded sets. -/
theorem inf_nrm_ball' (hl : 0 < l) {X : Finset (sY_Site 4)} {b : sY_Site 4} (hb : b ∈ X)
    {U : Submodule ℝ (sY_Site 4 → ℝ)} (hU : inf_van (inf_bl R b 16) ≤ U) {ρ : ℝ} {φ : sY_Site 4 → ℝ}
    (h : ∀ x ∈ inf_nb R X 16, |φ x| ≤ ρ) :
    inf_nrm P l R U φ ^ 2 ≤ ((1 + 2 * R) ^ P / l * max ρ 0) ^ 2 := by
  have h0 := inf_nrm_nonneg (P := P) (R := R) (U := U) hl φ
  gcongr
  exact inf_nrm_ball P hl (Nat.cast_nonneg R) hU (le_max_right _ _) fun x hx =>
    (h x (inf_bl_sub_nb hb 16 hx)).trans (le_max_left _ _)

theorem inf_Reg_G (hl : 0 < l) {γ γ' : ℝ} (hγ : 0 < γ) (hγ' : γ < γ') :
    inf_Reg R (fun X φ => inf_G P l R X φ ^ γ) (fun X φ => inf_G P l R X φ ^ γ') where
  pos X φ := by rw [inf_G_rpow]; exact Real.exp_pos _
  pos' X φ := by rw [inf_G_rpow]; exact Real.exp_pos _
  dep X φ ψ h := by simp only [inf_G_dep X φ ψ h]
  dep' X φ ψ h := by simp only [inf_G_dep X φ ψ h]
  tr' v X φ := by simp only [inf_G_tr]
  le X φ := by
    simp only [inf_G_rpow]
    have : 0 ≤ ∑ b ∈ X, inf_nrm P l R (inf_van (inf_bl R b 16)) φ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    gcongr
  ball X ρ := by
    refine ⟨Real.exp (γ * ∑ _b ∈ X, ((1 + 2 * R) ^ P / l * max ρ 0) ^ 2), fun φ hφ => ?_⟩
    rw [inf_G_rpow]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun b hb => inf_nrm_ball' hl hb le_rfl hφ) hγ.le)
  coer X ε hε := by
    set r := max (-Real.log ε / (γ' - γ)) 0 with hr
    have hd : 0 < γ' - γ := by linarith
    refine ⟨l * Real.sqrt r, 1, one_pos, fun φ => ?_⟩
    simp only [inf_G_rpow]
    set S := ∑ b ∈ X, inf_nrm P l R (inf_van (inf_bl R b 16)) φ ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hγ0 : 0 < γ' := hγ.trans hγ'
    by_cases h : r ≤ S
    · left
      have h1 : -Real.log ε ≤ S * (γ' - γ) := (div_le_iff₀ hd).1 ((le_max_left _ _).trans h)
      calc Real.exp (γ * S) ≤ Real.exp (Real.log ε + γ' * S) := Real.exp_le_exp.2 (by linarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log hε]
    · right
      push Not at h
      refine ⟨Real.one_le_exp (by positivity), fun x hx => ?_⟩
      obtain ⟨b, hb, hx⟩ := Finset.mem_biUnion.1 hx
      refine (inf_abs_le_van (P := P) hl (Nat.cast_nonneg R) φ hx).trans ?_
      gcongr
      refine Real.le_sqrt_of_sq_le ?_
      exact (Finset.single_le_sum (f := fun b => inf_nrm P l R (inf_van (inf_bl R b 16)) φ ^ 2)
        (fun _ _ => sq_nonneg _) hb).trans h.le

theorem inf_abs_le_avg {S : Finset (sY_Site 4)} {h : ℝ} (hh : 0 < h) {φ : sY_Site 4 → ℝ}
    {r : ℝ} (hr : inf_avg S h φ ≤ r) {x : sY_Site 4} (hx : x ∈ S) :
    |φ x| ≤ h * Real.sqrt (r * S.card) := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
  rw [inf_avg, div_le_iff₀ hc] at hr
  have h1 : (φ x / h) ^ 2 ≤ r * S.card :=
    (Finset.single_le_sum (f := fun x => (φ x / h) ^ 2) (fun _ _ => sq_nonneg _) hx).trans hr
  have h2 := Real.abs_le_sqrt h1
  rwa [abs_div, abs_of_pos hh, div_le_iff₀' hh] at h2

/-- A qualitative form of the Sobolev bound (Lemma 5 of `t2_t4_norms.md`) for blocks of side at
least 2: the average over `b` and the seminorm modulo affine functions bound the field on `b^(□,1)`. -/
theorem inf_sob (hl : 0 < l) (h𝔥 : 0 < 𝔥) (P : ℕ) (hR : 2 ≤ R) (b : sY_Site 4) (r : ℝ) :
    ∃ K, ∀ φ : sY_Site 4 → ℝ, inf_avg (inf_bl R b 0) 𝔥 φ ≤ r →
      inf_nrm P l R (inf_aff (inf_bl R b 16)) φ ≤ r → ∀ x ∈ inf_bl R b 16, |φ x| ≤ K := by
  set S := inf_bl R b 0 with hSdef
  set Y := inf_bl R b 16 with hYdef
  have hSY : S ⊆ Y := inf_bl_mono R b (Nat.zero_le _)
  have hR' : (2 : ℤ) ≤ R := by exact_mod_cast hR
  set x₀ : sY_Site 4 := inf_bv R b with hx₀d
  have hx₀ : x₀ ∈ S := by
    rw [hSdef, inf_mem_bl]; intro i; simp only [hx₀d, inf_bv]
    constructor <;> push_cast <;> linarith
  have hyS : ∀ i, x₀ + sY_e i ∈ S := by
    intro i
    rw [hSdef, inf_mem_bl]; intro k
    simp only [hx₀d, inf_bv, sY_e, Pi.add_apply, Pi.single_apply]
    split_ifs <;> constructor <;> push_cast <;> linarith
  set K₁ := 𝔥 * Real.sqrt (r * S.card) + l * (r + 1) with hK₁
  set D := ∑ x ∈ Y, ∑ i, |(x i : ℝ) - x₀ i| with hD
  refine ⟨l * (r + 1) + K₁ + 2 * K₁ * D, fun φ h1 h2 x hx => ?_⟩
  obtain ⟨u, ⟨α, B, hu⟩, hup⟩ := inf_nrm_lt (P := P) hl (Nat.cast_nonneg R) (inf_van_le_aff Y)
    (show _ < r + 1 from lt_of_le_of_lt h2 (by linarith))
  have h3 : ∀ x, |φ x + u x| ≤ l * (r + 1) := fun x => sY_nm_zero hup x
  have h4 : ∀ x ∈ S, |u x| ≤ K₁ := by
    intro x hx
    have := inf_abs_le_avg h𝔥 h1 hx
    calc |u x| = |(φ x + u x) - φ x| := by congr 1; ring
      _ ≤ |φ x + u x| + |φ x| := abs_sub _ _
      _ ≤ K₁ := by have := h3 x; linarith
  have h5 : ∀ i, |B i| ≤ 2 * K₁ := by
    intro i
    have h6 : u (x₀ + sY_e i) - u x₀ = B i := by
      rw [hu _ (hSY (hyS i)), hu _ (hSY hx₀)]
      simp [sY_e, Pi.single_apply, mul_add, Finset.sum_add_distrib]
    rw [← h6]
    exact (abs_sub _ _).trans (by have := h4 _ (hyS i); have := h4 _ hx₀; linarith)
  have hK₁0 : 0 ≤ K₁ := (abs_nonneg _).trans (h4 x₀ hx₀)
  have h7 : |u x| ≤ K₁ + 2 * K₁ * D := by
    have h8 : u x = u x₀ + ∑ i, B i * ((x i : ℝ) - x₀ i) := by
      rw [hu _ hx, hu _ (hSY hx₀)]
      simp [mul_sub, Finset.sum_sub_distrib]
    have h9 : ∑ i, |(x i : ℝ) - x₀ i| ≤ D :=
      Finset.single_le_sum (f := fun x : sY_Site 4 => ∑ i, |(x i : ℝ) - x₀ i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hx
    rw [h8]
    refine (abs_add_le _ _).trans (add_le_add (h4 _ hx₀) ?_)
    calc |∑ i, B i * ((x i : ℝ) - x₀ i)| ≤ ∑ i, |B i * ((x i : ℝ) - x₀ i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, 2 * K₁ * |(x i : ℝ) - x₀ i| :=
          Finset.sum_le_sum fun i _ => by rw [abs_mul]; gcongr; exact h5 i
      _ = 2 * K₁ * ∑ i, |(x i : ℝ) - x₀ i| := by rw [Finset.mul_sum]
      _ ≤ _ := by gcongr
  calc |φ x| = |(φ x + u x) - u x| := by congr 1; ring
    _ ≤ |φ x + u x| + |u x| := abs_sub _ _
    _ ≤ _ := by have := h3 x; linarith

theorem inf_cG_ball (hl : 0 < l) (hκ : 0 < κ) {γ : ℝ} (hγ : 0 < γ) (X : Finset (sY_Site 4)) (ρ : ℝ) :
    ∃ C, ∀ φ, (∀ x ∈ inf_nb R X 16, |φ x| ≤ ρ) → inf_cG κ 𝔥 P l R γ X φ ≤ C := by
  refine ⟨Real.exp (γ / 2 * ∑ _b ∈ X, ((1 + 2 * R) ^ P / l * max ρ 0) ^ 2), fun φ hφ => ?_⟩
  rw [inf_cG_eq]
  refine Real.exp_le_exp.2 ((sub_le_self _ ?_).trans ?_)
  · have : 0 ≤ ∑ b ∈ X, inf_avg (inf_bl R b 0) 𝔥 φ := Finset.sum_nonneg fun _ _ => inf_avg_nonneg _ _ _
    positivity
  · exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun b hb => inf_nrm_ball' hl hb (inf_van_le_aff _) hφ) (by positivity)

theorem inf_Reg_cG (hl : 0 < l) (h𝔥 : 0 < 𝔥) (hκ : 0 < κ) (hR : 2 ≤ R) {γ γ' : ℝ} (hγ : 0 < γ)
    (hγ' : γ < γ') : inf_Reg R (inf_cG κ 𝔥 P l R γ) (inf_cG κ 𝔥 P l R γ') where
  pos X φ := by rw [inf_cG_eq]; exact Real.exp_pos _
  pos' X φ := by rw [inf_cG_eq]; exact Real.exp_pos _
  dep X φ ψ h := inf_cG_dep γ X φ ψ h
  dep' X φ ψ h := inf_cG_dep γ' X φ ψ h
  tr' v X φ := inf_cG_tr κ 𝔥 P l R γ' v X φ
  le X φ := by
    rw [inf_cG_eq, inf_cG_eq]
    have h1 : 0 ≤ ∑ b ∈ X, inf_nrm P l R (inf_aff (inf_bl R b 16)) φ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ b ∈ X, inf_avg (inf_bl R b 0) 𝔥 φ :=
      Finset.sum_nonneg fun _ _ => inf_avg_nonneg _ _ _
    gcongr
  ball X ρ := inf_cG_ball hl hκ hγ X ρ
  coer X ε hε := by
    have hγ0' : 0 < γ' := hγ.trans hγ'
    set m := min ((γ' - γ) / 2) (κ / γ - κ / γ') with hm
    have hm0 : 0 < m := by
      refine lt_min (by linarith) (sub_pos.2 ?_)
      gcongr
    set r := max (-Real.log ε / m) 1 with hr
    have hr1 : 1 ≤ r := le_max_right _ _
    choose K hK using fun b => inf_sob hl h𝔥 P hR b r
    refine ⟨∑ b ∈ X, max (K b) 0, Real.exp (-(κ / γ' * r)), Real.exp_pos _, fun φ => ?_⟩
    simp only [inf_cG_eq]
    set S := ∑ b ∈ X, inf_nrm P l R (inf_aff (inf_bl R b 16)) φ ^ 2 with hS
    set T := ∑ b ∈ X, inf_avg (inf_bl R b 0) 𝔥 φ with hT
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => inf_avg_nonneg _ _ _
    by_cases h : r ≤ S + T
    · left
      have h1 : -Real.log ε ≤ (S + T) * m := (div_le_iff₀ hm0).1 ((le_max_left _ _).trans h)
      have h2 : S * m ≤ S * ((γ' - γ) / 2) := by gcongr; exact min_le_left _ _
      have h3 : T * m ≤ T * (κ / γ - κ / γ') := by gcongr; exact min_le_right _ _
      calc _ ≤ Real.exp (Real.log ε + (γ' / 2 * S - κ / γ' * T)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log hε]
    · right
      push Not at h
      constructor
      · refine Real.exp_le_exp.2 ?_
        have h1 : κ / γ' * T ≤ κ / γ' * r := by gcongr; linarith
        have h2 : 0 ≤ γ' / 2 * S := by positivity
        linarith
      · intro x hx
        obtain ⟨b, hb, hx⟩ := Finset.mem_biUnion.1 hx
        have h1 : inf_avg (inf_bl R b 0) 𝔥 φ ≤ r :=
          (Finset.single_le_sum (f := fun b => inf_avg (inf_bl R b 0) 𝔥 φ)
            (fun _ _ => inf_avg_nonneg _ _ _) hb).trans (by linarith)
        have h2 : inf_nrm P l R (inf_aff (inf_bl R b 16)) φ ^ 2 ≤ r :=
          (Finset.single_le_sum (f := fun b => inf_nrm P l R (inf_aff (inf_bl R b 16)) φ ^ 2)
            (fun _ _ => sq_nonneg _) hb).trans (by linarith)
        have h3 : inf_nrm P l R (inf_aff (inf_bl R b 16)) φ ≤ r := by
          by_contra h4
          push Not at h4
          nlinarith
        exact (hK b φ h1 h3 x hx).trans ((le_max_left _ _).trans
          (Finset.single_le_sum (f := fun b => max (K b) 0) (fun _ _ => le_max_right _ _) hb))

end coer

end Rg
