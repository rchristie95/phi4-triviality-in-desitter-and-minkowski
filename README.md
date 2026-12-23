# φ⁴ triviality in de Sitter and Minkowski

A Lean 4 formalisation of the triviality of four-dimensional lattice φ⁴ and Ising models: on flat Euclidean space, and, in a restricted range, on the four-sphere, which is Euclidean de Sitter space.

"Trivial" means that every scaling limit is a Gaussian field, so there is no interaction left in the continuum.

> **Status.** The mathematics and the Lean code were written with AI (Claude). A second AI session, which had not written the code, checked it (see [Checking it](#checking-it)). No human expert has reviewed it.

## What is proved

| Setting | Result in Lean | Assumed |
|---|---|---|
| Flat space ℤ⁴, Euclidean | Scaling limits are Gaussian at and below the critical coupling, for Ising spins and for φ⁴ with fixed parameters | Nothing about the models |
| Four-sphere (Euclidean de Sitter) | Scaling limits are Gaussian at the critical coupling, for a small bare offset 0 ≤ t ≤ t₀ | Nothing about the models |
| The same, for larger t | The normalised fourth cumulant tends to zero and scaling limits are Gaussian | **Bounded response (R), and t a → 0** |
| Minkowski space | **Not formalised** | |

### Flat space

This is a version of Theorem 1.2 of Aizenman and Duminil-Copin [ADC]. The theorem and the strategy of the proof are theirs.

Take the nearest-neighbour model on ℤ⁴ with free boundary conditions, with either Ising spins ±1 or real spins with single-site density proportional to exp(−l φ⁴ − ½ μ φ²), for any fixed l > 0 and real μ. Let J_c be its critical coupling, defined as the supremum of all J for which ∑_x ⟨φ_0 φ_x⟩ is finite. Take couplings 0 < J_n ≤ J_c and scales L_n → ∞, and consider the averages

    T_f = Σ_n^(−1/2) ∑_x f(x/L_n) φ_x,    f continuous with compact support,

in the infinite-volume state, where Σ_n is the variance of the sum of the spins in the box of size L_n. Then every limit in law of (T_{f_1}, …, T_{f_k}) is a centred Gaussian vector, and such limits exist along every subsequence.

| | Ising | φ⁴ |
|---|---|---|
| Limits are Gaussian, J_n ≤ J_c | `Flat.ising_near_gaussian` | `Flat.phi_near_gaussian` |
| Limits are not zero | `Flat.ising_near_nonzero` | `Flat.phi_near_nonzero` |
| Limits exist along subsequences | `Flat.ising_near_limits` | `Flat.phi_near_limits` |
| The case J_n = J_c | `Flat.ising_crit_gaussian` | `Flat.phi_crit_gaussian` |

These are statements about the joint law of finitely many averages. A random field on ℝ⁴ is not constructed. "Gaussian" allows variance zero: Lean states it as "every linear combination of the components has a centred normal law, possibly with variance zero". That the limits are not zero is a separate theorem: if g = ∑ c_i f_i ≥ 0 and g ≥ 1 on [−1,1]⁴, then the limit of T_g has variance at least 1.

The theorems are in [NearThm.lean](DSTriviality/NearThm.lean), [NonZero.lean](DSTriviality/NonZero.lean) and [CritThm.lean](DSTriviality/CritThm.lean), in the namespace `DSTriviality`.

**To check the claim, read [Challenge.lean](Challenge.lean).** It states ten theorems with Mathlib only, without the project's own definitions: for Ising and for φ⁴, that every scaling limit is Gaussian, that the limits are not zero, that they exist along subsequences, that infinite-volume states exist, and that the critical coupling is positive and finite. Each `sorry` in that file is a placeholder, not a gap in a proof: the format of the [Palomar registry](https://palomar-registry.org/) asks for a file of statements without proofs. [Solution.lean](Solution.lean) proves all ten, without `sorry`. They are derived from the theorems above in [Bridge.lean](DSTriviality/Bridge.lean) and [Exist.lean](DSTriviality/Exist.lean).

**Differences from the original theorem:**
- *Order of limits.* The original lets the size of the box and L go to infinity together. Here the infinite-volume state comes first, and then L_n → ∞.
- *Parameters.* The original lets the parameters of the model change along the sequence. Here J_n may change, up to J_c, but l and μ stay fixed. Changing l and μ is covered only by the conditional theorem `Flat.phi_gaussian`.
- *Critical coupling.* The original defines it by the correlation length, and here it is defined by the finite sum above. The two agree by standard arguments, which are not in Lean.
- *Rate.* The original bounds the fourth cumulant with a power of log L. The theorems here are about limits only.
- *Correlation length.* No relation between L_n and the correlation length is needed here.

The step to a quantum field theory on Minkowski space is not formalised.

### The four-sphere

The sphere is put on the lattice in stereographic coordinates, with lattice spacing a → 0. A local term of bare strength t ≥ 0 lowers the mass from its conformally coupled value, M² = 2H². The results here are at the critical coupling J_c, with l and μ fixed.

**Small t: nothing is assumed about the models.** There is a t₀ > 0 such that for 0 ≤ t ≤ t₀ the normalised fourth cumulant tends to zero and the scaling limits are Gaussian (`Flat.ising_small`, `Flat.phi_small`, `Flat.ising_small_b`, `Flat.phi_small_b`). The number t₀ depends on l and μ and is not computed. It is not shown that a fixed bare t changes the mass of the limit. So this result may cover only the conformally coupled field, M² = 2H².

**Larger t: two assumptions.** The same holds (`Flat.ising_loc_triv`, `Flat.phi_loc_triv`) if

1. **(R)** the response of the field to a uniform source stays bounded, in units of the variance of the critical model, and
2. t a → 0.

Neither is proved here for larger t. Condition (R) excludes light fields and the symmetry-broken phase, so **nothing is said about those**.

These theorems are in [CritSmall.lean](DSTriviality/CritSmall.lean). [CritSphere.lean](DSTriviality/CritSphere.lean) has a version with the weaker condition t a² → 0, which needs a continuity assumption on the flat model instead. Versions for bare couplings that change with the spacing need more assumptions.

These results are about the Euclidean sphere. Nothing is proved about real time in de Sitter space.

### Other files

The library also contains partial results on heavy and light fields on the sphere. [STATEMENTS.md](STATEMENTS.md) lists every main statement with its hypotheses and with what is missing. It and some comments in the code use the numbering and labels of two drafts, `ds_triviality.tex` and `sphere_paper.tex`, which are not in this repository.

## Checking it

You need [elan](https://github.com/leanprover/elan). The project uses Lean 4.37.0 and Mathlib v4.37.0.

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
lake comparator --config comparator.json
```

Apart from the ten placeholders in `Challenge.lean` there is no `sorry`, and there is no added axiom. `CheckAxioms.lean` should list only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean. This shows that the proofs are complete. `lake comparator` (Linux, needs `bwrap`) checks that `Solution.lean` proves exactly the statements in `Challenge.lean`.

A second AI session, which had not written the code, did the following on 23 December 2026, for the version before the conversion described below. It rebuilt all 126 files from source and found that every constant of the project uses only these three axioms. It passed all 1051 theorems listed in `CheckAxioms.lean` through a separate checker, [nanoda](https://github.com/ammkrn/nanoda_lib), without errors. It also wrote the flat theorem again from scratch, with Mathlib only, and derived that version from the theorems here (`Statement.lean` and `Bridge.lean`; the author later added the part on nonzero limits, which that session checked). It found no error and no hidden assumption. It read the main statements and definitions, but not all of the proofs, which only the machine has checked.

After that check the files were converted to the module system of Lean. This changed headers and a few imports; the namespace of the one-page statement was renamed from `Check` to `FlatTriviality`. [Exist.lean](DSTriviality/Exist.lean), with the theorems that states and limits exist and that the critical coupling is positive and finite, was added too. The same session later checked the converted version (commit a31ff8f): it rebuilt it, compared every old statement with the earlier version, read `Challenge.lean`, and passed the 1062 theorems now listed in `CheckAxioms.lean` and the ten in `Solution.lean` through nanoda. It found no error.

No human expert has reviewed the statements or the proofs. Whether the definitions and statements say what is claimed above has to be read by a person. Good places to start are `Challenge.lean`, the theorems named above, `Flat.Jc` in [CritPoint.lean](DSTriviality/CritPoint.lean), and `IsState` in [IsingState.lean](DSTriviality/IsingState.lean) and [PhiState.lean](DSTriviality/PhiState.lean).

## Licence and metadata

The repository is under the [Apache License 2.0](LICENSE). [formalization.yaml](formalization.yaml) records the sources, the use of AI, the differences from the original theorem and the state of the review.

## Reference

[ADC] M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising and φ⁴₄ models*, Annals of Mathematics 194 (2021), 163–235, [arXiv:1912.07973](https://arxiv.org/abs/1912.07973). The authors are not involved in this project.
