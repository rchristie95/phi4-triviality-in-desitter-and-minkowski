# φ⁴ triviality in de Sitter and Minkowski

A Lean 4 formalisation of the triviality of four-dimensional lattice φ⁴ and Ising models: on flat Euclidean space, and, under stated assumptions, on the four-sphere, which is Euclidean de Sitter space.

"Trivial" means that every scaling limit is a Gaussian field, so there is no interaction left in the continuum.

> **Status.** The mathematics and the Lean code were written with AI (Claude). A second AI session, which had not written the code, checked it (see [Checking it](#checking-it)). No human expert has reviewed it.

## What is proved

| Setting | Result in Lean | Assumed |
|---|---|---|
| Flat space ℤ⁴, Euclidean | Scaling limits are Gaussian at and below the critical coupling, for Ising spins and for φ⁴ with fixed parameters | Nothing about the models |
| Four-sphere (Euclidean de Sitter) | Scaling limits are Gaussian at the critical coupling | **Three assumptions, listed below** |
| Minkowski space | **Not formalised** | |

### Flat space

This is a version of Theorem 1.2 of Aizenman and Duminil-Copin [ADC]. The theorem and the strategy of the proof are theirs.

Take the nearest-neighbour model on ℤ⁴ with free boundary conditions, with either Ising spins ±1 or real spins with single-site density proportional to exp(−l φ⁴ − ½ μ φ²), for any fixed l > 0 and real μ. Let J_c be its critical coupling, defined as the supremum of all J for which ∑_x ⟨φ_0 φ_x⟩ is finite. Take couplings 0 < J_n ≤ J_c and scales L_n → ∞, and consider the averages

    T_f = Σ_n^(−1/2) ∑_x f(x/L_n) φ_x,    f continuous with compact support,

in the infinite-volume state, where Σ_n is the variance of the sum of the spins in the box of size L_n. Then every limit in law of (T_{f_1}, …, T_{f_k}) is a centred Gaussian vector, and such limits exist along every subsequence.

| | Ising | φ⁴ |
|---|---|---|
| Limits are Gaussian, J_n ≤ J_c | `Flat.ising_near_gaussian` | `Flat.phi_near_gaussian` |
| Limits exist along subsequences | `Flat.ising_near_limits` | `Flat.phi_near_limits` |
| The case J_n = J_c | `Flat.ising_crit_gaussian` | `Flat.phi_crit_gaussian` |

These are statements about the joint law of finitely many averages. A random field on ℝ⁴ is not constructed. "Gaussian" allows variance zero: Lean states it as "every linear combination of the components has a centred normal law, possibly with variance zero", and does not say that a limit is nonzero.

The theorems are in [NearThm.lean](DSTriviality/NearThm.lean) and [CritThm.lean](DSTriviality/CritThm.lean), in the namespace `DSTriviality`.

**Differences from the original theorem:**
- *Order of limits.* The original lets the size of the box and L go to infinity together. Here the infinite-volume state comes first, and then L_n → ∞.
- *Parameters.* The original lets the parameters of the model change along the sequence. Here J_n may change, up to J_c, but l and μ stay fixed. Changing l and μ is covered only by the conditional theorem `Flat.phi_gaussian`.
- *Critical coupling.* The original defines it by the correlation length, and here it is defined by the finite sum above. The two agree by standard arguments, which are not in Lean.
- *Rate.* The original bounds the fourth cumulant with a power of log L. The theorems here are about limits only.
- *Correlation length.* No relation between L_n and the correlation length is needed here.

The step to a quantum field theory on Minkowski space is not formalised.

### The four-sphere

The sphere is put on the lattice in stereographic coordinates, and the mass is lowered from its conformally coupled value by a local term of strength t ≥ 0, with lattice spacing a → 0. At the critical coupling, with l and μ fixed, the normalised fourth cumulant tends to zero and the scaling limits are Gaussian, **if** the following hold:

1. **(R)** The response of the field to a uniform source stays bounded, in units of the variance of the critical model.
2. t a² → 0.
3. The two-point function of the flat model is continuous from the right in the coupling at J_c (or, when the mass is changed by a site term, from the left in μ).

None of the three is proved in this repository, and neither is it proved here that they can hold together. Condition (R) excludes light fields and the symmetry-broken phase.

The theorems are `Flat.ising_sphere_triv`, `Flat.bond_sphere_triv` and `Flat.site_sphere_triv`, with the Gaussian limit laws in `Flat.ising_sphere_b` and `Flat.phi_sphere_b`, all in [CritSphere.lean](DSTriviality/CritSphere.lean). Versions for bare couplings that change with the spacing need more assumptions.

These results are about the Euclidean sphere. Nothing is proved about real time in de Sitter space.

### Other files

The library also contains partial results on heavy and light fields on the sphere. [STATEMENTS.md](STATEMENTS.md) lists every main statement with its hypotheses and with what is missing. It and some comments in the code use the numbering and labels of two drafts, `ds_triviality.tex` and `sphere_paper.tex`, which are not in this repository.

## Checking it

You need [elan](https://github.com/leanprover/elan). The project uses Lean 4.37.0 and Mathlib v4.37.0.

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

There is no `sorry` and no added axiom. The last command should list only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean. This shows that the proofs are complete.

A second AI session, which had not written the code, did the following on 23 December 2026. It rebuilt all 120 files from source and found that every constant of the project uses only these three axioms. It passed the 13 main theorems through a separate checker, [nanoda](https://github.com/ammkrn/nanoda_lib), without errors. It also wrote the flat theorem again from scratch, with Mathlib only, and derived that version from the theorems here. It found no error and no hidden assumption. It read the main statements and definitions, but not all of the proofs, which only the machine has checked.

No human expert has reviewed the statements or the proofs. Whether the definitions and statements say what is claimed above has to be read by a person. Good places to start are the theorems named above, `Flat.Jc` in [CritPoint.lean](DSTriviality/CritPoint.lean), and `IsState` in [IsingState.lean](DSTriviality/IsingState.lean) and [PhiState.lean](DSTriviality/PhiState.lean).

## Reference

[ADC] M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising and φ⁴₄ models*, Annals of Mathematics 194 (2021), 163–235, [arXiv:1912.07973](https://arxiv.org/abs/1912.07973). The authors are not involved in this project.
