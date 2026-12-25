# Non-Hermitian Gaussian block bands in Lean

This repository formalizes the main results of Yi Han’s *Poisson and Ginibre Statistics for Non-Hermitian Gaussian Block Band Matrices* ([arXiv:2612.04018](https://arxiv.org/abs/2612.04018)).

The theorem numbering and statements below follow the expanded manuscript `BandColumn_expanded.pdf`. In particular, the expanded Theorem 1.3 covers the full range $W=o(\sqrt N)$.

The model has $N=WL$ sites and $L\ge 4$ blocks. Each periodic block row has three nonzero blocks of width $W$, with independent centered complex Gaussian entries of variance $1/(3W)$. The proofs cover the Poisson regime $W=o(\sqrt N)$, the Ginibre regime $W/\sqrt N\to\infty$, and the critical regime $L/W\to\tau\in(0,\infty)$. The [bridge formula](docs/Definition19.md) gives the critical correlation function, including its value when coordinates coincide.

## Start here

Install Lean through Elan and run these commands in the repository root. The [toolchain](lean-toolchain) selects Lean 4.35.0. The [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. All three additional local libraries are [included](circular-law/dependencies/README.md).

```sh
lake exe cache get
lake build
lake env lean CheckExpanded.lean
lake env lean CheckDefinition19.lean
```

The first command fetches the Mathlib cache. The second builds all five libraries. A first build of the project itself is substantial. Allow tens of gigabytes of free disk space. On a machine with limited memory, run `export LEAN_NUM_THREADS=2` before building.

For a Lean file that uses the results, start with the [expanded paper entry point](circular-law/ExpandedPaper.lean).

```lean
import ExpandedPaper

open NHBandPoisson

#check expanded_theorem1_3
#check expanded_theorem1_6
#check expanded_theorem1_8
#check definition19_correspondence
#check expanded_theorem1_8a_bridge
```

## Paper to Lean

| Manuscript | Result | Lean entry point |
| --- | --- | --- |
| Definition 1.1 and Theorem 1.2 | Finite-ring density, its infinite-volume limit, uniform bulk positivity and the large-width estimate | [`expanded_poisson_theorem`](circular-law/ExpandedPoisson.lean#L61) and [`expanded_theorem1_2`](circular-law/PoissonFullRange.lean#L20) |
| Theorem 1.3 | Uniform Laplace limit, moving centers and joint rectangle counts in Wasserstein distance throughout the subcritical range | [`paper_theorem_1_3`](CheckTheorem13.lean#L39) and [`expanded_partition_poisson_theorem`](circular-law/ExpandedPartitionSite.lean#L85) |
| Theorem 1.4 | Mass concentration of a bulk left or right eigenvector under the conditional law | [`expanded_theorem1_4`](NHBandPoisson/TheoremExpandedLocalization.lean#L133) |
| Theorem 1.5 | Simultaneous delocalization and block mass equidistribution under the stated growth conditions | [`expanded_theorem1_5`](NHBandPoisson/ExpandedDelocalized.lean#L89) |
| Theorem 1.6 | Ginibre correlations, moving-center convergence and uniform total variation convergence on bounded windows | [`expanded_theorem1_6`](NHBandPoisson/ExpandedGinibre.lean#L62) |
| Corollary 1.7 | Quantum unique ergodicity | [`expanded_corollary_1_7`](NHBandPoisson/ExpandedQUE.lean#L83) |
| Theorem 1.8 | Moving-bulk crossover, Ginibre and Poisson endpoints | [`expanded_theorem1_8`](circular-law/ExpandedCrossover.lean#L141) |
| Definition 1.9 and Theorem 1.8(a) | Signed bridge expectation, continuous divided density and locally uniform limits | [`expanded_definition1_9`](circular-law/ExpandedDefinition19.lean#L22) and [`expanded_theorem1_8a_bridge`](circular-law/ExpandedDefinition19.lean#L45) |
| Corollary 16.2 | Interpolation | [`expanded_corollary16_2`](circular-law/PoissonInterpolation.lean#L107) |

The [Poisson guide](PoissonGuide.md) explains why the unfolded limit includes bounded and oscillating widths. The [Definition 1.9 guide](docs/Definition19.md) traces both heat laws, the ODE, winding sign and normalization through the proof. The [development notes](HistoricalNotes.md) retain earlier theorem numbers and intermediate results.

## Verification

```sh
bash scripts/verify.sh
bash scripts/replay_definition19.sh
```

The first script builds the project and runs seven Lean checks. The second replays the 15 Definition 1.9 modules in Lean’s kernel using their compiled imports. The [verification guide](verification/README.md) records the scope of the checks and links to their output.

The [project audit](verification/CheckProject.txt) covers 11,111 library modules, including the bundled libraries and private declarations. The only axioms it found were `propext`, `Classical.choice` and `Quot.sound`. To inspect the hypotheses directly, read the [printed main statements](verification/CheckExpanded.txt) and the [bridge audit](verification/CheckDefinition19.txt).

## License and citation

The [Apache License 2.0](LICENSE) applies to this repository, including the bundled PeriodicBands, EllipticLaw and BernoulliLinearAlgebra sources. External packages fetched by Lake retain their own licenses. [CITATION.cff](CITATION.cff) gives the software citation.
