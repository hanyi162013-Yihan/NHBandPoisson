# Verification of the 1.0.0 source release

The [project audit](CheckProject.txt) found 123,998 declarations in 11,111 library modules. These include 81,344 theorem declarations, of which 25,578 are private. This is a count of Lean declarations, including generated results. The only axiom dependencies found were `propext`, `Classical.choice` and `Quot.sound`.

| Library group | Modules |
| --- | ---: |
| NHBandPoisson | 8,966 |
| CircularLawProof | 109 |
| Three bundled libraries | 2,036 |
| **Total** | **11,111** |

The nine standalone check files bring the total to 11,120 Lean files and 1,226,752 lines. Of these, 1,211,211 lines belong to library modules.

## Reproduce the checks

Run in the repository root with the pinned Lean toolchain. The optional `REPORT_DIR` must name a new directory. Leave it unset for terminal output only.

```sh
lake exe cache get
REPORT_DIR=local-reports bash scripts/verify.sh
bash scripts/replay_definition19.sh
```

[The verification script](../scripts/verify.sh) runs `lake build` followed by the seven checks below. Each check can also run independently with `lake env lean CheckProject.lean` or the corresponding filename.

| Check | What it tests | Output |
| --- | --- | --- |
| [CheckDefinition19](../CheckDefinition19.lean) | Prints the bridge expressions and both generators, checks 58 theorems for unexpected axioms and verifies seven lists of direct proof dependencies. | [Report](CheckDefinition19.txt) |
| [CheckExpanded](../CheckExpanded.lean) | Prints the main statements and checks 41 selected results, including the general bridge identity and the moving-bulk theorem. | [Report](CheckExpanded.txt) |
| [CheckTheorem13](../CheckTheorem13.lean) | Combines the uniform Laplace limit, two process limits and rectangle counts in one checked theorem. | [Report](CheckTheorem13.txt) |
| [CheckPoisson](../CheckPoisson.lean) | Checks 204 selected results on densities and Poisson statistics. | [Report](CheckPoisson.txt) |
| [CheckPartition](../CheckPartition.lean) | Compares the statements of the two Poisson proofs and checks which lemmas the partition proof uses. | [Report](CheckPartition.txt) |
| [CheckColumns](../CheckColumns.lean) | Traces the spectral column estimates through the proof dependencies. | [Report](CheckColumns.txt) |
| [CheckProject](../CheckProject.lean) | Inspects every loaded project declaration, including private declarations and bundled code, for transitive axiom dependencies. | [Report](CheckProject.txt) |

The [kernel replay script](../scripts/replay_definition19.sh) rechecks the declarations in the 15 new modules against their compiled imports. See the [replay transcript](Definition19Replay.txt). The [earlier targeted replays](TargetedReplay.txt) are historical records for other modules. The kernel replay is limited to the selected modules. It uses already compiled imports for Mathlib and the rest of the project.

Two older lists of selected axiom queries are also included. [CheckCurrent.lean](../CheckCurrent.lean) produces [the core listing](../axioms.txt). [CheckCircularProof.lean](../circular-law/CheckCircularProof.lean) produces [the circular-law listing](../circular-law/axioms.txt). Both lists were regenerated for this version.

## Scope and reproducibility

The release was checked locally on macOS with Lean 4.35.0. All nine external packages were at the Git revisions recorded in [lake-manifest.json](../lake-manifest.json). The five-library build used `lake --rehash build` with previously compiled artifacts for older modules. It completed with 20,162 Lake jobs. Existing linter warnings remain in older source files.

A separate checkout of the staged Lean sources used compiled imports for the 11,094 older modules that had matching source files. All 15 Definition 1.9 modules and both entry points were recompiled in that checkout. The README example compiled, and the Definition 1.9 and project audit reports matched the first run byte for byte. A cold Linux build has yet to be run.

The [source checker](../scripts/check_sources.py) checks the package pins, module names, filename case, path collisions and reachability of each library module from both Lake and the project audit. Run it offline with Python 3.11 or later. The checksums cover all 2,036 bundled Lean files.

```sh
python3 scripts/check_sources.py
(cd circular-law/dependencies && shasum -a 256 -c SOURCES.sha256)
```

The [GitHub Actions workflow](../.github/workflows/verify.yml) runs source checks on pushes and pull requests. The full build, Lean audits and kernel replay are available through **Run workflow** with **full_build** enabled. Select a runner with enough storage and time for a first build. On the local machine, compiled project files alone used about 23 GB before counting Lean and Mathlib.

The reports establish the formal statements and their dependencies. For the mathematical interpretation of the definitions and the numbering in the manuscript, see the [paper map](../README.md), [Poisson guide](../PoissonGuide.md) and [bridge correspondence](../docs/Definition19.md).
