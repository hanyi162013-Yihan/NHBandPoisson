# Circular-law source dependencies

The circular-law proof imports 2,033 Lean modules from three local source
trees. Each copied file was compared byte for byte with its source. The
source paths below are relative to the directory containing the original
`PeriodicBands` and `EllipticLaw` projects. The copies preserve the paths
within each source directory.

| Original source directory | Copy in this directory | Copied modules | Lake entry file created for this project |
| --- | --- | ---: | --- |
| `PeriodicBands/PeriodicBands/` | [PeriodicBands](PeriodicBands/) | 995 | [PeriodicBands.lean](PeriodicBands.lean) |
| `EllipticLaw/EllipticLaw/` | [EllipticLaw](EllipticLaw/) | 1,019 | [EllipticLaw.lean](EllipticLaw.lean) |
| `PeriodicBands/vendor/linear-algebra/BernoulliLinearAlgebra/` | [BernoulliLinearAlgebra](BernoulliLinearAlgebra/) | 19 | [BernoulliLinearAlgebra.lean](BernoulliLinearAlgebra.lean) |

The three entry files collect imports for the libraries declared in
[the Lake configuration](../../lakefile.toml). The copied modules and
these entry files are distributed under the [Apache License 2.0](../../LICENSE).

## Verify the sources

[SOURCES.sha256](SOURCES.sha256) records the SHA-256 digest of every Lean
file in this directory, including the three entry files. Together they
account for 2,036 files and 158,838 lines. Paths in the manifest are
relative to this directory.

From the repository root, run the following commands.

```sh
cd circular-law/dependencies
shasum -a 256 -c SOURCES.sha256
```

On systems with GNU Coreutils, `sha256sum -c SOURCES.sha256` performs the
same check. A successful run reports `OK` for all 2,036 files and exits
with status zero. The checksums cover the exact file bytes, including line
endings. See the [project README](../../README.md) for the Lean build and
proof checks.
