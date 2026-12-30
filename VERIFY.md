[Supplement overview](README.md) · [Main project and its separate verification procedure](https://github.com/JinJia1995/full-cusp-surface/tree/main#verification)

# Verifying the four-family MHD supplement

Use a **separate directory** for this branch. It has its own Lake project, root module, manifest and audit. The main project's scripts are not the entry points for this proof.

## 1. Obtain and check the source

```sh
git clone --single-branch --branch supplement-mhd-four-cusps \
  https://github.com/JinJia1995/full-cusp-surface.git mhd-four-cusps
cd mhd-four-cusps
git rev-parse HEAD
shasum -a 256 -c SHA256SUMS
```

Alternatively, extract the [supplement ZIP](https://github.com/JinJia1995/full-cusp-surface/archive/refs/heads/supplement-mhd-four-cusps.zip) and run the checksum command in its top-level directory. On Linux, `sha256sum -c SHA256SUMS` works as well. The [manifest](SHA256SUMS) covers every tracked file except itself. Record the commit ID if you need to cite a specific version.

## 2. Build the Lean proof

Use Git and [elan](https://github.com/leanprover/elan) with the [pinned Lean 4.19.0 toolchain](lean-toolchain). Run the commands from the root of this supplement, not from the main branch. Initial dependency downloads require network access. A full build can take several hours.

```sh
lean --version
lake exe cache get
lake build +MHDFourCusp:olean
lake env lean Audit.lean
```

The Mathlib cache step is optional. The [Lake file](lakefile.toml) and [dependency manifest](lake-manifest.json) select the [upstream method at 14401d8](https://github.com/JinJia1995/full-cusp-surface/tree/14401d85e91b9ce4535b75480f4a692d3281dba5). Lake fetches this earlier revision into `.lake/packages/cuspformation`; it does not import the supplement recursively or depend on a moving branch. Keep the default package layout. The Lake file registers the upstream three-dimensional, terminal-atlas and full-surface source directories in addition to the base library.

[The root audit](Audit.lean) checks named results and every application theorem entry in the import closure, including private lemmas. The permitted axiom set is `propext`, `Quot.sound` and `Classical.choice`.

## 3. Check the statements and proof dependencies

```sh
lake env lean audit/FormationStatement.lean
lake env lean audit/OrderStatement.lean
lake env lean audit/FieldStatement.lean
lake env lean audit/PeakStatement.lean
lake env lean audit/FormationPaths.lean
```

The first four checks spell out the statements for the manuscript's [formation theorem](audit/FormationStatement.lean), [prescribed orders](audit/OrderStatement.lean), [field comparison](audit/FieldStatement.lean) and [fixed pressure bump](audit/PeakStatement.lean). [FormationPaths](audit/FormationPaths.lean) checks that the proofs reach the specified intermediate results beyond the dependencies of the statements alone.

## 4. Replay the declarations in the Lean kernel

```sh
lake env lean --run audit/ReplayFormation.lean -- --with-cusp
```

The [replay program](audit/ReplayFormation.lean) starts from an environment that withholds both the MHD modules and their imported upstream cusp modules. It checks their declarations in dependency order. Lean, Mathlib and the other base dependencies remain loaded. Unsafe compiler declarations and partial recursion helpers are not counted as mathematical declarations. Repeated theorem names are checked separately. Omit `-- --with-cusp` to replay just the MHD application.

For comparison, the root audit checks 4,064 named statements and 20,911 theorem entries across 2,516 application modules including the root. With the upstream cusp modules included, the replay checks 43,380 declaration entries, of which 29,592 are theorem entries, in 3,541 modules. The totals overlap.

## 5. Optional manuscript checks

The [PDF](paper/MHD_Four_Cusp_Formation.pdf) and [self-contained TeX source](paper/MHD_Four_Cusp_Formation.tex) are supplied together. To typeset the paper with a TeX installation that includes XeLaTeX and TikZ, run:

```sh
(cd paper && xelatex -halt-on-error MHD_Four_Cusp_Formation.tex && \
  xelatex -halt-on-error MHD_Four_Cusp_Formation.tex)
```

This replaces the local PDF; use a copy of the source if you want to preserve the distributed checksum. For the two single-bump tables and figures in the English manuscript, run:

```sh
python3 -B paper/bump_coeff.py --check
```

The [quadrature script](paper/bump_coeff.py) uses only the Python standard library. This edition checks the English manuscript only; the separate Chinese guide is not part of this supplement. The numerical checks play no role in the Lean proofs.
