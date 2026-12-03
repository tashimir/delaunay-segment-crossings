# Delaunay crossings for random sites on a manifold

[Open the arXiv proof index](INDEX.md) to find a statement by its number in the manuscript and follow the link to its proof. A Lean project can import `Crossings.Manuscript` and use the seventeen declarations in the namespace of the same name. The index also includes the lemma on almost every pair of interior endpoints. The [scope of the formalization](SCOPE.md) describes the sampling law, the selection of one triangulation and the classical facts used to interpret the results.

## Building the proofs

Install Git and the Lean toolchain manager elan. In the directory containing this README, run

```sh
lake exe cache get
lake build Crossings
```

The first command obtains compiled mathematical dependencies. The second compiles the proofs with Lean 4.34.1. The [toolchain](lean-toolchain) specifies Lean and the [dependency manifest](lake-manifest.json) fixes the versions of Mathlib, TakensFormal and their dependencies. A first installation needs network access.

To scan for unfinished proofs and check the axiomatic dependencies of all declarations in the built library, run

```sh
python check_sources.py
lake env lean tests/AuditAxiomsAll.lean
```

The check follows transitive dependencies, compares its result with Lean's axiom collector and accepts only `propext`, `Classical.choice` and `Quot.sound`. Two further examples can be checked with the same command using `tests/GenericityBaire.lean` or `tests/SoCG_CountIdentity_Test.lean`. They illustrate the role of the Baire hypothesis and the assumptions on the intersection with internal facets.
