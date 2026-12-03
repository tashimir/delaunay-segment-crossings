# How Many Delaunay Cells Does a Segment Cross for Random Sites on a Manifold?

Pedro Machado Manhães de Castro

This repository contains data, code and Lean proofs for the paper. The experiments measure how many full-dimensional Delaunay cells a straight segment crosses when the sites are sampled on a manifold or throughout a solid body. Two comparisons vary different quantities. One fixes the segment and changes the sample size. The other compares several segment lengths on the same sample.

## Reproducing the experiments

| Question | Data and instructions |
| --- | --- |
| How does the mean cell count change with sample size, intrinsic dimension and ambient dimension? | [Fixed segments](experiments/sample_size/README.md) |
| How does the number of crossed facets change when a segment is lengthened? | [Paired segment lengths](experiments/segment_length/README.md) |
| How can the recorded sequence of cells be checked on the original coordinates? | [Coordinate digests, ordered trajectories and exact predicates](experiments/certification/README.md) |
| How were the geometric illustrations constructed? | [Supporting spheres, query windows and lifting](experiments/constructions/README.md) and [space curves](experiments/space_curves/README.md) |

The fixed-segment experiment contains 10,336 distinct clouds. The segment-length study contains 960 combinations of configuration, sample size and replicate on 768 distinct clouds. The two torus directions share the same sites. The experimental guides give the geometry, endpoints, estimators, software versions and commands for each comparison.

For a small exact replay, install Python and NumPy and run the following commands. The verifier uses the supplied coordinates, treats their stored binary values as rational numbers and checks the ordered crossings. The [replay guide](experiments/certification/README.md) also explains how to generate other clouds by seed and verify their coordinate hashes.

```sh
cd experiments/certification
python replay.py --examples
```

## Checking the Lean proofs

The [proof index](delaunay-crossings-lean/INDEX.md) links every numbered result in the arXiv manuscript to its Lean proof. To read the formal statements next to their mathematical titles, download the repository and open the [offline index](delaunay-crossings-lean/START.html) in a browser. The [build instructions](delaunay-crossings-lean/README.md) and [scope of the formalization](delaunay-crossings-lean/SCOPE.md) describe the pinned dependencies, sampling laws and geometric hypotheses.

Install elan and Git. From the repository root, run the following commands with network access for the first build. The pinned toolchain is Lean 4.34.1.

```sh
cd delaunay-crossings-lean
lake exe cache get
lake build Crossings
python check_sources.py
lake env lean tests/AuditAxiomsAll.lean
```

## Manuscript and checksums

The [LaTeX archive](manuscript-source.zip) contains the manuscript, its bibliography and figures. From the repository root, run `python verify.py` to compare the 17 numbered statements and five further passages with the [declaration inventory](delaunay-crossings-lean/statements.json). The optional command `python verify.py path/to/manuscript.pdf` also checks the PDF against the recorded edition.

The [SHA-256 manifest](SHA256SUMS.txt) records the file contents of this release. On a system with GNU Coreutils, run `sha256sum --check SHA256SUMS.txt` from the repository root.
