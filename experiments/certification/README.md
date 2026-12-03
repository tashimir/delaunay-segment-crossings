# Exact certificates for segment crossings

Each row of a certificate catalogue identifies one fixed maximal query on one sampled cloud. The two torus directions use the same points for each sample size and repetition. A trajectory contains the zero-based site indices of each simplex, one simplex per line, ordered along the segment. The endpoints are rational vectors. The hash of the cloud is the SHA-256 of the contiguous, little-endian binary64 coordinates in row order, excluding the NumPy file header.

| Catalogue | Count records | Ordered trajectories | Cells across the available trajectories |
|---|---:|---:|---:|
| `size-certificates.csv`, dimensions 2 through 10 | 8,800 | 8,800 | 4,022,631 |
| `high-certificates.csv`, dimensions 20, 30 and 40 | 1,536 | 1,536 | 137,518 |
| `length-certificates.csv`, five length configurations | 960 | 960 | 7,272,542 |

The size and length walk ZIP files contain the ordered vertex indices named in their catalogues. The `vertices_sha256` column hashes the uncompressed trajectory member named by `vertices`. For the high-dimensional queries, the ordered indices are the last columns of the rational trajectory. Every recorded trajectory covers the full interval from the first endpoint to the second. The `high` group contains 32 clouds at each of 48 combinations of ambient dimension $d=20,30,40$, intrinsic dimension $\delta=2,3,4,5$ and size $n=2^k$ for $k=10,12,14,16$. The dimension-10 reference observations belong to the `size` group.

For each high-dimensional key $(d,\delta,k,\mathrm{rep})$, `high-trajectories.zip` contains the trajectory of the central segment and the scientific fields from the receipt of its original exact verification. In `high-certificates.csv` the `trace` and `receipt` columns identify those archive members, and `trace_sha256` and `receipt_sha256` give their file hashes. Each trajectory records the vertices of every cell and the rational parameter values where the segment entered and left it. The receipt gives the seed, coordinate hash, count and outcome of the original verifier. Each trace comes from the original geometric computation. The verifier records retain its keys, seed, coordinate digest, versions, method, counts, certified endpoints and predicate summary. Each published record has its own SHA-256. The records match all 1,536 rows of the count table. The documentary check verified consecutive intersection intervals and full endpoint coverage. Independent geometric replays were performed on selected individual clouds, as described below.

For `size`, `size-endpoints.json` gives exactly one endpoint pair for each of the 46 geometry and dimension configurations. The `high` and `length` catalogues give the endpoints individually. The `cells` column counts simplices along the maximal segment. Internal facet crossings number one less than the cell count on the positive, fully covered segments. The length catalogue has 960 case/size/repetition records and 768 distinct clouds, because the two torus configurations are paired. Corresponding measurements, including the nested lengths and bins, are in the query table.

## Portable exact verification

Python 3.12 and NumPy suffice to check the included examples from this directory. The verifier hashes the coordinates, checks affine independence and every site's sphere sign, computes both endpoints of each segment–simplex intersection by exact rational barycentric clipping, and checks adjacency, distinct cells and full coverage. A cospherical site outside the proposed simplex causes this verification to stop. The test compares both rational interval endpoints and the vertex indices with the archived witness for every simplex in each example. For both length examples it also recomputes the six fixed, six scaled and eight bin results from the archived formulas and compares the complete 20 records, including exact descriptors. The arguments of the sampler and the predicates are the stored numerical coordinates.

```sh
python replay.py --examples
```

| Example | Sites | Ambient dimension | Cells |
|---|---:|---:|---:|
| Volume disk, fixed sample-size query | 1,024 | 2 | 15 |
| Simplex-component manifold of intrinsic dimension 2 | 1,024 | 20 | 40 |
| Volume disk, length comparison | 1,024 | 2 | 22 |
| Quadratic surface of intrinsic dimension 2, length comparison | 4,096 | 5 | 28 |

These four replays were executed with Python 3.12.10 and NumPy 2.5.3 on Windows. All 105 exact intervals matched, with zero additional cospherical incidences. In increasing order of fixed segment length the two length examples gave 2, 3, 5, 7, 12, 22 cells and 3, 3, 6, 9, 18, 28 cells, respectively. The two sample-size coordinate files are copies of archived arrays. For the two length examples, the arrays were regenerated from the recorded seeds and their hashes matched the certificate catalogue.

## Regenerating points

The high-dimensional simplex-component generator is version 3 (reference source SHA-256 `8c936fea3c5a7daf1e888e34e2e5c2bfb3c67148ce95dc8b090a3f685a0b184f`). Its NumPy PCG64 generator draws from the recorded seed. The distributed `sampling/simplex_components.py` reproduces the three sampling functions (`frames`, `image_metric` and `sample`) and their constants from that source. Regenerate with the recorded NumPy version for the chosen cloud. SciPy was used in proposing candidate simplices. The sampler computes the points with NumPy.

`sampling/` contains the distributions used for the measured configurations. Use the group and the key from a catalogue (the trajectory filename without `.txt`, or the `key` column in the high-dimensional catalogue). The reference sampling environment used Linux x86-64 and one numerical-library thread. For the extension, the `numpy_version` and `scipy_version` columns in `high-certificates.csv` give the versions recorded for the individual cloud. Its seed is the unsigned 64-bit decimal integer in the same row. Load it directly as an integer to preserve every bit. The native reference toolchain used GCC 13.3, CGAL 6.0.1, GMP and MPFR. NumPy handles random draws, linear algebra and evaluation of the embeddings. On a different system, numerical library and CPU differences can affect coordinate bits. `regenerate.py` checks the digest before writing an array. For six link seeds and for the dimension-20 example with key `20-2-10-0`, NumPy 2.5.3 on Windows gave different coordinate hashes from the NumPy 2.3.5 Linux records. The supplied dimension-20 coordinate array has the reference digest and can be replayed directly. Regeneration for a geometric replay requires the coordinate digest in the catalogue.

```sh
python regenerate.py high 20-2-10-0 cloud.npy
python replay.py --group high --key 20-2-10-0 --points cloud.npy

python regenerate.py length disk-10-100 disk.npy
python replay.py --group length --key disk-10-100 --points disk.npy
```

For a high-dimensional replay, `replay.py` first checks the coordinate hash. It recomputes all cell intervals, checks the hash of the original trace against the catalogue and compares the vertices and both rational endpoints of each interval to that trace. Run the verifier in normal Python mode so that its geometric assertions remain active. Running it on very large arrays may take substantial time because it checks every site for every proposed cell. The portable examples can be replayed without regenerating an full triangulation.

## Geometric certification

Direct certificates use an exact-predicate, exact-construction CGAL triangulation, a walk through adjacent cells, and exact rational segment clipping. Of the 8,800 sample-size observations through dimension 10, 1,824 used direct CGAL including 93 with an additional boundary check. The remaining 6,976 used simplex proposals and a separate interval/GMP certificate, including 352 records with additional witness proposals. All 1,536 high-dimensional observations come from the simplex-proposal experiment. The native method used LP/HiGHS to propose cells and checked the candidates by exact clipping and globally certified sphere signs. On the length grid there are 480 direct and 480 independently certified query/cloud records. The disk and three-dimensional ellipsoid used direct CGAL throughout. The dimension-5 surface and the two torus directions used direct CGAL at sample size 1,024 and independently checked proposals above that size.

`native/delaunay_walk.cpp` is the full-triangulation implementation. The specialized CGAL triangulations handle dimensions 2 and 3, and the dynamic-dimensional triangulation handles dimensions 4 and higher. Its input consists of the dimension, site count and query count, then the coordinates, then the query name and its two exact endpoints. `native/empty_spheres.cpp` is the empty-sphere checker for the high-dimensional records. It uses interval filters and a GMP rational fallback, with fraction-free elimination. This checker only verifies the sphere signs. Full trajectory verification additionally uses exact clipping and adjacency. The following commands describe an optional native check for the included disk under a Linux CGAL installation. The four example replays use the independent Python verifier.

```sh
c++ -std=c++17 -O2 -frounding-math -DAMBIENT_DIM=2 -I/usr/include/eigen3 native/delaunay_walk.cpp -lmpfr -lgmpxx -lgmp -o walk2
c++ -std=c++17 -O3 -frounding-math -ffp-contract=off -I/usr/include/eigen3 native/empty_spheres.cpp -lmpfr -lgmpxx -lgmp -o spheres
python native/query_input.py examples/disk-k10-r100/sites.npy examples/disk-k10-r100/endpoints.json disk-query.txt
./walk2 < disk-query.txt > disk-trace.txt
./spheres disk-query.txt disk-trace.txt
```

For a three-dimensional walk, compile with `-DAMBIENT_DIM=3`. For a dynamic-dimensional walk, use `-DAMBIENT_DIM=0 -DWALK_FROM_HULL`. A full high-dimensional triangulation can require considerably more memory and time than checking the stored candidate simplices. Supplied compact trajectories carry the data required by the independent rational checker. Coordinates are included for the four worked examples. For the other clouds, use the sampler and the hash check described above.

