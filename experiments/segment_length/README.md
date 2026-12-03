# Delaunay facet crossings on nested segments

At each sample size, the same point set is used for the full segment and its shorter subsegments. The response is the number of internal facets crossed. For a nonempty portion of a line passing through cell interiors, one plus this number counts the visited cells, including the initial cell.

## Data and query geometry

`data/query_counts.csv` contains one record per configuration, sample size, replicate and query. Write `k = log2(n)`. The six powers are 10, 12, 14, 16, 18 and 20. Each configuration and size has 32 replicates, numbered 100 through 131. The horizontal and vertical torus directions use identical sites for a given size and replicate. There are 768 distinct point sets and 960 configuration-size-replicate combinations.

For each configuration fix a midpoint O, direction v and positive parameter H. The endpoints of the full segment are O − Hv and O + Hv. The disk is sampled by area throughout its interior. For the other four configurations the target sampling law is normalized surface area. The binary64 coordinates are the inputs to the exact geometric checks.

| Case identifier | Sample geometry | O | v | H |
|:---|:---|:---|:---|:---|
| disk | Unit disk in the plane | (0,0) | (2,1) | 1/8 |
| ellipse3 | Ellipsoid with semiaxes (1,2,2) | (0,0,0) | (0,2,1) | 1/8 |
| mobile5 | Image of the unit sphere under (x,u) ↦ (x,2u,xu), u in R² | (0,0,0,0,0) | (0,2,1,0,0) | 1/8 |
| torus_circle | Torus with major radius 2 and tube radius 1/2, horizontal query | (0.071,0,0.053) | (1,0,0) | 0.3 |
| torus_moving | Same torus, vertical query | (0.071,0,0.053) | (0,0,1) | 0.3 |

The torus constants 0.071, 0.053 and 0.3 denote the binary64 numbers used to construct the queries. Their exact rational representations determine the certified endpoints. The full lengths are √5/4 for the first three configurations and approximately 0.6 for the torus. Each of the following three designs is recorded separately.

- **fixed** comprises six segments about O with lengths f times the full length, for f in {1/32, 1/16, 1/8, 1/4, 1/2, 1}. These are the nested queries compared in `paired_ratios.csv`.
- **scaled** comprises six centered segments of physical length x/√n for x in {1/4, 1/2, 1, 2, 4, 8}. Their lengths in space depend on n. For a facet event with parameter t on O + tv, the comparison with an endpoint uses (4 ‖v‖² t²)² n² and x⁴, so it can be made exactly.
- **bin** partitions each full segment into eight equal subintervals, numbered 0 to 7 in the direction of increasing t. A facet on an interior subdivision point is assigned to the subinterval on its right. The intervals serve to locate events, and only facet counts are recorded. Empty cell fields are intentional.

In total, 11,520 centered queries and 7,680 subintervals are recorded. For every record the entire physical interval is inside the sample hull, as indicated by `wholly_internal`. The columns `length` and `covered_length` store decimal approximations to the full and in-hull lengths. The hull and path checks used exact event descriptors. Every accepted fixed or scaled query satisfies cells = facets + 1. The eight subinterval counts sum to the full facet count on every individual point set.

## Reproduction

Use Python 3 with NumPy. Generating the figure also requires pdfLaTeX with standalone, TikZ, Latin Modern and AMS fonts. From this directory run:

```text
python -B analyze.py
python -B draw.py
```

The first command validates the input hash, uniqueness of all query keys, coverage, lengths and the counting identities. It writes all 600 per-design group means to `query_means.csv` and 150 fixed-length contrasts to `paired_ratios.csv`. The second command reads the checked counts and generates the vector `length_dependence.pdf` through `layout.tex`. The figure compares the filled disk, the ellipsoid surface and the quadratic surface in five dimensions at the largest sample size. The five columns correspond to successively shorter centered subsegments. The shaded row gives the share of crossings expected under exact proportionality to length. The last column gives the mean count along the full segment. The accompanying certification files contain the certificate index and ordered simplex traces.

For each fixed fraction f, the reported share is the mean facet count on the centered subsegment divided by the mean facet count on the full segment, over the same 32 clouds. The proportional reference value is f. The relative deviation is share/f − 1. A full walk with zero facets still contributes its observed counts to both means. The figure uses only the point estimates. The CSV includes pointwise 95% percentile intervals from 50,000 bootstrap samples of 32 independent clouds with replacement. The joint resampling weights for each cloud apply to all its subsegments. NumPy PCG64 is initialized from the seed sequence [37420261202, k, configuration index] with indices disk = 0, ellipse3 = 1, mobile5 = 2, torus = 3. Both directions of the torus share the weights. Percentiles use linear interpolation. The CSV records draws having a zero denominator. No such draws occurred.

On the vertical torus query at n = 2²⁰, the central half accounted for 46.30% of the full count (pointwise 95% interval 46.25% to 46.35%). The horizontal query on the same clouds had 27 crossings in total and 12 in the central half. Absolute counts expose the uncertainty of that comparison. Positional variation along the vertical segment can be examined through the `bin` rows. These observations describe the tested sizes and query locations.

