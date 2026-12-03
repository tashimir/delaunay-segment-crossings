# Geometric constructions for Delaunay crossings

With Python 3.12, NumPy, SciPy, pypdf and pdfLaTeX available, run the following command from this directory. The TeX installation needs TikZ and PGF, standalone, Latin Modern, AMSmath, AMSfonts, scrextend, underscore and geometry.

```console
python -B reconstruct.py --output results
```

The command writes three vector PDFs, the projected TeX geometry of the slab and editable TeX for the analytic link, the tetrahedral and analytic contact coordinates, and the lifting heights. The planar drawing has its editable PGF and TeX in this directory. Each illustration can be rebuilt independently of the crossing-count experiments.

## Delaunay walks in an ellipsoidal slab

Two sets of 80 independent sites use PCG64 seeds 541686 and 559553. One sample is uniform in the solid ellipsoid with semiaxes (1.4, 0.91, 1.12). The other is uniform by surface area on its boundary. The two views share the cuts at z = ±0.53 and the same segment, from (−0.686, −0.1996, 0) to (1.014, −0.3196, 0). The visible counts are 54 and 34. Both triangulations use **all 80 sites**. A highlighted tetrahedron contains the segment midpoint and shares one face with the adjacent tetrahedron. The endpoints and the two tetrahedra are selected in three dimensions before projection.

[Sampling and sphere geometry](ellipsoid_geometry.py) supplies the sites. [The drawing](ellipsoidal_slab.py) computes the tetrahedra and their projected visible and hidden portions. [An independent check](verify_tetrahedra.py) reconstructs the samples and uses exact rational arithmetic on their stored binary coordinates to verify circumspheres, crossing intervals, the shared face and containment of both segment endpoints in the sample hull. In order from volume to surface, the highlighted intervals in segment parameter are approximately [0.399023, 0.545420] and [0.351536, 0.547429].

The [visibility and typography specification](slab_styles.json) determines how the segment, the near and far faces and the key are painted on the computed projection. Its drawing lists interleave ranges of the computed vector geometry with explicit paint instructions in PDF page coordinates. The [compositor](slab_style.py) checks the normalized geometry before assigning those styles. The reference rendering uses MiKTeX 26.5, pdfTeX 1.40.29 and Latin Modern. A different TeX or PGF version can give a different sequence of drawing operations. The geometric calculations and the exact tetrahedron checks run independently of that display check.

## Paraboloid lifting of an ellipse

The [40 sites](lifting_sites.csv) on the ellipse with semiaxes 1 and 1.6 were drawn uniformly by arclength using PCG64 seed 7 and rejection proportional to the speed of its angle parametrization. The vertical segment has x = 0.15 and −0.75 ≤ y ≤ 0.75. The [reconstruction](verify_lift.py) regenerates the sample, enumerates its 38 triangles by exact empty-circle tests on the stored sites and computes its 18 distinct internal edge crossings. Their ordered positions are checked against [the drawing coordinates](lifting_crossings.json).

The sample lift is the maximum of the planes through the lifted vertices of the 38 Delaunay triangles. The continuous lift along the segment is 1 + (1 − 1/1.6²)y². The output table contains both heights and their difference on a regular grid and at every crossing. The [PGF source](paraboloid_lifting.pgf) contains the vector drawing, including both magnified views. Its [TeX wrapper](paraboloid_lifting.tex) sets the width to 156 mm.

## Contact orders on an analytic link

The [analytic drawing](analytic_link.py) evaluates two stereographically projected trigonometric curves and their common supporting sphere at phase zero. The drawing separates front and rear arcs according to their depth. The two rear contacts have the same reduced power after reflection. In the phase offset w, the front contact has leading term w⁴/2, and the rear contacts have leading term 9w²/2. The logarithmic graph evaluates the trigonometric expressions directly over 1/16 ≤ w ≤ 1/2. The program checks the sphere power at each contact, samples the two power identities, tests the reflected rear branches and verifies the radius and plane of the great circle through the contacts.

## Witness disks, sampled cones and axial belts

The [drawing sources and reconstruction instructions](contact_geometry/README.md) give the planar witness configuration, the two-sided cone construction and the spheroid contact disk.
