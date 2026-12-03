# Witness arcs, sampled cones and spheroid contact circles

| Geometric construction | Reconstruction |
| --- | --- |
| Occupied witness arcs and local Delaunay triangles | `pdflatex -halt-on-error occupied_arcs.tex` |
| A sampled disk and two cones at a change of contacts | `python -B compose_cones.py sampled_cones.pdf` |
| Contact circles and axial belts on a prolate spheroid | `pdflatex -halt-on-error spheroid_window.tex` |

Run the commands in this directory with pdfLaTeX, PGF/TikZ, standalone and Latin Modern. The cone illustration also uses Python, ReportLab and pypdf. The [TeX drawing](sampled_cones.tex) specifies the cuts and common disk. The [composition](compose_cones.py) positions the shaded cross-section and its point labels, axes and callouts. The shading in (c) is supplied as the lossless 1398 by 1095 pixel [color image](double_cone.png) used in the manuscript. The annotations are editable vector elements. The pixel array is the available source for the shading.

In the witness-arc drawing, each highlighted triangle is supported by sites on the ellipse. In the spheroid illustration, the three-dimensional surface is shown by orthographic projection. The triangles on the right belong to a separate planar sample.
