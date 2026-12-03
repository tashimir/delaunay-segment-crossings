# Delaunay tetrahedra on two sampled space curves

The two point sets contain 4,096 sites each. In (a), the sites are sampled by arclength on the smooth loop (PCG64 seed 8094486858418986529). In (b), the sites are sampled by arclength on the two-component analytic link (PCG64 seed 328727). The NPZ files supply binary64 coordinates, segment endpoints, phase parameters and candidate tetrahedra. The renderer checks empty circumballs and segment intersections for the displayed cells. Each inset magnifies part of the same tetrahedra.

Run `python -B draw.py curve_counterexamples.pdf` with NumPy and ReportLab. The drawing uses Arial, Arial Bold, Georgia Italic and Times New Roman. Set `CURVE_FONTS` to a directory containing arial.ttf, arialbd.ttf, georgiai.ttf and times.ttf. On Windows the default is the system Fonts directory. The screw-motion diagram is independently editable in [screw_motion.tex](screw_motion.tex) and compiles with pdfLaTeX, TikZ and standalone.
