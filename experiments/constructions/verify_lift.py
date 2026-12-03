# Verify the planar Delaunay triangles and crossings under the paraboloid lift.
from pathlib import Path
from itertools import combinations
from fractions import Fraction
import csv
import json
import math
import argparse

import numpy as np

directory = Path(__file__).absolute().parent
r = json.loads((directory / "lifting_crossings.json").read_text(encoding="utf8"))
with (directory / "lifting_sites.csv").open(encoding="utf8") as stream:
    sites = [(float(row["x"]), float(row["y"])) for row in csv.DictReader(stream)]
assert len(sites) == r["n"]
rng = np.random.Generator(np.random.PCG64(7))
generated = []
while len(generated) < len(sites):
    angle = rng.uniform(0, 2 * math.pi)
    speed = math.hypot(math.sin(angle), 1.6 * math.cos(angle))
    if rng.uniform(0, 1.6) < speed:
        generated.append((math.cos(angle), 1.6 * math.sin(angle)))
np.testing.assert_allclose(generated, sites, atol=3e-15, rtol=0)
binary = [tuple(Fraction(z) for z in p) for p in sites]
D = max(z.denominator for xy in binary for z in xy)
pts = [tuple(int(z * D) for z in p) for p in binary]
cells = []
edges = set()
planes = []
for i, j, k in combinations(range(len(pts)), 3):
    ax, ay = pts[i]
    bx, by = pts[j][0] - ax, pts[j][1] - ay
    cx, cy = pts[k][0] - ax, pts[k][1] - ay
    orient = bx * cy - cx * by
    assert orient
    b2, c2 = bx * bx + by * by, cx * cx + cy * cy
    x0, y0 = b2 * cy - c2 * by, bx * c2 - cx * b2
    for m, (px, py) in enumerate(pts):
        if m in (i, j, k):
            continue
        dx, dy = px - ax, py - ay
        power = orient * (dx * dx + dy * dy) - x0 * dx - y0 * dy
        assert power
        if orient * power < 0:
            break
    else:
        cells.append((i, j, k))
        a, b = binary[i]
        slope_x = 2 * a + Fraction(x0, D * orient)
        slope_y = 2 * b + Fraction(y0, D * orient)
        planes.append((slope_x, slope_y, a * a + b * b - slope_x * a - slope_y * b))
        edges.update(combinations((i, j, k), 2))
x = Fraction(r["segment"]["x"])
crossings = []
for i, j in edges:
    (x1, y1), (x2, y2) = binary[i], binary[j]
    if min(x1, x2) < x < max(x1, x2):
        y = y1 + (x - x1) * (y2 - y1) / (x2 - x1)
        if r["segment"]["y0"] < y < r["segment"]["y1"]:
            crossings.append(y)
v = sorted(crossings)
assert len(set(v)) == len(v) == 18 and len(cells) == 38 and (10, 12, 13) in cells
err = max(abs(float(y) - z) for y, z in zip(v, r["edge_crossings_y"]))
assert err < 1e-12
print(
    f"{len(sites)} sites, {len(cells)} triangles, {len(v)} crossings, {len(v) + 1} visited triangles."
)

parser = argparse.ArgumentParser(description="Lifted heights along an ellipse chord.")
parser.add_argument("--output", required=True, type=Path)
out = parser.parse_args().output
out.mkdir(parents=True, exist_ok=True)
ys = set(v)
start = Fraction(r["segment"]["y0"])
end = Fraction(r["segment"]["y1"])
ys.update(start + i * (end - start) / 400 for i in range(401))
with (out / "lifting_heights.csv").open("w", encoding="utf8", newline="") as stream:
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(("y", "is_crossing", "sample_lift", "continuous_lift", "height_difference"))
    for y in sorted(ys):
        sample = max(a * x + b * y + c for a, b, c in planes)
        continuous = 1 + (1 - Fraction(25, 64)) * y * y
        assert sample >= continuous
        writer.writerow(
            (float(y), int(y in v), float(sample), float(continuous), float(sample - continuous))
        )
