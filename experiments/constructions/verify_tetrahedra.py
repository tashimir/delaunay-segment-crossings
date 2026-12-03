# Verify the empty spheres and segment intervals of the illustrated tetrahedra.
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
import math
import sys

import numpy as np


def solve(rows, rhs):

    a = [list(row) + [y] for row, y in zip(rows, rhs)]
    for j in range(len(a)):
        k = next(i for i in range(j, len(a)) if a[i][j])
        a[j], a[k] = a[k], a[j]
        a[j] = [x / a[j][j] for x in a[j]]
        for i in range(len(a)):
            if i != j:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j])]
    return [row[-1] for row in a]


def sample(axes, info):
    rng = np.random.Generator(np.random.PCG64(info["seed"]))
    sites = []
    while len(sites) < info["total"]:
        u = rng.normal(size=3)
        u = u / np.linalg.norm(u)
        z = rng.random()
        if info["model"] == "boundary":
            if z > min(axes) * np.linalg.norm(u / axes):
                continue
        else:
            u = u * z ** (1 / 3)
        sites.append(u * axes)
    return np.array(sites)


def exact(points, sites, idx, a, b):
    v = [sites[i] for i in idx]
    augmented = [[*p, F(1)] for p in v]
    weights = lambda x: solve(zip(*augmented), [*x, F(1)])
    norm2 = lambda p: sum(x * x for x in p)

    cw = solve(augmented, [norm2(p) for p in v])
    power = [norm2(p) - sum(t * x for t, x in zip(cw, [*p, 1])) for p in sites]
    assert all(power[i] == 0 for i in idx)
    gap = min(power[i] for i in range(len(sites)) if i not in idx)
    assert gap > 0
    left, right = F(0), F(1)
    for wa, wb in zip(weights(a), weights(b)):
        if wa == wb:
            assert wa > 0
        elif wb > wa:
            left = max(left, wa / (wa - wb))
        else:
            right = min(right, wa / (wa - wb))
    assert 0 < left < right < 1
    return left, right, gap, weights([(x + y) / 2 for x, y in zip(a, b)])


def hull_witness(pts, exact_pts, probes):
    rng = np.random.default_rng(0)
    ids = np.array([rng.choice(len(pts), 4, replace=False) for _ in range(1200)])
    v = pts[ids]
    matrices = np.swapaxes(v[:, 1:] - v[:, :1], 1, 2)
    answers = []
    for q in probes:
        beta = np.linalg.solve(matrices, (np.array(q, dtype=float) - v[:, 0])[..., None])[..., 0]
        scores = np.column_stack((1 - beta.sum(axis=1), beta)).min(axis=1)
        witness = ids[scores.argmax()].tolist()
        rows = [[*exact_pts[i], F(1)] for i in witness]
        weights = solve(zip(*rows), [*q, F(1)])
        assert min(weights) > 0
        answers.append({"ids": witness, "min_barycentric": float(min(weights))})
    return answers


def verify_geometry(folder):
    data = json.loads((folder / "ellipsoidal_slab_geometry.json").read_text())
    axes = np.array(data["semiaxes"])
    h = data["slab_half_width"]
    a, b = [list(map(F, p)) for p in data["endpoints"]]
    camera = np.array(data["projection_rows"])
    view = np.array(data["towards_viewer"])
    matrix = np.array([*camera, view])
    assert np.allclose(matrix @ matrix.T, np.eye(3), atol=1e-14)
    assert np.linalg.det(matrix) > 0
    out = []
    for model in data["samples"]:
        pts = sample(axes, model)
        exact_pts = [list(map(F, p)) for p in pts]
        values = ((pts / axes) ** 2).sum(axis=1)
        on = model["model"] == "boundary"
        assert (np.max(abs(values - 1)) < 1e-14) if on else (np.max(values) < 1)
        visible = np.abs(pts[:, 2]) <= h
        assert np.count_nonzero(visible) == model["visible_sites"]
        cells = []
        intervals = []
        min_gap = math.inf
        centralidx = set(model["central"]["site_indices"])
        for i, cell in enumerate([model["central"], *model["neighbors"]]):
            idx = cell["site_indices"]
            assert np.array_equal(pts[idx], np.array(cell["coordinates"]))
            assert np.all(visible[idx])
            lo, hi, gap, mid = exact(pts, exact_pts, idx, a, b)
            assert [float(lo), float(hi)] == cell["open_query_interval"]
            assert float(gap) == cell["minimum_other_site_power"]
            assert (min(mid) > 0) == (i == 0)
            assert (i == 0) or len(set(idx) & centralidx) == 3
            p = pts[idx] @ camera.T
            projdists = [np.linalg.norm(p[x] - p[y]) for x, y in combinations(range(4), 2)]
            assert len(projdists) == 6 and min(projdists) > 0
            minalt = min(
                abs(np.linalg.det(np.stack([p[y] - p[x], p[z] - p[x]])))
                / np.linalg.norm(p[y] - p[x])
                for x, y in combinations(range(4), 2)
                for z in range(4)
                if z not in (x, y)
            )
            cells.append(
                {
                    "ids": idx,
                    "max_abs_z": np.max(abs(pts[idx, 2])),
                    "open_interval": [float(lo), float(hi)],
                    "min_power": float(gap),
                    "min_bary_mid": float(min(mid)),
                    "min_projected_length_units": min(projdists),
                    "minimum_projected_face_altitude_units": minalt,
                }
            )
            intervals.append((lo, hi))
            min_gap = min(min_gap, float(gap))
        intervals.sort()
        assert all(x[1] == y[0] for x, y in zip(intervals, intervals[1:]))
        endpoints = hull_witness(pts, exact_pts, [a, b])
        out.append(
            {
                "model": model["model"],
                "slab_sites": int(sum(visible)),
                "support_quad_min_max": [float(values.min()), float(values.max())],
                "endpoint_hull_witnesses": endpoints,
                "cells": cells,
            }
        )
    report = {
        "slab_full_height": 2 * h,
        "height_fraction": h / axes[2],
        "cut_disc_axis_fraction": math.sqrt(1 - (h / axes[2]) ** 2),
        "projection_basis_determinant": np.linalg.det(matrix),
        "samples": out,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    verify_geometry(Path(sys.argv[1]))
