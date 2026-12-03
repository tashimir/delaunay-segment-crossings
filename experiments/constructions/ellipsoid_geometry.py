# Generate the volume and surface samples for Delaunay walks in an ellipsoidal slab.
from fractions import Fraction
import numpy as np

AXES = np.array([1.4, 0.91, 1.12])
N = 80
SLAB = 0.53
A = np.array([-0.686, -0.1996, 0.0])
B = np.array([1.014, -0.3196, 0.0])
MID = (A + B) / 2


def xyz(seed, on_surface):
    rng = np.random.Generator(np.random.PCG64(seed))
    points = []
    while len(points) < N:
        v = rng.normal(size=3)
        v /= np.linalg.norm(v)
        if on_surface:
            if rng.random() > np.linalg.norm(v / AXES) * min(AXES):
                continue
        else:
            v *= rng.random() ** (1 / 3)
        points.append(v * AXES)
    return np.asarray(points)


def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum(
        (-1 if j % 2 else 1) * x * det([row[:j] + row[j + 1 :] for row in a[1:]])
        for j, x in enumerate(a[0])
    )


def solve(a, b):
    denom = det(a)
    return [
        det([row[:i] + [val] + row[i + 1 :] for row, val in zip(a, b)]) / denom
        for i in range(len(b))
    ]


def q(x):
    return [Fraction(float(v)) for v in x]


az = np.deg2rad(14.0)
el = np.deg2rad(23.0)
RIGHT = np.array([np.cos(az), np.sin(az), 0.0])
UP = np.array([-np.sin(az) * np.sin(el), np.cos(az) * np.sin(el), np.cos(el)])
VIEW = np.cross(RIGHT, UP)
SCREEN = np.stack([RIGHT, UP])


def param_interval(dt, index):
    t = dt.transform[index]
    at = t[:3] @ (A - t[3])
    z0 = np.r_[at, 1 - at.sum()]
    at = t[:3] @ (B - t[3])
    z1 = np.r_[at, 1 - at.sum()]
    lo, hi = 0.0, 1.0
    for a, b in zip(z0, z1):
        if a < b:
            lo = max(lo, -a / (b - a))
        if a > b:
            hi = min(hi, -a / (b - a))
        if a == b and a < 0:
            return 1.0, 0.0
    return lo, hi


def certify(sites, vertices):
    vertices = list(map(int, vertices))
    cloud = [q(p) for p in sites]
    v = [cloud[i] for i in vertices]
    sq = lambda p: sum(x * x for x in p)
    mat = [[2 * (x - y) for x, y in zip(i, v[0])] for i in v[1:]]
    center = solve(mat, [sq(i) - sq(v[0]) for i in v[1:]])

    def r2(p):
        return sum((y - x) ** 2 for x, y in zip(center, p))

    r = r2(v[0])
    gaps = [r2(p) - r for p in cloud]
    assert all(gaps[i] == 0 for i in vertices)
    other = [g for i, g in enumerate(gaps) if i not in vertices]
    assert min(other) > 0
    mat = [[p[j] - v[0][j] for p in v[1:]] for j in range(3)]

    def bary(p):
        sol = solve(mat, [x - y for x, y in zip(p, v[0])])
        return [1 - sum(sol), *sol]

    z0 = bary(q(A))
    z1 = bary(q(B))
    a, b = Fraction(0), Fraction(1)
    for lo, hi in zip(z0, z1):
        if hi > lo:
            a = max(a, -lo / (hi - lo))
        if hi < lo:
            b = min(b, lo / (lo - hi))
        assert lo != hi or lo >= 0
    assert a < b
    mid = bary([(x + y) / 2 for x, y in zip(q(A), q(B))])
    assert max(abs(sites[i, 2]) for i in vertices) < SLAB
    return dict(
        site_indices=vertices,
        coordinates=[sites[i].tolist() for i in vertices],
        minimum_other_site_power=float(min(other)),
        open_query_interval=[float(a), float(b)],
        exact_query_interval=[str(a), str(b)],
        midpoint_barycentric=list(map(float, mid)),
        midpoint_strictly_inside=min(mid) > 0,
        all_vertices_inside_slab=True,
    )
