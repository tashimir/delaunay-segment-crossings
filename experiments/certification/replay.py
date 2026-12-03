# Verify the Delaunay cells met by a segment using integer sphere signs and rational clipping.
import argparse
import csv
import gzip
import hashlib
import json
import math
import zipfile
from fractions import Fraction as Q
from pathlib import Path

import numpy as np

from length_rows import CASES, rows

if not __debug__:
    raise RuntimeError("Exact verification requires assertions. Run Python without -O.")

ROOT = Path(__file__).resolve().parent
EXAMPLES = {
    "ball-d2-l2-k10-r06": ("size", "ball-2-2-10-6"),
    "disk-k10-r100": ("length", "disk-10-100"),
    "mobile5-k12-r100": ("length", "mobile5-12-100"),
    "regularM-d20-l2-k10-r0": ("high", "20-2-10-0"),
}


def load_record(group, key):
    with (ROOT / f"{group}-certificates.csv").open(encoding="utf8", newline="") as stream:
        for record in csv.DictReader(stream):
            if record.get("key") == key or record.get("vertices") == key + ".txt":
                return record
    raise KeyError((group, key))


def solve(matrix, *rhs):
    d = len(matrix)
    a = [list(map(Q, r)) + [Q(b[i]) for b in rhs] for i, r in enumerate(matrix)]
    for col in range(d):
        pivot = next((j for j in range(col, d) if a[j][col]), None)
        if pivot is None:
            raise ValueError("affinely dependent sites")
        a[col], a[pivot] = a[pivot], a[col]
        scale = a[col][col]
        a[col] = [x / scale for x in a[col]]
        for j in range(d):
            if j != col and a[j][col]:
                scale = a[j][col]
                a[j] = [x - scale * y for x, y in zip(a[j], a[col])]
    return [tuple(r[d + i] for r in a) for i in range(len(rhs))]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def exact_cloud(points):
    ratios = [[float(x).as_integer_ratio() for x in row] for row in points]
    scale = max(b for row in ratios for _, b in row)
    return scale, [tuple(a * (scale // b) for a, b in row) for row in ratios]


def certify(points, endpoints, vertices):
    den, p = exact_cloud(points)
    sq = [dot(x, x) for x in p]
    a, b = [[Q(x) * den for x in row] for row in endpoints]
    d = len(a)
    path = []
    used = set()
    ties = 0
    for idx in vertices:
        members = frozenset(idx)
        assert len(idx) == len(members) == d + 1 and all(0 <= i < len(p) for i in idx)
        assert members not in used
        if path:
            assert len(members.intersection(path[-1][2])) == d, "nonadjacent cells"
        used.add(members)
        base = p[idx[0]]
        diff = [tuple(x-y for x,y in zip(p[i],base)) for i in idx[1:]]
        coeff, = solve(diff, [sq[i]-sq[idx[0]] for i in idx[1:]])
        scale = math.lcm(*(x.denominator for x in coeff))
        normal = [int(scale*x) for x in coeff]
        intercept = sq[idx[0]] * scale - dot(normal, base)
        for i, site in enumerate(p):
            residual = sq[i] * scale - dot(normal, site) - intercept
            assert residual >= 0, ("site inside circumsphere", idx, i)
            if residual == 0 and i not in members:
                ties += 1
        wa, wb = solve(list(zip(*diff)), [x-y for x,y in zip(a,base)], [x-y for x,y in zip(b,base)])
        wa, wb = (1 - sum(wa), *wa), (1 - sum(wb), *wb)
        lo, hi = Q(0), Q(1)
        for left, right in zip(wa, wb):
            slope = right - left
            if slope > 0:
                lo = max(lo, -left / slope)
            elif slope < 0:
                hi = min(hi, -left / slope)
            else:
                assert left > 0, "segment outside or contained in a facet"
        assert lo < hi
        assert lo == (path[-1][1] if path else 0), "gap or overlapping interiors"
        path.append((lo, hi, idx))
    assert path and path[-1][1] == 1
    if ties:
        raise ValueError(f"{ties} extra cospherical incidences: a triangulation tie needs separate verification")
    return path, ties


def run(group, key, points_file, sample=None):
    rec = load_record(group, key)
    points = np.ascontiguousarray(np.load(points_file, allow_pickle=False), dtype="<f8")
    assert points.shape[0] == 2 ** int(rec["k"])
    checksum = hashlib.sha256(points.tobytes()).hexdigest()
    if checksum != rec["coordinate_sha256"]:
        raise ValueError(f"Coordinate SHA-256 mismatch for {key}: {checksum} != {rec['coordinate_sha256']}")
    if group == "size":
        with (ROOT / "size-endpoints.json").open(encoding="utf8") as f:
            configs = json.load(f)
        conf = next(c for c in configs if (c["geometry"], c["d"], c["delta"]) == (rec["family"], int(rec["d"]), int(rec["delta"])))
        endpoints, = conf["endpoints"]
    else:
        endpoints = [json.loads(rec["a"]), json.loads(rec["b"])]
    assert points.shape[1] == len(endpoints[0]) == len(endpoints[1])
    if group == "high":
        with zipfile.ZipFile(ROOT / "high-trajectories.zip") as archive:
            original = archive.read(rec["trace"])
            receipt = archive.read(rec["receipt"])
        if hashlib.sha256(original).hexdigest() != rec["trace_sha256"]:
            raise ValueError(f"Trajectory SHA-256 mismatch for {key}")
        if hashlib.sha256(receipt).hexdigest() != rec["receipt_sha256"]:
            raise ValueError(f"Verifier record SHA-256 mismatch for {key}")
        lines = [line.split() for line in original.decode("ascii").splitlines() if line.strip()]
        vertices = [tuple(map(int, fields[4:])) for fields in lines]
    else:
        with zipfile.ZipFile(ROOT / f"{group}-walks.zip") as z:
            raw = z.read(rec["vertices"])
        if hashlib.sha256(raw).hexdigest() != rec["vertices_sha256"]:
            raise ValueError(f"Ordered vertices SHA-256 mismatch for {key}")
        vertices = [tuple(map(int, line.split())) for line in raw.splitlines()]
    path, ties = certify(points, endpoints, vertices)
    assert len(path) == int(rec["cells"])
    out = dict(dataset=group, key=key, sites=len(points), cells=len(path), extra_cospherical_incidences=ties)
    if group == "high":
        if len(lines) != len(path):
            raise ValueError(f"Original trajectory length differs for {key}")
        for i, (fields, computed) in enumerate(zip(lines, path), 1):
            if fields[:2] != ["HIT", "center"]:
                raise ValueError(f"Invalid central trajectory record at {key}, cell {i}")
            archived = (Q(fields[2]), Q(fields[3]), tuple(map(int, fields[4:])))
            if archived != computed:
                raise ValueError(f"Original trajectory differs at {key}, cell {i}")
        out["original_intervals_compared"] = len(path)
    if sample:
        assert endpoints == json.loads((sample / "endpoints.json").read_text())
        with gzip.open(sample / "intervals.gz", "rt", encoding="ascii") as f:
            full = [line.split() for line in f]
        assert len(full) == len(path)
        for (lo, hi, idx), fields in zip(path, full):
            assert (lo, hi, idx) == (Q(fields[0]), Q(fields[1]), tuple(map(int, fields[2:])))
        out["intervals_compared"] = len(full)
    if group == "length":
        case = rec["case"]
        h = CASES[case][-1]
        physical = [((2 * lo - 1) * h, (2 * hi - 1) * h, idx) for lo, hi, idx in path]
        counts = rows(case, len(points), physical)
        if sample:
            assert counts == json.loads((sample / "subsegments.json").read_text())
        out["subsegment_rows"] = len(counts)
        out["fixed_counts_from_shortest_to_longest"] = [r["cells"] for r in counts if r["kind"] == "fixed"]
    return out


def main():
    cli = argparse.ArgumentParser(description='Verify the Delaunay cells met by a segment using integer sphere signs and rational clipping.')
    cli.add_argument("--examples", action="store_true")
    cli.add_argument("--group", choices=("size", "high", "length"))
    cli.add_argument("--key")
    cli.add_argument("--points", type=Path)
    args = cli.parse_args()
    if args.examples:
        for name, (group, key) in EXAMPLES.items():
            sample = ROOT / "examples" / name
            print(json.dumps(run(group, key, sample / "sites.npy", sample)), flush=True)
    elif args.group and args.key and args.points:
        print(json.dumps(run(args.group, args.key, args.points)))
    else:
        cli.error("use --examples or provide --group, --key and --points")


if __name__ == "__main__":
    main()

