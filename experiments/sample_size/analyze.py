# Mean Delaunay cell counts and finite-range slopes on fixed segments.
from collections import defaultdict
from pathlib import Path
from fractions import Fraction
import json
import csv
import math
import numpy as np

ROOT = Path(__file__).resolve().parent
SIZES = (10, 12, 14, 16)
DIMS = (10, 20, 30, 40)
INTRINSIC = (2, 3, 4, 5)


def load_clouds():
    groups = defaultdict(dict)
    certs = ROOT.parent / "certification"
    endpoints = json.loads((certs / "size-endpoints.json").read_text(encoding="utf-8"))
    configs = {(q["geometry"], q["d"], q["delta"]): q["endpoints"][0] for q in endpoints}
    seeds, hashes = set(), set()
    for catalogue in ("size", "high"):
        with (certs / f"{catalogue}-certificates.csv").open(newline="", encoding="utf-8") as f:
            for row in csv.DictReader(f):
                family = "simplex_graph" if catalogue == "high" else row["family"]
                d, delta, k, i, cells = (int(row[c]) for c in ("d","delta","k","rep","cells"))
                config = (family, d, delta)
                if catalogue == "high":
                    pair = [json.loads(row["a"]), json.loads(row["b"])]
                    assert configs.setdefault(config, pair) == pair
                key = (*config, k)
                assert config in configs and 0 <= i < 32 and cells >= 0
                assert i not in groups[key] and 0 <= int(row["seed"]) < 2**64
                digest = row["coordinate_sha256"]
                assert len(digest) == 64 and all(c in "0123456789abcdef" for c in digest)
                assert row["seed"] not in seeds and digest not in hashes
                assert row["method"] and (row.get("vertices") or row["trace"])
                assert (Fraction(row["enter"]), Fraction(row["exit"])) == (0, 1)
                seeds.add(row["seed"])
                hashes.add(digest)
                groups[key][i] = cells
    assert len(configs) == 58
    for (_,d,_), pair in configs.items():
        assert len(pair)==2 and all(len(p)==d for p in pair)
        assert tuple(map(Fraction,pair[0])) != tuple(map(Fraction,pair[1]))
    if len(seeds) != 10336 or len(groups) != 323:
        raise ValueError("Incomplete sample-size census")
    if any(set(clouds) != set(range(32)) for clouds in groups.values()):
        raise ValueError("Each configuration and sample size requires 32 distinct replicates")
    for config in configs:
        family, d, delta = config
        expected = {10,12,14,16,18,20}
        if d > 10:
            expected = {10,12,14,16}
        elif delta == 1:
            assert (family, d) == ('link', 3)
            expected = {10,12,14,15,16}
        assert {key[3] for key in groups if key[:3] == config} == expected
    return {key: np.array([v[i] for i in range(32)]) for key, v in groups.items()}


def high_family(d, delta):
    if d > 10:
        return 'simplex_graph'
    return 'regular5' if delta <= 3 else 'regular5hi'


def write_table(name, columns, rows):
    with (ROOT/name).open('w', newline='', encoding='utf-8') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(columns.split())
        writer.writerows(rows)


def slope(first, last, span):
    return math.log2(last/first)/span


def main():
    groups = load_clouds()
    means = {key: counts.mean() for key, counts in groups.items()}
    write_table('mean_cells.csv', 'family d delta k n clouds mean_cells mean_facets', [
        (*key, 2**key[-1], len(v), v.mean(), np.maximum(v-1, 0).mean())
        for key, v in sorted(groups.items())])
    low_rows = []
    configs = sorted(set(key[:3] for key in groups if key[1] <= 10))
    for family, d, delta in configs:
        start, end = 10, (16 if family == 'link' else 20)
        vals = [means[(family, d, delta, k)] for k in (start,end)]
        low_rows.append((family, d, delta, start, end, *vals,
                         slope(*vals, end-start), 1/delta))
    assert len(low_rows) == 46
    write_table('low_dimension_slopes.csv', 'family d delta k_start k_end mean_start mean_end slope inverse_delta', low_rows)
    rng = np.random.default_rng(37420261203)
    high_rows = []
    for d in DIMS:
        for delta in INTRINSIC:
            family = high_family(d, delta)
            counts = {k: groups[family, d, delta, k] for k in SIZES}
            draws = {k: v[rng.integers(0, len(v), (50000,len(v)))].mean(axis=1)
                     for k,v in counts.items()}
            for start,end in ((14,16),(10,16)):
                first,last = counts[start].mean(), counts[end].mean()
                sample_slopes = np.log2(draws[end]/draws[start])/(end-start)
                low,high = np.quantile(sample_slopes, [.025,.975])
                relation = 'below' if high < 1/delta else 'above' if low > 1/delta else 'contains'
                high_rows.append((d,delta,start,end,32,first,last,
                                  slope(first,last,end-start),low,high,1/delta,relation))
    write_table('high_dimension_slopes.csv',
                'd delta k_start k_end clouds_per_size mean_start mean_end slope low95 high95 inverse_delta reference_position',
                [(d,l,k,j,r,*[f'{v:.8f}' for v in vals],out)
                 for d,l,k,j,r,*vals,out in high_rows])


if __name__ == '__main__':
    main()

